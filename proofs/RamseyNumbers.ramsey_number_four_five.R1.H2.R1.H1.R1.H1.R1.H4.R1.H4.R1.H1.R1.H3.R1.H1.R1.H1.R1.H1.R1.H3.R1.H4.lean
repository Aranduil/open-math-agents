import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x3e14b0005e04b01d5e2230275e223, 0x7a24b0007a14b0006e14b0005e14b, 0x130630000b063000070630003e34b, 0x150630000d0630004306300023063, 0x29063000190630004506300025063, 0x61063000510630003106300049063, 0x1c02d18b1806918b1006918b00070063, 0x1c07118b1c06918b1c05918b1c06518b, 0x1406928b0c06928b0c05928b0c02d28b, 0x1c06928b1c05928b1c02d28b1407128b, 0x1800f38b1002b38b1001738b1000f38b, 0x1805338b1801b38b1802738b1801738b, 0x1401b48b1402748b1400f48b1803938b, 0x2d47101405948b1405348b1404b48b, 0x5947100051471000494710003d4710, 0x516710004d671000496710005d4710, 0x358710005d67100059671000556710, 0x518710004d87100049871000418710, 0x49a710005d87100059871000558710, 0x5da7100055a7100051a710004da710, 0x51c710004dc7100049c7100041c710, 0x49e710005dc7100059c7100055c710, 0x4a07100059e7100055e7100051e710, 0x526710005e4710005a471000520710, 0x2d4810005aa71000568710005e6710, 0x5948100051481000494810003d4810, 0x516810004d681000496810005d4810, 0x498810005d68100059681000556810, 0x5988100055881000518810004d8810, 0x51a810004da8100049a810005d8810, 0x49c810005da8100059a8100055a810, 0x59c8100055c8100051c810004dc810, 0x4a08100051e8100049e810005dc810, 0x5e4810005a4810005e081000520810, 0x5aa81000568810005e681000526810, 0x5949100051491000494910002d4910, 0x516910004d691000496910005d4910, 0x358910005d69100059691000556910, 0x55891000518910004d891000498910, 0x4da9100049a910005d891000598910, 0x3dc910005da9100055a9100051a910, 0x51c910004dc9100049c9100041c910, 0x49e910005dc9100059c9100055c910, 0x4e0910004a0910005de9100051e910, 0x526910005e4910005a491000560910, 0x4d6a10005aa91000568910005e6910, 0x5d6a1000596a1000556a1000516a10, 0x5e6a10005a4a100051ea100049ea10, 0x520b10004a0b10005aaa1000568a10, 0x5e4b10005e0b10005a0b1000560b10, 0x5aab1000568b10005e6b1000526b10, 0x55ac100051ac10004dac100049ac10, 0x4e0c10004a0c10005dac100059ac10, 0x5a4c10005a0c1000560c1000520c10, 0x568c10005e6c1000526c10005e4c10, 0x51ed10004ded100049ed10005aac10, 0x526d10005e4d10005a4d100055ed10, 0x49ee10005aad1000568d10005e6d10, 0x4a0e10005dee100055ee100051ee10, 0x5e4e10005a4e10005e0e10004e0e10, 0x5aae1000568e10005e6e1000526e10, 0x5aaf10005e6f1000526f10005e4f10, 0x5ed210005ab010005e7010005a5010, 0x51461800454618002d461800569310, 0x4d6618004566180059461800554618, 0x458618005d66180055661800516618, 0x5da6180045a618005d8618004d8618, 0x51c618004dc6180045c618003dc618, 0x45e618005dc6180059c6180055c618, 0x56661800526618004606180051e618, 0x5ec618005aa61800568618005e6618, 0x5548180051481800454818002d4818, 0x516818004d68180045681800594818, 0x518818004d881800458818005d6818, 0x3dc8180051a8180045a81800598818, 0x55c8180051c818004dc8180045c818, 0x51e8180045e818005dc8180059c818, 0x566818005268180052081800460818, 0x5ec818005aa81800568818005e6818, 0x5549180051491800454918002d4918, 0x516918004d69180045691800594918, 0x518918004d891800458918005d6918, 0x51a9180045a918005d891800598918, 0x51c918004dc9180045c918003dc918, 0x51e9180045e918005dc9180059c918, 0x56691800526918005a091800460918, 0x5ec918005aa91800568918005e6918, 0x596a1800556a1800516a1800456a18, 0x5e6a1800566a180051ea180045ea18, 0x520b1800460b18005aaa1800568a18, 0x5ecb1800568b18005e6b1800526b18, 0x55ac180051ac18004dac180045ac18, 0x566c1800526c1800460c18005dac18, 0x5ecc18005aac1800568c18005e6c18, 0x526d180051ed18004ded180045ed18, 0x45ee18005ecd18005aad18005e6d18, 0x520e1800460e18005dee180051ee18, 0x5aae1800568e18005e6e1800526e18, 0x5ab018005e701800526f18005ece18, 0x454520003d4520002d452000569318, 0x456520005945200055452000514520, 0x5d65200055652000516520004d6520, 0x518520004d85200045852000358520, 0x5da520004da5200045a520005d8520, 0x51c520004dc5200045c520003dc520, 0x4605200045e520005dc5200055c520, 0x568520005e65200056652000526520, 0x454720002d4720005ec520005aa520, 0x456720005947200055472000514720, 0x4d87200045872000516720004d6720, 0x51a7200045a720005d872000518720, 0x51c720004dc7200045c720003dc720, 0x51e7200045e7200059c7200055c720, 0x526720005607200052072000460720, 0x5aa72000568720005e672000566720, 0x51492000454920002d4920005ec720, 0x4d6920004569200059492000554920, 0x358920005d69200059692000516920, 0x5d892000518920004d892000458920, 0x3dc920005da9200051a9200045a920, 0x55c9200051c920004dc9200045c920, 0x59e9200045e920005dc9200059c920, 0x5e6920005669200052692000460920, 0x456a20005ec920005aa92000568920, 0x45ea2000596a2000556a2000516a20, 0x5dea200059ea200055ea200051ea20, 0x5aaa2000568a20005e6a2000566a20, 0x566b2000526b2000460b20005eca20, 0x45ac20005ecb20005aab20005e6b20, 0x460c20005dac200051ac20004dac20, 0x568c20005e6c2000566c2000526c20, 0x59ed200045ed20005ecc20005aac20, 0x45ee20005e6d2000566d2000526d20, 0x526e2000520e2000460e200051ee20, 0x5aae2000568e20005e6e2000566e20, 0x568f2000566f2000526f20005ece20, 0x569320005e7020005ecf20005aaf20, 0x5146280049462800454628002d4628, 0x4d6628004966280045662800554628, 0x498628004586280035862800516628, 0x49a6280045a62800518628004d8628, 0x4dc6280049c6280045c628003dc628, 0x4606280045e628005dc6280055c628, 0x56662800526628005e4628005a4628, 0x454828002d4828005aa628005e6628, 0x594828005548280051482800494828, 0x516828004d68280049682800456828, 0x4d88280049882800458828005d6828, 0x49a8280045a8280055882800518828, 0x45c828003dc828005da828004da828, 0x59c8280051c828004dc8280049c828, 0x51e8280049e8280045e828005dc828, 0x5a482800560828004a082800460828, 0x5e68280056682800526828005e4828, 0x456a28005ec828005aa82800568828, 0x596a2800556a2800516a2800496a28, 0x55ea280051ea280049ea280045ea28, 0x460b28005aaa2800568a28005a4a28, 0x45ac28005e6b2800526b28005e4b28, 0x4a0c2800460c28004dac280049ac28, 0x5e4c28005a4c28005a0c28004e0c28, 0x568c28005e6c2800566c2800526c28, 0x5e4d28005a4d280049ed280045ed28, 0x45ee28005aad28005e6d2800526d28, 0x4a0e2800460e280051ee280049ee28, 0x5e6e2800566e28005e4e28005a4e28, 0x5e6f2800526f28005aae2800568e28, 0x569328005ed228005e7028005aaf28, 0x5147300049473000454730002d4730, 0x4d6730004967300045673000554730, 0x4d8730004987300045873000516730, 0x4da7300045a730005d873000518730, 0x55c730004dc7300049c7300045c730, 0x51e7300049e7300045e730005dc730, 0x5a473000560730004a073000460730, 0x5e67300056673000526730005e4730, 0x456a30005ec730005aa73000568730, 0x596a3000556a3000516a3000496a30, 0x55ea300051ea300049ea300045ea30, 0x566a30005a4a30005dea300059ea30, 0x5a4b3000460b30005aaa3000568a30, 0x45ac30005e6b3000526b30005e4b30, 0x460c30005dac30004dac300049ac30, 0x526c30005e4c30005a4c30004a0c30, 0x49ed300045ed30005e6c3000566c30, 0x5e6d3000526d30005e4d30005a4d30, 0x51ee300049ee300045ee30005aad30, 0x560e30004e0e30004a0e3000460e30, 0x566e3000526e30005e4e30005a4e30, 0x5a4f30005aae3000568e30005e6e30, 0x527030005a503000526f30005e4f30, 0x456a3800569330005ed230005ab030, 0x596a3800556a3800516a3800496a38, 0x55ea380051ea380049ea380045ea38, 0x5aaa3800568a38005a4a38005dea38, 0x5e4b3800560b38004a0b3800460b38, 0x45ac38005e6b3800566b3800526b38, 0x55ac380051ac38004dac380049ac38, 0x520c38004e0c3800460c38005dac38, 0x5e6c3800526c38005e4c38005a4c38, 0x49ed380045ed38005aac3800568c38, 0x5a4d380055ed380051ed38004ded38, 0x45ee38005e6d3800526d38005e4d38, 0x460e380051ee38004dee380049ee38, 0x5e4e38005a4e3800520e38004a0e38, 0x568e38005e6e3800566e3800526e38, 0x5aaf3800568f3800566f38005aae38, 0x516a4000496a4000456a40005ed238, 0x51ea400049ea400045ea4000596a40, 0x5a4a40005dea400059ea400055ea40, 0x4a0b4000460b40005aaa4000568a40, 0x566b4000526b40005e4b4000560b40, 0x4dac400049ac400045ac40005e6b40, 0x4a0c4000460c40005dac400051ac40, 0x5e4c40005a4c4000560c40004e0c40, 0x5aac4000568c40005e6c4000526c40, 0x4ded400049ed400045ed40005ecc40, 0x5e6d40005e4d400055ed400051ed40, 0x460e400051ee400049ee400045ee40, 0x5e4e40005a4e4000520e40004a0e40, 0x5aae4000568e40005e6e4000526e40, 0x526f40005e4f40005a4f40005ece40, 0x5ed040005e7040005e504000568f40, 0x496a4800456a4800569340005ed240, 0x45ea48005d6a4800596a4800516a48, 0x59ea480055ea480051ea480049ea48, 0x5aaa4800568a48005a4a48005dea48, 0x520b48004a0b4800460b48005eca48, 0x5aab48005e6b4800526b48005e4b48, 0x51ac48004dac480049ac480045ac48, 0x4e0c48004a0c4800460c48005dac48, 0x5e6c4800526c48005e4c48005a4c48, 0x45ed48005ecc48005aac4800568c48, 0x526d48005e4d48005a4d480049ed48, 0x51ee480049ee480045ee48005e6d48, 0x520e48004a0e4800460e480059ee48, 0x5e6e4800526e48005e4e48005a4e48, 0x527048005ece48005aae4800568e48, 0x5a4b5000569348005ed248005e7048, 0x5ecb50005aab5000568b5000566b50, 0x568f50005e6f50005e4f50005a4f50, 0x569350005ed250005ecf50005aaf50, 0x56705800527058005e5058005a5058, 0x5ed058005ab05800569058005e7058, 0x5e4d60005a4d6000569358005ed258, 0x568d60005e6d6000566d6000526d60, 0x5e5060005a5060005ecd60005aad60, 0x569060005e70600056706000527060, 0x569360005ed260005ed060005ab060, 0x566f6800526f68005e4f68005a4f68, 0x5ed268005aaf6800568f68005e6f68, 0x526f70005e4f70005a4f7000569368, 0x5ecf7000568f70005e6f7000566f70, 0x56707000527070005e5070005a5070, 0x5ed070005ab07000569070005e7070, 0x569378005ed27800569370005ed270, 0xb1062010910620100569380005ed280, 0xb1462010a946201099462010b906201, 0xa988201099882010b5062010b946201, 0xb5222010b4e22010b9882010b188201, 0xa48830109c883010bd622010bd22201, 0xa1ca301099ca301091ca3010ac88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010ac8a3010a48a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x920c4010bd4e3010bd0e3010b50e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xac8c4010a48c40109c8c4010ba0c401, 0x9c904010bd4c4010bd0c4010b50c401, 0xb5104010b4d04010ac904010a490401, 0xa24e50109a4e5010bd504010bd10401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0x9c925010bd4e5010bd0e5010b50e501, 0xb5125010b4d25010ac925010a492501, 0xa25060109a506010bd525010bd12501, 0xb4d06010ba506010b2506010aa50601, 0x9c926010bd506010bd106010b510601, 0xb5126010b4d26010ac926010a492601, 0x9a50701092507010bd526010bd12601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd507010bd107010b510701, 0xb5127010b4d27010ac927010a492701, 0xa49280109c928010bd527010bd12701, 0xbd128010b5128010b4d28010ac92801, 0x728831106a88311062883110bd52801, 0x72c831106ac8311062c831108288311, 0x734831107b083110730831107ac8311, 0x6a8a3110628a311083c831108348311, 0x6aca311062ca3110828a3110728a311, 0x7b0a3110730a31107aca311072ca311, 0x73143110b34a3110834a3110734a311, 0x8354311073543110bb1431109b14311, 0x9c143110ab9431109b9431109b54311, 0xab56311073563110ab1631107316311, 0xac1a3110abd831109bd83110ab96311, 0x828c4110728c41106a8c4110628c411, 0x72cc41106acc411062cc41109a8c411, 0x734c41107b0c4110730c41107acc411, 0x9b1441107314411083cc4110834c411, 0x73564110ab1641107b1641109b94411, 0xab9a4110ab984110abd64110ab56411, 0xbb1451109b14511073145110b39a411, 0xbb5451109b545110835451107354511, 0x731651109c145110bb9451109b94511, 0xab56511073565110b31651107b16511, 0xb3985110ab985110ab965110b356511, 0x9b14611073146110b41a5110b39a511, 0xbb9461109b94611073546110bb14611, 0xab1661107b16611073166110bc14611, 0xb3966110ab56611073566110b316611, 0xb3d86110b3986110ab986110b3d6611, 0xbc1a6110ac1a6110bb9a6110b39a611, 0x73544190bb144190931441907314419, 0xbb944190bb544190935441908354419, 0x7b16419073164190bc1441909414419, 0x9356419073564190bb1641909316419, 0x93d64190b396419093964190b356419, 0x93d84190bb984190b39841909398419, 0x941a4190bb9a4190b39a4190939a419, 0x728e51906a8e5190628e5190941e419, 0x72ce51906ace519062ce5190828e519, 0x734e51907b0e5190730e51907ace519, 0x931451907314519083ce5190834e519, 0x935451908354519073545190a314519, 0x94145190bb9451909b945190bb54519, 0x73565190931651907b1651907316519, 0x93965190b3565190ab5651909356519, 0xa398519093985190ac96519093d6519, 0x941a5190b39a5190939a519093d8519, 0x9b1471909314719073147190a41a519, 0x9b5471908354719073547190bb14719, 0xbc1471909c147190bb9471909b94719, 0xab167190931671907b1671907316719, 0xbb567190ab567190935671907356719, 0xb3987190ab9871909398719093d6719, 0xbb9a7190b39a7190ab9a719093d8719, 0x6a90621062906210b41a7190ac1a719, 0x6ad0621062d06210829062107290621, 0x7b106210731062107ad0621072d0621, 0x7314621083d06210835062107350621, 0x83546210735462109b1462109314621, 0xa41462109c146210941462109b94621, 0x931662107b16621073166210b414621, 0x9356621073566210ab166210a316621, 0x93d66210a396621093966210ab56621, 0xab986210a3986210bbd66210a3d6621, 0xa39a6210939a6210a3d862109bd8621, 0xa41e6210941a6210bb9a6210ab9a621, 0x73548210bb1482109b1482107314821, 0xbb9482109b9482109b5482108354821, 0x7b168210731682109c1482109414821, 0x9356821073568210ab1682109316821, 0x93d68210ab96821093968210ab56821, 0x9b98821093988210b3d68210abd6821, 0xab9a82109bd88210b3988210ab98821, 0xac1a8210a41a8210941a8210b39a821, 0x729272906a92729062927290a41e821, 0x72d272906ad2729062d272908292729, 0x735272907b127290731272907ad2729, 0x735472907314729083d272908352729, 0xab1672907b167290731672908354729, 0xa3987290b3d67290a3d672907356729, 0x9b1492909314929073149290b3d8729, 0xbb5492908354929073549290bb14929, 0x9c14929094149290bb9492909b94929, 0x931692907b16929073169290bc14929, 0x9356929073569290b3169290ab16929, 0xab96929093969290b3569290ab56929, 0xab989290a3989290bbd6929093d6929, 0xab9a9290b3d89290abd89290b398929, 0xa49e9290a41e9290b41a9290a41a929, 0x729283106a92831062928310a4a0929, 0x72d283106ad2831062d283108292831, 0x7b128310731283109ad283107ad2831, 0x83d283108352831073528310b312831, 0x8354831073548310bb1483107314831, 0x731683109c148310bb948310bb54831, 0xb3d6831073568310bb1683107b16831, 0xb3d88310abd88310bb988310b398831, 0x73149310bb9a8310b39a8310bbd8831, 0x8354931073549310bb1493109b14931, 0x9c149310bb9493109b9493109b54931, 0xab1693107b16931073169310bc14931, 0xa35693109356931073569310b316931, 0xb396931093969310b3569310ab56931, 0xab989310a3989310b3d69310abd6931, 0xb3d89310abd89310bb989310b398931, 0xb41a9310a41a9310b39a9310bbd8931, 0x62928390bc1e9310b41e9310a41e931, 0x62d2839082928390729283906a92839, 0x731283907ad2839072d283906ad2839, 0x83d2839083528390735283907b12839, 0xbb1483909314839073148390a412839, 0xb3548390a3548390835483907354839, 0x9c148390bb9483909b948390bb54839, 0xab1683907b16839073168390bc14839, 0xab568390a356839073568390b316839, 0xab96839093968390bb568390b356839, 0xab988390b3d6839093d68390b396839, 0xbbd88390b3d88390bb988390b398839, 0xa41a8390bb9a8390b39a8390ab9a839, 0xa41e8390bd1a8390b41a8390ac1a839, 0x73549390bb1493909b1493907314939, 0x73169390bc149390bb9493908354939, 0xb356939073569390ab1693907b16939, 0x93989390abd693909bd69390ab96939, 0xbb9a9390b39a9390abd89390bb98939, 0x73149410ac1e93909c1e9390b41a939, 0xbc149410bb949410835494109b14941, 0xab169410931694107b1694107316941, 0xb5169410ab56941073569410b316941, 0xac9a9410abd8941093d89410ab98941, 0x421020b41e9410a41e9410b51a941, 0x6a102000621020005a1020004a102, 0x5c102000541020004c1020004b902, 0x421820006d9020006d10200065102, 0x621820005a182000521820004a182, 0x531820004b182000431820006a182, 0x4b9820006b182000631820005b182, 0x5c182000541820004c1820006b982, 0x6d9820006d1820006518200064982, 0x4c2020006ba0200063a020004ba02, 0x4bb020006d2020006520200064a02, 0x5c302000543020004c3020006bb02, 0x4c3820006db020006d30200064b02, 0x6db820006d38200064b8200054382, 0x5a10a0005210a0004a10a0004210a, 0x4a90a0004290a0006a10a0006210a, 0x6a90a0006290a0005a90a0005290a, 0x6490a0005c10a0005410a0004c10a, 0x5218a0004a18a0004218a0006d90a, 0x4c18a0006a18a0006218a0005a18a, 0x6518a0006498a0005c18a0005418a, 0x5420a0004c20a0006d98a0006d18a, 0x6d20a0006520a00064a0a0005c20a, 0x5c28a0005428a0004c28a0006da0a, 0x6da8a0006d28a0006528a00064a8a, 0x6538a00064b8a0005c38a0005438a, 0x65212000542120006db8a0006d38a, 0x542920004c2920006da120006d212, 0x6d2920006529200064a920005c292, 0x5c392000543920004c3920006da92, 0x4c21a0006db920006d39200065392, 0x6da1a0006d21a0006521a0005421a, 0x6d31a0006531a0005c31a0005431a, 0x6539a0005c39a0005439a0006db1a, 0x5c3a2000543a20004c3a20006d39a, 0x6dba20006d3a2000653a200064ba2, 0x6bb2a00063b2a0005bb2a0004bb2a, 0x64b2a0005c32a0005432a0004c32a, 0x4c3aa0006db2a0006d32a0006532a, 0x653aa00064baa0005c3aa000543aa, 0x543b20004c3b20006dbaa0006d3aa, 0x6d3b2000653b200064bb20005c3b2, 0x240000000c000000040006dbb2, 0x64000000540000003c00000034, 0xa400000094000000840000006c, 0xd4000000cc000000c4000000bc, 0xff4000000f4000000ec000000e4, 0x10140000100c0000100400000ffc, 0x10440000103c0000102c0000101c, 0x1074000010640000105c00001054, 0x10940000108c000010840000107c, 0x10bc000010b4000010ac000010a4, 0x10e4000010dc000010d4000010c4, 0x111c000011140000110c00001104, 0x1154000011440000113c00001124, 0x117c000011740000116c00001164, 0x119c000011940000118c00001184, 0x11ec000011cc000011bc000011ac, 0x12240000121c00001214000011f4, 0x124c00001244000012340000122c, 0x12740000126c000012640000125c, 0x12940000128c000012840000127c, 0x1324000012d4000012cc000012ac, 0x13440000133c000013340000132c, 0x13640000135c000013540000134c, 0x14440000143c000014340000136c, 0x14640000145c000014540000144c, 0x14840000147c000014740000146c, 0x154c00001544000014940000148c, 0x156c000015640000155c00001554, 0x15d0000158c0000157c00001574, 0x3fd0000023d0000031d000000ee, 0x1d6]
private def sub_c_0_0 : List Nat := [0x79071e71f72071f00079071e71f71f00079079414279b00071e7941d379a00079071e71e0007027987990006ff7033fd7980007006fe7970006fe6ff3fe6fe00001701974a75174d75074e01700001375e01300073000c796000749010010, 0x11411400079072213313300079079415379e00001300e01779d00073000e00e00072172372454b79c00071e79319a72400079372224e72300071f79272472200079372071f72371f00079372071f72271f00079372022f72100079371f721720, 0x7aa00011413379e5dc7a900079438e7a800079439a7a70007a07a15e07a27a37a67a60007a17a45e06337a57a600072234b7a500079230d7a400079231a7a30007223577a20007207922b97a10005a262479f7a000079372226179f000790720, 0x71e7941e77b20005a250e1557b10007907941551550007901727b000001079d79650950e7a47af00079327f7ae0007937222497ad0007907221227ac00001079d79679e7a67ab0001331147a67a77a87a95ff7237aa5bb7a600079372022a, 0x107247217237b57b97b50007b67b87b90007b71a75507b800071e7931a71a700079372023b7b700079372225e7b600001079c7247b37b47b500071e7927201c32b655f7b40007217960130177ab7ac7ad7ae5097af7a47b07b14f07b27b3, 0x12a2535037bf00072072279079475e73051310b12a14b5d737f38e5b37be00071e7921b07bd00071e7931907bc0007901677bb00079015d15d00079072010371200071271071100071071140071000074901101100073000d7ba00075e014014, 0x7207922a27c60007907200ff7c500071e7941dd7c400079079414b7c30007bc7bd7be7c07c17c200079379279079471e74927f1a875e3141bb50214616d1725964e91cf7c100072079079475e7bf73050310b14b5975d737f7c0000790722793, 0x7665d637f1d359654b19a19a00079379279471e1b731454b1941b41d37657660007947227935d639559b61d2537650007667657640007647637630007c97ca5037cb0007937202337ca00079072010b7c90007202c47c80007937202267c7000, 0x72571c00071871771940271b00071c71871b40171800071e7921b77ce00071e1f07cd00079327c27c00071e79319e7cc0007927207932aa22f50222f0007927937207227947902267302c42a274910812614619a1d300079479371e75e749730, 0x3bd0007703c87250003ff7256b83ca3cd73e6b43dd72667c6e13f769c3ee69d6ce3c06e10003f63f969c7260003dc3df75767e72500071971d4017190007684ea4ea00071f7954ea4ea00071c79572771f00072279271c72671c00072279271f, 0x7713bd3c36bf69f3f07270003f23ef6f068f3c33c269c7260003ef3f23e93e66f06f000079571f7574e671000071b71871971d70671a7077103ff7154006e17707257713bd3c577a6b468e3dd3df3e567f6b87433ca7427406e10007707733bd, 0x75075f7627637647c81d37c022f7cc27c54c5027cd79a7ce7665d77a27c371871b7514ea73b73d7537567116e171040271a7054013db7083e63ff72668f6c37146b77273c33c23c07cf69c69d3f57d00003e73e93f23f06f37cf00068b770725, 0x79140f4100fd7d500040172640268f6c33c33c268b7cf3e769c6f33f53fa69d6f43c02d27d367a7d40006b16c23d97d300040168f3c269c3f53ef69d6ce6c33c07d200072233e7d100075e7c57c67c77cb7bf74973073173473673874a74d74e, 0x43e0874284362241eb41446b11a18d4584062422fe40e1ca1ab4437290004037917d50fc4110fd08c08b45f4657280b71c843d46413826740672900071f79541442a11a72800071f79540340300071f79571c72971c00071f79571c72871c000, 0x46c45808c0871c82fe43445326b1394097d900079571f41541e7d77d800079571f41441d1ac7d70007914037957927207d505e0fc4110b70b61eb45f43e46c46b0872424284574580327d600079140371f7957d50fc4110fd72945e0b70b645f, 0x327d90007927200321c842903200040379179571f18d41d4140fc4127d944d7da26913808c1ac45145f4654642fe1c845a4334371ef4330007914030fc41244d44608c0b245f7da00079171f40379518d4140fc4124110b71580b645f43e46b, 0x1ed43b4442be0b346d7dd00071f7954031177d841d4164142ff7d740c43042b7d508c26913805e4654640327dc00071f40341640c42b7d508c05e7d945f0b77db00079140371f7950fc41244d08c45f0b245641108b46541618d138433414464, 0x71f7914034167dc4127d505e7dd7dc0004037911177d82ff0fc7d94114120b71580b646b46c2be7dd00071f7954031174142ff7d87db2247dc41605f7dd44d4461380b34344600887dc00079571f40341605f2ff1177d87db41d23f414158, 0x4067d645e08c08b45f42a43802d1ad44041a7de43940540e13901a45001a0001ef1ca46e7de00071c7914037227937d50fc4117dc72a72b72d2ff72f05e08745f0b744d08b4650622be43d7dd46402d43b44015929f40902d00045a46e2bd7dd, 0x8c4737e00007910fd40f06206346c7df00043d7d67d600079171f4037d50fc41145e08b08c0fd46a4230b244e4732427297281ea4724472677d600071f79541340b11872900079140371f7957207907d50fc4110fd05e7294154192241aa414, 0x4037d50fc4110fd01a72942305e41940b2ff0b70b643e4582427e200079171c40371f7957d50fc4110fd01a41642372a7d60b70b67e008744e47323d2fe44840e7e11a926641447211a1ec45901a0004064471587e10007910fd40f7df46308b, 0x74a74d74e75075175375671b12234c3584f17101f01f000040308408400071c72b72b00071c72a7e800079571f4154150004030f90f90004030b27e70007702d02d000040305e7e60007914117e500079571f4137e40004030fc7e300079171f, 0x73033e41315771871b1f062a2ba1c631c7e93b85117703c81b700079079471e75e50314b7ea5973b81cf57e3b800072072279479010b12a14b5df7ea00062a19e1c67e900072072279371e23325319e55219e00079072279571f71e73075e749, 0x24e24e00079439531c0007737752ba0007436c667e6bb3d61f000072079072279379273033e2262a20ff75e74912624e5023141b71c631a1b700072235235762a1c600079571f79372079072271e7927491262262a20ff24e5021b775e314352, 0x37a08434c26240971d70873e74013940234d7424371b768b7054c33e968f1f03b862c2e50e24e41b70004030e20e20007c575e7c67c77bf7492d23c60901fd7727146192ba40031c6b624e33e7ce5763b80003d677977733e000722793596618, 0x4371f026262c3b835835a6bb1b70002fe7e32e50e24e426200072941540b2ff42a1ac44c4512402d07e646545f7e47e374975e7307317347367387a574a74d74e75075173b73d71b7187d17c57c67c77bf1577d77e872b2fe72d40e45272f265, 0x7954341f000040b2ff4512402d07e645f7e77e47e374975e7307317347367387a574a74d74e75075173b73d71b7d17c57c67c77bf71a68b7057194010f92fd26334d7084c31b73e944468f7e872b2fe72d40e45272f26534c40973e740139742, 0x522d000040305205200079372225825800079072212d12d00079140f2630007914122620007307a571b7187d501a7e27e37e443d45e7d67e508c08b7e60fd40b7292ff2404512424401b740271d2624522c01194271b700037a37b1f0262000, 0xf70ca4dd2d02ce1b70002d03e968b7707257713bd3c36bf69f3f02d00007e326340168f6c33c33c268b7cf7d269c0ca3f52d069d2fd3c02d00007e36292b14dc5f30520884632fd0004030880880007207922b12b100036d12d258463504489, 0x7a575e74974a74d74e75075173173473673873b73d7537566e171840270571b71a4017087113ff7144007267277cf3e968f3c36793e76f33fa6f43d66b634d6c33c269c3f569d3c07d27d40197d17ad7ac7c57c67c77cb7bf7c81b72627e3263, 0x7cb7bf7496292d01be2b17cc7c42043585035de35a37a14e4ef37b00079079414e14e00079016d37a00071e7921b435a0007307d17ad75e7cc7c461959b2fd35800079437f2fd00071e2042040006291be2b15512d000071e7921be1be000730, 0x7087113ff7144007267273e97cf3e768f6c36f33c33c23fa6797d269c6f43d667a6b634d1b737b36d36e37f3b83c62241cb1f046262b3512d145264b0360360007207920360360007954363c60007954353b800079542837f0007307d17ac75e, 0x3c33c23fa36e6797d269c6f436d3d637f3b86b634d42b44d2241ed1f044c45d3511cb4534674630350360007207920350350007c575e7c67c77bf74973073173473673874a74d74e7507d17a571871b75101973b73d7537566e140271a705401, 0x43d45e4891aa06d40c36e00040307c07c00071f42334d00071f4221b700074975e73073173473673874a74d74e7507c77c67c57d07a503671871b75101973b73d75375671137b6e140271a7054017083ff7267147274003e97cf3e768f6c36f3, 0x25812d5043313e76f33322b11be7ad7ac4006793fa6f43d66b67d27cb21230f3585637cd5791c740c42b36e2120004037917d50fc41108b08c06206346536e0001b734d18d7e451636e13a42b2122005632120001b734d18d7e445d46215a07c, 0x6f33fa6f43d66b63ce30f2bb3585525631c77cd79a4154e811a7c37ea6046023b01c700071b75e7bf7307d162a74974a74d74e75075171873173473673873b73d7537566e140270571a4017087113ff7147267277cf3e968f3c33c269c01937b, 0x2b13323311b72127d41c734d18d7e401a2627e32632bb0ca4dc07c07e4621c70007914102bb0007307d162a75e74974a74d74e75075173173473673873b73d7537566e171840270571171b71a4017083ff7144007267277cf3e968f3c36793e7, 0x54c5027cd7ce7101c700071b71873075e74974a74d74e75075173173473673873b73d7537566e140271a4017057087113ff7147267273e968f6c37cf3c33c269c3f569d3c07d23e76f30190367c57c67c77cb7bf7c87d137b62a12d2585041be, 0x79350310b12a14b7ea38e59b5d724921200075e7c57c67c77cb7bf74973073173473673874a74d74e7507c871871b75173b73d7537567116e140271a7054017083ff7267147273e97cf68f6c33c33c269c3f569d3c06b13db1c71d37c07cc27c, 0x1c70007923140ff0007307c87c77c67c575e7bf7cb0361c70ff7d17c07cc54c7cd79a2125d719e7c32264e903600079072011622600071e1fe21200079079371e7927202267302c42a20ff75e7bf62a1c530d2b919e2120ff000720790794722, 0x7c77c51d322f0ff50272319a31c72454b79a5d730f3582c95d93620007202c92c900072236235800079438430f00018352a4e81be2c40007901831830007907221352a200071e79319419400079072212a24900071e7921bb1bb0007207922af, 0x6b82cd3c06146820902cb2bb60408f2200003c13c577067e3d47724006b477354b5e934636336637f3c62002021f042c2fe3684535ea3c06823444523b82ff22056d2200004034844760cd3840007037043fa37b00075e0361c77307c87497c6, 0x7733c13ce3cf2206a22cd3f622000068f6c93c02cd0007c57c71d373074975e0360ff7c65027237c822f72454b7cd27c75f7627637641bb1c719a31c79a5d72494ea7c17a75b33627167154007137113c13c577067e3843ea3e55132263d4220, 0x6ff7003fa2200007c57c674975e0360ff1bb1d37307c75027237c822f72454b7cd1c719a31c79a5d724927c7c15132c437b4027a75b336271175f7627637644ea3fd7023fa3ef7167154007133e56886c23c577077268767a68b3ea3e03d66b4, 0x3c26854103e738468c0be08f06744c2cb5e93633644703b81f009921e4ab41200040309909900071f7954e64100002bb7e57e33c80007c57c674975e0360ff1bb1d37307c75027237c822f72454b7cd1c719a31c79a5d724927c7c15132c4220, 0x6fe4124283fe7024120007984133fe4280007047003fd4130003c87c775e7497c67307c87c51d322f0360ff50272319a31c7c127c7a75b33627111bb72454b7cd1c779a5d72495132c475f7627637644ea7013ee3fd7137144007163e66893c3, 0x5d72495132c475f7627637644ea2204127047004133ef7167154007133e56886c23c577077268767a3ea6f73cf7736b43d63de68b2200007c57c674975e0360ff1bb1d37307c75027237c822f72454b7cd1c719a31c79a5d724927c7c15132c4, 0x7047004133ef7017027167154007133e56886c23c53c17707726a468d67a4103f63ea6a73c06b83d46f82cd3f768b3d66b47733d24340007c775e7497c67307c87c51d322f0360ff50272319a31c7c127c7a75b33627111bb72454b7cd1c779a, 0x5e93633640654703b81f009921e4ab4e60003ee6b73d35d736336b37f5e86322b22f145b60639d4e40004c33dd6966813d34dc0006a56a23f54c30003c80670be08f44c2cb5e93633644703b81f009921e4ab4360007017023fe435000711, 0x7d544f45b26208809000071f4162ec0003c24103633643475113b81f04522b81ea2fa44b2b800045d44c4e62ec2b85e863353612c36352a4e83b81c02b800036336b37f5e82eb5110005d75e93633640654e43b81f04e621e1ea4ab46f0994e4, 0x7a75b33627111bb72454b7cd1c779a5d72495132c47bb75f7627637644ea35a1942204346fe4124353ee3fd4287987137144007163e66896c33c33c26856794103e73844364dc3c06b73d34e42ce2b86333242ec7e82832eb5c260209038d3b1, 0x7027167154007133e56883c53c16872203663f63c62b86265e82b22f22ec45b2375bf3b23ab6172b800036b3b82247e41f012e37252a4e81c04664623342b800079557d2200007c775e7497c67307c87c51d322f0360ff50272319a31c7c127c, 0x2374153c62ec1302b252a2b80007113637974353ee3fd42879871371436b4003b87163e66893c36853641f02244153c613052a4e81e31c045d3660003ee37f6265e82b22f12ec45b2375bf3ab3b16162fa0007115e936337f7977044133ef701, 0x760760002ec2833e15ce39d3a246a38d0002fa6c26b13d32fa0002ec3ee6b73d328351f5c21513b151c45b2592fa0007977115d75e936337f2b84353ee3fd4287987137144007163e66893c33c26852203643f51f02fa36b3663b85bf602224, 0x6893c36853e75e80902a221268e6963f508f2cb22060407c0760b94da38d0007113242ec7e82eb4357044343ef7167154007133e52f86883c568767a32738d3a245b0990a64df4d60bb2f80004030a60a600068807c0764da4e10bb3a2000403, 0x3f54d66770bc2624e27d507a2f90006c368907c0764da4e20bc3a20003c87c775e7497c67307c87c51d322f0360ff50272319a31c7c127c7a75b33627113ee7137141bb72454b7cd1c779a5d72495132c44284007163fd75f7627637644ea3e6, 0x22f0360ff50272319a31c7c127c7a75b336271175f7627637641bb72454b7cd1c779a5d72494ea35a6333242ec7e82ca3840905132c42a27bb2121942eb5e86022fa2f83ee3fd7137144007163e62f96896c33c038d3a245b2200993b10a63ab, 0x72454b7cd27c75f7627637641bb1c719a31c79a5d72494ea3847c15132c47977a75b33627117bb35a2f936337f2eb5e86023667044133ef70271671536b4003b87133e56c22f853612c52a4e81e31c045d2f80007c775e7497c67307c87c51d3, 0x1bb0ff7c77c61d35027237c822f72454b7cd1c719a31c79a5d72494ea35a19427c7c17a72125135b37bb2a22262c43627110902b82f84107692ca76b37f2f936332463309000071f5372f90007c57c71d373074975e0360ff7c65027237c822f, 0x75f7627637647c87c77c67c51d322f50272372419a54b31c7cd79a5d72494ea09071871b75173b73d7537567116e171040271a7053db4017083e67263ff6896c37146b73c33c27273c07cf69d69c3f509000075e74973075f7627637647c5036, 0x7921c51c500071e7941cf1cf00074975e0360ff7300907d17237c661827c7c77c57c17a72b82f80007c77c675e7496185b331c2b800079232322f00010822f1d300079072010810800075e0361c71bb7490ff73073173473673874a74d74e750, 0x73173473673874a74d74e75071873b73d7537566e140271a3db3f56b13c97407423620007300907d175e0361bb7497317347367387c77c67c573922f7a57c12f81cf30f5791c52fa25e3230007227935a262425e25e00071e7941e92fa00071e, 0x3667cd36200071f7954f136600073075e74974a74d74e7503661cf2f87513623620007300907d175e0361c71bb74975f7627637647c77c67c54ea2497c33233627a57c15791c52fa5055df22636600074375e74973075f76276376476868a684, 0x3ff6896c37146b73c33c27273c07cf69d69c3f538d0007300907d175e0361bb7490ff75f7627637647c77c67c536214637a24e4ea1cf36200079079414614600075e74973075f76276376476876a0907ac0360ff7c77c67c550272436276b410, 0x3d63de3e468d6810c141200004c0760e226307704d46141200040304c04c0003a27137144007163e63ef3c26893a20003e53ee3c16883a200074975e73073173473673874a74d74e75071871b73b73d7537566e140271a7053db4017083e6726, 0x7144007163e66896c33c36856793e74363f53fb2206a40764880bc2627d50c10c268c4dc4360004123c06b73d36f76c841604c0762ec37f45b2835c23b15bf6022374360003c84884ad0c44160003c868e6a53d36b74124880bc2627d50cc6b6, 0x6c23c577077268767a3ea4e26b47733cf3d23cc6f76a23e03f62cd3d46b83c06820be08f6042cb0c50e30cd2624d77d50cc0be0004030cd0cd0004030e30e30004884ad0bb0c52632620ca0c50003d63de68b4e20003c87973ee3fd428413713, 0x4160b968c2cd0007167154002cb00004c09f07645b0c500040309f09f0003c87c77c57c603638d7c175e7490ff50227c2495131555b31bb7307cd2c47972262120907a572438479a7d17ad7ac1c77c84364357044343ef7167154007133e5688, 0x68767a2637d53ea4e22622cd6b40ca6b86c93d40be0007973a22cb3e63ff3ef6896c37147043c34352207033f06853e72200004002cd6c03f06856792203c06b76c83d32200003c84123f53fb2206a40764880bc2620c168c4dc2200003c8488, 0x7c67c550272473075f7627637647cd0be4107693a276b6ad0be0007307cd75e2497490360ff7c77c67c550272427c0907d17ad7ac1c71bb38438d7a57c12125132262c47973a20be0c54882207133ff3e53ee7167156886c24353c50bb434770, 0x3fa6f74160000bc2627d50bb0cc4126b63fb3d03d66f941200047a4880cd2cd00074975e0360ff7c77c67c550272427c7237300907d17ac1bb75f76276376479722038d7c15131552c42b81cf22000036667876b76922000074975e0360ff7c7, 0x4e40004124367133e53ee6886c24353c50bb43477068767a2637d54e22626b40ca4120002cb4003ff7144360003c87163e63ff3ef6897137147037043c30bc3f04356856792623e77d54126b73d36c84160b90cb6966b60c23d668d4120003fb, 0x2207490360ff7c77c67c550272427c7237300907d17ad7ac1bb38d7c15131552b81cf3842c42cd4122b80004124e44120004e47163e63ef6c34e40003c84367133ff3e53ee7156b86886c24353d43c50bb43477068767a2633ea4e26c96b40c9, 0x7c77c67c550272427c7300907ad7ac73173473673874a74d74e7500be2203a22b83664104121cf04c4884842f871871b73b73d7537566e140271a7053f54013c92cb4367266b13e63e16896c36806b60bc0ba2620be00071f52b41200075e249, 0xc168c4dc4340003a24104e44367133e53ee6886c24353c50bb43477068767a2637d54e22626b40ca2b800075e7490360ff7c77c67c550227c0907307317347367382490be7393582c97a57c12f851330f2261555e00be00075e2497490360ff, 0x7c12f81cf5791c52122fa5052267ea2202c43a24102cd3844e42b87163e63ff3ef6897137147037040bc3c33f04352626856797d53e74346b74e63d30b90cb4166966b60c23d668d2200006b76c83d34e60003c87d50bb0cc4c36b63d63de68d, 0x7273ce26278a0fd0ba06d7894844be3c61fb17a2822c43b849843e41a1361566660be00079571f4142c40004030c80c800040306a06a00040303e03e0004030c30c30003c874975e0360ff7c77c67c550232372427c7300907d17ad7ac1bb7a5, 0x73473673874a74d74e7507c87c77c67c550272327c7240be32322071871b73b73d75338d7567576e17106784124021cf7cd04c32471a7056183664a73f54013c92cb43631c0c303e06a7266c26b13e63ff5363283e16896c37146806b63c30c8, 0x3ef68f6c37273c37cf69d7d23c06c20e22637d50ca26215600015675115600071b7163ff7537073f57566787571560004030de0de00079072212612600075e74937a1bb7c17b05054e91c51360003c87300907d17ac75e0361c71bb7490ff731, 0x7052cb3e640168f3ef6c33c33ff7147277cf69d3c06c267e4361267c804c0de6271560e22637d504d0ce26217a4d70882ce44f1560007e32630b50b346817a0004030b30b300075175375675767871b7187061567164023e63ff71a705714401, 0x7576783f53ef6c37277cf69d3c06b13e16806b61564772200bc0ba26215600048847b27c35a59a2200007c57c67c70360be7300907d174975e0ff14624e1cf13671b74a74d74e75075175375675767871873173473673873b73d6e140271a3f5, 0x74a74d74e7507c77c67c50be14624e1cf13675115638d0be00073075e74974a74d74e7507c57c67c70360be0907d10ff14624e1cf13675171873173473673873b73d7537566e14027052cb3e671b71a40168f3c33ff7144362fd37a7ad7ac1bb, 0x2200004e95130be15600071e7931a80be00073074975e7317c57c67c77347367380360ff0907d11d33620be7117392c97a57c115650227c3232f824935830f5132261555e009000074975e0ff14613624e1cf1560007300907d174975e0360ff, 0x3001c77a427850d2440007932782780007ba7bb15d7ac79b7120142822ce5d71c730000059b2ce2f82ce0007923002f800059b52f7a42ce00061d5d71c72c90007c92495d72820007c37c40901564e92201c50be54850d1c7244000793722244, 0x35a2b17c95634e400071e7941e11e10001261084124be0007123ce4120007ac79b5d63ce00071e20838d00079326c36200075e75f32800009072372172427c7ae5477be2203230007223523000007ba7127ac15d7bb7c279b0142442825d72c9, 0x51651600031c2821464f11c71bb5d74e930021251157f4e512d51600071e21651100071e7941d94f10007ac79b7124be4e41a22362585d854d14e35a4e559a7ce4e400079372023623600071e7931a21a20005ba1e114e4e57ce20459a50a4e8, 0x7113ff3e67137140b80c06896c30bc0b80003ef3f269c0c00007e32637250b80c06976893e73f26bf0b800026257d5c20003c80fd57d0003e63ef68956d0007117163ff5370004764a20cd52b0007113a23a20007ba7bb7ac79b7120144e4, 0xb92b80003c80b90b90005ce4e66170004e64344e60005ce6146160006797d54dc5ea0bb7725f34e66046b62ba33e6140003c80cb60400067f6803e45f30007d50c25ea00068c67969c69d4c34dc3dd67f4dc0002627e32635ce0005c20b80b8, 0x1bb4ea1564e936221238d51654b7971083a241052b2b84a762b04c2ec3230004a762b0cd62b0004a70de6270c54c52915bf4c40a662b00004c07645b6270007973a24107112b871653756d3ef0b87147137037043c33f04356856793e7616617, 0x7cc62b54c7c32127cd4e92440007ca3235d762b0007937222533230007ba7bb15d7ac79b7120147c22442493235164e97c42ce2783627be2440001c50be50d5160000110142443002497ba7127ac15d7bb7c232332876276376409079b7111c7, 0x74974b68200075e64b67867773868100073075e64b67773473667800000a74973367700074900a00a00073073164b0007ba01401124401715d7ac79b71227c7ca3237cc62b54c31c1947cd4e462c0007ba15d7ac79b7120147bb2447ca323, 0x3c23e77cf69c3f53ef69d6c36f33c03fa6c26b16e26f43d96a20007707713bd3c368f67c3e93f26bf6a200069f6a273c75469f00073973d6a200069f6a269f00073b7396a200075473a69f00071873b75370540273d7566e168e00068274a684, 0x7202d82d800074901201200075e0150150004f11464106e200074975e73073173473673874a74d74e75071871b75171173b75373d7566e140270571a4362cb4015377267147273e97cf68f3c33c269d69c4c36a40004014026a268b3e968f, 0x7566e140271a6a24017267273e96c36a468f3c06b73e33c701715d7ac79b7127c331c4be4107244e419454c6f41e114e4e86f400000e0150120172d85fe2b12336f400023610e10b2330007927907207932af10b23350c10b00079072010e10e, 0x68e2cb7187113ff71471b75369f7566e140271a6a24017267273e96c36a468f3c06b73e33c701715d7ac79b7126e24be4107ce7244e43625022f861c3002c92046f42440006817ba01401168474d74e75024468e2cb7187113ff71471b75369f, 0x6ac0007113ff5377153c46a200062c68e3c769f0004e46aa72568e0004e47256a862c00077a6a94e40007706aa6a86ac3c74010007ba7ac71201401115d62c2447cd7bc1cf7bd79c7c00ff5025961462440006817ba01401168474d74e750244, 0x5fe6fe00019435a59a7000006ff1be2b15636ff00079c54c3005d66696f425859e6ff0002440167ba79b7120140112d85fe2b12336fe0007121426f90007227947901221425d71420007207922aa6f40007ba0111464be6e100010e14e12d5d8, 0x72600019479a59b7190000140112362b170750c0ff70800010e7067070002362b150a7060006e17ba71279b7ac2440166ac0140111a21be1e110b50a6f47663006f97c431c6fe7050002440167ba7ac79b7120140116fe6ff1947005ba6f4236, 0x79a59b6577ca3237cc14e1e151923625855173b0000ff7331a21e15a07ca3237cc62212d51922a7ad54c73400079079379272010322a2a650822a0000ff6f47ce4ef10e12d14e54f6223007330007207922a67310001a21e15a072700035a719, 0x7266f47ce7331be2b155e7330000ff7266f47ce72773355e73423610e30012610b6f97197330000ff6f47ce55e76623610e7ac50c4ef37a7340000ff7127aa73171950737a7330000ff73427c72773335a7197190000ff73435a73b734000194, 0x78875100068574a3f23e667c6be3bc3e36b774b00068568b74274a00068f6893f974200071f7954f94f900062c4e477b7400005e86322b173d0007056e17ba71279b7ac2440166ac01401128262b70873350a25854d35a2c963230073b0000ff, 0x3e674a7567cf6797560004e44017256a877b77d3be77e3c43e76b67833e478078275600040069f6ab7514016be6f678a6b63be7530004e44017256a877b77d3be68e3c768f6893ef3f26856793e73d66f16ca6c13ca6f56f63fa6f600062c4e4, 0xf33d36f27d00007c55ce0f40f40007c70f36e07c80005ce0f30f30003c80f30f30005ce7c77c70007d50f47c70007c50bf7c60004030bf0bf0002637c500075f77578178900077f7757750006ba78077500077f77d75f00068e4e47256a83c7, 0x5ce0d00d00006c06af0cf7e50003c80cf0cf0004814800ec0ec0004030ec0ec00071f79550050000040069f6ab72574062c68e4014f974b7cf3e73e96797537567837893be6b66cd3e47d27d400062c68e7c67d04904930cd7d20007c80f4, 0x3ef50067c6890ec3e96853f07ec47e0ef7ed3bc3bf6c67ee0e76f27ef0007c55ce0e70e70005ce0e67ee0003c80e60e60006b16c23da7ed0007c50ef0ef0004030ef0ef0007e53be6b67e97eb3bc6b77ec0007c55ce0dd7eb0006b66c60d07e9, 0x3a275668f68974a3f23e76797837893be6b66cd3e47d27f148e4807f27f30005c20ee7f200004c07607704d4617f100071140162c69f6ab6a23a27147136ad2cb7567f000024469f6ab4016a27132cb7144007ba0187bb72562c68e7117d43a2, 0x3e64fd0a607c46f7f70007f66856790ce7f60007cf3f274a67c7f57f60005c20d27f500068f6893f67f400071f7954fd4fd0007ba7ac71201101431c79b1c75d71bb62b28214624469f6ab4016a27132cb7144000187bb72574062c7117f03e6, 0x72179c76635a73d7f812d7f80002440160110147ba72372141231c27c79b7ac71279c19476635a73d2585bf1e159b1bb2821460182127ae72469f6ab4016a27132cb7147bb7257117ef7f34fd5007f40ec3e97f67f747e7f800068574a07d0a7, 0x8e08e0007ba7127ac2440161e154d62c79b7112272ec2a330630137f56636a3a26246033ab6030007955665660007e822722700079372023c7fa0007923303300005132782935bf50f14e7f90007932932930002440167ba7ac712014011723, 0x5243e5ad4d24907f509d5ad0007c509d09d00072b72d7fe0002ec30a3010525c04d249038a0997f545f5817fc7fd0007c57fb7fc0004030877fb00079558158100008e08f03a03b46908e0003c803b03b00040303a03a0003c808f08f000403, 0x8004908044d27f55ad00069f8044d42fe8040008054d44d40007e326380500080143e44e8028038040007c58038030007e32627fb08c4638030005ce7c506380200062c68e38a1d27ff42c7fc80100007c0a67ff80000072f45b7ff00030a306, 0x5c20810810005c20570570005c20ab0ab0004d24900cd8040006f63f27fd0006856793e93d66ca6f600040069f6ab75162c68e4015ad6be4f978a3bc3be6b76b63e36f667c6f05ad00069f6ab62c08e68e3ef67c6897fd7e82722757fe5ad, 0x6b66cd7fd3e48048067c83e33043040003d32de8093043d054666116c1d28080d84923040008054924920006066c21d28080d80aa47e8090007c50aa0aa0007c50d80d80004030d80d800080740d8080007e326257d8070000ab057081460806, 0x160111467ba71279b7ac01431c62b73314e01829350a2b133079f7fa1e17bb2827f97a74f169f6ab4016a27132cb71440072574062c68e71155e54d2d85d75633001bb59b6035f808e5ad7f03e63a275668f68974a5663f23e76797837893be, 0x3c87e308826306006146680a00071f4214210004944904930cd4940006890ab0570ee46049480480904c04d4614940005c20888090005c208a8040005c20ee0ee00068f6890ee0ee0005665ad5ad0007bc4014154071925ad00057d566000244, 0x3c81c92242c42627d50fd01a7fb40643818d1ad34d7e645f41a0b77e77de4564057dd15c7de0007e326306180c3c62241c92c445e15a1eb80d46d0b380d00037f7ff47046f7fe44541c26680d00071f41c41c0003c806080c00046280a80b000, 0x1cc81200044d44626413b4088110004381ef1cc45f81000040305f05f0003c87d57fb80e43d06206346580f0003c87d50b60b747380e0003c81c980a2627d57fb7de1aa43d0b60b74737de0003c880a2620fd1c92242c47de41940618d7de000, 0x47408837d2624737d50627e701a34d7dd4560200004037911591ec4050fc0b540f11c0007de2242c41aa80f2624077e308818d7282634394211ab05f41b43f4430b30b581081181202013b46b4531cc11c40d020000790794020020000404424, 0x207d508b7fb45e7de0b60b71eb45f47244e7e62662ec4487e823d8100003c82242c40fd40618d7d508b7de1c934d45e7e60b745f7de0003c82242c40fd40613708b7d543b4641eb06345e7de0003c82242c47de02041743b18d1571eb11c45d, 0x40805f46e4270b515c4478140003c87e32630892242c481143d45e1aa26913a34d05f46e4270b30b581347244444215c29f4088110003c87e32630b506045c8130003c87e32630892242c41eb45c4720611ee46046740413a15c4278110003c8]
private def sub_c_0_1 : List Nat := [0x43f0b30b57ff43b0880601c946646744202f81500079372202f02f0003c80202242c48102627e30882630898118141eb45c06006146046713a4194271aa26926a43c40844701f81000079079401f01f0007e32632242c443d45e1aa13a26a34d, 0x40944a15c0200003c88101c90202242c47e30882637d508945c1eb0b544f47546013a05f4072ec4211aa7e823e8158150003c82242c47e326381505f06143b17a1571eb4498164613b808981500008847447502f8160003c87e32637e872b72d, 0x49400069f6ab72562c68e7c64967c70f36f27c700072574a5ad49403a03b7de4940005c27de7de0001b718d7e442120180b13a80d08802043a7de0003c82242c40208101c98152627d50627fb0637de45f4641aa0b77e713726644642444129f, 0x7de80f0003c80b67de0005ce80f7c70003c804e04e0003c807807800024401614e69f6ab4016a27132cb7144007ba0187bb72574062c68e7117f03e63a275668974a3f23e76796cb7837891f13be2c46b66cd7fd1693e44947c64967c77c83d3, 0x1f13be2c46b64956f20090f44904930d00090007c63da6b73bc6c46c61690e749549500007804e45d8103bf3be7ed6af0ef09b4908100003c809b09b0007ee8106c61f178a8100002c407804e7ee42a45d3b87c780f19260541511a8100005ce, 0x72575162c68e71130435a7262c91c71bb4945004fd7f43ef3e967c6853f00ec0097f549581047e4600520538153040005c217a8150005c20508100005c207b4950007257c68106c00091f13be2c46b66c14950d06f247e0ef0090007c67256c0, 0x830004007255004fd7f43ef0ec3e967c6853f00098107f549546047e4948160520534688170005c20b58160005c20b34940000111467ba71279b7ac01431c62b24401673314e01829350a0be1e17bb2827f94f169f6ab4016a27132cb714400, 0x72575174062c68e7110be29350a3302b130452f1c71bb5d756330035a8177f03e63a275668f68974a3f23e76796cb7837891f13be2c46b67fd6cd1693e43cd5333255a763318f2723632ec3b804c08313448148047f0ee7c87eb18f0003c8083, 0x3da8196c73cb8180006f16f56f73f58190006c45c00c92724c58180003c80c90c900048e4800ed8170003c80f60f600059b5a17a430400024401614e1e17ba79b0187bb01114601431c7127ac28262b7f97334f169f6ab4016a27132cb714400, 0x28262b7f97337a74f169f6ab4016a27132cb71440072575162c68e7111e114e18f3041c71bb5d77f34fd3ef67c6893e968b6853f08107065632120095000ec0090003f04fd0f68177f549581047e0a681807804e4668100006c08183bc6b77ed, 0x18f1e114e55e54d2d825856350a1bb33050d0090007ba71279b7ac01462b2822440160116025d82d81c725812d55e50c1be18f0007ba71279b7ac01401131c62b2440160095bf2362585d80090007ba79b2440180167bb01114601431c7127ac, 0x2cb71440072562c68e7117d43a23ef8106894904933e96853f07e53be6b67e97eb3bc6b77d40000a607c05245b8100007202dc7f300072236c7060007943ae3ae0007ba2440187bb0167ac79b7120140114f114631c28262b733009194278707, 0x163307ba7127ac1e154d70614e3ae01179b01462b7332824be69f6ab4016a27132cb7147bb72562c68e71155e2d87f35d75633001bb61c52f6035f808e7d47e58068106894f93e974b6030004904937f67e500001614e1e169f6ab4016a2713, 0x5c27d47d400005f0614687d40000117ba4be2440167ac79b71201462b7337077006035fe6022d860300024401614e1e10183ae0117ba4be71279b7ac01462b7337077bb2827f954d70625850a3306032045632d81c7412623300603000244018, 0x68568b0ed0ed0008184fd4f93e609f74b6890a07e50ab46080480946f7e50003ef0520a668945b3e90a38096854600a77d48180005c20a30a30007f948047e7f68170007f73e96890ee3ef0ab0814fd4607e54817f900009f0a07d47e5000, 0x8180007f948048b7f67f90007ca32354c7ef0002440160146037c46fe14e1e17c30117ba4be69f6ab4016a27132cb7140187bb72562c68e7ac79b71271135a2127000ff7ce6f47663007ef8176360ed48047e7f67e50007e54810ee0ed3e90ed, 0x4be6037c47c36fe1e114e7e57ef70856354d1c725851650c7f98198104fd7f075674b7cf3e76797837893be6b66cd3e47d200900024469f6ab4016a27132cb7144007ba0187bb72562c68e48048b8184fd5007ec7f43f03e96858190007f00cd, 0x6ac0140117ce6f47664e51267e50007ba71279b7ac2440166ac0140115d82362b161e10b35a7086f476630054c6f97c47d20002b123670759e14670800024469f6ab4016a27132cb7144007ba0187bb72501674062c68e7ac712014011711009, 0x2586035111be10b50a6f47663006f97c47c34e90090007f80096e17ba71279b7ac2440166ac0140114e54f12046034e87c36030007f80096e17ba71279b7ac2440166ac0117d21e17e57074e554d4f17007d20007f80097ba71279b7ac244016, 0x4fd4f97567837893be6b66cd3e47d000900068574a3f23e667c4fd5000ef07c0a60ec7ed45b3bc1603bf1225436c60e75430007c57e612200071e7227207901fe4f312210354c1030006e17ba71279b7ac2440166ac0187bb0140117f80097d2, 0x7120140110ff6f476630000923625854d63635a0090000110147ba6f47127ac7663007ce0ff31c6fe7c37050096e179b2440166ac69f6ab4016a27132cb7144000187bb72574062c68e71110b10354c35a6368178195437cf3e73e96796893ef, 0x4000187bb72574062c68e71156354d7ef1c72585167f98198104fd7f075674b7cf3e76797837893be6b66cd3e47d054300001473b7c40090090007056e17ba71279b7ac2440166ac01401131c00970750a70025854d0090007052440167ba7ac, 0x3f03f23e667c4fd5000ef0ec7ed3bc3bf6c67ee0e76f20ed00040069f6ab7257404017cf3e73e96796893ef4fd4f97567837893be6b66cd3e47d060300001101431c6fe7c32440160092b17056e17ba71279b7ac6ac69f6ab4016a27132cb714, 0x5430000097056e17ba71279b7ac2440166ac69f6ab4016a27132cb7144000187bb72562c68e0140117117c331c6fe5432127007ce0ed48047e7f68187ec4fd3f03ef68567973b0ed00068967c3d773b00069f6ab72562c68e4010ed60368574a, 0x7330092b16e169f6ab4016a27132cb71440072562c68e71181925854d7004f147e8187ec4fd3f03ef68567973b7e500001401156355e2d87d20000110ed0142440167ba71279b7ac62b7330092b101833070570056354d2d81c7706412623300, 0x6890ee3ef4814fd7f17f90008067f76893e97f80000110ed0142440167ba71279b7ac62b7332820092b17056e16ac69f6ab4016a27132cb7147254807e57f647e48b4f125870054d7e50007ba71279b7ac2440166ac7050140ed28248001162b, 0x54300068574a3f03f23e667c4fd5000ef0ec7ed3bc3bf6c67ee0e76f20ec0007e57ba71279b7ac0140ed62b2822440160092b17056ac69f6ab4016a27132cb0187bb7257117f854d35a7262c97f968574a0a70533e64fd0a60524687f80003e9, 0x6cd3e47d05430002440160092b17057ba7ac79b7120140110ed62b5436fe6024f11c77d27260ed0007ba71279b7ac0140ed2822440160092b17056e16ac69f6ab4016a27132cb7140187bb72562c68e0117113ae5434f17d22127e57f80ec603, 0x2cb7144000187bb72562c68e0140117117050093302b10ed7c42041bb7cc28272650d54d18f29354348d47e7f68187ec3f06856793e973b7533ef00900040069f6ab72574062c68e4018104f974b7cf3e73e96796897538067567837893be6b6, 0x71200979c19401427c79b72372141231c76635a73d2585bf1e10187a77ae3041bb2827246e16ac69f6ab4016a27132cb71440072562c68e71148047e7f68187ec4fd3f03ef68567973b0ed0006e17ba71279b7ac2440166ac69f6ab4016a2713, 0x147ba01171171279b7ac24440169f6ab0180166a27257bb7147132cb6ac6e100972372172479c27c7ae76641219435a21231c7a73042c973d2821bb2585bf1e10ed18f7f77f900900069f6ab72562c68e4010ec60318f0002440167ba0117ac, 0x90147ba4f319435a7cd4e811e6e12586fe51c5577ca6e10002b110e5086fe0000140115755783006e10000900140117c924937a5484e511e60300079072211e11e0000090140114f34ef37a2440001e114e4f318f0007117157143ff0ed000, 0x79371e75e7496193951dd3142af24e5481902af0007927206195d32af6190007227935a562a25325300079479379271e7495d21d939a1901b05997e500079471e5d25471d91d900079079413e13e0007ba35a1940090141c77ca507705000090, 0xf500078777b7f90006893f20c07707257716973bd3e76bf7f80002366fe7f70002447ba0907cd6036e14e870501913e11e21225355831400072072279479379271e75e7492b923c2dc7e53523575d31dd5481901b02532af253000794792720, 0x55169700071f5205200007ba79a35a1940090140118178197c37c92497260ff5352b15512588065bf80600000901450751c4881c72362587f155181900000901401127c7ca32351923625855181700071f7954f64f60005c20f50f50004030f5, 0x906e17c937a4ef19435a7cd5572366fe6970007113ff7133e96893ef7977147f87f93e76977250ee7cf0f50090147ba0110187537f07567836cb4f678919435a79a2120c980614637a7b081948127c7ca3237f67004c50ff28a5395202b1258, 0x520534618060006e15516e100000901401132330050754f0ff1087215066e10007113ff7137140147ba0113287cd7627637646036e179756d3ef7687036923f06fe6bf3bd6030007707716fe0007113ff7130090147ba0113e96893ef797697, 0x7cf3e74fd6797f07567837893be6b66cd3e47d00ec0007202d32d30006977113ff7137140090147ba01119435a79a6036ab01672568574a3e67f78067c37c924937a5518172585bf5085436030000097ba19435a7f74fd7056e125807c07d508, 0x24419435a0167f779a0140117110ec7c37c924937a5518172585bf5085430ec00031469f2446ab4016a27132cb6037144000097ba19435a0167f701821272574062c68e79a0140117117056e125870650851c19e8177f32d32261465fe0ec810, 0x51c19e7f34aa7f68187ec4fd3f03ef68567973b0ec0000ec31469f6ab4016a27137144002cb0097ba24419435a0167f772562c68e0140117117c937a4ac47e7f68187ec3f06856793e973b7533ef54300031469f6ab4016a27132cb7140097ba, 0x6516030003233005972aa31c5430007927206185d22aa2aa0000ec7ba10e12d2446e135a7315633140001947aa5632440000090147ba01171124419435a31440168e62c69f6ab0180166a27252127f77147132cb4000ec5437054806e1258706, 0x76376400956d68976876a4f43e976b76c76f76d76e81000069276f76f00071f7954f44f40000140115f45f731c80600009075e7495431c70ff69724e54300074975e31c0907a72535f86970005436036197a331c24e5430007941c62aa39539a, 0x3d16b781a0e80ef07c07e0c83b847b1f50ce4b28190005c20c80c80003c807e07e0004030e80e80004ac4aa0ce0d881a00077a77c4f476a6926938173d581900076b77d77e7808170006937876930007113ff7137973ef0140117ba016328762, 0x4352445637316e10090e80ef07c0c837f47b2d50ce5724b21f881b0007113147973ef3ff7137147033f07ba0160905577cd8103c36853e96c36793c27044350117bc7bd1cf01954311e1d32445637316e101432876276376400976a4f481976b, 0x5ce0dd0dd0006797d50e20cd81d81e7726803d633e0dd68768d2ba6b73fa3cf6f70dd0003c80c181e0006794dc5f35ea81d0007c50d10d10000cd0ce67e81c0007113147973ef3ff7137147033f07ba0160905577cd8103c36853e96c3679704, 0x81b4ac4aa81a0de81c7eb0d10dd6806b66c84d33be3cf68c4dc67f0d53dd1315721fd1192d54064987e87b01843fa41d28513100071f41d41d00071f5103fa0008054051fd0001f81fd47d4f512c13158a1310003c80d50d50005ce6043cf000, 0x4aa0cd0dd3664d312658136a5801f85721fd1197e402021e4152c41871f80008197113147973ef3ff7137147033f07ba0160905577cd8103c36853e96c33e76793c27044354000117bc7bd1cf01954311e1d32445637316e17d10ec0093d16b7, 0x7bd01954311e1d38067ba2447cd5637316e17d17977113ff3ef7147137037043f04358103c36856798191311f83c207c07e0a60a84701310003c80a80a80004ac4aa0ce3c20007113ff7137143f03c36853e93e73c23ef5570ec0090110f44ac, 0x46006008846437f2bc51000056640c4dc0005ce08b3cf0003c808b08b00037f7ff7fe3c237112f1f046f2c441d14f1a941c3c200037f7ff7fe3b84703b315044446f41d12e1a97e43c200007c07e0a60a84701f80003140160905571cf0117bc, 0x11844b1580b547581d0003c808981b0005c281981a0001f07e326318d1182c47035722244083c613b81900044b5720b560446043f26b70300005f0612ec4612646040007e345011b4085102ec7e823d5720007e326344b0b52bb0b445005f46d, 0x72b00013a7e32632bb08982005f82141d4187e872b06072d45c72f0b50884600890007e413a2c41a926941c43d44329f40811b15b44e8210002bb2631b74210608200007e326345c4210b505f46081f0007e326311881d70357213b40881d000, 0x3c80b40b40005c203172b0007e326381b81d81f80c06146072b0b544b2bf46713a13b41840440803172d0310007e42c40b581345c4182bf02144341c29f72d00071e7930210210007937220310310007e326381b81d81f0615722bf089467, 0x72b03108913213b81941b82126b8220008074088210005c205f8190008078200890005c20310310007e326381b0310888191f05722ff81f80c0612bf08945e3c62241eb2c446f15a0b346d0310007e326345c4174210b40b505f45943f24181f, 0x7e37d526308808a1f082340c3c670357213b4085720005c28248240007e37d526308808a37f1f03b882340c2ff11844c0b446f45c0b380c0612bf46246e72f15a7fe41841c1a98240002240203b882300037112f1f02c42244153c63cf4dc81a, 0x81982c82d00080582b82c0001ca2bd40e82b0007e482341582582956c5710d082a0005ce82882900057d72901a8238278280007d536e0638263c64657fb8270003c80628260007e48234150898194608248250008248258240005c2572825000, 0x40302d7d50fc4111174220624232be7dc72a0b71580b643b7e002908744844e23d0290002628287d580e44d36e13843d45c4647e62ec46a4617e80307e740944e1592fe45a82e0007937220300300003b837f82a18614f12e45c1f01c8462426, 0x1507e445d4748231c84154114220004118244110008050874110002628287d50877e482382742b08c0fc80e43d0870007d508c57d4214067e62674640fc00026282857d7d518d2c482e08c42b44d2247de40b44c02908700071c79171f720793, 0x4651b77e682a00018556c7e441502056c0005c280a80a00072a7e482a02056c4155710001851507e444c02011a56c4dc5710d056c0002c47e482a4171521a941d4207e823e1ab42d82a00014f12e45c72a0001f84aa4ac3c23b28223b882d185, 0x80e8308262be43d8317e84307d78320004514522fe8310004651b746633d83000057d7d540b82382701a42b43008c80e43d82e40626744b4502fe44f42d1ec82f00018d82e2c482e00013844b1ea11c47482e0007954304300007c582a82d000, 0x4dc72b83500018614f72a44b8333cf7fc47283444d45e2bf72a0005ce7c50b783400057180c4268330005c206157100057180a7fc56c2c482d1c87e440b8322be7d88317e856c0005ce83283200082f8287d518d83208c44d7de02944c832000, 0x3140160900197970ec7ba0117112445577cd7bc1cf7bd56354373111e6e11d38061312cb7133ee7024357017041f84ac4aa42237056c13100056c37112f2c472a7e40208353cf40642b1a983641883756c0005ce8268370005ce01a836000415, 0x8726282857d7d580e44d36e13843d82a1c840b1f04372be4517022c01192fe41b4057e843002241d02200071e79302202200026244d36e43d7d540e45a1ef45f4727e61cd1592ec41b0307020008054096e100080540e56c000702428422000, 0x41d1a982f00079542e42e0000b40b547482a0005c27028280007e326380c0614667020005ce82f1320003721321f082341582456c6e10221ab40608700080502202200026282857d7d518d2c402208c42b44d2247de40b44c02902200018d2c4, 0x2183b0007e326382a43b82f2c483983a1ee1ed46b4574742bc17a83900045e4751cb17a46605f83a00044b43a83946b4571cd2c246783900043a7e31ef83846015b05f4088208390002ec8202641383c682000047543a1ef8380002c47e842e, 0x44d2fe1ee4570210002c47e326382a43b44b83913b1382674087e40212240210002632c482a45c43b82f82005f46046683b0b303483c45241d2fe0214577e41ef13843a0210007fe2647ff83c0007207920340340002c444346729f13841d7e4, 0x5f57242d44f4664670b506044b43b2674074431381ab7e45720007e32bb26308808a37f4502bc4654640605720005c20210210007e326357282a43b82f02140d4042fe13b11b4530210007e326382a43b82f2c444b7d502140c2247e4138453, 0x83b11083f00010f12e44b42983d82383e12e0004157fc1328292f343083183e0005c282a83d00037f8222f208742d44f4522f311083b12e1f044b1ec0870004527e48234151324dc8280890218398302c183b0005665728390002627e32bb263, 0x8708700008737012e37112f2c484110f44b42922411c4158351583cf4750870002c47e42248353cf40642b8401a98374188410005ce83e8400007e245e83e00008737012e7e482383e82883d42181946049483f2f32f545212e0004542f2452, 0x57d8437e440b1580294588448452ec7e643345f37f7fb8430007e823d84500044744826684400026257d2240202c437f7e018d4061aa82b4674432688430003c87e07e00007d57df0b78420003c87df7df00041542b11112e0007974223fe704, 0x83415884346b44e4672c32c30005ce84284300080582b82b0002627d508b44d0b742b84382b7e41f01587fb47282b0002627de8427d50b757d2240201eb2c437f7e047218d82b7e640646743e1aa26b44382b00026208b44d7de8427d50b742b, 0x4090b701d44a01d00079079401d01d00081b4152240202c437f1374064211aa72f41e7fe84900071f41e41e0002637e32628472bf40b84800001a1c98470007c58468460007e37fb26208b44d7de0b784245f34d7e684600011182b44d45380f, 0x29f40844701f84a00008b83e84900041537e81b2637e326201d44d7de0b784234d4197e645f7fb37f72f7fe7d71377e44061aa01d00081b2637e326237e41583e0638268488497e41372c47d84254181b77e87fe1ac26672f43b4407fb29f45f, 0x2f0002c47d884c7e81ac2f141844e1cb1ee45e84d00056640784c00012e02040b2c384601d84a84b2c30007c584b84b0001f07e37fb2624374648491cc84b0002bf34d4192408492627e305f08826342746746080c2690b30b541843c442444, 0x40c26381b18d2c42241f042908802f45c80c0614184264601ac11945342d84e13b4044084250231cc44302f00071e7930230230004374721ef84e0007e326381b7d540c18d2c42241f00884290b515845a46044d11905f2ec7e823e42044a02f, 0x84f0002627024154071ed26783a4070007d884d7e88082f184d00012e1871881112c444d4081ed4044731ee80e0008074044040005ce80e4080002f62f74512c300036f12f37384112e0202c381b43784d11102f0610005c202f02f0007e37d5, 0x85400036f0612c38501304150207e485140840b85234d02d12283145f4568530610007c57e78530005ce02d02d0005ce36e85200082883d84c45c43b2678510002c312e80e44d85040885000082883d45c43b84d11044c42a84f850000566407, 0x2040b7e402384a01d84b40900080502302300026257d72901a8267d506318d1182c442541822411b1a93c67fb45045f42c0b78381394054094260231ca44002300006180936f2c340844d13085241534d0201227e440b45f02d8534514562f1, 0x7d87dc80e40b80482802180e00082612f3732c42247e41f081b01d40b11144d80f8340294588540005ce0290290004153c613082600036f06180985412f37312e0207e440984644d82b80f83415845c44e43b57d06100084426684541d57d000, 0x6137f8262f18543b880e3741304511107d87fe72f46234d1cb0610008231f07e43b837f80e1ed47144d45e1111cb46272f7fe7d815785585312284846b80e0008048288558550005c283a8550008231f07e43b837f45d44c1cb11046372f7fe, 0x7b02124e98260007300877d111e75e37a1461081262fd1cf5d67aa73171261c0ff7ce50754f57f3237cc6362b179d7b02124e979800075e37a0901461081265e15d21cf13e5752044e810e79d7b038d4e9087000797087701413798061061000, 0x11026744c45115785443b8048288560005ce7c508c8540003b846234d1cb7980007b037a14608779882611e2202047247ce38d5964e97bd0870007300877d111e75e37a14610812654f57f19479a35a7cd5d661c7120ff5073237cc6362b179d, 0x46a0321382674060fd00037f2f18564151871881114dc85285444e45140885343d45b7ff0327fe13826741c05e0005ce03203200040379103205e40a40f0fd03200079571f41441a42526a03246403200037f8237e41f013879872f7fe7d841e, 0x44d0fd00005e0fd0207e440f4147fc85240b2c340834d12202d45f4518532f145605e0008098514140000207e41871881382c440a7fc7c74371ac1ad41f40f00082482883d45c40a00005e4151871881114dc4307fc7c78522f144e451408853, 0x5e12e82380e7e40fd80a80985083d45c40f7912f61108570211887dc82126405e0002c480a80983d45c43b84c2a07d884f7e826485644885700080785685600044d4531ee2fe40d85600044c42a1ed79100044d8552f642a40f0007fc2c3408, 0x45884d0005c280e80e00045c0b40b580e05f46046d08837f1f02fe1eb45945a46e2c180e0002ec4617e80882fe44f80e00046041b8164942414447e823e40f00044d81b1102c41ed2247e41f042902f8097dc84c84d7e82641ac8564480fd000, 0x4401cc0fd00034d4678198570001ad1aa8501eb45e1c91cc44085000045c44b4472bf1ee45e85000005e81b12e44d0fd84d37f1f02f12241eb8082c41ee18784c1aa1ad4470fd00044d0208097e442945311940f8195712ec45c80e7e83bb856, 0x45815882b57d43b0fd0007e48341f08467fc15847285a0002240202c437f1102f145885900012e8492f62f711140984801d37f1f046122472f4317fe85041e8580005ce84984900012e05e81b0fd2f711180884c1ad8501f042980924084a857, 0xdb00079542f42f0003cf37e1f080983526944826a1ad43785c00084c1ad82157180c46044115c1cc42785b0000b481646044f4498192ec7e823e85900011102f85800080840411211200005e12e0fd85844d80f8348597e485a40b02913701d, 0x7147130f62cb4003fd0ec0090147ba01185c1ed3bb2c445c47218111057180c26a42f4424414472f129c8081cc34d2b249f30072351a1947ad5833bb00084c58c64249f48c28649f00056649f49f0005711f080958c0470db6426420005c20db, 0x5e0fd3cf1127113ee7147130f637e2cb4003fd3fe0090147ba0117e41f042980983585884c2691ad85945c57180c84a85b4604424184413bb4474941811cc29c45634d2b249f30072351a1947ad58329c0003cf84c26937e1f08098357113ee, 0x110190160140ec06108779743505e0fd3cf37e11229c3bb41584c0201aa1ad26949f0b41eb81643c80c4614408191cc46e1120003cf37e45c80c5712694181874150201c91aa1ad46f4474941ee46e49f0001871112c44dc2243bb0000ec, 0x5c272d6420005c270358c00049f4154dc13a02a49f00002a03182113b02a00081b24226926a41d4184507e880c11802a41702a00079372002a02a0002243bb2c413a49f0002240201aa2c437f18541741c1c97fe34d72f3bb0007e442910f29c, 0x3cf64282341510f02282e7030007e440b10f64200049f6424154148518238041f049f00049f82440a82883d13842181946049483f2f32f545264200037e29c49f84c13a2c42248354dc80981a03108913b81940482158c26b64243f49f000, 0x11345285800001a26205f08846783f0001ab26843a72d00064282341542b82970300049f8528543cf40843d6428238364302f256c7034060fc2672a01ab1ca40e4422f31c842a49f00080540e40e00044b4502fe40e45a1ec40e0005ce0fc0fc, 0x80d80d00081649446f85800081b83544f02081649446f7030007038587e429c10f80442e83d2f245345244f4947d44664672c110f0008234153c682480a8582ec8157e844f2f285800082341540a82483d3c680a43b72d42b83f81946641b2c1, 0x7e67de00085d37f3c62f256c45344f8471ec45c85e0005ce8478470000207fc42b43a8498024642bf1ca44b4601ec85d00049f10f81b29c85d2f237f02080983529c00081b29c7038093c62242c41101858584590b445c80d84c3bb85d0005c2, 0x7c55ce0f80f800056c1fd11385f00085e01d7e60207fc42b43a84902380283784140645f2661ab83443c6e144247501f1ca42485e00037f3c62f256c45344f8498471ec8027de46b4718537e60005ce7de7de0007d50b77de0201eb7e046b, 0x44142118129d33486158d86249e48c2860f80008027eb0496418620005ce0490490000090147ba01130072351a1947ad58386100040684983780285f8601ec2bf11344b1130002682666e14421131ca56c11300045f40646442426815c6e1860, 0x70149f10f29c64285e0f83c62242c41854061aa11384945e41982b7de0f800085f4061ab6e11aa8021c97de42444d44a13c1131130000ec85f85e7113ef7162cb7130f87150207fc41542b84902380283740645f8341ab11344a43f2a01ca418, 0x7a850561c7a30f80005525df2fa13100072279479012a14b5d312a0000090147ba0111122d81c77ca7051131317d20f811200055e4f310e1310007aa7315071130003141310f81120000f87990f80000110190160140ec061087797112413704, 0x5063001085db1120007ba2440110ec72400901424937a55125812d51911200079a7000f80000140ec1127c92490f810e12d5510ec0000141122497c97c37ba0110160190f80905577cd7bc1cf7bd56312a7312d37d111e1315f82a279f7a27a7, 0x62c3c17132cb7147407ba7ad0117ce7244f10f80093e73e914b7f075678378931447b48781849e00029d0943140003c80940940003c806c04045d29d00069f6897533ef14b0007ba0110ec7ce7244f10f80090142441124f356318f12d731551, 0x7ca4f318f11312d5fe54d5db7ad1265074000902fd49e1120005f414e1e15634f37c949e0007ba7ad0117ce7244f10f800971140168e62c74069f6ab3c17257147134002cb49e68574a3f03f23e667c4f477d31447b4877f57ec40000071168e, 0x90147c924937a75350673154c7d112a5481cf7560007aa7ad54c7530007ba0110ec7ce7244f10f800901411210e2362b16421120004007c337a7194ef50a7246420004f37cc1bb50c4000007ba0110ec7ce7244f10f80090141122d81c77c9, 0x8611cf13e4e95022a222622054a85f0000900140115966032208610007560ec01111201938d0160904f17247ce0147d27ec5963002207bc54885f0000902aa5962207ec0000901cf13e5584e92267d20001120160907ba0110ec7ce7244f10f8, 0x85f5067ad58330061c2fd7ec7bd3287627637644ea3a22783627aa7ef7a85b37997117013ee41305e7130fd2cb3cf37e8103c368586347b4840b837e00007609f0a046f8630007560ec01111201938d0160904f17247ce0147ba2f87a485f1c7, 0x7647997977114ea37e4283fe7043ef49f29c2cb7167133e56883c567a68786386547b07609f0a247137e0005ce0a20a20007c58648650006886c20bb8640004774830d08630001127977560160110147ba0ec7ce7244f10f80094f3061019087, 0x7244f10f87564f311201938d01609001406108785f5067ad58330061c2fd7ec7bd37e11e1d92d87f355837e0001120160110147ba0ec7ce7244f10f80097564f306101908785f5067ad58330061c2fd7ec7bd2783627aa7ef7a85b3328762763, 0x5ce4c34c30006140b981e67969c69d4c34e66803d63de68d4c30001120160110ec4f17247ce13e8667bc7bd59686600011201611e13e37e0ec01101938d0904f10145572d85d23007a25798660007bc1cf7bd5968630000097ba0110ec7ce, 0x9037e4a37ba0f80090145571c77567ca1134a886601938d4e92a222654a2207d17c07973287627637644ea3a27997117013ee4137147133f32cb8100b83c36853e74c36164e606806703b4654e60003c80670670007c50680680007c503c4e6, 0x7e32630030b96836983ea6c96c00ca3f36b467a69c3d668300077061469c3d76833e43d66af6873f368300077068568b69c6a73df3f967c69c00077068568b3de3f867a69c0007e326367e6b43d40ca6b86140000110ec7ce7244f1112016863, 0x6888653c568303d0bc0694606b84941523c253c69861446603b0bc0005c26146140007706143d467f6803e461400037112f2c472a7e40208353cf40642b1a98364188376980005c20690690005c20bc0bc0005c203d03d0005c2683683000770, 0x1c77ca1130bc5f45fe2fd0bc0008667ba00901411201609037e0110ec7ce7244f18635571c77567ca11301938d4e92a222654a2207d17c00f854d7b085f7973287627637644ea3a24f37997111f84a84a34e64283fe7043ef7152cb7167133e5, 0xed71140168e62c69f6ab3c13bc7253c43be7136b77166b67f67eb37e0000ed40169f6ab3c471671168e62c3c171372575174000977d78c7754f436678e3a278f74b3e70ec0000090147ba0110ec7ce7244f111201609075637e8635572d8, 0x74b6897cf7fd6cb6790ca3d683753b8295658237e440b02902d46a80385347353c0005c20ca0ca00006a0924704e60004030920920003c806c06c0000ed40169f6ab3c40ec3be6b671671168e62c3c171372500947b47a7f60d081837e6c63c2, 0x7ba7ad79a0090140110ff7ce53c0ec3c23233145076980000187ba7a57ad7a879a0ed40169f6ab3c471671168e62c3c17137250160090140117ce7a36237c40bc0ec5111a21be3be6b63c231406c0945a945d44c7ca19e2d34e64f43663a23e6, 0xca3e47d06eb62747048e4bd7c70c42765cd0ec0003c80c40c400045d83744c69f6ab68e8536ea4734cf8032a404c1226264bd43e2486eb0000996c06ea0006a71464f13666c00006ea6eb6ec3e46a700000901401162059e12d27c51c69c000, 0x1be59e4e60000160bc1be1a20097ba79a18f7ad0187a80ed40169f6ab3c471671168e62c3c171372501401169c4f131c0ec3c23be3140b906c0946b67f75085a64e612d18372127c7ae4f43665073a23e61c774b6cd6895de3e77cf7fd6cb679, 0x71168e62c3c171372574000977d4f47f03a278974b7833e74e60000160bc1be1a20097ba79a18f7ad0140116980ec3007234e651959e7071c712d31c5de0ec0000187ba7a57ad7a879a01600901401112672353c5067a46237c431c0bc18f1a2, 0x1118f0ec1261081464e669810e12d5db0ec0007ba7ad0160bc1a21be00950822a01179a18f0ec14653c1080ed40169f6ab3c471671168e62c3c17137253be3146b647b4a67f60d081837e6c66980007247ce59e53c0000ed40169f6ab3c4716]
private def sub_c_0_2 : List Nat := [0x110140ec7c40187ba7a51bb7a87ad0097cc5077a46233002040165a12937ae69810e12d14e5a01be54f10879a0ed40169f6ab3c471671168e62c3c17137253be3146b648847a7f60d081837e6c66eb00079051951c16d6980007ba79a016009, 0x7c42041bb7cc5077a46235a13007ae29369810e14e12d5a01be54f1086eb77d36678914b3a278374b3e70ec00074077d0ed40169f6ab3c471671168e62c3c171375114b6f067c3e36b73bf6b66c66ec14b00078c77f78d3d87816c57836ec000, 0x1261081466f054b2040bc18f1a21be53c7140000111461081260097ba7aa7317f76eb0bc18f1a21be5db22a12d6f00000090147ba1bb7cc1136eb0000187ba7a879a0ed40169f6ab3c471671168e62c3c17137250167400090140117ad7a50ec, 0x73122a7f712d5db7560000ec7ba79a74000901401177d4e62041bb7cc11314b36612610854b4e600074077d0ed40169f6ab3c471671168e62c3c171372578914b3a278374b3e714b0000090140114f12040bc18f1a21be53c72a000009014011, 0x6790ca3e43d63cf7d05858666b77eb3d34ba4cf6c227622721c5224f518852200071f52252200004209646c8660007c50960960007c50420420003c80400400000090147ba2d311319e85f00023377f5527f00007202ed77f0000097ba54b7aa, 0x7563007237a27f059e0ff7a385f7ef50c12d18363650d04027852203e0924695220004e67ba79a01672a0ec7143c209404043c45d69f6ab0b90bc1a20ed4013c43be6b671671168e62c3c17137250093664f43a23e674b6cd6893e77cf7fd6cb, 0x3e43d68667d06b77eb3d34ba27627318226e1820006c251e51a18818251f4f51fd6e11ae18200003e0924697560000160bc1be1a20097ba79a18f0115226f472159e5220004e67ba79a01672a0ec7143c20940bc1be1a201851100918f014011, 0x72754c1c72730007ba0090160140bc1be79a0ec71401152231c7194e672a3c209469f6ab0b91a218f0ed4013c43be6b671671168e62c3c17137252d872170750a12d5de32330063204043c7563664f43a23e674b6cd6893e77cf7fd6cb6790ca, 0x6ac4ef1820000160090147ba01179a0ec71472a1827c41bb7cc6eb79c7337072731be7270ec00054d4ef12d2730000167ba79a72a0ec7140090140110bc1a21be52231c7191822737aa73122a50612d7236321820000bc1be01401154b7ef300, 0x7ba0117275bf1c70ff1947aa7ad60271479c7073c20000147c41bb7cc1821be7271820000147c47cc7ba1bb7266eb0112040091827ad3c251c4ef23610855e18200001401110e14e55e6022d83c20000147c47cc7ba1bb7266eb011204009714, 0x2d81c77ca2331135fe51e0002d33c23c20007f377f5fe3c20000160ec1820bc1be1e11a20185110147ba0113c227c7ca3234e67087f00ff1b42a600072271e79272034b36c6361b42a654c1b40006025de22a12d4e60001820bc1be1e11a2014, 0xec1820bc1a21e11be2a631c53c51e51f59e65472372135a73154b69c7ad0ec0001820bc1be1e11a20090147ba0110ff6f411350c5fe10e51f0007ba0180160ec1820bc1e10110142a631c3c20091be51e1a251127c32319e59e1b40ff51e000, 0x90140110ec37a7c37192497c90ed40169f6ab3c471671168e62c3c171372553c59e72362012d70622a5357f035a60254c14b3be3144a747a7f681837e7e951e0000140110ec37a74000977d14b36614b0005a02586222a60000160147ba011, 0x160097ba79a75301854c73122a7f712d5de01800069f6ab4017ba79a14b3be0180160bc5110090140110ec37a7c37192497c90ed3c471671168e62c3c17137257a57f05525de2d312d5353144a747a7f681837e7e90180000180160bc5117ba, 0x140110ec37a2497c97c30160097ba14b1a22362581125de2041bb14e4ef72614b0007ba0090160140110ec37a7c371914b1e114e64253535a14b0000140ec2497c97c30167ba2a61bb0185bf19475314b00001151e4f10140ec2497c97c3, 0xec0006eb0147cc1bb7c40180097ba5972f85072c92787a85b30ec0000090147ba0110160ec7c37c924937a0181be2b11122041bb7cc7264ef14e12d5de0180000140110ec37a2497c97c30160097ba71914b27c7cc7070bc1a21e14e6018018, 0x37e0000147cc1bb0112040180900097ba2d87c914b7ad7d15072f87a46031c61cf54714b0000147c96eb0112d87c47cc7ba1bb72620401854b3000ec2fd13e61d2f87a45031c622014b0000147cc1bb7c40180900097ba0ec3622205076192f8, 0x6192aa5220007223523575e461900051f51e0147cc1bb7c40180907ba2267a17fa25350d7d128252200051e0147cc7c40180907ba7a82fd5f82532267fa7d122011e7be51f0000147cc1bb7c40180907ba2d337e7a82fd5f851e0007aa73159b, 0x61c1b034b54a35200014b51e0147c451f2ce2827cc1bb0187ba2f87a452f5a115571400014b51f0147cc1bb7c40180907ba7ad7a57d159b2f87a452262a1cf13e24969c2ce5a11552ce0007fa0be79f54a69c0000147c40180900115225f87a7, 0x1001709069c3003232491c57a154a2a21dd2fd13e61c5134e931c7a73621bb3041dd0007960130100177a11c50901d91902d81dd00079479379271e75e7493521dd3955581901b024e19000079479271e72275e7497305d35f835239a38e2aa, 0x1cf0110147c47cc7ba1bb7262040172ce14b51e51f5d730054b6f409069c71461c1dd30435200000979601301001709069c3287627637643003232497974f114631c7a75475a12d87f31bb4ea5582123a241052b2b847b47a0cd304000796013, 0x7ef50274b71400075e74937a7c17b051374b0000141c70180900112af6973002aa72a0000905482af7bd2af0007ba7a40182f809001401139a60371400011e2207ba7d101435a7312f87ef7c039a0007ba01401101714b35252238e00001813e, 0x187ba01401101771413e1cf2f873135a7973287627637640900091c71365482493233007d24ea38d3a25471081d34103622cd52b2b81360000140110ff0187ba7d122079c5021361360000187ba2f873135a0140117140ff72a7d122011e79c, 0x9000935a2f87a438e7141361cf13e1c67cf7d07564ea52f5033a22a222636254a38d5474102d82cd52b2b838e0000180900147c92495487d000001809001401112610814637a7b05d21cf13e7564e95167cf0000180900147ca323548756000, 0x5071947ad3627be2a222654a38d1c58185a12d86f431c61961c85f0007970140117ba0163287627637644ea3a20094107fd47b47a0cd8180007973a20160904102b84774a10cd7fd0001552fa4e97f60007ba014011017797018328762763764, 0x7ba01401101701885f7bc1cf7bd54385f0007ba0140110170180907567d085f8672d81d93007a257986851622685f00079471e7221e93575d58680000902535582fa5165d52a286700001813e7ba2fd75601401101709069c7cf0097f6113, 0x7d11947ef1567b07973287627637644ea3a20094103842b847b47a0cd86b00001813e1cf7ba2fd01172372161c81814686a00086801809001401169725361c6198690000180907ba0117ad7d18676977237215d286800000901159a506146867, 0x86c0007ba01401101701885f1c70ff8691cf3047d086a0000181cf7ba2fd0140110170907d238d3047ad7d18677237215473040007ba0140110170187d21c538d21213e1cf2fd86a86786b75330030461c30400001101901611e2200147ba7aa, 0x3000ec87100086f01809001401131c61d8703238710007a75b35f87fa8700000180900147ba0111bb0ff86d86931c7a722086e5f85b32d362b86f00011e2200907fa0be7c15587bd86e0000147ba01161c30072370086775386d0007c324961d, 0x971179979736a25736b3b82151a44f012c5351c046245d41832d1545a215400014b51f8730007ba01401101786a7c41bb14b2ce51e3525d786c87187286a0000116f40090147ba32330011376687200001486f86c01801186922087161c86d, 0x143000ff1c77ba0170180900096972535d51905d279f38d1c51087212575063621900000133235b37c40bc7960100172a20f80ed0097113002497997976645ae1546335802151bd2c453512f3b825936d2ec25732425700071f5282570000ed, 0x8750003c80540540000090116f41085068740000137c40bc7960100172a20ed0093003232497997976335802151bd2c453563215012f45d3b830732636d7875288746a36930c548e47b0c477d36678932600078369387400078777c528000011, 0x3003232497998766328771344f05361bd8770000ed0097113b836376868a08448e87753616269304e0a145d8770000ed0091bd32f4f045d1620a16938770003c80a10a10000ed71179979736a36b3b88760007997971f80a60a8632052054469, 0x7c40bc3287627637640900ed0093232497992d87f372187486336286b1dd5585d52a25165132578772c42151e34f045d1c053563212c2570000137c40bc0ed0097998772151e34f018113453545d1c08770000137c40bc7960100172a20ed009, 0x7218743625138772c42170ed25736536b6321e38798750092154f071179787832d52926059f14d48d0c56f54f476868c5373ee6a23f369467a3eb7d36f73c93c90001c01a443c8790002c41b71c087800079601301001730031c61c7a80162fd, 0x68c5298794f072526059f14d48d0c57684f46f56923c97132cb0c03e96c36f83ca32600079901809001438e7ba01101786a87385f1c72fd72a7bd2535580bc2af3287627637647a85d57a569c0ff6973005d210879a38d5f81903262a232312a, 0x3267d138e0007997ba0140110177970183287627637640900ed00971138e86a79a2fd7a88730bc85f1c70ff72a2af69725312a7bd3233005f85d555869c5d22a27a538d10872119032687487525736236536b5136328772c48782171e321532d, 0x4181cb6f56f845c85972a0008098041f06f800081b8048518576f50004157e40201aa6ee6ef00037f41c4177fe1c972f34d6ee0005296ed6a20003c93e36a75290007494e472567d3eb0007496ee6ef4e43e472567d3c900079601079c7b5018, 0x7e41751736e17d88777e87fe79872f87a0007d87e841582340b7e47fc26582d83183702d34d8770004156a23eb01d7b537f1f02242c41736ef41e4197fe1c972f42186a0003cf4154098467b50006a23eb3c941584c6ef1751738332c42241ac, 0x45f85383443d45e3cf82945687d7d741d7db2a040687d00087c12245f83445e3cf43d41a3eb3c929f23d6e145117503240626787d0004251b712242500083780242587c00000f73773700074900f00f00072a87a87b0006a23eb3c941586a823, 0x7e102c1a985a02c00079372202c02c0005ce7e07e00005ce7e27e200069f6ab68e40127627741f87f00087c2c487b12287d7fc85437f72f87e3c68407fe43322402d40b87d0007c54334330002c47e44062241a942b41883683787e00012287c, 0x68b3df8810007207922b62b60007932902900002ec4634532654630007494e47256ed6ed0007496ed6ed0005296ed67d3e46ed0007943aa3aa0007e44061a988000085383446a7e100087f87c43d80f7e28342c462c68e2ec8037e027540841f, 0x45d4741cb4944677d48550005c20d90d90004030d90d900073767869f6ab74068e4010113aa6a26ed3eb5296a73c91e12362905cb3c56b660f3be2b677d78965e8811b90486be4aa0a68820003c804804800068e4e47256a83c77833d43d568f, 0x81946049443b26744c8847e87fe8317ff26413b82188500044641d15a8840004dc40a83503180926b60485843f6040005c26046040004154dc10188300085522481b7e46f802f81d81d0005c281d81d00082483d40a8237e418d1382c48551ed, 0x72a2c481d60480488543a1ae3c681b3eb3c942041d1757e823d26482544e1ef23d00081b80482883d43b81d4dc13883b7e41a988500082883d43b45c13826742181946046649488511a2c12ff41d44383b45423e83b00082883d45c138421, 0x6ab7250123ae6a23eb14e1e15d21db5478894aa77f5fc5d53df79f5b95fc0006a21db3c63c96a70d973767869f6ab7404016ed00a0a60a88871f13be88858206a7ac4f68890005668888880001db3a14b388800077d6cc8870003c96a72df886, 0x88360481b80483d82843b8853c643a1ae23d1a97e417511812741b42e0218197d41cd45f2ec81583838c47444f8865fc0664ba0a60a88873be6b66b03c53b66b73bc6be3d474a3d56f228b3a65b45b40004030660660003c96a70d973767869f, 0x2e552726100072072279371e23c2611a85531a800079328928900040307007000002283213246047444f80f24147543b8541381ea4644371cd88900073767869f6ab72574062c68e4016a26ed3eb5296a73c90d972a1651662c440482181d4dc, 0x2ea00073767869f6ab7404016ed00a1e10a60a88873be3816b060007f7aa7317125497f75270005ce07f07f00041a12280280344e2ec7e82cf7c65d20704ba0a60a88873be6b66b03c50f46b75cb3bc7b67b72891a76be1a83d43535b35e57c3, 0x16662c7c67257400123ae0113aa6ed5296a73c914e1e11ae1ef41a41f1221cd8022ec8034677e840847344e1381202cf23e83146a45c46123f39e2611d05274ba4a34c10702b13b488a54710b68935820754823f0003aa2ea5dc88a0007202ea, 0x4068231a939e42b4188541c84080fc43d23f0005ce82739e0005b482973767869f6ab4011652c43eb3c90221751328321fd6e110988923f26144d42b79102923f00085413843745c1ec26100073767869f6ab4011652c488902283213282968e, 0x2901a85125131835270006a23eb3c95b423f41586a8237e41751736e17d87e87fe87779872f23f0005b473767869f6ab40116523f3cf87e02382b44d83480f15884346b45c43b12257d80344e23f00073767869f6ab4011652c45b482923f7e4, 0x2ec7e88037e144e2fe84573767862c68e7c687b69f6ab7257404010113aa6a26ed3eb0125296a73c914e1756e14633cf13840847302247246a39f13210988223f4850a60a88873be6b63c56b75cb3bc7b62891a76be5273d416e74a23f0007b7, 0x23f6e14633cf13840847302247243d39f1321098275cb3c53c16b660f26f3be2b62ea1145bb77d65e79a79b1b955e53d73123f00071f53d53d0007b727460f8270002c487b73767887c42587d2ec80302c7e144e84541f88023f836729527000, 0xfc1c865e0001222c47fc85437f72f3c687e7fe22443340b02d4630005272c487b1b78378037e144e11b23f23f00023f7e44211c823f0002ec7e88378037e144e2fe84587b73767869f6ab74062c68e4010113aa6a26ed3eb00a5293c91e1175, 0x43f15c52700044644a29f40500080501f01f00045f42c01f1ef40501f00087b52723f46323f0004638293cf87e0234630001222c446345f83482744d82d3cf46300083785383445645e7dd3cf15c1fd1ef65e02226183282700083745e43d7e4, 0x1f85383840527724044b26852731e86a1c332c87d88236958d6410f429a4858820007223693690000f86735803c53087ad6b75965bb38288200032c22f7b62892906735a430887d00079232c32c00071e7921c31c300062159f7b686a00041b, 0x8380aa26848552729a2bd58d56c20b88c00069f6ab68e40127627744188b0006a23eb23f1737e483683787b82912811b12240673767869f6ab40116562c68e7c60113aa6ed00a5296a73c914e1e188022420943c4413c680f1481ea7fc45f42c, 0xa0f883673767862c68e7c64016ed52914e1e135813336988c5ca3c53086b752e6293bc7c37c96f94f64f83433c64711fc0a647888c00071f7954f84f800083683712273767862c68e7c66ed3eb5293c988b2a01aa2404413c67fc45f641450, 0x12273767868e4010113aa6ed3eb00a5293c914e0f886a22f2b61c332c88c6735dc88d3c505a3088866b752e56c17920b47d5807ad06e5bb45f09688c0007c506e06e0007901791790005ce05a05a0007127ac54e88d0000113aa86a32c1c322f, 0x3aa6ed3eb5296a73c914e1e188c2ab31e88e5ca3c56b73bc88f7fc3c64711fc8534786100a62e32ea2cc6be5575543d420574a5ca0007202e32e300080f45f01f85352746047144626588f0008368372a01aa2404423c672d7fc45088e000836, 0x11b23f11a88243142f6a28291283eb1737e483640673767869f6ab4011650113aa6ed00a6a73c914e80f1485ca7b67b71a72906735dc3c48862ab56c0f886a20b32c05a58022a4a956906c5ca00080f12273767862c68e7c669f6ab725401011, 0x82345f40843082743d42a0fc2672be40e5ca0006a23eb23f1737e487b5ca44d42b7de82382b5ca0001226a23eb23f1734067e487b82911b8368375ca84343c08b2667fc4504642bf5ca0007c508b08b0007e326208b83e4717df7e708b00087b, 0x8483cf8372bf3c67fc45f85383482742c45026672d43c44282c42f4540265ca00071e7940260260002428454468270004067e482b82342b43039e85440846565e43d42a2672be40e40e0001226a23eb23f1734067e487b5ca3cf852854829465, 0x113aa6ed00a5293c914e1e184529f2754506e12664423201ca0f886a56c2b632c87d10a4125dc3696410aa48547c8822955bb4f609477d87d0007aa7ad83e88200023625854d83e0006a23eb23f1734067e487b1225ca42441a40e82911a836, 0x1ec23f0006a23eb23f1735ca4214067e487b8298368483cf8378022bf3c67fc87d41a44111b26645087d00023f6a23eb1737e48368375ca80287b8293cf4218483c67fc45f8534691488342bf1282ec40673767869f6ab40116562c68e7c6740, 0x2ec4592bc81346c87d00080c81345c4590b48140005c28138130005c28145ca0004dc85581d81b02f2c47e413a02080d44d45c1eb02f00087b6a23eb23f1737e44065ca2ec4217e887d82b40e82380242b8037e140844e43d2fe26756c45a472, 0x87d88638a88c1da41288f3307a45310a72984cc22a5083fd1947ad4f647c5d609288c0006533df68b5332052a22264e87ea88f00041772514e1e188c5312b14aa54f08188c00026b0a72984cc47837506757588c0008074cc4cc0004587fe2fe, 0xa74d00f00087b23f02f3c96a70d973767869f6ab72562c68e4010123ae6a23eb00a52914e1e140a45c03172b0b481637d6f837f81a46141781972f46d43f7fe1ab26b82116611b13b13c8083c61fc85081d1eb4ec4462c45ca12811a30b814, 0x2c42ff1188317e47e81a941d89000049445244c83d8554548312fe02180845701e83801e00079079401e01e0000d91e12b14aa0ab0526893d47596be7550007548098194667540001227fc46575400075475574f00000f74974f00f00068200f, 0x62f7068910001e12362584aa62f0ab8900005c240c40c0007e326382a70243b7d589018d7e442182305f40c46072811a2400b31a944c8318847e840c0007e326382a70243b45c7d52c483089040c2241cb7e413844d4671ed05f47417a890000, 0x87f87c43d8347e202c12245f43e7fc85427537f87e42b41d4331fb22402d2284a52280002644218198040d97253ae14e1e153189050410b2278911d012a52e1bb89268962f3d407d4fd4cc36f8910000ab2f54aa8920004a155408f77f2f55d5, 0x75501e40c2403488848908912284330005b422822800073767869f6ab62c68e4013eb3c922872a1651662c440482181d27523d6042ec81b80488581982883d43a43b1ae1a941b7e417522800073767869f6ab72562c68e4017c687a1651662c4, 0x7e32bb26357234d11a1b706017a44f08808a4614a500023f87b88c81b85502f7288853c680483d43b3c96a70d973767862c01201100a00f75075274f75869f6ab68e4016a23eb5297e442172d2091a983f81975441b2c130b43f44c45249410a, 0x5ed54f3b61ba1db64059f32c02b00079372002b02b00042b41511b3c645144e15b83845e0882c12624657d50630630005c20600600007e32bb2632fe37f7e80882ec05f4664674600600b343b45c4542412674430600005664a54a50002ff262, 0x1b15154e87cc02b0006856bf6fe3bd2bb0005c20f20f20002c40112902582363aa6a26ed3eb5293c91e140482181d23d6044dc81b80488582883d43a43b1ae1a92a07e417512711841b42e0218191cd8308312ec81545f2c102b47444f44a886, 0x3c96a70d973767869f6ab62c68e4013eb14e1e188c81b80485572883d88543b3c643a43318d17511812782f0218318302c12d14a545e4678860608197d480844e2ec8151cd06338c23e47402b41a2282755175fc0664ba0f20572bb5043d716e, 0x2f03172b80913c85882143f26b23f0003c93eb6a287b23f02b80c4432c48334181b71757e41a941c7e87fe72f80980a84102b0001737e443385502013a80d44300022883582843300080916e3c613a2280008246f841582316e00087b23f02f, 0x86352f7a382400014e1e14e855472a2b17550001bb7cc50c72a00002b1467304be37a10812614e1e15b48630f84e86422042588265fc0001e15177ba1120f82046eb5725b40001be2b155e5720003aa32c86a51700009013e11e5d251500081b, 0x87a7fe2ec81943f44b0b41eb51046d46e26b80c80e4408081cc5100005c25105100002242c418d72f3b834d1371c946187a00002b37a14610812614e1e17300906815155fc0ff7ce8262587555ad7bd7cd8245045726f07398410007b01467bd, 0x1aa87a5100b42c434d46e11711988c80803388b72e5b02cf5f617589000071c40168e72c38c87d72e00040169f6ab38b72c0007e871c72e71c0007e871c71c00071c72c71c0007207920330330001ee1ad44788c00080985837f6f884c1aa6ee, 0x5ad8940007cb7bf4d25e57f58940003aa14e5b486a52e22f8930005c289289200001d2c44150200887e442943784a11742f2fe2bc45343e26a8920004e854720489100069f6ab72562c68e84c6ef41580c57114610837f8581f046046d2241c9, 0x17589500057102b81b23f84189080946084c6ef41502042911984a45381642d84e26a82115c26980c44143c41869f6ab40134972501868e37a14610812614e1e15e25d217513f08f6798911fc1d080889234d30c8930ff7ce52e2b10534aa894, 0x8968974e88988081cc34d30a6287ce0475754aa36988a89400009010268e89800014e1e120457525836972a88a5174aa0478970001fc1fb80842f2cf89600049469f6ab72562c68e40137a12672c13f08f4562cf8081fc4e84782040ab57667c, 0x7aa7315098970001e155475523689500089416e82889400080c57102b37a14610812614e1e181b23f41584c6ef84140168e62c69f6ab01872589080902046042981684a11945342d26934984e41843c26a11782144189489566517567c0ab, 0x6f07395fc0001b775489a00002b37a10814e1e17300905fc7ce8268952587bd7bc7cd5048935726f089900002b1081261467a93aa37a14e1e18930ff7ce52e2b132c54f3695dc7b789800e7b033052f8930001461084be89757219479a5bb898, 0x18d7e442175483f30b5fc00041516e83d45c4dc7288853c689a02b37a10814e1e15fc40101889330b1b14674e88192042ec8150897e844f8951182fe2d10214515fc00002b37a10814e1e17300906815fc0ff7ce8262587551b17cd82452e572, 0x40162c0187878935fc85582384c6f06f57e42a01b27554e81172048268952d15fc00082342e16e85585183d4538562fe4578260002c44181cb75500082883d43b45c42a44c84f6f000089901889362c78740116e83d45c4154dc7288853c65fc, 0x45c43b12610814651540169f6ab89b72562c85582384c6f06f57e42a075511742e8262c145d46613f84f8195d25f53b82ec81524517544f5b123e89c00016e88385584c6f06f52a01002c44181cb89b00016e83d43b45c02b37a10814e1e1899, 0x12651540162c69f6ab72589b89c4154dc1651667284048218853c643a1ae89a89d8191cd2ec81508946b27547511838c5f55b117538c00016e83d45c72888543b4604674941ef2c183c01e41d1181a97e489d0007e884583c44e83c00016e83d, 0x89f02f23f72b81980946189400081b45c81641584c89e8096f84611eb89c81946e89f00084c6ef41581681b85944f26911985742989c89e0001aa1c980e8081cc1ad44089c00089402b1461081265fc51538c68e89b00016e83d43b45c146108, 0x8a14740b38a10004e47256a80660674708a100072079203703700080782082000002f02b14610812681b03172b45c8096f80b481646181943f46d26b82113b3c61eb5ca89b89940162c01878789330b8a000051540168e16689b00089489b81b, 0x6f26b03b628d00014e1e154f58d23688a3b672a5a44ba3586460a628b4fd58d0003aa7ce20e5b486a2b65dc3696416403b66400004e47256a80660673b868e0bf26340181e26208a70282a43b8a14071203c61ed83a8a20004e406740181e262, 0x1017871ae72516541b42089a8197d41cd2a02ec81542182046b44a84527547444f11845138a5b10375f55d21740db8a26404a11b15960ff28d2b154f4aa07d0572bb73b0370003c614e1e158d25872a5a44ba07c07d0a84fd8872bb28b3be28d, 0x84c6ef41580e81b8046f583d6f043b2a07551178262c22c144158d00084c6ef4151ad80880e84524281b8047d88266f011728d00089402b37a1461081261e102f8a016e5fc40a85572883d51589b88543b40168e62c74069f0184048213c643a, 0x4154271c982600003741584c5fc45c8168208096f84611eb89c81946e0370005fc45c64058d80828d84c4158592692a08574401cc82000016e83d64000058d80828d84c41581b8046f583d8516f01cc43b46b2a01ee44144d2c15fc00028d, 0x82846081b83581685844b0208a340f02f42d45384c8418a442784e26940168e62c01834826a44143c7871cc30c80889310213f5d203700084c4154048211ad8a400045c80c46046649472b46f84a8a300083357180916e6f882618d13a80d8a0, 0x85a45e8a50004150201c937f34d82c8990004158948231c93cf4678940007e440b89434d42746702d1193cf45289400041583785284846644d01d85a8940005ce5ea84100002b14610812651589910200002b14610812689403757180c8338a0, 0x46613242b4302be8548318940008a58328948298478493cf3c683702385d40626672d4428a60008328941ca56c2c01323cf82b43a8478a50008947e472983282b83200041589489940b2c08a585284845389400040b7e434d02d4523cf01d849, 0x22f2b65dc3583693433448a73406365831af8a800077d6d38a70008915d28018a600014e1e14e889520489500011b82741a8a500089482b02282340640e42b43039e1228547e140844e43d2fe26756c45a4721ec40e0008948328a58a682b823, 0x1e188a5dc67354f2b67b73c43c52588986d64001f38980003aa7fc14e1e13408a92583695124855dc66a3237cc07c2b61444fd86a4f328b0ff1af1f363928b00045f14e1e154f57f2b12361af1f348563d0aa8a90003aa7871e17ce2045b486a, 0x2387e10240162c7871658490188932a58954068473c67fc2bf80245f8538348a545026683789426844243c44142c68e84174014612614e1e182c2ec7fe2758a68a828b77d6d97751768983433446d328b00002b1464be1081267a93aa37a14e, 0x7758a60008054bc4bc0005d21d15477ce20486a2b65dc35836957889800003789428b7e472902282b28b00003740e8298478493cf3c68378022bf02387e7fc40611a45f8538348a545026643c28b42f4541ea28b00002b10837a03740e8293cf, 0x1eb1226ef1aa43e45f46c44b46f88c27726b2be43143f2cf89811f8938951d15b017517367c4bc8a63b23403be3028aa77e7806df63458b25807e48558b00079558b58b0007ce20a6346340006be6ad6cd0cd0a94938aa0005ce0a90a900077d, 0x3c80dc0dc00062c68e4012d22cf45689800082363484084884700040b7e444d42b79102963400028b41503789410262c7877250183aa40168e84169f74002b37a14610812614e1e13cf01d7b537f1f08998471c922442744d34d4192c483480f, 0x36957834560f20c8a68ab1b64f358311d60f00063653911d8ab0008534562fe56c1ef8547253aa14e1e15544a15472ea2b123623388a34572a36960f4a20d00dc7eb8a658e3be0aa3b72f16c14b167c6894fd3fe3d46df8aa0005ce0dc0dc000, 0x34565b77d8a66d90480f83450003be65b65b0001b61d565b22f32c8ab65b0004f358311d8ad0003aa1e188a5dc5572e38ac00014e1e12045542b123672a8aa0001fb89585412245f8538523aa14e1e14567dd8aa7ce2045b486a22f2b65dc358, 0x12628b41558b8237e440b84785285434d41940812202d46545f42a44c4518531fb89889560f82741a1415d22478aa8ac35836934528b0008aa5d28953aa78714e1e18ad3457ce86a59622f3073068a71b65b48ab3450003aa14e1e15544a188a, 0x3cf11f12242b87e2ec34d7de84515885a84434500080f8437e28347fc85412180342b1227de42446b1f063415801d58b00080f8437e283444e45885412180342b1227de42440b02934500010262c78703740168e84101869f74002b37a146108, 0x5b400044d45e2c265b45f46b12115787c7df0005ce7df65b0005b460f44d45e4712c27fc4094655b40003cf85285446a46512260f00022440b83745e43d46a12260f2408274405b400089b16512087c45e58b00083480f8437e234558b40845f, 0x8aa8ac3581e136957889558b4152247e440b5b47df44d45e2ff8028277fc1211f047187c01d85344c46b15712100045146401d8270003cf85285445134d02d7df0008958aa8ac3581e136957858b4152247e48415b48537df85285434d45f122, 0x8871763bf1f33405828950007fc7871e154f8a988a3403433448a784400045e43d0fc8270001fc1b245e3cf8544385b400058b4151fc1fb2c411f3b84387fc3450001e18958aa8ac35836957834558b1214152c411f82342a7e440b117121000, 0x3bf1f334058284400010201802b12610814603740168e62c78734589328b84169f74037a14e2c45b441518d40642112242482783785239e42b3c611b11a7fc8a843144e4641d28382662688604416e11935b11788442584850aa07e07c6e06b1, 0x85418d82d84400010240162c7878951fb41501802b12610814603768e3458931b128b84169f74037a14e3cf42b45e3c67290238027fc8a840687e88042445f46444143c11b72d01f1d042c6e11935b18441782584850aa07e07c6e06b1887176, 0x8440003cf7b544d08b8a90004158953cf42b45e3c60238027fc42445f11b1d242c8a800041539e82941145e82743013285418d8312c402d1d07e147389500028b10262c78701868e40103702b1461081263458938951fb1b141584439e45e827, 0x2b37a14610812612184483480f65b7e28aa3cf42b7de1fb7e485a2c413702b00080f83465b7e24087fc8543b842b1fb8aa00002b12610814637a03710240168e74069f01862c78728b1218445d28a81fc1fb2c45b489313f1658a93b84387fc, 0x12144d45e7292d22d180244c4517fc37f47179872f8537fe46b7d815757d00083480f65b7e21214087fc8543b842b63422412100080f83465b7e23cf42b7de7e440b85a02901d13745815843b57d12100028b10262c78701869f74068e401037, 0x22472f4317fe85041e02b00012162c68e57d41539e41182945e8271324308548312cf02d44e7e157d00012162c78768e4018237e440b57d85285443d7de18d1387d74647e81222cf7e144e57d00085485234d7df12289845f8537de0008237e4, 0x2c47fe15741e6ef6fd0007687696fc0006fa6fb6fb00075e6903ed0376fa00000a76128b00073000b00b00075e7601020006fc6fa6fd3ec03700003710240168e62c01878728b02b12157d3cf44d45e2d22d12a589310141501d7b584b37f461, 0x19435a7ce7f752054f25876900075e62c10228b00b7627637676fc69f6916ab7256fb3ec6fa69074068e4010373bc76b81777d6c23d43d53be67c6796c17607610000f20f47600003cf12145e80244d40947185346b08b37f01d84b46122472f]
private def sub_c_0_3 : List Nat := [0x40184169f69162c7877256fb3ec0374784e87610aa0a816f1716c26e04bc3bf7eb0d86bb8440003cf12145e80244d75e68e40184162c78710228b00b14e1e140937f4716fd72902322442187e42472f11a16511b7fe4311fc4787610a64f60f8, 0x42187e42445f46411a11b85326672d42c44143c44201f40588b84b21121342f56c2bd4050006e175e62c78740141516512110228b00b7627637676fc7256fb1464be69f69168e8448a85b11783d417176b6b34f33c11f36b784b0006e175e68e, 0x36c00072234b36c58334b0003673ec19f21142f2e676914c16f17172681767c4f63fd3702f25f284b0005125132937690003cf02b75e62c78772569010228b00b1464be10812669f69103714e1e112144d45e8378027694153c67290237fc406, 0x3aa0153ae7b074068e03714e1e184b84436c4f31f30f819479a35a6397a35bb5397a57b632c62436c00002b75e68e1d269f69162c7877256fb3ec6fa10228b1460153ae74040100b0371e114c16f1718a667c5b13be3b76c21f334b585666340, 0x8348a545026644136c88b27544636c0004053cf42b4157290234063c67fc8492bf80245f8348538a545026683772d4421ca56c02b75e69f69162c78772569032b6e143c42c40187e16511a8946fb3673ec10228b00b7627637676fc1464be014, 0x44b8994196ef8943ec43e45f7fc26b37f6e146c7e032a72f7fe7d817c43f46f3a711956c2134f379a35a65853b3bf63900044d45e8485850003cf85383447144d4093b70004053cf02b75e62c68e41542b3c60238497fc4068378022bf45f853, 0x4441576390007fe03072f03000041534d84712285445f40500089482940e0227e402200002b75e62c7877256fb6fa69010228b00b1464be69f69168e40103714e1e13cf40536c3b758580f8437e282b01d85a1eb63936c00063934d122639000, 0x84b00034d1224196ef8543ec3a81577d87e87fe03072f6e136717d5395427317a46237067a56465e82f78930001e12b15175547ce84b0000f819435a7ce7f755484400040b4196ef7df83485334d8544567dd2fe56c1ef4372671396e10307d8, 0x7d826700002241584784b85284b00002241584785482340b8943ec62c7873ae40114e1e141934d4056ef1228538347df60f02d7de32a42a44c1fb63924084484b8934447e87fe03072f6e136717d4f35395421de7317a46237067a56465e82f7, 0x78710228b40100b14e1e11fb1ac84441f89b4787610a64f68ac00043f41b1598930001214158237e426745e83780245d4657fc37f79872f4717fe8537d846b15726700041582340b7e41218528547df43d34d12202d46444c26743b440157845, 0x1b30007927937207902fb2b923c1165052b90007182fc71a7172fb2fb00075e68e40184162c7877256fb69f69110228b01400b14e1e18448ad4b14784a33b458b89b23688a67c54787f4bd3692070765784b10007610a64f68ad0002c475e62c, 0x69010228b00b1464be10812669f6910153ae68e40101403784136c84b12157d26741182913244d85285443d82718d1382c445c4641222ec7e146a4617e847344e8313a81ea2fe8452e743756c45a1cd89328c8ac4b18951b35d25f83452472b9, 0x2f2ec7e862c78772569f40142118d1181582c445c81d81b8041383c602147444f83172c23e2d15d25f52fb3d75b12fc00024522062c2fb00034d02f45e43d46a49446e57142118d13802a40a2b90005c20e324700002b75e62c7877256fb6fa, 0xe500002f36c4b181b23f72b03145c41b8096f826b1eb8213c613b71700002f16e40a7284678854b100036c16e82836c00002f23f72b8a036c00034d02f2b92fc49481545b80980a72b3450002fc57180c4603458a023f2fc0005c280b345000, 0x89c34d81942711943269021303717c0e56fa74062c68e40185846e1eb88c40413c6c25914b93bc3bf35535677567c0f20f06cb0c916980b35600056649c80b0005c20f00f00004030f00f00008074b94b90000131a200b19488271a0005c20e5, 0x88a5914b92560f20f06cb0c91694884b90003fd3b684b5d40460993400f858688a0007955865860004030460460006ad76b84b0005c20750750003c80720720000132581a275e69f6916ab7256fb3ec6f84152242c481b51080984c1aa6ee117, 0x45f46f8141267233564b95913560002582361a284c4155916c13be77d77535588a5785d41f214e4f35837ac59100011f0674774835ad88a00029a3b64415d427611f06748359100080937f8082bc45f81b85881943f07207581777567c3be6c1, 0x18b0005c20fa0fa00071a0132582361a275e62c10228b00b7627637676fc69f6916ab7256fb3ec6f84152242c481b51080984c1aa6ee11789c34d81942711943269021303717c0e56fa68e85846e1eb88c80837f2cf87a72e7404012bc40413c, 0x5512234b95911082da2d95b076b6b951b09b16977518b00071f51b51b00022354f7ce4f10f84125f418f5910000670e511f4775ad72588a1081465f65b03d74b900072172454f22300041584c1aa5e15d45497f33ae5ad5fd5b80fa22318b481, 0x62c10228b00b7627637676fc69f6916f84152242c481b51080984c1aa6ee11789c34d8194271194326ab72569021303717c0e56fb68e85846e1eb88c80837f2cf87a72e74001501345943f7fe1a223625829371a35618b11f0674775ad484256, 0x79b8ac00088a3aa14e59f50a32c88a00059e32c50b59f79e88a00010228b00b7237217244124ef54f12d5fd00014e18f5191945b800071279b7ac6ac25654d5d850a35635a3aa32c7b661f4b900050b50a32c35600013311479e5d925600075e, 0x4ef4f01808ac00000b5fd8ac7b67b71a72908af88d5067aa7ad54e5fd00010228b00b7ce8ae7aa7125194f01808af0007ce6f455e8ae0005fd10228b00b8ac7ce6f48ae8ac00055e7aa71251a4ef1808ae00079018018000088a88250659a, 0x7ac5fe6ac79c6f450a8b100053c8ac55f59e7218b00006f47ce55f8ac00071e21421400010228b00b5fd4f18af8ac71279b7ac8ae6ac25679c83e3565fd00000b10228b5fd4f18af8ac4ef1c31805095367aa8ae8ac0007b67b71a788d8ac8af, 0x8b588a8b400010228b00b72372172479c41255e7ad8b510e8b50005194ef7248b50008b110228b00b7ce6f48b38b400055e55f10e7b24ef5ff79b8b30002b62ea1148ae50b72172455e8b200010228b00b1e11be1a221453c8b02ea1144f079b, 0x1464f14f08b600001400b0135fd5061948b500010228b00b5fd2ea2b110e23622a8b57b61a788d8ac5355fd0005fd2b100b23610e22a2ea10228b0158b44f14ef79b7ac7bb25679c3566f47a38ac7b450e7b259d2788b500010228b8b18b28b4, 0x5d411f0674778b55ad8b75ae4b900001510228b7a74f100b73135a6f47f38b713311479e5e07067a57a257f54e2148b700010228b70800b73135a8b750b7b67b71a754e8b67ac8b700000b73135a10228b2b61c38b679b7ac5d854e3698b7000, 0x4152242c481b51080984c1aa6ee11789c34d8194271194326ab72569021303717c0e568e85846e1eb88c80837f62c2cf87a72e0134b91e15d45fb11f06721a4775b55ad4b900075e69f6916ab7256900e510228b01400b0135916f41084b95b8, 0x1385846e1eb46f4594b910e5914807618b90a60a884b6cc3d43be67c0f26cb1690c980b4b900010e2b17087ce8b535a8b88b900019479a59c8b80004f357f7ac8b50002b110e22a2ea1e12147088ac19435a79a59c59100018b75e69f6916f8, 0x2ea77f59148008167c3d484b0a67087ce6f45508b97b27a75dc8ba0005e05507b28b900018b75e62c10228b00b7627637676fc69f6916f84152242c481b51080984c1aa6ee11789c34d8194271194326ab72569021303717c0e56fb6fa401014, 0x42711981437f85846e1eb88c8082bc75e88b18b62c10228b00b7627637676fc69f6914326ab72569021303717c0e56fb68e2cf87a72e01401501346f4b912d8ba8bb1e14800810a667c84b3d44b90006f85fb5b508121a4808bb00070612d369, 0x3d43bf84b6c22f18ba00075e62c10228b00b7627637676fc69f6916ab7256900e56fb6fa68e80880937f2cf4010131e114e4807610a60a884b6cc3d43be67c5f66c108139d3b658e58e00084c81b6f84152242c45108091aa6ee11789c34d819, 0x4326ab72569021303717c0e56fb6fa68e2cf87a72e40101401501340413c45f46f4594b972172458e5b58ba8b536912d7068bb2ea77f8bc8b97b27a75dc4b90007237217245508bc0007242232b110e8b535a8b88b50003ec21a21967c5fb6c1, 0xe56fb6fa68e2cf87a72e4010135ae5b57a78ba58e5fb0f218648058e00010e77f50f5d511f58e00084c81b6f84152242c45108091aa6ee11789c34d81942711981437f85846e1eb88c8082bc75e88b18b62c10228b00b7627637676fc69f691, 0x12672358e1e114e5b848050f15e7610a60a86cc18b00001510228b4b97a272312684c81b6f84152242c45108091aa6ee11789c34d81942711981437f85846e1eb88c8082bc75e88b18b62c00b7627637676fc69f6914326ab72569021303717c, 0x58e0004e47256a878878c77b77568e4013d53e478f6c878e3bf6bb4b900081b6f841584c89c34d80937f1aa85881946e1eb88c8082bc46f2242c45106ee11742711945981443203775e01310200b69f6ab28b6917256900e517c21318b88b4b9, 0x28b12610814634581971784c6ef42717d6f58a44156fb2473ec6fa00b4be74068e40189f18b80c89046046789e02015c34926944b47285c41826a72c1174415d266589630a73b58e6180ab49c7ce0474af5b500081e0b93be49c49c00077d4b9, 0x30a2bc8081fc49c08f13f4784770ab67c73b20757641400081645c62c78772569f74040166561873b58e7ce0470ab49c4af49c00075e69f69110228b12610814662c7877256903458197175b516e8288205b500075e62c78772569069f691102, 0x6fa69010228b00b1464be10812669f6913458195b545e43d41402f4b102a02a00002a13a02a00081946e81649443d45e2473ec62c78772569f68e4014158a46f54276ef85881344b17d15c8094140208a311947285c34926945642d26a418441, 0x46d47126b1ab28e38a30b4ec0a77a353453329e3f90fa4ce53137c32c25e0a70008074ce4ce0007253aa14e1e161886a06732c4785310a70a700071c0b487d5b500080781249c00002f03181b13a13b2c482181d60441400075e62c7877256fb, 0x15a41b43f30b49401e40c24034844629e08f1d04784e80ab17167c37c0005d26182277a359961b79f29e00002f7877253aa3ae14e1e181b72b0318096f885881a4143c680d81d42180e45c41749c2c481972f8080b41eb89b13c11a43f5b51fc, 0x40c83182f0a700085540a02f7288853c616e83d82843b1461081267873480211182417e48252111a941d42029e38c08f1d04784e80ab17167c29e00085540a02f7288853c616e83d82843b14610812678718d11a1657e442144c21172d819754, 0x81647242984e15c42d40f4ce00089c1f037c00081b8045fc82829e0001e114e02b1b302a75e69f69162c7877256fb2473ec69010228b1461081260153ae7b068e40101403702f0a716e40a85583d72882888543b3c637c89a2c130b44c45229e, 0x3d449384b0ab6f507c5325e62b102a0008205714600ab80882884c6ef8a415c8922ec7fe17567905380062f6f500042d62c78769f4011ed1fb8985e28445474f32076ee00040f1195fb0001c92bf4295b50008a441580902082057182846081b, 0x14e02b03775e10200b40168e62c69f28b7627876911261081467637254be7676906fb6fc1b324702a0a741584c6ef29e89c42937c6f84ce82034857180c8285b54604945fb45326926a75543c44117c1171cc30c8086ee42f2cf5d25e208f13f, 0x11741502087b1461081266285e27ce89657557636917304771c2ea5dc5507b271c00056b54f4aa07e71c00030a30c34d6f500075e0905158915d21cf6ee00037a1b375e69053200037a17c0371b300010e12d5db0a70002362585db02b0001e1, 0x84c6ef5fb45334980c26943c4155d208f78c0f205378e78c00082057162f25850453c5ad54778e0004784931927f54854cf23678c0002bb6793d775500084c82082829e57146085881644b84a6ef5fb45326980c4ce26a4416f53c7349725418, 0x13f5d26652cf1758084271cc78e00084c82082829e57146085881644b84a6ef5fb45326980c4ce26a4416f53c734972541811742d41502087b14610812678c2cf8968084e81cc20742757617578e00072575582082829e57146085881644b84a, 0x9051537a5e278c78c00084c6ef29e82057146081644b80c82885884a5fb45326941811742f72587b01871c78e37a03769017c78f00082082829e57146085881644b84a84c6ef5fb45334972526980c4ce26a44141843c87b14610812641578e, 0x1461264152cf8968081cc4271756796650f208f13f4788000006ee69172574a5d208f13f89119278f48450304d78f0007ca3235e578f00084c82082829e57146085881644b84a6ef5fb45326980c4ce26a4416f53c734987b14610812678f75e, 0x82829e57146085881644b84a6ef5fb45326980c4ce26a4416f53c734972541811743c87b14610812641542f78c74a6891b36ee78f01880071c1b300082082829e57146085881644b84a84c6ef5fb45334972580c2694181174ce26a44143c87b, 0x49443c1b31ed4562cf8081cc34d42d02887b1261081463496ee1fb6f53c77f972541802074a6896918006287ce0ff57557662d2581730473238a650c3be2b171c4aa3743730f060d6df31d78c0006c16b03d671c00071e79402802800084c820, 0x41842d0202cf8081cc02834d44778c78e67c6287ce5755761738a63be3732bb68b31b3f96a163170631b0002580e528e31671c48d50c3743730f02b160d6df31d37300084c82082829e57146085881644b84a6ef5fb45326980c4ce26a441415, 0x80c84c6ef5fb45326943c4151b31ed4564ce26a4416f53c734941887b14610812631b5e278f78e1b300087b12610814682082829e57146085881644b84a84c6ef5fb4533496ee49480c26943c4151b31ed4561fb4ce26a4416f53c77f9725442, 0x6a973075e5154be37a6ee22034a6a47b00877692587cc31b4f31941b30005ba5ae2fd31b00082080c84c82829e57146085881644b84a6ef5fb45326941887b1461081267253495326ee62c68e1b31b300082057146049482829e85881644b84a, 0x29e57146085881644b84a6ef5fb45326941802a87b12610814602b1b34017707305155326ee2207d13731b300075e73031b5ae5121947aa2fd7ca7cc6ff37300082082829e57146085881644b84a84c6ef5fb4534ce87b14610812602a1b3787, 0x58061b7ad08f13f38151c49377d28c07c5201b30003c80e40e400078772559e46085802081649472a0ff52e50c13f3235d25ae62d89622757a44428e57a00075e6a437a6a400014610812673075e5154be0ff52e5392f86a400082080c84c828, 0x87b1261081460a702b29e84c6ef41582057180c82846081685844b4ce5fb84a45326926a43c4184424411171b31be53c59e6a440168e62c74069f01834a7876f521472553257a03700b0156906fb6910e44be22a5917a35fe5db79a7a8369706, 0x19479a5ba78c00002a12610814602b73075e51537a6ee2207d137337300002f80840411b62d00002a41587b84c29e12610814602b0a71b380916e37c18b34d37a81942789f89073051534a1be6ee2207d13731b300014659e6a434a00002a, 0x4147e480922880d1fc80e80880000002f4e872a1bb2047cc2b133055451252f2a522922743d2ec71781978f00078702f34033f40a8557283c688573500073273573200073073273200002a12610814602b4be78c4f34001bb2047cc57211378e, 0x6f881a3c680d1fc80e80889100002f57f3697065807b21a71c386a66a0ff7a352f62450e7fa81251239072b0314148092483c68211fc11b8083900007281f51b164c45d3903900000be79f19e81200062c78768e40102f1f12c472818d81b72b, 0x89a43a40c43b38c1ae82f41b8318192c12ec2b92fb1405ae39000062c7874013be0187a968e02b02f78f8003907ce53c70832c5db86a3697b289140a8557288853c65893483c558a0638211935ae1d01d247339000068e40102f81b72b414809, 0x72888543a82868e40114610812610189b38c5d24048211401ae47541b81581940400037368e62c78e00e01873273673873a73c73e3bc74077d7b078740102a12610814602b1b302f73539016512089b2c440482181d6043c681b80434880a83d, 0x1652c439000039078e00e7b037362c40102a12610814602b1b362d40478f58958a39000002f72816e82862c78768e1d01d244c4732ff11a02158a00002f72816e62c7874015d25ae2d122922719144c8842ec49481946058900016e85540a02f, 0x4b13458193900004f362c7877256900370e469f69140102f81b72b4148918096f881a3c622421380d4212c441781916519f23f48d4ec7610f04f658900037362c78740102a12610814602b1b302f78e00e7b039072b4148918096f878f3c6224, 0x7c4f66040005ae5d222758900040a02f72888516e8288154752fc2fc0004b134581934500037362c78772569f02a12610814602b1b302f39003700b6906914be78c4f358916e40a85583d82872843b8852113c67e418d11889a02182f8312c1, 0x4b52402e817109488467c5ba7e82f22442fc0005664b54b500016e46085540a02f7288853c643a83d82843b14637a00b78c4be78710812662d89a30b2c144c45202846b2c245744e11840f3487e438c1711a962841d7ce5891d008f575478761, 0x8074e134500062c37a10200b7627637676fc14678c4be7877256900370e469f6916fa74068e40110812662d02f16e40a85583d82872843b88543a3452fc8194604946041ef18d11a16f46b7e444c4528a68172c22111a972d3be4f645741b, 0x10814602b1b302f37340162c74069f78772539037a03710200b6906fb6910e44be76278c3ec7637676fc2fc81b72b4148918096f837f81a3c685822480d4212c480e45c41781911a16516f0b423f43f8174591ab4f62e64ec0f03fd2f234516f, 0x41b46649401e30b40c2405043484462275895471d03900007e402f81b72b41445c80980d2fc00018d7e416502f11a72559e62d44c81b72b41480922880d85885045c4611eb81945e46d30b5312195c83218a63be6c131817052e22800002a126, 0x16e82843b2c434a62c78768e40114653c1081261a972d41d42038c4e15ae50438b30b45e38b0007872fb2275895471d04e100002f72b4148093c64b500078702f18d11a1657e42280b415a2fc16e40a85582872843b42188572d81945e4753c6, 0x12610814602b16f1be53c34a40168e62c7403902c481d4b516e83d38b47444c45d4942c17d44b116f0000b42c481d34a62c14653c10812602f16e40a82888543b3c689a38b7e411802182f8312c14b145e81972c2ec5ae4e138b0003c689a0b4, 0x23625802b54f1db02400073767862c78769f3eb3c90db6a25ae5b61db38c3905982b10574aa0570001e11a21be5983900001b103b4a138c00071e7920240240002c481d4b540a8853c689a16e83d02f44c4742c14944b17d438b0001b302f02a, 0x8862e282f6040002c481d4b516e83d82843b02182f8310570001b338b2c481d4b540a8853c689a16e43a82883d73767862c78768e4016a23eb62d02f02a4b145e81902472c2ec42181546b7e812711844f15b02188623e8218312752d10571a2, 0x2c216606360d34889253162f0f278f00073767862c7877404016ed0520543398876b03be89200038b2c481d4b516e83d82843b40a8856a23eb3c902f1db78e12711854f82f88678f00016e83d82843b2c47e48251a972d14a42078e0003eb3c9, 0x8210633488981be21d62f12700000a4aa55e89222a8980002c481d4b516e83d82843b40a8853c689a02f2c145260473767840162c78730b38b43a72569f68e3eb3c90db52962d1a223625878f02b1277e40898251a920b81902823d4aa46b821, 0x8218981660631be36f22a5315fe4a621809488712700002a1b316f02478f00a78c2c481d4b516e83d82843b40a8853c689a02f2c145260473767840162c78730b38b43a69f68e3eb3c90db52962d5db1277e40898251a920b81902823d46b5c9, 0x4b72ed2ea5e02ed0007202ed2f071d2ed0005664b74b700012702a1b316f02478f00a78c2c481d4b516e83d82843b40a8853c689a02f2c145260473767840162c78730b38b43a72574068e3eb3c90db52962d7e40898251a920b02823d46b5c9, 0x16e83d82843b02f40a8853c689a0242c10571187e41a923d82116608981943a3eb3c920b62c40c34802a78f45260478730b72569f0db6ed00a01201178c1272b12ea22a55f7b22145ff5317a82f52ed12700080473b62f68b36970607d3df4aa, 0x3eb3c90db6ed00a78c5c822a8983fe5fe4a621d0940976d02f00005c20970970004172402b12365315c82f42ed0005c281f23d00016f3c91b302f2c481d4b540a8853c689a0242c105711812778e12700016f73767868e4011b362d2c481d4b5, 0x11a72568e3c90db6ed52962d02a24023d81b80485583d72845244c4b146640c2098852e214815a30b43a3c683834846b2c22ed60d2f01be8924aa2f000073767840162c78730b42181946072569f3eb3c90db5312f01a22584aa62f0f22f0000, 0x2f22285314f60f277d47847c0b92280005db71d78e0000813754df71d0008074df4df0006524ec1be4b70004218194177e402f2fc45c16e85572846088501e72d41b01e00016f6a21b33eb12744318d4218194177e473767862c78740116502f, 0x78f0005664cb4cb00002a16f00a1276a21b318d02f11a3eb4432f001e6401280b481645942181946080937f88602b78c4127e44b51eb41447173767862c68e81b80e45838a41743f1ab23f89103178740116572569f7403c90db5294b778e2b1, 0x18d11a1654437e44214178192f001e0b481664046045943f81b1280314148914b523f80926b1ab80e1eb37f47145888638a85045e46d30b4b72281da78f71d54f1be1a25310f22194cb1270007e47252b12365310f24cb4cc219375575478067, 0x1b30b438b4b512712d10e62d02a1460127373eb6ed6a28861836781da1286ab54f1be1a251161a4ee0674797f24cb4df21c1280001261286a222800010888616f0001b362d02f02a16f3c95297373eb6ed6a20db67840168e62c69f787725127, 0x1b336c12712d10e62d02f02a80980416e6f837f81a85845c4610314144b523f41743f0b472f85080e1eb26b1ab38b46d45e47182111a81487d16f2280a71467373eb6781da40168e62c54f38a1be89169f6ab30b65214909a128165128000, 0x40a85583d7284b146649481543b8852c143a3c645244c02846b2c244e45711824040f7e41a98847e883c16f8211490a71261293c96a77376ed60d67818818940168e62c74069f6ab6b068930c3483be3d462f77d3336be12800014614a3c9149, 0x80283740b37f42f7fc88045f42c43c85302645402600040b83640e12182744d3cf82e41112800002a34a3731be12700002a1b302f12712881957142118d1181b70572c10241261081460a702400012712d10e1b362d02f02a36c12872b460, 0x6891711291be53c34a59e40168e62c7406ab88b31e8415ae50414a8a82a507c07e5474a16ad88733f0493be38166c1290008054c214a00002412180283702a1261080a702b37368e6ab88b7255ae5128a84e87cc21369012900079072201b01b, 0x5505dc1e81b300002480283702a10812602b0a712788b40168e8414855ae69f6ab7257405db12937037207e2bb6798873be38171c5fe0550f422a6b11711290006de6da3d11710005ce0550550000246e185212144d80283702a1261080a702b, 0x6cf1e800062c68e3bc30133f63d1e800002402a10812602b0a712768e69f6ab80245f3b712183788b5ae8a84018414858528534714646e144d01862c1781292b17082ea53c50431e2a55474a10491b33693436716b30f43bc6b112900042c5f0, 0x4bc1e82b13340555db07e3728872bb6793be71c12900040168e8414855ae85280245f85347144d69f6ab74062c53c59e5040460492a55471e807c07e6ad88733f3be38166c1e800085280245f85347169f6ab68e4016710f40f31e86bb3be3bf, 0x40b10812612144d82902340642142487e11b89b11a0262bd56c1ab6e112944f1ec15c46b12900002440656c1ab6e185287e80242442112183702a10812602b0a712769f6ab72540168e84174001b46445f8603b744a45988b5ae4858a812967c, 0x5ae48580122b53c59e5042a55474a10492c277d6d941278c22a7b42f054b7ad5ba5093823030070043511290007b71a755f2f00003be38134066c2c200002b2b10555db07c07e8873be3816cd5ba5fe1e822b0007e822b1e8000024128852802, 0x47344e1ea2fe43756c1cd37200002440b1294158996fd82312900002440b12610802a02b0a71270187a940168e84169f6ab74062c12883780285212989402240e1c90233c640687e7fc11a16545f8538348a545002626682c43c4412ec7fe275, 0x6b020d4b70007e87fe72f0a702b5ae14148540f3be3815ba4436da1e824a5d64b70005ba7ad7aa5d64430000a702b77d8a66d941278c37353c59e4a104840f0001be0524f637300012126782944d85285482718d1382c445c4641222ec7e17e8, 0x4158998477e48528547df34d41940540812202d8537de46544c42a63924224041a4b77d844401c01c00079079401c01c0001fb1228547e484102b7e87fe03072f6e11394374b72fb4e11d97ce53c7081be32c5db4a386a07f36940f3883be643, 0x40642445f12146424072d44a6e115c78f0001224b73cf3b743e45f7fc37f2bd56c4c212146b44d0237294066431ec24044a78f00026b1ab24142d64300082b8498484c200041501d7b56fd1f08994b700069f6ab01874062c68e401372894022, 0x22a6cf54754b34182e0003be1295ae3815ba44327a1716db12900024826e1d95ba38112900002a10812602b0a712702412901c01c00001c3cf4b778f81f44d82b12101c0003cf8490232bf42181f0004b73cf12278f42b3c68490237297fc2bf, 0x6ab72540168e84174077d8a66d917641278c5c82ed89237353c53122a55e21937300049647821989200002440602a10812602b0a712769f6ab72540168e84174012977d8a66d917678c5c882e4964782191290006d94120a702b3730f40f353c, 0x2a02b0a712769f6ab7250184012ed1761777c86c11708992b160d0805db2ed0007c508008000059e52e3188990004062401210a702b5c82ed6b60555db2cc53c3698982ed0005505dc7b289800002440624072912102a10812602b0a712769f, 0x1261080243cf12145e80244d02342489b11b40624087e81f7292ff83701c02a02b0a712769f6ab72540168e84162c3b740922443e45f65b37f4316431fc4421292a33733be2ed4788921be5c86c189917012900002480245f12610842489b11b, 0x4a00002444d8521227e102a10812602b2b10565db5c907f17760c3730007c50560560001210a702b4852fb4e158953c8a81be4782ed00002412982b2bf8491290000243cf01c12145e44d8020237294064241293c67fc45f46452772d129000, 0x7c67e869f23e2654d156c44f2cf42c44e1ef5890008054d14d100002412144d8548528271384641222ec18d2c402a10812602b0a712740168e84169f6ab74062c89b2ed37353c59e4e15ae50438c04804a8a67c83be3813026592ed0007c504a, 0x58b5477ce53c7081be4a32ed00044d85240168e84169f6ab7400a702b64353c65954758b6430005ae53c59e5044a104804a8a67c83be3813026596590001ae44d8521227e12ec02b1be2b10565db5545c907f20e60c5897eb6430007fc62c68e, 0x46489311c1591221f04371fd2ec7e11ae4732ed1fb1ac41f89b65937364353c4e11290000a702b4854784e11be53c65900002412144d85282701c13845c8931ae85446418d43d02a10812602b0a712740168e84169f6ab2ed87f5ae8a8643485, 0x6e03697eb61e6bb3803730003cf07e0f363c3730004152678238478947e485285442740540813911946e43756c1ef2ed00001c02402a10812602b0a712740168e84169f6ab62c12982902212141157d44d46046685285482743d18d1382c445c, 0x46f84101874040f3be37311f5477ce53c70832c05486a60b3871736b64bb0dc37300069f6ab40174068e84140f3be72501862c0a702b5123731be4e87cc69069121337300002b5ae0a753c59e5045474a104830234004637360b6df2ea0ef898, 0x27756c2cf5ae1d137348514a4c111f21a5474a353c2b112900002401c1292ed3cf4156fd58502a10812602b0a712740168e01d7b51f01c94193b734d12243e2775ae1d137f62c80f6ef2242c41174582cf82611956c46c69f6ab7255321aa1eb, 0x8a526645040f00080f8433730003cf40b83612845e42b01d1eb44b14a00001c02a10812602b0a712769f6ab72502440168e84162c1294152ed3cf01d7b56fd3b737f1f08948265851c922480f1eb34d4192c44721226ef1aa11743e11945826b, 0x8a63be6c117089917000002440612940b1aa02a10812602b0a712769f6ab40116537372568e8417404788921be5c81768a63be6c11708994e10003cf14a37344d8024718a57fc4504bb0003cf14a37344d8028378a908b65b43c0237fc853406, 0x2387e8024bb85345f7fc3c602a10812602b0a712768e40111a40f40b44b1ea4c242411b4311fc42142f62c2a34e14061aa43e69f6ab16572501874053c5045312481700f40f32195753698982ea2cc56b1766b63be3bf6cf60b0001655c8176, 0x4785db0550805c860d17764300002a10812602b0a712768e0243cf12914a8024bb85345f7fc3c640137344d02387e11a40f40b44b1ea4c242411b4311fc4214061aa42f62c2a34e160b2b10555db5c808017760d60b00002412914a3cf37344d, 0x3cf12914a37344d02387e16511a40640f80240b68e84174044b1ea4bb85345f43e7fc3c64c21aa42142411b4311fc60b64353c59e5474a12480495ae4855c82c277d6d982e78c60b00002480245f37302a10812602b0a712740168e8411be2b1, 0x42411a22442f1ab56c2fe68e4311fc64353c45f44129f2ec1fd26840f72584101874062c5c88920f42c22a350453124821957557736917889860d2ea2c20003cf02b5472485ae2c277d6d982e78c2c200002a10812602b0a712769f6ab401024, 0x11a16560b26644144272d1ab29f4c22243b71aa56c2ec42442f2fe4311fc64353c59e2c21761770494a12a34e11707c801c00002a10812602b02412914a0a712769f6ab4013cf37344d02387e16540660b40b01c83726644272d3b71aa8024c2, 0x78c12159e1b90484a18955f410e2ea22a2f055f7b21f75cb12700002412940b01c82341539e12801c00002412940b14a01c4156fd1c901c0000243cf12914a37344d80283740b01c02a10812602b0a712740168e84169f6ab74062c02340687e, 0xea5cb4c53850428a765638112700012144d8548521227e147346a8410561a223629002b5f460c0708a84cf4a10f41b96b10f83bf8826b63c43c50ea5cb4c53850428a76563810560005ce0ea0ea0001215c91271be2b10565f44a38a8056000, 0x37244d13246046685285482718d1091381752c44641fd6e11222611ae7e14614730561fb1275c91292b159e1b90484a105600060c21c0f44a312900044d85212246a7e18411a223629002b5f460c4a35540700f41b96b10f83bf8826b63c43c5, 0x5c812900078c2244311fc65b7258410a74438920550f459e22a60d6b10462ea3bf6b63c43c50ea6104d77b20945691290001ab1ec44a12700002401c73767840168e84169f6ab74062c87b6a26ed3eb00a0115296a73c902a82902212141157d, 0x49668f2a31833df5330550000f85ae59e32c86a3886b73bf3825825ba7ad1700000240563cf01c73767869f6ab68e40187b6ed00a0115296a702a4c23b712144d45e72902340980240687e42142437f46b1aa11a22816511b12756c16f02b129]
private def sub_c_0_4 : List Nat := [0x8a50552bf40f4bb02626672d4414423201ca82c56c2ec16f27502b0a75ae59e48522b01c0003cf42b8493733c67fc80245f42c83840683784142142486046426672d44152744a27731e78f0262bd56c20b1702362586716202970553307554d3, 0x3cf85413888984e0550006e11fd14687b3eb1ab40618d1472c443b1c81ca42602a00002402a01c3c96a752901101273700a3eb6ed87b67840168e62c74069f6ab8417250563cf12942b3c68497290237fc83780237340687e45f11a228165853, 0x567e412902240e3cf84987e65b14805500012142182712265b46b39f12900083414687b3eb3c917505602239e8270560001463eb3c91751498348536a23cf45e87e83714846d40f46978f05600014687b3eb1fd6e102a7e472918d14742b2c4, 0x320001218533b782941182344d4567e485285413818d43d7e183103246302400002401c1463eb6a287b05505602a7e41298233b701c00014687b0550561213eb3c917514702a72945c44d13802a0000224c205600014687b6a23eb3c9055175, 0x1467964be1087997971741483b21e33b32bb70173b2f114769f0f80907cd7ce5541470007e801c01001337a1467964be1081267970322f11475db78c25914800079701379601041321c1882f14f37cc1bb20411355e14700079943570160c2f3, 0x1c01014610812679979718d2c422440b72944d3cf85285413837241143d46e45f47344e45c1f04371ad7d71ac1227e841f46a8311471484283b32f30325db1772595c91470006796ae6fe3bd1480007e818d2c422444d1381f001c01001337a, 0x201aa12283785265b2c437f45f46b43e42444d11a12711b89b56c4312bd1492bb70114841321c1883fd73b69f0876ee25c2205127cc4f34e87cd14700001c0101461081267997974283b33fe7042f260d5db1775c825b298442149000024121, 0x17012f1490005156ee4f32207cc51217000069f09001c0101461081267964435f438316f00009001c0101461087960f878c7cd7ce1e45541490001472676fd14700012101c01001337a1467964be1081260177970241477e4406421827823224, 0x1c84f37cc1bb7c420411365f53954254b56129d0e77ad48814900001c01001337a1467964be0f835a0ff5391c80004223fe70421a21843216f00001c01001337a1467964be1081260177997972bb70141329a3fd2f173b6b269f14916f1e4087, 0x7c420411365f54254b0e77ad06e4881490001473cf58580f0563734196ef40f01d7b51f02242c41174b78261194593b74587e012246c1eb47289413c41a46f37f01c01001337a1467964be1081267997971751731494283bb3353fe16f7043b2, 0x1867041f70007d84441571ec00014705689401c01001337a1467964be1081267997973cf4b73b701d7b55851f080f1eb3732248267e040f47246f4192c413c1226ef1aa11746c11988c4591491484283bb3353fe16f1c87044f74f33b27cc1bb, 0x7af39f00001079d0137fa0be19e39f00032601838313639a3830000187ba2f873111e2207d10141bb7cc7c03830007e82372c20005db1e34f354f2042610007971f770122b2f122b00015c0101461087977011483fd15117560e22b0007993fe, 0x1c03343352bb14873b69f0907cd5541470007e879701379601026170141321c2f14f37cc1bb20411355e2610007997970130103353fe7043702612c24001e362053c39f0ff26100001372a7960100175393837317a950c7ef2897ad7a57b439f, 0x5157cd4e92610007fc8543c614900001c0107960130177b037a1464be1081267997971478940561498238477e440b8528547df2ed4194057e14082c085312202d60f44c42a63924224041a1ec7e87fe03072f6e113943722b2610f81c87ce2b2, 0x2c44e100069f6ab74062c40114941542b3c68408298023732a545f8538a58015d23433403448a756100041516589b2c487c4251b162a58b1207e242b5040004157f657916589b58b12087c7e242b4e10003a461d59b3234220007943a43a4000, 0x57d89582746e5f41383b445c50400014714941501c0107960130177b037a1464be1081260f819479a35a2127ce7a30ff5073237cc26140169f0186ab7a92895095bb2b63a44228987a56234e150452f5613cf85202237241140882746618d1b1, 0x79950442b3c684082972902383780237340687e45f8538a542c8018382653705db5ed5612bf40f4500a81502664412751654851a34f354f2045cb0006e169f14714901c01014686042444a17888b5b156100069f6ab1494153cf852022372408, 0x3c684082972902383780237340687e45f1658538a542c8382653705db60b2bf24086044a60b00040f4500a81502664784411a327548560b00001c69f6ab72569979769b3fd40168e84162c7e87fe4e114714941501001337a1467964be108126, 0x1081267965f44432fd60b0007e814714941501c01014610812679979740168e62c69f6ab84169b7253fd6995cb60b3cf85282902237241140812857d82746e83113802d45c7e14618933b429629f0325db5c97eb07c4cf5cb00084114941542b, 0x5cb7e87fe4e114714941501c0101461081267960130177993cf85202237241140812882746e83118d13802d2c47e146a46147360c5db0871e360c00001c01001337a1467964be10812679979725960b3b21e370417013060c00009001c010146, 0x4357017041a360f22a15215043f40f46978f15200060f1bf60f0001217e87fe14941561012272f75445f3cf85360f42b8a542c60f00012141585360f47142b45e8387fc26502380286042143f33460f0004211b718d6100000907d15e160e000, 0x14714941501c01001337a1467964be1081267997977e87fe4e15cb60c42b3c684082972902383780237340687e45f8538a542c83826515225937012f60b7041704351e51520006e18530101461081267960130177997975db08760e1e55e8, 0x12679979783785239e42b3c60238a540687e42c2402a012f83845044137037170470129a60b1e51700f87cd7ce5540b50002ec4452662a04468422627e305f0882634600b544b45c2bf05f0001492ec12245f83441545e3cf8290227db8274e1, 0x5ce81e5cb0001522ec1474154e185242b72902340614912245f8348534468a588e87e11a2400262bd42c01c0101461081267960130170b55db0871e570116f0b50000901471491522ec12245f83485344641501c01001337a1467964be108, 0xb500014714941501c0101461081267997971522ec12245f8538344464e183785239e42b3c67290238a540687e42c88e05f24011a8384500262682bd82c0b556c42440168e69f6ab89b5cb69b7253fd3706995ed5db21a5611500a84781d205f, 0x3be1776c16208623187ce7a34bc52f31e2a56b34a12eb1d21b36641b30001b36b13433bc6b31b30004e47256994284356a87886aa40178a3bc3be6c16b07d360c0002f22f50265ed0001494151284e12f37e80b53cf84942b152000022411831, 0x5bc27856100014741585242b72902340601c79705f69f69b6ab72569980214945f8533738a587e11a5ed56c1ab42c1ef43f1ca42133444a24002642483788b4011653c63fd4355cb60c74062c68e0107960130177b037a1461081266711768a6, 0x41585242b02387e16511a14980245f8533738a542c40601c79739e69b05f72985e8373fd5cb60c68e0107960130177b037a1464be12679956c1ef1ab43f44a4591ca88b1500a84214854783342c21d21c85615b14f347c6b164131e7cc096513, 0x7973fe7043705ed08716f56100005f14741501c79979769f6ab69b72569915285239e1b342b3c637037172985d1b300001c69f6ab72569969b05f14714941579780285237345f42b8537290238a587e11a5ed1b316f5611b300069f6ab401147, 0x5617014131872b46a41c860f01a34a4001e501a0004157298297997972392c225b01a01a0005ce01a01a0007d506201a43d42b0b708c45f01a0003c87d536e0623c643c7fb0b645f4467e70620001461260876201e560f000796013010017799, 0x4dc2c42241ac6f841882080c05f00001c79979714741514905f01a3cf85282902241140812815243082783170102d2f17e144e01a0001b305f14714941501c01001337a1467964be01779942b3c684072902380237387e45f11a8538a542c838, 0x89f8901470007960130100177997974284133fd2bb1480b673b69f0b600002f84c6ef29e4dc0b62f137f7e84ce0207d837442911708742f21b0b600080844e21c3740870b600002f34d81942729e8a44dc44d4676f813c1eb47206200002f84c, 0x26a44244729834a4001e61b300001c79979749f01a84c6ef29e01001337a1467964be10812640168e62c69f1476f84291f082082846089e5fb2f32b34ce34880c26985c42d1c826a44243e4472986f540057a1e615200001a29e01c010823020, 0x70416f08717025d06200001a05f02f34d81942729e8a44dc01c7970620b64357017041521b302037f8582f245a4601eb13c47206200001c79979749f01a84c6ef29e01001337a1467964be6f84291f082082846089e5fb2b34ce80c26942d1c8, 0x46e14751013c1eb2ff11947288c8082f122b4357011c870416f08717025d0b600001a01c01001337a1467964be1081260177974dc02f84c8a429e34d6ef81942705f06252715c46046e8096f85101ee37f1471191178082b22f122b1c8435701, 0x1a01c0b615281b72b0314b58095ca81a1eb2fc0b600079979716e83d4b18287d48194942ec42144f7e818d1182f20577042f615200006201a01c01001337a1467964be10812601779741584c8a429e34d0206ef1aa81937f8584272b243f460, 0x73b40069f1e334a34a00072b82883d1b318d11a01e36e00085540a7288853c689a0572c11b30007e46f80b618d11872b0578282c102183017000041529e8205b50b600001a01c0620b66f817029e8204291f082884a06200015272b170000062, 0x2c446d11a8142f27044353fe11121c2bb1481c873b4f369f7cc1bb2046ee11354b7d134a00001a06217001c01001337a1467964be79979772b83d72882843b1a936e2ff11824044c4524218194604948847e82c22f22b27043fe1112bb1481c8, 0x29c2b372a1c84f31e659e53c0ff39f06200042f45602702700071e79402702700006201a17034a41584c29e02037c34a00001a06217001c01001337a1467964be10812679979762d34a80980416e37f85881a4144b580d2fc42181d0b48192b2, 0x904e469a7252cf6a834a0003c80f10f100001a01c0107960130177b037a1464be10812679979706234a4dc02f05f84c29e6ef37c89c8094ce42982011757180c82884d4605fb26926a49442d43c4411cc8080272bc2f12ec4357012c2704, 0x1467964be7ce2040f84f344300001a05f01c79902f84c6ef1850f182080c82829e5714608584dc81644b11784d26943c0200620107960130177b037a1461081265f460b44340174069f6ab38134972513f08f8a64851735ad57638d2044e9173, 0x274ce26a44144206201001337a1467964be1087972bc34a2ec2961731e64435545614f355e7cc1bb1135610002ec01c01001337a1467964be0f819435a7cd0ff51c40169f60c6ab53a7ca32328c3495e556100071f53a53a00001c01001337a, 0x26128960c5096b332d2610007cc1bb7c411372655e57a00001c0107960130177b037a1464be1081261c84001e659e53c0ff39f39f00001a05f01c79902f84c6ef7011854357044dc29e82057146081644b1174945fb42d80c82885884d26943c, 0x7997974357017040f11855618081cc85b34d42744729839f2611e65db60b17360d40162c69f60c6ab2a317834962831d6b33ef36a2ca5f117300006201c0107960130177b037a1464be1081267974434aa57a4f30bc0f819435a2127a904651c, 0x4ce1175fb84d26926a43c4411734284133fd3742bb1485db5ee73b15017569f42708760e3391a55e822a08700001a4dc02f84c6ef05f29e82057146081644b1174945fb42d80c82885884d26943c0274ce26a4414428a406201c010146108126, 0x1a4dc0876f802f29e84c80937c37f85834d7dd1eb8a481942713c47246f6ef51011914705f11706201c79716f7014133b11a560b17300001a02f84c6ef29e05f4dc06201c01014610812679601301779979782057180c82846081685844b, 0x38d2044e917300001c01012610814651501337a7960178248630ff17300006201a01c01001337a1467964be1084dc02f84c8a429e6ef0878096f851037f85837c1aa34d8197dd4271eb88c14713c11980809047222b17344357a5544f37cd087, 0x22b00037484c3740004153741868338203bb6f83740002c469f6ab72562c7e40896ef20981903a38b36c0b408f64e37400001a01c01081d4b540a4048a222b00018516584c6ef17500006201c0107960130177b037a146108126090515173554, 0x1c0101461081262c41fb4154b562d40a58a8855d23c634889a0631b182159619337400001c7960101467ce0f844301320401738d17369f6ab72569979701a69b0f07404010627b037a4be7994a34e95571c77ca1134a80b98a61752c422b374, 0x2611c800068e40108701a01c01041529e1fc80858d57180c5b542734d14789042975484a37400001c17369f6ab72569908706201a0101461087997ce44322b37418539f84c6ef22b00062d11a89158a44c5f415039f00069f6ab62c68e40101a, 0x571b382f8210db4a54b11931ae0355b18151b30004e472567d64e5f56f425a00001a17301c01010806222b55437489116e83d40a68e40162d1fc7960131464be37a57a12654f69f6ab72569979769b0f008779918d39f4f343343b1c842125a, 0x72845158a8288853c634842183f75430b6187a30ff52f22b00018d1180571c800001c79701a17369f69b0f06ab62c68e40108706201014610812622b5544aa37462d8911fc58a16e40a83d7285d28853c643a1c882843b89a3481b140c06325a, 0x1f08206f084a39f00040169f6ab2d162c1011c822b25a57a4e92121c50be4f42612a53748195714212610004b171741445e37400052f5051c72274ac2ec04c26100038d2044e925a00040169f6ab2d11c87e410168e2d280862c89689116e40a, 0x60b1470002bc24244126100001a29e84c41514789c42734d81914700029e42939f2ff1b300008706201a01c0107960130177b037a1464be10812679717340169f60c6ab69b0f01b32d126141584c29e39f14789c42734d81917300029e6f8429, 0x1eb85080d44a41739f4357017041e229860b40400041321c39f00017308706201a01c79979741584c8a429e6ef1b32248230201aa89c1472c437f85887a34d7fe81942746046e01b89f5101eb47280c2ff11944488c16f8087012614133b1299, 0x11a2c438b1e381d0b45db60b44b1a488541d3c625940400014717308706201a01c0101461081267997971c87e440481b80485583d72844c82801e2181e388540c7015db3c636f4040007e401a14762d17308706201c40a72b4b52fc414809816, 0x46141725a45e4714588191a349c38a46d78c5c830b17717644378e8a661864f3400d958101a0007a30ff52f44300069f6ab40140a7288852187e417018d1c845e38b2d172c1e35f443300014717308706201a01c0101461081267997974042ff, 0x183287627637640094ea4f47cd01c00001c01079601379779901712610814637a7b001a06208717314762d40440168e62c74069f60c6ab69b7253fd69943543381b72b4b50314148918096f881d85085881a2c42fc80d16511a0b41eb1e280e, 0x2d87c955e6eb1470000187ba3267d10140110170907c32490620ff86c79a7a854c5f82d30870000180900147ba7c324912a7d106279a7a854c5f82d30620000187ba09001412a7d12497c30112c97aa2d38675f87237a761c0620000140117ba, 0x5471cf4b10007ba0140110170bc51f51e7c47cc1bb7262040095d730057f54b0611084ef4040000147cc1bb7c40180907ba5f72fd60237e1760000180900147ba1be2b11127c41bb7cc1475f72fd60237e1730000147c47cc7ba1bb726011204, 0x7cc7ba1bb7260112040170180900097ad7d15074b12f87a44ef6031c60611cf5754b10000140bc7c47cc7ba1bb72601120401701800917651f4047ad7d159b4b12f87a45224ef1c61cf06157556100001010812679679d7a40130902f87d1603, 0x5b50000110143007ba01832876276376471133156168a7685810002b232d37f6333635610007ba0140110170180090bc7c42041bb7cc7265612d87c91476eb4b154b3001267a24ef06166e7a82fd6236667a42205075b32784b10000140bc7c4, 0x1bb72620454b6f43522207bf2f861c1cf3287627637647686e268a7971762820095072787a75a15812ec1c51087f34b109047a5b50d34a40390656335e50004030d30d300001611e2207997970ed0097117e82372eb5124a92151bd2c4536181, 0x67b69d3f868b6a57793e17767780c10003c87e32620c10c20ba69e3fe69d7717732ba6bf6ae77633e0ba0006876c10ba60b00077c69377d8170c93d56b45f100006703b08f45d5ee00001101813e0147c47ba17301714b51f51e2ce5d73007cc, 0xc34a45ee6933e73ed7135f10ba3ee0ba0007c50ba0ba0003c87e326260b0ba7707720c10cc0cb6cf3fe6856796ce7797740c20ba0007777760c20007e326260b0ba68d7707728647732ba0c10bf0bb6946b16ce3d33f867e68068b33e0c1000, 0x3a26e23842b85b50390656330650001737977ba01401101714b1762ce7c451f51e5d77cc1bb72620430054b6f401813e3522207bf2f828200950727861c7a75a15811c51cf7f33287627637640900ed71176876a53a68a6e276c76d76e76f5e5, 0x180907c42041bb7cc72614b51e51f2ce79c5d730054b6f47f30655f87a77ec61c2f80650000110147c47cc7ba1bb7262041730172ce14b51e51f5d730054b1086f42821764b17970180091cf13e3522207bf2f850761c2787a75a15812ec0ba, 0x907970092fd13e4ea3a20ba4f114631c6e26022d87050c12b84774a10cd0ba00047b4a60cd0c10007970140117ba01632876276376413e4ea3a22fd0900190095fe2d86f41087217d270038d41052b2b847b47a0cd0ba0007ba014011173017, 0x900c162a5482a27c95164e90c10007ba0140111730170180900657141cf13639a69c13e7a42f87317973287627637640092490ba4ea7f652f5a12a22260c154a48847738d2b80c100009f07637f45b2b20c10000140117ba016328762763764, 0x7c361d5f87a80cb0007ba2d30187bd1cf00901401111327c8128245027a352f5991550c20000657ba0140111730170180902f87a47141cf13e13639a69c7565a53620c137a7b052f0c100006501817313639a7ba01401101771413e1cf7a42f8, 0x147ba79a72662b51f0000111464f10160900190090147ba7311132d38747ca55881821233e00001101431c1464f17ba72127c8187262ba0000180900147ba61d59779a7a87ef5f82d30cc0000180900147ba7cd1cf7bd7bf7cb54c2d30c2, 0x79475e74973030d31a50726c33e1b024e5973951b00007221d954a35733e00001901611e7f62207ba7d10140114f114631c2ba33e1947aa2788187ef5b35a12d87d21c52ba00001101431c1464f101611e2207ba7d133e51f8181d38742f833e, 0x5f42d86f47f31087215580f838d1c52fa8612f85067ad7ef5162a25d511e4ea3a241052b2b847b47a0cd0ba0000160900190090147ba01131c7a75f72d87ca1b07d122011e7c05b32f82785071b000009069c5a11c57a11b01b000079379271e, 0x6883c577067a68767e0d03d60d468b0d40000cd7973a27115ee67f0cf0dd2cb7167133ee3e56883c57705f367e0dd0007973a27990ed7113ff8107133c33f06850dd0dd0000dd81c0dd0000140117ba0163287627637640900197970090ba1b0, 0x4860d47132cb4363f08103ef3e67013c37046c36853e781c0e24161b026c3d16b70d57eb6b60d50006b76c80d73be6f767f0d50d50007c50d70d70005bc66b25926c00068d6800d01b00007c50e20e20000cd7973a27990ed7115373ee3e53f3, 0x68d3f81b00000167ba7d17973a27997114283fe7043ef7152cb7167133e56886c28653c56876833ea3c003d0696b863a61406703b0b963703d0000bc00971147b0de09f0d54c54b21a10d70000167ba2fd7973a211e2207d17990ed7110cd0dd, 0x8181267b02201c55057d12fd61d0d77973a27990ed71109f0d54a103d5ee7013ee4137133f32cb8103e60b83c30e20e66163e70d50005ce0e60e60007d50e677a0bf7256950e60007f83c30c06856953f05ea6f31b00e60e600077068568b687, 0x7b05051267973287627637644ea3a27d17990ed7115f42fd61d5ba6690d70d547703d5ee7013ee4137133f32cb8100b83c36853e76160e60007ba7aa01401100911327c0192d38127ca01609032354855821238d32876276376411e4ea731874, 0x3ee4137133f32cb8100b83c36853e76160e60000160900190090147ba0110ba7aa7311132d327c7ca32355854821238d11e8748180e61460ba0000160147ba0090ba1137ca0903235482200192d35581c581211e01121238d7aa73127c874818, 0x30d0000167ba2f811e2200907990ed03d3f04834a47130d426c0007110de0110167ba7d179c7973a211e2200095b52ec3fa05232d0cd4995364d710d10d0000167ba11e7aa2207d10141947ef7c02f87973a27990ed00971147b48403d5ee701, 0x22071105e81c48303d0b87012cb3ee71305e00001611e2200ed30d71305e3e705e0007973a201611e2207990ed7117132cb4363f00c070170431a4830cd3fa7e823751205e0fd3cf05e0005ee61631a0000e20160907977113ee8654834a40d4, 0x8185d67ce3006540e610d26c7013ee7132cb8103c305e05e00005e0fd05e00001611e2200907990ed7116853f07135373e50fd5ee4834a40d40fd0006950fd3c50fd00077068b6851b00c03ea0fd00068c6863f70c00000167ba2f87973a211e, 0xfd0005356200610fd00001101901611e2200147ba7aa7d11947ef1567b07c02f82ba2fd05e38d8182d86f454c61c30005e0000167ba2fd01911e2200147aa7d11947ef1562260117b07c02f879c2ba3287627637644ea0ba7970bc7117d22d8, 0x2207990ed01401171130007048303d7013ee4133333f57133f32cb8100b83c37fc68567964a3e730d3d36b731a0005ce43430d0007e81b02ec33123700079555a1b00000140167ba7d17ef0bc00947b10d10d0000090140115350fd061300636, 0x2f87b02a222605e5ae86b7ce38d5582d82c22ec3fa0fd10d2b237f1b023731a56130d4774830cd05e0000167ba2f87973a27990ed71103d7013ee4133333f57133f32cb8100b83c37fc68567964a3e730d3d36b730d0000167ba2f87973a211e, 0x50727c3fa8745067ce0467fd4870fd0007ba01401101701885f7d122011e0cb0097bf7cb0cc7c331c05e5077f627c5967a352f5992268120cc0002ba7970140117ba01632876276376411e4ea3a22207d10ba0900197111947aa7ef79c7c0156, 0x52f38d2121268743230900bc71159a6690615392b237f1b036d36a0465804a11a130d47b4c50de3570007955551b000071f51810d00001400950732301127c7970fd7e82c22b25196360610fd0007970140117ba0163287627637644ea3a2009, 0x1639a7990ed71103d7013ee4137133f32cb8100b83c36856793e76176160b93c00000bc00971147b0cd0de4b24c51a13950007970140117ba01632876276376411e4ea3a22200190ba7d105e39a0fd7b04e90be2ba00950727c31b2c210d1c5, 0x1101701885f7d122011e0cb79732876276376409000905e0ba5072ba4ea27c3a25ae8742c22ec0fd3572b27b079a4e938d1b03950cc00001639a01401100950727c8743237ca7ba32876276376411e4ea0903953c04a24a10cd3950007973a2, 0xfd7b04e90be2ba00950727c31b2c210d1c552f2127ef38d1268743230902fd61d6690610d70d55394772b237f1b036d30d0d50000187ba1730650c185f7d10140110170900cc7c37c924961d79a7a854c5f82d30cc0001730650c10cc7ba014, 0x2d386755872372427c7ae2121c52fa5bf1545806331bd0d50000c10657ba01401117301779701800985f7d122011e0cb0cc2fd86c05e0ba5070d52ba27c2ec5ba2c20cc0007970140117ba01632876276376411e4ea3a22200190ba7d105e39a, 0x7fc63545f0960fd0000b88098190d94606b80970fd0004030820820007ba0140110177a879a01872172427c7ae5137b02a28185527bd1c55990d70000140110cc0ff1c70c10651734b17ba0170180902fd1cf3047c324937a7d07d12c966e7aa, 0x2fd2350007ba0140111730177a879a0650c10cc1c70ff0d50624b17970183287627637640900097112af54c75322011e2d35f831c0d75ae8635068745584ea1265f438d3a22c22ec32d2b204c5a763337f1b047b4772351a10824ab0fd1220d8, 0x1540007ba0902fd80627f0000c10140110cc0ff30071117379732d6333237ba0170651c70d506201832876276376436336a76868a3312af22011e4ea7bd16d59916d00079379075e74927f7c150250316d16d0000187ba6972352af000669664, 0x7ba0140110177a879a0905995137bd7b022655838d86b81887472116d0000110140fd3007ba1730177a879a0650c10cc1c70ff0d50624b179701809000971132d63316d37f2b25f727f31c7f310872186350655827836238d1c55ae86b154235, 0x7ba0140111730177a879a0650c10cc1c70ff0d50624b17997970180900ed0090fd3231542ec19022011e86e5b351316d31c7b02261c55587bd8631d372479c5f47aa2c251c8781814f02351bd0fd00079d7967a37a453623500001811e220, 0xcc0000650090147ba0111be14e1127c42041bb7cc1827264ef37a0c10000180900147ba0111730170650c10cc1c70ff0d50fd86886922086e86d31c7a75f85b32d362b0650000d50140cc1c77ba0111730170180907a80fd7a57d12535d50fd, 0x7c50020020003c80020020004030020020007973a20160147cc39a3237990ed71103d7013ee4137133f32cb8100b83c36853e74c361606806703c03c0007c503c03c00003c03b46503c0005584e92260d50007997971f80a60a8636052054469, 0x7ba50f7b04e921275331b0014890a60a80544690520010000190147cc01611e01122027c50f7b04e90be38d7ba2121083287627637644ea7ca09003c4a24a14864850010010000020010010005c20010010003c80010010004030010010005ce, 0x3287627637644ea3a27992200ed7112ec87828a5bb1e03ab3ac58045b46908232f50918113400144c3951154ab04867f72503b4774860d47132cb3f018a8103474964218280020000147cc2ba01639a0095393237ca01127c11e220799019797, 0x7117fe28a72f5bb1e03ac58013408245d44c1154ab04867f72503b67e4774860d47133f018a6854960ce0b800001811e0140117ba3287627637644ea00947b47703c0680000116f47ce0650bc1e101811e01486c81812600986b50727c7977ba, 0x7110650bc1e179700232d01401186c0097ce86b50727c01811e7ba3287627637644ea3a27992200ed0013955af28a5bb3ac8795092c40b80b80000116f40180907ce0bc1e179711e0147ba3287627637644ea3a21b081812627c79986b2200ed, 0x86f86c0657ba3287627637640900097110ec61d0bc0cb1e17f64ea86b7970cc3a250727c0d52120be8185997b000232d06809f0b80fd5af28a5bb50914d0b800001401127c7ce86b01811e7ba3287627637644ea2203950464c44ba03c0fd000, 0x33329571333841a43e18a3b61e57e445e43882313b41513b0006555ff32d2e42ec7e80ec0000180147ba0b82f87147c41bb7cc5225972200b800006501401186f86c8718720ec61d0bc1e131c85f0b80b800001811e2200118717a36f47ce014, 0x11508231a4a913b0007ba01401101714b0bc7998792c40097c91c785f7ca50786b7ce71179732d53638d01811e3287627637644ea2207cb1137050ed7e87fe2e472f5530821344a945d13b70126c03d48403d0002c47997970650ed7113ee413, 0xc10170b814b7c91c771485f7ca00950701822011e0cb86b7ce2ba61c3007973287627637644ea3a22781137be2262a27b07f67cb70579c0bc7990650ed71132d6555361e03ac8792c403d5af5b713b54e1152e445513b0000ed71113444c470, 0x4690cc00001611e2207ba7d101900901401127c7ca3237cc39a0cc0ba7cd1cf7bd8247ef7535062d37a381252f5991550ba0000147cc2ba01639a32301127c2207ba7d17970090ba1540522ec05e31b2c20ba0005396360611540000110147ba, 0x2261550cc7c42045b35a12fd1c57a32c930054b2d88756026570520540512ec1b74a47e82c25ee2eb5124ae06118411057f55c2150190000ba0090167ba11e1132207d17c02f85077bd79979701401186b05e7ce1f80a60a80cc300632052054, 0x2205122ec2c20140117ba3287627637644ea0190900ed4cf4840d426c7132cb18a8104213c380a4960ba00001101430001901811e0703c04900510000160907117970e87990190ed0090147ba0117d122011e0ba1137c02f87bd5071942787be, 0x7c95120095070cb86b7ce2ba61c30038d7973287627637644ea3a22781137be2262a27b07cb70579c0bc2d87990650ed71113b2ec87845b7e82e45ff1e03ac55346908232f4a94ae5361340512f90c30ba03b5286a377d0c40cc00079701811e, 0x3d5b70cc0000bc79901885f11e2205128792c40110143007ba01700950786b38d7ce7973287627637644ea3a21130ed71145b46908232f3324a94ae5360511342f90ba0c303b6a31100000147ba0110c10170b87ca0181c714b71485f11e220, 0x32d32f4690b80000650c17990ed7117977ba0140110170b82d80097c91c77ca11314b71401885f11e3287627637642200cb4ea2ba50786b7ce0ec3ac3ab0bc1e061c30038d3a22787be2262a27b07f67cb70579c0905120cc2372e4553110331, 0x4ae5361811340510ba2f95ee0c35286a377d0c40510000140111c70ff3040cc0000c17997ba0140110177970650183287627637640ed0097110b82d81c77c97ca14b11371485f50722011e2780cb7be4ea86b2ba7b07ce0ec3ab3ac0cc14d536, 0x1c50be6f48187b05050020020000180b81cf0c185f2ba2202ec7e87990bc87879713e0140117ba3287627637644ea3a20170650ed0097112d87ca7052e47cb1131565075ff79c5d67b02a222686b1e03ab3ac3007ce38d55345b46908232f4a9, 0xba58005100071101813e1cf0140117ba3287627637644ea0de0178187b02200ed13444c4701154ab0dd4860d47132cb8103773894740ba0000ed71128a2924450510000180b813e1cf7ba0140110c101709085f2200192ba0510d530421238d, 0x67f4867250d467e7133f018a6854960ce0ba0000180b813e1cf0140117ba3287627637644ea0c10cc30487261d85f0090170900d538d86b5072122200be1c56f48187b050506809f27c12671179700232d2ba0bc7990658792c40515bb5091e0, 0xde87261d09f0190020fd27c1262ba7973a20bc7990650ed0010511e33ac5bb66a28a1a110d5bc0ba47d03c0c34860010002c471101813e1cf0140117ba3287627637644ea0de0176f48187b02207973a27990ed1343b842a7541154ab0480dd, 0x4c40dd4860d47132cb3f029b8100ce3c303c00067e6854c10ce0ce00001822003c0c348603c0001e31502c40ba0007110180b813e1cf0140117ba3287627637644ea0c10cc85f0090170900d538d86b5072122200be1c53046f48187b0505068, 0x4ea0bc7990170650900090d530421238d1c50be6f487286b81861d5077b027c5050680fd09f0010ba05103c5bb50914d0010000cc85f0181cf00950706801401127c2ba01922079713e7ba3287627637644ea3a27990ed71128a10d5bc44503c, 0x170650ed0097110cc85f0022200192ba32d0012d87ca7057cb11315650779c5d67b02a222686b3007ce0e60ec5361e03ac14d51203d3fa0cd4904993c00010007110c17970b80cc00232d0181cf85f2ba01922013e0140117ba328762763764]
private def sub_c_0_5 : List Nat := [0x180b813e1cf7ba0140110c10177973287627637640900097f64ea3a200135a7312f87a413639a7ef52f7cf1c669c7c02a22265a136254a31c38d5d64102d852b2cd2b80010000c17970180b813e1cf0140117ba3287627637644ea3a20bc799, 0x5ee0bc7990ed7118792c400203c32d32f4690020000140117ba7c328273186c0ff7aa37a0ed00953663359d17b13403c47003c0000142497c371103c2cb7133e537669667538803c00056d37738947403c0007997970ed711291292445002000, 0x37730946603c00071153737633c46503d00046a34d15a03c0000140117ba0017c32827317aa86c0ff86727c0180b81cf13e0c10170907c92d355838d37a7973a241052b2b80652491317a287500921247a0cd4c786d0997d022086e1c52a2505, 0x3c53663359d17b13429168c3b82ec75403d7133ee7013b33350c06620020000657990ed3ac7ba0140110172fa1c57977112cb4363ef70437b3383b566303d0007990651e32c47970ed0090117111bd32d32f5808b645b03c13403d7132cb56d, 0x6933b85ee08448603c0000140117ba0017c32827317aa86c0ff86727c0180b81cf7d02200c10177c986e13e0902d35581c52491312a25050657a287586d2fa38d21237a0bc7997970ed0097113a241052b5ee2b847a0cd0994c70021e33ac2c4, 0x840005ce60b0680003f03e72bb0510001c01e345d03d0000140117ba01832876276376476868a22013e0ed0092c403c1bd5808b613417b3b86930845ee48603c0002c40140117ba01832876276376476868a22037a13e0ed00953663317b134, 0x86c5581310ff86e21238d1c52a27a286d87550500276868a03c2171c01e303d21543c8795808b63442601346931b732d59d3ab14d4854890517135373793ea0686746943870010007997973f33ea7040683343f68094606a60840680005c2091, 0x25ee4834a40d303c0000140117ba01832876276376476876a0ed52869377d8170513ed3d57136b45373d23f36c10020000180b813e1cf0c17997ba0140110177970653287627637640900ed0097110bc0017c37c92497d02822207aa7312d3, 0x3525d772679c2822203008720197bf54b2f87f310887461c2787a75a11c503c3a24103842b847a0cd0994da49b4045610ba87846918132f5360010000187ba2f822013e1cf01401132876276376409000976876a68a41033153a76c76d76e76f, 0x1401832611e01c2497c30117ba32876276376476868a7d10177970900872fd1cf00186c2820ff7aa2d386755813172321263203c36d06800079558403c0000650180ed0090147ba0117110c17970177990b81cf13e0017c42041bb7cc14b51e, 0x38301832611e2207ba7d10140110170907c324937a0872fd1cf28286d2d34f15581311c52a25055ee4764860d308400038301832611e2207ba7d10140110173287627637640cb4ea7c908786c2fd06800001832611e01401c0687c901c000, 0x7970ed00947a0920c30658754900ba33187818146953632f0c300001101832611e2201d33837ba7d109000953564d6328750614cf0c30000140117ba01832876276376476868a0090b80c347a0c000076876a4f468a76b0d30b800071f514091, 0xec0007960130100171c500932324930054b1131c72d30bc0160900ed7117997972c42154f00dd1c045d1b71e33318062b25610e60dd0007955730e600053563212c0dd0004f05361bd0d400004d0a007745c0ce00038301832611e7ba7d1799, 0x3d0000140117ba0163287627637640907990177973003232490ed0097117c431c2570bc61c54b2fd7a81132d35d21c722011e8187bd5991c50dd1815120ec5f403d3b842a0821154ae4ab0b836303d0000110143007112c22ec3312b25610e6, 0x31c0ff3830187ba3267d17997970ed0093310d403d2151bd6333443b80b804d03d00004d7fc4080a046546a80204d0007fc40883746a0a000004d0a046804d0003b80d87fc8534385dd45f2d41c26b10b80003830187ba3267d10ed58003d344, 0x1401101701832622011e74b0901c73837d10ff8717a85997a15f831c1d37997970ed0097114840c30ce03d53564d6320ba04d34412f5802c421503d00045d83704d8534737fc80372f04d0007ff36a04d5806331e02b75dc04d0000ce011014, 0x76a38332611e2207d17990170900bc01c76b76c76d76e76f0020681c70ff86e0840cc4ea8717cd7bd7a85991c57a15f831c86372372427c79c0d709174b7e87fe0c003d4ad0ce5cb69404d04f0a245e01c0005ce04f04f0005ce07904d0007ba, 0x7647682047b041061d87204d30063272654b2260917e87fe68a7997970900ed0097116930020513ed53a71369472f5373ee3c536a68867b5802de3db21055d0020002ce87300104d0004764a40d303d0000140117ba01832876276376476868a, 0x7c42041bb7cc14b51e87359b7c086c61d2787bd5138727b02261558714105a11c503d5ee00269276f6fe76e3bd6c476c76d0020007ba01401101701c7cc1bb3838737c459b27801832611e2207d186c5131555a11c514b51e7c07bd328762763, 0x11e2207ba7d10140110170097c42041bb7cc14b51e87304d72659b7c086c61d5392787bd0195133008727b061c6324100613842b801c4da0cd0190001464f147a01c00038301832611e2207ba7d101401101732876276376409076876a68a01c, 0x62232307900064b67709075e73001a50a22a10b6f404d31c5f76022fd0680000907305f45fe2fd04d0001a21be01a10e70723359122a0ff0095197197ad1947c47c387254c03d00064b6770904f17ce38d8630d501c0007970023a2383018326, 0x2f87bd86b0a20b86330c00007223420b80007923050a200001a03d70727309100064b67709075e7301e11be1a203d06812d08459e31c0791c75f75de2fd3236025bf7aa03d00064b67709075e7300ff6f407931c5f404d2fd7aa5ba0840005a0, 0x38d0913260a20c35360910007901610c300073027875e19475324964b6773007ad7aa7ef79c3620907be2a22261557bb01c54b0c06f41d35d50912f87bd3041dd0a235830f6240c000075e24964b6773007307ad1947aa79c36254b6f41d3091, 0x8ac0ec00071e20f0dd00010200b7677627630d400001a79679b79a0130100170180193833260912fd5067d122011e8740870ff7ce0cb8180c000075e64b6777301947533007ad7aa79c01a3620900c015d13e11e5432536975d22f87bd6f4558, 0x6d83df6796b43f93f16d10fd0004e47256a07186a877b77d3cb4013be71b68e3c76a13ca3bc0fd10d6796f63df6bd0fd0000fd7423f93e967c6c73df3da6bc10d0006d56b43df67c3f43f96ce0fd0003697b601a75e03d35858354d8b20dd707, 0x7f43f667c3dc3df7556b93f73cb3cd6d011000068e4e47256a83c76a16a071b71877b1103cb3cd7753dd6793f73f96d011000010d67c3df6b96893d41100003f63f96cb10d00068e4e47256a83c76a16a071b71877b40177d3ca3be3cb0fd6b8, 0x7c42a61360001a21be7c91c77ca10b6361837a450d1150007aa1943697b613379c01a0ec1102781151e11be1a22145915d879b4f08b653c0ec00079c01a54d8b210e7078ac7ce7a31c34ef50e7bb11500069f6ab72571871b0fd6a16a01106be, 0x16e82846682081961015600001a10872455e15400072172455e13b00001400b0137ad71a0ec8b47b71a754e1360003691947aa0ec01268227874c35813654d5832b12337cc1bb7c46365d77a47a85a10ec0002781941e11be1157537cc1bb, 0x12d1b01bd51a1c20007ad7aa54d1bd0007ac79b7125d86ac12f7991b000018201a4ef0091907ac2568af83e3561a100079a79b4ef19000001a7127aa73150618200084c41917317b00041516116d17300084885237344d16d0004152676fd161, 0x6cb07c24e00025812d51c23700012d12f79921700003775e69f6ab7256900e469110228b01500b0136187a263157e61b0fa1557a83ae48120f1a048e2100002937ae5ba20f00010228b75e69f6ab24e50213f1dd00001400b0138af1a118014e, 0x4ce02044b8a33485fb05f42d45317c26926a44243c4416f51c24f138d1361dd19221008f13f4771a020767c6287a263124e15400003775e69f6ab72569017c6916fb3ec62c10228b0d46fc74001357e3f914857b3d558e21725823781716948d, 0x41480d80924e00002f72b21000041584c89c1dd00002f29e84c4dc82045c8096f88161eb37f46137c7dd1c200003775e69f6ab7256900e410228b13b01500b0140131545fd7a48ae69162c68e40157180c36c15641517b29e18b6ef460858816, 0x4125db12f5197ad7aa54b76620a52c29200069f6ab7251e11e269928a0001c215625781b26c45c2730008160b426046d81926c00034d37461057126000015681b24e1708191dd21036c80945c8580b446d25700015681b1b71701dd18d210610, 0x1a229b3fe18753129200059e30b7255c83218a63be6c16fa3186507c47c34eb8995300e512d47761a06729b00069f6ab72541781b80e6f801a01079601379739f69b6994350f01a35c829220a4e70753614df2920007ce20a52c20a00078c01a, 0xf148b0990486a78a63be6b06c16fa31831c6502b700018d3fe1875312af00040185581d2c418d2fc0b481b02f72b8098586f841480d46181946d1eb45e69f6ab30b72549c68e16662c47111a80e45838a89174023f62d8504171270312921be, 0x69f6ab30b72549c68e16662c47111a80e45838a89174062d85001a1be1a22af2b712d61a0672b86b03be8a62ce4cb4760f11da1482af00009a52c0482ce00030b7256ed20a47609a52c3218a63be6c16fa31831c6502b800030b72501a50a531, 0x1a34e72b72b852c0db4762ce3e48a629200069f6ab4013be0b92ce2d42ce0005664ca2d40001947aa4a62ce0000ff7a36512b800072501a6b04cb3be2ce8a62b700040185581d2c418d2fc0b481b02f72b8098586f841480d46181946d1eb45e, 0x5cc71c3d974a3454952af00040185581d2c418d2fc0b481b02f72b8098586f841480d46181946d1eb45e69f6ab30b72549c68e16662c47111a80e45838a89174023f62d85041712701a2922af01079601379701739f69b6994f131c0f07a7435, 0x85581b02f72b8096f841481d2c418d80d46181923f69f4012fc0b485846d1eb45e6ab30b49c68e16629211a42f4598866f452d72552c0db74023d58c41780e62d8502af01379739f69b69931c2d80f04351a348b4cb4cc12f3e45de8a63233be, 0x18d2fc0b481b02f72b8098586f841480d46181946d1eb45e69f6ab30b72549c68e16662c47111a80e45838a89123f23d58c45941742f62d85003101a2928866f452d52c0db2af64d1be0541c139f6991a34cc4cb36120d61847606729200001a, 0xf22b73216af3be6c16fa31831c65021c0006f801a09a1da47606761a12d08148b2af00030b7993901a21be72581b01a29b21921c14853112d62e0672465c70da47653c3c95290127554cc5111830ee47921c0003c80da0da00040185581d2c4, 0x71f5232af00069f79769b2f229200040185581d2c418d2fc0b481b02f72b8098586f841480d46181946d1eb45e69f6ab30b72549c68e16662c47111a80e45838a89174023f23d58c62d85041712701a2927991be1a265221c2af3eb52c148219, 0x6800085581d2c418d2fc0b481b02f72b8098586f841480d46181946d23f11a42f45962d8501eb44a23e45e49c80e45841712747101a40168e62c74069f6ab89138a16672530b28a21c2921be1a210e6525312f22190f22af29b48b099219000, 0x32f6152ce00064b67775e73001a0842d81c77c97ca72621c04d4f17b428a2f07ab29b0002f07b450b28a00071211321c00009075e7305f75de2fd3236025bf7aa08400064b67709075e73006812f08459e31c0791c75f75de2fd3236025bf7aa, 0x1f400006573075e64b67701779909029b7c47c331c3a478c86318204d0362d87f322f55886a1c50be2fa7a225e03600006564b67709075e73004d2d87f35581c50be2fa2ce5163237ef0367a50360000367d154862a7bd0360002a218425e2b6, 0x2ce7c37c908403600064b67709075e7307aa21c7ca3230845e331c22031b2ce00064b67709075e04d29b31c30f0845d47ca2205b229b00064b67709075e73004d31c7a70847ca2e37265a155f2f07b47fa0be79f1f47a054a0b829b00071e1f4, 0x74e75003d79779901739f4357017040f21e21a32f206806575274f03648b29b36227850f13e11e5ae69731c7a77ca5b303600064b67773001a51915d79b50f5ba7bc4f109971029b00079906806573075e64b67701712f0360ff6f47ce7a329b, 0x69721900064b67773001a06551915d79b50f5ba7bc4f14e506500064b67773001a36219450f13e15d5ae4ef4f106500085581d2c418d2fc0b481b02f72b8098586f841480d46181946d1eb47111a45941742f62d01a21973075e64b68467774d, 0x4e52044e85577c92ce00064b6770908631cf6f45f429b00006564b67773001a4f121929b4e57cd7bd4ef5027128ae21900075e64b67731c4f109073013e15d5f74ef1c77ca72629b00064b6774f109075e7302207bc5494e555425813e2d8017, 0x64b67775e73013e11e15d2d42de1c77c95397a42f81c62d400064b67709075e2536192de00073015d11e13e64b67709089b2aa6f42f85352d400064b67709075e73001a21929b2ce13e5f46f42d81820f85f75637c421900064b67709075e, 0x174b17042b23fe2bb1483044f131c09a1904fb3d76c33051bb0ff1c74ff1822492826f97ad06f4872190005c206f06f00064b67775e7302d43043d73051bb0ff1c722f4ff52a7c32491792f86f95363040005446607c330500065d4fb7ce304, 0x23670730548b6f47ce4fb0757667ad7ac51930900001a7127aa51930500043570430400064b67775e73003685581b02f72b8096f841481d2c418d80d46181923f2fc1eb45e49c62d85041712785844a11a0b445942f01a06521923623a797799, 0x7307ac15d83e2ce7cd31b00064b6770907306f47ce5547cd4ef8ae71231a00064b67768175e73001a3097972367072330ff30d72a50c0bc3237391031b47f031800064b67775e7307c32497196f930d00064b67775e73001a3b10a62f2304, 0x64b67773001a7cd8634ef4f132100073001a24415d50f2ce7bc24400064b67775e73001a5191944ef2042444f37c924400001a31831a50a3217973b170130429831800073001a31a18250a64b67709025831b53535a4ef83e4f17d1863549321, 0x23f11a2fc0b480e45862d8504171eb12747185844a45942f21930921900031831b3092b17973090003317973b131b30431b00024473001a31a18209029825d70131b3212ce54911e31b00024473001a31a18209031b2583212ce54911e331000, 0x7bd7bc1cf5437d111e30954d1d37ce4aa54f0460753664f22d531800064b67709001a5494a322011e0677873fa3096f47ce0464aa31800011e2207307d101a18250254d2f819450630900003685581b02f72b8096f841481d2c418d80d461819, 0x7302d81c77c97ca21c04d4f131c55e72633200001773911214717632100064b67709075e73014e1517977990177013040a612f29c3187ac15d7127bb54d7cd2125494a30690674ee7873f631b31b00071f7954ed31b00064b67773001a3187cd, 0x4591eb47162d85041712780e45845e49c44a23e81923f03631b64b67768175e7301b032131833229b7991877977040f031800064b67709075e73001a1760bc5571807cd29b1f48b629b0001767cc0dd1bb7c42041804f072617600064b67775e, 0x3660d931800001a4cc4cb20d4e73663e320d0006ea2194cc2190006c039d21900085581b02f72b80985881d2c411a18d2fc0b445942f21931810e1117977042f211100085581d2c421921702f72b11a42f81b8096f841418d80d4618582fc0b4, 0x23e23d58c41712701a01079601379779901760c29269b6991870f03fd29820d7ac7127bb54d2124ee3f953368b7a30f852c2b771c3e416b8a616b00081901a20d19435a51b5066f47ce0464aa20d00001a21920d3187ce64f52c0db20d0004e7, 0xa00b73273673873a73c73e77d3bc3be1246db6de2d554d5d81d41b000085581d2c421711140118d2fc0b481b02f72b8098586f841480d46181946d1eb45e69f6ab30b72568e47111a80e45862c38a49c16689174003623f42f45962d85044a, 0x6ab40174077d3be68e62c3bc0fd01818014e16612701a20d19479a35a51a5062907ce5c42194e71886917ed21900001a19435a78c50631c7a72b821900001a00b6db1d419551a2892905bf5ba31c20d00021769f6ab01874062c68e4011b000e, 0x20d00001a19435a51b51a5060462906f47ce4878b84aa4760520540b98872b800018014e01a3c901268200a3eb18374c19479a21251a4ee2902893df5ba5bf68b3972b700069f6ab74062c68e40177d3bc3be2195296ed6b16b018821900069f, 0x5c854d0db18748756729d21900069f6ab01874062c68e40101a00e00b73273673873a73c73e77d3bc3be6db6de0c927b2d548751a54d8ae1a734052d8b666407521900001818014e10e69f6ab72540168e1667401eb1272192b72b820d6da202, 0x85572b6f881b41485081d2c418d2fc80980d4614171eb45e49c11a42f8580b445944a23e81923f46d03611189168e47180e45862c38a40169f6ab30b16b10e14e1b020d01818021772516601a2191bd51a1a72908af8b67ce20a64f18252c506, 0x45862c38a89101874003623f42f45962d85044a23e49c23d58c41701a21716b10e14e1801b020d2193c96a752900a3eb6ed8860d91bd48751a7b71a72908af1da5ba5c80921871884f84cc3c12b70e858688706c0920008074e02b700062d02f, 0x5317ce2af0f23c90d948b1b000001a4e500a16b7ce70716b00001a4e500a00b4f17ce20464f52c4e80db7c924955125d08148b16b00011140185581d2c418d2fc0b481b02f72b8098586f841480d46181946d1eb45e69f6ab30b68e47111a80e, 0x5311bd2b120d00000a68274c3eb01a5192982902bb51a2051794f320d00001a4e572541742f6f83c96a75296823eb6a28860d974c71d1da47848b0672982bb2054e85782491da0000f22bb5313d52050544e85707c91da00001a2b12367072f2, 0x52c18220d0db7ac83e54d48b0810810004ec01a4e56f820d4f17ce64f70752c52a0db32c2192b800e00b38d33088f1554ee5333df20d00001a8821bd48b0812b800001a51929051a59f79e2190004176f801a3c96a700a0d920d88248b0f2081, 0x8580b41eb80e46141745945e44a47112745881949c23f46d03611140168e62c69f0186ab89116638a72530b0924e54ec0810107976994f17ce0f029864f52c48b0db0360004ec01a4e572542f23e81b80946181985816b1b01da4f17ce64f0f8, 0x40168e1661da0004b516e83d82843b02f72840a8851a972d42041b18d8194211b90001b97ce6a21b000002f44c38b11a16b00061075411100008118b8200920000364b508100062d02f01a81d8552c481b72b03141418d11a8096f88502fc80d, 0x2ab04647e0548873be80071c4ef55e3397126b117131b00069f6ab7404010460486a78a66f43be8004ef55e7121076de31800069f6ab7252f52925312b12b800001a31a7bc2f250f7972362190001da73031a15d2f24ef79719435a7f720d000, 0x364b516e82802f72840a8853c61111b016b43a83d43b62d01a81937446017036e2c14940281a91b911824045288483c46b7e882120d4e521940168e69f6ab30c7252b831847e0f00f22bb14853131b20d00069f6ab7404018193744f931d, 0x2fe44e23e47546083d4681b016b01a2f22922b54f92362ea59831b47e0f20a82bb1488873be80071c4ef3b631d5b12ae3e36b11717128b332100069f6ab4017408873be62c68e39d6b16e03bc8886cb0c931d00004b0995b131b0005c204b04b, 0x4f92bb1485fa0a88873be80071c4ef3b63323350c96ce6cb3bc3320005664b33350006ed3e48ae78071277e6da33200002f0364b572816e82840a8853c611169f6ab1b162c62d20d42118d1180210638212ec68e27558a01874040181544f7e8, 0x18d02f11802181544f2ec7e82fe44e1c872840a8854753c61111b001a40174069f6ab2d13213320486a28a66f43be80055e4ef7126da6de2d532100069f6ab7254b562d58a74062c68e40116e82802f72840a8853c61111b016b83d47e0f00f2, 0x2f72840a8853c61111b001a2194e520d42111836e81544f46073075e09064b31a15d6772b51524ef7196f484431c3210000364b516e82820d81544f2ec7e802f72840a8853c61111b001a3217307cd2194ef15d2190000364b516e82820d421, 0x47e38c4a10f25980662bb1483aa0a835288719022a3be0b95ff71c4d739d3b60eb35635731d20d00001a1945197ac5d97b62035c63570008074d93560005c20eb0eb00000e00a00b3423520000ff7a36033420008866f43320000364b516e828, 0x7071522b50004f11db6a22190000364b516e82802f72840a8853c611116b43a83d62d01a1b020d2ec8154214687e846047544f18d1182fe23e02144e0638212194e532140168e62c74069f0186ab72c8832753325542f22922b54f92362ea31b, 0x3314016ab72503b2d14785590f23560004f102f0364b572840a8853c67e418d89a1b01707960131521820f82044e85637c932100001a0103c96a773731b0d967868e62c6ab27503b48331d00001a70750233168e62c27531b0000364b502f01a, 0x72c27559631d00009024433111e79754925924400002f1700364b572840a8853c67e418d89a1b02b501a31b2ce69f31b00002f0364b572840a8853c67e418d89a1b062d16e8281180210638211703748192ec1c831d32131b35631b00001a707, 0x17018d11837445e38b02189a8190632ec8211b021916386369f6ab31d1b116300002f0364b57287e418d38b21917040a8853c689a1b02b562d16e8281180210638213748192ec45e31b24440169f6ab31d16388303b5594a30f216300068e62c, 0x15b0007e869f6ab62c68e4010364b540a16e83d82843b02f72888572d43a3c662d26484527540c83145736e11a2d18380282b589a72c1b103b5b14a320b0f214826400068e40183845e46b30c31b00003602f4b572840a8853c616e82862d7e4, 0x2f279715b00003602f4b572840a8853c616e01a89a41d7e82447077972b52f22c145226400001a2ce2442440000364b516e83d82843b02f7281a940a88562d31b15a41d26482106315b15b00062c68e16e82883d02f15a15b02146b11830a089, 0x49483c01a32179725848b0ab0f20542bb6df71c35b3395c935600001a0f025948b32100086324424400001a7072f27972f20000364b516e83d82843b02f7281631a940a8853c601a15b86326418d11a15a45201e4752404948847e8244707, 0x83d82843b1a940a88543a3c662d01a18d11a15a42145201e83847545e81975440c24046b49488483c7e88212f224440168e62c74069f6ab16634872550252a52c22720b2096288a60713be35654958a8005d40ab4900b94994a87121076de357, 0x3c689a16b21915b1b962d01a86340168e62c74069f6ab58a72559664e1932fb2272098216188a60631660713be80002152a2ff1184520898252f283f15c46b3565d40ab4900b94994a87121076de08900002f0364b572816b21915b1631b916e, 0x32100001a50a52405435b00072501a4a306608f61854964e07132148b79725832100001a10122750235600062c68e0364b516b02f72840a8853c616e3482fb40c59636e72c45e1660000364b516e83d82843b02f7281631a935741d7e840a885, 0x15a81582f44f2d516300001a4ef1821907ac28a25615b00002f0364b572816b21916e83d82843b1631a940a8853c615b35789a41d7e808926440162c69f6ab1663563212b52f22c145208900043b1a941d2193215490f00f279714825820935b, 0x2c12f545210600077d8a609b47e0f00f24f96be2bb1487897833d532100001a7967075541f16d977d26400020d0890364b516b16e83d82843b02f72840a88501a4ef15b79670755e1066da6de1716db1632ff2d745210600002f36e37445e819, 0x36e2c12f545235b00001a15d4e57bd7bc50215b00020d08901a1067303574ef15b00910600073001a7cd19435a4e550615d35700020d0890364b516e82802f72840a8853c611116b01a74069f0186ab7251062640f83218005547072b569936e, 0x42152c1b981983f2e14603772e252747e46b0f00ab3390543be8870ab0006b06bd2b433916c6083390000710db62837700016b02f72840a88516e82836e02145e15a37600044f4520282ff45736d0000364b516e82802f72840a8853c61112b5, 0x364b516e82802f72840a8853c611162d58a1b10ab1da82119359631c62b8700ab00020d08915b69f6ab02f0364b572816e82840a8853c61111b172574062c68e40101a19018216b43a83d43b62d50252a19382111b06334836d3761182417e4, 0x4f91487803e415b00020d08901a4ef0364b516e82802f72840a8853c611116b83d18215b74069f6ab7251a10100137970176990f035b0ab4a347e4a808f03b2410b98a60ab00009b0da64e2410001062d820d08915b69f6ab68e7ac01a190182, 0x20d0890364b516b16e83d82843b02f72840a88501a4ef0090ab73000e79600a00b73240168e62c74069f6ab70773673873a73c73e77d77e3bc3be6db6de0c915b2414a81632ff2d74520ab0000f00f24f91487800da24100047e3350f00f2, 0x4b516e82802f72840a8853c611116b43a83d43b62d01a00e79600a00b7327072d873673873a73c73e77d3bc3be8001b61d56db6de4e55570c91ff1da1657cc1bb7c47e417082159b11845e1ae19624b55972c42061d86c0f25f916a07749b077, 0x40a0376906fb6912415573391de3390005571421bc25572633900016e83d82843b02f2412ff2c102182f4a52e624100016e4520572e824100016e82802f44f4528152ff2c183902115b00020d0890ab35769f6ab72501874062c68e401106036, 0x2f72840a8853c611116b01a1060ab35740174069f6ab72507718219019435a0f85063218004e516533970735b69907700016e83d82843b15b6047ac35a1943393773390002d831c55762b59b1bb37700069f6ab72516b16e83d82843b02f728, 0x23625831862f47e0520f14f98873d48006be55e2c50890000364b516e82802f72840a8853c611116b83d43b01a20d08907709040168e62c69f6ab8832d22d14e54511c81b13767e44213562401a981988446049407700020d0890364b516e828, 0x184ef7ac71255e5722ea62f55f3697b25d90ab0007250770364b516e82802f72840a8853c611116b83d43b01a0902d168e62c74069f1c84522d269b68967c7e442101e4517551a91b981983f24034846030b4948847e83562271b033250f4e5, 0xa68878004ef55e71202800016e82811102f7281b01b162d58a72569f67c68975574062c68e16b83d43b40a2ff11840c2404527e44213481a981935246049402888446b7e83320ab1f11f38a67ed04847e0f107d88762f33302800019069f69b, 0x2e268b47e3df07d6a15d454f3303ae35961b02800002f0364b572816e82840a8853c61111b162d58a72507769f67c68975569b74062c68e16b43a83d01a1b002836e37637445e0637d404b15a82147e15b1930f107d2ae50f4832360665d4352, 0x69b68967c0284e51b02077075574e87c96906fb73b24118d15a52c31b02800072507769f67c68975569b62c68e0364b516e82802f72840a8853c611116b43a83d62d01a58a1b102870750252a19382111b06336d3483761187e452c20b73b0db, 0x64b6770ab7bd7cd7bc5021b00ff1904ef7cb7bf7ac7125d754c7c40280000890280770364b516e82802f72840a8853c611101a4e52ce1b02b570730b79970452a3380ab0007250770364b516e82802f72840a8853c611116b43a83d62d01a69f, 0x16e82872840a8853c611116b01a73075e64b15d13e11e6770890ab2192040f84f37c912a08900001a3574ef0ab00064b67775e73002f7281b031a4ef19435a7f701715234230b0890000364b516e82802f72840a8853c611101a08902873075e, 0x7769f67c6890364b516e02f72840a88543a20716b21969b01a7070188283c611115b1825632db1067c92e34f379b5fe5ff3aa12a0006906fb2411060004b516e82802f72840a8853c611143a62d7e44211b981989d0ab00002f0281010364b5, 0x67c6890364b516e02f72840a88543a20716b21969b01a7070281651da8210ab11836e45e72c72575501874062c68e8283c611115b10183d43b12a00e00a00b73273673873a73c73e77d3bc3be6db6de0c91634a807d56354d2db49e12312a000, 0x716a00400007708969f69b01a7070364b516e82802f72840a8853c611102816515b1da8210ab11836e3741c883d43b82f0352ec7d416b45e72c67c68910143a21920712a31d0f81b103b00b5574a32db7c92e65f44fd0a603b00007708969f, 0x3b15b600700003b07708969f69b01a70702f0364b572840a88516e0281651da8210ab11836e45e43a62d1ae74068e1018283c611116b83d43b1820f819435a19050615f00455433900400001a5061f11f377d8a60043a14205a82a0004000004, 0x7ac1236db12300003b08962c68e0281da8210364b516e82802f72840a8853c611116515b0ab11836e3741c883d43b82f0352ec2758157d437606044e16b45e72c43a62d1ae07769f67c68974010101a0042642df4f90077ed1713bf004000295, 0x67c6897257ed0074f98873d43e33be6be6b777e3c57806b63a13e45f500700002f0360281650891da8210ab11872507769f67c68975569b4b516b16e83d82843b72840a88501a70703b0044ef1a115f6da6de1710c81631234a854d07d004000, 0x43b62d01a02816510115b08968e62c74069f1da69b68967c8217551ae0ab1181c836e37682f45e06037403572c44e7d42ec8152750043321ba04b47e0f107d0073bf3bc17103b0a66675b60662364a11f34ef55e7120040004f96be3d403b000, 0x77ac10651a01e5637b71a72901bc1de1a85ba5de7a82555a100700001a51a5067b638301803d70711233114714e29b01e0001c216e82072864018d11a7e445201e2112e85630070007250770364b516e82802f72840a8853c611116b43a83d, 0x7700029e1dd06000041534d16d03b0002ec12289412126782944d0280350fc0280007c57d90350007c57da02800075e69f6ab72569001500b01a0130145fd7a46917074011360371541c227309264016e45c43b82000416b72818014e12d54d, 0x224110fc00012837f0923cf8540220b540882702d13846109200045e3c612105609200041516117303b32a32b07d1222ed8493cf3b744d46c80f08900041507707d02082301d14a44b8198581eb46e07d00042940b29e07d00017306029e429, 0x3026057a838165110600003775e69f6ab7256906910890921061128493cf82b45e12110600015675411102203b11200016161011100003775e69f6ab7256906910890927fc12832a12182745e18d3cf2c40fc1bc0285637e82e70b510600016e, 0x82340540b63902d44c15400017b6ef16103b07d02d1737df45e83480f45812a00075e69f6ab7256fa69001500b7a469174040103712116137241182946002813246644d7e883785410682783118d13802d2e72c445c7e15633a94732068a63be, 0x5792fb1936230a13a84771415b05b13d707f0001557a83ae50d20f1930008541222062078a667c3be3116c10f407f6463370526cb07f00075e69f6916ab7256fb3ec6fa74062c68e4013bc77d6c23be0f46c115f00005616d4196ef34d894847, 0x6fa69069162c0d47683ec01500b01a0130145fd7a438d70774068e13603710689402241517b08917312a03b1548476ef4052422d212207d85485341a2ff2402ed46544c42a1ec2c01fb7e87fe03056c4a372f6e115f36717d15c07f56334b234, 0x21356362c0d47681613cf41558502980f4591eb46f3a740168e03b1223b743e2771aa12a37f2cf0370895cb6fa01500b0145fd7a438d34b6496230b17a83ae3c25fe4a42da1d15b01060005ce0b10b100075e40169f6ab4f17247ce0075cb725]
private def sub_c_0_6 : List Nat := [0x291eb11917d45946f56c3a72131060780b166115f5454810fb0290007c55ce0fb0fb00001500b0137bb1834f315f0001731555454810b10b100072401a7ce01370775e69f6ab72569069107f01d4f10077b51f017b6ef17314a4b742711956c, 0x43e44d26b0236e142413c1060007e440619f0b10003cf84945e82b1210780004f17247ce00707f3cf75e69f6ab7256fa69069162c0d47683ec01500b01a0130145fd7a438d03741517b08901d16117303b4b77b53b75856ef14a1224271f080f, 0x62c68e80214945f85237344d1738538a542c8383c683788b44626527544a41a19f1ae00017337385244d11b02387e7298027fc02001f19319f00080214945f8523738538a542c83802382983740f46978f2bf46d8601930003cf1490563b7121, 0x46443f72d1bc0003cf07837344d02369f6ab72501a4015cb87e16549114811a4068028373ec7078940562bf1061931ae3c64505023672663032a56c13fe3365671ba4d24840f414c5f26f92172585191ba0000cd0cf76b6b95ac34f83e1ba000, 0x40169f6ab1654067298028375cb7256fa6906913ec01a0130145fd70768e00b0370b121321120556c42f2fe2e64311ba11142452c2bd3032a51bc88e6c14713c608b8531fc46b4a33a80f45c161279b14e8ad1ba00085237344d8027fc19f409, 0x26834b5b164a7550fb3f849801f00040168e30c69f6ab30b1b241520585237314944d45f8531d28a542c2060001568912050003cf07837344d02380242411b4067290240201aa44e46b37f1061272e642d1de0003cf07837344d02387e11a75e, 0x64a18c01f00040169f6ab1658025cb1931491ae14c64a6230fb7a83ae48620f0fb00037344d02380242411b75e40169f6ab87e1654065cb7256fa69001500b01a0130145fd7a469115f52f4e93032061b26c11931491ae45f46442c01f838368, 0x7837344d02380275e69f6ab7256fa69069162c0d476801538d00b01342411b1de14945f46442c01f83836859434b01f0001493cf07837344d02380242487e75e69f69162c0d47683ec01500b72401a0130145fd7a438d0374f101f12b34b0fb, 0x3cf07837344d0234067298028371114241de3293c61bc0fb0000294f17247ce00707f3cf07837344d02387e11a40672980283775e69f69162c0d476801a01370713656301f8942bf10645f8534bb8a52662680264422e61ca56c01f0003cf, 0x4d24414e15079902900001a7072f27977993047042952b418750a01f00072401a7ce4f175e0130d413662c69f6ab7077686fc69172569000707f3cf02907883780237344d0234061ba56301f0fb8942bf32b10645f8534bb266268442007, 0x71f53e15f0001484d371c0f414c0007874015cb68e85216d3c68948021730221066c23bc1366ad0dc7eb0d03706e05906463360f30f30000f372518d1651874960f300062c68e4013bc3bf6bb1360007976993703fd3376460fb0008054c007f, 0x2282b1930072047ce7244f15632d81c77ca2e602907f07f00007f62c07f00069f68916d1ae40180289417302210645f85382b2bf8523c601a7877f97255cb16507f74a5024830e20760cd2a50fb0f33fd6ad77d3be14c33715f65c14e07f000, 0x2680264416e144282c1ca2ec56c01f56307f2d87c97ca02940169f1106ab1ae16538d5022a50fb0f314c54d21725951201f0007ac1251246dd14c0004f34f40f360c0f30007974fd0f30fb00011014e1835f44e92060f30002ec85216d3c6173, 0x3c6d93003ce07a00069f6ab4015cb48451207a25803c60c07a0007c507a07a0003fd0ef2f14d40290007e401f83640e17b6ef01f0004067e489400720472401a7ce4f183717380285237316d02282b10687e1933c62bf45f11a8534bb8a5266, 0x13c72401a7ce4f14f314c07a73086315d2ce07a00054d0072045637c941517b1ad12a37f2fe40168e62c69f6ab5cb2cf27707a2e54fe0803754d407a00062c37f68e2cf69f6ab4015cb7400077c92044f37ca2d82fe4f14fd0294fe07a15e77d, 0x1734b74271223b745f13c17b43e1ad3cf45e12a01f0072047ce7244f15632d87c907a21754d14c07f40168e62c74069f6ab2cf7250805491d149e6991f707a0003413404f577d2e54f408000009086330954907f0000072045637c91734b7427, 0x3b737f72f42743e45f7fe1ad13c7d807a7077967972f12b24357011f754053f7eb08014c79b2560f34fe3d95421c722f54c50b3587b71a788d07a0007c32820f300001a4f34f77c924954c75306e48708000041515484637f03b72f7fe7d8894, 0x15f00011e22068173964b6777302b61c30a21a85052261550fb5e079e13500072072279071e1161351671725531fe2084f00fb0007e801a7077972f12b22c270150a1f708000003b12212a17317b41501f8940072040bc72401a7ce1548464b7, 0x1257306dd6de40169f6ab3be1250000072040bc5632e31c72d872401a7ce4f154d16779683e36988a54e1a716700001a79b2565fe3ce5ff3007b23aa3a42c954e7977b60177a437050b15f69f69b16700064b6776817397a275e0a21c60b8135, 0x7e87fe03072f6e11394370805632d87c91254f314107a00014104d18f1511f770114100041540168e69f1106ab7de1fc7251411f769914100049e1831411671410004e916751138d55768200a74c1c77ca5161670005544e95111670001677ac, 0x23e29f01a79769b2960293b25c903220e7eb4920320004f304d07f18f14f13070141308000044d02307a00001f07a0223cf82b02301f00001f8940072047ce7244f117b17312a03b12207d02d07a8498408367e224224040544c85441a8531ec, 0x29f46011c43715943d12818d82d8292c44f308040168e62c69f6ab57d7c67250321da12041f1ac12579779969b6992963b250459e4a30540320005637c94f349e12d1d054912500069f6ab11003249e1831d016703200062c68e7c669f1fd7e8, 0x1227e147346a3720fc46045c40168e62c69f6ab57d0540803aa5ff79b1436db1713bf0540005f45fe38079b3816d908000069f79679769b79b3b25fe0540005637c912116107a8543cf8521384641227e147344e0fc0287e80b546a37245c893, 0x7ce07a3cf8528541380fc1284640281227e87e10b544e0327077977992f12f370103200001f0072040bc7ce7244f15632d87c92e303205473086308015d7bb25a03200064b67768175e73001773903d0bc08000012116107a8543cf852138464, 0x5585067f32f812589b13e11e2de12500001a52a01c50221724922057812500001a70779979779616112144d82911b12244e46b7fc14910637f7e61aa2b270412718756c2928632d44e852a7c92497c32f80916f950605400001f16112172401a, 0x79601738d79782920472401a7ce4f112540168e62c74069f6ab60c1da1ae7c669b4835023fd3702a54351308a85b120b20e6b16413bf0720705878a66b934f1250001498520d54a224959017e04f64613000038d20472401a7ce4f1090863091, 0x170548534711bc11b11a78f0262bd56c7972b219f4753b71494642681937990bc1252d87c91c72e34f321712e1504136203005835906466227ad0e73a450647b5ff0410966b07d30e70005ce04104100012185219f47516144d11b14942c464, 0x8533b747114919f1bc46447578f26626802644144a2b20e77ac79b25612558330035866a7b254e2b67b750b05400001a70779706137050a30470429a12500001f1210328274067e416185244d8294211224244f17247ce00720487e01a707796, 0x1fc30034057812e0001256b03bf6b16c23d31250006ec6c13bf6b16c23d312500062c68e7c68527fc4091ae4840760e26460e700001f16112103282785244d82987e11a42112242411b8374067e40072040bc72401a7ce4f1707796797017054, 0x5747251ea69945c37112e0007997960072040545637ca1c77c901f16112103282785244d82987e11a42112242411b7e472401a7ce4f154d1bd7ac07f4f340168e74075169f6ab60c1da1874f44130e737f72f3c608b7fe22415051b431620125, 0x701738d7992040bc0545632e37ca1c77c92d801f16112103282785244d82987e11a8377e472401a7ce4f112e21707e50a4f34a848025b7ac79b7bb3ce43c2565fe5ff3007a23ac7b23a42c954e7a40417b650d62366f50b7fa3b07ee15f68c, 0x7e472401a7ce4f179679779901712e0524a81304f321718754d1bd07f70441306c40168e74075160c3344f41bc12537f72f51b7fe12e00001a7ac79b7bb3ce2565ff3007b23a42c954e7a403e0417b650b15f32d4011da6d452f308130000796, 0x54e88d1247306dc40168e1713bf14f00001a50b59f79e1430000bc32c5631c77c901a4f318f18004d50b1103301831301410007b67b71a72891a850d1300000072040bc0545632e31c77c92d801f16112103282785244d82987e421122424406, 0x1211610327e442182712285242487e44d11b11a8290545632d87c97ca12e14f15083e1514f33317ac1247406d977d01f0004f114e04d40168e1101da29318351325a1ae2241fc43115100001a59e50a14e1500000bc5632e332c1411437b61a7, 0x30a14f00029e41506002034d85881946043f24d12e00011074062c68e7ac73273673873a73c73e3bc77d6db1690540000bc4f33317ac40168e62c74069f1106ab73200473617b7386ef73a73c73e3bc77d6db1690320000072047ce7244f101f, 0x4d62040169f1106ab30018314f02f08116b11a16515642a25a1d01b164d03200069f6ab11074062c68e40101a41517b29e6ef05451a7ad73273673873a73c73e77d3be6de12e4296f81b31f01178206f04ce84d33f24a80c24c26a6292ec441, 0x15025801a70740168e62c69f6ab00414e62030014f2d12c15f445e72c14f00015680c2c440a88516e05f1c80577e442140c83f34830b62914f00073007f7ac07f0004f17247ce15083e0072040bc29025801a7075631c77c92d801f03214e180, 0x1a7ce4f17075632d82e303232c1411437b61a788d00e38d33007f0320002e31c77c97b61a71302a222655307f00000720472401a7ce7075631c72d801f4f115025883e0322c405f07f14f4151b32240320000362c408140a8853c615616b05f, 0x16702f08103640a16b1567288853ac0403c68a736a16700017b29e6ef14f1854801596f81f082036a03f32e6d216700041506002034d03c32d2471517f415900071f7955011510004152c405f2241b314f0002b67b71431410000072040bc724, 0xfb50d17e0002261550fb5e079e0fb0002e37b61a707f54e7a17a55531720000072040bc5632e31c77c92d803279601738d79979701f7ce7244f17ac79b7bb3ce54d2565fe5ff3001f87b23a42c94a854e7a47b614315f74069f6ab60c725699, 0x7ca2e31674f31721431c317e54d54e13301e18769f6ab60c69b72518c4f869982232d1561ba80c01e00042146181b5fc1383b881d3c61ba00054d54e36a1334f818c00001a6810a20b836273954350213e18700001a7ad7a550651a7a41331a8, 0x29e2ec6ef07d7dc2b32f527381420e00079979769f6ab69b72529c6992070004f17247ce0072040bc1410321673003581f854e1fe0007b21c386a1f800054c5837c90614f316700003279600701738d79979701f2040bc7ce7244f15637c91c7, 0x57820419a00009019a0a21c32b65dc55030f7247ce5d259622019a00009019a5d21cf30f5756217ce19a0007a975e7302207d120f76619a6332f819a0007aa7317126335090ff28950720f00079701a40169f6ab20769b7255190046992c217b, 0x2b382001e0001413003581f888d1f800086315d4e920f00001e03279600701738d01f2047ce7244f11fe7ad7a520e0908637d157954a20f7f320e0007997970bc3002494f306119a69f6ab69b72529c69920f00009075e19a3580b85d21cf575, 0x29e14f2c26ef2ec81907d1172f523881415625b43c4421ec25d4944601590004f17247ce0072040bc14103279601738d79701f01e20e7ac79b7bb2560f320f40169f6ab60c20769b7250040f069929e4801f854c2d81725ff1437b21594296f8, 0x3ac0403c68a736a15900017b14f6ef18521900001a50a00417b29e14f6ef20e82021957103f1174605da81620e0008206f057180c25b46044285949429829644421900029e17b41580925d37c85834d43f81920e00079979701a06135b50a17b, 0x4f31432191c302f08103640a18c7288853c61f800001e4f17247ce0072040bc14103279601738d79979701f7ac79b7bb1f80f354c58320f2d840174069f6ab5ff69b7257b23a40f069988d2c91595fe4a820e21902f08103640a16b728156885, 0x8850433c60430001431c379779601a60c18c7ad06b50651a04079e0055ff00604300006f0970064600060005c204300600068e4010050063bf00500003269f6ab72569960c1594f17247ce0072040bc14179601738d79979701f1fe5637c9172, 0x7ad7a504350a4f300447c7c924917b29e14f5635526ef2c22ec51b07d1172f52ef81468b15617c06c6c512501e00003269f6ab72569901f79769b0f01594f17247ce0072040bc14179601738d7992072195634a802f08103640a2d8172728156, 0x2d81721430431c354e13318751a00700001a7ad7a57d151a5797a930004300009055801c7d211e25301c0000907c924954854c7d101f00015901e03279600701738d79701f20472401a7ce40168e74075169f6ab60c69b7253fd0f06994351f8, 0x1c32b601a00701e2d85637070800917301331790c388d54e4f35025067d10617bc7a45751c604300001a14350b5a77a713379e7a47a003200001a55e28a2f07b47077ab01e0004f17247ce01a0072040bc03279601738d14115901e86301f01c, 0x1790fb0800c300050d5077a408000075e73001a0070bc08001e2d80910437b67b71a709788d4f05060c32f850204300079327109700008075e0070bc01e2d809173001a03222f04351a7ac79b7bb15d7ef0f35164e97c20430000bc0a275e22f, 0xc315950b4f02b688d1423580c300001a00773075e04318c0090194ef70714e17614704300075e0437c41bb7cc68173001a00773901e0dd2d80c315950b4f02b688d14235818c00013311417988d54e17e1590007b67b788d54e1a84f07ad7a5, 0x38137f4625f72a31fe0002b632c8ac62025859e53c7217b41f800079e11413301a25870688a5e07a718c0005e05532fa1760004ef4f018015900000704301801e11001a0c30137071a18af12d18054d1bd7ac51a14700001a2d87cc1bb7c40dd, 0x1a854e18017979e00715969f6ab6021f87a75e02a223411d15e13d6265752c45b31911b14181f800069f6ab52a5134e520e1242c41911b141823400069f6ab0184011fe30b1b12c40541447e482341516b0228aa82720e00069f6ab62c45d112, 0x52a5134e52413021b159b2c414405412444c7e42a48235f84150040228aa8a81f800069f6ab0181910541247e41561128231ae4150922410002c441819119100069f6ab40111d15e6265752c41fb1b14150041da42523400001832c110114133, 0xb7c41bb7cc00704301801e2d87961107f332c1f83007a22a65df3ae1f800004301814779632c00b0dd1101141331a854e18017979e00701a15974062c73273673873a73c73e77d7c41bb7cc01e2d87077f369f6ab68e4011f83ae5e02a2234, 0x26d24141d30b0541247e48234154e100418c00004301814700b0dd1101141331a854e79618017979e00701a15974062c73273673873a73c73e77d7c41bb7cc01e7f369f6ab1f81435a77a75a15e03302a27a223452a5134e53022411f8000147, 0x701e7f301a13311479e1791801a81762a250d33050a18c29018c00014779604311001800b0dd1141331a81bb1797cc00701e7f379e1762a250d3307a254e18001a15974062c73273673873a73c73e77d69f6ab40118c1f823452a5134e526e, 0x85209225b00024120e20e00069f6ab20e1b11242c420e00065062638138034033f4702530005135b313d24700001a7077b67b72901a81f83305a11552fa3ae50d5532497065de24400001a50a5a014e1f800004301814700b0dd1bb7cc796110, 0x1b12a42ec42f2a327100011011d23413d3007a26662640003007a25df25d00074077d68e62c3bc69f6ab1100184016226023002493586207a75a11c55532a224725320e57534033f1fe25b30b1237e48234157350922530001f08234153c640a, 0x8e08e00069f6ab62c68e34038145d1b13b83484734381d208e0001101c574077d69f6ab62c2715b338108e20638048605d45d2824698190784b705d00045d46d1241454262820001b13072a405d57405d0003c805d05d00069f6ab62c241227, 0x11001862c2493581762a25132411b13022c459b12426d3b82ec34c30615108e00074077d69f6ab11001868e40101a26452a4e508e2493581762a205d2475f82411b12c40541247e48234150040228aa8a805d00074077d1105df2a205d5e35f8, 0x73c73e77d3be6de15918c2448b250b32c1f825883e29325314e3ae3aa5a11c525d05d23452a4e508e2472415b32641244181b724c30159b05d00011245d3b81d026400074077d69f6ab62c1b12c412442a3b82a433f5e324700074077d69f6ab, 0x10f58057f1a71c306150b1902561470003fe3fd7ac7ad4ef3664f449f2cd12510f06c10f00001a01300b7071a18af18012d54d1bd7ac51a08e00004311000701801e7f369f6ab74062c40101a14779600b7327072d87cc1bb7c40dd73673873a, 0x2d856370779679779960c69b69914775315954c7c331c3a47ac7a510f1415522892fa51a5e013301e00001a56354c1317077a579615900004369f6ab72501a05d00701801e08e2d856370769969b60c79979779675174068e401300249323358, 0x69c2267c97ca08008e00075e64b6770ff31a6817302b123623330d72a50c0bc3237391b405d7f005d00071e21610305d0007967ac7ad0430bc01904300001a2f07b451a7ab04300001a00704340168e74075169f0181106ab01e7257f305d08e, 0xdd10f7b10be79f8127f050c2490430001331797a050c2fa7a719e8987a210f00001a7ad7ac51910300073075e64b05d6770176f40ff7ce08e7ac71215d7bb4e57c27cd7cc7ef08e00064b67709075e7304ef7cd1942124e513e11e1d933e2de, 0x7330177a37a215918c00001079d01331c7a76231590007ce6f47127ac54b3007b23a48ac1422e314200051a1942784f050e7b21557a014700079e7a610f00001e8ae6f401a00704310e2b123608e10301811000b2f07b42ea7a377f0ff8ac7b2, 0x6f47a272312609073010f1470b81c67bd69c50e2261555d525e30f10f0007a36f418c10f7ac1471470007a30ff6f410f14779b14219435a59d42218c0007126f47ce2f07ac54b30014218c5ff5bb2e37535d77c41420003000ff7127ac31c62b, 0xa61480db47e2f60a81c80654212c281988446049406500001a31a0364b516e83d02f2f43fe36e7993742367d404b06547e0a60a60006f454b2f07b410f1107a27a30ff30054c7c40dd6235d755f7a82ea79618c00064b6776817397a375e0ff, 0x2392b440687e44685344e43e7fc14925c37f05642446b12756c1fd2bd01b4606473a024932330021c6ee7667d10350004e10350560350001212ec12243d82723903503500002f0364b516e83d82843b01a31a05d15236e2407281701a916b799, 0x5d7997306f007e64724932330021c76619a7ac31c4ef7260a60004152ec12243e4418538343b783744545e82326763983206500001a05d3044282bb1483d770431a7972c22ec64b6777ce75e0ff6f473006512203585237344d0232f7829729, 0x7d841e6ef23929a2990650db29e47e0a682045c8096f88161eb37f37c7dd03500005d79705229e8a481941579980c44143c0b40a844b4b11170a68096f837f8582242bc4311528a00a600044b11913c47245a1ee15200064b6777ce75e0ff6f4, 0x74e75032876276376481929e0f047e0d90db15267e19a46049481644b4442381a100029e6ef4158096f837c16442719a0007701641f94e51640007687573a274f75215200001a31a05d7972c22ec64b6777ce7993047044282bb1483d7035415, 0x1bd07e47e7eb6806b03be6b536b3c45ef6e52eb1640007301bd7cd4e557511e1bd0004ef57f7ac1bd0001614154b701d7b51f016482616400016141e6ef41582384740b8522f323840544c8531ec1b40002c241e2ec69f73075e64b67768474d, 0x1591fa2d44e51a100069f05d7973fd70143531a2c22ec73075e64b67768474d74e7503287627637647ce6f401779941541e6ef1a11221618941b43cf4b701d7b53b716458537f1f045f43e80f3737e28261ad46c13c4fa3e336115267e31f67f, 0x1a189485e12172944d1a10003cf2ec12269f05d7973fd70173075e64b67768474d74e7503287627637640177a37ce0ff31a10645f85383444645e44d4717298a502337040687e88e24011a3344bb0265ed82c56c1bd31e35e4243007a215267e, 0x2671b484770185441329a2c329906506500001a31a05d7972c22ec02881983d82846043b82049420d02f16b3747042391707288841a916400001a69f31a05d7972c27990353fd70116420d1a10224111322f32f545203500069f05d79731a3cf, 0x16407e47e0460487eb07415267f67a6b03be6b536b3c45ef6e52eb1640007c50740740004b143501a73019075e64b6770171bd3007a26456221597c47c33a44fe28f21c5ff7b72e35bb19475316400001a31a05d7972c279916416e0fc41541e, 0x7c36f90260000653cf01a31a05d7972c22ec12273075e64b67768474d74e7503287627637640177a37ce0ff6f479941541e1614b701d7b53b76ef58537f1f045f43e80f3737e21eb2b282626b1ad40f46c46f13c43f7dc4582f13044354fa3b2, 0x8082f13040f047e04604715267e02600006501a31a05d7972c22ec64b67773075e0177a37ce0ff1223cf16410645f85383444647144d45e7292398a502370440687e37024088e11a1bd0263343007a282c1594242d44e57bd7cd7bc52e7cb4ef, 0x8081bd1cc0a60a83007a242728e17d4b162215921c7c43a45ff7b72e35bb1947530a600069f06501a31a05d7972c22ec73075e64b67768474d74e7503287627637647ce0170268198098046f837f85808141541e1aa19a37c42746e89f1eb88c, 0x45f43e25c1bd07407200800800006501a31a05d7972c22ec73064b6777ce19075e0177a30ff6f479981981b8350814607d841e8204948168138586ef44b4448a34ce7dc5fb2382a084d42d2bb14870143c44226a0270473fd2f136f4412b247e, 0x45b03500000801a08e6ab4015ad00402600001a69f73064b6777ce00802615d4ef51919400800001a4e550f7bc02600069f64b6777ce01a05d79731a2c22ec0350650260a61228943cf12116144d45e72985e3047040f423947e446046049853, 0x3ec6fa62c68e4013d467c3fd6c23bc3bf6c105d48c48b1640f019a0000e80ea6d416400005d76b0a615200062c68e6b33c140109c6bb3bf6b704a09d07445f0a600004906507345e09c0005ce0730730005ce09c06500004603505d000099070, 0x2ea7627a37a250f8b455f7637a77b27676246fc36902615247e48c1b47615860820e93be6c16d40ea0080006cc6d30e90e90003c80e90e900075e62c10228b00b7627637676fc19a1a176b6b31b400048c48b0e81a100075e69f6916ab7256fb, 0xeb0000eb1f90c86b80c80000eb0f26b86cb0ca1f900069f6ab7404010261528a600415e14f1f800076181747e0261bd00004807209b45d0260007ce01a4e571208e0181907ac2566f40086ab72562c40155e54b2f07b41420131020156fa236, 0x7617256fa1f91fa3be6c116420d00075e69f6ab7256fb6913ec6904b967975174068e4010373d478967c7843fd1fa1253fe1fa0006cc7861fa0000e93be6c16d40ea1f900075e62c10228b00b7627637676fc69f6ab7256fb69184b3d467c0c8, 0x4044ef10e18c00000701e6f404354b8ae01a2f07b410f40162c74069f1106ab7a318c01300b0d410e2362ea8b36fc4ef8ac7a70087b27a03691bd1f84a60eb21618c00010228b01500b79e7a621600001a48b1b448c4f95860eb20d0820eb000, 0xdd5ff16779b00800001e00718c2346f404354b2f07b410f1107a369f6ab74062c4018ae01a10e2b12362ea4ef2338b48ac00b0d42167a77b20086fc7a01f81bd3694a60eb0080007ba0140bc7ca0197c473323400004301e8ae01a00718c009, 0x5a27b201e00010228b72472301400b01301e7f70431c332c13336954f1e11a28b85db8b601e0002b61c355004300010228b7217247237b950921601e00000701e6f48ae04354b18c2342f07b410f1107a37a20087960130ff3002e31598ac7b2, 0x19202f62d89122b73558a5d21bd00040118c69f6ab62c8370780927c78aa02233f19289557d5d219200041517b19218c0004ef40037a1670007217ac7ad64201e0eb00010228b01401500b7237247ae7b901e35a7317a47b421650e7b01554f0, 0x2c469f6ab40174077d3be1da87c07809202282906a57d4a74a65471fb5655620d01f800074077d69f6ab40114637a8985ff50c3583690ff1bd11d13d15e5786265d22c41fb1b14158831da4251bd0007b037a14674077d62c4014e851224118c, 0x1a755000c00069f6ab40150c0ff52a4e851224118c30b1b12c40541247e472802f40e8aa8271f800074077d68e62c3bc69f6ab11d15e2c41f814f1da81d4b582140a0ab1230ab0002c469f6ab62c68e4011f841512a7d81fb7e85472cf1f8000, 0x5a115501650d01600037e0175a11557267c924937a6f92390165d77ad7a57d159b62a2f80160001794f01a71c350e2390007ae7a37a85a123400027c7230ff6f47ce73000c00d00e7ae7a35a11553ae50d7c92491792a62b132c5de50e3697b7, 0x1fb6ef2c40540160000ff72327c00c7260162347277347127aa73171950737a00c0000ff27c00c7267236f47ce1be2b155e54f7127aa12d25823451c37a2340002b11be72327c54f12d4ef19435a79a59b23400000c27c0ff7ce0177ae7a3234, 0x7b20eb73000e00b73262c74069f6ab27c2330dd73673873a73c73e77d1671bd0ab1f84e57c300c52a01623902f8912057281b10eb00069f6ab2342c41b11b742546323900069f6ab4010541247e48aa02282382739e23400069f6ab40141517b, 0x13b10e2b14f323324954c13b00000700a68274c01054d56312d7c94f313b0007cc7ef0eb00000700872372179c13b0eb7ba0090180bc7d101916710e1464ef0070000905d25471cf16700000813b79c7217230072f07b47b310e2b12362ea55f, 0xa68274c1bb7c40120102490f32447a833062324700000a68274c1bb7c47cc0120102492a63ae7ea6237a12440001bb7c410e2b11bd72a5a079f7062493ae5a16367a41f80001bb7c47cc2b123677f4005a07ea3ae1bd00000700a68274c010, 0x7c47cc7ad0127a51f82472440805391557a45a11f80002937ae01024700000a68274c1bb7c47cc7ad0127a501050851c5a07a42493ae6231f800000700a68274c01201083e0eb13b7c41bb1f854d70612d24751c40027833050d5a115513b000, 0x11225c00071f5212530004f47591f800000701200a7a568274c0101bd4f37c92497c356313177f1bd00000700a7ad0127a568274c0107cc7c41bb1bd1f83302537c92496233ae7a86021bd00000a01251c2475a108015525300000a68274c1bb, 0x2f62d0db2cc3358551fc34069c2640007e82302530000070101bd10e01218301118000a7ad6a773767862c68274c00f75075274f7587406a23eb3c956322e7c91c75071f85168812d917278137f7e875f77e25325c47b48a0de22e00006c040, 0x1118000a68274c22e0dd4f087b1bb7c47cc14e0121837ad7a57376787406a23eb3c95070807a42471305bf7a86233581a826477d78926788126400071f51d26700000700a7ad73767869f6ab68e4016ed3eb0123c93be3146b06b64a848a0ea, 0x73767862c01201100a68274c00f75075274f7587406a23eb3c977d75977e8817812820007c92497c35de27100000700a68274c1bb1c756326b0000070101bd10e14e12d00a68274c55e22e7c42647c92495de2640000076a70101bd10e55e253, 0x6a773767862c01201168274c00f75075274f7584f828f28a0801f81bb28f00000a7ad6a773767862c01201168274c00f75075274f7584f828a26775a28075b75d75c28f00000a7ad7376787406a23eb6a73c988178931448848a0de28a0006a7, 0x1db3b81db00000700a68274c0101bd12d14e10e2710121830111807ad2826a773767862c00f75075274f75869f6ab7257404016a26ed3eb3c928f0dd1f83d488128a74a68f7893dc3df3be3147096b06b647b4a848a0df0ea28a00000a7ad282, 0x2717ad18326b0802472640111802826a773767862c00f75075274f75869f6ab7257404016a26ed3eb3c97a413028a5bf7c422e1f85fe3d488174a68f7893dc3df3be6b06b61db47b4a848a28f0ea7090df22e00047b48a0de28f00006c29d25c, 0x74c0dd1a81bb7cc79e17917608022624700001a1337b651a22e00001a1147b751a1bd00000700a68274c0101bd10e26422e1997ca5631990000070101bd10e26b00a68274c12d14e2717ad22e50722e00000701200a68274c0101bd12d14e10e, 0x51a1a728a1a813b00013b19900700a7ad68274c01201101028929010318312d14e10e27126b08028a0001791804f326400001100a7ad22e1bd01a0127a568274c0107cc0dd1bb1a824751a29010318312d14e10e08027124700001201100a682, 0x7c43305bf2981990003ae3aa7a02980007b67b71a788d28a00019900700a13b79b7ac01154e5d97b224700000701000a13b7ac79b6ac68274c0f383e01135836954d5832b172a19900000700a68274c01201101013b7ad19901a1bd22e247264, 0xa7a42787b113b0000071a20f36ac1be72a1e131c6ff13b00000701001101268200a74c13b7ac79b7bb83e0eb0f36ac2472ea19926b27850c50d33000700019900701100a13b28a0107ac79b6ac68274c0f30eb83e0122b62e32ea26b56350c, 0x2e360231c5fe6f472114113b0007b71142b600713b01310200b01521428b27879c01a50b8b17a38b650e7bb13b0007b71142b613b01079601779c27801a50b7ce7a31427b14f07b213b0002e37b71142b60071e12ea6025d83a436961f13b012, 0x1a21be1e100e51100b00a7b71142b60ff7a319926b31c2992990007a30ff6f42e37b71142b67c47c33a47b17fa79f81255250c3000a72990007961a21be1e100e51100b72707919e70626b0002267fa50e19900000713b7ad79600a00b1e12ea, 0x7ae72472172373074077d51169f6ab62c4f00ab51252a26d26e20e2ec41d4e97f603a1241441684771fe5cd04e04e0007ae7247237217a122629c6216247a729f0007b279e55050e7b729c0002ea2b63a431c1417237216215db36929b000796, 0x6de68e62c3bc6db44547027a34e44402883d27a0005f764d2a42ae0007ad73074062c00e00a00b73273673873a73c73e77d0077961a251169f6ab0ab5124e926d26e01641d23412414416b1680007ad00b0077961e11a21be00a27c5a01bb00e, 0x2a40003c80ad0ad0007ad00b5a01bb73069f6ab40174077d3be6de62c2ae3815f764d5b22271fe2a426e2ec42a41d2a31b137f4e934e1650288288201fe0007ad73069f6ab62c45d44c2ae38047027a24a2ae0007ad73069f6ab40174077d3be, 0xcf0000cf6e40cf0000da6796e30f70df68b0cf0cf0000cf68f6893f90cf0000cf0e30d267c6b83f907b70e6f12ae3fd3f16c16b07d30cf0006b63e070f70b3ca2ae0003f73f970e07b0005c205005000005007b0d267c6443ef05000071f526, 0x4e0007ad73069f6ab40174077d3be6de5b20d23910ac44915124d3ca38f6680e30004030ac0ac0004e47256a877b77d26d26e4450d20006215a07253923810ad45c5f764d5b22272ec04c2a32a450074337f7f434e8940500cf0cf0005c20cf, 0x29b1a21be27c5a01bb72472172373069f6ab40174062c00e73273673873a73c73e77d3be6de68e3bc6db73f7412e32ea21451113b1142b60a75db36970662129f55224904e7b01681fe06c34024c34f4a74a647d0cf0e33804457e87fe24a7ff]
private def sub_c_0_7 : List Nat := [0x73a73c73e77d3be6de68e3bc6db2141a213b11427c04e8b60cf0e35b226e41d05412414441c27a27b39144904e0007ad73074077d69f6ab62c38138027a44524c0e30007ad73062c7e87fe26d24a5b27ff3800cf0007ad00b0077961e100a299, 0x2b67b711401a50b29979b04e6f47ce54b4f010f7b22141102352787b10cf0007b71142b60072826f47ce54b4f010f21460c0540007b71142b60077ad29904e01a50b04e0007ad79600a00b0071e129929b73069f6ab40174062c00e732736738, 0x5110ec1a21be6a23eb6a73c97c47c33a454c4f47a03d48817a168968f7891684ad1fe0c518350c1680004824810de1fe00001a04548c0de0bd47b0940c45cf70d26e0c64bd7f21680007c50c60c60004030bd0bd0004016ab3c40f700013b007, 0x23547b0b94d20451994ad0c40ee70d0c604500001a7a14ad04548c0ee0ea04500001a0440de48c2350000070cf01003d69f6ed68e40152962c13b2b67b711401a50b29979b04e0542144f83c16b73bf6b60f768274c0eb2e36ab7400127a8278, 0xcf0007c41bb5a005400004e13b7b71142b600701a50b29979b0540cf0103c96a75290126823eb6ed6a21e11be1a22142ea03d51174c4f840168e62c74069f6ab2e30eb3c16b73bf6b06b60f71685a01bb54c2494f43d48813157892ec7e82ca, 0x3dc0cf0de07647d37f0942ca16872750c09f18312d7ff47045b1fe7fe2ab0c45d15e82511680000763150c56277f15f738a7e016800047b0940cf4ad48e2260cf0000b90c470d3fc0c67f24bd4d227026e2270cf4454485cd3a60cf0008074cd, 0x4707a47fe6334452510450000765a05f704c7f13827e023500079c73767869f6ed68e40152962c00a79b2824f83c16b73bf6b60f76ab72568274c0eb7400127a82780070105111a21be1e16a23eb6a73c954c2494f43d488168974a68f7893d5, 0x79c0103c96a752901273768200a3eb6ed6a22821e11be1a22142ea0ec5112787a867874c79b4f840168e62c74069f6ab2e30eb3c17256b73bf6b60f705454c1682494f43d488168974a68f7893d50cf0de07647d37f0942ca2353a409f7a07ff, 0x6fb6fa6911e14013d405d19a67c48c48b4a60c81f92e40ac6071f900001a75e62c10228b0d46fc74076181776b48b13b16800009904604809b46913b00050b01a0eb00059c61e2580cf00010228b1bd72101e04e0007b71142b600713b04e045, 0xeb24d0000457b71142b60072e375e01310200b01504e69f6ab1e11be1a22142ea28b7ac79b72579c6ac0cf5d85ba6fb01a0eb7a43694f17a78b75807a01681f92356b32e41f90007955602350000070131a216810228b4f101a75e69f6ab725, 0x7b71142b601a1bd03d0eb79b40168e62c69f1101426ac5d85ba5117bb3c96a75296ed6a228213b48b1a126d15107c3dc6be68f3d41a100079558826d00001a48b48c3c11a16b76be3bf3d41fe6b06b60ee0ea1a10007b71142b600700a29979c, 0x3eb6a228274069f6ab5111837a87a44f84f47251fe19950e28f3d488174a79f7893d50940400c462543c6132512325e80840000457b71142b60073a427079b1bd79c0127a85097a47a027a0001e100a29929b27000024d2ea0072141a21e1045, 0x400ee11127a0005006be2322807f42ec3d72ab68b5fe28139c39b4442ae0001512802ec5c531539b2325fe2ab27a00079556423200024d54c35824927a79b0840840002ea0072141a21e10457b71142b61bd50951c23779c0843c96a701200a, 0xc40ee1516b06b60f43c10f76b170d0c60f400054c2493581a179c73767869f6ab7257400070125112826a23eb6a73c924d2ea2141a21be1e10457b71142b66026ac0cf3a451c50c7a47a07b17bb27a2ae3d48811fe0c531574a7894a748d316, 0x7fc45f08400050069f62c68e4013c16b73bf6b66c60f770d70e2ae0af0f90b04440b00007c50f90f90004030af0af0004822ae0f52ae0005ce2ae2ae0001552fa4824810e12ae00069f6ab74062c68e4013d48810c568f7894a748d4813dc3be, 0x1e10457b71142b654c24935824d1a179c3c96a75290127373eb6ed6a228251167869f6ab7250846026ac0cf5d827a3a451c50c7a47a07b17bb0f45006be2322803dc7f42ec3d768b2813dd0b026d5c507c39b48d5fe62188635c44f0a33ba122, 0x500007110f41331145500f900071f7954fc0f400074077d69f6ab62c3013021b712414445d0b00007ac73074077d62c40100a5134e918c20e2410a314652a12d62633f7350928370a300040118c19264d89162d58a0a30002ea0072141a21be, 0x73e77d3be6de68e3bc6db73f7417b72b61140eb7247217237ae5a05bf2ea0a37b02a222618355252a5123580b020e5582272ec30a03a47647705004c0500002273bc7437457470f93c17483ca68f2ca2a437f34e5ab2770507c77fc89434f464, 0x8b67237217240a74f051c37a0a30000842ea0072141a21be1e10457b71142b67ac73000e00a73229927062c5117360eb73872372172473a73c73e0ab05024927136970655229f0500007ac73069f6ab40174062c00e00a73273673873a73c, 0x27c01200a5117a57a419e1990840000072141a21e10457b71142b60840501bd5090a33c96a752901273700a3eb6ed6a22825117a57a46784f819940168e62c74069f3c15526b72493583bf51c4f46b618328f8811fe0f778906c0400c464c050, 0x7fe0a372f5890a300012262c68e7c669f4bc2272754d143e41a2bd5270a30000457b72b60500107960841bd79c7247b30500007b71142b67ac79b79c0eb1420840000457b71142b60070507ef0847ac00a29927c0eb0500007b71142b61bd509, 0x1b40260988a64a74d20b91a100084b1921920000f469f0e847f0a60ab0f067c19200009e07504b4600ab0005c209e09e00010228b0070131a21e15ba4f101a75e69f6ab7256fb6913d439635305d19a67c45b48c48b4a60c85c30a30a30007e8, 0x1142b600705075e01310200b62c7401e11be1a22142ea28b0d46fc04e7ac79b54c79c6ac0cf5d85ba01a0eb3694f18b75801a176181776b48b13b05000010228b0070131a21e15ba4f101a60275e62c0d46fc69f6ab7400a323584b6b31922ca, 0x1d87a43697068b71685801991923d405d19a0a339667c48c48b4a60c85c36077c67fe7ff1a15894bc04e0002272455e41a10000070131a216801a75e62c10228b0d46fc69f6ab74023584b6b31922ca1b40260988a64d24da0b91920000457b7, 0x7210c304e0000072b67b70451f905004e7cc7c41bb0a30107962040841bd79c7b30450001be7270a30001f90500457b71142b600775e01310200b01504e68e62c69f6ab1e11be1a22142ea28b7ac79b69172579c6ac6020cf5d85ba6fb01a0eb, 0x3587b179f27815951a5ff79b0500001c31a77b279601001759f0320eb31c7a77ad1337ab7a07f32d87a425d63308400004e79601001704555f7f32d80504f07ac88d54c35805000004513379e54e1767a50500007960100170450dd2048ac55f, 0x2722915b33857ff6270664bd4a20f034a12a58b1401920004f401a2ec51b04c12547b31416800004554c54e3580c800001079601301779a38e0c005038d7ce4f104e86301f01c0c300001a7960100170450507b21a71c30841470ff6f47a3133, 0x21819919a41169b7977293720286344664601381c045c3b489359e2961a10000228280fc19a0000810787293cf37344d19900079679a79b4f40130100177a40c07a57ad22e0fb1a87973fd43501a7a832330050d5dc7a93a451a4f81687e87fe, 0x4010c00847a879922f16803225e7e87fe28979e3a44f82722915b36983857ff0661b404c1d821917334d1b40001651201408781b745e5a330b1d800079769f69b3fd6ab4014bd4a20f034a12a1651201a187e1b400069f6ab72569979918d2c4, 0x69b3fd43575174068e40147b3140641254a251b7e834a1d812a0061f90051d800006b09303f45c1f900069f6ab40116512010105f1a187e1d800060c79679a79b4f401301001701a7ad5067a47a579769f69b3fd4356ab72569975174062c68e, 0x68e2454ce1611737b55960e24056c238224d00069f6ab62c68e4013066f534d17330b23524500015625781b4dc02f1c284c0605716ef37c6f84294ce5fb45326926a44123500001a1250cd31448720e00060c79679a79b4f401a7ad50679769f, 0x4f10077a81921b41306231431d809f20e6b351b24d7e87fe2fb7ff19200079679b79a38e01a7ad50679769f69b3fd4356ab72569960c75174062c68e4010077990de09f4a931412551b7e87fe7ff34824d1652c42187e41a10061f900524d000, 0x51a4f87e82912725b338562747b08d4a24bd34a0f012a1651da1401a12c442565e16800079601301001779a38e0c00500457ce08404e0c87a579b7ad22e0fb25a0c360c4f438d5537f301a5067a41a879769f69b3fd4356ab75174062c68e401, 0x6245dc22f1c63062451652c41b71b11920000c360c79679a01338e0c004e79b4f401001705038d7ce0840c87a50457ad22e5537f301a5067a40fb1a879769f69b3fd4356ab75174062c68e4014f10077a825a19257932330050d5dc7a91683a4, 0x7a47a808d51a1437a922f30062308d00069f6ab72569969b4017960130100177a879b7997972892915b369808d4bd0f01404151b41fb1852c408d00017b6ef1b400069f6ab4011651da1401a12c442565e14000069f6ab62c401796013010017, 0x1a869f6ab62c1921d851a1437a922f1c630624503824d19a0810780724c24831ae0380006104211b118d2c424d0002892725131d800079601301001779b01a5067a408422e1a862c7a819279e3a451a08d27219200079601301001779b01a506, 0x43834826d00069f69b7973ef7960130100177a43fd4356ab62c40126d52f1661651201a187e26d00072530624d19a08107807282b3080412a581f6b01924d026d0006c171c4e22bb68b70f3f919200079601301001779b01a5067a408422e0fb, 0x1701a7ad5067a40847a522e0fb1a879769f69b3fd43575174062c68e4017a847b3148a61256b351b03806426d22f03225e2721d83a408d03800079601301001701a5067a469f6ab62c68e40113051a1437a926d4152451fb1fc52f2c411f3b8, 0x6c209604243e83c0380003140061f900500600079601301001701a5067a469f6ab72569962c79979703225e2891302722911d83a45b304c69838508d14008126d27000045b80983d82846826d00034d21917308d00060c79679a79b4f4013010, 0x5ce0950950005ce06d06d00079601301001779a38e0c005038d04e7ce0840c87a504579b7ad22e5537f301a5067a40fb1a87970c369f69b3fd43560c75174068e4014f10077a84f416803820e6b351b0de4a927022f08032362309f0060e2, 0x3e26b81680000e40d168b07b0d10003bf3be6d66c50d10e00003c80e00d100001a0954a74a94870de0e13bf6c26b70d10950006c17e90e10e10005ce0e10e10000950e209604206e45f0950006c16b07d30e200006d09509500009504145e095, 0xc004504e0507ce0840c340168e62c69f6ab60c69b7253fd6994350c87ad5060381794f83c13ef0950064a74a90de0e06c16b00e20d10df3f93f707b0f73f019270f6e61680380003d93e16f716800068b0e571c0df68f1680df00070c6e63d0, 0x1301001701c01901f09101c00038e01a7960130100170193833268748677d122011e0ff7ce0f30cb81801f00038e01301005001c7ce08401c00038e79601301001704504e0508ac4f138d86301f01c01c00079979701379601079a79b38e01a, 0x1bd5060ff6f47ce7a30c07a23001595ff79e3a451a7262890c000079635a1947b90430910c000079635a19401301027c7237217247b901f09122f5077267c30950007ab5090910000137960107ac41276676531c22f2c963335801f000038796, 0x1709001c2127cd0950193265587d111e2260f34e901c00079601301001719435a0950c07ac7bb0f30c30ff6f47a37654221307a23005bb15909500079635a01301070031c2c962b35830072663322f0c300009501a79635a19401301001722e, 0x1a4877ac7bb0f30c30ff6f47a37661304227a23005bb1590c300001379601038e04e01a0507ce0840c87ad7ac4870df0006b06c169f6ab7250d10df3f93f707b0f73f019270f6e61680d10006c50c00c00003d86ec6ba0c0000038796013010, 0x840c87ad59a79769f69b3fd4356ab72569960c75174062c68e4017993c13ef0de0e06c16b00e20c00d10e101f06e06c04004246501f0000380137960100df19435a0c327c7237217247b901f09122f5077267c301f00079635a194013010017, 0x504f17ce38d0840c87ad7ac7a559a22e5537f35ff79e3a451a4f82890e80bd01f0ac4a70c32722914bd01f00001a2ec51b5c01253be06c0400e20c01560c30001220c006e0c000006c0404650c000003801809538e0100130507ce4f179604e, 0x3be06c0400e21560c00640007e82722912a34bd5a30520d100001301828969f6ab7256994017997970102ec2916985bf08d0ba16512038b1a187e0ac00003879601301001779740168e62c74075169f0186ab60c69b3fd43509538e04504e01a, 0x2722916985bf3ab0ba6270df7c64a24bd0d10a508d5b314006400017521938b0df00059a01a2ec51b0c312538525c6185d237f2a30ac0000130182897967ad59a7ac01a79769f69b3fd43560c6ab75174062c68e4010640ac04c4a20d151b125, 0x8102f35b4330800007967ac7ad01a4357997974152191fc51c80829158d51b80c12515606c0800007960130100177ad0187ac01a79e51a2890803a47a538d7ce4f179769f69b3fd4356ab72569960c75174062c68e40179925a0645793000ac, 0x29107d51b11712542a06c0ac0001617967ac7ad4357997970130106985bf3ab0ba0c37e87fe7ff08d7b507d44c1122be08d00069f6ab7256994017991651a12c47e42180a500001301828969f6ab72569979769b3fd60c75174068e401799080, 0x8479e4f87ad01a51a4f159a79769f69b3fd4356ab75174062c68e4014f40640800ac1d82ec51b1253be0c00e20640000130187967ad7ac01a79e51a2893a459a79769f69b3fd4356ab72569960c75174068e4010a54151b41611fb08d03b2c4, 0x38d22e7a55537f35ff79e51a28960c4f83a459a01f4a979769f69b3fd4356ab72569900775174068e40179906f2916985bf2190ba08116b06f0003ef0073fd2ec0c38193ab4945bf60243f46023a1a606f56a06f0007967ac60c0180130107ce, 0x6ab72569960c7517404017990100802722914836985bf08d0ba1a129d7e48a612521a2180dc0ac6bb0780410d100019a4114390ac00001a2ec51b1253be0c00e208000001301c01879603809504e38e0100507ce0840c87ad7ac01a0454f1017, 0x130187967ad7ac01a79e51a2893a459a79769f69b3fd4356ab72569960c7517404017990102722914836985bf08d0ba1a129d7e48a621a2180dc0ac6b00780410df00068e62c7c60130187967ad7ac01a79e51a2893a459a79769f69b3fd435, 0x1c00001303801c01809504e00738e0500107ce0840c801f0454a97960177ad7ac22e7a50fb1a838d5537f34f15ff79e48206424901a51a28960c4f83a47970d12320df2ec5c01223ab85360245f2ee7fc0e00d10007955920e000068e62c7c6, 0x40168e62c74075169f0186ab60c01f69b09504504e7253fd00738e69943501a0504f17ce38d0840c84a97ad7ac7a559a22e0fb5531a87f35ff79e3a451a4f848228906424906f0d10a516117312a08d2910c30807d838585323240534a11f5d3, 0x5832d48c53f0dc06f00040305805800003801301c1c77c97ca01050738304505022e7ce54e08406400001301c1c77c97ca7960100177ac5073830450507ce38d08417217e03800001301c7c979679a70509501f00079601301001779703801c, 0x69f69b3fd43559a7a450d7fa6ab7256990452d85ff3a408488d3580385d67a262362c68e7c660c75174040125628a0077990a51b412a7d818515e8a606f6b30801511252fe34a3f65c008d0af06f0008054d508d0007955680800001730eb01a, 0x25628a0eb0077972ec06f4e952f3066b30801512a37f43f608d0952e62f25c05fe3af06f00069f6ab72569969b1a156c7e421a09500001a12a18c2fe48308d0d308d0002ec79701301c7c906400979601014204e7ca1c70177bb5160504f120f, 0x68e7c660c40151601a2d87976b31512945bf3af7ff07048348c18c2270a40954cf2f20800007960130100170647bb01c1c77c97ca0091420504f159a7a450d7fa0452d85ff3a408488d3580385d67a262304e51620f69f69b62c68e7c660c401, 0x7e869f6ab72569969b79601301001759a7a462c0eb01c7c97ca1c75162d87994e952f08030624524d0951a119a0562f27e440608d07882b5fe1a310b1930ba0800007e44211bf08d0007e87fe0131c77c97ca79601001759a7a450d69f69b62c, 0x79606403879b0380000100130640090504f101c7c97ca1c77960177bb51604e04528a0380072d879979714225608488d3585ff5d620f59a3a47a269f7a469b62306f7e87fe0800a51b416103b89472f07d3707b502d66e44c42a1e3038000, 0x50e55f23b0950007960387ad00701301001c2d854b7664f10a55150800007e87fe01301001c2d81c77c97ca7997974151b416117312a03b8942bc72f07d2657fc7b502d6e111215442a1c021b7044133707011f750c5422c22e95e864630006f, 0xba12f08b0e708b00032d08d08d0000380077960130100170807a23000950180504f17ce0a50800007960130100177a827801c7ca0902fd36211e5435b33265d57bd7c47a109557909500079079471e7207932dc23c1161e92087b425e1531e7, 0x5f45ae2c209500072f0928528373c661005608d0007960387ad00701301c1c77c97ca01001779979769f0186ab60c69b04504e0507254f43fd4f17ce38d6990841a117254e7e440614313321a2181a34f80ac2c40783cf37380244d08d8b010b, 0x32d32f8781121340df00031c7247ce59f0d10000ed71101a7997973a53ac7ff36a6360af53614d50f8792c413419a0c318d0af0007fc4087e402039e8270c30000ed71179979732d32f4690af00000754e5e01e00a50000453a40b85e00a4000, 0x3622fd79701301001c2d80900172787ca7a85b331c0953287627637647c97c41c77cb7bd4ea2f851322601a7997a25d50a47110ed86b3a22e47ce0a50af36a08225f0df6360d148c32f07011234407267f0df00079979701301036a25f6360d1, 0x7647c41c77cb7bd4ea2f822601a7990df1d954b7660a47110ed0512e45e90af25f36a0d15e863232d32f2c287811250f34418468c0af0000ed7110517135373ee3e53f33ea6c26886c16873bf0510007e87fe0077960387ad06f08d79b08008b, 0x7ca7e87fe06f08008b0903282fd3627625137cb5b37632267bd7c47644ea08d2a20af5d53000a47112e43635e90af00079601301001701c7ca0070387ad06f0802787c979b08b3625132a27e87fe08d2fd7972d80907a85b331c095328762763, 0x2f13fd41373b29a1e469f04d2fd36231c5b204d0001b42ec07d7dc7d817316117b41544c1544051572408534440df0001b42ec07d7dc16117b4151227fc7b545f44c1548531ec2400d10007960130100177a879b0382787ad00701c2d81c77c9, 0x2267bd7c47645d54ea0a471105e0a52e437f7fc45f8538344567298298a58360203cf42c19307a1e50ba40670150f1a30e00002ec12201301001c2d87ca79779641517b1b417312a07d7dc0d137f2fe0df01d3cf3b71f045e43e16f2bb148701, 0x2f87bd7c47645d54ea0a47110ed05186b7ce0e10fc02804d0007997970783cf34437307a68c87e18413453553632d0e10000af2ec1227960130100177a879b0382787ad00701a01c1c77c97ca79908008b0903282fd3627625137cb5b37632a2, 0x7c97ca09036208013e5137cb7bb2f865753961e31c0615fe0610000130102d87ca79601779709531c7a75b308000079601301001703827800701a01c1c77c97ca79979779b7a80af2ec04d0800e008b0903282fd3627625137cb5b37632a2226, 0x3827801c7c97ca40169f6ab1ae16508b5137bb08000004d03800779979701301019a0fc82937212102813244d7e885285482783118d13802d2c445c8787e18934731e306169f01869b0502964f153c0610007960130100172787ad01c2d81c7, 0x4f105008b0000610783733cf44d04d7960387ad01301c1c77ca01001740908036208b7c011e13e54308b00001301c1c77977962f808b71100200136336a63608b0000130100502567b60a27ce0eb08b0000613cf07837307a87e796013010017, 0x7d713703b37f3cf14a1f002d2fe45e22416f7012f14131e45d85fe8764f105008b00004d7960387ad00701301001c2d87970610781993cf37380244d07a40687e11a08b3c60560241aa22442446b12711b56c43139f7013045ed1e25d85fe876, 0x1c2d879979741517b1b416117312a06f0d10df7d73b713703b37f3cf14a1f012202d2fe45e43e16f2bb1487012f13fd41373b29a1e469f5fe0684f100105006800004d7960387ad00701301001c2d879708b41517b1b416117312a06f0d10df, 0x15d04e5167c24e90950000680610783733cf44d07a87e11a40680219904d7960387ad00701301001c2d81c77c97ca7970560242241aa42446b12711b56c43139f7013041a35ed1e25d85fe2174f150c05000106f00004d7960387ad007013010, 0x2b541d36e15a24047588449404d00001c7960070387ad04d08b0680610783cf37344d06f1930800950a404554e5d97b20380007963627ad0131c77c901001779914b38332600111e5390cb0ba05e0a400001301c1c77c97ca7960100170097bb, 0x23543c49442d1cc0278082bc2ec0611e60ba7041a51c110b06100001301001c2d81c77ca7975fe2c22f15a07012b306100001301001f0507ce0844f104503800701c2d879979708102f16b15664040a19a0fc72843b8851c01e38b05fe1a42c2, 0x3000cd0702c903c7a460c15f03c0001a57041e61a643f06f00017b41542f0681ac06800041537f02001d7b58098191b381446042d43c49402706800029e14f1b417b41501f00701c79901307737c0601178091b38206f084d57180c2694605fb, 0x70116f2386f81ec46049403c00001f03804d1b414f0100130504f104501c2d85ff3a406134d07d11729e81942711981415617b41579e7ce79601738d1720eb04e01a0071c77c97ca7997970a81e30ba3ac43206f10b10348b48d32d5d60726e4, 0x3a404d41517b1b414f29e06134d81907d42711711981415627303c46d43c85826984d84a03c00004d01f0380100130504f104501c2d85ff3a406134d1b414f07d11781942711929e81415606817b4157ce08400779703c5fe2b28b01a52c2413, 0x3801a00701301001c2d81c77c97ca79601779979703c0090ed01814b3833260020510640a43627d111e2780015137cb0cb5398182ba7ce5d630063604d14f38b03c00018118421753668c15630704d00001f03801301001c2d80450504f15ff, 0x7700007d07734d06f00001f03879900779603c79b06401301c1c77c932601001714b3837ad01836211e0cb05e04d29e14f1b417b41501a0b41e30ba45c44b53950f5711171a506f4134327015fb1bf6f806100008102f16b7281e304d00001f, 0x1814b38332600205136211e5130cb2a222681805e7ce04d1b414f06106f11744c07d0a52e437f7e84558092ec49481946004d0000131c77c979913434453668c18407753907d00079979732d32f2730775710770005c207707700046946d0b3, 0x7ce08454e4f101701c38d17214318769f6ab72569913360c4f83580380072d81c77c979907753963620721936b06107700043302f06100008116b05e00079601301001701f03c79b0642787ad7a803801a00701c2d81c77c97ca7997977110ed, 0x4f101701c38d17214318769f6ab72569905e21929e17b41579769b3fd43513360c4f83ef7c904e4f475174068e40101a1c707707b68b53932d34d2f937c1258090823be8204a971c32e0c96b407700001f79603c79b06404d0457ad013010050, 0x6ab7256990380f013360c4f87404013582781c77c97ca79905e41517b1b414f24506f21911744c0777a45a550d26f2762a26b007d43c62a0403448a656920c07700056649d07d00001f03879979603c79b06404d0457ad0130100507ce08454e, 0x7d53932d1bf2f91f01250820944a904e0000b429e45c17b43579601301001727879b1c77ca7a45a526f6b007d09403f8a61256b93e407d00079701f79603c79b06404d0457ad0130100507ce08454e4f101701c38d17214318769f69b3fd435, 0x14318769f6ab69b72569904e08135b06101c00001f0380770b479779603c79b06404d0457ad0130100507ce08454e4f101701c38d17214318769f69b3fd4356ab7256990f013360c4f87c904e4f475174068e40101a0071c779929e24521945c, 0x85572832f33b88543a1e337445e3c61cd36a46b61e63c39403800001072472172301327c79601c7120431c322f1331134f037a01f00001f01c38e01c00001f00701301001c2d879601779903803c79b0647ad04d0450504f17ce38d08417254e, 0x1072472172379601c7127317aa7b909103c0004283047993fe62d02f01072472379779601f7110ed0180193260023ef3f00bc7d17167133e56c26880385802152217284b503800062d02f79601c73179979734603116b15664040a19a0fc, 0xbc32662d02f01072379601c73179979701304e7d134603115640a0fc85572840c88543a1c036e3c637436a3631cd6326460ff05000001072301327c79601c7127313267d16330ff11304d04e0000193830187ba3267d10147c908786c2fd04d, 0x7281c432f8855803c636436a6326360ff03800062d02f01072379601c73179979701303c71101932604e3ee0bc7d171339f4b515640a7288853641c03c636a6326360ff05000079942803803c0ed3f071305001803800003c0027113e5688019, 0x27c79901f7110ed00205032434d37c80982080c23506171353733c0640003f03252bb06100079601c71211304d05000001072472379601c73179979701302f62d0382bb1487013fd73b69f05001f7110ed0193263ee0bc7d171339f4b515640a, 0x4e05022011e0ff00371318a53637a7b051300300001832611e00271129e17b4157997973e53ee5376884357013c53460f12194ce07737c25b1f006707d00306900300077077a0030030005c281107d00056649707700003829e17b415013010, 0x7967d10510190177ae01c7127312d35130cc7b08710d736336425b4610e10380000187963267d101901c71273101301001737a0620382fd00100100063353653563212c0380007960130100177ae27c01c7127310381b414f06403c0ed018326, 0x1c7127312d379703c7110180193260020507d122011e1c70ff0015130cc0381555b38717130d73e53ee0c56c268847b48404e0010007c50bb04e00003c7110027972cb56d01804e3263478941610ed7993f02bb01301027c0500ff1c711e220, 0x1f00271101301027c0503242ec7e80ff1c70187963267d10ed00372172301c7317aa7997973e53ee5376884357013043c568732734d80312807809219a0fc1120a03720b532f4602f36323b225959c27f0380000030107237960130177ae27c, 0x100079601301001700121227c01c2d30180190500907cd1c755800200001072472301327c79601c73179979700300101f7110ed0180193260020500bc7d13240ff2ec7e87fe03871306116142111108d18d32f2c463221536a580001000001, 0x1c0011827ce6f40130ff01a7127317aa0020911a72891137c31797264f000200079601c7aa00171222e1bd0101827ce6f401a0130172d30431c37a217655379e2124f000200001300200103c22f00100000101301027c79601c7121137267c3, 0x147ba01119479a35a7cd7f70c10020bc0032045540030007ba35a19401172187400300000135a1e11a28b800200001079601300100100001701c2d300101a1820ff6f47ce00201801932605004d09022011e7ca0c2558818212001000010796, 0x90147ba0110191e11be1a203d27c7235477d179c7aa7f70cf5a927f1c70090000010030180900097ba0075547aa7f70190000010030187ba0116f472103d1820080170000010180147bd7bc1cf3900bc7cc7c41bb597010000001018090009, 0x110170070180004f17247ce0f80170007247ce1820110000011a21be1e14f153c01000000a00b2040090000010117ba0180030100170097247ce03d1820080030000010030180907ba01100973100703d72379c5477d1009000001003018090, 0x301a7cc28926451a03c00000373064b6774f17247ce1411820f824703800000100901801268274c0197cc7c41bb7260077aa7317122d337e11301c7a87ea79f7067a55a163633001f00024932350701c0000011a21be1e17cc054019000010, 0x68968f74a7892ec31627204d0a75f013b4870b94ba04e7fc0767f248e04d0002ec7e87fe4611ba08d04e04e0001615fc04e0003eb6a735335446104d0000030017aa71222e1bd01a7311137c317937e51a7a81a72901a85a95a133003d000001, 0x510000011c71bb0072d32497c334b13105000000300168274c2826a23eb5296a73c90077127317aa7f769f6ab72511074062c68e01a1821bd22e03c03d1bb1c722f5572645091a72901a84f83053c112d14e1836b75512712c84f43d4881315, 0x8523732ec44d04c10147704d00069f6ab7256a73c93d474a68e62c3c13eb5294010db2b77f102f0bd1014770620003530765f04ac48e7fc7f206100068e6b72c869f6ab7257403d488131574a7892ec3162c642104e24f5f07fc37d1c28201c8, 0x610007127ca7c911305100000300104d68274c2826a23eb5296a73c90077127317aa7f711069f62c68e4011bb1c722f5572645097b67b71a72892901a84f83c16b72c805051c2374f41835513d405168968f53687b06137f06284108d0927fe, 0x30057958334033f25b37f3512d54522d606f7351320620000010070381107317122d301168274c04d0510617cc7c411337e2497a87ea79f7067a55a163633004d0000010072d37127317aa0612497c334b1310610000017f75074f332312d551, 0x3302257fa5365a52a108000055755877f07d00000100b7c906401a70700a0074f30fe06925854911d58330000d02b07700073079600d3aa3586215dc2b600d00000300101a88a10b07f3300690000014e84e918306400000100712d14e0a77a2, 0x101a70700b00707d2c537f0800fe06424955125812d70650f5793480840044ce0800007e82ec12245f85383444645622908400000300100b00a00726408024930000d4f30a708000000300101a70755125812d70688a15051955228932c, 0x704d00a00b7324f17247ce38d20473673873a73c73e77d3bc3be6db6de06207707d0802c52c622f37f7e81432ec29008b7fc37d8190041b406f6f00685fb04d00037f0870044ce08b0007e82ec37f01a0d112208445f50f853834101456087, 0x7ce0f86db69f6ab40174077d3be01a7257fc85414909205637380204e57d02407a44d2a319946b4061011d41aa19520a5bd08b00037f0877fc08700000100b25855130000d02b08000038d21200a07700000300103869f6ab11074062c68e401, 0x6f1b414f1178a434d81952742719811943242d1ff6f80a500062c68e4010872cf12a08b44e09507857d19a0a400062c68e4010872cf12a85383409101a85283744d1121013b750f1ae09500009247185209100062c68e2cf12a3bc2824f1, 0x42d0a40004151ac42a43201d2692011f07b51b384d0b30007e82ec37f8090044520680af00006f1b414f11729e17b41537c0608091708206f084d57180c2695fb44242d1980a800006f8a429e1b417b4150a537c8098205715275fb19842d0a5, 0x5190f31600640bb0004f17ce0f800b7327387360ba00000100301a03869f6ab74062c68e40128277d3bc4f17ce3be7070f86de00b6db08088a2890a400417b1b414f29e8a406f1171696980a50a834d8194271190af0b38142cf44244e19813c]
private def sub_c_0_8 : List Nat := [0x4271190af8142cf26c8081ad0bb0bc6f822420b4320bb00046042d1dc0bc00000103869f6ab40100406f1b414f11729e1198142738a417b79a19472511062c68e0f81b81f06f84ce34846015c4475be3bf6b00bb25829757b0bb00001a305103, 0x20907a44d4751fd43a40642411b2d115c1aa4311295bd2022c76010bb00003869f6ab62c68e40100441517b1b414f29e06f1170bb37c80982057180c5fb2350af1cc2cf8080af00003869f6ab40100406f1b414f11729e17b41562c68e34d819, 0xbc41516112a2d22cf15437f7b50950000fc18d1992c42090bc00000300101a03811007d69f6ab68e4017e41b42090fc2c40783cf16537380244d0641062d22497c317944e6f909551a29009500069f6ab40189457d1211610781993cf80220b, 0x36c0bd0007246a20af0bb18d2c419c41883707857d19a0bc0007243eb7e440619b0bb00062c68e40141516112a2d22cf15437f7b50af00000100303811007d04d62c68e4010a473e73c73a0ba3c952968200a3eb6ed6a274c19479a0af0bb095, 0x2404401eb0600c233d46e0bc0004211ba1c80204150c200006f1b414f11729e17b4157246a23eb3c957180c1560c16f81b31f05fb84d42d26919d4420c100006f1b420b2098264321190c10000bc7243eb69f6ab40102f2d11c87e419b417571, 0x30000d02b00d0000030013aa3a45db2a63000c100000300168200a74c19479a35a7ca7c91c72e37260515073a47ac5d93693587b663659d32c0bd00000103811007d0950bc0950000bc0bd41517b1b414f29e06f1170c12731c228d45c8131b3, 0x8ab0cb0cc0d722e0e07e41b41950044060690000e03111b62c418d11f16182016e0e00000e018d11f41506f1121567982ed3100e00002c44181960e00005dc5537a20d70002267a150d0cc00015e2c41ff1b67e41b716a3104260cb00000100b, 0x1b54170e000000114e12d65463634033f25b3b83511d547447039109500000100304d03869f6ab11074062c68e4010950bd4f17247ce0ba01a7070f814173a00b73c7ca7c91c706973e06425829029377d3bc1433be6db32c1c36de0c100d578, 0xba00000100303811004d07706910e14e12d69f6ab74062c68e40100a00b4f17247ce0ba2710a714173a0647a230073c57855173e1c777d3bc3be6db6de0957b61a707f5537a109500000300101a18014332c0950cb0e051a0950000e07e4195, 0x74c07d5512710bc32335806401a0ba0e151a50650729013b22f5bf4873a461f03606c7898816be5006c57f439831731939946d0690004010e288315680c16e0368200360000af57d19a0e20007127ac5d80e100000300101a5ba5fe29071251a, 0x7a431413028f06900000100379b21c04550c18054e0ec7b622e5a928f04009443c45d25104d00004d06900901768274c7cc7c41bb72600900000100303811004d07769f74006918012d14e10e18309519479a35a0173c96a76823eb6a22820bd, 0x51c4f418010e1833d48814f84e97893c11fe3be6b76b60f70950c40b906c70d0c60db15680c1c216e0ee8204cf1010e700047b47d0de0950000010030197401be0022141a21e10a37c350c21c18010e1830a75fe79b4f44f888178904d7ad5a9, 0x68274c01973767869f6ab7404011be0020125112826a26ed3eb5296a73c92141a21e17c33a40e70c87aa7317122d322a0cf4f45581801837a88810bc4f87891bd1fe0953be2c60c40946b66150f70ed00000300169f6ab74062c68e4017ad7ac, 0x7c8024cf0db06900034038147311600000100901000a68274c3c96a70123eb6a22827376780691c70ed0191be0025111a21e17aa7317122d322a7f755812d1830a75de0bc2714e91500364f431535d3531f004e1b80f300000100300901000a, 0x6ab74062c68e4011be0020125112826a26ed3eb5296a73c92141a21e10691c722f0ed0f30c87ad7ac7a50e75bf2491797a87f05795524f85de7a17fa3c112d25e6b71033bf3410bc6b65f738238538744e45f1167898816be2322bc45b46a066, 0x6765cf22e19c1250000030017122d322a5581800bc01a51a11e0000017ca3237536f90f37067a55de7ef7f77310f30000010032893237ca19e7f02267a17fa5de4e63697a862322f50e7a079e0f300000100300901000a68274c01973767869f, 0x4f419e7f05798812267fa7893be3406b63c56b73411251801030bc5f411638206900000100301073767869f6ed6ab4012826a77406a23eb3c91be00a00268274c0194f48817893be6b60f77253d474a3d50127a85112144f828f1fe0c4094593, 0x1a10351a18012c00073767869f6ab7256a73c93d474a3eb27d27e44412c00000300100901000a68274c01973767869f6ab74068e4011be0020125112826a26ed3eb5296a73c92141a21e10697ca3232897530f37c33a411e0450c85ff7ac7a5, 0x5bf4f85de7a17fa2d322f7a83c112d25e6b71033bf3410bc6b65f738738238544e45f1167898816be2322bc45b46a06607c8024cf0db0e700000300100a7ac7ad73767869f6ab72568274c2823eb0126a73c92890f37c34f43d439674a39712c, 0x4f418012d5d85e88814f878904d04d00000300171279b0c86ac10b11600000100306900901000a68274c01973767869f6ab74062c68e4011be0020125112826a26ed3eb5296a73c92141a21e17ad7ac7a512c0e77c92497c31797f05795520a3, 0x3eb6a73c92141a21e104d0ed0c812f7aa7312d322a11e0bc5bf7f75a618012d1837b67b701a7a813b4f82714e95534874f40363d48811fe08574a7893d52c60946130690003c80850850000030c85582d312f0000030017407c91c723310b051, 0x8500000100328932371273118012d89763622f0690000030010091be1a221401001273768200a51167874c0020190e71160697ca3232897ef75311e0090000010030e706900901073767869f6ab72500a68274c0197401be0020125112826a2, 0x4f462c68e4014f83c16b70951a83bf6b60b90f711e5111fe0c470d3fc0c60db0ee4df4cf2c81340000945830ed48e04c7f10767e009611e0000c470d0c60ee7f14ac0ed0000010037121a229026406189722f0e700000132306922a1a2258583, 0x6a77373eb6a228204d67804d0000030011370070c82141370000010030117aa7317123c96a75290127373eb6ed6a22827f76787400850e722a5a918012d14e18322f0cf2715094f47b67b73d48817891341a713700000169f6ab72574a68f689, 0x3c96a75293eb6ed6a22822645097b67b71a72892901a84f83c16b73bf6b60f70510610501374f32374f418f1833d488109574a7890ed13448e5bf0c504d0004f358312d1370001c70510510000030011377ca1c70510071e11a22140101163c9, 0x22f0cf86c14e53913e00000300104d13432c2b622f5d936935863604d00000359d61f7b61340000030013aa3a46020cf2b104d00004d10228b72401101000801100000100304d2b11be32c03800740168e62c74069f1106ab0117aa731712725, 0x14b1280782d644c14d00037365b1ae85258502414b0000010033ae3aa25e14200000300100b00a32c22f15025800d63601700000100301119479a35a0170bd68274c04d71213e13479e3aa3a41402892905bf01100071289714000000300132c, 0x59a73068e62c00e00b73273673873a73c73e3bc6db14170701038d0091437b61a72901a86335a67a230033007f55112d1421530071ce0a45f415700074077d69f6ab62c40114d5f45ae2c518c08700415300001a69f6ab40113d38150f18c004, 0x100301100a72401a7ce70700b4f10171437b663330001000e38d29015033007f55112d1a71411a87a214255328973068e62c73273673873a73c73e3bc6db0090cc17986c5361530071ce0a45f415900000300101100a7ce72401a5064f1, 0x100353626415d00000373074062c00e00a00b73273673873a73c73e77d72401a01069f6ab68e4010090a40082252c62c550f08788389608700000100373062c00e00a00b73273673873a73c73e72401a7ce7070104f15f45ae0a422500815a, 0x2af40605222c4ac12804f37385266f04f00068e40184169f6ab72578078174316f1728814924d11071720004d049110417200068e4010dc0d86b66b73c516f00069f6ab40115e2c47d81fb0041da4e187c16800000353615d79e1ce61f15d000, 0x14101a70701038d0090171431577b61a72901a86331507a230033007f14255112d15915a08715d04f0075fe1ce0170000010031e82ec01a70755112d14329015069f6ab40174077d3be68e62c3bc77e1536553a416850f18c26e00441d172169, 0x7b61a873062c73273673873a73c73e01a7070100090075e97a23001425515fe12d1ce0a45f408700000112d14e0a755130004f00000300101173069f6ab40174062c00e00a00b73273673873a73c73e77d3be6de68e3bc6db73f7414f17247ce, 0x29015033007f04f08701773068e62c73273673873a73c73e3bc6db74077d69f6ab4010091535ba15a1e82ec1682a750f37f18c26e00441d1227fc10545f42f8531d00d20d200000300101100b00a7ce7244f114300e38d29015033007f1a7141, 0x1773069f6ab40174062c73273673873a73c73e77d3be6de68e3bc6db0090d269815a1e82ec3102a710542f2d62a922d06f44227b41c2c418d0870001fb1d041543000472919383610500000300101100a00b4f101072401a7ce70714300e38d, 0x1af1f10d76292c40d27cb52e18e14e5bb64d1ce01100000315e0e022e0d200000300101100a4f17247ce14100e1437b61a72901a81503300875171427a208700000300101100a00b4f101072401a7ce70714300e38d29015033007f04f087289, 0x3403803814700870000037b613301a7ad7ac51a01700000300100901173000e00a00b73240168e62c74069f6ab4f17247ce38d01073601a70714173873a73c73e77d3bc3be6db6de01708732c1c322f15025829029308000d7ca7c95830c10cc, 0x18314e01a7b688a29314332c36962c70700b08000d22f2717ca0c10870d26291af3010082ec1e808700074077d69f6ab62c40133f3402433b85131fb4153c61200d200000100374077d7b614332c13336969f6ab62c01a51a5bb0b062964d33f, 0x6ab40115934e24a1122ec02880c30b81982037411200069f6ab4013b81fb1b14153c620509285215900000300b01674062c11073273673873a73c73e77d69f6ab23989120502f1b172815700062964d33f340380381470105000001003863110, 0x832ec04e45b1e82793803910075d443f1d457144b0af81f40e05c00037f72f2a37fe5f40e308300000301700b22f50d1c37b613301a24a2ec30615a15178078174307005c78348c48e0830a109f5d005c00040305c05c00071f52515a00069f, 0x1f100d0001574f35351af08300000100301786369f6ab40174062c11000b73273673873a73c73e77d3be6de68e3bc6db73f74177e01a7073697b614322f32c88a0807ca0c100d29314e1830a727162208765410515722e0d211224c34f05c1f0, 0x100300b14101a7071502582902931431c308022f05c7ca0cc0c10d70800007c924955105c00000100386369f6ab11074062c01a7073697b614388a32c01700b73208000d22f73673873a73c73e77d05c7c908362952e33f34011d3b84f3, 0x33000b07f08770614268e62c73273673873a73c73e3bc6db74077d01a70704f29069f6ab4010a41f15f42c41ce5ba18e50f5fe0c115e65553679e0a40001f12c401a18e1e850f2ec1652a706f42f2d60c100000300101a7075513005175db087, 0x2a703e31037f47c33f34e0526310d72af3ca10574815110500074474610500079556f0d700000374077d69f6ab40101a0084f31530165ba0041e823416841d50f26e0c10000010034f10097ce86311001038d01100d01808032c1411431a71a8, 0x74069f1106ab38d00d01800b73273673808073a32c33073c14307f73e73f1a728929004f77d3bc7411a83be6db6de0877065531422260a40080c11791051530165ba0041e823416841d50f26e00d00000100300832c01a7075366981e82ec301, 0x5ff5fe3aa04f0000037b21a71c359d08000000300169f6ab7257407ac7ad01a03c00726473105103d51a7f70e70501a71035b82374f44f80a75513d488109535374a78906c25b35404f00000100301a0110094f17ce01070786314140168e62c, 0x39931946d0c100069f6ab72568e4013be1f106c6b63b80f73c55956b70c43dd1f348e68b4380ce7fc0a40000010033aa3a460208700000100301100d00a7ad7ac1bd0170127a568274c7376782826a23eb6a73c904f35a07779a7f70805532d3, 0x35a0bd07779a7f70801a85537a12d30870ce60214e14210332c22f25853905c1050000010031bd0805537a122601a50613b4871a87f77c30c151a59d18032c22f5390ce0000030017c369f7402891302375510a47898816be6c55003983177f4, 0x5296a73c901a00904f10503c00726403d73105118251a0507f713b1a74f34f42374871a84f81833d48813155513c174a7896b73163be04e6b60760f748e0ed03c00000300100a7ad7ac1bd0170127a568274c7376782826a26ed3eb5296a73c9, 0x1bd03c1e11be1a221451100210355318012d10e1837a151a4f82711303c14f422f6b78810951fe3bf7890c46b606c0f764c5950401b050600d00000300100d73767869f6ab72501100a7ad7ac1bd74062c68e40101768274c2826a26ed3eb012, 0x1337b635850932c22f03c1e11a251127159c0795085a94f43a41837ca19e8815e37fa78934012504f00000100335836900755105103c00000100301101a00d3c96a752901273768200a3eb6ed6a228267874c7ad7ac7a501740168e62c74069f, 0x55174a7890f72fa3a40ed5f848e3856271050000030017f769f6ab74062c68e4011e11be1a251150859c18012d1834f82713c14f46b78810951fe3bf7890940c46b606c0f759570d1fb0c641516b1050000030017ad7ac7f769f6ab7407a5369, 0x7895fe5203be3146b04894a90f01641050000010037ac7ad04f1051a71c321450926404f0000010037ad7ac7f769f6ab72574062c68e4017a51050072640512d34f80613c122f0506b71404f34f43bf7b728912d1833d48810956b61a8553176, 0x3eb6ed6a228273767868274c0bc04f7310072147ac1054f81e17404f48810957891db3145fe11200000300101200a7310075112141a21be1e104573767869f6ab7404017ac7ad68274c2826a26ed3eb6a73c91791804f451c3d488112c27d689, 0x5290123eb6ed6a228273767868274c0bc04f7310072141e162c68e7ac7ad1054f83c16b71127c97c32716025f712d38212500606e04245f1050000030010072144f81a248947d4a70e80de6be12500000300100d72400a0090113c96a7529012, 0x1c55125812d50800200000355219e24935850755322f1147b750911200000100300d7247376780bc01201100a7a568274c2826a26ed3eb5296a73c900904f7310070451be2145111057f077f35855310500000300100d72400a0090113c96a7, 0x7a17fa0021425092908b81be2897c32375515077b622673767869f6ab7257402826a26ed3eb5296a73c90c10a45367898816be2676c55002843d539b7f468b39939c43f7d40bb02a0a40000032b61147b750912c00000300135a7f732c22f002, 0x79a0bd0117ad7ac35a7f70127a50770801127a17fa0021426027c308725e12c5ff2820095092892908b81be5072375510a44880c50986be4d74d60bb0090000520e853d0bb00000300172400a7ad7ac35a7f701268274c7a50bd07779a080112, 0x1100d72401268200a74c7ad7ac7a510535a0bd07779a0801120092d300900000300100d72401200a68274c0117ad7ac7a510535a0bd07779a0801127a17fa0021427f70876027c300959d18028929051c00900000300100d72400a68274c105, 0x6b63c56b70f77253d474a3d518f2a27a80510e72d312c0091be2145115080851805074f81fe0950c40b909470d0c60ee05c3a46152e02c606f12f89116b05c0005de6137f12c64d205c00000105c2711e101100001f0097247ce10850600d000, 0x2826a26ed3eb0125296a73c90517f701f2a279f7060114f43d488174a7893be6b60f73c56b705c26458306132322f11e5091a74f809505c00000100301852973767840168e6ed69f6ab2826a77406a23eb3c901f7f70127060114f48817893be, 0x7ea4f43d488174a7893be6b60f73c56b708512d22a4f31be05c0000012d37a87ea0510e77f70983230855511be0850000030014f412c7f750751c22f1801835097b61a75531a84f851109511e09800000100301873767869f6ab72574068e401, 0x6a73c912c7f701f05c0e77a57ea4f48817890850bc04f55855751104f00000100301f4f40090171821035e01807b24f809506c09444c45d2ad08500000101f0180513c96a75290127373eb6ed6a22822d30e77a867840168e74069f6ab72505c, 0x28903c0000010037f77067a501113e13418f79e3a45095bf28908500000300104f08000d00a0510122d301f0770021127a513479e3aa3a45092892905bf05c00000d00a04f79a04f00000100d00a0127a80512d37376787402826a26ed3eb529, 0x100359d29051c18000d0bd04f7376782826a77f701f0090bc2535572ec26731504c6554880a405c0000011e11be1a259c04f00000100300d00a01212c7f701f2d305104f08005c0e70851122fa5117ea26403c06118f5e022f3a45095bf, 0x16b80c82007700000300103c00d7376787402826a26ed3eb00a0125296a73c97f701f00908004f0070bd07700204d0877a559d1127b62892902267a17fa6241426027c30cc05c01a5ba0ce50613b7f607d48703606c7898812675007e82dd05c, 0xa03c74c00d00000100300d73767869f74062c68e4012826a26ed3eb00a0125296a73c97f701f03c05c79a0071be1a221451150818012d1834f80113c14f46b78811fe0953bf7890c40946b60f770d0c607706c0c87ef1c75a903c00045d16e, 0x101f00900d03c00e00a00b7f34f17247ce0101082d870708532c15053525814e55162030000d00000353607779e08500000305c14114386a7b67a21760770000037b21a71c359f05c0000030017aa1947ad0ec04500754e21403c00000d682, 0x8500000300100b00e70732c22f15008525801155130062014e09806452e08308300000368e62c00e00b73273673873a73c73e3bc6db74077d69f6ab11d15e6262c41575580fe0360081ff1990af14f098000001150258551632300085000003, 0x110a411d15e6642c413d5ba0871e80fe41d55822d24c1d044c08300000374062c00e00b73273673873a73c73e77d06451301615724108508162d73558a6180a400000301674077d69f6ab62c4012348372c40920781fb33f19a0e28aa2aa895, 0x7ac11608300000d08368200a74c03c7127ac79b04f04d0070bd00d00000300100d01f0094f17247ce01001810870714105c03800e00b73262c74069f6ab7f338d2d873673873a73c73e77d0831430777b62892903aa5531a82a27a2706633, 0x2140830125111e173767869f6ab72504574062c68e7a403c2826a23eb5296a73c900954e0c836913335822e7c91c723310b5d84f81150bc4f41833c17fa79f3d48811fe0952d96b768f74a7890c404009437f3df3d52da6488663435e781b0bc, 0x125111801834f81fe0950c404006c70d1560c60ce0000030010bc01f00a68274c00d35a7310071be1a22140837376787402826a23eb6a73c90097c910b4f41808812d94f878937f09525c0cc00000300101f00a68274c00d35a7310071be1a2, 0x3d48816897893be6b06b63c56b70ce1032532ec5200e74894a90f01640ce00004006c0c01560e700000300152973767840168e6ed69f6ab2826a77406a23eb3c901f00a68274c00d35a7310071be1a22140834f48817893be6b63c56b70f70bc, 0x62c0071e11be1a22145110830bc7a50cc0ce7c31792490f35bf4f87f05de3c112d6b712500606e09604245f0060000030010bc01f00a68274c00d35a7310071be1a221408304573767869f6ab74068e40103c2826a26ed3eb5296a73c90094f4, 0x77d00d06a03e04006c46204000000300100601800e38d01f0097f34f17247ce05c14136970655304200000100601f00901800b2d800e7f37241087ce7077c324901113170601100000300100d01f52901273768200a28267874c03c35a73168e, 0x4c37f0e634c04000000100301f00900601800e7f34f17247ce05c38d14100b35855301101003862c73273673873a73c73e2d81087072ec7e81e82c55ba5f738062745b50034c08300000300601003874062c01800e00b73273673873a73c73e, 0x2ec45b4697e808880c2d517a44f08300000100300601800b72401f0091087ce7070102d80114f312d5513004f118f62032c86a3a400e18305c1413581a833026450e29032350d7f338d55300803862c73273673873a73c73e00d04047b0832a7, 0x46d2d63934540880002a72a945508800000100300601801003869f6ab40174062c00e00b73273673873a73c73e77d3be6de68e3bc6db01f0092d87241087ce70700d2ec7e82c55f738138046908345b3118370a01610780830005c2083083000, 0x2d838d7f368e7241087ce7074f100d3012a731004c37f0e60d77f40886185ae5f73480844ce02f49537408140c36e0a000000300d00601801003869f6ab40174062c00e00b73273673873a73c73e77d3be6de3102a768e3bc6db381380088455, 0x73e01f0092d84f17247ce05c14110870700d0082644f318f12d1835513233003586201a832c33050d50e86a2903a404066908303e0a047b04000000100300601800b30001003869f6ab40174062c00e73273673873a73c73e77d3be6de01f009, 0x40174077d3be6de68e3bc6db14e3ae3aa51752a07766a6260e022f48850d30e50007637f72f7fe0a003611f2c47d81ff1990a000000601f00901800b2d800e38d7f35585f81ce0a000000100301100601003862c01800e00b73273673873a73c, 0xd41517b1b406f0af14f0a829e11742789611925a0b38140e043c6643810bc00000100300601003862c01800e00b73273673873a73c73e00d03e30104001f0097f34f17247ce05c38d1411087072d80425513585532a21a830032301169f6ab, 0x73673873a73c73e77d69f6ab4013811ce05e25a0e20781651da87c0cc00000100300601800e01f0097f34f17247ce05c38d14100b1087070102d80425513585532a230001103869f6ab40174062c73273673873a73c73e77d3be6de68e3bc6db, 0x73673873a73c73e77d3be6de31030172401f0091087ce7072d804255130001168e3bc6db38d4f10bc0cc6185960e018e0640bc00000100300601800e01f0097f34f17247ce05c38d14100b1087070102d80425513585532a201103874062c732, 0x62c00e00b73273673873a73c73e77d3be6de31030101f0097f34f17247ce05c38d1411087072d80425513585532a230001168e4151b406f0af14f1177f54958966f062825a11f0ce00000100300d00601801003869f6ab40174062c00e00b732, 0x2d80425513585532a23000110cc6185966532271d739109125a03616524641d0d700000300601003874062c01800e00b73273673873a73c73e77d69f6ab7241f18000ac0781993731ae02009109100000100300d00601801003869f6ab401740, 0xd761859638f0e60648000910e220119909100000601003862c22769f6ab40172403616524641d0e600000100300d00601801003869f6ab40174062c00e00b73273673873a73c73e77d3be6de31030101f0097f34f17247ce05c38d141108707, 0xa000000300100601800b72401f0091087ce7070102d804255132300e7f34f105c38d1413585532a20111a830062033050d03862c73273673873a73c73e00d03e30104069f6ab40174077d3be6de68e3bc6db0bc48848704c5003ca68f0ce0cc, 0xce08b08b0008074dd0ce00000300601003874062c01800e00b73273673873a73c73e77d69f6ab4017ce7244f11ce1f15962c418c1650bc00000104000601800b72401f0091087ce7070102d804255130000e38d7f34f10a06690915585f71ce, 0x14100b1087070102d80425513585532a21a830032301103869f6ab40174062c73273673873a73c73e77d3be6de68e3bc6db00d30103e0a03a407766a32c22f62062650d14e30e52a5000e048848709f0760cd37f6722a73c10de0bc5582cf5ec, 0x32303862c2ec2275137e874073273673873a73c73e77d69f6ab68e40100d3021b716517b0af34d09f09f00080709f09f00030c1654152a51002cf40d1ad44143e1ac1ee42a44d26909f00000300104000601800e01f0097f34f17247ce05c38d, 0x5d90b600000300601801003868e62c00e00b73273673873a73c73e3bc6db74077d69f6ab00d3813800cc46945b0af34d3118090b61c20a000000100301100601800e01f0097f34f17247ce05c38d14100b1087070102d80425513585532a21a8, 0x18c1662fb08d08b00000100300601800b72401f0091087ce7070102d80425513583004f166966a3aa0cc0000010032ec7e800601800b72401f0091087ce7070102d804255135803862c00e73273673873a73c73e4f11412c522709f5960a0087, 0xe73273673873a73c73e77d69f6ab4f100d1f11af61833f3403b80b600000100304000601800e01f0097f34f17247ce05c38d14100b1087070102d80425513585532a21a830032301103840100d08b2ec7e87fe0b65581af0cc0bc1ce5132aa, 0x97f34f17247ce05c38d14100b1087070102d80425513585532a230001103874062c73273673873a73c73e77d69f6ab00d0b655825a03634061830109f0b600000300108b04000601800b72401f0091087ce7070102d804255130003874062c, 0x62c00e73273673873a73c73e77d69f6ab38d7f355801105c1413585532a225a03634009f62632c86a3a45170b60402ec0a07e86022c50a000000300601003862c01800e00b73273673873a73c73e00d30109f09f00000100308b00601800e01f, 0x5532a230001103874062c73273673873a73c73e77d69f6ab00d55825a03634009f62632c51786a1433a42900a00915ba60224c2a71e82c641d42f13f1b643c09100000100300601800b72401f0091087ce7070102d80425513004f108b038740, 0x97f34f17247ce05c38d14100b1087070102d80425513585532a21a830032301103862c73273673873a73c73e07732c1506262900d25bb0770000030010b608b04000601800e01f0097f34f17247ce05c38d14100b1087070102d8042551358, 0x102d80425513585532a21a830032301103874062c73273673873a73c73e77d69f6ab40100d0400b60911f11ce2c40773aa08762032c1432905ba18e1e85132ec1652a71b406f42f7dc0400000030010b60400911ce00d1af08b00601800e01f, 0x5513585532a21a830032301103869f6ab40174062c73273673873a73c73e77d3be6de68e3bc6db00d0a411d15e0cb0982c40085170fe6645580161571d01da05e42508501600000300100601800e01f0097f34f17247ce05c38d14100b108707, 0x3585532a230001103874062c73273673873a73c73e77d69f6ab68e40100d32c51786a3a40833012a708859637f6645f73480fe2c60840648964ce4dc22b07700000100304000601800e01f0097f34f17247ce05c38d14100b1087070102d8042, 0x5c38d1413585532a21a832301103868e62c73273673873a73c73e3bc6db74077d69f6ab40100d51352e18c30130224d0041b719a2a814440f0830000010030160cc04000601800e01f0097f34f17247ce05c38d14100b1087070102d8042551, 0x160cc04003874062c00e73273673873a73c73e77d69f6ab40100d08315e1682c47e81fb2a74151b71da00430202c59613d02c00000100300601800b4f17247ce07715029014322f04201f0091087070102d855130062014e0160cc04000e7f3, 0x2c48001691447e414b1b50920780c300600000100304000601800e01f0097f34f17247ce05c38d14100b1087070102d80425513585532a201102c55825a0fe02c00000300104200601800b72401f0091087ce7070102d85513004f107762014e, 0x36c57100800001f00600600000300100900d0064f17247ce01001810870714105c03800e00b73240168e62c74069f6ab7f338d2d873673873a73c73e77d3bc3be6db6de0110425513233585531a82a20400160cc02c0080cb0645131f118c, 0x2f11a18d27342181937401101601100081481b80445201600002f2d72d536e37f8090110006d90100100007306da40169f6ab3be0100000010032141a21be00968200a74c01910b0c800d00000100300704579c1be1a22148ac01a50a009, 0x1f22a02c7300103d268e62c3bc6db01f00000138b0b42c481d4b519a43b40a88515615b16e1a21be22a0101716de6db2d716302c00000300600904560455f01f0000011a21be00822a73001040168e62c74069f6ab3bc77d3be6db6de011018, 0x12610889857f36901f00000827373001040168e62c74069f6ab3bc77d3be6db6de0112c438b81d0b44b545c43b16e15b8852d71630110000011be1a200d22a01873001001f74077d0180000030012141a21be2c438b81d0b44b515619a15b43b, 0x1628781941b43f23f10a8130384aa25007c57f01800082372840a3c688503800000100601800701171273103c12c4ef01f2824f63c96a70d93eb01a7f70082732c438b81d0b44b545c43b15b8853c66042504aa57f07c02c000006001003146, 0x4e8868190163740340160000060010d900771257f4aa57a1371f83d43536895860f002c00000100600300771203c01a8af51a01f00000100600827302f01800701103c73171212c7f74ef01a01f3c96a73eb2820d94f602c18d11a7e4417421, 0x4f41123d48810951fe68f78909402c16b72b02c0005c208602c00000100600301810e14e12d18000802f00757f01101f7233c96a70127376823eb00f28267874c75062c69f27175274f75802c01680972b40a64025043b00f00000827302f37f, 0x100600303c00f21401800802f02c0456ac54e55f79b22e7210163eb80972b40a64025043b02c00000300600103c00f21401810e14e12d18002f73171204f4f01263c96a70127376823eb6a22825112d318367874c4f874069f019051271, 0x3810201e28b6f401800000100371210e14e12d27106922f11303800000100600300f21402c58003c1be01810e12d1800082736ac5e879b4f022e1086a773768228201625367874c4f82ec40162c69f6ab0193583438190c83741c730b629034, 0x40a64038118012d43b61a8b624b0b05a601800000300101a0070451e11be1a22148ac8b070731c60201800000600300100f21401800a00b0110190450c855f2d800f00000100600300f2141be01812d18003c02c5807b603473171214063222e, 0x64043b2532312ec36e81937403400000600300100721404555f1a21be1e18ac8b01087218b650a18002c00000600300100f00873000a00b01001168e62c74069f6ab0070453bc77d1e11be1a221455f8ac8b06db7351087212d808105e50a018, 0x27302f62d16e8098046f84144b545c81381a8501eb41744a2870340003eb6a70160348090160000060037a57ac01a0174f017679e01700000600300100f0187ac03c0070451a221455f02c6a73eb01680903401a5194f018003800000802f72b, 0x4ef12614610889804000000100303800f0187ac68274c0171a71c32140dd1402640170000060030180380122d33c96a70d92823eb03c00f7ac73112c00802f0170164ab03472b40a64072885588543b3c62505501330824f80170003eb3c9008, 0x29e4152731c245c8131b31eb0600c246e81901700000300600f01803c7ac03873112c0170400424f001a1261087b901e14037a27c22f11300f0000030060017ac1331808bc01a1034ef1a204200000100300603c73112c1a71c3214140133180, 0x1e11be6205390ff04200000300600118014e8b64f01261080a703800000101879b7127ac6ac00901800000300600103c02c73112c0181331800425808bc1263054ef1a201800000600302c03c4f001a1261087b901e14037a27c22f113018000]
private def sub_c_0_9 : List Nat := [0x1be1a250804200000101a12637a27c51c2372231a20690001b414f06f11701780c1565711e822c24c12e43c6f81ec46049406400000300600101800b0421331795801264ef1be5355390ff04200000300600101800b8b64f012637a58036957f, 0x73000b01040168e62c74069f6ab0dd3bc77d2646db3be2a86de50906407712d57f5833000640000064ef4f337a07700000600100f1b414f06f11701701873000b01040168e62c74069f6ab3bc77d6db3be1696de02c2a80380420647f70694ef, 0x14f06f11701780c1561be1a22140194f018017922a4f400d88106c7890830000017127ac79b0076ac00d06400000100300f06f1b40422140070647121047300106db68e62c3bc0420000030010060422140071c31a700f1b414f06f117017040, 0x74a7890ed48e07604c0de0cd37f2ec4ab23001f0000031a71c314008300073135a00704200000300600100f04200a87b0640830078af4ef1804f01401c300f0000060010030423c96a70d900f87b00a06447a73767874068274c2826a23eb1b4, 0x68274c05127101f14022f0615077cc01f00000100300600718008301873767869f6ed40168e52962c2824f83c16b73bf6b60f76ab72503c0427f714e12d68274c2710517400121836a23eb6a73c901f12c7b62891a81131bb5514f43d4881095, 0x1868274c01201f03c04212c0077b62892901a822a51c3307c30505a137e7a801f00000300100768274c05101201f03c0427f732c22f22a06153901c25824404c7a504c0006361bb1c755104c00000100303c0427f700718012d14e083018012, 0x3eb5296a73c91a21be1e103c00f73122a7f718012d1834f82713c14f46b78810951fe3bf7890c60c46b670d0f704000000100300701f04008368274c0dd26401f00000100304200703c01868274c04c01f1401792647cc1bb50701f000003001, 0x186a74f001a2532ec12252973767868e62c2824f83c16b787b68274c0197406a23eb3c903c4f488109578904204f0e700d6ac00d00009609465b45f0927fc04200000300101f21401868274c01973767869f74062c68e4010125112826a26ed, 0x48916400d00000600300101f21404004555f01868274c01973767862c68e0125112825296a71a21be1e103c00f4f84f03c101a6b72532ec12200d7c97c32490c80f37a55bf7f027112d12506e09645f00d00000600300100f01f21404004555f, 0x52e1c637f3480d145f1da16512083487c84044d01200000100300f03c01f1be1a22140183c96a75297376823eb6ed6a228267874c40174069f6ab01904004500d13318017954e50851c4f410327d3d48812ec5206897893fd3be6b16b00c04a9, 0x7b001003e30e47d47b5001510de03e00000112601a1a223625822301f00000300132c33050e01800000300100600d00a03802c73069f6ab62c68e40101000b00e00f1331141798bc01a4ef1be1a250a5196f47a30ff1e85505392ec3012a7122, 0x37a7ae27c7b901801f51c03e01200000600300100d00a02c0101e82ec0124f01261087b900b01a27c00e7ae37a7b08b603810b40050c72a1e151122f0ff50e6203698bc5802ea29b03e6540e35f75b222503e00000600d00b00a0124f037a00e, 0x4013be6de68e62c3bc6db06204c2064e145e1d104c0005f45ae22504c00062c0fd6fc7a37a77a05a279f04010200b7677627630420000ff31c3586230400000df0fc02803e00072322303800000300600d00b00a00e0380124f001a1261087b0, 0x6f47a354f50e30013751a1e82ec03e06c47a04676b04229304c00d00000600300100d00a00e01221400b0dd07712d10e1c31a72640380eb6f454f7a23007a30ff14e27113701073074077d69f6ab00f02c01a51a1e803e34062a3cf18350e0be, 0x4061451ab6e102c00000110e14e00d06473062c40101000f5f45b22c502c02c00008437f7fc02c00003e2ec7d846307887c01200000600300100f00d73000e00a00b01074002c77d0127b21a71c32140dd26407712d14e10e18327103801a0eb, 0x1212400b00a57f02c3002902935830187c41bb62201800000600100710e14e12d00d06473069f6ab40101074077d3be6de68e62c3bc6db00b00a00e00f57f7a23005837cc7c41bb05466e5de3302d86237a702c38140f2d62d710456c4597e4, 0x1074077d00f01215e03e1242ec62c00b00a00e12d14e10e1832710181be1a221402c04c31c59e0ff4436363010180000795de1c704c00000300600d06400b00a30035858002c00000600300100d06400e18314e12d18000f03e01073074077d, 0x101a73062c01000a00e66e61d3ae3015a15027a305100000f03e00d06473068e01062c3bc6db74077d0121691b40788373734067e42ec12269f6ab4013be6de1ae88b3b705602045f46b37f1061272d542d05000000100300d06473069f6ab, 0x6de68e62c3bc6db00b00a00e01a01800905050f1a225829357f3005837cc7c41bb05114405440f2d701800000f00d06473068e01062c3bc6db74077d0121694067e456c1ab6e11b403e3cf07837344d11a69f6ab4013be6de144145459054000, 0x77d3be6de00a00f03e01212401879c68e62c3bc6db16905110705405000b27c7232ec00e0a361d57f3012580615a43300610007ae27c5a50610004067e46e11fd1ab05100000100600d06473069f6ab01074077d00f01215e03e1242ec4013be, 0x300600100d06473069f6ab40101074077d3be6de00a00f03e01212401879c68e62c3bc6db16905110705472300b0611bb1c722f06257f66e1e106100000100300a00b00c00e36970629f13106200000600100d06473069f6ab401010740, 0x27c0500511070540617c331c3a451366a18336951257f1a201800000600300100d06400a00f03e01073074077d01212401879c05000b27c72172300e7ae69f6ab15e2ec62c00c06124935802c5130436337b27b02a215518330125e52a330061, 0x7e87fe00f05000d06473069f6ab40101074077d3be6de68e62c3bc6db1b47b516916a8776e105400008d72f16103b05000000300600100d06473069f6ab40101074077d3be6de68e62c3bc6db00b00a00e00f03e01212415e1690187ae72379c, 0x7b11c555807715708d62633f0760004151b41fb1692c407700000600100d06400a00b27c72172331c7c357f1e11be1a20a762050c0ff0760000017231a223622306e00000600300a72100b31c7237a97b900e7ae3a40437b16217a3061000018, 0x6400a06136906e00b27c72331c7c30761e11be62050c0ff06100000600100300d06400a06136906e07672100b31c7237a97b927c00e7ae3a47c37c40187e87fe73068e01062c3bc6db74077d69f6ab40100f0072232c52b123377f50c22f0ff, 0x7c40187e873068e01062c3bc6db74077d0438987a00452e32ea2992fa1e82c507d5ba5f414d08300000300101a86a32c50a62025807600000300112d14e0a76f462086a32c06e00000100d06400b00a31c72372106114e0a706100000300100d, 0x6400b00a31c3a406106e0766f402b01801000e7a37a97b95db77f7c30ff2b150c8127b17b41e85ba7e87fe73068e62c3bc6db74077d69f6ab40100f07714d08d66433f08400000600300100d06400b00a31c3a406106e0766f402b7b900e7a3, 0x6643023803814690880000030010187e87fe00f00d06401073074077d68e62c3bc6db40169f6ab07708d00b00a23933f2d008600000300100608336900d06400a00b31c3a406106e7c37c457f0845754e811d08400000600300108336957f00d, 0x6e01a7c37c40187e87fe73068e01062c3bc6db74077d69f6ab40100e00f0766f47a30ff7b97a902b0833693585db2b123377f50c8127b17b41e82c55ba08451155807708d0866362a70882fb50f5ae13d02b00001073074077d69f6ab62c629, 0x74077d69f6ab40100f57f0765750772342390851b742546307600000300102b1e100d06400a00b31c3a406106e7c37c40187e87fe73068e01062c3bc6db74077d69f6ab40100f11d33f4e808d07707600000600300100d06400a00b31c3a4061, 0x6e1e11be59e07600000100300d06400a0070458ac21406e00000600300106100d06400b3a400a31c00e06e02b0763692580836f47a37b904329802b00000300101a51750a08300000100600302b1e100d06400b00a31c73068e01062c3bc6db, 0x7806e408b00009a04707145c08800075e6810ff30031c7397a37a27a762308600000d06401073074077d68e62c3bc6db40169f6ab07700f15e1da2c44251b108400000d06400e00a7a30183525992fb08300000106100d06400b00a31c007, 0x10d0420007116a76b31466f476b0260f97b21a71c30421f40906815477390b87a37a77a00260006b36a77110266e408674069f6ab0fd0f777d77e7257a37a27a76e509c0881486e30916fb0ff30031c62302600008b7823f07837846df786091, 0x6d467c0f73c509426d81b83502021082004714858f3f20860006e86e73e30940000d813b7808a677e3be6d43c43c56e70880007a76f473075e09030f31c2e36975f87d12d376608600071871b73968174069f6ab0fd6a18a67253dc6a067c3cb, 0x42934857104705f5765fb1175e28960880007a77a36f475e0900b804054779f1cf7e504000071102605d13b6a26f47b80437a37a70867a008600002613b6a26f478d09904645b05d7117b255008640168e74075169f6ab8a60883be78b0d9809, 0x50d7c91797c36f97264f004200064b6776f475e7304127a91677d10b87660437b889704000071102605d13b6a204208604074069f0886ab02600072502613b6a26f409904645b05d40168e62c69f0880d980926d81b8352100204ce8201b37e4, 0x6777116817397a27231267a375e0ff7300881470a21351c608800071168173975e7307b71a70972891a85a52f80a263e7ad7ac50753d17908800004807246208600073075e64b6810406777391263007a20ff7a315f10f7b67b71a72891a80fb, 0x714610950006d20883db70a09508800069f6ab4017096d24023cb70b6d33c409500070d70c3cb0880000460267117875286a973075e09064b6816777390ff7a30400700867808a677e0881337b60b81c62f87bd0a253d69c7bb50e04000064b, 0x2ec7e869f62c68e0946e73e30d808867c3f21480474218151ba80944f8202fe23e02f62d21040a85511826d83d13837645706338a8212832755b109400004669f74068e4010700867808a677e3be6d40f73c50946e73e30d867c0883f2148047, 0x6e63f10960000d90da67c1486e63f23f10966b86cd6c16b074a68b3fd3d809707b6f26c43ec07b0003cb3cd70e09700040168e6d43c569f0f73e30d808867c0da1483f23f10966cd6c16b068b3fd3d93d807b6f20880003e83f16c1096000046, 0x34f58266c1d607b00069f6d40f740168e3c508807b03b8940fc82b81f05614984080245f8534bb0dc6b00963f133a2bb6993d53e80376c60970cd0960006b06da7114127a953d35a7315824f82f07ad06c0dd21434f48a4b46cb164097000148, 0x1d20960002927f70940006d46d33c40880007110260420400957250462ec7e869f68e4013be6d40f73c50940481b70886b707b0dc11189403b0fc05618d13a82b1497e44068403c681f80237326545f8534bb8a526642c4421ca56c3320966d2, 0x6b189403b0fc05618d13a82b1497e44068403c681f80237326545f8534bb8a526642c4421ca56c3324127a909435a3124f86d27b23786730940007117a94122ec7e868e40153d2b61c30434f834419479a0940962c75ff5fe3ad0940005d2547, 0x72504669f74062c68e40107b8a60481b70940d90da1563c981b6f426024e4dc02f84c1dd6ef37c6f84291174ce3488205765718965fb5e207b00004671102604274007b8a60481b769f8a70f768e4010400883bf6d90952ec7e80dc0d81116b7, 0x7b00071102604274062c68e40104604009507b3bc77d77e3be78004816f26009424e0400000460481b772569f62c68e4010d90da1562604dc02f3c981b84c1dd6f46ef37c6f84291174ce3488205765718965fb5e2094000711026042040095, 0x942616df0752767866655b078511f06727c00c0a17c348407500040168e69f72e2d25f609400069f6ab4017406b377d3be7250480da1561486e381b25726081937441584c1b30201aa37f85846d46e0b472c88c8082612765b02886e56b03f1, 0x8210711742757a90f95b17b21a71c37ae50e5a215504b0006b374077d77e07b7826e46a76f469f6ab72540181937442741584c29e1b30202246ef1aa82337f72f8582c489f7fe46046e80c04718b5101eb88c46d1486e37dc11980872c0913f0, 0x4e77b01775335346b76b13de3f470b6d83ca07500004071102604269f07b6e40f76e56a76b30fd7a36f46ab72562c68e4010752ec26034d2b97e880c62d3744218151ba04b18d1c81181588092c438b2d145c21044f88581d72c37623e0635f5, 0x7500079372202e02e00080c41706071102604240169f6ab30b0406e40f76e56b374077d77e7823be6a70fd7a368e62c3bc72540a81323d4b508189123f43f05749c1ab1650751486e30913f06fb6df0ff00c7867c37855303e70570000db67c, 0x17025780c30b2c10c281906062d1c841705781b80482372816b45246036e1b98851a949440c2403c643a88402e1ef7e882143e2fe1da3226b76b10750db67c1893f421d2b86d82d560155e1d502e0006e36bc0f621e0c91ff0750750005664b6, 0x8b6b03e405a00080214945f8523738383c67a93be6b058212434006c34e0966de2cc7ad8987b636948a0ea05a14055f21454f47c10e0570001486e33f104b00071102604269f6ab4017400406b377d3be68e62c3bc6a76f407b6e40f76e504b, 0x7116de6bd19435a79a1780f97b21a71c359d07500088006c43c06c00040168e3c569f6ab74077d3be62c3bc1ff1d56d566c05a34e2bb6bd3e83d76ca06c0004e44017256a877b77d3be05a3e46b605a0004e44017256a877b77d3be77e3c43f1, 0x752ec42181f2654bb2664421ca32056c6bd2d534e5d614479a6db3131957f75e836904363f05700080245f85385202340672982937383707582c2bf4bb2662684420750004066b34244642662686e14422bd56c07534e20166c6db79a075000, 0x6b004b0f76e46a70fd7a36f405a21f2bb0f93d501a7b00377ae27e0ff37a50d05a00019371104240168e69f6ab6b36a76f460c74077d6e582985202387e14980237345f8538a542c0578383c611a40672962c3bc3c56b70f76e48373be06c42f, 0x6b377d3be6b004b68e62c3bc3c56b70f76e43738528026a76f482972902307240687e11a0570563b74092241aa42445f65b46b37f11b1061274311fd1fc05a6d539266c3405475772cc2c51785ff0f97b20230006e569f6ab4017406b377d3be, 0x1ec6e47e80300f76e16e513915c7eb4376b76b105a3201486e33f06df3fd0ef2f14d402300067c5f63f421d3866115542ea05a0005ce7d605700040b7e47292d27df04b00002e02341516116d02300004002e0496e571102604269f6ab401740, 0x1a2af4f91a204b0007c83fe29a4c104b0001486e33f002e00071102604268e62c0406b33bc60c6a76f469f6ab40102e8410238368498407e27e440b7298547df04b05743d2ed02d41516124212224044c42a8944052c041a4651fb85356c048, 0x2604268e40184102369f6ab7400406b377d3be62c3bc60c7256a705616d34d4191226ef1543cf01d4b77b53b714a45e42737f72f1f043e02d80f1197fe1aa27746c4580482cf6e40f76e57eb6b10296df02e04b6c171c6fa0d02bb4bf3bb27c, 0x2369f6ab7400406b377d3be62c3bc6a76f404b12116102444d3cf8528540fc82357d37282745f44e02846646018d13812204a7e80482c44371f046a6b76b12fe6e41fb3c502956c6e56df07302e7a95471740f433f22266d6d8391028000711, 0xb50220fc57d37240882712802d46618d04b7e10482c404a44e6e46b12fe0f70296e56df07302e7a91740f42141f54f955410e0220005ce04b04b00071f4237d504b0b715846b04b0004037d546a44d0b208c45f04b00071102604268e401841, 0x34926a43c44172c6f56651c60290001c257102f42734d80c15629e8a484c4dc72544d7dd26934981685815c47202026a4412bc6f58081c61fc57602800002371102604268e62c0406b33bc60c6a76f469f6ab40184102841514942b4303cf852, 0x2046002949445601b0001c257102f42780c15684c6ef29e8a44dc05f69f6ab62c68e4010280290201aa1eb85888c46f44b46046d80811901b72c2cf4725f67ed3b12f15f401b00042715629e84c69f6ab72562c68e4016f81f046789e4ce269, 0x4274077d77e6a70fd7a368e62c3bc6f469f6ab7256e47820f76e502e0916df6fb7860ff7853e774a01b1c937c6f84294ce4601175fb34849484d42d26926a43c4410271cc3228086b12cf36f3fd2f15e601b0001c280c57102f4dc01b37f809, 0x6ab62c68e4017e87fe02872f0290200200001c280c15657102f84c6ef29e4dc05f7251c937c6f84294ce46011734881684d6655762695ad1b243c13f02e7bf62a04b0002a279f50502e0006e31481c280c15657102f84c6ef29e4dc05f6b3711, 0x37030689424d02000071102604240168e62c69f0406ab6a76b36f476b0fd6fc7a30230221c280c04715601b0727a90d40ff04b0200287ae27c00c7c33a450d7b02a21550f925e1c301b00071101a15a0f91a702800002f34d1c280c5714dc69f, 0x36902b7a206101a3a431c7c37c40187e87fe01073062c73273673873a73c73f74169f6ab40174077d3be6de68e3bc6db77e00f8411e13ae0076241e82c52d532c2b61c350c10b5e01a828977f5bb55714d07708d0830841724f907c4aa4d401b, 0x1073074077d68e62c3bc6db40169f6ab07708d02000a6f412d25802b06101a00b31c15708400950f1e82c52fb5ba0225f420638107812844c2d602300000100b00a00e2b123377f61902200000300100600d06400b00a0ff00e7a36f412d258, 0x900000112d25801a50f5ae13d02300000102000d06400b00a0ff00e7a312d25802b3007a206101a31c0187e87fe73068e01062c3bc6db74077d69f6ab40100f07708d02362a33f2fb00950f5ae1e813d5ba0090000010187e87fe00f00d064, 0x7e87fe00f05073068e01062c3bc6db36925812d0761e82c500970714105c50a1a81761be32c3307f31425545ba15300900000600100902000d06400a6f425800b02b30000e7a206131c7c40187e873062c0101e82c55ba0232fb022579554511, 0x107070200070282c502900000300100900d06400b00a02b30000e7a27c40540187e87fe00f05001073074077d62c58355133f1c754923962a6293300280000011e11be1a259e02000000300100600d06400a00e02b7a206101a00b3a431c018, 0x63650f02818352f00900001073074077d69f6ab62c00b5e362a7ca0285a904000030130246902800000d06401073062c0187e802906e2c500900b00a02b3007c47fe00f05058302833f02202200000106101a00d06400b00a31c0187e873062c, 0x7904c0ff32330002c33f24a5e16265bf7210b05a60220000010187e87fe00f05000d06401073074077d69f6ab62c00b00a00e7c47c331c06101a02b7a23000090296f47a30ff06e1e82c50221e11be1a25115ba7f05f413d38038104033f2fb, 0x74077d00a24932330002c50c24a0ff5bf13d0d502823914652a02800000300d06473068e01062c3bc6db74077d69f6ab40100b00a00f0772342390851b74254630280000030012141a21be1e10090187e87fe00f05000d06473062c01000b00a, 0x7a75ba38102b02314b0220000540187e87fe00f05000d06473068e01062c3bc6db07812819a0c310402b0000060037b904355029c7b11140290000010031e10091be00d06400b1a202212d10b5f701900e5112140540187e87fe00f050010730, 0xff7087237218bc55f36902b6203738028527a745f44d5f88538018a500e00000300100d06400b01900e5112141a21be1e100905401801073074077d69f6ab00a00f02236912d70610b5f70285527f32267a17fa02912672350a0ff06e6231e8, 0x50f0090000010030060540187e800d06473062c40101000a00f1be1a221400e0e22c52273cf07804506e55f37372144d5a32a500e00000600100300d06400b01900e5112141be1e100905400f0187e87fe0507fc00a7300222ea23377f26b558, 0x100f00d06473000b01040174069f6ab77d3be6de0187e87fe0507fc05400900e0071e82d502b56c37380285283744d07a45f46572940919387e4068531ae12415e1441ab8a542c1ef43f1ca6102a708002c61d1bb1c722f58325812d06201a, 0x1337b635814055122f7cc7c459b01800000900379a03c35a08012c2125537a513e13463379e2285360180000010030383698bc00f00000300136970655300e00000969f6ab74062c68e4010103bc77d6db3be1ff6de42f2012d556c00d000003, 0x45c8930220103bc77d6db2d601800000900103c35a79a7121827f708012c04f00f3c96a728402200000911037385244d07a72982987e11a00d03c35a79a01804f0180000010090032122d303c71235a12c79a08000e7f718200f6820bd74c018, 0x3727e87fe12146646005044d0c313818d45c2c48933931f11b627904f02272372154733f55404d2b123302200000100604f00b00a01a70759a55431c2d85577cc1bb59b02200074062c68e01807812809203e19a0fc0c33727fc7e8467831138, 0x5191be25855102c0007ca7c91c750702b00000304d2d87ca1c72e359b42231c5ff0280000093cf07837307a40644d7298378021b56104243101bc02300000900600169f6ab40174001077d3be6de68e62c3bc6db00b00a0180e203e19a8290fc, 0x72150603800000300100b02b7f700a03822f04004512d23706927c50603800000100b00a5eb73d30004500000300b00a37a17953604000000100302b12c7f702c01c5075eb37a3695065e97230380007f727c7ca3237cc28901a51a179180539, 0x104510e2b152a0450000010451e11be1a260852a5c41880450000060014e512d14e57c60818904500000102808004f1247f712c00f01a5060400000093cf07837344d72907a40619520187e01000b00a40919343a34e023028144038108, 0x6de0223cf07837380244d07a72987e4060511ff20116511a19542f56c2fe4310380504713c67fe8530561fc1aa2ec45f43e46b4241061d40403010453402486ac1d304b4e552a1be0220001261465d604b000006045126146108577601178045, 0x4f004000000902804d0bd02800000900300103c79a35a04f0807f712c50600f6820bd74c08700253659d18017928929051c03800000900379a35a03c00222f7cc7c459b00200000900600101869f6ab74062c68e40100a00b0103bc77d6db3be, 0x4ef35a50605d0a676b04500069f6ab1f12c440118c80018d7e42130ac0781b21ae04300000100600300b03c10228b72101e72379b7125d60400cf6323aa36913404304000001510228b7a74f100b7a473135a7217ae79c2f07b45a27ac2167b2, 0x6ab7256fb3ec6fa69074068e4010373bc76b81777d6c23d43d53143be67c6794a86c176004b0000140132902582361a200b0457127ac83e5d835a3aa59d5d92b604500010228b7230140132901a275e62c00b7627637676fc51a79e1805bb4f1, 0x7c83144a803f00075e62c68e0131a223600b79a73183e04b6b33c169f6916ab7256fb3ec6907404013bf3be6c26b77754b90ef0740726b94a840803f04145e03f00006d35009303f45c03f00000b73135a75e62c10228b7627637676fc69f691, 0x4579a79b7a85fd51a7317a411479e18083e7a004b1c34f603f1fa0413144a803f00000b73135a75e69f6ab7256fb6fa6914013d41fa67c3143be0f04a96c11640410000131a223600b79a73183e04b75e69f6ab7256fa03f6bb6c10dc7eb6ba, 0x3e76e96e607304503500010228b7230140132902582361a275e69f6ab7256fb69000b03713351a71279b7ac5d883e3aa35a59d32c6363540450450003633651f03c682304500007009909b07247004100010228b7230140132902361a201500b, 0x453fd3245402ec16c2966e104100000b01401329010228b72303f13351a79b2582367127ac5d83aa5bb1a283e35a59d75e62c7627637676fc69f6ab7256fb69069174068e4010373d40990350700410d87ff37f8177fe5c53c13e63246e73c4, 0x67003500075e69f6ab7256fb69162c10228b00b7627637676fc03576b6b33e668e3c101401329072303f13351a79b2582367127ac5d83aa5bb0a684b1a283e35a59d32c6ac6904010370dc7eb0730656ba6b76e745e3be3c43e78026d86e673b, 0x8212956c23455f23bf0f20f12546c129703f0c90ca6d003f0005664c803f00010228b72301401329025823675e62c00b7627637676fc69f6ab74068e40103f13351a71279b7ac5d83aa5bb03576b6b33c10416bb3bf3be6b777507409d09b072, 0x1f35fd56373101400080748f0410004dc41575e69f6ab72582883d45c07167943b0376900e401325823662c10228b00b7627637676fc6916fb3ec6fa68e4017e418d1381183c642e02107083183076b84b6b92c14674a58192fe2e62ec808063, 0x1481983f4602c130b49445244c8847e88312e63484ac0520f262f0210003c64dc41582803775e69f6ab7256900e40132582361a26916fb3ec68e40101400b2ec8154217e844f18d1182fe2e642002180855117d8310632540412d12955576c2, 0x7084b01481983f7544602c130b0214942972400414540520f283162f3480130005664b80410000374154dc72875e69f6ab72569021182883d43b1a945c0716790e40132582361a262c10228b00b7627637676fc6fb69168e4013c672d07084b, 0x44f84b2fe29580844102102100071e79202502100041584c8236f882883d45c43b07129767901400075e69f6ab72503582883d45c07167943b0376900e40132581a262c10228b00b7627637676fc6fa68e4014154dc72803f1a921183b3c672d, 0x7627637676fc69f6916ab7256fb3ec6fa68e4010138238557e40146c13bf6c26f00217e842e7dc0130008556f08518578237e483d0211cb2c12c44538561172fe45702100085585185782883d43b84c2a045c45d46684f8193b84392ec815070, 0x25669121262c4010430140212454834860f41510d301400041503a1b234d02100000175e69f6ab1f12c472569069100b03c68e40101503780018d8417e40b148321376901356c1fd12b10c5eb01400003501316e01300003575e62c10228b00b, 0xb03c01307203500000100675e69f6ab1f100b1a21907256fa4013be6c103c18c8000250130781b21ae02500000300100640118c3aa68e47f47e0a90ea5b46091ae82984902500000300100601529375e69f6ab72569000b79a03c35a080, 0x1400000100300610228b0157a21c300b21229375e62c0d46fc03c74040101303581703a0212454860f41510d302100075e69f6ab1f12c400b0152124013be7256fb6fa68e80013a8410784861b23083c66d46b636303a59403a0005ce0d603a, 0x74068e40177d8a64b902100484103549148318d2c41911b102100074077d69f6ab4014152451f208802100000100300652a00b03c10228b01570750a1821a225829083e1904e55d803235a2563aa2b61c35356325d97bb01402502147f483039, 0x40250000010030061c32581a275e74077d8a603547f47e0210f40e91fa0210000820580e863b02100000300100604050a25800b1a218283e35a63210228b03c01529003275e69f6ab7256fb52a0144e502101400075e69f6ab7256906913ec, 0x1f00130001da07887c0390000031c303508205837f2ec04e7fe03b08d03500000100675e68e4018411a262c10228b0d46fc69f6ab0f420d4af0350d803903a03500069f68e4010f73c56e703a0004e47256a877b4018177756d43be03900014f, 0x5001400007801401400083780269f6ab68e2461ae4413b724845f01400000600100375e10200b01540169f6ab28b03c04070750a1821a225829083e1905d803235a2563aa2b65356325d901402115e2c41f102503548c0130394157b501d224, 0x1de46b6023a801500000669f6ab68e4010e203e19a5547e87fe12102105061b0c38a818d1fb2c403500069f6ab03e19a0fc1321597e824d7fc0c302d0b502100069f6ab40101450f1651da12003987c19a0fc37246701500001403e7e87fe2fb, 0x7b902b00250901e00000100900302203c79a35a04f08011021201869f6ab7254010387ac6ac0280371020136916906fb28b2b132c3301343aa0e13692587066337237000327a77b700e0157f30353cf07837380207a87e16550f14b1ae3b7056, 0x6823eb6a20bd74c0070027f708765502a0550350150000350560240350007e41298234c203500003503f35a01900700700079b03503f03f00000100335a7ac0070c821403f00003c7ac04d03500000900300601a35a03c1261461084be7a901e, 0x7ac6ac0132b132c1343aa0e13692586337230327b700e7f355418c1fb50f2c415e03500000979a35a03c31c0227ca1c759b02200000900103c35a79a08004f0187f712c50600f02200000979a71200701800000100901802203c35a79a01501e, 0x3b17306f4151b53102ed3cf84901d58585a04000000934e35137f1f02fe20156c03f0000090016a20151b402a03c35a79a02208004f0357f712c50600f03500000900100300603c35a79a04f0801102127408a66a20150af41569f6ab401712, 0x437b501d37f1f02fe20156c03500000944c42a1d504300012a16189403f04006f1b404110416916a0287d86e127904100000300104153632c22f65786c14e53904100000300118004104100000100313379e17961f32c22f539041000009161, 0x26505003800000968200a0bd74c79a03871200700700000100900300a03c79a35a04f68274c0bd4155387f70380021f25575367cc1bb17921c0380000090151b402a06f16103b02d12a69f6ab7404016a28a63be03500b0101716de31c6db041, 0x12a7b501d37f1f02fe20156c04500000900672582344c42a09b1f14b00410000151b402a1730af69f6ab7254013e40070380220376903d50380000151618941731b469f6ab74062c68e4010103bc77d6db3be6de04053816916a7d86e17e87fe, 0x6ab72574062c3bc77d3be0413cf7b501d3b758537f1f080f1eb2fe45946f04c6db35a79a0220376916906fb3a70893ec6580410000097b537f0507fe01201d1f01611b40456de1b503c79a08004f16904b04c0000017f712c50600f04b000009, 0x11040102a0350383eb04101003c35a79a21202208004f0376916906fa04b0897127ac6ac0132b132c1343aa0e13696337230327b700e7f35541fb1f242a3cf35563802a0000090350383eb0151b402a06f16103b02d12212a41568e40184169f, 0x3b02d02a0070320103bc77d6db3be6de04003f04582384715442a7910431f165661c0734b04a12e100700000979a35a03c04f0800f801e72372104b4120320006ed87b0070070000010030060090151b406f16103b02d1730af41569f6ab725, 0x91b406f14f11701780c57117b4271190b344226c29e0a527b44747226a02a0000091b406f14f11701780c17b5714271190b343c41585745e6f81ed20143201500000900669f6ab72574062c68e4018410154151b406f0af12a161173894, 0x1f04ce26a43e0338081fc6f542d1d702a3490b343c1690c900a04161862808f13f1780db4760410000038a41b406f14f11701757142715c1267235380381bd2a80db0da60a0ce6e80410410005c20ae04100056649a038000009224201432035, 0x338081fc26c44742d1d702a34916900a7256b00411485762971267235195ba14e04100000900668e62c0103bc40169f6ab74077d3be6b63c56b70f74150071b406f14f11701734d80c1565714271190688a46db6de0356f846015c01517b29e, 0x5718a429e17b4156f81f046042d4ce15c1d726a43e0338081fc5767233605be03300000900600168e4014150071b406f14f11701734d80c1565714271190688a462c0103bc6db69f6ab74077d3be6de0356f846015c01517b29e1f04ce26a43e]
private def sub_c_0_10 : List Nat := [0x80c15657174001077d68e62c3bc6db1698a429e17b41569f6ab4013be6de0c900a72534d26c42711901534902a0356f81f046042d4ce15c1d726a43e4476f504103328601a4875be0db3606280330000090061b406f14f11701780c156119068, 0x37c84d26943c69f6ab00a40162c68e2356f51cc8085710606f85fb42d4604940272cf4ce3482aa13f08f74001077d3be6de0a83bc6db1690c94874767211fb04152a4902b11be5e156b07e04c00000114e0a70410000090071b406f14f117017, 0x729e41517b03337c68e62c4ce3484011b406f14f11701780c2356f50606f869f6ab74001077d3be6de0a85713bc6db16900b00a7256280db04c01a10953201f27c04151c04c0000090010060071b406f14f11701780c17b15603325741529e, 0x669f6ab40174001077d3be6de0071b406f14f1170175710330606f84605fb42d1d780c25741529e17b37c84d4ce26a62c68e2356f50a83bc6db1698a40c977e00a3e478004c12672336005c4875be6b70db15c3c152d0f46e416204c000009, 0x60010037f70545062528985e13690540000032b611453605400001a50205200000604c0071b406f14f11701780c03325741529e17b37c84d4ce15674001077d77e68e62c3bc00a12672335f36005c7806b73c10f46e46e318a04d000009, 0x5fb42d25717b15629e37c84d26943c4604940272cf69f6ab40174001077d3be6de1d78164ce3486f50a83bc6db16900b00a72511004c04d66557613f18c1d30410527ae27c05453201f51c01f00000300105452a2a82b132c3305fe02e142054, 0x1a70702004c18c27454988a25801f00059605213f04c00000600169f6ab40174001077d3be6b668e62c3bc6db00a7237212aa54772c1f66002a87f712c04f00f04100000900662c0074150331b406f14f11701780c2351cc80868e5710606f8, 0x72812d14e43b1b61d55d824b59a02000000900300169f6ab40174001077d3be6de68e62c3bc6db00741517b1b406f14f29e11716901780c5711560330a806023525737c6f86f51cc4ce84d5fb46042d8083482694941d743c0272cf01f6b6041, 0xa02072172300701f00827374001077d80002f68e62c3bc6db69f6ab4010b445c81b8557281b61ff1d588561c7e43c633f1c85472d103300000100900701f00827301102f68e62c0103bc6db74077d69f6ab40101a70702008105e00464040a, 0x6820bd74c01800265579e3aa3a45092902895bf01f00000900769f6ab74062c68e40100a0103bc77d6db01f02f00801127302072372103338b16b18d11a81b13a4b52100317e42fc80e8091eb1d44585ca4715d630b38a34061801f000009006, 0x3aa5081343307a514203100000900100300668274c0bd0180023eb79a35a03c2895bf7c351c18053601a87b02f0080160347b972b64040a43b25003100000900368274c0bd01800279a35a03c50959d79e02000000300100901f03c35a79a032, 0x3301343aa0e136970663372300402541517b1b406f29e11701780c57115618b5fb46042d70381685884e1b384d34826a26943c4416f561b13f0524e518c01300000900300179a03c35a0800071106820bd74c01800212c0207b62900311a814e, 0x410007ca1c759b04100000900680069f6ab4010040317237212c44e581d8835470330000064011658004e50310001b414f16902500000900300100601f00769f6ab11062c68e40103c35a79a08004f0311467a702204b7127ac6ac0132b132c, 0x7ae18007f0eb03100000100900614e1e169f6ab4010040318007212c44e555481d8830310000097e441719502a0000090a801502a01500000101368e62c0103bc6db74077d01f00a00b31c14600708004f04b02501102873503310e04160214e, 0x10e2b12ea77f7071ff23353525d72142904b12302a0000032c95e935804b00000900600100300774001301077d68e62c3bc6db69f6ab4013be6de04101580002f01f00a00b31c1107a71460316022d87ca1c70a365755432c3301015a14e50be, 0x2f0088002733021b62c472818d16508181b13a4b52fc7e441742152c8131eb20185081944a23f2874e703100000300900101369f6ab40174001077d3be6de68e62c3bc6db01f00a00b31c1107a714600704101502f00802a01118d1180312c4, 0x15634900a72362809e00b27c7211107ae43c2a84150c931c7a714672514857618c8965b313f04b4d65e105312d52a04b00000110e2b152a04b0005664d804100000900601369f6ab40174001077d3be6de68e62c3bc6db01f00a14600772562d, 0x85b3a380803a6b72cf2bc3c15470f918c7b21c35b304c72c11460903a00071f54104c00000900600101f0070311b414f06f11701757101368e62c0103bc6db1b56f846040180c5fb1b345317b29e1f04ce26a69f6ab74077d3be6de0b34416f5, 0x2a0310071b414f06f11701780c0130103bc6db1b56f85715fb1b345317b29e1f04ce26a69f6ab74077d3be6de0b34416f541542d43c4604940271563498162a80c977e01f00a00b31c1107a71467237ae72127c62809e04104b2863e4447780, 0x31c1107a714672502a03117b1b406f14f29e02501511701780c5711b51566f81b31f05fb4604534ce0b334926a43c4416f503a48709e67c6287a230066613f05252d18c0194e512d18657b01500000151101957901900000900600340162c68e, 0x1902f00801f72b16b7281d50070000098046f845c1d401f0004151b406f14f1170170196f88a00351190190000091b414f06f1170175715fb46042d1d701900000900600101369f6ab40174001077d3be6de00768e62c3bc6db0c901f00a00b, 0x1374002a00001362c02500001340102200001368e01500000300900700600173009064b04203c7cd35a79a67714604f6f408e55410e01300000773075e64b67703201e02200700000940168e62c74069f6ab0070130103bc77d6db3be6de015, 0x3eb5f501e7a37a75997ae00448712d14e10e0e104c00000900602203a04203100103202f7e41c82d111835a03c04f21255455610e2b123677f00459c55b3ae2813cd5b904b00003a7250420000130326ab03a00001369f032000013110031000, 0x17018d1c811837445e15b2d137682f7d481972c3320634942ec82123e27504b8001b18a604804c04d2502857b942002016a7f712c00f04b00000902203a00135a03c04f01a00448712d14e10e0e104d00000904200703102203a00135a03c04f, 0x4c3435d64a102604c0004e40677256a80663b868e0bf26340181e2627e41f008a8a170282a43b4071383c61ed83a04c00002202501500901303a02a00700300600135a03c04f08002f72b85572840a88543a00864043b16b27362d0ca2017e4, 0x3135a03c2b611412c50e7bb05200000300600864043b40a3eb0200162507b901600002a00900300102203a01302500600735a03c04f08085502f72840a8853c66a28a601e6f48001ff7e41c82d155410e2b12362ea7f700403322a8bc7ac723, 0x4d18012d14e10e06b0c947f0e10cf22e32c61f0ad8a76d63c105500000903100300600104201300735a03c04f08000864043b40a16b2730166f47a37ae7237b905200f10e2b12367f722a7ac41202803769031739859b61d255054000009003, 0x3a02200300135a03c04f08002f72b40a16b00827304b04c04805405501a00404d3bc3bf18012d14e10e06b0c947f0e10cf08822e32c0f561f6d70ad04b00000900702203a00600300102a01502535a03c04f08040a16b00827304805401a004, 0x2f72b85572840a88543a64016b00862d04d47f04c0550ad0f665a04c00001302a00901502577d0058a72033c16d605500000100901303a02200600700410e01a00864043b27302f8000b947616510115b5546f460404c000009007025015006, 0x10e0e112c51a22e2905ba8b832c33004c01b0483c16a28a66f47a780054f5547a207105d0ab2d25536241486b46b967c2d33f23bc6ac6e806a0ad0ce04b00003a02200900100300635a03c04f00414e18001a12d10e0e151a2908b832c04b080, 0x3c35a08004f04b0160547ae72301e6f47a38a67b980005200f8bc10e7f70334e54120663431010264a101600003a00302a00901300600702203203101502500104b35a03c04f08021202f72b85572840a8853c616b00827301a00418012d14e, 0x1ff7e41701c811837445e2d137681972c5560632ec8212750041e11be04f39065724b38c31c0715d600400000600102203a0070ff6f455410e2b123600427c00c50c7c300400003102a00300900101302502200700602f72b85572840a8853c6, 0x81937430b1650810347237ae7a36f489100b0100110ff27c00c77d7c47c331c50d7f65d62a261b73501100000702a00902201304202501500100603a00827302f62d72b16b64085540a72843b88501600a00b0100116f40ff3bc77d6db8001b6, 0x900303a02203100701300416e6f80818914b52240342c46f47a37ae7231657b901103c35a01e05208004f4e500f10e00400001303a02201500702a03102500480916e4144b56f800880445c1eb4710b437f04e72f02f2242c411a87d38a273, 0x7445f01600000100601e0110164e512d10e54f01100003a0130060221651da03903687c19a0fc37254746712001600000703100100300603a0130227b901e7a37ae05200f55010e3694e55751651da03912087c19a0fc372467011000001006, 0x903a01300603100102201e35a03c04f0802120040117a27230161651da03903687c19a0fc37255446777f12054a01100002200900300101502500600701335a03c04f0048414764e501b18014e10e3c10ba55409c05d0e21360786b780209d, 0x3201684103e19a8290fc3720218aa7e87fe46646044d0500c318d1382c445c1fb1f18a88a604848301463061b6313b901400001301503a0220420321651da0392c487c19a0fc3720218aa1fb4604678278a813812045c63061b6313b9016000, 0x19937380244d07a87e11a02110645f8533b74711ae4830700720498a63be1f16bb6b68170f76fc56e0d41bd2e301802600001502237344d07a87e11a05180289447542415c11b19f65b46b3c61ea1fc43102100002200901503a02a007013042, 0x8533b78a51ae42c1f30337ae05200f55010e2b12367f73698b84857ac0aa63d0210000220070060150250037b903c84148301b3c16b709d7a941251a03300001503100702200903a02a03202500601300301e7a303c8417a27230160143cf078, 0x2a279f0290521334ab50e0340366d60110003c80590360007c505b0340000070030310067b97a37ae2840526b35504ab08203300000702203a0130150310060010030090267b901e7a335a03c8413cf07837380244d07a72987e02116510645f, 0x260000010033aa3a45bf02100001302203a02a00701500903203100300635a03c04f0800048417a301e0110267b90210e203e19a8290fc3728aa7e87fe46646044d0508540c318d1382c445c4641f111c89377d8a643723e0481f34d1033014, 0x5532260267a10294a11420e25bf7c47c34e916503901100000603101300900700300135a03c04f0187f74aa7b70804ab0027b61a828929021214255359c5bf2262d37c47c30285fe50751c2370c11805514880bb0c56be029000007070046086, 0x6a73cf0783731ae44d07a05640942137f2ab02900003100102203a01307d4e90e216503902600001500900100300603102203a01335a03c0802120048410113c96a75296823eb6ed6a22820bd02074c7b67b72907b90182891a80020211347a5, 0x2c41f14a101b04a3c16b70140004642be42944b11c01400000700900100303100403c35a21208004f0116f46a76820bd02074c7b67b72900182891a80020211347a55532267a11425bf7c47c302601651302903e25301a0140110000130076f4, 0x143cf07837344d72901107a87e11a00d0103bc6db40619577d3be6de20100b40902343a02834e01600002202a01300903a00600701502501101077d3bc00a6f40048410e203e19a8290fc3727e87fe12146646005044d7fc0c30b518d138014, 0x56c00d2fe4310160503c67fe0560241fc2ec4240210267b02a22261551837ea4e552e1be0040000420310070327a35334433cd7c97c368f60617f02600002a02202500600177d2a530104f0285541247f702100002a02203a025015009013004, 0x50f00c00c00002501500900479a0103bc6db3cf07837344d7291d480205602446b01100000100603102201501303a00902a02500700401100a00b0106f40ff3bc77d6db3be6de0143cf07837380244d07a72940605187e1ff20119516511a42f, 0x7e87fe12146005044d3930c345c13800c00002501502a00902203a01300300100700479a01077d3be6de3bc6db00a00b0ff3cf07837344d07a72940687e20119516511a00d0111933c643a1ae14402334e7f702b02c01c5075eb37a7c325812d, 0x140000096de0112010110001716db0110000041b400d00000441500c00000406f00800001502502a00900479a0103bc77d6db00c02f00801f72b16b7281d500400002501502a02203a00900479a01077d3be6de3bc6db00c03e19a8290fc372, 0x80f13c46c01103c35a79a04f0147a30160376916906fa6fb17c2130896c13ec53b14c7127bb6ac5455464fe3fb01100000900700300179a35a03c0160ff02c01c01600000979a03c35a01650759b7c301c0007127ac0280160000073eb6a231f, 0x10e2b12362ea77f7f74e522a8b800e7ac3aa6365ff36736815237f05025b5477fe11f01200e00000803a01502200c00900703201304200d03100100416103b02d12289417312a1fb1fc1f22c442f42a2fe3cf7b54b701d3b756c45e1f042745f, 0x4386c7e80306e116a0141e86ac5392b11be55401400000300150702c01400000417b01200002201503204200402500903100100300701300603a0111618940af84103710200b6916906fb28b03c35a79a2120896f401e0d408004f5544a16fc, 0x40070080068410af16101100e0141bb1c70ff4a23eb0442ac4a100e00000300e01400a02001c28901400001300800701502502a03a02200400c01200d00100600e01116103b02d89412a0af6f40160103bc77d6db3be6de04504003f03e847, 0x2501303101114f11701780c15628277d6f47a33be1690c96de03c35a21201e7f708004f12c00f48722e5507a20725538172d36fc0d402b0870026245ff7a701400000901502502a03a02200479a0103bc77d6db3be0196de011000015022013, 0xf0020ff02c03d00200000100900303100700435a03c02b00212c7f701108021208702859d7a57b62895531a82267a11426027c31304880ff0446ed87b0380020000043c96a76ed87b0d903801900000800400703a02200d00900100300602a, 0x1f3e674a6c96ca3ed01d00002203a01d0886be6c56c63ef3ed6d16d02bb3fe01f0000130326d76d80f701d00003a02203201304200d00414f3be1690c90020376916906fa0e517c80b00f00000900700300103103c01135a04f0807f712c019, 0x6f501f0e56f88a621257117c3d53ed3eb5767a37a235563157e62a3cc0fa2b00230242260230005664e30240005664a00230006c56c83ec02100002a0130320420060070318a669174a6c93d53eb5767a30ff1c601f00003a02204203208801d, 0x29e1f01b384d2694ce26a4416f534903c01135a04f7a301e0ff1c657557612d36f04747e88707e02400002a01201502503a00c00902200d00600703204200800403129e01401000f01d1f220014f11701780c1561f01b384d3492694ce26a441, 0x1780c15629e1f01b384d2694ce26a4416f53496f85710243fd36f3c93eb6ed6d062f0db2ac3fe0f12b10280240005664de0280003ec6c20243c96a73d402600000903a00c01200800d00401502502203104200100700602a14f11701780c156, 0x700601114f11701780c15629e01401003c35a04f00f01d1f23bf2001b31f084d4ce26934926a4416f501f0210232bb6900266be0246b17ed6cf52967c6b80f121901e3ef47e01b01400003a00c01200d00401502502203200700800114f117, 0x320010310067a30ff6311c670657501e00000d00400700800300614f1170173c96a75293eb0200db01d2ac7b924f28744401d0008074c601d0004948167d41b406f29e8588095fb42d01b00000800d00900c03a012022025015042013032004, 0x4c901f00002500800d00403a01502200901200c0070060420010310140ca1973bf3be6dc29e2001f014f1170175716f84604948161b384d4ce26a80c5fb0b344201d7a34416f515634901135a04f2121f20ff01e1c63cd57557e70601e000007, 0x1502a00d00800c00400902203a0120320130420060310140ca14f11701780c15657129e1971f23bf3be2008a66dc6f81b31f02124605fb84d4ce49481601b0b334926a44201d01e0376916906fb0e53d53ec57601f7a23551a057901d000807, 0x2c504128601a48700200000c03a00802203200d02a00401304200614f11701780c15629e1f01b384d34901d0140ca03700b6916906fa6fb00f0e517c3ec77d8a680b4b971257607235f04100f00000901d0140ca68200a0bd01974c018018000, 0x7bf62a00f00003a00900802203104200601500700c00400d02501214f11701780c0145716f85fb0b329e1f01b384d4ce26a4416f546001b49443c02744219815634981601d0ca6f47a300f0ff1c65475762cf0478081ef1cc44742716a002010, 0xca01114f11701780c1565718a429e6f81b31f04605fb84d4ce49401b0b334926a44243c4411980276f500218c1fc8968082bc2ec00f03700b6916906fa6fb0e517c3ec28c80b01f7127ac7bb1606ac76900200000703a0317a30ff60313f02e, 0x1700001000400e01701400000f00800d11701000000e00414f00f0000020150250106db3bc00b00000e00200200000400c00800d14f11701757101400282603511900200000801200900c02202503a03201304200d00401500103101801d014, 0x1d00000a00e01a00418b01c00001900e15601a00001400e80c01900000b00935a0180000160076f401700001628b01600000a10201600000b00a01600a00000301700a02001c28900a0000020320420140070ff3c96a73eb28231674a6c43d4, 0x2800000e0048a402700002402600d00f17c00d00000a03702600000a01304269002400000b03100921200900002101101804f02300000b03c02100000e01101100000a03201369102000001e00400e01b01b00001c01d46001e00001400e571, 0x120040150250226f500400001000c01944101200001a01200c26a00c00002b00400e4ce01a00000c01a01226901000002a01002b00c00e02984d00c00001e02900e85802b00002800e01c02900801d8a302a00000e00429e02900001e00e816, 0x79f15e16063100501f0290040005c20c702900002902c02002402d02828c28e44402800001e00e49402d00001001d01944202c0000290203ec02b00000a0426fb02900002402000e0e50250000160310077a301a00001a02501502b348012000, 0x8000c0000020040140243250070000050026b400200000401402400731600500001801e01b02000b00101102300900d00a03103a00f02701503200401201c01d01a01300202102500c02b02800e59b50721c1df7ac7bb6ac48048150d52f761, 0x50900900000600701700a00321600800001700300601600701a00900c02802101801103100101e01b02001400e0050040250237b67b72907b91a87a21425535bf59c77f1df0534ac0060000040240080142b0004000005148005000021018011, 0x215aa0020000020240263e700200000c0110010056ac00100000600800700b14000500000300500e01405300300000c0030010180210110cf0030000120030013aa00300000601802101100759d01200000900b7ac00c000008006018007021, 0x300100d00600202549300100000403a0020b900200000702a00e0050250080040090040005664db00900000a0426fa00800000202203a3be00700000200f03a00915e006000006019018010007002]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 12 12 4095 63 4353 98 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 746529 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
