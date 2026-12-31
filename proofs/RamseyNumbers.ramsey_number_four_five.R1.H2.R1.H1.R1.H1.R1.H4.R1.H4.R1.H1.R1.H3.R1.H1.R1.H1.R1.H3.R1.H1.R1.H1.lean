import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(155, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 1581345) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x2e04b0001e04b0006504b0005504b, 0x6604b0005604b0003604b0004e04b, 0x1e14b0003914b0007404b0006a04b, 0x5a14b0003a14b0003614b0002e14b, 0x7814b0007414b0003c14b0006a14b, 0x23063000070630007a44b0006e44b, 0x1002718b0007c1630006406300025063, 0xc02728b1c02d18b1002d18b1005318b, 0x1406928b1401b28b1401728b0c05928b, 0x1004b38b1c06928b1c02b28b1c01728b, 0x1805938b1802d38b1805338b1802738b, 0x1405948b1405348b1402b48b1806938b, 0x45671000514710004947101406948b, 0x55671000516710004d671000496710, 0x39871000358710005d671000596710, 0x3da710005d87100051871000458710, 0x51a710004da7100049a7100045a710, 0x49c7100045c710005da7100059a710, 0x59c7100055c7100051c710004dc710, 0x4de7100049e7100045e710005dc710, 0x460710005de7100059e7100051e710, 0x5e071000520710004e0710004a0710, 0x5e671000526710005e4710005a4710, 0x51481000494810005aa71000568710, 0x516810004d68100049681000456810, 0x458810005d68100059681000556810, 0x3da81000598810004d881000498810, 0x51a810004da8100049a8100045a810, 0x45c810005da8100059a8100055a810, 0x5dc8100059c810004dc8100049c810, 0x51e810004de8100049e8100045e810, 0x460810005de8100059e8100055e810, 0x5a081000560810004e0810004a0810, 0x526810005e4810005a4810005e0810, 0x5aa81000568810005e681000566810, 0x4969100045691000454910002d4910, 0x458910005d69100059691000516910, 0x49a9100045a910003da91000518910, 0x5da9100055a9100051a910004da910, 0x55c9100051c9100049c9100045c910, 0x51e910004de9100049e9100045e910, 0x4a091000460910005de9100055e910, 0x5e0910005a091000560910004e0910, 0x5e691000526910005e4910005a4910, 0x516a1000456a10005aa91000568910, 0x5e6a10005a4a10005d6a1000556a10, 0x526b10005e4b10005aaa1000568a10, 0x45ac10005aab1000568b10005e6b10, 0x59ac100055ac100051ac100049ac10, 0x51cc100049cc100045cc10005dac10, 0x5e4c10005a4c100059cc100055cc10, 0x5aac1000568c10005e6c1000526c10, 0x55ed100051ed10004ded100045ed10, 0x526d10005a4d10005ded100059ed10, 0x460e10005aad1000568d10005e6d10, 0x5a0e1000560e10004e0e10004a0e10, 0x526e10005e4e10005a4e10005e0e10, 0x4a0f1000460f1000568e10005e6e10, 0x5a0f1000560f1000520f10004e0f10, 0x5e6f1000526f10005e4f10005a4f10, 0x527010005e5010005a5010005aaf10, 0x5ed210005ab01000569010005e7010, 0x49461800454618002d461800569310, 0x456618005946180055461800514618, 0x5d661800516618004d661800496618, 0x59861800518618004d861800458618, 0x4606180045e6180045c6180045a618, 0x56661800526618005e4618005a4618, 0x5ec618005aa61800568618005e6618, 0x5148180049481800454818002d4818, 0x496818004568180059481800554818, 0x458818005d681800516818004d6818, 0x45c8180045a818005d8818004d8818, 0x5e4818005a4818004608180045e818, 0x568818005e68180056681800526818, 0x454918002d4918005ec818005aa818, 0x456918005549180051491800494918, 0x5969180055691800516918004d6918, 0x49a9180045a91800458918005d6918, 0x59a9180055a9180051a918004da918, 0x4dc9180049c9180045c918005da918, 0x5dc9180059c9180055c9180051c918, 0x4e091800460918005de9180045e918, 0x526918005e4918005a491800560918, 0x5aa91800568918005e691800566918, 0x516a1800496a1800456a18005ec918, 0x5e6a1800566a18005a4a1800596a18, 0x526b18005e4b18005aaa1800568a18, 0x45ac18005ecb18005e6b1800566b18, 0x49cc180045cc18005dac180059ac18, 0x5aac18005e6c1800526c18004dcc18, 0x566d1800526d180045ed18005ecc18, 0x5e6e1800566e1800460e18005ecd18, 0x5e6f1800566f1800460f18005aae18, 0x569318005ed218005e7018005aaf18, 0x5145200049452000454520002d4520, 0x496520004565200059452000554520, 0x5d65200055652000516520004d6520, 0x55852000518520004d852000458520, 0x51a5200049a5200045a520005d8520, 0x5a0520004605200045e5200045c520, 0x56652000526520005e4520005a4520, 0x5ec520005aa52000568520005e6520, 0x5147200049472000454720002d4720, 0x496720004567200059472000554720, 0x5d67200059672000516720004d6720, 0x45a720005d87200051872000458720, 0x49c7200045c720005da7200055a720, 0x49e7200045e7200055c720004dc720, 0x4a0720004607200055e720004de720, 0x5e4720005a4720005e0720004e0720, 0x568720005e67200056672000526720, 0x49492000454920005ec720005aa720, 0x456920005949200055492000514920, 0x55692000516920004d692000496920, 0x4d89200045892000398920005d6920, 0x49a9200045a9200059892000518920, 0x59a9200055a9200051a920004da920, 0x4dc9200049c9200045c920005da920, 0x5dc9200059c9200055c9200051c920, 0x51e920004de9200049e9200045e920, 0x5a4920004e092000460920005de920, 0x5e69200056692000526920005e4920, 0x456a20005ec920005aa92000568920, 0x5a4a2000596a2000516a2000496a20, 0x5eca20005aaa2000568a20005e6a20, 0x5e6b2000566b2000526b20005e4b20, 0x51ac200049ac200045ac20005ecb20, 0x4dcc200049cc200045cc20005dac20, 0x566c2000526c20005e4c200059cc20, 0x49ed200045ed20005ecc2000568c20, 0x460e20005ecd20005aad2000566d20, 0x5e4f2000460f2000566e20005e4e20, 0x5ed020005ab02000566f2000526f20, 0x454628002d462800569320005ed220, 0x594628005546280051462800494628, 0x516628004d66280049662800456628, 0x45a6280049862800458628005d6628, 0x4606280045e6280059c6280045c628, 0x56662800526628005e4628005a4628, 0x5ec628005aa62800568628005e6628, 0x5148280049482800454828002d4828, 0x496828004568280059482800554828, 0x458828005d682800516828004d6828, 0x5d8828005988280055882800498828, 0x45e8280045c8280049a8280045a828, 0x5e4828005a4828004a082800460828, 0x568828005e68280056682800526828, 0x496a2800456a28005ec828005aa828, 0x568a28005a4a2800556a2800516a28, 0x5e6b2800526b28005e4b28005aaa28, 0x59ac280049ac280045ac28005ecb28, 0x4dcc280049cc280045cc28005dac28, 0x526c28005e4c28005a4c280055cc28, 0x45ed28005aac2800568c28005e6c28, 0x566d2800526d28005a4d280049ed28, 0x5a0e2800460e28005ecd28005e6d28, 0x460f28005e6e2800526e28005a4e28, 0x566f2800526f28005e4f28005a4f28, 0x5e702800567028005a5028005e6f28, 0x2d473000569328005ed228005ab028, 0x554730005147300049473000454730, 0x4d6730004967300045673000594730, 0x458730005d67300059673000516730, 0x45a730003da73000518730004d8730, 0x49c7300045c730005da7300059a730, 0x4607300059e7300049e7300045e730, 0x526730005e4730005a4730004a0730, 0x5aa73000568730005e673000566730, 0x516a3000496a3000456a30005ec730, 0x568a30005a4a3000596a3000556a30, 0x566b3000526b30005e4b30005aaa30, 0x5ecb30005aab3000568b30005e6b30, 0x59ac300051ac300049ac300045ac30, 0x4dcc300049cc300045cc30005dac30, 0x568c3000526c30005e4c30005a4c30, 0x49ed300045ed30005ecc30005aac30, 0x460e3000568d3000526d300051ed30, 0x568e30005e6e3000526e30005e4e30, 0x5a4f30004e0f3000460f30005ece30, 0x5ecf30005e6f3000526f30005e4f30, 0x5ed230005ab03000567030005e5030, 0x516a3800496a3800456a3800569330, 0x5a4a38005d6a3800596a3800556a38, 0x526b38005e4b38005aaa3800568a38, 0x45ac38005ecb38005e6b3800566b38, 0x4dcc380049cc380045cc38005dac38, 0x45ed3800568c38005e6c3800526c38, 0x526d38005ded380055ed38004ded38, 0x5aad3800568d38005e6d3800566d38, 0x4e0e38004a0e3800460e38005ecd38, 0x526e38005e4e38005a4e38005a0e38, 0x460f38005aae3800568e38005e6e38, 0x5a4f3800560f38004e0f38004a0f38, 0x568f38005e6f3800526f38005e4f38, 0x5e7038005e5038005a5038005aaf38, 0x496a4000456a4000569338005ed238, 0x568a40005a4a4000596a4000516a40, 0x566b4000526b40005e4b40005aaa40, 0x45ac40005ecb40005aab40005e6b40, 0x45cc40005dac400051ac400049ac40, 0x526c40005e4c40004dcc400049cc40, 0x49ed400045ed40005aac40005e6c40, 0x460e40005ecd4000568d400051ed40, 0x5ece40005e6e4000526e40005a4e40, 0x526f40005a4f40004e0f4000460f40, 0x5e5040005a5040005ecf40005e6f40, 0x569340005ed240005ed040005ab040, 0x556a4800516a4800496a4800456a48, 0x5e6a48005a4a48005d6a4800596a48, 0x526b48005e4b48005aaa4800568a48, 0x5ecb48005aab4800568b48005e6b48, 0x55ac480051ac480049ac480045ac48, 0x49cc480045cc48005dac480059ac48, 0x526c48005e4c48005a4c480059cc48, 0x49ed480045ed48005aac4800568c48, 0x59ed480055ed480051ed48004ded48, 0x526d48005e4d48005a4d48005ded48, 0x5aad4800568d48005e6d4800566d48, 0x560e48004e0e48004a0e4800460e48, 0x526e48005e4e48005a4e48005a0e48, 0x460f48005ece48005aae4800568e48, 0x5a0f4800560f48004e0f48004a0f48, 0x566f4800526f48005e4f48005a4f48, 0x5e5048005a5048005aaf48005e6f48, 0x5ed248005ab048005e704800527048, 0x566b50005e4b50005a4b5000569348, 0x5ed250005ecb50005aab5000568b50, 0x5a4d6000569358005ed25800569350, 0x5e6d6000566d6000526d60005e4d60, 0x5a4e60005ecd60005aad6000568d60, 0x5e6e6000566e6000526e60005e4e60, 0x5ed260005ece60005aae6000568e60, 0x526f68005e4f68005a4f6800569360, 0x5aaf6800568f68005e6f6800566f68, 0x5a507000569368005ed268005ecf68, 0x5e70700056707000527070005e5070, 0x5ed270005ed070005ab07000569070, 0x527078005e5078005a507800569370, 0x5ed078005ab078005e707800567078, 0x569380005ed28000569378005ed278, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xb4462010ac4620109c462010b946201, 0xb1882010a988201099882010bc46201, 0xbd482010ac882010ac482010b988201, 0xbc4a2010b44a2010ac4a20109c4a201, 0xb44c20109c4c2010a48a20109c8a201, 0x9ca22010b50c2010b4cc2010bc4c201, 0xb5222010b4e22010aca22010a4a2201, 0xa48830109c883010bd622010bd22201, 0x91ca3010bd083010b5083010ac88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0x9c8e3010bd0a3010b50a3010b4ca301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xa4a230109ca23010bd4e3010bd0e301, 0x920c4010bd223010b5223010aca2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb50c4010a48c40109c8c4010ba0c401, 0xac904010a49040109c904010bd0c401, 0xbd504010bd104010b5104010b4d0401, 0xa24e50109a4e5010924e5010bd62401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b4ce5010ac8e5010a48e501, 0xa49250109c925010bc525010bd4e501, 0xbd125010b5125010b4d25010ac92501, 0xaca25010a4a250109ca25010bd52501, 0xbd625010bd225010b5225010b4e2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd106010b5106010b4d06010ac90601, 0xac926010a49260109c926010bd50601, 0xbd526010bd126010b5126010b4d2601, 0xb4e26010aca26010a4a260109ca2601, 0xa25070109a50701092507010b522601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0x9c9270109c527010bd507010bd10701, 0xb5127010b4d27010ac927010a492701, 0xa4a270109ca27010bd527010bd12701, 0xbd227010b5227010b4e27010aca2701, 0xa49280109c928010bc528010bd62701, 0xbd128010b5128010b4d28010ac92801, 0xb4e28010aca280109ca28010bd52801, 0xa4a290109ca29010bd628010b522801, 0xbd229010b5229010b4e29010aca2901, 0x728831106a88311062883110bd62901, 0x6ac8311062c83110828831107a88311, 0x7b08311082c831107ac8311072c8311, 0x7b88311083483110734831108308311, 0x828a31107a8a3110728a31106a8a311, 0x7aca311072ca31106aca311062ca311, 0x734a3110830a31107b0a311082ca311, 0x7b163110835431107b8a3110834a311, 0x73563110b3163110ab1631108316311, 0xab9631107b963110ab5631108356311, 0xab9a3110b3d63110abd63110b396311, 0x728c41106a8c4110628c4110ac1a311, 0x6acc411062cc4110828c41107a8c411, 0x7b0c411082cc41107acc411072cc411, 0x7b8c4110834c4110734c4110830c411, 0x835441109b144110831441107b14411, 0xbc144110bbd44110bb9441109b54411, 0xb3164110ab164110831641107b16411, 0xb3d64110b39641107b9641107356411, 0xbb14511083145110abdc4110b416411, 0xbb5451109b545110835451107354511, 0xbbd451109bd45110bb9451107b94511, 0x831651107b165110bc1451109c14511, 0xab5651108356511073565110ab16511, 0x9bd65110b3965110ab9651107b96511, 0x8bd85110b4165110ac165110b3d6511, 0x83146110bb9a5110bbd85110abd8511, 0x7b9461109b546110835461107354611, 0xb3166110ab166110bc1461109bd4611, 0xb3566110ab566110835661107356611, 0xabd66110b3966110ab9661107b96611, 0xbbd86110b4166110ac166110b3d6611, 0x7b144190ac1a6110ab9a6110bc18611, 0x9b54419083544190735441908314419, 0xbb9441909b9441907b944190bb54419, 0x9c144190941441909bd4419093d4419, 0x93164190831641907b164190bc14419, 0x7b96419093564190835641907356419, 0x9418419093d841909416419093d6419, 0xa3dc4190941a4190a39a4190939a419, 0x7a8e5190728e51906a8e5190628e519, 0x72ce51906ace519062ce5190828e519, 0x7b0e519092ce519082ce51907ace519, 0x7b8e5190834e5190734e5190830e519, 0x8354519073545190831451907b14519, 0x831651907b165190bc1451907b94519, 0xa356519093565190835651907356519, 0x9418519093d85190a39651907b96519, 0xbc1a5190a41a5190941a5190939a519, 0x9b147190931471908314719093dc519, 0xbb5471909b547190835471907354719, 0xbc1471909c147190bb9471907b94719, 0xb3167190ab167190831671907b16719, 0xb356719093567190835671907356719, 0x93d67190b39671909b9671907b96719, 0xb4167190ac167190b3d67190abd6719, 0x7a906210729062106a9062106290621, 0x72d062106ad0621062d062108290621, 0x831062107b10621082d062107ad0621, 0x7b1462107b906210835062107350621, 0x83546210735462109b1462108314621, 0x94146210939462107b9462109b54621, 0x735662109b166210831662107b16621, 0xb3566210ab566210935662108356621, 0x939a62109416621093d662107b96621, 0x73548210831482107b148210941a621, 0x939482107b948210bb5482108354821, 0x831682107b1682109bd482109b94821, 0x93d682107b968210835682107356821, 0x729272906a92729062927290939a821, 0x6ad2729062d27290829272907a92729, 0x7b12729082d272907ad2729072d2729, 0x7b92729083527290735272908312729, 0x735472909b147290831472907b14729, 0x7b1672907b947290bb5472908354729, 0x9356729083567290735672908316729, 0xb4167290b3d67290ab9672907b96729, 0x8354929073549290831492907b14929, 0xbb9492909b9492907b949290bb54929, 0x831692907b169290bc149290bbd4929, 0xab5692908356929073569290ab16929, 0xb3969290ab9692907b969290b356929, 0xa4189290bbd89290a3d89290b416929, 0xa3dc9290bc1a9290bb9a9290939a929, 0x729283106a92831062928310bbdc929, 0x6ad2831062d28310829283107a92831, 0x7b12831082d283107ad2831072d2831, 0x7b92831083528310735283108312831, 0x8354831073548310831483107b14831, 0x939483107b948310bb5483109b54831, 0x73568310b3168310831683107b16831, 0x7b968310b3568310935683108356831, 0x7b149310bd1c8310b4168310b396831, 0x83549310735493109b1493108314931, 0xbb9493109b9493107b9493109b54931, 0x831693107b169310bc1493109414931, 0x8356931073569310ab1693109b16931, 0xab9a9310b3d893109b9693107b96931, 0x729283906a92839062928390bc1a931, 0x6ad2839062d28390829283907a92839, 0x7b12839082d283907ad2839072d2839, 0x7b92839083528390735283908312839, 0x735483909b148390831483907b14839, 0x7b948390bb5483909b5483908354839, 0xbb948390b39483909b9483909394839, 0x831683907b168390bc148390bbd4839, 0x8356839073568390b3168390ab16839, 0xb3968390939683907b968390ab56839, 0xb4168390ac168390b3d68390abd6839, 0x7b149390abdc8390bc1a8390939a839, 0x9b54939083549390735493908314939, 0xbbd49390bb9493907b949390bb54939, 0x73569390ab169390831693907b16939, 0x7b969390b3569390ab5693908356939, 0xb4169390ac169390b3d69390b396939, 0x73549410831494107b149410ab9a939, 0x7b169410bb9494107b9494108354941, 0x73569410ab169410931694108316941, 0xac9694107b969410935694108356941, 0x429020ab9a9410a39a9410bbd8941, 0x629020005a902000529020004a902, 0x5b1020004b102000431020006a902, 0x5b9020004b9020006b10200063102, 0x5c102000541020004c1020006b902, 0x4a182000421820006d90200064902, 0x6a182000621820005a18200052182, 0x5b182000531820004b18200043182, 0x541820004c1820006b18200063182, 0x42a020006d982000649820005c182, 0x62a020005aa0200052a020004aa02, 0x5c202000542020004c2020006aa02, 0x6da020006d2020006520200064a02, 0x64a820005c282000542820004c282, 0x64b020005c302000543020004c302, 0x543820004c3820006db0200065302, 0x5290a0004a90a0004290a00064b82, 0x4310a0006a90a0006290a0005a90a, 0x6310a0005b10a0005310a0004b10a, 0x5c10a0005410a0004c10a0006b10a, 0x4218a0006d90a0006510a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x5318a0004b18a0004318a0006a18a, 0x4c18a0006b18a0006318a0005b18a, 0x6518a0006498a0005c18a0005418a, 0x4aa0a00042a0a0006d98a0006d18a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x64a0a0005c20a0005420a0004c20a, 0x4c28a0006da0a0006d20a0006520a, 0x6da8a0006528a0005c28a0005428a, 0x6530a00064b0a0005c30a0005430a, 0x5c38a0005438a0004c38a0006db0a, 0x6db8a0006d38a0006538a00064b8a, 0x6ba9200063a920005ba920004ba92, 0x4c392000543120006d29200054292, 0x6539200064b920005c39200054392, 0x5c21a0005421a0006db920006d392, 0x6da1a0006d21a0006521a00064a1a, 0x6db1a0006d31a0006531a0005431a, 0x6daa20006d2a2000652a2000542a2, 0x653aa00064baa0005c3aa0004c3aa, 0xc000000040006dbaa0006d3aa, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000e4000000cc000000c4, 0x14c000001340000011c00000114, 0x1ac000001940000017c00000164, 0x33c00000334000001d4000001c4, 0x39c000003840000036c00000354, 0x3f4000003e4000003cc000003b4, 0x43c0000042c00000414000003fc, 0x56c000005640000055c00000554, 0x59c000005940000058c00000574, 0x5e4000005d4000005bc000005a4, 0x604000005fc000005f4000005ec, 0x88c000007740000062c00000624, 0x8ec000008d4000008bc000008a4, 0x9a4000009940000091400000904, 0x9e4000009cc000009c4000009b4, 0xa2c00000a1c00000a0c000009fc, 0xa6c00000a5c00000a5400000a44, 0xab400000aac00000a8400000a7c, 0xaf400000adc00000ac400000abc, 0xbb400000b3400000b2400000b0c, 0xcfc00000ce400000cdc00000cd4, 0xde400000ddc00000dd400000d0c, 0xe2400000e0c00000df400000dec, 0xe5c00000e5400000e4c00000e3c, 0xe7c00000e7400000e6c00000e64, 0xef400000e9400000e8c00000e84, 0xf1c00000f1400000f0400000efc, 0xf7c00000f6400000f4c00000f34, 0xfac00000fa400000f9c00000f8c, 0xfdc00000fd400000fcc00000fbc, 0x101400000ffc00000ff400000fec, 0x1054000010440000102c00001024, 0x107c00001074000010640000105c, 0x10a4000010940000108c00001084, 0x11240000110c000010b4000010ac, 0x1164000011540000113c00001134, 0x118c00001184000011740000116c, 0x11b4000011a40000119c00001194, 0x11e4000011cc000011c4000011bc, 0x12340000122c0000121c000011f4, 0x129c0000127c000012640000124c, 0x13440000132c000012bc000012b4, 0x138c00001384000013740000135c, 0x13cc000013c4000013ac0000139c, 0x14840000146c000014540000143c, 0x1544000014ac000014a400001494, 0x157c00001564000015540000154c, 0x15ac000015a40000159400001584, 0x15cc000015c4000015bc000015b4, 0x15fc000015f4000015e4000015dc, 0x16640000165c0000165400001604, 0x16b4000016a40000168c00001674, 0x176c00001764000016cc000016bc, 0x17b40000179c0000179400001784, 0x17fc000017ec000017dc000017cc, 0x188c0000187c0000182400001814, 0x18d4000018c4000018ac00001894, 0x198c00001984000018ec000018e4, 0x19ac000019a40000199c00001994, 0x19d4000019c4000019bc000019b4, 0x1a0c000019f4000019e4000019dc, 0x1a4400001a3400001a1c00001a14, 0x1a9c00001a7400001a6c00001a54, 0x1acc00001ab400001aac00001aa4, 0x1b1400001b0c00001afc00001ae4, 0x1b7400001b5c00001b4c00001b34, 0x1ffc00001ff400001fec00001b84, 0x231c000023140000201400002004, 0x235c0000234c0000233c00002324, 0x23940000238c0000237c00002364, 0x23e4000023d4000023c4000023ac, 0x242c0000242400002404000023f4, 0x24540000244c0000243c00002434, 0x254c000025440000253c00002534, 0x256c000025640000255c00002554, 0x264400002594000025840000257c, 0x4dd0000265c0000264c]
private def sub_c_0_0 : List Nat := [0x79039478c6e86ea0003c03c16696846603b13946796ea00067384479078c8456e86e33946e90006e86e96ea3a56e800078b78d78e78f84500078b7c87e378e78f78c00084378a78b78c78b00084378a78b78b00084378a78a0006736843a6844, 0x67d8483956736793b08480006666603b03a767384800039b3ad6648460006a96a36ea6b58463ad3ae68866467367939c8476606ea0006a96a33bb84700067767d3c03c366466667939c3a76848460006ea67767d3b76ea0006ea6886643b8673, 0x3a58340006a866938e84800038c83083284400082f39139100082f8308300006ea84884984a68884439d6666603b13ba6bb66939b6ea0003b83a36736846643a684a0008486ea67767d3b83b76736bb79039578c6e88490006ea6c86b5846677, 0x6b184c00066e67f39884b00066667979539479379178c8456e384a0003a63c16796a36c83b13ba39d6bb39b69f66e67f39884900082f83039184484866f8336d46d983466138c3bd69f0006676a582f38c83238c00066169f82f844661000834, 0x6cf6d983466138c3aa3b36b184900078a79f85000078a79e84f00084379b79c84e0006ec6eb39883467f82f83084438e83384d0006e86ed6ec3a46ec0006ea39d6663b16bb3ae84b82f83039184466f38e8336d983466138c3bd6c66d43b33aa, 0x3aa67a6b700067a6b782f84467a0006a36a93be84f0007c884e85084f84c0008496606ea3a439d6c86b53ad3ae6c784d7a07c884e85084f84a0006ea8496c784a84784c6c86b53bb39b3ae84d7c884e84f8507a084b82f83039184438e66f833, 0x84900039166f82f8448306bb69f8488336d983466138c3aa3bd6b16c63b369f0006e98493b86b53ae6c83ad6ea6e839c6b76a284d84a0008496607a584a6b73947a37a184c6ec6ee6eb3a58490006a36a96797a03b16b584c6ec6ee3a566184f, 0x6c86cf3bb3aa6d96f13b38500006796608478496ea3b83b06c86b56ba3bb84b82f83039184469f38e66f8336cf6d98343a266138c6a13bd69f0006b56bb3b184a0006e98498490008493b86c86b53ae6793b084a84c7a06608473bb39b84b69f, 0x38c83038c0003956a33a77a57a37a184c6ec6ee3a566184f3aa67a6b70008496ea67984a69f7a06b784c3a484d6a86b43b069f00084969f6b46796608476ea84b82f83039184438e66f83383466138c8503b16d93bd6c66d43b33aa6f169f000, 0x3b86b484d6f166e38c82f85038e69f0006d46d93bd8500003983a06f16f10006856613a084d00069f8496b76b56bb84a39d3b86b484d84f3b46856c40006856c482f84468500084b6ea67a69582f38e6af6c239784d00066184f38c84b000667, 0x3ad6b56940006a36a93c03b76946b584f3aa67a6e200083538b7fd39169d7f77f87fb6c400069f67368479078c8456ec6c484b6ee3a569f0006ec6e83a43956eb6e36b53a53c184d6e27013c26c40008496ea69f6c466666084a8473a76c83b1, 0x69467768868d6716a96a33c03ad6986b53b467100069468d6776c83a067166739b3b46bb6710006946e26c83b73a36bb6713983a06746940006c86b58466823983aa6616c800067d66939b3a36b56e20006a96a36e267d69884f6856943b4, 0x7e46ea0008437f17e40008437f27c10006c87ef7b70006c87f36ea0006c87e46e200078b78d7e301a6c800078a7c16c400078a7b76bb0006ec6ee3a56a90006946986a30006e86eb3a469800038c66166a6653be6940008353903916c4671390, 0x66a6653bb8460008436c87e97e900078a6c87ce7e70006c87bc7bc0008436c87c47c40008437ba7ba00078a7e77e500078a7c37c300078a6c87cb7e400078a6c87b97b900078a8437e57c20008436c87c27c10008437b87b80006ea7c87b77c1, 0x7a47a67a879400079479279200078a8436e87e37c87ef7f17f27f37f57c97cb7cc7ce7d17d27f601b7ef0006857ad6617aa7ab7ac8510007a07bd7cf7f484684784984f39c3b06a867d38f7bd0006b467738f84f0003943a66a266438f849000, 0x85179479b3a47a083b84c3a56ee6fd00084378a6e87c879b79c79e79f7a27a479b0007a97a779400083539138a39267178f00078b6e87e37c878e78f7ef79579479079179378e00078b84378a7ef7956e87c879b79c79e79f7e378e78f7a2792, 0x39069f38f6706686633a400a6a23bf79e00039069f6696a838f00a00000600a3900060006a984c6ea7c86bb7b87b97ba7bc7c97e47cc7e77bd66a8517d978e8463c369e7d178f6a86fd7d77d37d679c0006c36848358368388396616fd845790, 0x7e76ea7f47cf3ba7a40006ec6eb3a57a300082f00700669f38f3a539f6ec67668768c7c884c7c979f3977e467f7cc7e77a16666607a239a6b46ba3b07a200000a6a23ba7a20007cf7a17a87a37a67a10007aa7ab3a97ac6857ad79f00082f006, 0x3bd3ac67c7e30003ba6797957917937d600038b7907d10006b067338b38b00078a6e87ca01a6e47cb3c17cd7cf7ce7ad00039c3a268c68c00000a6a27a46ee7a37ac00082f00700669f38f79e7a266e3a400a6a27a37a47ab0007c87c97e47cc, 0x7f17f27a068184c39a6ee7ab0006ba6a83947f20006ba67d38f7f100082f00700669f38f7ab7ac7e36ee78c7a47d16c739c7e300082f00700669f38f7ab7ac7a268c6c77a47e37e300038c66182f00700669f38f7ac7ad8457d17d639c69384f, 0x7ab6906726720006703907ab39f66a6766903973b467a6900003a067869039839f67a7ab7ab0006906683b37ab00067039066138c7a269a3b33bd68769a00038c6613b43be6897a200082f7ab66e6707a26700007ab82f00700669f38f7ac7e3, 0x6c73c17ab00066566a6703b43be67885178e8463c369069e6af78f6ba6a83ad6fd69a6af0006a26c739c6e878c3b87a57ef69a79b3b06783ae6ba69a0003907d166039c69a00069e66067269000083583638d83867200067039069a672670000, 0x1b00078a6b079078c6e87f26c384501a7ca7cb7cd7ce7d03c37d47d57d86a56a26eb3c17d97027013c201a0006b079078c6e87f28453943a46b46ee6ed6e43b73a23a56f46cb6e13993be6c06a53936a50006e879b78c7907e30003b13b87ef, 0x7c47e87bc7e77e97bd79c01a01a00001a78f69e6a484601a0006af67a6653aa67866a6707ab7e37907c67be01a7927bf67201b6a18466a53c26f06f93b901a0003bb7a77a979f6616676a50003c33be6676d782f8446670007957c07c77ea01b, 0x6cb0006686a738d6680003983a06af6c00003a569f3908356b56a584d6af3966c16b13a96836c238d6830006636a138d6b10006746b182f8446af00039001a6783a06a50006a96bb6c47c86e278c84c6ea7b87c97c17c27b97e47c37e57ba7cc, 0x7cd6a87e77cf7d07a93ba7d27d47d87d57c00006a26eb3c17d97027013c27a90006e178c0176ed7a70007f87fb6ed00001781f01700078c8450196e10006ec69f8353906a33a56a96833986c06af67039e6ce66838d6cb6cf68300067a6af3b3, 0x7e47ca0007c80197cb0007a78457c77a70007c86e87ca7e47cd7e77cf7d06ec3907fd7c77d27d47d57d878f7c07a96ff3a466a6656ee3be3a538c7c70003907c86e87ca7e47cd7e77cf8463a46e37c03ba38a6697c70007c87ca7ad6e87e43a4, 0x7cb7026ed69f7c77ce0007c87ca7e76e87cf7d07d27d37d57d77ce6eb6e37d93c17017020007017023c27010007cd7c87ca7e76e87cf7d07d23a439c7ad84668838f7ce0007c87ca7e76e87cf7d07d27d37d57d77c07a96c739c7cd0007ca7cd, 0x7f678c6a98520007f378c68384568b7f60007027c86e87ca7e77cf6ec6983a43a56e37c03c139270168584d67039e68968b6ca7f138d7f568b0006a16a73bf7f500068b84068b00078f39269f3920007a77ea6e97f300084578c0177ce7ea000, 0x85900069b39066d6e83a48578588570006a86a23ba85800069b3906e17f47956ea85666d39d3a46896783c13956a26b639285700079079285600085569d39169d00084069c85500082f69b00139085400069b69c39169b00085278c6a3853000, 0x66438e85d0007bb7bc7bb0006c87bb7bb0007da7c97da00085c7b885c0006bb85c0006ec69b83539166b3a539066d6e83a40018576a28596726c339d68967885a3ad39585b6b685700068238e6b46ba3b085b0003aa39866185a0006a26a87f5, 0x69b39069d7cb6e167238e85784c85c6ea7da7b97e47ba7cc7bb7e785e6a469085885f8607906b08610006ba6b43b086000084639b67e6783c33a33b18486b085f0008483946903a66c768838e8480007f47bd3a47cf85d85e0008483ba6a2, 0x6896656c06ad39b86b6b46ad0006656893a386b0006896783aa86a00084083686900086586678c6e87a786768c86800085278c6eb8670007f678c6ee86600086385386486500039069f6c768838f8640007f684578c7ad863000854861862, 0x8700008407fe80780080680380400080480380300082f00600600082f8318310003908696728386703936af6856cc86a86c67e86e3b786f6d786c00039069466566a79c3be86f00067e67886d6cc3b73a36a886e0003a07a286d0006ad3aa86c, 0x79187479387500066666079679887400086885481f6ed8708716706856af3a966369339a8728730007cd8456a86a27d68720006af79a79a0006706856af6766873a96760007906738710008697fd83839286c84039183100683280b80480a809, 0x6db6dc3936da0006708688546af68581f6ed8708716768738743a96636933a287267600087367686885481f6ed87087167079a68167c7913b67937f287487400086885481f6ed87087167079a6b46c787368167c8753a66a86933bf873000394, 0x7aa6dc00069f7fd6dc6ed6e13907906b769e6a484a8463a73ae6893b83b184d6f185038c6b700069f3906b767884a39d7f466d6ea6b70007906b08780008738766c68770008748526613c28760008638457008740008658668673a28730006da, 0x6b43c139b6d46a83ac3bf6b96f10003b879b7a57a67a869b8353913900023b139738a6c76b43ba39b6a86f100069b83539139000100239738d38e0113970008516be6ac6d939738c8503bd3aa6c66743b33970003977aa39700085166584b3aa, 0x3b338a00069b83539139000100279b7a539767884a3b86a438a6726c76b46c23c13ac6d438a00079b7a57a67a885169b8353913900016dc6f16893aa67a6743be3976726cf6d93b33970003b879b7a569b8353913900010026f16a438a6726c7, 0x4320006c26726ce0006766b73926da6c200082f0068546766ed3927fd67400738f6b700069f6da3977fd8626ed6740008778786da69f6b738a7fd6ed39700069b83539139000138a7a084c6ec66d66b3a539d67839867a67439e6ce38d6686cf, 0x74772d7156d46d96dc04e49816e1765566f10006c817617600084316e16e00078b84378d26c2783042f05af6dc0008432f06d90006c83046d400029910b22b4334340003c570470570610022152943300070371f3c53c5000432433434283, 0x87a0003c51c81c80006f176674772d71584a26c27884b85017214b55959f2fa87900078a6c82fa2fa0006c814b14b00078a6c817217200074749952a0548500006c805405400016e17653a84b0006c827827800084326c26c00052959e14984a, 0x6c82732730003c57097047057067617627635e076400078a14276300078a12476200078a10a7610003c570470570670770876076170976276376576470900072d71526c27887a84b48a0e70d14df87b0008430d10d10006c80e70e70003c5192, 0x35f88000078b78a78d36d37865b87f00078b78a78d24833587c36d37887d5c687e00078a2292475d987d0006135db29c87c00076676074773f72d7152211004346f18791c887b5291251761498507642735b149704776500078a04704700078a, 0x78b78a84387f78d5da65b2c32ce1da6045931d321357d87e00078b78a78d87e30433024787c36d3788805c630400022b2485da88000084378a87f8805da5f035f2972f062e30400078b84378d3042f06452f000078b84378d2992c32ce612604, 0x78a78b78d36d1e637856a2c82ce60578b00078a6c878b5db2c82ce78d78d00084378d35f1e165956932b78d00078a8436c85da60532b1da6591d358159221378d00078a6c833033578b78b00078b84387f78d87e35f1e15692c32ce60478b000, 0x78a6c82c82c80006c810c10c00076056a4b708087f0006c80800800003c518387900076676074773f72d7156f18791c887b52910b1251761498507642735b14970476f100076676074773f72d71511b13478d87e0003c530478b18378d0006c8, 0x73f72d71576587e6f187923b88121021388210b48a5180797625936f10007604b65690798820003c52132130006c82132130003c521021000078a6c821021000073f71587f10c2c82ce48b0e70dc4f988100078a6c80dc0dc0006c82ce2ce000, 0x8854e14f988676500078a22988600010b11b4988850004b748b10c88400073f72d71521387e88310b1764b64990e788300072d87e21321087b7154985180e71724998830003c519387e0006c81931930003c51a31a30007600616f1765000760, 0x73f72d88688376024588522856d8870008432282280003c518e88500084318e18e0008432452450003c587b88300078a19187b0006c812612600078a07407400078a09d09d00071576011b72d23b06174773f7651a328a87b8838840e70dc, 0x7c801931371511b72d23b73f60c2852da5d488a88b00029776188652888a00078a2972970000dc7600747657c801931371511b72d23b06176627349912614b8874df88809706d34165188900084306d06d0007665c34df097888000843097097, 0x21088c1e687e88858824588f00088d88588e1931e60003c51931930001931b71e65a31930006c81b71b70003c588e88e0008431d388e0003c51ac88d0008431ac1ac0003c51e688c0006c81e61e60003c51c31c300076007474704776609d765, 0x8924977617634b52108840808934de5c209789400076072d24588558989300073f72d8838864b589200076072d71589076249789100078a2478900007607657c801931371511b72d23b06176674773f09d0470740dc88988b1c334159d1a3884, 0x4f565009789400088f7607657c801931371511b72d23b06176674713008e1c38941a389549789676324588559d58889708e0003c51af89700078a1af1af0007667154974de7630975c289600072d71588327348485017289500076676073f715, 0x76688f89108e1c83418928944974de76309706d65008e00088f7607657c801931371511b72d23b06176674773f08e8948968832738868928951a356385028512614b60e88805408e0003c51f089500076676073f72d715245228887497761763, 0x24927387e1c38968937650006c824924900049788348956389589400071572d73f74776023b11b08e28a88a7657c80192a63130617661c834188b8915d489276348988b0003c588f89200078a1da88f0007607657c801931371511b72d23b061, 0x8e76672d71576508f1c813452817285048b87e88900076676074709d04707461176500076676074773f72d23b08e28a88b76509d04788959d08e00088b71572d73f74776023b11b08e28a88a7657c80192a63130617668918941727638505d4, 0x2c887f21088c1e688859124587f00076007474704776609d72d59860c23688200076073f72d24987e22c56a8810006c822c22c0007476f11a373f28a76676071578b13488121021388210b48a5180797625936f10003c578b78b0000dc747047, 0x72d09d0470740dc87f27388722976508f4df09706d04161624700084304104100008e76074773f72d1a328a1912290003c519119100078a2291912475681910000dc76007476609d08e74773f72d8891a303428a6f18817c80192da8823415d9, 0x5d912400087f22976072d89088727308e76674773f71588285010087d36d87c8880808500006c887c87c00078a6c836d36d00076676074771512614b61388805488200022972d27388324776671508f1c813485048917287f00008e766760747, 0x72d71527389088722987f8501241d36112fa59f52a14b12400076636d5c30971421d300078a84371571f14213b1da1d348e14200022972d88308e76676074773f71510078d19110a7c80198950b315648412400078a10a12410a00078a124142, 0x76674773f7151da28a10059d2fa59f52a14b22900073f72d22888576024512424708e76674771510a5675d81a309713b59d48e8971da00012424708e76676073f7151d35c209713b49c17210a53a1001d300084313b13b00024708e766760747, 0x72d1d322c87e76024912408e7667477151008815db1a336d14b78d1da7c80195c215689588e13b5071da00024708e76676073f72d7151d32452282298501005d80971421d300076671522976336d12424774749703459f5282fa8500001d3124, 0x56d5de21013b5161da00076073f72d1d324987e22c1da24588522856e1d30001da72d7601d324912424708e76674771589603429436d7636135282fa1da00071572d73f74788a7665c259d09788e13b8974ba52722929400084329422900073f, 0x73f72d12422187908e7667606f178b08f1da00073f72d12422187908e7602458852285671d300008e76676073f72d7152471241d308f1c81346f14978917c80191727617633411da4de09706d5b765023612400076676073f72d715245885228, 0x2536f109713b29415685003408f0b37654d108e00076671509788e13b48885000012472d1da7cb2531d387908e73f2218817601917667152471303412941091235d86f10008431231230008431091090005335341722940005b75b836d247000, 0x8e7f701872d27827373f71510b76676012514976416e74788d0b388552e1242970478970d14bc1d300008e7f701876674749c09d04752e5a46d91240003c50b30b300084320b0b300076676074773f72d71508e1248792211918811d31da7cb, 0x478972fa2b54bc6172ea36d0a75e04b91cf61432412400078a3243240003c51cf1cf0006c80a70a70003c51b32ea00078a2ea2b50008430c00c00008432b520b00008e7f701872d27827373f71510b76676012514976416e06d2451241da000, 0x5e00b309d48e0410c052f49b05426200078a2621da00076608e01771513a76012073f1057f701812510b1495dc1d300008e7f701873f71510b72d76676012514976416e01774724927387e22c2781d31da56e22822920b12452e0970d10c0297, 0x10b72d76676012514976417616e7470472fa49c52f04185000012408e7f701873f71510b72d76676012514976417616e74722822952e52f2fa6f100012408e7f701873f71510b72d7667601251497641d317616e0177478838908861da88756f, 0x7f701873f71510b72d76676012514976417616e74752f04149c49d0dc8810003c51b71b700076072d6f185024588556e87f00008e7f701873f71510b72d76676012514976417616e74785052e04188d48f49c0dc85000012408e7f701873f715, 0x6f100076609d0971421420008432e82e80003c51a91a90006c829c29c0002626f112408e7f701873f71510b72d7667601251497641d317616e01774787f2101b788c1e688124525e5df52d09703d48e49b0dc6f100084325e25e00026212408e, 0x8811b71240007606f10801241d308e7f701871517616e01774772d88525e49b03d0c052d48f1b71240002621241d308e7f701876671514973f10b17601776074772d6f129c88124525e26c52d2b52901a903d2e849b0e70a74b86172ea1425a4, 0x2fa01776676071503d2620680c049d10912313b4bb88d5a236d8505df61433587f0006c833533500008e7f70187667151496f10a109d8927634908500003c51e16f100076609426200073f74729c0541b704188d2294bb1d3000747262124850, 0x76676072d7155a236d76353052e27810912387f5df12687f0007470542fa08e01771587f88116716452e49d04187f00084316416400078a1671670007470541b708e01772d48d49b1898810003c518918900073f74729c08e7f70186d40541b7, 0x1428814bb61820b2483350795dd06812049a88200076671514b0a788c09713b48f88100084335f35f00084335135100076687f09788e88187f0001d373f74729c0541b72fa7154bb10952e48f1728810001d373f74729c08e7f70186d42fa124, 0x9d3578502c320b4bc4b987a1a95a08500008432c32c300078a35735700008e01776676073f7154bb10920b48f17212614b48e09d0c66164b93201cf5dd88800084332032000078a0c60c600012408e7f701801776676073f72d71509735135f, 0x12049d56c12605400008e01774773f29003d4b988900008e7f701876073f72d22b24856f88800012408e7f701801773f7150d10c048c4b91058820003c51fe1fe0008431fe1fe00008e7f701801776676074773f72d88288806d0d10c061656d, 0xe787f00008e0171fe72d7477661e676073f7151641051201d324922c56c85000076688e74788d0547155a352f14b1d300012408e7f701801776074773f72d7152fa1b70546d429c1d387f8832738908861da8501fe0b388288888952c164105, 0x52c12329904e61748c36d0c65a24bc89788200008e7f701872d27827385076688e0b30171fe74788d12473f7152ba22629052c29904e48c0c60c049c4bc7638975a288200078a2ba2ba00073f72d22c76024912408e7f701801756c06848c4b9, 0x6852d1da2268895a22975de33076256c49e2ce07956b1d300078a6c833033000076072d08e01724073f2261897f701887a22b24856b88900085076688e08e7f70180b30171fe72d7471e688d05412476073f71524927327887f2ba226290882, 0x2c876613b1091d305408e7f701801776074772d03d0c62620680c052d6154ba1da88936d3788975a45a26d98500006c837837800005412408e7f701801776676074773f72d71588d1e61fe0b388e8508825a31d336d0a714b10912348d03d0c6, 0x412c84ba56d07448d00076071512373f1091d305408e01774772d56e2c810c85048d1a918952d48d00071576613b73f1091d305412408e7f701801774772d48d0e70dc0a748c5a32ea87a6f10412e852c4ba1da8978925a448d00071573f10c, 0x1d305476674773f72d2c88862974bb0415a35a236d88200076071548d12633076613b12373f1091d305412408e7f701801774772d21019356d6d92e888629776152d53088985000071576613b76012373f1091d374772d48d21088c1935df, 0x946f14b80940003c520220200078a2022020001d373f7154bb49d10c4bb0008501d305476074773f71506d04156e52f10c8820001d305476074771508012648f52f0418500001d376676073f71510912313b48d33008085088256d5de89248d, 0x52f10c14b5a335135f1425dd0683242405e024807949a09400048d8501d305408e7f701801776674772d7158824bb0e70dc0a74ba89720288389249c17209452f09400008e7f701801776676074773f72d6d92e852d22624088956c6155a42ce, 0x4176609488c21348d05412476073f72d71588629776149c53009d0740c62488896185a10a11cf48c48c00048d74773f72d71509488629776152e0412294bb49c0dc09400048d85005412408e7f701801776676074773f72d7150942292c320b, 0x48d09421021348c19352f09735f14217248e0470740c652e8861da88849a07904e61807900008e7f701809421321048d1d312401776074773f72d7150412296d92e848c4ba0470740dc88849d52c1721da53048c00074708e0172e87f70186d9, 0x14200008e7f701872d07927873f22c87e7602491d305412401776609706d0d10c056e61749a20b0a71894b906d00012408e7f701801776074773f72d2296d92e856e52c32018922656c0940001d305412408e7f701801776676074773f72d715, 0x12408e7f701801776074773f72d48f4ba0e72c320b4bc2ea52c18924056c0e700008e7f701872d07927873f22c87e2737602491d301776674771552e1727637625a209735f48f5a40e70dc2992ea4bc5e020214287f56e20b09700084332b, 0x73f72d10c22c52f0790001d308e7f701876073f72d71507924987e22c27809406d10912356e06d00072d07927374773f71506d29776152e06d00006d08e7f701872d07927873f22c87e2737602491d30177477150970478972b549c0e717206d, 0x76012073f10516472d0975dd24985007900071508e01706d1641671d30541247f701876674772d0a714b52f48f2730d152e49e04709700007976608e01771506d13a76012073f10516405472d87e88c52f5dd12609400071508e01706d164054, 0x790412e809461508012624949d04100074707904171508e01706d1641d376688c0a714b48f09400076608e01771506d13a76012073f1051640547f701874772d09407987a22b24827856b5dc8501a937861507900007976608e01771506d13a, 0x24907900008e7f701872d04126c01725e1247477152fa6d452c53016706d00004176033088708e7f701833572d24971512608026c01725e12474773f2b52901a903d49b1675302992ea56b05400008e01776676074772d71505406d16412013a, 0x89088706d00008e01772d04125e76071508012624905406812049b05400004176033088708e7f701833572d24971512626c01725e76674773f05406d52d13a1050795a12993785dc05400076608e01771513a7601207f701872d5a03785a1615, 0x13a73f10516706d0680547f701872d04126c8857602451247476d46d92992ea04e49e09d0470740c66164b88811a961504700008e7f701872d04126c01725e12476676074771506832412088749a04e0a152c2b55305a476306800004176072d, 0x88c0a714b48f06800006d08e7f701872d04126c01725e12476674752c2b503d07449a0a106d00008e7f701872d04126c1247667155305a476307400006d08e7f701872d04126c01725e1247477151670475302fa2b507904700076608e017715, 0x3e93e80f904100071572d73f74776076608e0177f701812404124588522825e26c05404706d0686d46d904e13b49a61703d88c14b56e52d22c03d00006805408e7f701872d04126c01725e88512476674771506d6d404e49a03d2620c0615, 0x72d4224364353df05e2833de07400024d24f44406d00028222e06840c43973b0ad0594220680000f80f92313d61993ca19728224c08641b08b24d41c43a4421eb1144553f805e0680003ee3ed0f93e53e323105400003d0410470003ea041041, 0x73508e00003d3eb08000003d3df0790000470f807400004705406800072d3cb70372f7307317334323ed3ee3e00f92823dd3eb4362830547347357367377390683d91961993c73d622f06d41624c08643e44441908b1ef4450741103f7054000, 0x3c90ad0c000005a0874570a70000ae1e914f3ca0a10003c509d72809d0000413c671572d73f74776070c70470570b70770a70809d00071572072172d73f74776076672272772372672472509700071f08e09400072e73f747766731737732736, 0xf809d0003c571572d73f74776076671671774076709409771874176a73809d72971974276b71a74376c71b74476d71c74576f71d74677171e77272a0a172b0c009700072c7747757770a70c03ca3d11960c000012817b4573113f824b195456, 0x2333d819b2511240894433e708b3403c844211012c2303f53cd3f605b0890002332511243d819b2d93e644208924e3c812a1123f53ce3f605b08900023225044312400003d3de0e70000c60f90d10000470c00c600009709d0c00003ec3ed, 0x3eb3e172e7477667387317377327367353c60000880f90af4533dc05b05c4283c60003e64490af32b00008912423347142c38942b46f2300883e62620004323eb3e608e2307383e11d30001242333d819519b41812400040f44119b22d3d8124, 0x21941d1244323c62d94502623e23ec73872e7477667377317367327352620002333c62d93e60893d819b41821941c2620880f91e844243a3dc32b2520b04302620000892333d819b41821941c41d1244323e74512621e843d44a25232b2303c6, 0x5c1533f940412e3c60002330891243d819b41821941d1d32623c62620000892333d819b41c0f93c83dc3c62302d93cb11043b4553f515305b3f63c60002a12333f53d811019b3c83cb00008a44243a2520af0b04303c60002333d819b089418, 0x2333d819b08941821941d12443208e7383c63e23e723208e0000892333d819b41821941c12443241d08e73873a73b7773cc77576647771574776776a76b76c76d76f7731e843d2521bb1d30f93c83dc26228323244a32b0af3cb41f45505b, 0x1d308e3ec0f92623dc3ea23208a3c644243a2520af0b044a4231e805a41e08e0002330891243d819b41821941d1d341c08e3ec0f93dc08a2622322833ea3c83cb11045545a3f53fa1bb05a05b3c615344a4651e80b046f3c600040540417b3c6, 0x3ce00003d3cc3cc0004323df3de2822834373cc0000470873cb0004320680740792824370800d10e708e1242623d725025119519a41a3c60004320680740792824370800d10e708e1243d725019a4172620000892333d819b12441821941d41c, 0x4573f93dd0b03de41f19b3e13d73e30891ef41c3e60000c63e33e300042b41f42e05c3e246f47224b3e300008808a45d3e20000c605b3e10003d83c91143de0000470ae3dd0000c63ce3ce00028343e0b041f05b05c45d25008844545e43a2a1, 0x9d0004320683c60743cb0800790d128224b3cc0e74373ce3e605c41f0b03e74743e82503e945b47543d3ea3e60002a53d81ee1c241c3ea0002a505c45b3e90000c60883e80000c60af3e70000680740800d10e73c63cb4320792824373ce3cc, 0x40b47108645c12945343a2a140a00004745543c0ad14f4634752a112b43a40b0000c603d0470f83ee45505d09d3d23ec4083d54091504754641280ad47140a00004109d3d23d515240900040a40b17b40800040940817c3ec00009709d3ee0f9, 0x41d0b14560864504094514773d643f1eb10e4183d943e1bc25242347700011110f44b47700045014f45143a11110f44b45000012b12947445100046f4701294500000970f80b23ee41d00003d0c60470f809d3d23ec4083d53ee43c45505d40a, 0x3d0c63ee08b09d3d643a44624e10e41f3d91bd1ef41a4bb00012b12846f48d0000470c603d3ee08b09d3d23ec4083d543b47010f1283d647440943a44624e10e41f3d91bd1ef41a48c0000c604703d0590f83d509d3d23ec17b3f84083ee40a, 0xb148c00003d0470c64770f83ee0ad41d45246208605d05e45c40a08b40a00003d0470c60f809d3d23ec4083d53ee05947708b08c45645c0ad41d05d42148c15048d47700048d11110e44648d00003d0c648d3ee08b43e4444bb10f48d000047, 0x12845743e2a53d200003d0470f83ee08608c45a48c00004703d0c60f83ee05d05e46445000003d0470c60f83ee48c14f48d08608c45045a0b105e40b40b00045647243d12b45743e2a548d00003d0470c60f83ee45208645647205e129462473, 0x4703d0c63d23d43eb0f93d33d512743d11309d0874083ec43c4571530b04734720884070000c603d3d23eb0f93d33d41132a54453ec0004073ec3d500004703d0c60f809d3ee3d53d23ec40847740a40b40915045048c45643d47308b45a, 0x47242140a24e3f53ec00005c3e205b40a00045e3ec3ec0000c603d0473d54083d23eb0f93d309d3d412743d11310d40712c4094730ae15344840700004703d0c63d54083d23eb0f93d309d3d412c12d47343d0af15311347244c08a2a5457409, 0x32b08a2a14533ec0000c603d3d53d23eb0f93d33d411310d44140b00003d0c63d23eb0f93d33d540817c3d43ec45a12c12d4734590af15305b4724213f524e3ec00003d0470c63d23eb0f93d33d540817c09d3d408712743d3ec12c4730af153, 0x4760003c57057030003c57044bb00025212e3d048d00009d08708a4164770000c603d0474073d53d23eb0f93d309d3d412d40943d0ae10d43940900003d0470c63ec3d54083d23eb0f93d309d4520ae40940b3d81c13d741811221944a41c0af]
private def sub_c_0_1 : List Nat := [0xf93d309d4073ec05a40940b3d81bb4181c145e45508a4771eb47646f3ec00009d0ae08a45305c4230c005b46546c43a0874760f80f90971533f640548d4721543d03d43c92824bb7031e81ee4324773d770611070770870a70b70c3f03fa197, 0xc63d23d43d517b3eb09d3ec4564221274070ae40905c05a4634580af08a0884743ec0003f945725240900003d0470c63d53d23d43ec4561273eb0f93d312d42240817b09d45247105a1533f946425205b4574630b04070000c603d0473d23eb, 0x3ec14e3eb0f93d315440809d45246208712740b05c05b40a45745c0b012c43a43c2a140b00004703d0c63d53d23d43ec14e4521273eb09d08745b4600880af0b047440b0000c603d3d53d23d43ec14e3eb0f93d315412d12747140700003d047, 0x3e27173d743c44824e10d4213d81c01ef71871600009d0c008808a41b7180000c603d3d54083d23eb0f93d33d411311244371700004703d0c63d23eb0f93d33d43ec1543d540809d05b40a45c43a12c45543c2a171600003d0470c63d53d23d4, 0x40b14e44810d3d81c142117c09d40a24e3f571600003d0470c64073d53d23d43ec14e3eb0f93d315440809d40b05a7160a745747108a12c46f4700af40b00003d0c60473d23eb09d0b040b05a3d53d43ec14e0f93d315440817c71645b3f5088, 0x4070871c147541c1ef05b0003d83c911340700003d0470c640b4073d53d23d43ec14e3eb0f93d315440809d12c7173d744810d3d81c146205a4660b071646f45308705b45d05b00004703d0c63d23eb0f93d33d43ec1544073d540812c7173d7, 0x7064323d33d30000473d33d53d300044f44e44d2d93d500072d3d34364353df2830f84383e522e3d300072d28222d3e03e40f83d300005b3d27033d200005b4bb3d20000c603d0473d23eb3d409d0f93d33d53ec15414e40b05b45543c471, 0x3ec00012470b40b0003ec3ec0003d53e53ec00012470a3e500005b12412400003d0477094320540f83df3eb2824383e525124b1241240000c64784790883e50003d53e63e03d50003d37083e00003e63d23d50003d33d27073d20003d23d33d3, 0x3203200001243303300007f70180b30171fe44e12633551358f12044f00012433533500005b1241261260007f70180b30171fe59012051351244d44e00005b17644d00012405b1201200003e68794380003e643543600012423b4350003ec40b, 0x42a0003c57303df00003d05405400047b0414320540f80ae3df42a28205400047b47d47b00047b47c38947b00003d72f7030000177f70180b31fe33558f32033047847920b5ec4bb0003d320b20b0003d32ba4790003d357a5792ce478000124, 0x18e00004777272000003d77071e00012471c71d0003c576d71c00005b76c71b00005b71971a00071675776877876a7797177190003c576b71700074775871600005b75947d00089788d88588389288e5a247c0007030543df89288e88d897616, 0x4403dd72245772200003d0476da3926de6dd3936e02e37223eb0f80590ad4564222524233d11e91043d97220000470c66da3926de6dd3936e009d0887210ae2b128c2af45344b0af72200009d08708a43f72100004709d1ac0003c518e1ac5a8, 0x6dd6de3936e02e31ac7227243e245343a28c7220000c63e23e200004703d0c647b0f80ae3eb4800af7240006da3926de6dd2e43936e028b28d7227233cb3dd0b04464532b13e84447220000470a77230006da28b3926dd6de3936e02e340c439, 0x3926dd6de3936e007472647e47f38972848172900004709d7283c71ec3ca3d910472800004709d1521023ca3d61ec72800047b88d7f769b8353913900026da2db18e61c72208072572645642223a7270000470ad7260000470597250006da392, 0x72e00003d75872c00003d74872b00042a8836da3926dd6de3936e088d89762b47c47b47d71a71b71d71e7207277747767290801ac7243dd48172a45308a45743e28f7270000c604709d0ae0f905c4570874767773c84024771be72a00047b6da, 0x6da3926dd6de3936e07363111ac46a7371bf3ca3d91047390003d63c710273700004705a73600046c46b31146b0000477527350003c57517340003d312475073300003d74f7320003d312474d73100005b74c7300003c574b72f00005b749, 0x3926dd6de3936e02b12ae4397213dd4577440000477217210000740806da3926dd6de3936e07233cb3dd0b04533e87414467422ae29e4113d81ef74300044944629e7420006da3926dd6de3936e02b12af44474100003d3ee7400000c605d05d, 0x4bb42a72772b72c72e47d72f73073173273373473546b73946d05d31274046a07474308074474643e08a4533e744b2af2a340d3d744c1eb7480000740807433dd0b043945329e3e808a3d84707414111ef7457460000c632b7450000740806da, 0x47d89288e72f74973047873173273373473546b73946d05d31274046a07474308074474643e08a4533e744b2af2a340d3d744c1eb74b00047920b5de74900012424024000012432432400044f7f70180b30171fe6da3926de6dd33033558f320, 0x7480002c82ce58174800044f7f70180b30171fe74859032432012042a24074b72756a4787502907270003d329029000074c74d74f52d7500003d329c74f0003d322c74d0003d305b10c74c00042a7f70180b30171fe6da3926de6dd72b72c72e, 0x28b7580001ac6da3926dd75808a7674577670001ac6da3926dd6de3936e02e628f45343e08a7670000470c609d40a75900045343a28c75800075162c2fa75200059262b88d75100033033559374b0007277f70180b37484bb56a4bb0003d3748, 0x7220003ca3d91047580006da3926dd6de3936e01ac7583e70b076708a3cb76b76d74428d44b28d0000470c609d0af0b046576d0006da3926dd6de3936e07362e645876b00045743e28f7670001ac6da3926dd7583e808a7597417673dd446460, 0x3926dd6de3936e076f15f1621393cd1994232e32e640076f0000800746da3926dd6de3936e03d11993cd16013541f2e62e440576f0006da3926dd6de3936e047b47d72971a08071b1ac72271d7243dd71e48172077477672a45308a45743e28f, 0x73373473546b73946d05d31274046a07474308074474645708a4533e744b2af2a340d3d744c1eb44f00088d4bb44f0171fe6da3926dd6de3936e059032432075228d08007473775872277388e77575200065865936d77500028d76f7730006da, 0x3e744b2a33d744c1eb7390007277f70180b344f21074b0171fe7485ed2c320b5797520003d32c32c30007f70180b30171fe3204bb58f7270001241424bb0007f70180b36da3926de6dd44f7274bb74b7523df72b72c70372e47d72f730731732, 0x77923172129e3d84421c11bb2523c84183d012d78b00044b2a33d744c1eb7790000477537530001243d378b7730001243d319119100072c47d3df70372b72e72f73073173273373473546b73946d05d31274046a07474308074474645708a453, 0x73473546b7536da3926dd6de3936e01ac3e173678b3dd0b013945341f3f93e808a19941141b23119744622e75442c3fb13678b00072c47d3df70372b72e72f7307317327337347351ac73646d46b3e146a0740d145772342308a4533e71353f5, 0xc608b08b0000747407f769b8353913900010026da34272624745642208608c23a4415d62202ac44a87f0000470860860007f769b8353913900026da44634272624744945642222023a5d685000072c47d3df70372b72e72f730731732733, 0x3df70372b72e72f73073173273373473546b44f88c88e88587e7f70180b321074b6da3926dd6de3936e073919174877378b08007472574046a05d46d1bf3d93ca29f2a213985034c87f4394470864560b244845542123208b43042c47424c850, 0x4523ee09d3eb05908c4224710b28870000c60b18820000747407f769b8353913900010026da3926de4560b245542108b43b4433432ab2475d623988100007474040c0864560b272644845542108b23044442b02a87f00012402a02a00072c47d, 0x73373473546b44f88c88e88587e7f70180b321074b6da3926dd6de3936e00807373d63c707472519174877316213574046a3d13ca05d2a046d1bc2a287f88108608c41645588288844b34b87f00088728242b42c06d888000047887887000097, 0x46a72c47d3df70372b72e72f7307317327337347357366da3926dd6de3936e07f70184404467432317733f91398890003d83de2d83f94462318880004442a33d74451c01c124e3c941a3cf12d88100085072c47d3df70372b72e72f730731732, 0x3df70372b72e72f7307317327337347351ac73646d46b3e146a0740d17536da3926dd6de3936e07f701845341f3e808a4573dd8818881c11bb3d73c82a340e43b8892ae7731393f923122e7427540273ef41c12a0270003c50270270003dd41f, 0x7f70180b30171fe2ba2104781055055041762ba0003d305b2ba7f70180b30171fe58110b50450a1672ba0003d305b7f70180b30171fe2c82ba76157a57921010b50a2ba0006da3926dd7f70187442317733f513588900004747747700072c47d, 0x88e88587e7f70180b321074b69b8353913900010026da3926de6dd85087f1ac0d13e107473646a46d0273e70b045772342308a47740d1bb3d83c941929e2a44394413d712d3193cf88944b2af1917487733422475d61810ff2ba8500003d305b, 0x6e034b34d44687f0000178851fe87f44e12624951353a88944e00005b1648890001242492490007f70180b30171fe88521087e84b51851216787f00005b16716700005b84b84b00072c47d3df70372b72e72f73073173273373473546b44f88c, 0x72c47d3df70372b72e72f73073173273373473546b6da3926dd6de3936e03123e146d08073631129f74088b4394470864560b242144823243042c25a8910007f769b8353913900026da7263424564225b865123a88b0006da3926dd6de393, 0x3d946a0801bf88b3d62a022389344744b22234d42b88b0006da3926de6dd7f769b83534c34342b5b825489300072c47d3df70372b72e72f7307317327337347356da3926dd6de3936e02b12ae22587f4237363111ac46a08089188b34c446891, 0x46a72531108046d1ac0d13e70b077945742344b08a47725c25a40d1bb3f57547552af3d83c901e7561917733fb34225524701e00005b3d301e01e00089172c47d3df70372b72e72f73073173273373473546b6da3926dd6de3936e07363111ac, 0x21074b3df72b72c70372e47d87e88588e88c72f73073173273373473546b85044e65989188b46d05d31274046a07474601e08043e45308a01e00072c47d3df70372b72e72f73073173273373473546b7536da3926dd6de3936e07f769b835018, 0x69b83572505e7744213f425a2543d15a91522dc3cd4002832e642885000004778478400003d78278200012405b7807800003c577f77f0003d377e77e0003d377d77d0003c577c77c00012405b77a77a00003d7787780007527277f70180b344f, 0x1e88d1b762c28d08007406874087e8851e647b77847d72972677a71a44e47e47f77c71b88277d71d48177e71e77f72078078278485045642208678578688b2db5a961d23a01e0003f478722240c88b0000800747406da3926dd6de3936e07f7, 0x21372775251851576285000005b16e76200005b1247627520002132105915934bb7270007f701801733033544e21021359344f00012633051612388959151320244e00012405b1231230007f769b8353913900020186da0b344f21074b727752, 0x4bb01732021388c58f1891cf1a98968980001b787e5a189600001e44f7f701801759272788c1b732489376f62c6282e88930006596553518930007f701801744f85088b59289112332051559020244f00005b17289100059251612388b000210, 0x65b35f89a00001e7f701801789932059189762b62e6d98990007f70180178982ea58f59320289900062762e2b589800001e44f7f70180178933204bb8985901cf1a989937865461476f6d46288930007f70186156556d476f6278990007f7018, 0x73273373473573672345774408a44b40d2af02700001e44f6da3926dd6de3936e07f70180170747291ac75873773989333033589976f89a32089b74b6f165465b35776f00001789a3207f701820289258f65b6f189b00001e7f7018591892658, 0x7476f06802700001e7f70180177394bb3355927271b73246282e862c7390007f701801789933032444f1a958f5902137390006286276d444f0003df02770302700076f0801ac01e44f6da3926de6dd72b72c73972e47d02772f0b03e7730731, 0x72789357d2c320b5e957a32020259101e0007392ce5f089300002701e7f701801776f2102137277483245ea47920b57c76f00002701e7f701801759256a3204bb7392ce5905e920220b57c76f0003d32ce2ce0003d32c873900002773928d080, 0x89a0003d32972970003d32292290003d322822800005b76976900003d76876800001e13477389900005b13413400076f21051612302756776f00059156812310951576f0003d305b7611090003d305b1090270000177f701801e02776f330335, 0x2712633001e76f89a7cb89b50789d7030543df13422919e10a54a5492fa89a00005b1243d310a10a0003c519e19e00002712624922889c53489d0003c517e89c00005b15689b0000273303352c35f010989976805476919122822929752e, 0x8a06118923c632132c59320c8a124626257824a26200089a02712633059320c26232106e49d0815782c42b65e926200004708108100004706e06e0002c42b65e98a10008972975688a00003d328528500054954a2fa89f0003352c30b356989e, 0x67320c1ff5712b65e832132c58f8a50001242368a40003d321c8a300001e89b89a02788e13410a2628851912495332535c35c236d8a200010a89a88e01e6ed7c769f7026737c86e87ca7e77cf0271263304327033df88d89f28519e2da610, 0x552c42b64b749d48657a09808d5a21ce5f55f43798a70000470550550003305686730271265d98a65c335209860049d2b608140c3520000470980980006730271263300a837949d06e5e82c42b657a5ff1ce8a60000470a80a800070c50f50f, 0x5b3d30fb8a200001e6ed7c769f7026737c86e87ca7e77cf89a02712633089b8a247b7680547693d288519124989d88d8a03e053452e3e52538a38a410940b5ae5682da61c8a550f3528a706e08149d35200002752e10912652f6733306215e8, 0x8a660008d0005b85f43798ad00088588388d89752e8ac0006e833005562f3927f28580f23a40806a91ac38c7240560824538ab0000470f20f200012606e08149d8aa0005a95a82fa8a900088e1302478a800005b13013000005b1241168a7000, 0x6a938c3bc3be6f732d20041708d00086b7d178c8456e86e43a41ce00012689a88502724976876988d52f3308a047b1916736e88aa8ab58c8ac08d10908d00067302712648b49d4b209808d5a208d0006733300278aa5e82b657a2c41ce8ad08d, 0x8d00002789a76876988d3308a055510969f7027c86e87ca7e77cf8a508d08d0007687693d23e03e540b70c02789a88d3308a055510969f7026e96737c86e87ca7e77cf6ec12608d51a5783922c42b67c06b45f057a6ff6a27001ce32c3a43a7, 0x8a089a88d05488e35202712601e8a228526276334132d63a8a500089f5552da76300012633062b6162da32d61c89f8a758c00005b76332d00035201e6ed7c789a02712633088519124953a2535348a28a78a87687698a088d8a92da19e08d62b, 0x792823308a005488e3c635201e6ed7c769f7026e96737c87ca7e76e87cf7d08a28a71308a65552da61c60c32132c06e8aa36d8928a149d7d45935fd7d520c3dd7d85834233920586b47a95cf1ce3a705800010932d5d48a600033008d7033df, 0x7f26b432d27452e20c00033008d7033df8a089a88d05488e3c635201e6ed7c769f7026737c86e87ca7e77cf02712605826234176332d61663a32132c8aa19e8a11ff28557805800020c1ff58f1ff00012689a08d7033df88d02752f432068074, 0x2498a424720c00012676805476988524988d74f52f08d00001e6ed89a0273307c87ca7c76e87e769f7cf7026736e908d4320687030543c60743df88e07988d8a058c8a524605824a20c05800088d88e02732132c8a11ff5785831c319e39263a, 0x89a89e7cb05873956808d88e8923525d91343415837033df88d8a02620580008851918a35b758300033073956812601e88e8925d91343415d420c7033df88d8a026235200001e63a24a3df7038851915a226200074f2da55624a00088e885191, 0x10902712601e88e3523df70388519124958c5c32535348a85cf0001343415395b825358c00088e88c88d1b73522da55664513435200054a63b13035200033005821056810902712601e76f89b50689d7033df22989f19e26200002712633001e, 0xc00d6db69b6ed7ff80180280380500300438e0030007f781a5cf00005b3d310b10b00033033589305872757d2620003300582627cb89e7270580003300582105681090272625cf76805476988519188d8a052e26200005888c330210568, 0x5fd85a3956bc00d0003906786a539d6c95fd00001700d81a69869b66d39000d0006e80176ec6a981a3a53a469b66c3906893a039d6c978f67285900d00069b83539139000167238d00300c0006db00d00c0038353907fd3916ed00200138e003, 0x39589a0003986af6bc7633958050003a06783987aa78e68969e7633a76b076300069e7a88467a63a079b6896783a77630007bd84669e7270007f46666a478f66c0006c47c37c15fd0005cf00c69b8353913906e86ec00d66b66d3a43a5859392, 0x69b3906e167867e86e6656947bd7ab79c7c67be7903be7bf7926d701b3c36d700000d5cf7cb7c97e47cc7e76bb7b87b97ba7bc6ea84c00c69b39000e66c72789a67867e81a86d00c0006da00e6c981a66c69b39067867e3b181a0008056aa7a0, 0x8353910026e179039539d6ad6d70006786b538f6ad0003201fe58f00d0005cf69b3907cb00d6bb6e284c6ea7b87c95fd7c27b97e47c47e57ba7cc7e87bc7e77e900c3926d76ad79285a6bf39b3ad6a200c00039066a69479c3be3aa67a792000, 0x5476988524988d8ac52f1095ec00d6e866d8573926d76b66b038a39d68967885a67a6af81a1ac74008072647e47f88248186e34d5d989a00047b3dd3881ac47e1441dc3c786e0000740800bd4b708105505608245881a00085769b39066d6e8, 0x1b31921e159e1e10000c604404400052f46946900088e89219147c5a22fb4684690004674694683124680001260683c607408108048b0bd89d0000b31fe00d4787497490007cb2620b374b21033033589301e81c00c69b39005812647b768, 0x446bd03403708062e07430574069e05d7a046d84c30f66d67e39d2f36890340000c60370370003c50bd0bc3ed71572d73f74776076606108f03478d2211001e176588a43489e04e4bc88f87b1af59d03400084a26c27824861235f3785c389e, 0x1ac74008005d72546d46a2e606168967808f79285a1ae62e6af3d91b12a23d60610006896782f308f0000b33b166a67e39d2e96e85521fe04e4780610003d305b10504e00046846b6b038a6b601e81c00c7cb33569b3901263300552fb48b49d, 0x8046d0d10bd3e110548a46a0810f30e866a69e5940cc3a42031bb4c83d83c938e1136be1ad0340003d73c81131130000470cc0cc0000470e80e80000470f30f30003d305b88410500046846b7cb2620b374b21001e81c00c33569b390126330, 0x3d322b0610007cb2620b374b21001e81c00c33533089a89989288e7498576d73926b66b038a89d8852490340340007cb89a8993352620b356910b74b21069b83539139000100201e81c00c1266b66b038a89d47c46846b469034061074736, 0x3d93d63c71111af00069b3903307cb3352620b374b21089288e7496e866d6d78573926b039d67838a6b603412342a47c46856906110b0585ec10919189953d7731264785132bb1665ee08148b0931ac3d108025d725092422093000723093093, 0x340003d31b31b30003c51b31b30001b32995691b30007cb2620b374b21069b83539101e81c00c33539033089989288e7496e866d66b8576d73926b66b038a39d68967885a67a6af0932012042031af0740800bd1050810824160930001ac3ca, 0x10989b5f030550f1ff3216215e829a3050001236733308aa30562130500062e2da8a96208a43ed0003308a024919103401e3351b362e2da8a96208a40930000583307cb3352620b374b56910b03412342a5ec1910611090937687698a01b3530, 0x6b46ff6a27001ce3a43a76a96ee38c6943a23063be3bc4005446f715c39968a6f417446900001e33003405476876988519124988d8a03ed6ed0937c769f7026737c86e87ca7e77cf3d23e03e540b2101268a92538a38a489c61c1238ac52f53a, 0x8a789b5f04698aa3217d41ff7d570c51a5787d839229a7a97c06b43f43a46ff7001ce25a6a96ee3a738c6943a23063be3bc4005446f715c39968a6f417415c00010969f7026e96737c86e87ca7e77cf6ec1263307855e829a62f3f439225a7c0, 0x4534b70560560000470bb0bb00001e0346ed05476876988588d0937c769f7026e96737c86e87ca7e77cf7d06ec47b77877a77c77d77e77f7807827843d23e03e540b3308a02491912101263ed30528519e2da62b5ae12325308d8ac52f534109, 0x8d8ac52f0567ff8011743936bf80238f68205600000317417400012605424952f47b6d56ca81a1ac0807260f247e47f49d3740985a217400010947b2100561ac7400807260f747f4b78820904815d986e0560000470900900000747240bb080, 0x19124988d8a005612362b2da8a961c8a405600005476876988588d0937c801e0346ed7c769f7026e968b6e46a966138c3be6e87ca7e77cf6733a76ec6ee7ad7003bc6f73996f83a86af3c26eb6948643a26c67f115c3363308a0249191210126, 0x15c5c22535348a817400013434153a24725315c00088e03405812633001e8a009388d09300009313434163a2852da5f755510909300010a6112da89f63a13009300005688e89203433001e42a65834120c65008d00003433001e768054769885, 0x12301e03412676f89b50619117489c53324500003405812633001e21005676f56757d89b12373950708d05424917489c5340560001242451740008921345d908d00005689208d1230930560000933df70388517409300088e03412601e191249, 0x8a228589f26200033005656810901e0346ed0585672621237c87ca7c76e86ec7e769f7cf7026736e968b6a96ee6e47ad66138c6eb6943a78647003be3bc3a26f73a83996af6f42450683c607406e08048e0e5245000056330568109058567, 0x2da18e61c8a426200024533005656810926288519109376876988d8a052e09300026224919124588533005656873903405812601e88e09315c36d60409300024533005656810973903405812601e7030543df88e09388d36d2626045f8341262, 0x6736e968468b6a96ee6e47ad66138c6eb6943a78647003be3bc68c3a26f721f3993d76f419b2cd3d829a0000b374b26200009312324503405801e88519124926272c47d88e5d834120c2475d38a320c00019109312324503433001e88d8a062b, 0x12320c4320687030543c60743cb3df88e08007988d8a05d80d128224b62b6163410e74372da36d3ce61c5f88a72627c86e829a7c752359769f7026736e925f68b6a97ad6eb6948647f122a27443d5b63590340007c86ec6e80800d123769f702, 0x87e88588e88c5db58c20c00074c74d15c0930000b303401e7030543df88e77389988d34105856a74c74824a89289763a0580000548997033df0b301e21035205651844d05800075210956805600001e3300580346ed056568739109245093, 0x76805476988574d88d74f62c2da5a961d8a40930000b303401e05888519109376876988d22a56a21087e1b705652f44d51889b24550a89c05800005b29424500074d88574c88d74f52f22a00005819188503401e88e77309356a20c210056093, 0xd25f00009324a5128997687690540345695794bb22620b2905ed7500930003d322622600010b12556924a00005b12412512500004e1205660930000b303401e0581230275ed73974809388e7738923415f75837033df88d89728563a058000, 0x344320687030543c60743cb3df88e08007988d0d10e50e728126212324629a56a74c74f52f26200088c1b75a329a00003426256a88c1b761726200003473974f4b563662c03a2620000348450b37906b03920588571fe0932ce2c35ed4bb, 0x7243dd47e48138746900047b08072647e1e714c3c714c00030535252f52e2fc1b72fd46a3ed00088d04246835200019188573974c74d56875230530688d04246833600004704204200074c52f52e74f2fc2fd46a30600049c49d0e00de080305, 0x5835f73ed0003413ed24736d8a35f73ed0006515b88a43ed00088e47b7261d413c47f13e1d63f033600005619188503401e33656a87e3ed20c47b76876988d1b752e8a04695a309849c4b708072607704c45620c0001ac0e54b700047b14c1ac, 0x37ff38f38d8010048022620006af7f101e6ed03426220c1230275ed7393ed0801ac4b74b50bd0bb6bf0037ff38f38d80100480220c0000341230275ed74d73919188501e0747403365d83ed47b76872676947e47f88d74f88261748136f346, 0x72c47d10a15c3520006af50f0800743ed0683ed00002712303421056a7396af7f101e6ed1ac4b72624f53524c85d850f8923415f75837033df89728563a50f00047b7687243dd76947e48174f38761750f00088e09847b4c80001ac0bd0bb6bf, 0x26d1902d14e84130c12c523250215c0000470c10c100003d4e84e800003421056a01e19122a72c47d88e15c15c00074d88574c47c15c46810a46b30630504415c0000470ee0ee00074c01e1ac06874008088519174d0f749d3524c852f30674f, 0x6e86ec6ed7e77c77cf6736e968b6a96ee6e47ad66138c6eb6943a78647003be3bc7f168c3a23c26f76c63a83996af6f46f820c21056a73974c3ed3520740ee0800d14b72624f915c4327033c60790e72663df3cb28228188d74f43752f3ce18f, 0x77c52e77d77e77f78078278478578609378704849c4900d40d674009300004704804800047b40c4165942d143e4113881ec47e09300001e15c7ce0b30341fe0932ce2c35ed4bb00d00d00001e25f7cb15c6ed69f7c715c00003401e7c87cb7ca, 0x43a4173281900002be2b95ee18f00001e15c7ce05869b39000d6e866d39d67868985a6af83539100200185738e6ec66b3a56a16d73926be0b324a0342ce2c356a5ed2101234bb05659358f5183263253238993c647b76877888519176977a88d, 0x25f00043946f2be34d43e20c00000d6e801e15c7ce0586d769b39066d85739239d6780b30935795694bb18f41143e68985a67a83539100200138e6ec66b3a56a70343dd3881e91ac74040c0802bb72558145621008c56a4454182d63d61ec21a, 0x43e4111d919047b43965a8992bb20c35034d5125813283262105f35ec56a2bf1070272b774c74d25f7424495436bd42222d25b42b10700073974c74d25f7521912ce0b32c556925f00012526d53d2c500012424826d00076f88553a1230275ec, 0x1ac3d10800591900000470ad05945642225205900007407f0804b60bd07f00000d6e801e15c7ce0586d769b39066d85739239d6780b30935795694bb18f3c688583539166b6ec68985a6af39e00200138e3a56a767a3c438a81c00c24a034, 0xb309357900d6e824a03447b4398992bb51258121047c56a25f20c20c00046b01e15c7ce0b35694bb05869b39000d6e866d39d6786896d78573926b638a81c00c03412207f1ac7403ca3d119008005d25d25c43972546d42729d1ae2e662c20c, 0x74812200000d6e801e15c7ce0586d769b39066d85739239d6780b30935795694bb18f68938a81c00c24a10707f1ac08020c19072612251289925d47e10700047b7241ac7403d908072605947f3d18821624813c71ec25d0001073c601e15c7ce, 0x77677740c2bb58121056a22a02720c25d32607f3d929d1070001ac08072647e47f38948125f1ec29d00004709d3c74161521e93ca25f00047b43e4113881d947e5d834d25d00012420c20c0005f05ec14220c00001e15c7ce0b30341e647c56a, 0x62b07d0001ac74008072608645605e2e703945e4b607d07d0005ed20c73912200001e15c7ce0b30935694bb57905869b39000d6e866d39d67868985a6af6d738a85739283539166b81c00c0343c618f10746845212247d71a71b71d71e720774, 0x2bc00007408043a4532bc3e105c58146c42a47c2b70001ac06808018f08646845672525d0000341e622a56a18f00001e15c7ce0b35694bb05869b83539139000200100d85738e6ec66b3a56a16d738a3883dd1ac07d08008645672546888d8a0, 0x88d8858ac52e58129710700001e15c7ce0b30935694bb57905869b39000d6e866d39d67868985a6af6d738a83539166b8576ec81c00c0341073253271220272b943e07d47b77334d35025d0740802b77592bc46307d0003287594444602bf742, 0x76919126d0930275ed1227487528972045301af0743dd07f0804570bd0534b609300005419176876901e15c7ce0b303422a10756a05621009300001e15c7ce0b324a0340935694bb07d5902100567485185ed89902776805476919110707d000, 0x6d78573926b638a83539166b81c00c0345ed73974c7482102041af0740800bd4b648b0d60dc4f51220000dc0dd0410dc00001e15c7ce0b35694bb05869b39000d6e866d39d67807d20168985a6af6d738a83539166b81c00c24a03447b768054, 0x89220320456a1af74c0740cc07f0804110d10bd2b94b648b4f30d60ee0dc2d65824a440d2d87523e825d42a20018f65e46874573635045707f00004771825d00001e15c7ce0938990b35694bb05869b39000d6e866d39d67807d20168985a6af, 0x45804900004707507500001e15c7ce0b324a09389907f05651807f00012202701e15c7ce09389977388e0b35694bb05869b39000d6e866d39d67807d20183539166b6ec68985a6af39e67a00200185738e3a56a76d73926b638a81c00c034210, 0x5824a69b81c39000c00d6e86d766d38a39d68967885a67a6af07d20107f2ce2c356a5ed2101234bb05659351889947b76805476988519187e88d1b752e52f29704908014c0747265db3ca47e47f13938948100d0001ac0bd4b5075048049076, 0x6f46af4ca4b707600005600d51501e1910587cb89b50689c53317422856705800019105600d5158997687690584bb5672c322822958152e29705800024a19105600d5691b32c306153057c29705800000d12302756704900003401e15c7ce0b3, 0x5821056a00d2ce07607600012456756914207600005600d01e5150580680548997cb6ed7c707669f0580007c86e87ca7e77cf7c76ec0740807026736e968b6a96ee6e47ad66138c6946eb3a70ee8647003be68c3a23c23bc6f76c63993a8262, 0x7406819117474d89c24507600000d03456a74c88b59204901e7c87cb7ca7ce6e86ed89b7e77c75077cf69f6736e968b6a96ee6e47ad66138c6946eb3a78647003be68c3a23c23bc6f76c63a82624b406e3c619117474d89c24507d000034049, 0x7cb4bb2ce56905800007604905821000d03456a74c88b73901e89b50707f7030543df08d89719e22975254907600003456a74c04900d01e88b89b50759219117474d89c24507f00004905821000d03456a74c88b59201e0767cb07d89b080507, 0x87a74f2ea69b81c52f39000c22957c8975300766e88576d766d3926b039d68967838a0931ac08072647e47f38948134d5da14a1e53ca0580000743dd08008d4b40bd09300007304645708d00020232459007600004900d03405821059256a076, 0x87e07f30607d00013488c5db07f00019e89f07d0000587cb04900d03401e56a07f74c06870305488b0743df13489b08010a50707d19e22989f07600005804900d03401e21359256a4bb73974c2ce89388b75289947b76805476919117474d07f]
private def sub_c_0_2 : List Nat := [0x3a86af6947f186404907d2293df46870304219122887e30507d00007621005604900d01e0587cb51589b5067c86ed7c769f7ce6e968b6a96617ad7006e87ca7e77cf6736e43a738c3bc3be6f73a86af6947f186403407d3df72c70347d191228, 0x7d57c56773907f05419187e89c17424500d00007621005604900d01e0587cb51589b50603407d74c07f05419122887e89c24507d0000762100560587c801e7cb6ed7c769f7ce6e968b6a96617ad7006e87ca7e77cf6736e43a738c3bc3be6f7, 0x1e00d04987e21003453a74c89151507672c47d88e88c5c307f7cb0b384b51809300007d5f834107f0003d32a607d00003488d0585270760003d328a0580003d32210490003d305b10003400001e03400d0490587cb07621005651589b506, 0x12251585089175210932d7c87cb7ce5916ed07d7c757369f6736e91c306e68b5d44884ba6a98a70bb0bd38c6946c90de0b649f09300001e00d05803488e88d64555674c89107f7cb0b344d51812200021001e00d034093174885591515752093, 0x7c87cb7ca7ce5916e86ed7e77c77cf69f6736e968b6a96ee6e47ad66138c6946eb3a78647003be68c3a23c23bc6f76c63a812222887e04953a12200069f0683c607406e08048826212200021001e00d0340930687030543c60743df88c0801b7, 0x32c24632168b1ff29a6a95776942d87f13d81940930008910b344d51818f00012209321001e00d03422887e04907653a72c74c89112647d88c88e1427cb0b384b51815c0000495c307d3415d65b88a414200009321001e00d034515850891752, 0x55588d19100012489015c00004988507612200001e00d03421009312215c4320687030543c60743df88c88e3cb0800791b72290586450d12825560e74378911263ce55561729718f7c87cb7ca7ce6e86ed07d3417e77c763b7cf69f6736e919e, 0x88e2460800795a30d12810e71b300012689174c0343df72c70347d04988514b88e53914227314200005b14b14b0003e609301e00d04903405812251689112651519189719400019189175275112317451652788d19100052888315c751123515, 0x88d5552fa89718f7c87ce7c76ec69f6736e968468b6a96ee6e47ad66138c6943a77003be7f13bc6f71b33996f81b30008910341b30583df72c70347d04988514b88e5a35392731b300012603462c1b30491745271b30004320680543c607414b, 0x6e979078c84568b6a97ad6948647f12742740002fa4bb6d462e24a00075207d0343df72c70347d04988588e32d53a2735c23418a65b78a42000000341ff3df70304988553a5392731ff0000340585565552fa1ff00001e6ed00d034891142058, 0x53927305400007d6ed0341ff7522000585562fa62b1224320680543c607488e32d0800796110d13410e78a68a724a7c87ce6e87c76736e969f68b6a96ee7ad6616946eb70084f68c3a23c26c62460765a225627453405400067327427400069f, 0x7362f33d95b128f0790000686ec3a56a789188d3df70327346846b51316907646a3e13123cd46d27f2e65b207600088d46872531108046d1ac0d10bd0ce1ad4c70760008911fe16751306800001e00d0341b305488d3df20070304988553a, 0x1e00d03409388d3df70388504927353906885738e6ec66b3a56a766d6e86d73926b039d67868985a6cb6af67a38a6a16be72c47d32d7cb27846846b81c00c0b307620107946d05d2f72f27406bd5a45b10e703748a4960d607600005b1490e7, 0x3913900010027cb0b30930342732785397520686e86ec8576d766b66d39238e6b06be38a39d68967885a6af39e07607946d7361ae3112f31af3d946a28f1b152959312507600046846b2f731246a2fe2f86f207900005469b835391390002001, 0x8576d766d3926b038a04839d68967814946d05d7400740800bd4964e10d60540004683112e646a14900088589118f5398830790000547cb01e00d03488d3df70304988507653a89118f53988307600088d3df70388501e00d04946805469b835, 0x5df13b00007602712375210932d5de09300005b13b0760003e601e00d04903409319405451689112651559288317453905400007601e05481c00c69b3907cb09300d0343df72c46870347d46b04988588e52707953a1ff27327832d0685a26e8, 0x6736e968b6a96ee6e47ad66138c6946eb3a77003be84f7f168c3a23c23bc6f76c63993a86f46af1941ae5232df2dd46d1b100046846b1ae46a30131246d1ae0004683112fd46d5252dd1ae00052a5282fc2fd46a19400007602712374c12614b, 0x74046a0740801b338c0a948b4940b60a90000a90824530a90006ec6e83a56a979e3a42dd2e200a6647f51b30003e605472c47d13b07612301e00d04903488b21087e88c8505916597c87cb7ca7ce15c3416e86ec6ed7e76517c77cf8a78a469f, 0x69f0110108353907fd3916ed67100138e0110000470350350004682e314980567839d3a06c91b30003e605402712333072c47d0765918925de73965801e00d03421044e88324913b46846b39069b07d07f3415745d389c8a75982df46d05d312, 0x12333059121044e6e888372c47d13b46846b0490a96a36a91b346d05d7401ff24648b49767a39867e6780e10a90003e605472c47d13b01e00d0490340740801ff48b4970f50de67e6af39824600007408046846b0350370111ff0006db0030bd, 0x47d0768925de7396e86588830496a90e139069b07d34157489c5b72467ce76226c53d2460003907d16e984568b2460003e605472c47d13b46846b01e00d0490341b346d05d7401ff24648b49767a39867e6780e10e10003e61b101e00d034054, 0x13b0490a924666138c6986eb6a36ee86f69b07d3415745d389c8a75b72567ce7017ad38b6e96843a73be7008647f13c23bc68c3a26f76c63993a86f46af1ae0a90003e676226c53d2560003e61b101e00d03405412333059121044e68302772c, 0x8363928383a46a26a86686b13bf1940006836e87cb7ca6ed7e77c77cf6736e968b6a96946e47ad66138c84f7f13a73be7001943bc6af6f73a81940003e61b101e00d03405412333059121044e68302772c47d0768925de7396ec6e8658883249, 0x1e00d0490341b133024959121089288344e5de6587390a952a5281947ce1b02982fb76233525658553d6d787a06134117e2470a90001243d317e17e0003c517e1ae17e00021c2365641ae0006836ec6e81948457d17906a36736b03a56a9835, 0x347ce0b37622c551853d2100612781b069b3902366e86836a366d2460e152a5282fb0e10008576d73926b62460000b305401e00d0341fe1b12360007628895121b10003e634117e2471b00003d38861940003e605472c47d13b076468027123, 0x2712301e00d04928a15c5c20e12747cb2812360e10003e605472c47d0930a988507602712300d01e5de6581940e12747cb28123628a0008576d73926b02810003e607d3415d35b78a42740003e605472c47d0930a988513b07646801e00d049, 0x3e674c74d74f52a0a90003e605402712301e00d04972c47d0760930a98850e136d2367cb07f6595c324907f0003e607d07f34174d5d35b88a407f00072c47d0e18920540930a901e00d0340b37625182360003e605472c47d0930a9885076, 0x68c3a26f76c63996f846927459a34634448128a0001b787e59f2740003d305b88a2360003e60e105412324987e5921910003e601e00d07f05805412304988588d0e15af62c2490e10003e601e00d07f0580541230490341b72fa19162b3300e1, 0x3c268c3a24816c63442b70003306d433562e29a0003e61910e101e00d04907f0340582360540272108501b77c87cb7ca7ce52a6e86ec6836ed07d7e713b7c75737cf6736e989c19e68b6a96ee6e47ad66138c6eb6a33a73be7008647f13c23bc, 0x47e7261df1473c900d0006837c76e968b6a96617ad7006e87ca7e77cf6736e43a738c3be3bc6f73a86af6eb6ee6a386468c47b2b761186e4814803891c688247e3d73c87261df4072bc0006836e87c76e968b6a96ee7ad6616eb6a3700864346, 0x1e0003e601e00d03404905412302707f0580a90e119128a59233012644e59152a6e868389788352809347b29a7cb7ca7ce6ed07d7e77c75747cf6736e989c19e68b6a96e47ad66138c6a33a73be7008643bc6f73a86af2bc59886e481480389, 0x2fd0008437ae2fc0002df0bd2f80001ac2df00022902704919e2bc5222dd0003e689c2bc00022902704974f22828a00019174c52f2280003e674d19100010907f0e100022902704905429752e07f0003e61940540003e622804900043643800d, 0x7a07b48587b67b532c0007f769b3906da3923273a06896783ad39b6a232c0000177f70187c97e47cc7e76bb7b87b97ba7bc69b3906da3926ea84c86f66579c66a7bd67a86a7ab32700078a6c87b33210006c87b230600078a7b13050008437b0, 0x12674c14b5db3130001243133060003e68a43050007f70180172fc2fd30530632169b3906da39286032c6856af86a3b166a67e39d3ae39b7b67b48587b52fd0006da3928607f70180172fc2fd30530632169b39084c32c6947a267e3ae39b, 0x36d15c0003e627315c1945c35e33418a45b815c0003e615c3df00035081f0341221422005345393521420003e612212200010a31332132c3505335343523c60003e62733520003e688535000050650721032c0000273213210001230765d8321, 0x53350644e4690003e688344e00004942a10989157350721043700004917432c50612674c21056e42a0003e617417400081f00d8951c83c607d43835088e14212302715c5c236d5c36592733ed0003e624927300081f00d1c84383df15c658, 0x3058a74b74e800081f6ed30600d3ed4388951c83c603407d43709315c49f2567ce7c78714b70000543df44e17435004956d49f00007602712381f00d1c843815c5c236d5c365927315c0004374694370004698915345074904690003e687e490, 0x7d43712302756257700081f01e8951c84f350f54356756856a00053953a8915680000935440765c256736d5670005395c376256653d5670003e627856600049f25654400044e3df05456354300017435004956250f0002734901915654f3000, 0x58c5de0b336d58f5c31b000049f35244e1c813451884b58f00002712344e3df05456d58c00081f5784360935447620762c553d5675825835661b01b00003e687a5830003e60615820003e62c52c500012405b11b57800081f00d3ed8951c83c6, 0xfb0003c570970470570621c1ae2940fb1165640fb0003c570470570687b8865760fb21c50a53417221c0003c519227826c70470570622b7f71002a622153a17217653987b8865185761f010000081f4365781230270930765441b03df054352, 0x5065158951160003e610010000005b1161000003e60fb0fb00005b0fb0fb0003c57097047057067f722b26c2781921002480fb1761165691f01831ae53a5341560fb00070911b23b53a1160003c57097f70fb1f056911b23b53a17253951887b, 0x32d10975281f1763411c31831920005c217217435004907d5621830006505b717417600081f35088e14253910932d1725b73411420006035c20491720001b081f43657844e35249f10089114b11688e0795c31c81560003e607907900081f, 0x8a657836d5b888e0765151f000014215613019200056a00d1b00fb81f01e1922c553d0e710b5d515600081f5774365781b00fb1561421921165391ae21042a44d5168951420003e61ae1ae00053353526c1ae00081f32d19235f5ba5c6341192, 0x43675854400007408043600022b29400d1b02a60008452942940004e821c2212bc2482940004f350f5435682480008454e822b22b00056a21c22122b0003e68a322100081f1428a21921f021c00044e3df05435249f5438951c32bc00d5d4, 0x2000059370c59300071070e59300040d1ac73605c4583cb0740d14245913f53d844216024b3d04271c23f321a3c841c12d5920001ac05c3e92a524b4275910002df3dd59000003481f85539169b3900016da3926de38d6e06dd7375441fc569, 0xad14e3c95ee0001ac73605c4670d10744583cb43e5923cc3d23e03e540b40d4537115935943e924b3d012740016011321a1eb1983f34311995940000d11ac0743cc40d4583cb3d84420202193d01274001603f321a3c841c12d5940003c5020, 0x2300ae00019b08741c19c6214570ae0b042c42b28362100005a05c41e4240ae2834306210003d30300300001ac73605c4583cb43e4533e73e92a51274224032341604303f31973e90003c95ee5f31275f30004564102a55f30000475ee5ee000, 0x8a73d43d4421e82302d973e42b4470af0940004327380940a73eb0a70002334327380943e408e0893d819b0f93c83da3ee08762141c47a0af19c2190ae4234750a705c1c21533f446a40870c70470570b70770a7080a70003d80ae1ef42b32b, 0x5c4674584533cb3e743e2b12ae10440d5923cc3d23e03e540b59441e3f470c5f32191e83e944244a1271033d03f321a1973d74200300944260a70000c609409400008e0892333d819b4320a704171f0941d373a0f93db21973b41c3dc73c33f, 0x6da3926de38d6e06dd43f0a72af2b14574401d311f11e3e140532b0001ac4573cb4230740d14584533e776d44b2af10372140d1017794661eb3d73c84071513f51990ae1973fb2823d042f1541d30003f33f048d1bb45b0ae0001ac0740d1736, 0x4744407413da3e74684594003e01e83e44630310310003db7453e40003da4683dc5ee0314633e00003d30310310003db3d83dc0000741ac3db0002df7363da0002df3d23d20000c640a3d20002df08a3cc00043959003481f85539169b390001, 0x81f85539169b3900016da3926de38d6e00312ae6dd43e3cc11f0a71d33e146540576d10311e43a46f40e3e91ed44c4662a14080003e176d4570d13d73c82a132b4663e900004747632b0000346da3926dd43940c59032b3cc3e811d3d243e457, 0x72840800003481f85539169b3900016da3926de38d6e06dd0312ae10140859040a45246f3da3cc3e811d3d24114443f54321034634031553f91993ef1963fb28347642d1540310004673cf4760000d14670002df7464320002df0b040a000034, 0x63659408c63a00008063600081f85539169b3900016da3926de38d6e06dd31d31b11d3cd47a19915f62f1bf40031146340315562f00045d59262162f00059405d62100074007408059400045e42924e5920000803cd0743d13ca19947a000436, 0x7370747581e965a45743e1bf10447a11d1bc45865a0005786da3926dd7376de3936e031d11f43f47a10265a00003481f85539169b3900016da3926de38d6e00315446dd73740862f46f43a4533882b11021bf47247a63a11f44545e2a1659000, 0x6e06dd03173754465965a2ae10143e31d11f65e47a10216043a6c91963f41bc4056214064661510310003f01ea21a41863a08b47347068c6c900063672668c00059408b08b0004363d165e00065a40c65a0004395786da3926dd6de3936e0080, 0x63608608600003100d56903481f85539169b3900016da3926de38d6e06dd1fc1fa25d6592ae2b143f65a00025d03481f85539169b3900016da3926de38d6e06dd4152af43a40a0a71d376d3e165900003481f85539169b3900016da3926de38d, 0x11d47a10443e40862f1040006db03481f85539169b3900016da3926de38d6e05446dd73743a44240843e4572a51bf45b6db00056900d03481f85539169b3900016da3926de38d6e05446dd7372b174143e08b31b4084454532a11bf45e6db000, 0x7040002df3ce3ce00040a6db70115544547212d7030003db4077010003db3c96db0002df05c62f00003481f85539169b3900016da3926de38d6e06dd0a745754400003481f85539169b3900016da3926de38d6e06dd73754456965a00d0866db, 0x3926de38d6e06dd54459040a43a4532b110274162f3e141146c3ec70470c3ef1fc00d11e4053f63f03ce1974763e37031ef1020002df3e33e300041140a4533e162f81f85539169b3900016da3926de38d6e01f921900d11e4053f67033ce476, 0x3e310341f4601013da5443e24631ef3dc6db1551133f91997031963f03ef1c040645e12a70400043e4111ef6db5903fb3ce47642d1547030004671131130002df3e23e20002df74354400059040a4463e300010403481f85539169b3900016da, 0x12a4005f30263e44632a55f30003c50260260003db5f35f300047541c1ed70800081f85539169b3900016da3926de38d6e06dd1f91fc4127070006da3926dd11c11d4007060002df7237050000341043e87413d26da3926de43e41144459040a, 0x69b3900016da3926de38d6e043e41144459040a3e31f910345210171443246a4633ec70359371271310100010403481f85539169b3900016da3926de38d6e06dd3e83d27417042ae3e37054574747063e700d41f44670725d1fa70841224e476, 0x3cb10100003481f85539169b3900016da3926de38d6e01041023e83d25f374103100d1012ae10343940c4403e37073da47425d4593e770841f24e47612a4003e00263e44632a50260002df74410300003100d0341041023e87413d281f855391, 0x6de00138d6e00260a773756965a00d31a0260001013cc0a70a70000a759040a46f0a70000346da3926dd81f85539169b3900016de38d6e065a40d2b103100d4161f96592af0a744b1043e746f3e91ed44c4662a10a70001d345340a1040002df, 0x5775c30a72214f31040001740495d85f300037836d1d35c63e04320003e63e03e00001243d387d3e00003e61d31d30003d31248801d300001e88e07629402657889b10a31300d32c0a710400081f8950a700003481f6da69b8553923903916dd, 0x70962f70a00046f45343a5903e97090003db3d070700084c85c6ea7da7b97e47ba7cc7bb7e77bd7040006c768838e68800047b4815907030002df72465a00047b47f48038865900001e2a61341045770001048454e801e02657889b43200d5f3, 0x3ee46e45705a3f414e7743d477271977076c71c04100070b70e71071571f70b00071f3d375e71f00012403d75f71f0003d305b75d7150003e671071000012475c7100003e670e70e0003c575b70e00047d70b70b00005b75a70b0001013cc453, 0x7f546e0006836e88773a46a96ee3d46a387139c84f39439a6be3ee0000178357fd39166b7f87fb3d400047b65a47e37d7035907687693c13a46db7071ee70a0ad2822662795cb0b100070b0410ad00047b71675704148148038947e0ad0c00b1, 0x38934f47e72800047b70371c68c71f00047e48134d71c00076971971900005b76a7190007108027160006bc67f71071500082f8447100003923ee46e7a36eb5cb8466a76a167e3bd39867a70e0003b13bb6895cb0003923ee7a368338f00a664, 0x3d78173d0003e677e73c0003e677d73b00073a77c73a0003c577b73a0005948827380006360ed0ed0000470ed0ed0006365940bf0bf0006f46f83b173700073672073600004777173600072d71e72d00003d76e72d00012471771700065971f, 0x7450004363ca7440003da31147b68c45608676876977877a73a73b73c77f78073d73e78571465973863a43c4813ec47e1bc1ec40c5934183d63c773f1501103fb3f03fc19a74300071271373f00073e78473e00004778373e00073d78273d000, 0x1794031631790003da47b68c47e65973848131145663a45543c74508676876977877a73a73b73c77f78073d73e78578674674474741c29f1521fb21640c3cd40348a7881981797893fc1790004361af7470004363d97460002a13d61ec1be41c, 0x44d53953d58f2f60003e626c58f00051551621032f00013401e3500b353958f2f60003da31147b65968c73845647e48171f36874374415217912e31f32f4032e62f66101790003da65973848147b68c47e74374415231145663a43c4550bf745, 0x7ce01e3da0bf0ed1792f610422b29400d1b01040001341c801e2f613b76209374b4a70dc2f60001c800d13401e2f689174b0dc4ca5163501003525664e12f60002102134ca4ca0003e674974b00048b49987e7490001341c801e2f651532f44e, 0xcb0cb0000470cb0cb00065901701e6ec65a7030110e447e38235d4e15bf2633820000c60e40e40002df01101100065947b1230275d836835347e68c37d1401d35bf7072664ca00070b71a1790003926b78626ed7fd38e7ff80171600438d003, 0x3943a46ee68801e6830fb3820bf0cb68c4db2664222e72f95572e70000177ce86257765947b6b738e39c6773943926ed7fd7ff80171600438d6bd68d7153a46ee68801e6ec0345784ca0fb3820bf0cb68c4db47e2633683745f35c24ca000636, 0xd90110e43824a758f5825831094de4bc44e2e70002df0d90d900086257765947b01e0bf68c49847e58f58327936848a4221a32f959c2f90004680177ce86257717971b71d72d7367743f447b6b73926ed7fd38e7ff80171600438d39c68d677, 0x883820880003897774171ed3d73c84182f938200011012a43a2f90006365940f10f10000470a20a20004680177ce86257717971b71d72d7367743f46b738e39c6773943926ed7fd7ff80171600438d6bd68d7153a46ee68801e4ca2e77622f9, 0x3bd7376830037ce57772865947b6883c101e6ec10446817971b71d72d7367743f42e70a20f10e859070301135d38210107a65d2410695bf4dc56606900004706906900004707a07a0002df08838200003d0470c60f83eb0f905c05a458400776, 0x7408a00028248148088238974047e0740803d01543c83cf1ed1ee08a3d807400004709d45341f08a71819843e1962d823141208a0000176b770e85d39c38e3928626ed7fd7ff80171668d00438d6773947156bd3a86c53b93a46ee39a6a938c, 0x72d7367743f43ec3c13a41041521507444051e96215932e771143d22e2bd2d03d02d00004365003d000063648c2e700047b09d42338810400047e47f7243893d148115209d00076876971971771b71d72d7367747763f447b59065a70372a423, 0x47b7743f408a0bf0cb0ed68c73847e3683742d03cd40027127c62142826f2765c22710003b94212834282f430064d27c0002822714225c23d02634214db27c27100063659405e3d000065908a73848147b68c47e0ed0cb76876971971771b71d, 0x49f5c34df0a82d00004e14de58f27c00065947b3b93a42760bf0cb68c73842245647e27263a3683745c23df35265f5c30720a84df27200063607207200058f27226027c2720004364ea27c00063672527600076876971971771b71d72d736659, 0x2728912720004674ad27200086257776876947b3b93943926b76ed7fd38e7ff80171600438d6bd71501e27259065a7030d90110e445747e70a32b1ee6db27c44e35249f2d04df1400a80554962f459f0345780561a30560004674ac2f4000352, 0x68d6773947156bd3a86c53b93a46a938c6ee39a6883c101e3bd7370692710560f10e859065a7030d90e445747e3cc70a32b43a4531ee6db2720271714124ac4ad7390560004675024ad0004675034ac0003db4124120002a14074064120002f4, 0x3cc2e54532e500004704f04f00001e27c05449f2d01404960344f54f92c327200047b38868c4810e53dc1ee2710004673c80e50000c60d80d80002df0e506900068370e3920176b78626ed7fd38e7ff80171600438d0037ce57772847b85d39c, 0x70315427165935d0d86b785d39a01e0e816f2f41098914a50344f52c32b85ff16f00065970335d65a47e0d847b59076876971971771b71d72d73614e1541711404762d04de58f5bf26a2e53f477672a40007416f3ff16f0003da04f45740659e, 0x3946bd68d71539a68801e59065a7030690110d847e35d37d0b11542712720e816f1710271402d026a36e2b87396096042b416f0004ad4f52b32b80003e626a26a0005c65c226c26a0002f41098914a50344f52c32b85ff17100086257765a47e, 0x63604504500012674c5df2f40004e15c258f2e500001e0277621715c226a58f3794982b40342b80003d32b42b40006036042c82b40000271233df0545de1710003b13926b78626ed7fd38e7ff80171600438d0037ce57772865947b85d39c677, 0x7360566fc16f0bf0cb0ed68c73847e4813683742b80fb4db3c83df05435249f2d05c33792b32c322960559c0580560005de6086030722b343d2b30007ce2b868c01e5c226a2e51740492603790dc4222f42b42764080587744a55570453c8000, 0x5c336e3792b80fb0bf60303449884b16f00001e2c322960559c0580bf0000177ce6b701e6836ec39270e86285d38e6ed39c3a47fd7ff6886776ee8013c139439a71571600468d38d0036bd3a86c53b957747b76865971972876971771b71d72d, 0x2d026a2b84084de26b58f5bf4120003db4e340800085839c6c77ce57765947b86001e65a3680cb0ed68c16f2b336e2b84e158f5665c33c800004709e2b800057747b85801e5c82b85c20fb2604db2b30007ce57776876947b01e05435249f, 0x1ee3ee6b94ca3bd1c93f01364aa84b4cb0004674aa4aa0003db4cb4ca0000c60f40f400085839c6c73ba7ce57747b86001e3c847e68c37d35a7030d80b11544764121400fb5bf26b4ca3524e30dc0e82723c80003db4e74e30005c64082b84ca, 0x47e48171f36834b00e0036cc38d6863741710fb4e757813900d7441cd4cb00084b4984e700049f35244e0170568578583a46ee3c86a938c86039a39c6c73ba7ce57765947b01e6ec65a7030d847e35d4df0b10dc0e80f414e1546d80e534e1ed, 0x4557860486096080007874004181be6090000490272295275030003e623650200068301757813900d7441cd5000007fd7ff80100e00380238d0044ea0000170568578583a46ee3c83a839c6c77ce57765947b6b701e68335249f4cb0ed68c738, 0x30664d5b72212bc4f384b4e748a58334600017435058f65049875276244d32f64d0007ce57765973848147b68c47e76876977877a73a73b73c77f78073d73e6b701e1cd1a374474750250315214f6085f72212852ad5b759843d58f63a0864e1, 0x64d4a000049021351876284b51535064d0003db4cd4cd0007ce01e27c4a00c74a00000470c70c70004884963506080006c70177ce85757765947b6ed6b701e6836ec0ed68c73847e48171f36834b34600e0036cc4ea38d6863a137450060800d, 0x5025031c93a13bd7625936fb4aa4cd0e33cc4de4f545358f65d05065f0003e643365d00005b4334330002df0e30e30000470e30e300076876943e0ad2d87114cd0004674a64a600085839c6c73ba8607ce01e6087621654a00e874b4cd891210, 0x4cb34665a7030d847e35d0b114e1540e51ed65f57800d1cc3ee6b31c93a13f06c51363460000177ce05685757770365a47e85839c6c76596ec3a46ee35d0b11540e51ee27147b5907687693ec6a938c86039a3c101e4a01cc1a33ee6b36b94a6, 0x5025034ad4ed2ad4ad00057776876901e03457889b00d1d30a71a35bf59e18c2ea2995ff5da1081255043c80003d32992990000c60910910002df0b60b60002df0bb0bb0003a80568608583a46ee39a84639c6c70177ce85757765947b6ec3c8, 0x65947b09009171f0034cb0000178575777687693a46ee6c765947b6ed6b701e6836ec59065a7030bb0112f80d80b647e35d3ee4ea09138d6cc37d0b16861543a10e40e54762713c84ad1a303a00d4570674ad0002df0670670002df03a03a000, 0x3df70b00057747b68c47e6597387687696b70be0b50656cd6d84553853d060464c07d4342fa4f064909f65f0000c609f09f0003e64344340003d305b4344340005940650650005940be0be0000c60be0be0005940b50b50006b36b93b54ea000, 0x68c47e6597387687696cd6d83854ea65f1a303800d0650000650384550380005940380380006b70b57ce57776876947b01e5020a950360465f70e07d4342b84f065f00057776876900d1a30a701e70b60389707d4345735760b370e00059d611, 0x650be3ee6b33a16fb6863730b965f5020a950360307d4344f00dc04b4ee45564663a04545604b0003d004b64904b00059404b04b0001a303703500d06406245965f0000470620620000c60640640005940b90b90000c60b90b90007ce57747b, 0x3ba3c10177ce85757776876984665947b01e6833a83464ad0ed68c73847e3684cb04b03457889b5f300d0a71a359c88d2296d95d81234bb4696123052213794f35c30650006830177ce8575776597384cb48147b68c86039a7687696b701e6ec, 0x6460006ec0171a300d0383ee6b365f3a16b24ad00057747b68c47e76876901e03457889b00d0a71a30453611d359e2ea2994855da1250450005f359c88d2295d81234830450724560450008356803460000568583a46a938c8606ee39a39c6c7, 0x7172bc0fb59e4936d96d444d5567190005e35e43307180005030a95024858a22481235e35e433071700071759e0fb5837624854850006d96d42ea48576244d55671700000d1d30a759e2ea2994b15da8a21254856800001231740fb52759e6d9, 0x57747b68c47e36113d13d00057776876901e5020a950364613d07d7188a730648500d0a713d00001e5777687696465030a950247b68c47e6803067170a72bc7188a271976213d4933c75825831d558157d21013d0005020a95036467188a2, 0x5783c800d1cc6800008580176b768304b0bb0113ee38d04b00086085839a6c73ba3c10177ce85757776876965947b6b701e6830ed68c7380b947e4cb0454ad5020a950313d04b37f64648507d4347184f03062b870e04b00060460336e485, 0x6f33b170e0007ce57770365a47e85839c6c765935d0b11540e51ee27147647b37d6b786039434634939138c39a76876901e38d6b26b83a13b23c40f46cc68d7370d96804ac1a36084a074b44e58c18f4ac0000a95034ac4f62b02c12ad5f64ac, 0x4a07620e34aa6fb0ef1650000c60ef0ef0007ce57765a47e70315476876947b01e4a65020a95031404f507d5f85f736e4a000057765947b3c81c91363f03c800000d57886085839a6b34767ce01e4a64a016544e35226558c53818f1650006f7, 0x73736a16f2b32b84e158f5665c33c800005685839c3a46ee6a938c06586039434604b39a6c73c10177ce85757776876965947b6b76ec65a70347e35d34937d0b114e1540e54762711ed1ee4ac3ee6b36b93a13c43bd6cd70e0d91651a33c84a6, 0x6a938c8606ee39a39c6c70177ce85757765947b3946b701e6836ec06534604b1650cb0ed68c73847e4813c838d3ee6b36b934b3a13c470e36a16f2b336e2b84e158f5665c304b0007ce57747e86085839a65947b01e6bd6b26b834b3a13853c4, 0x3c816f36e4e158f5665c34a60007ce01e16f26a3c80006c73ba8580ef0e86863b26993c826b2595bf4cf5660e80004084e33523c80000c60c20c200009a1402724a40e88914a52720000c609a09a0008408371650002df0b80b80000568583a4, 0x4ac0004aa4ac4aa0006c87e14ac0006c87e04aa0002fd7ce86257765a47e70365947b6b701e85d39c3a435a6887046ee8476a98460b13ba37d6ec66138c39084f15484805604b0e54762716af67f7156803910b816534683834e2724120c20e8, 0x4bc7590002fd01e7ce75174d76876947b4e14e744e0540345784b53e01a336e59f75729a7580002fa29a29a0003d387c75700049f58f4e17510003525664e174d0007287db7280007c87dc7280008436c87dd71900078a8437de71700078a7df, 0x7518625777687697030fb58258302776275a1094a70341374b60e51cc75c0002fd01e7ce7515777687697580fb58258312302776275a1094a70345781d35d836475b00075901e4f94bc03407d05821089748a0a95ae0a788d57475a00044e054, 0x57800d1a375d75e4de75f36e75727329a59f7600005c65c209675f0007687692fd00d1a347b7ce01e3523e036e75759f29a75e0001371cc0e575d0002fd7ce86257765a47e70301e74d75175b75c4e14e744e0540341374b50e51cc75c00001e, 0x76f72b7700003e672e76f00041821a47741676e1c03e24593da76e00045a45e3da76e00045343a2a276c0007687693ec76670365a47e47b1ee1e80e570c1533f076a00047b4805907660004673d77650002fd7ce86257776876970347b01e]
private def sub_c_0_3 : List Nat := [0x12a3ef70c3ec4683da46b46d1c077b00041776e0e547621a4774163d224e41f3e740a47477300047b7705903ec48148070c7721ed3f177200047b59048165a77145732b7720003da62f4684583ec12a70c40077100077074a7700003c574a74a, 0x2e0004683f43ec70c77c0000e576570177c44343d2d94423d23cc12a3e24573f52a31ef77d24e4294110280280003e60280280003d30280280000e576577c44343d1122d93f64422a324e42142915428270777d00011322d70777c00021a416, 0x77e74a76f72b74a00074a72f74a0003e673077e0007357537350000e576517c11243b4433e715311329e3e942145c40331277d00023024e43a3e90007654573cc02e3e746f45343a3e902e00045443b3e12d92a345b44246d02e02e0003d302e, 0x77b76577177240c02877c02e59040a42b46f2f974a3cc3e21973ef70c74e3ec44446d2a302e00070c10e3ec3f903d22e73375473473574e00077c77d3fb70c7543ec73577003d73473374a00074a03d03d00003d73203d00003d74e03d000731, 0x74a3be3a76f774a00076f77077d3a73a700078c6e877d7e77cf77d00084578c7ca77d0007a77ea67377000085238c66176f3be3be0007f678c8456e476f00087485238c6613bc74a0002fc74a2fc0008437af74a0002fc2fc00041776e773, 0x79e00078478400078478400078278381c78400081f7f978300081f7f878200081f00d4386ed09315c49f2562fc7ce7c76838716e968a85387777077e26206949778100077d3a78736f477e00074a86678c6ec39977d00074a8748526613a8770, 0x30578178100081f43830678100081f00d8954386ed1c83c603407d3ed43709315c78149f39171025684080269f7a73927ff8014380006dd79e7fa6ed7020197c76bf6737707907a70007c80197c06e86ed6c76a23947c739c67301900078400c, 0x9356320021050720000085481f7a91422532215781b07ae75210989132d8a656334121018350788e18300053935042a7ae0003e625325300085481f6ed8687ce7c78717a900012d7077a986800623a8548a74b74b700031969d1197817a9000, 0x3782f07b20003e66dc6dc0003e67b17b100012405b89e7b100000d78d1a37b00003e678d78d0001243d378d78d0008547a914222150f4f381f25318300d1c820015c5397af02688e31332c2000005c35c236d7af00081f00d1c875210989110a, 0x3df35249f8a61005150791300008541838a281f89b7a90061822534f350f5435681b015c15c0007a985481f00614218222125350f54318320000d15c1a31c87b230432d0345391830003e63043040001243d33043040007b00347b16dc5c635f, 0x694972530007520938a62481c31830003db08e08e00041776e77377b76577147741615645d12a2a33ef46d70c3ec15c00041776e77377b76543b3e72f977177240c4773ef44474e15600085481f7a918389b1308a215c01e56a00d1b015644e, 0x3db4fd4fd0002df0f00f000077d3be3a76f83a700085378c6837f37f12530001f019257802613489b00d10a32131389532c4f350f88e7af1920001f06ed18325356a19200d2bc1b02481920002fc7ce7c76836e987185387777077e2626af, 0x1424382fc7ce7c76e86836e967368487185286676f86386785387486525387687387777077e3a76610f032a33d26231e6af0697a771031c6824162ad2154fd4ce2c42102054f877d0c14c50c100089530658777d0003db4f84f80004674ce4ce, 0x20221013b8895137b200032a33d13b7622c453551858377d00051535018f5392c433d0008910931672c42fc49056853831e32a0003e625e31e0008910685162fc00020549f35253a5388892c40003e61da20500076577240c6ed19207d8a2221, 0x69b39069d77140c1ae6ec68385766b66d38e31f3a54440d174e2073ef1ae0001ac0d10ce0bd4c70d100069d7cb32a1ae18277d13b7627b22c453d5185831ae00033d7ae44e77d00032a8557cb77d44e8927b21ae7ae5330e71c558f5ba1ae000, 0x6c47c36c40007c16c46c400085539169b39069d6e86ec68385766b6d728166d39238e31f3a539d6be4446a16ad74e3983ef6af1fa39e6bd6c53ab77d00057841776e77377b76577270102e12d7074b71300c18552ac43b3e72f90fe7fa79e391, 0x7277b36ac1c80fe39108e45745d4445903e174e45241f4033ef2861971a71fa7b422e2574296ab3a52ef54813a16788959b1da25e0003e61da1da0001da25e5331da00005b13a13a00042d3fb1537b40006c47c484c7c57a039d3956ad7b3000, 0x77377b76570102e7724b712d7071300c17fa79e69d39238e25e31f4770101fa01000039241776e77377b76570102e7724b712d7071300c169d38e40c7717fa79e8552ac43b3e72f91ae77d6ea84c69b3907cb7da7e47cc7e785c7b97ba7bb66c, 0xf85539139069d7cb84c85c6ea7da7b966c7e47ba7cc7bb7e77277b36ac6ab2ef3a554813a1206561ae00041776e77377b77177276570102e12d7074b71300c18552ac43b3e77091567fa79e69b8691ae0101fa83831c00f0100001ae41776e, 0x85c6ea7da7b97e47ba7cc7bb7e785e6a469085885f8607906b001000069b86983801100d1c885539139069d7cb00f1f33c60341ae6e86ec66b6d728166d0cc3a56be6bd25e3962f726354b5671ae0004674dd25e0002df0cc0cc00069b869838, 0x3e62401ae00065433565515600041776e77377b76570102e7724b712d7071300c17fa79e69b86939069d8557cb6e108e77140c0fe2ac43b3e72f91567093d23cc3e201041f45744400d19759074e1fa7b445283822e2572864291ae38e85784c, 0x2070004674c74c70001c81fa83800f1f35432485674dd0007fa79e85539169b86969d7cb00d1c81fa83800f1f34f350f5437af07635f2480267b04321d346d46c2403e16ec66b46a3a51a76a16a759f59e30725e00035f3511565c01ae240000, 0x12d7074b71307710c169b7cb69d7fa86979e01086125e5784dd20732a6566e133d53921035058f51653d44d01000065632a7627b253d5185836e100044e32a2c433d13b6560006832072f820700085539169b3906e86ec66b66d0cc3a52074c7, 0x45740911f40900032a6566e133d53921035058f51653d44d32a0008408697fd7fe8386728001fa80880380780677d00081f0187090000c125e4dd00081f80d25e0000c10c10000c10c100078278380e0c100015c41776e77277377b76570102e, 0x7b20003e618978b0003e62262260005d558f58258356626d5817af56447935f3511c55f47830008927825c658258326d5d55641c55d50003e626d26d0002028922106f135f47817247978200065678b2823ec7b470c6e10004233f9139656000, 0x7b200019149060457d88e7b200035249f20553214b5c05c335178300020549f3525345328895320005d53df0543525432051c55d436d3575c05d50005d57837b23786f135f74860404920b5c26003575d50005c63575bf1ae22678b5615d21c5, 0x85569d8617fc3916e077d00d32a03140959040a47046f2f93d23cc3f51976e15d50fe2ac44474e7b42577837b636d3785c626a58f5660762450100007837b27b531e7af2450767b60005c03513577af2b40497b50004901917b220b60057a1cf, 0x76e77277377b77176570102e12d7074b713015c01001e81f4dd69b8557fc39177d00d08e45742325201000001e6da3926dd59040a46f2f93d223d3f508e00015c41776e77277377b76570102e12d7074b713008e77140c01001781f4dd70969b, 0x15c4b73ef17b70740324b2a44436e100045346012a11041c1ef4637424b70001303ef3fb17c15c00070c7543ec73503d73473313000001e6da3926dd01010123c77c3da70545d59040a3e142b45323d08e0003e740a47402e000417010010000, 0x3e05f105f2753764b07906b309f6ef3af2c736b5f909f00004705f05f00076e7e576e00078a7e676e00001e81f69b8544dd7fc85539108e00d77d6da39286100b1866dd6e001010145745d59040a3e147b45341f25c3f95921c07650e57012a3, 0x39067e67886d7a201a39f01a0003db4a929600010162f3da46059043e4534683905f35b905f2962c320b6104bb3205e905f0005f33dc3915d85f94bb06f3204f820f4af05f0334f38a96d92e862705f0000c603303300024b44e3df054543, 0x55b0150005ef4f806f04d00001615401a5ef55812301a00015436c6b362d14637637512355529601501a0001543da46802722955836c6b31463763755552960150160002df01501500004709e04d6e97900160153906b001a6893923ad6c7015, 0x8567be7c67bf01b27e3835be01500036c1d801a2292c320b62d4bb3205e901a0006b96b36cb01659801a0332e84af62d06f01a00061175232455b62a6293a201a0008972975730160001543da46801601a88d57504d36c6b3146376375296015, 0x4761ed24e4750150003dc10162f3da02e46059047443e45346800d6e27c276e7e87e985c7b97ba7bb2f83913906c47c478c12a17c7084753f63ff1a81c23491ed16211146376515470724b4432ac2a309f05f0155bc01a6ba6b43b83b77c5790, 0xe57657015904b704d00024e12a4760330003e162f45d01a00001010102e01e01781f6da4dd70969b8558548613927fc3916e000b6dd08e00d18677d1f26e13da62f46877c3ec25425a59370c71140022245346041f59043e4742d81cb0150e5, 0x2f85b23b91736b26c55281623ff1d867a6cb26f3bc6a76b96a63992960006616853b339f6a726f0003af0d826f1461d80004674e01460006af6855fb2975b22cc6b26c53a809f00000f83809e00002e01a45341f03345745d45e04d1c005f000, 0x5409f0003ad0e40542962c70003db4fb29600015470717c1102f871037227509f2962973763ad6b22c71d86b33ff17316253e1d80000e43b939f3ad0004674e239f00067a2cc2c76b86b23b23760002c736b5f72c70006b36b96cb2cc00017c, 0x15434970724b4430302ac09f2833ff1625021d83722755fb3761706b33b917353e03000028317c2703af17053c1700005f12960751d800001283283109e1652ac3498778698711100142f87101d86cd2c709f2b837529639f05409f0005fb09f, 0x70c17000001010101a02e47b45f5903ec70570c40009f00087700d01501010102e01a41f45303305f3da46877c4603ec59059370c43e4744757111cb1ed2d822e6de01201400f09e7650e51c81a37108322f82ae86916511017c47e831871401, 0x3009f3751c83ef00b6dd1fa03000001010101a1703da45d70509f02e41f45370c3ec03d46a46d7331731c073474e7657353e32a42a32314433f92c737500075417b0297072c70003e60290290001240290290003db4678811730004684003ec, 0x60f62a62935e4e00003ec70c00d01501010101a02e3da70545d45e5901a61c047b7650e541c30439f1e10267b17011ef5022994b74635763ef54407d1fa7fa79e4a90003e61e11e10003c51e11e100044e89289759d39f0008437f037600000d, 0x2133e00006da6e02ae3590004e253c4e02b52905eb5d73556b43593e059d3550007b73763243201201ae53c2b52e862b53c0004f859b4fb7575f23876a76b935453c00012627329a52d4fb0003e67504f80005f359c2292e85d84e03204e2000, 0x4340a93e04e01201ae5264a90003ec70c5937b737600d01501010101a02e77c71146040059045743e4747084752d81ed3dc7650e51c217c4634011541a670724b4432ac2a33553590344340a93e04e01201ae5264e20007b73762901a9570571, 0x8a22213c62c700002607d56a4e253c0007818a74e20003db8884e00007b737600d01501010101a02e3ec59370c4a946040077c4e259071184085545743e4747084752d869f81f1ed3dc1a87650e51c217c46340115470724b4432a335507d034, 0x4433552a32c70003db3ea3ea00000d4e253c1928a22213c64a90007b737600d01501010102e01a41f4534a946803d45f46b46a3da70573345e5907341c01737357650e541c4e02a32a41ef4b74434492313f92c73ef1fa79e6dd7fa4e253c192, 0x4532c724e47612a09f35569b8693753ef09e1fa79e6dd7fa2c700081f4a93550007b737600d01501010101a02e2c76de01400f83886969b4a947b45f47e5903ec1a370545743e4740ad47559370c1ed3ea7117650e52d82ae15315440170724b, 0x47e43e4744817113721ed2ae70b7650e529711060653e00085481f67000d01501010101a09f1703da45d1a64a946a2fe70b32d55a02689b3c63052211f020053c00081f78d39f1e102607d4345025764a90007b737600d01501010102e01a41f, 0x7c78712c70008597a30130007b737687700d01501010101a02e2c782f67083100685483280b81f6ed01301200e6cc80a80980487153c53e3da70545d59004d1a647b1c04a946d01200081f00d01501010101a02e46877c4603ec1a34a9590593, 0x4757111ed2d87650e53dc11017c1c23e440115470724b44354435a26639c59b1aa29257255807d2920001d82976303255d75580002d86836ec6e87907d16b06a32ae6a90cd2be3a44f45440003db4f44f40000c60cd0cd0003753ef53e0007ce, 0x6b93b30120000300120138770178576ed2c768300d01501010102e01a41f45383283135529209f21a1fc03341c5440006832f87106e83a46a98576ec01700d01501010102e01a41f45353e03305f3da46877c4603ec1a359059370c43e474708, 0x46e6987a30306a153e5445440006788053953986be6af39e1fa6bd6c53ab54400001010102e01a41f45303305f3da46877c4603ec59059343e4747087111fd2d83dc0300008770300126e86830133a46a96ee38c6a37d139c5446b46cc39a6b3, 0x7b01e17fa02643479e5027b12f86dc04f4984bc12507556f54400010102e01a41f45324e45d46a46d2a42a343b4437b412d02970755a0003926da8778787ce5447043ee6eb6a95440003a45447b36696647a454400087739287839d3a46ec683, 0x85276f87487687377077e6615442156af4ce0692150002df0ee54400000d0123926da39703054409f1c801200001239200d54469e6da8778787ce01501010102e01a41f03009f17037553e3da70521a1975907650e57011fd41c55a1a339f4a9, 0x4683da70505f59037555a41c1fc7a700384535587867053c6cc21500001286200d01501010102e01a41f3926da6ed7fd69f03009f17037553e3da70521a1972155907650e555a70141c1fd0300006da00d1c81a339f21a6ed4a97fd7ce2c7684, 0x6ed7fd69f03000d01501010101a02e1c821553e05f3da46877c4603ec1a34a95905937a97ce7c07a72c743e7114e26c37006ff2f876f2d82d11920ef07d4fd21500001286281f00d1c86ed7fd69f03001501010102e01a41f21a1972157650e5, 0xa92a91aa5714ce0003e627427400082f6708686af68579a68a4ce3bf87287568139a3a96633bf00086867079a82f68a4ce69f69e69a6933ac68167c7f23bf3bf0004ce86079179379553c4ce00079979753c0006b06b68604ce00001286281f, 0x27937d6ba59e4983a66d97625574ab0007cd6c74ab37212576244d70b6322fa6d95564ab0003db4ab4ab0001547072d886281f6ed7fd69f8716c36e984578c86676f8638678532537703a77a76e86ec2c05442d135a2663872621614fd59b274, 0x7177197286ec2926a83ba7a36a90cd4a316b3ff23227b2684ab0510004674e94ab0003db4a34a30006eb7a466e6906723ba6a43ba0007cd84570724b5907054ab0a207a6126d40516d37d65606341260510000c60510510007cd8457074ab7d6, 0x29200003001501221547b01010102e01a45f47e09f86281f00d1a359043e45341f0334750ad3ec5937114741ed7650e570570c17c4012d815470724b4434ce7cd84505f3ea0746ed7fd69f7102f839316105169e6d169a7e26914aa3c20ef4ac, 0x69f69e69a7e24aa4ac7177197286ec4e90b65576a83ba7ac0cd2be5eb2411215581d11aa59b1210004ae4828a25580006ec3a435a6a96ee6012c055700010159043e2d886281f00d1a329239c35a1d85582bb4e90002d86a83ba7ac0cd2be4f4, 0x3ea07401286281f00d1a36ed7fd0300154ce7cd05100338d2b21218722416a46aa66f8604e93a63663ae26e6c73b83722755ce0510006bc3463964e90003a455770424100086281f6ed7fd7ff80180200338d0052b27cd10159043e2d800d1a3, 0x81f6ed7fd6e86906a478c8788604ce3a63663ae26e6c73b83722755ce4ce0006ab00371066e6bd67f3964ce00001010121547b59043e02e01a45f0ad3ec5937112d847e45341f09f0334754741ed0e515470724b44370570c17c40176511005f, 0x8726d16913bc27b00000371001186281f6ed7fd6e92686bd67f7a084c6ec3966eb69839c35a6ee1d82c02a95f626800086281f6ed7fd6e90037100117f23946a23ba6ae8727a40cd3a56d16916a94a33c20ef16b3ff23227b2684ab268000862, 0x47e45341f09f0334754741ed0e515470724b44317c76511007401286281f00d1a36ed7fd03001505134e3441370030115027104ce26827b8716c36ca68a78c85286676f8670e46ec2c035e5442d15f64f907d0510006b400371086039c6d5695, 0x4747084750ad07459370c1ed3ea7117650e52d811017c15440170724b4433bf0511fc7a700380284538d2b21cb8781218722416a466e66f8604e93663ae26e3a66c73b83722755ce05100001010121547b59043e02e01a45f0ad3ec5937112d8, 0x5f20811370003db4ff27b00070b2fa2976345d933026e0003a66c73b83722752152680003663ae26e5ce21500081f00d1c835512100001286281f6ed03000d01501010102e01a41f4537fd7ff69f80121547b45f47e09f5903ec03305f70543e, 0xad4810745931ed3ea7110e52d82ae15470724b26e6602b23b837227513721567926e0001d87392972bb6303303255ea2b200015470724b59086281f0198452686791376c71d87d673927b5f208126e00086281f00d1a33b037226e1370a927b, 0x70724b1376cc39316183850286969f0bb2ae1d813700015470724b10159043e2d83b837227586a21539067969f0bb2ae13713700001286281f03001905100d01501010102e01a41f45367269f0bb12147b45f47e09f5903ec1a303305f43e474, 0x1526e1371614e81d889b8a256a1370008454e82001425432211d800081f00d1c81a34a916100026e6706856af05101286281f03000d01501010102e01a41f45347b45f47e09f5903ec1a303305f43e4740ad4810745931ed3ea7110e52d8154, 0x1010101a02e7cd13712186047b45f6667f45903ec39c6ea43e0ad5936eb6ec7116a90cd2d82ae2be4f412100081f4e21928a22214381d800001203005186c82f67068568a1376ba6b48606976953bd3b668716100001286281f03001984500d, 0x1f61f209e7650e51f370103000001501286203005186c69f1611d812187168476f1370300003c11371370005440bb01010101a02e47b45f5903ec43e0ad5937112d82ae2d14fd1370000301371216b412100016105101203086c69f0bb862015, 0x36464659e7186d96d42855af61d2731610002fd7ce86257765a47e76876970347b01e00d0511a31cc0a950375e4854973647526465ec12100065a47e47b5907650e570a70143e4571e876a76c0303e805100000d0300a769b85569d854862869, 0x76876917971b71d72d7363ec65a47e47b5907036596b701e1612da1a34b521044e8971054de49775f0a87521433721db2964085934cd10132b38240c47608a42329e05525262334a25960e59a2731610002fd7ce57776876947b01e0a9503485, 0x47b5907036596b701e76012130616134e3441434b51cc7650e570a70143e0ad1e85934cd7112960cd39c6eb1450006ec6e82d86a90cd3a42be4f40cd00044e89749775214360c5d42851430003721db1436cd1451dd3f01430008602fd7ce577, 0x7690585030a943407d65a47e70365947b6b734e34416100d3067181434bb4895e775214300001e0347687690585030a986207d7030a71cc0513062487181231610002fd7ce4a67e24aa4ac71771972868369a86075c8625777687693ec65a47e, 0x2fd7ce86257765a47e76876970301e14503407d0584340a95031431611dd30600d0510a71ee6db20021559c52714014300088d6d901662e2150003354bb1255296d96d462c2000007185e74bb1dd0003df75249716100001e0347ce862577768, 0x1401430008602fd7ce86257765a47e70301e14317435004949f14575216103457889b00d0510a775d1ee42a5f36db14014300057776876956d8971455ec3065e32212855ab61c6d914500057776876901e07d0585e35b13066d962b145000860, 0x86257776876901e00d1211a35021210008620fb02712357765a47e70303457800d75d1d35d836426e0002fd7ce4a67e24aa4ac71771972868369a86075c86257765a47e70301e14310905449703457889b76000d0513500a775d1ee42a5f36db, 0x30689762e1210002fd01e7ce26e1618620fb02712326d5835825777687691213062752bb2da2b28972974b51210005020a91dd56f2858972b22bb00062061c6d92b200026d58358257776876901e0a71a356458b6dc2858976202750002fd7ce, 0x38e34f7fd7ff80171600469138d6d10ef7517580fb58258312302776275975a27c1094a70345785d809809a6bd1210002fd7ce4a67e24aa4ac71771972868386257776876901e69a8601430fb58258326d12302726e1611210585026dc2bb56f, 0x2fd7ce58357800d03485786026e01389b0a70fb1403903a43ee1230277625d86ee6a91c939a66150d2cc04b2750006e80136a33a46a926e0000261345787b07cb7a91d81430002fd7ce6b701e8626ed57747b76865965a70376947e4a6121392, 0x32b0002df0d63250002bb5f35c32be0002731915db2bb0002fd5780347ce01e58f5662757697681344321d35c335f2750002fd7ce56657800d03401e1431a347b65a70305147e1ee6db5ee2753921383ee1d37a36a76a137b75759f29a275000, 0x4de4f50490960002bb75759f29a32b0005780347ce01e57714332110a43269b4683903da66d39d6786892be35f88e32b5db33033565b5da8922c348e32509c4e14570540735ec09c0002df0730730002df09c09c0007392ce4f960532589248e, 0x8a2d841571410f73f3fa09c0001216ec2fd57800d0961c847b65965a70305147e1ed1ee6db5ee13886001339c3a43ee6ee1c939a3f06b31363a16cd0960001212752fd57800d0347ce01e09c47b76875e7587691a332b36e5c670b297172096, 0x39e39d37b3a600068f67839139567f37b0004674a235500076876917971b71d72d73665a47e7031ee6db15447647b5ee3dc3ec6591ed5906836ee6a97a338c6a339c3ee46e84f1c939a5933f06b36b94cd3b31013cc4776cc38240c43a1981fc, 0x39700334501e71c1c83a013432a3ab00069b8698388626ec6d766b3a56be6bd6a13af67a6af3a03a000086269b39086f3a067868985a2cc86983883a3ab76383b3c43a56a73a00006b86a63ab39e6c53ab0004674a83ba0006af6e86ec46e6a9, 0x3413977fd00369f71f38934947e3bf34f01400047b39234267669f34434b4813970003ab81f34147b34339739267601434934b4810140003ab81f34147b34339700383283134970371c68c39700034339169b7cb69d85486286934983809e6da, 0x49744e3970000c60bc0bc00000d65934f3976080da0db6f66f23b03970006365940db0db0005940da0da0000c60da0da00013b76209374b0eb0dc4a73970005940eb0eb00034306447334f00063606634300081f3413410003433ab01481f6ed, 0x3ec5906595933ef4cd1981013fa38240c73f08a7143bf00001465934169b39086269d7cb39101e7fa1c813479e32a6e86ec8576d724666d66b2813a039d3a53923456be6b16896786a785a67a6af3c439e3970bc2f632560813b09374b0dc489, 0x2d82ab5fc5f836e48e00076876977877a73a73b73c77f78073d73e17971b71d72d73670365938278608a7887893fa27f49952a0554380003ea7054003ff00010162f4573ea00076876917971b71d72d73665a47e7031ee6db15447647b5ee3dc, 0x6ec2fd01e1c847b76865965a70305159076947e1ee1a33dc6db5ee5020a950315447609c69839d3a40cc3a50133556a739246e6783953986be67a6af3a66cb39e8407fd3ba3976ed89116969d3bf3ff4382d82ab48e5fc36c36b3726f24a2000, 0x4762fd01e0967687695030a950247b5ee3dc5906591216ec6b76a93a54a339d3a46a735501339246e6783953986be67a6af3a66cb39e8407fd3ba3496ed89116969d3bf3ff4382d82ab48e5fc36c36b3726f236b0002df0ce4a300000d096121, 0x52730c0007b11e139f5026dc29956f2004380003a93986613ba0004a200d0961212fd6b776865965a70305176947e1ee1a36db36b66138c6a36eb69886f46e39c6ee69b86086439a75b2cc0ef0d204b6924a034936c00065a47e7031ee6db154, 0x2a669b85569d7fa8576d739039179e3926be6a366d3a03a539d6686b16ad3ba6af6cb39e30c1a314946846b46d3e146a1a73dc2a428e30d10a05449730c0004674fa30d0007ce01e7b143846846b3da3e146d46a2f230c30d6fa2fe62b123174, 0x6894a049744e35249f48984b1c84a73254960761715c336d4a000001e36c16189109332d10048e4e13256084961c81740495c65de35f4a000058f56656848e00035249f10010000010905449736c0002fd01e0961611216836ec7ce00d4a236c, 0x70365949952a84b53a0556d42fa1b712377408a52938258258326d08156f56e44e88d5ae4a800001e36c16149744e35249f48984b1a35034a25af88d6d956d5294bb58258356f4a60006d42fa5594a20007ce01e2a669b69d85739066d39d6ad, 0x7687691a37ce4a617971b71d72d73647b59070365a6591216836ec77408a62f38240041f45310103307b43e6856611696a93a54a336b3553a441c4a90131fd3550003db4a94a90003d83c92a51544634a90007687695030a917971b71d72d736, 0x30c4a065a1213cc70a45336b0436a36eb6982cc46e6ee86039a0430002df08d08d0002fd01e7ce09616136c30c4a07687694a68911a34a83524de74d47b59065a0402ea2995ae89756f3553da4573cc70a45336b0506610500002fd09630c4a0, 0x2736d452a0430002fd01e09630c4a07687691a35037ce4a689147b59065a36c1611216ec4a83525664de0505295b176289752788d56d08d04343e45776c06f6af2cc3556a93a53a46a50133a60430006a36eb69846e6ee86039a3550002fd096, 0x5e38a28a322c29c0003d322c22c00022c29c52522c0003e600d3064352360a95e357d07d3550003e62491268895135381890f30002df0f30500002fd7ce09630c4a07687694a689101e36c1611a30a950304317435049f58f56d21089756e5b1, 0x45343e31d23b0003e688376876989747b3dd86e1af5a41e523b00005b12423b11b53d11b00039d6893a43bb3c14ab35b37e38860735b0005bc5be36e4ab0003e600d43573923657d0583550003e612651602712333000d3063550582da57d739, 0x410003e63d57687693e540b70c89739233547d47b24933000d2ab2273f42862b231643d72638808004147722700039022726723b21d2270003d53e67687693e540b70c8832ce39d68947b00d35b51987a2ea11b23b4814804234ab3892e62d5, 0xc7cb76247b47d71a71b71d71e7203e540b68302712333005857d73956d20420357e70c3ef2275e331623b26709d7263880804814804231ac0bd0881050812270003d57687693e540b70c3f404145643d29e23b00047d47b726388080041477, 0x3e540b0271232493305382272360a952a56d57d2fa6d488320420343355170c87a26c3ef5195ae2e910427a18d0411af47e7241040003d53e612651600d4350f376876929c69b3906a366d2816e839d6783986af8573922466d783539100281c, 0x43d11064328e60205e0003d53e67687693e540b70c3f047b24912600d3f40413fb47e47f18b38935c3e748108034d7255c04560a80667490410003d53e612651600d4350f376876929c69b3906a366d2816e839d6783986af6898573927cb762, 0x20304105e0003d57687693e540b70c47b47d71a71b71d71e7206836ec1263ef16a3f004105e7263880804814801ac0bd47748b4570810880410006ec16a3a568347e47f09d72438935c3e72827404810803d642234d10672505e40148c4021aa, 0x47f1ea0ee0003d53e63e540b70c00d4353ef16952853d05887a0615795191063d61ac0ce0bd0ee4c50660003e612651612333002776876935556d00d4350f329c69b3906a366d2816e839d6783986af83539100200185738e24681c00c104204, 0x89788305e5131660661db5de0825e061829905e0003653634810820003d51265133a547b76876947d71a71b71d71e7203e540b70c0660ee3f016a47a1ac0ce0bd0d17243dd4c64814800810821530884534061be06600047b21a0d108072647e, 0x8925f807d7cb76253d51887a0bd00007602712356d5de8920880003e612651600d4350f36836ec6e802712333047b76876929c69b7cb81c83539076233500c3910020018576d72466a366d28139238e3a539d6be6a168967839867a6af35556d, 0x12633065030669b7cb8576d72462818353907623353923910020016a366d53d38e3a539d87a6a16be0a60482fb49752a1ff14974046d05d0a600068946846b61652814946d05d2e12f274063f6181ff0a648a0a60003e609307600d43502736d, 0x52814946d2e12f26200ce0003e646846b2491260482fb49752a1ff14974046d05d0bd00007d1c35740a60003e612651600d4350f302712333005e07609308873919435557d0bd6500a630600c81c05e0003e646846b6836ec6e800d435123249, 0x3e605e12651600d4350f36836ec02712333072c47d07609308873919457d0a669b7cb81c8576d724628183539076233525600c3923910020016a353d38e3a587a6a16be5180bd0ce8920a60005285c23450ce31645643d28e0ce00046846b616, 0xa629c35569b7cb81c85724628156d08883539076200c39289788347b3910020016a366d34738e39d47e47f68967872438939848167a6af34d0bd1413d13ca1e91ec06604118d5380010003e647b8830271232493305de36e86e5c32560bd000, 0x48b0ce0003e624912682b7ef82c1b40a682d5852227545400bd00079582e7907917930a60006c882806600084382605e0008438250410006c882300c0003e687a1941092972ea5300020003e612651602712324933000d4350f36e86ec68305e, 0x46872c47d72b72e72f7307317327337347536f11cf69b6da82182200c04105e06682982a87a73957d1941893926de0f378c00d0bd2fd7900ce5951b40d17545450bd00056d7398352542225b54391c45745882a83154400d100012600d062081, 0x6da3926de69b8355fd7c43350f378c00d8567c57907c67be7bf01b0ce5950d17547557560ee5741042a70ce00056d7395745882a83154401040001c419f5b560d2350ee0003e60017f701812651676212333002701788951320256d109518002, 0x46847d1cf6f10bd5300ce04829848906240c4391040ee0010003e60bd0017f701812651676212333002701788951320256d10951800246872c47d72b72e72f7307317327337347536f11cf87a73957d6e27c27e57e87e96bb7b87b97ba7bc189, 0x5df4c87031216a936b3a40e501313f3926be0e900066138c0e90d10005b15ae6d90ce00017435056d21000156e0bd0003e612633000d5161230270010177f76da0188890f369b3927623355138356de20218956d73910919457d51887a00272c, 0x48e6084e13250ee0000962fd7ce30c4a07687694a689101e04374b36c1610a95030bd4a835249056674d0ce8974b50d10e95161220e90000962fd01e16136c04330c4a07687690a95030bd7ce4a68914a83524de49027312356e47b74b0a8, 0x7687698970585280960002fd7ce01e12109630c36c4a07687694a689104374b0500e90584b544e0d66a90d14f94e158204300036c4b544e21039d3a401346e67e6890ee0277624f50d63250b348a0d60002df0d60d600057d2ce4b40d64f90d6]
private def sub_c_0_4 : List Nat := [0x76876988d1a34a25af0e900001e0d61a376903d7687332a67348576d773539253b7540e90005295270400d600035249f4df0d100001e00d74b89144d0960d144e18f58c5150960003e611b0d100001e74b44d89158f58351821044e10553913b, 0x47b76865965a3500b35902b876988d1a35ae52989704829908a3f456f62f0530744535d107b0a46856616fb39e0530000c60a40a40002df05305300019149027317435004956e0ee0007ce09601e89144d53d49835249f0d14dc2630e913b58c, 0x460744535ce06f09a6af6f30e40460002df04604600012510b0e707b0d60003e607b07b00005b76407b00001e4990ee1914903522730c74a17ce09649853d1680534a50d61a37697681c832d75f05300001e53d1097520e37ce12302709356e, 0x7686597037691791a371b52850271d89704872d56f08a73607577438204600044e3df05456f0530007ce0960c70e36ec01e0e94994a12733524901910ee0537625394a51680d647b76865965a5902b87691a35030ce52704888d08a3f456e62f, 0x1383a401309c0002fd0430dc04657800d0347ce01e58258326d27505386257789b0a70fb47b7687030277622b876975d1a36dc59d06f89720c50a75206f0000271237392975ed62e33006f0007ce01e09604658258356626d49989105348e13b, 0x483e12bb2be6a33a046d46a35f3a56686b12e10f31a76db15916354e04300059f59e3070f300057800d03401e47b76865965a7030512b876947e1ee09c1791a35ee70b71b29704871d5d908a72d0757363820e900070365a47e1ee6db75d09c, 0x16a00001e16816800002757850333d1a316800061d61a3201210000170f311b0007fa06f79e0f30006e86832812462f804306f0006836ec2fd7ce6b701e0430e30dc04603457800d06f0e957714313469b85569d85746846b43210a3903913da, 0x81f1921428a218b00039216a7cb7097ce7c001984e6ed0a77006c76ff6e36832c700d0ef1ce0bb7a785387777077e7103936af6820698381651f67650e57011f870a41c41118934043a2b02d32cb4f918900001a41c45331c18900078a79d, 0x6a76b939a14d00067e1ce6ba6a839b66a1ce00027e3835be1ce0008698401f21f300f8381b40003e845343a1af10170a46f1f65908554811a71af00062f3e145759047b1a78551f67650e52a145e42112c2503f61af00081f2bc4e201e18b1a7, 0x6ea70186285469d39085384001010101a02e32a47b45f47e5903ec1c743e0ad4810745931547117072d824b2574432ac14d7f47eb7ef7957ee8567ed7ec38a2ae1376893b80e32c92961ff0001547075901ce3c32d50506ba6a874b1265d614d, 0x2d822e3f96565922a343b4431c55d50290fe21d7072277837b615536d5c85982fe21d0004223f81552270005907650e570142c7b409424e23070741c1131ef4490940003db09409400045d4444112a31995922030008577cb6e27c276e7e87e9, 0x2e01a4535787063da45d1a06dd11d09f0267056e07cb41f21d3e37112d923159343b6563ec5d546a2ad4432366c73c133730862521d0003b83312fe6242360008401013da45d1a002670585769d8628541f67650e57011b47cb02e01a41f453, 0x1991ef6565924632a32a444302923623b08127b4e31910810007053da1010810ac0556260810002df0ac0ac0007b25c923b0003c333b30e6262360003908538576ea7f47ef7958568400101010158541f67650e569d8627011b40300623141ff, 0x6a839b08100085769d8628408541f67650e57011b439003001501010102e01a41f4530623141ff57811c6e06dd70611d3da70509f53e45d5901971a020309421d08141c55a3ec59371102802912d7070280000261013da45d70502e01a41f453, 0x53e32a2070ac00069d8628408541f67650e57011b47cb39003001501010101a02e85784c85c6ea7da7b97e47ba7cc7bb7e70286da57832a47b45f47e5901c70ad4810741547072570810280000816a47f40810008538788607271ce3b13c3678, 0x2021fe4c92360006ac8403913906af2cc76321d5f635463c5f922921d0002b92262905f959635421d00084039139086f66a20367a3b186a20700066179c6918467f46662030000e51134491541ff0008627cb01501010101a02e59004d47b, 0x13f5f90630003ec70c3908533928780e586269d84039101010102e66c20721d6e86ec3d46d739d0cc3a56be6ad4c739820151702713f5f92070003ec70c39085339287801010101a02e7b369e5cb67e21d85a0d96890e32365141678894a421d, 0x1024b03010102e01a4530283926da7fa79e0635783908538788628408541f67650e57011b439141f70543e4744681701c53ec03311017c59370c7084754017111a02d84432ac2076ea6e86ec3d46d766d39d0cc3a56be6ad4c7398201517027, 0xcc6ba0ac0003a23b66a70cc0007f46666a47ef78f3c16a20ac00039239066566a7921377ab6b506300084003001010102e01a41f45369d8548621f67650e57011b40283926da7fa57879e0ac7051700331104751ff77c70706302800069d257, 0x1010143e70577c4683ec5937112d824b44302e01a17011044922e45341f03347546039081f6ed7fd39286c26e6ea8538402ac19214d7f47ef7958560630ac3b86c727937d3c15bd06300039226e6ea7f47ef6896781370ac3c16cf39b6c7, 0x3ec42970c3ef1973fa0ac28213f00042e3fd1550ac0001af7031a769b85569d0281f61f47650e570106300003001501010102e84039002881f6ed2bc0a73065787fd7c739286c06226e32a87047b47e1f65907650e54744811c5154063707028, 0x7101f583383421d57b78b1a91d159623600046804e29054721d0007a07cf84920700022e26e6ea14d1ce1af1ff0002d83c32d505027b1af0006667f414d0003c502402400070169b69d1f40283e845343a3e162f2a11104053f646c45745e250, 0x15b71006a00069b46819e0a72bc66e39115b1f566f21d57b78b1a91d159615b0002562632904b35d206a06a00059660a1ae26300035e6a14c73c20954a36e62560000c609509500078b1a91d259623b00069b46819e0a72bc8a22ac00466f830, 0x4a947470802869b2bc03006277c4604683ec59371169f2ae70c17c4010244631547071ff1f82d824b4431ed76511022e19e81f6ed8772c78715783060a701584c6ea7da32a14d7e48607cc7e720766085813726879b7a67a885123623b06a66e, 0x2e01a41f45370545743e47446877c4601703ec19e03317c59370c7084754017111ed4a90242d82ae76546315470724b44306a6e86ec0133a435a2666ee5962c01aa15b4b306a0000c603e15b00001010143e02e01a45745341f705170033475, 0x48170519e47e8715780a706a1c61c513334a7650040091108307101f58331ff84c6ea7da14d7e48607cc7e720766f21d83457b2021a954716788933d06a0006e801339c3a46b468e6cc6ee3b939a6b31ff00001003006202869b0a72bc69f101, 0x20757b6011d20090007aa39620700003002869b81f3062bc6ed0150101018772c718b47b59047448106a1ed0e506a00001010101502869b2bc03081f3066ed8772c718b47b59043e69f02e01a45f0ad3ec5937112ae47445341f09f03370870c, 0x79b7a67a885100923b1d221d03e2630956626a038d0090002df03e03e0000c603e03e00003f03e6e603e0000ef1f52ea5831e459921d0004b648a10b1f50004874b304e1d20006ea14d69085d69b0a71c534413334a00466f34621d0097101f5, 0x10101502869b2bc03081f30618b47b59043e69f02e01a45f0ad3ec5937112ae0741ed0e515370c70540145341f09f03370847e15470776511005f19e84587170106a0625780a784c85c6ea7da7b914d7e47ba8607cc7bb7e785e69085d137268, 0x3e03f21d0090006ec6e884587103f67979179379553c69279a38d6c539e6eb39c3946b403f0006ec6e869f2ae5901af1ce03f8386d31653912ac2923a435a6a96ee5f62c003f00038d39334e69224185d03f0001c534400424171003e000010, 0x90197a72c771031c85377041c1f86820090001ed0e576570106a01003006202869b81f5783060a72bc69f01510102e01a41f45318b47b45f47e09f5903ec19e15403311043e0ad59370770807471124b2d82ae4430096e80cd6616eb6a31f8, 0xe57012ac2ad1f843b44b4fd44a3e82d12d344743f7214421e870541c12d77c70724b03e0003923e71890631ed7650e570a70115313f1a747b47e5901e845700962f3e845300900006a02869b81f6ed69f03001010102e01a4531ed7650e5701, 0x46d5933ec06a00046777906300045743e3da62f46877c1703ec15159347571122e43143025003f00000976639281f6ed0a701e00d3061a71927ce7c00191897c72c707d7006ff40a69f68476f8538777700ef0bb7a77103936828381651f6765, 0x45343a13f62f2a112c45e0090003e813770a45345762f1370003e800d0e576576603f10147740c41812c77176d3e145871406a1303fb23e19732a3f55781101516e00cd44b2d844212d4097071370004654662a30cd00042376d22e713063712, 0x83801031502800000982f0068547a981f6ed2bc0a787000d00730657821c47b65a47e7037665901ed7650e570a7014571f81e83da62f70817045312a00900039200903e69b7cb85569d8628578691f68387650e51f27011f40283e813740a70a, 0x2ce20c1a700002774c49f35274f22952f1890000543df1230275ec14d0006597030511ed13f00069b86911b85469d8557cb1686da0098380283143151f417f3dc6db41a11323a31918147670144143c10d1543f442229e03e00069b869855314, 0x60018c1261085051080001d281d1d20001d21d20001d21d20005cf1d27fa1d20005cf81b1d20000c11ce0c100081f80c1ce00049f3520543df03400d1a301e74f1895af5ec88d1231a77cb89b0a71af4691a70003052212bc5431af0000543df, 0x3203200044d89150650a0b321d00000d1a301e5af2fa24a62b1f800058258326d0531a700003414d1a749f35244e00d0c16ed1d289b0a71af10853446989144d0b350a18c00000d1a301e81e2c76ec8668672538773a735d3871cc5c02745db, 0x5ee59008d5341815075732132ab21f58b2394417052373f408d00065a47e7031ee6db15447644d21d08d18108d00065a47e7031ee6db15447b5ee5905241a14023da70519f0324063f00103bf49116216008d0706c108d0000c6070070000047, 0x4bb56e2360003302e832462823600001e14365a47e7030511ee6db1544763dc13f65903400d1a36b744e3df05435249f14d18c69b7cb69d7fa1a779e1f888d2296d956d4bb08d15985732089818c00056d4bb65a47e7031ee6db1544763dc47b, 0x6d92297fa79e69d69b01e14305165a47e7031ee6db13f03400d1a36b71234bb62e89729720c58208d15985732089808d00000d1a301e17404958f23b5ec2975b162b6d923b0000491743302365ed62c74f23b0003243302292e823644f1b774f, 0x27362c62832008d0007fa79e06f7cb18c03400d1a301e23b08d2735660ce2fa2972b56283243205ec62c22908d0007fa79e06f7cb18c00d1a301e08d2365af5ae2fa08d0007cb03400d1a31f82296d908d5ec7392975ed62e33508d0007cb1f8, 0x74f1cc38759f14500017400d1a301e58f1455b162b6d433062c14500058f04917400d1a32fa29762c14533014500081e24135023b25600000d1a301e5ae2fa2b55af27362c62832024100018c00d1a301e7fa79e06f08d35088d5ae2fa2b55af, 0x1e1cc5d932b59c59e14768837c3646ba67d38e14700075200d8658771471cc5d926800019149027330522156526600000d0a71a301e1455ae2fa8975af27349062c12350650789114500000d0a70c11d26ed1a301e0ee1452c71082538773a7, 0xc11d26ed18c01e14365a47e7030511ee6db1544763dc6590341a32566e86831453505ae2fa2975af27362c1232665337522682c75664bb5f029914727509c1387d126e14500035000d1a301e5d932b59c1d76b36b937027500075200d1a36b7, 0x6836e865a47e7031ee6db09c1387d126e09c0005060fb8970ce2680002565ec7392975ed62e3352560001234bb50662e89725600022988d00d0a76ed1a37521091472685ec4692c72214bb2151470000271237521095ec14700000d08d0a789b, 0x1e00d1a318c08d89b0a714588d03414370365a47e0511ee6db1472687621232296d925623684547b6b70ce58326d50a09c1cc32b59d5d814013839238e87867737209c0006b46ba37113800005170300d09c59d5d86121de6b36c636309c000, 0x346b700d09c7ce81e7c72c76836e967385325387777077e3a72621cc6af3870692be4de09809c00003401e14370365a47e0511ee6db08d89b14514722988d00d0a718c1a36d92563302681235ed74c09c01628522113809c0003e622c138000, 0x65a70347e0511ee3dc6db15447618c08d0c16ed1d289b0a714588d22909c1740ee14758f6d95b12fa2970165ec2852213305255ed74c08d00000d1a301e2c71082538773a774f1cc38759f14700008d0c11d26ed18c01e14305165a47e70347b, 0x1a308d18c5031234bb1475276d91de2007fa06f79e20000000d1a30a707d2152000003208981de0005025030a91451231745276d914720c10b58252918c0001741233df7525391470005ed5ec33014500026d20009c00000d1a301e034143659, 0x56d62b8970f30005030a933075256e53d1b744d52a20000001e00d1a308d09c18c50250320022c3303df7525282fa62c88d2360f30a707d0160f300000d1a31f821522c00088d6d956d62e89721500000d1a362b1f82fa27362c1f800001e00d, 0x35088d52759c13c08d00088e33647b0801d413c1ac3dd48013e1d63f013c0007cb6ed2c72533a738700d8771cc0a70c11d207d8a22bb1081080007fd21522c00039239086c26e21500000d1a301e08d50250309c0f317435049f0ee58f200215, 0x33562b89889729729956f13e00081f0180171234bb32044f6271262730f31080006d46d952f0f300000d01e6b71a308d0a95030f316a7cb7ce84e6ed0a71d822c2c765965a70347e05167325374a8773a71ee1cc3873dc6db274154476108574, 0x1d41234bb32056b29962e3df75252e13e00062b33032462c1b774f56c1d400088d35081f01801710813e3241201ae62b4fb2fa62c13e0003501080171fe88d81f01813e62c44f1b774f6d426d12556c04e22652c13e00081f0180b388d017330, 0x26d12525656d1090545301d400021044e56e53074f16762852c1ae25600089729756d1de0001d417410810800081f0180172902e82b51a91d41231744bb3201d61de2ea29956b1d40003df75252e1d600081f01801735088d1fe0b313e2902b5, 0x100e53171f741a13e00013e1081d425610800025604926833062b1de25600025604962c1b774f56e2680002562fa89729762c33012627356d52f02725600062b3301d662c0271b774f56e2560001081d413e81f0180172296d92361de62e335, 0x6e02680177cb5a952f17d44d5371603ef1fc1a525d4531ca65a2752790004322be2bb2402750006da6dd39226800085469d85569b61c54913e2560002290270493ec70c3f085469d8557cb69b12627333589f52f0f313e2fa6201d400011815d, 0x89f27974c1ae5ea1d400002704908d6da00900d0a769b1f13ec70c3f010819d28d8698388626e02680177cb27952135217d5391603ef1fc1a525d4531ca65a27527900022902704908d6da00900d0a769b1f13ec70c3f010819d28d869838862, 0x1f128d70c3f05ea1d43201d400022961d02700d08d62c0a701728d69b85569d85420b13e54a89174c5ea3241201d41d400022908d01720b00d0a77cb2c30276da00969b1f13ec70c3f010819d28d85469d8551d42562fa2972b561d5f013e26d, 0x3761c85672920007b732a37628e00001e7b737602657813427527b00065a70347e2791821f77070e515427900065a47e7033dc6db1131541814762790000270492295222dd11b20b69b3ec22854a1268915498972b512103e00d08d6da108009, 0x2965c636d3575bf31e2262987af07629c32d5390262960005ff6002ce29c0001912731ae2265dd29800058f5825660617af07635148e5c002636d5ff6054792960007b737626d1ae22678b0610610003e687a06156b06100013b01e7b728e2c4, 0x47031a23c47442c34d25b42b2a60007b737601e27b2922a658258326d48e05327b00001e27b28e1c87b73762a63780e735f2b053d32d1675c253731e2a600035249f5c32b000001e27b28e1c87b737629635249f20584b5bf53713a2a6000, 0x8b47234a45543c2a12c900062f3e14052cb00065934185469d45743e76c1352c070531108608b45647534a2c90004614003e13122c00864622a54560b22c00005946360b20b20003e12a20864422c00002a631b23e42c25a23c43046f34d2a6, 0x29f65e43e11f2e900022e43e44b11f2d13da4053e12d522f40d1991973f32e900041f3f51352d500043028222e42f43e44b34a11f44c2d10cd3da2d300047a3c72d100065934169b86983811e31b34285469d31a11c2c934d13945343a2cb086, 0x34169b34286983831b11e2c945246f2d334d13542c2e93da65645776d11f3e12d52f240d1971993f32c900022f23144b2f200045208b2d13c747111f15f6c91eb4571bc41c2e900065934185469d45243946f34d1352d32e92d30002e96563da, 0x2a632a2c947045443b31a11c47434d1392d311d2d101a2d54603da6562e93e330734a3083ef30c42c42d2832a600022e19641130c00019925d41119722e42c30800046046374230700022f23142c4111991963ef2e900045343a2a02d3000659, 0x34a42d31c0002c965934185469d2e93cc65e3d612b1fc1ca3cd7464462d844934a30830e00030842062145542124e30800028324d4214546213080003cc24f3d63cd1fc12b7442e900043a40d1ca2c900065934169b34286983885469d7cb00d, 0xb24114464492d83310000176da6593418626e03926dd2a669b34231c47443e3251ca44633122e42b31c00043a44624d22e42c3310003d640d3e83250000176da6593418626e03926dd2a669b34285469d34d1cd87f41122e2d842c42b449283, 0x6593418626e03926dd2a64dd7fc69b34285469d2c930e31c3313373d677d1fc1ca41141b44641f2d834044941c34a1be4552c90003e83d202e41f3370002c93313e83d245443b47402e4601cd3da25d5921c02a37653310002c93d63081fc1ca, 0x2a234a46546662135400023419c25241035400045277c24c3450003cd30e1117441cd1f94744573401292a247541f0b215131c3f73313ec70c5933f03f140219a29f42c71133b00046846a31133100063645031c00043e4111cd30e0000176da, 0x31c3c75921ca2a246346027635400030e2313e83d245443b47402e4602d91cd3da76525d5921c035400033b3cc33733b00065934169b34285469d3cd33b12b74465e1f91cd34527635433b00035444b2d944c0b2456422252354000354427422, 0x41e46133f24c62165e4621280b24024721ca1513c735400065934169b34233b35433b0003543cc24f30865e0b212b31c3c71fc1ca74635a2764614602e72a043d4472d83540004634564640862a043944a2d835a00030e23135430865e0b2111, 0x46f33f45634a35e1cd7473633540003634206212a045543b08b36300028322f42143b1be2a108b40f36300035a2f224c42c35e00065934169b34233b35427685469d34d1ca7471f941633f45634a35a2f224c42c35b00043043128335a000452, 0x3ef4211be2a17652d300074736336300042c42d28335e00044a4472d835b00022f4204302d334d2d300033b65934169b34285469d35410145246f3da34d4232f223142c44b2822d942f44c34a35400033b65934169b34285469d35427635b453, 0x2d822e3dc3f915510e1113fd1953f03640e541c12c36400019b1be4213640003cd7447461113630004474482d935400033b65934169b34285469d35430e2312d344735b2d834a35e35a34d1cd45376c3f915510e1113633dc3e1707420195283, 0x46546622e62142c42d10147047125036b00044b44c2d936400035445342b46f01a3ea3cd36424c65e11144b44c2d901a00030e45776c3640001cd36310101a36401a0001cd10162f30e2d822e3dc3f915510e1113fd1953ef77d36436400062f, 0x3543643872d836b35b41f43d29f2d945241e43c08633f22e02e4304312503540003642a246546631238700042b42e46f47224b37000065934185469d69b34a35401a34d36436b29f45241e46146222e62143043110102e47525001a000457423, 0x33f0003db48d30e0002c04524394161f93633da42328242229e1bb3dc2c00003543702c045643d41930e2a51c243e3631012c000045742324c30e00024b08633f70742f42270530e4571272a52c035b3dc15111110f1c20e54763f319a2c0000, 0x34169b8623970176da4dd6e03923427fc6dd2a62c933b2d301a37034d1ca2c00140002c041e42c33f2c000033f70508627645633f0003543704394161f93633da4574234653e13f51510e547619a33f29e42745b25233f00044a43d10f30e3f3, 0x7ce69f6e98537707a72a63928017ff2a60006bf80238f6822a60002dd7cb2c385469d2290270495221d46d42fa5491d627932d2a66165a24bb05307b6f11d400011b27b8557cb35f35163e01401a64828d2a60002c320b5ff01a000391014659, 0x6d45a420552c1a92c919d33b10833f00086983817d2d353733b0001f11f215f2d300015f31a11c3f016011e3ef41b1fc15f00041711e31b3f041615f1fc3f315f0002fc57a0262c900032d07b6f135f0535a22c000079e2687fa6ed5777c72c7, 0x52f49056634219d1085562d33540000d61671092fc2c902678b58152c2ea34200032d89110975220b2c32290270492c04bb26d61635f33f22852f3524905a42ea3422fc2c902620258133f00019d17d5ae34200027b6da32d0d62a61671b774f, 0x6e01080091f159338a32d5a45a235f39700047b76a5903dc3884cd38a0001013cc23f4233da62f45838800035b6e03643700008696da2681088382d336400008d57835b00089120b2c38692290270492792a627b6da6e083833f2fa8972b5228, 0x11b20b86285469d8557cb69b02704989135453253449019156639700d2fc5786da6e00092c947b65a70376a59047e3dc6db5ee1131541a14023da45740611f2c90001670d62c953178b2c90008912290270493ec19d3705565036d42fa01e6da, 0x69d7cb0270492791da53344e1a753218912644d3bb53112018900065a47e47b59070311b20b85469d7cb69b1686da00976a3dc6db5ee1131541a140219f70502840c5e22ab3bb00000d08d19d10839700022902704944e89752e3540001d42dd, 0x1541c65d62892204223e500020b2c33bb33556f3d56f13575e03d50000535dc6f13d50002290270491ae20578b3bb52e1262732fa52f3d100020b1da56c5dd88c3bb00020b2290491cf35156c1931da0003e61931930001d43972c92dd11b854, 0x2a633b52c1a957a5130263fd0002dd11b1ae12032069b86918927b6da8380098626e02a61d43972c985469d8557cb0273ec44d14b53103e33b3e51821a21f71f44227650e570c3f01c711265140e88e11e5151c70003dc6db1131811a1476421, 0x33b0001250e75e056f3572ea5a01c70002dd11b32486218927b6e01d43972c920b7cb2c385469d85569b2290270490543521a71c753252f0f303e1b73fd1250e75e05e736d3e51821a21f77074227650e521f28815442103e0001ae12027b6da, 0x1d63523d503e12633552f56f1b70b33e519d2d35553d500032f57a0263e50002dd86211b18927b6e01d43972c97cb2c385569b2290270493241201ae03e52e5332972b533b03e00033b58326d56f33b00027b6da2a61c733b52c2ea581518026, 0x2ea6d43e55563700265813e500028d19d5813e500007f2dd86227b6e07cb2c385569b0270493301262733350f353456f33b5836f113a5a033b0002c907f2dd69b86911b18927b6da8388626e02a61d439720b7cb2c38552290270492b51a952e, 0x2290270492852215221890000490272287cb11b21d20b52f2734905071fe50556c12007f0002c93541892dd11b3d13d503e03e0002c907f2dd11b18927b1d439720b8628557cb69b33b03e1da3e503e0002c32290275dd14b3785dc26d5a0, 0x1fe50512056c56b3351d400028a03e22902704907f89154a52f4905071d411b1fe16750507f00081f01e08d2da5785031d400028a03e1d422902704954935452e07f35281f01e2da5af07f0008972fa22902707f81f01e08d1893065782481d4, 0x2fc2100810007da7cc7e433b00065a47e70385469d0ff1ee7650e50fe2c90003dc6db0ff0ff00081f89b8a78a201e24807f00028a02703e07f81f18901e08d57824830603e00007f1b728a03e0277cb11b2c320b1d489121d35407f0005070b3, 0x66c1140960a80505fe03600011b27b65a47e85485570365934947b5901a305808d57801e7cb85c7b97ba7bb33b7e76ea84c84569b39069d3ec1ee1e80e570a59302811915e4570ad43e67487841870703a71122e23709608166c0dc36c4a64b5, 0x810007b73761a720549f3522c484b12674c14b53712004e13a5dd05000002703e07f11b6ea69b86939086285469d8557cb28a01e08d7fa57827b79e50347b65965a7031a35903492c92480813dc6db11311a1ed41a3e831511845309e2cb036, 0x3970000362686da02703e07f11b20b7cb28a0495030812c923724836c00069b86983869d85547b65a47e23776a1e813f02823700070365a6593dc6db11311a1ed41a3e831545341900d1a523700005053956848e1670d62734905371ae78b56c, 0x1da00056f6f15dc5e03574290002c30e175232d40b4bb5e056f6f140b00032d89175222902704958888e6166502fa01452f5c235240b0002c32290498973543e52c03354bb5893fd0003e647c3e50003972102025713d5000576563213330565, 0x4012e41a64003f01621f93f343500020b2c30e128a3fd40b4333354bb5891fe88e56c32443537836d60565001440b0002290270496176512fa01452e2b04350002c30e11da32432056f5880b343300020b2c30e128a4293301da5dd5dc378, 0x11500d10845f36c00003e02707f69b0366da36c1578698388626e04dd7fc26811b20b7cb2c38548550e128a2290493d50fa2c940b2104902131b75af58145f40b00045f4501a445f0007101584503f03da77d1a64053ef16245f000158435450, 0x2707f69b0366da1578698388626e04dd7fc26811b20b7cb2c38548550e128a28d45f00d1153d52c940b40b00040b2103fd40b0002c30e14335813354bb2130b358940b00002703e07f69b8690366da8388626e04dd7fc26885485536c15740b, 0xe128a22904940b1081153d50fa2c93fd4333354bb4611e688c1935883513245dd40b0003e61e61e60003fd4334bb33520b2c30e128a2295891fe88e56c3244616176512fa01461660035746100037836d6506050144610002103fd3fd00003e, 0x46c00040b03602703e07f11b20b7cb2c38550e128a2293d52c93fd4333354bb1251935894611fe88e28d56c32446455661714b40b0002fa4a261632d46400020b28a2290491e688c1935883513245dd19300003602703e07f11b20b7cb2c3855, 0x5f05e932447a00069b86983885469d85502831431547a2ab47c4703e746f33723d3370003cc3373370002195901e838843d41b47431970847c0004404392ac5901e844138831945743e45643d2a547a0008696da83828d2a82a7108314315440, 0x20246c00040b36c02703e07f69b8690366da8388626e026811b20b7cb2c369d8550e128a3ec0ff46c33700d10847a3355ea32447d70c1170fc4391c95d95db36d33700047c1a41843f447d00047c3f01861a63f647c0001180fd01540e47c000, 0x45370623c50333700003e02707f69b8620366da2686e036c40b33747b65a17923759047e71b10838871d02831445772d1e87773da7365ee77603600002703e07f11b20b7cb2c30e128a3373e046c2135832ea6f157178b1cf5a0337000576570, 0x69b86986285547b59065a0366da2686e010800983876a33745736c38831d41a50345311e11f2cb33700047b59065a03e42345730e38831d5034531582cb36c00065a47e47b0366da00976a5ee10817971b71d72d7367036593da62f3823f4, 0x1585832ea3f05a519f1a140240b00020b28a02740b2fc57a5151fe47d00020b28a22904944e8972025a857a19d40b00021021358136c00002708d5780581a31682103542fc1680005782c30e10271685812fc21316800033701e08d578503337, 0x362bc0a76ed8407c721540b47d00065a47e47b59003603e3ec69b7cb85569d85411b2793371686da26800976a3dc6db5ee11315e40b1f15934cd3cc4774531a53370008691686da83803600928d20b2c303e0e128a36c57a40b47d78b1a9581, 0x976a3dc6db5ee11315447d69f47f03a47d00003a1a345700d06703a00033765a47e47b03600976a5ee3dc6db11370315447d22904919e2bc81f6b71c659739203e89b01e5030274960986736797cd1686e804347f00081f03e89b01e5036b7, 0x1711b30633700003603e22902704947b70359033781f89b19e2bc01e6b750347d67403a4961680985971c61330e516800033781f47b59003e89b01e50347d67403a6b06b67021686e804316800033781f03e89b01e50365a47e47b590703036, 0x13e13e0008a769d85469b85513e13e00003e16847d6da3926de81f8626e003600985469d85569b4dd7fc0180172a615715845f3f01f43dc6db11315e40b4761814800007650e570115d1f470c3f047f00001e6b708d27b11b3378a219247d000, 0x2291f76db0ff15a15e47618140b19d1f113e48d47a3354bb5e261d3242fa61c40b0006da3926de81f8626e008e3e823e48d4a040a59045346f3e123c42842b25c48d0003884574a000008e3e86da3da48c77c23c48d0002df76b48c0000093f0, 0x8543ec69b8556da00947f1f76db3926de40b1084800182c301722902704948d2fa2b55561211264800001d65552c061c4bb48d00069d85531511a41a48000004902728a03e16847d81f01801720b48008128d2c385469d85569b6da2a60360e1, 0x40b00003e16847d81f85469d0363ec69b8556da00947f1f76db15e47615a40b1083926de8626e001720b01828a0270493f015808108e3e84801a14023da2e04a040648d22740a15545e47225125100015512e45648d00003e16847d81f03669d, 0x25100020b2c30e122904957803424147a3df4bb1f816800081f89b03e0000e128a3ec03e03616847d01781f6da01820b69b85569d8540092c347f1f76db15a15e4761812511f140b48002636c57a20278b1a95815832ea5a50360001a119f402, 0x7883f622759778902b28202f5aa36a61e4bb3205e102f0003d302f02f0003e602b02b00012402b02b00020b2c30e128a02627b6da1f136c57a20278b1a91cf5815832ea6f15a047d0006360b70b70000470b70b700069b8697cb3a08381686da, 0x6da00d1084501a44800001f41598693903910362290497cb8628572c309e20b15847d47b77865968c1c477a73847e73a48173b1e973c3f374774677f1521147803cd41441073d19863a08611a12e73e3f73fc43c74578641b6213d017f2ac400, 0x4a43204a84a96202ea58b56b20202f0008972b556f6192ea4a90002290270493301d62fa2b561a4a80002290270494a43301d661d2fa4a400048d2c30e122961c89756f5880b34a40002290270493354bb61d2fa1d661c48d00003e8626e0268, 0x4c24b300039103e2511587cb2c369b0e120b1686da1573f048011548d4a43204a84a96202ea58b56b2024ab00003e69b86986269d15915a09e15802f3f002f00003e7cb69b39069d15986226e16820b86909e15a85415e2c30e102f48011548d, 0x1f74ab6e80176ec68321585766b66d2816d75780346be3a539d00d6a16781a31fd3ba6af39e20e1f83301d662c2fa02f0006780367462b92c30e10274bb5f05e975232335441b4b33220e251e6f220e20e0006360e20e20000470e20e2000436]
private def sub_c_0_5 : List Nat := [0x19628270c20e3fe3f806d19a3d041f40242115106d00074732632320e41919663a5b02761bc40445e62132200041941608620e00000d1a32290270491f83301d662c2fa1f800039103e25115803669b69d0b73908628547cb22902704902f3f2, 0x1a61a840529100003621a3d63c774703e7cb2c369b39086269d0e128a2290270493ec6e80176ec68321585766b66d2816d701e5780347fa6be1593a539d00d79e6a16781a31fd1623ba65e6af1f84bb5f03301d63225ea44f2b92bf2912eb5b0, 0x22902704906d32432061c2fa61d12627352f06d00048d20b2c30e14a84a96202ea56f56b20206d00039103e2511587cb2c38628540360e102f1f621a7473c706d20b1682686e016229111548d4a43204a84a96202ea58b56b20202f00000d108, 0x1598540363ec7473c73d61fd16265e32244f2eb5b019670c3f111911040f2eb00000d1fa1fc7462b95e932341b41c08b2b900002f39103e25115886285469d7cb69b0361686da2686e015706d11500d1084804503f03f12761a615e4042bf000, 0x6e80176ec68321585766b66d2816d701e5780347fa6be1593a539d00d1f879e6a16781a34bb3ba5f06af3301d62fa5af4902b97473c72eb1fd1623f265e1f232244f5871aa1ab40502f0002290270491d633003e7cb4bb69b39039d67800d69d, 0xe122902704948d1aa44e8973541d62c05e76598a273869b66b4812813906a939d68967885a6af86e5e05a23651ab00036c5811aa0b37525151aa00056f0b35155168911aa0003910360e122902704903e69b7cb69d8623902c325115802f2bf, 0xf70006365940d00d000001701e5031a300d0580e10272c336c1ab30669d8573162b95810b35155168911ab00001e5031a36b703622902704944e8973545a88915163e547b65968c7384563d04214552392b90002c301701e5030581a36e8036, 0x2f3910360e128a2290270496e801701e6b75030b91a31ab7cb7ce6ed8a78a207f22c2c72bc6738668672538773a70d00f74ec2b61835393df3522bf5e85a906e2fa61c2eb0003521af4d22bf00000d89118374b6590387381830005946360f7, 0x6c88273260003260410410008438243260003238223230003233230003233230003233267fa32300081f82132600081f8203230002290270493228912fc4901b752f3220007b73762c320b0e10273545150b31fe51812556f56b324322000, 0x6360ca0ca0006360f20f200084679639b79867e67879a86d4a80004902731ae78b56c4a40007b73763263ba08144f00065973848147b68c47e1f91a40a17477441a51524003ba0000470a10a10001f91a41847471a5185424326000326066066, 0x7c276e7e87e985c7b97ba7bb6c47c46ea78c0b31fe56f56c1251ae53732670c4a92fd7f451c4ab0008698383923907c57be7c67908567bf01b51b8584a86b46ba0cc0f26b36c64b90ca4bc0d44d14a52552540370354254a90005940d40d4000, 0x4c700085807a4a849a4bc6b40ca4c20006ea78c7f482c7ef51f0a682d4b30007b737675256f1256e02686da1678916e27c276e7e87e985c7b97ba7bb6c47c46ea78c56c1ae53732670c4a92fd7f451c4a90006e02686da1678917527b73766e2, 0x4d14ce4c93a30d56c74c90006360d50d50004364d64ce0004364d03c20007e379485169b69d0b73908620d06a16a73c23bd6f96e567a0c886a4d14c90c40c80006360c40c40006ba6b43c33a366a4c90000c60c80c800001e81f6da86225a6e0, 0x69d0b73908620c849a3c24c94d43b76b46ba86a0cc0f22cc6c648f0d40c800081f69b3906da3926ba6b43b73a366a3b700069b69d0b73904ce6784d04d40d56c74d40003a30ca3c24d40004364d44d000039039b7926654ce00069b69d0b7390, 0x2fd7c57908565950864c253f2544c70c86a86a28593c30f267e66a48f0520c32cc6b36b985a3b63c26b40d50520004364d83c20005940c30c30008a769b86983849a4a105203703545c4011180520006360520520002fd7e37948516da39269b, 0x8552552543fb0c80003ec04902728a0e103602f2eb20b7b73762c306d8a769b86269d0b73228912295561a352f2733524905664ab6da4dd32300c04105e06682982a3926e02681677523906c47c478c56f4bb1254a978b1a953752c32670c4b3, 0x4902728a0e103602f20b2c306d8a769b86269d0b73228912295561a352f2733524905664ab6e02686da16775285453752c3262b51a970c5ab56c0c825417d32015d77c5715953fc27608623921f45643c0b221f00081f86269b8696da39209e, 0x3228912295561a352f2733524905664ab4a46e02686da75285478c79021f0d647b65968c7383ba4a132056c1a95a52393d045642223a0520004214552392390008a785470c5950864562763d04554021194a10002eb78c7907b73760522ea3ec, 0x2fd8566c47c47c53ec70c6da3921673907b73762c320b0360e128a2290270498920d60815a225417d35f77c53f5715a403504f85821b2ea4b84f94a80ca6b421f0002eb7b73760522ea3ec04902728a0e103602f20b2c306d8a769b86269d0b7, 0x82a44f70c0527f44a951c1fe05200070c4b34a900004902728a03602f2eb20b3228912295561a36da2687b737606d8a78626e044f52f4a456649035285469d69b2fd0528975a821f47b65968c7382393d045642223a05200020289778c3221a3, 0x37606d2c320b0e128a2290270492733525664a45a84ab21f47b65968c7382393d045642223a21f0007f451c4c90002eb16789102f3227b737606d8a786269b20b6ea03628a2290270493ec55652f1a34906da4dd2686e032300c04105e066829, 0x68c4ab5a844e2050533354bb12556c51b8584b91a74c26354b90002760554564b906b4b900063606b06b00047b68c47e6597382688a78540c823915d1503f13ef4ab1be4ab0003c73f51854ab0006ea8911673ec70c1fe4c93221a30360b77b7, 0x1181504173ef1fa11a00002f2eb3221a33ec70c0522fa1b71678917527b737606d8a786285469d69b2c320b6ea0360e128a2290270490b31fe4c921f53a4b92c088e32d4bb61621f00078c2fd8567906c47c47c56da3928a769b3907b737647b, 0x3926e026885884607a4a849a3b76b46ba0d00ca6896783c30f26a16a74f085a21b67a11a3bd25c4d707a0004364da11a0008a785465973811a2763d045540211911900047b68c47e6597388a769b8696da83826869d45663a08611a455621404, 0x32300c04105e06682982a4a92fd79070c59375269d0b739086253a07a47b6594ab68c7385a84a144e07a00078c2fd8567906c47c47c56da1677527b73763912c00d632d33526d61656c35f1ae5a463e44e01459560507a53f71122207a0006da, 0x75202f32206d2c320b0360e128a2290270491a321f1192c032d4bb26d61607a35f35178b1a95a021f0007528a785469d7b737607a3525665a80ca32d6165a435f07a00047b65968c7382393d045642223a0ca00078c8918a769b6da7b73764dd, 0x44f62b35f31431564821f21f0001f91c94701cb34c41b46f31d21f0002eb7b73760526d42fa1b716775202f32206d2c320b0360e128a2290270493ec70c21f50301e1192c00d64bb46455188e1a907a07a0003ec70c2eb7b73760526d42fa1b7, 0x7a0003f011810f40e07a00002f2eb3227b737606d8a786285469d69b2c320b03628a2290270498910522fa6d407a21f47b6590ca68c7385a847e4812c41e901e7477442681851523cd0520007528697b73762a627b2c032d6da6e04bb616838, 0x6e083844f70c11908107a77d1fc1851a521f3f07443cd36341f15d1181523f141745445108662145b4423b71eb3ca0004363b73b70003ca3d91522a54663b70001851a521f21f0003cd41f1501ea3f021f0007473c73d61a818807a1a6186428, 0x3d641618831d23d65e11143e44414f2ac4454ab0003cd10f63a08b15241f2a045445c45d7382764a140114f14f0003113d04624a10003153144173d900002f2eb3227b737606d8a769b86986285420b39103628a0270493ec1a36da4dd2687fc, 0x69b8548628693220523ca50355501e2fa2b56da4dd2687fc6e01088383143152355a95664a45a52ea4ab1f91f118474774474646c77d18541b3cd36331d23f43a43f1520fc4233f429f02f00086901e6da8383153142683d91f21fa46c7473c7, 0x43f31a41c4751eb3ca00010e2863f43ca00040e41b28731d31a45943f28628700001e81f86269b8696da39209e6e031431541b31d23f43f43a10e1523f442329f2eb00019e07f0520003910360e128a22902704902f2eb7b720b3762c306d8a7, 0x1e1a35033ca00032220b03628a0270493ca5031a381f6da86244f6e03ca0003227b73762c320b3910360e128a02704901e81f6da4dd7fc69b8548623921f11848696e009e44f1f910874774474677d1853cd3632eb3d528708b31b43a1523ca, 0x6e015748011531c0fa36c28947d46131c00085469d47b65968c73828863a43d4562892890007b73761f11f93d574774474677d11f41b08b31b41c28873841d1eb31c76c45e31c00063641d41d00004741d41d00045543c2882880003223ca268, 0x69b3f01f61a03f140115e2e040431c0007b73762c320b02f3910360e128a3ca03e16869b69d8542516da15815748011531c3d51f419f4016211a04023f215e25100028a0e103639102f20b7b73762c33ca03e69b8542511686da2684dd7fc862, 0x1251935894611fe88e0fa28456c32446455661714b0fa00069b86986285469d3ec25170c02f03631c15d3f11a11f61f73f740247d08b4557386592a627b6da6e08382db15810832231b20e1fc1981eb36343a31c00041741a08647d00085469d, 0x7b73761681a332228600069b86969d3ec70c59328927b6da8381931082db2dc77c4017111180fd2ab45944308619300086983831431540c2ab28645245968c62143d2e719300031c7b73762c320b02f0360e128a2290273d52893fd4333354bb, 0x6445c2510003ec25170c7b73762c320b02f0360e128a31c0fa19346c3e02135832ea57178b4335ac01e1081153221196f11cf5a00fa0000fa69b8698543ec25170c02f0362866da8382db2dc43343300040115d1184024593d008645c433000, 0x1f21f33f202f00001e03669b69d0b77cb2c30e128a2290270495035780341f84bb5f07521d63542fa5af49031c2894b04b20dd0dd0000470dd0dd00057800d0341c87b031c0002c30360e11a30582de2dc00d5782510960dc0eb4f92de000343, 0x3e000085581f6ed8407ff8010fa00002f85503e02707f0a732205281f6ed84069f0051ab38f2c77a78773930dd0006365940ba0ba00002739102f05269b7cb69d8620fa2153d40176ec8573a028124601e3a56a16a72de5030dd15857815900d, 0x58f4d53052212bc50f4930004934d12212bc4b910949c76249e0025824b14930004ed4f02c34b90000544930272c34f08a222149149300005444e4ba4ed0b38a222175910b5824934930008398384ab00083b83c4330006836a36eb39c39484f, 0x4d23524c20001444b90494d14d23521440004ee4ed7394b90003052bc54350f4f34b914458258326d17e1440003e617e17e00067a5bf5c626936f3cd5c315214474449c1ec3364c11440006363363360004364eb4b90006360ec0ec00049349f, 0x83e39643367a4ab1653910b938d6916cd6c50e237f4c90da09a0d36f46cb6f83864d53052212bc4f350f5c30d30004d45c33525664d54d500049f58f4d54d40000c60d30d30004930ec1444c90001448a22214c249f0ee4924948911440004d1, 0x1e22107d4d44d536e37a5c20540bf6034c90006360d70d70000470d70d700039c3b06a83860002150173927cd85757747b68365973848134b68c47e76876901e6ec8456766797913e07f27936a935c79553c39d3a439569a79a01339e83f6f3, 0x7cd57776876947b01e4d64d536e37a5c21710540fb4f00bf75810b29960365f65d4d80007cd3854d43052bc50f3850007cd6764d64d536e3850a85c26d835238d4cf6b35c42653850003052bc5434f35c25c336e4d600038c66157776876947b, 0x7ef79b3928603ae4e300057776876947b01e4d84d64d536e5c20544f02ce2c34854da4da0004340584da0004d43052bc50f4d80000173927cd85757747b68348134b65901e6a83a46ee6a966138c4c93851658384d84d43052bc50f385000392, 0x76947b01e0a719e2bc00d49257835249f4aa84b36e4ac59a4aa0006d42fa54d4ac00081f00d30644e3df05435249f60c5d42fa07d5a988d22957c4aa0006784e37e24aa3927cd4ac7177197286ec26e6a386c6a939837b6af39e37b0007a569e, 0x1e4c94d56a939838439d6f46f86f36f73b53850003923866c72150177cd85757747b68348134b65901e6ec84509a0c23857d64da8a22214c94d44d56a939636e39d67f5c217137b34844e3525344e389137b0004aa4844e30002fd7ce577768, 0x84b13d0008600d73463866c70d50db0177cd85757765973848147b68c47e76876901e2214d438536a3b56ee6a97a366104513d4ad1a374d4c984b38500049848a5834c900067639d3a46f46f30136a838d3c36b86f83b53b500022101757747b, 0x13d0ba0b968e00416534671083809a6cc1ff0be3747517585c21710fb13d0003920d38603866c70d50d70db2150177cd85757747b68365973848134b68c47e76876901e37b34639167f3854d84da36a3b56ee6a97a366104513d4ad1a374d4c9, 0x8575777687696ec6760ba0b968e0041657108386cc1ff0be39e37438c0f23b269937b00001e0d14de0490ee3740344f64f573937400001e4a64998913740003920d33866c78602150177cd85757747b68365973848134b68c47e01e6760d70d5, 0x3483b24de4ad58f0ee3585bf5c92603b20004de5c658f4ad0006a857765973847b68c01e3522d05c93535c026b4213d045607e24315664e3063b200063607e07e0000c60ea0ea0006ec0136a13943a539a3466612cc3a83850002150173927cd, 0x6c78570177cd57776876913d37b4930ed0f186021547b68365973848134b1656928383850be3743b20f20ea6917f267b3a867f0ea0000177cd8575776590a43866c786073848147b68c47e76876901e6ec3740f20a80ea6a867b3a46ee6a96a3, 0xf60f60000c60f60f60008606a839a7cd57747b7687693740a801e6d86cd3c43a173736a3aa2d06fc4de3730492b403405807d5024ed3b20006a88607cd6760a43bc3a86b838d6c63a170e36a2d026a4de3580ee5c05c92603850003920d3386, 0x65973848147b68c47e01e6ec6763740f20a86a87f23a467f6ee6a939a38c3853b238d3aa3682d04de0490ee5c92605c03582b403405807d5024ed2d00000a801e6c66b93a10f670e36a3aa2d06fb4de3730492b403405807d5024ed3aa000594, 0x65f0136c63a539a3a138c2cc6b93c43853b236e0a837a26a05435249f0bf4d24b92214ad0003b235249f5c33b20002f03aa58f0ee5b159f2fa3b20004d12214d63aa00036836a70e3850003866c78570177cd5777687694930ed3916910f1860, 0x2bc1af4b94f302749d49c89149c0003866cd8600177cd85757765973848147b68c47e6ec0f26a87f26d83a467f0f66ee36a39a3a17370f60003aa3525c30a84c22214d63aa0003928600177cd85757747b68334b76876965901e6ec67638d6b1, 0x8602150177cd85757747b68365973848134b68c47e76876901e13d37b4930f10ed0ea3916912d04ad49c04949f0ee4b90f20a80f66a83b25c90582602b45c03580ea0004b98a22214924948914b90000177cd85757747b01e3aa0f64c2305221, 0x13d00039149f01701e7cd58f5c68575777687696ec38113d6a939e39d6af6fc3963a93983b513d00049f01701e58f5c604938c3e037a67f2b413d05813d00059d2fa59f5660ee5c65c236113d0005940e60e60000c60e60e60003920d33866c7, 0x7cd85757747b0ea2b868365973848134b58f5c60d338621568c47e6ec8386cd13d1653912d03616af67f39e3e013d00068566139e2d00000173927cd85757747b0ea2b80d338621568365973848134b68c47e6ec8386cd1650e613d68566139e, 0x86021547e7687696763584dc2607a36eb8720136ee38d3936920a437f4e426909d3c718a3b20a74c04bd2134ad0004c54c62133b20000ba0b968e2d069237f37b00001701e3920be65f01359d3a42fa6a959f66138c37a35800049f01701e392, 0x47e76876901e6ec67649f58f0ee5c85c613d3584dc2607a36eb87201337b6ee38d3934ad6920d537f4e426909d3c718a3b20a74be4bd21313d00049f01701e3927cd85757747b0ea2b868365973848134b58f5c668c0d33865c80ee3500dc0c7, 0x3a487201338d0be3936926752692645c25c609a5664df2640006616853520d14dc0d509a2641714e40fb2640006616850a43625c21713520fb4dc4e42642690000173927cd85757747b0ea2b80d30dc0c73866c786021568365973848134b68c, 0x584344bc27c00001e4960344f54f92c33b20007ce57747b86001e16f2b34e136e58f5665c337b00001701e8577cd67658258356626d17e4d24df0ba0b50041ff7103580000d709a3462690006c70177cd85757765901e6ec6766612d06a96cd, 0x27c0dc2b824316f2b30cb00057747b68c6c70ed65985801e35309a0d15c82434dc4df26024300057765973847b68c01e2735664db5c626b3794213d045624365564f3062430007ce57776876965901e37b09a27c44e05449f3b202758c4f50b3, 0x7cd85757747b68365973848134b2150d38603860ea0c70dc2b813d26468c47e01e6ec5c22693585c637f36169236085867f3a46ee39a0cb2cc2430003911658388588603943463a484639c6c77ce57765947b0cb0ed68c7380be47e48134834b, 0x73848134b2150d38603860ea0c70dc2b813d2646c768c47e76876901e2430543520b50db0d70d52693461715c30fb1ff67a2cc37a0be0bf4e76030340b500004b3a86921ff0008571af35201701e6760d14d20b50ba1ff0047100b5000392017, 0xdd0006e82150b587126000013d0173927cd85757747b0ea2b80d30dc0c786021568365973848134b68c47e01e6760b53910b938d0133a43946ee6a967f39a38c6b96b33c40e63855c25c43521af2654cf0b50003920177cd85757747b683659, 0x2290490ba0dd83800326571009e1ab7ce2c76738668672533a70d00f71834ec5392b63df3522bf5e85a906e2fa61c0520006746da8408556ed7ff80171600400538f26500002f85503e02707f0a732284069f0360dd7107160fa3922607a7845, 0xb40b40008458777a739307f0006837107160fa3922607a784505200003602702f84085516569f07f03e0a73220520047107160fa3928387a726084502f00002f85503e02707f0a73226e881f01e5032bc6b70528a28a76ed1658400360e128a, 0xfa4aa0fa0003e60fa0fa0004924848830fa0002fd7ce57776876947b01e1090b60a95034855f807d0dd0001097522fd7ce01e03457832b5d936e0b60002fd79e7fa6ed7fd6ec6bc4e93466610653a86920650000bb0110b60b40050b40000c6, 0x3a0002fd7ce57776876947b01e0fa18303457889b32b4e336e89770b0fa0002fd7ce57776876901e50247b18344e3df35249f4e384b8a24a25d459f36e1830002fd01e7ce5777687695035020a95288974e38a27181231745391830003058a7, 0xbb0112f879e7fa6ed7fd7ff80171680303a38d8068088070110002fd6830437ce2f879e7fa57747b59076876903a0bb6ed7fd7ff8017160b465a47e0116590917036b701e00500438f34a8600657f23663830dd0fa0e92b85025036035f707d, 0x58229937c59e0b40000175777687690b41a310901e50304674d7514e784b58258375a0dd0000170de04604600010975201e00d5783064c909610b1250de5e74f907d0b400004338d6d56d13bc0430006d26d63bd0430002fd6b77ce33b683043, 0x460ef38d6c50460000175777687690b40dd0e94a60460460007687690171a365a47e70301e0345780e975d32b37c1d359e4e12ea2997590e900000d5784a60960de0dd00001757765a47e76876970301e1090b41a30dd0345780e975d4f932b, 0x7fd39286c26e0110008457f46ea6ec67979179379553c79a3e06a939e39d39583f6f383e39643304668667a1656963bc6917106d04ab0460007f46ea6ec67984579179379553c79a3e039e3a50176b72466833916956910433920bb7f269a7f5, 0x6a93c438c0bf00057776876901e5c23df0542bf0bf0d55de6030456460580450006760b98600177cd85757747b68c47e01e6ec3615c23522bf5c30db37a38c6a93963983b50dd0006ec6af67f39e3e00b40000117f46ea0177ca2466ed046390, 0xb50003ee0130130000113926767cd33b01768385701e57747b65968c73847e48134b2150d38603866c70ea0c70dc2b813d2640b58386cd1650e63910b90b40dd04536836a6b80bf0db2bf0e95c604500058258356626d4d217e0e90003b5737, 0x18313d0006c88141830006c881313d0006c88120fa00078a8438110ea00078a8438100dd0000c780f0c70000c70c70000c70c70001ce25e7fa0c70007fd7ff8017166da7ce8456b76b66957917937956910430bf00039100380338d806808807, 0x7fd7ff8010b571f0b97167687694930f16d238d0f649c04949f0ee4b90f60006746da7ce5776597386b76ed7fd7ff8010b571f0b947b01e0dc2b80e618338d6bd0d70e90e60000e949f58f5c60e90002bf0e95c60e90006c66b33ac18300013d, 0x7ff8017166ec6b72d00db6b66958170438188190430000456da7ce33b6ec2d085757701147b68c47e6ed7fd7ff8017160b43616593686b786038604b6c70e60f60db0d76be6bd38d0db0003866c70456746da7ce33b8575770116597386b76ed, 0x6da7ce33b01385757701147b68c47e6ed7fd7ff8017166597386ec6b701e6740b90b571f0bf8603866c738d6cd2d00b404304b6d137f3a80e66bd7f20d70f23aa04949f0ee4b90430000456da7ce33b8576ed7fd0c10c70dd0ea0fa13d815816, 0x2b80e95000961a30a95034f64ee07d0430006da7ce8456b66956967917937956916923bc0e60000431650456da7ce33b8576ed7fd7ff8017166ec83a4330c70db6b63e083e39683f0b40dd0006ec3866cd2d00b41ff0db00034683d0c7000045, 0x8406836e805200500438f07f8712600430e60137e78603937cf8490650520000456da7ce33b6b701e6740118576ed5777fd7ff47b76865980168c76973871647e4810130430040050ba0dd3930be0e68600650d78497f26916920f237f374, 0x5434f35ae5af2fa05200001e5783062480050000176b701e68302f03628a2290270498408551651892dd0528380037100050040ba0657d12533a70f74b24901b75af1a300d5783062480030006e816583883a4330c70037102658400db0e6065, 0x177fa79e7cb2c301e68303622904950357803431c1f86594bb73871f59c5da0820650000176b70360030b901e02f2290270496ed1892dd22c00500d1a35030340523054374913ed47b65973848150059c4c867367975e0b6533052000229049, 0xb35155168910030000170651a300d5780030528626ec39166b3a56a77cb69d8573a02812466a12de0582c302f0e122902704948d1aa8973541d66208916d454a07f00005269b3906e828100339166b6a939d6786898626ec3a56a16d72156be, 0x73b73c77f78073d73e7857860657874593d91a007f00031419f2e03d94561f663a4180650007b737658378b1cf6f15a00520000e10270176ec0033910527cb69d86285766b3a02812462c33a56a16a70651a30582de00d36c57807f3162b9581, 0x4594542e006573845c68c63a4710650003156211a03d91f419f41a2e70b60000037b737632216881f69b6da00d31486286939209e8553150e12c328a20b36c57a2025815831a985469d02f0362290270498913421d447b7780ca68c77a52273a, 0x5832ea05207f06d2890b65e75e132407f0007b73763351255e252c1200b600000328a20b0e17b73762c336c57a1a92025812ea0521fe32216881f86269b8696da39209e85469d85500d02f03622902704907f0ca50652206507f0003143150b6, 0x37b737658326d0be0c70000037b73762c30e12290270490530be8971da56f3240be0002c052e0be0000037b737603632216807f0b607f0000b60260b60006367290b60000037b737632216881f2c320b0360e128a36c57a20278b1a9581, 0x2840dd0000dd0030db7b73760b321307f02f28a3354bb1253bb58912017d5310ea0000037b73766f12ea2c30e15a035713a52c1250d65e03543241da0e60000030db7b73766f12132c320b28a1ae3d156c07b3350dd0007b73762ea1a90520db, 0x3760be1254bb33504902728a20b08107f2c302f2292fa8972b50ea89114b0f66173523515a10f600053550a17d0f60007b737652f55649019d1d40ea0000037b737606d04902728a07f03656920b0812c30e12290dd0e62b51d60ea2c05e7555, 0x28a1ae78b3bb0f60000037b737606d07f03656928a0dd0be3350ea1ae78b3bb0dd0000037b73760be12581f8626e085569b07f2c320b02f28a2290270490f60fa8911670ea5311b733f1d40ea00007f02f22902735455550a19d0fa0000037b7, 0x39209e85469d85507f0365690037b737620b02f28a2290270490810c70dd0be2130b30db0f646952219d0651080be00017d21b5710f60000c704902728a0037b737607f03656920b0812c302f0e12290be3350f60ea52217d21b46c0be000003, 0xe128a02704981f6da26869b85569d85486239286909e0be47b65968c47e06d2890dd3d50ca46c4690b30be0003ec0033ca70c07f0361f219d3f05031503ef3cd1850dd0000037b737602f03622902704952206d0ca06d00081f86269b8696da, 0x81f86269b8696da39209e85469d8552680037b73762c320b02f0360e128a02704947b65906d68c28947e0dd3d546c0ca0b34690dd0000037b737601e1682865030f600007f0030365690be01e2865030be00007f0365690037b73762c320b02f, 0x5310c700002f02704922950307f0dd0f61080fa17d5220c70032455342058910ea5550e62b50e60000f681f8550be0037b737602f2290270490e14692354613fd4901b721d52f0fa0000037b73762c320b02f28a0271e63e51d421d0e10000f6, 0x2290270490dd0c708144f0e617d2540e177c2db0ea54a5071b70c70000037b737602f02789121d3540ea0000c70dd07f02f22902704952219d0e14690e60000dd0c70f607f0037b737620b02f28a0270495031080fa17d0e63524a45331670d6, 0x1bb15c08c00076508c40f47308b08c00063608c08c00040f3d708c08c0000dd4533e83cc4740e10003e162f4650dd0000037b73762c320b02f28a2290270490ea1d44901b752f02f0000f681f8626e069b2686da07f0037b737620b02f03628a, 0x3d61701fc1627440e600008c43b44b44a2312d835a43042328324d76c2a52a24224560e640c4583da1bc74411111440308c00024b0864763da1513f44031270e60006592d922f08c43042f23128243e44c24f2524724561eb41919b1c14263f7, 0x1088382d303600079e2687fa02f0003ec0360037b737607f0be0f681f6da26869b85569d8548623928696e009e0c702f1f21f13642d370c19d3f006d1603ef3cd2d11a50e61852750030001361ca1390e60e60000e12d545330841d46308c276, 0x3f065947b85469d2d174668c73827645640363a08611443c41840c7141f719873f4143fc11206d0000a769b8698628557b73763ec2a627b0260366da6e01f18382d370c1f22753f01603ef1fc1ca1a54530e625d7440360008692a627b6da6e0, 0xa769b8698551f183859370c1f23f01603ef1ec74606d0be63a0c74551be0e600063a0864180c700045643d2762d877c7110be0000a769b8698628553ec1a36da2686e01f18382d359370c1f23f01603ef1fc1a506d3bf05107f0003f51703ef, 0x1be06d06d00010b5822995290e600004e07f07f00022629052607f0000366590a769b85586207f37073856947b7b73766ea78c3ec0e66da67487857871f32b0ea36e70b2fa2972b55d93303246280360006a47f40ea00065973848147b68c47e, 0x2ad41413d00069e7cf13900067e6783b112700008b63a41a0fa00047b68c47e6597380a786269d69b59370c06d3f10c74560be3d07464551fc3c715012a3f020e1b40f600065973848147b68c47e85469d8551f61f73f047d15008b3ef4551ec, 0x1681891ab1ab0007841ab1ab0003e61ab1ab0005cf81b7cb1a38792f05b126c2785c31ab00078c8786ea0ea12784c3673657a068969e37337916818959d1aa0002fa2b56391890003522055c01680005f45fa35636e5f815c00085469d8552ac, 0x73d73e5020a97fa69b39069d85c7b97ba7bb33b7e76ea78c84c0033ec6748780ea71f0f67271f41c40a11e97477441ea1520fa45543c3d045608678660919f12713913d15c3791aa5f835615c0007b737633b7e71396ea0ea1aa3791ab1aa000, 0xa786285469d85569b1b41f63dc6db11315c00027b65947b0a769b8698553ec68c73847e48115c1f183859370c1f206d3f00c71500be3ef7461ec06d00027b65973848147b68c47e7b73760a702f0361a30e607f77877a73a73b73c77f780, 0x4a44de4950c50c50002df0c50c50000751610750007181dd1471b40003db3de1ab00065a47e47b76a5ee0033ec59319f1aa00047b59070365a6598693f076a1533dc0e54cd3bf1013cc47740c43a2d82ab10f4151fc6748383d97181dd14719f, 0x56d4ba07306d0003e618e0c50002fa2b55520ad0005902b80480e363f07500027b76a85485565970334947b59065a69b39069d7b73760031013ea0ad43e4530741ab3e841a3171b40ff0750c52b80e36530740007b73764a68911672c45360ee, 0x37685c7b97ba7bb33b7e76ea78c84c00327b1a347b6591790a950271b71d72d73607f0e606d65a70327959008d47e34915c76a3dc6db5ee1541131aa1f140b6748780ea1392f87271275cb07438208a4570754a61618911672c40ad5980c51db, 0x8626e002f47b6590f65903e776a3dc4cd3cc4774531a508d0000a785569b86906d6da8381f21f18626e002f0367b73760a95020e610807305032d5280740003ec70c5930a702f69d85569b0030f619f0730000a702f03669b39085469d8557b7, 0x2e327622745742324f15c0003f002f47d0fa13d15c43c15c00073841d15c2e42e61a54657471cd15c00015c1293ef1701ca27646315c00020e4531ca15c0000ea16829648e0e753d13900013b5672c40ea0000a785569b8696da8381f21f1593, 0x3f085469d85569b1f71813dc6db13d4762ab17c18e40c41371143c3ff21e15359042c18e00012d12c41a18e00085469d85569b47f0ff1f71820000a769b1f18558698381f23f002f85469d15c1f73f115d17c5233ef3cd2d11821ca1a5453170, 0x35736d13915c18274f2ce6392902e85f463b35f1390007b73760035f55f829035f6396386d41820000a769b6da1f170c8626e015c18215c0000a769b1f170c8558698381f23f059302f18252318e7650e511217c40e3ef3e81ca1a5453182000, 0x18253d5660615a11390007b737676244d08152a0ee1820000a785569b86906d6da8381f21f18626e002f0367b73763ec13929718208d0a90e610807313900035736d18918200006d3ec07408d32d13913900007406d0a702f0367b73763ec050, 0x69b86906d6da8381f21f18626e002f0367b73760a907f0e610807305018218953d8911670ad07f0007b73765660615ad1890000a785569b86906d6da8381f21f18626e002f0367b737613919d0a950207f0e61080740732fa2b505035736d32d, 0xa702f0367b73763ec2fa2972b507f08d05008118253d56606148e88913b52d18e0007b73760500812c510b76244d0e75395e00ee31e32453813a04e5dc1820000507b73768911670930d648e53731e22653a0811910810002b52972fa0a7855, 0x85569b86906d6da8381f21f18626e002f0367b73763ec13918e15c0a95020e61080730500815281390007b737619d08d05008119f53d10b76244d0e71825392964790ee31e15c5385f413a15c0000507b737656606148e88913b53819f00006d]
private def sub_c_0_6 : List Nat := [0x1f71740ee31e5a62901a956b3242b225611847d06d0000a702f8557b73763ec03606d13901407308d05008119f29653d0e70360000a785513901469b86906d6da8381f21f18626e002f0367b73760a95020e610807f07307405059d0730000a7, 0x4a40740000a769b03601e6da1f13ec70c8558698381f23f017d85469d7b73765255a615d1ae31e3f10f31f761913e11847d0730007b737676212510b0a769b03601e6da1f13ec70c8558698381f23f017d85469d5235ab15d2ea6d96d43f15a8, 0x89729707f11847d07f0002e82b55a813900019d0a769b03601e6da1f13ec70c8558698381f23f017d85469d7b737610b12576244d06d2fa8972972b50732730ee53315d3f11f70745a52ea6d912107f11847d06d00013e47c57607f000191226, 0x6d98a917431e61d5a63303352b52b206d0007b737615c5ab2b55a51821ae18e00061961a3351820003f013e11847d13e0002fa6d45ab15c0007b73760ee0741395a507f6d407f0000740ee2733ec70c3f001e6da7b73765a52ea6d92995a8121, 0x3601e6da1f13ec70c8558698381f23f017d85469d7b737606d58f56626d0618a91396d95a62fa52315d3f11f713e61962032406d00019d0a769b03601e6da1f13ec70c8558698381f23f017d85469d7b737606d53515d3f11f707f15c13e18e, 0x3ec03601e08d0937b73760a785569d85417d6da69b1f18698381f275215c1aa0d616770c3f007453115d07f3f11f707f00003617d7b737658f56626d1390731aa0003ec70c3f02fa6d415c58f56626d53462015d13e3f11f715c00019d0a769b, 0x17d85469d7b737600306d75210989132d09315c1aa07f52507315d4bb3f15de1f788e13e1de18e61c6d906d0007b73760a785569d85403617d01e6da69b1f18698381f215c3ec70c3f052507315d2b51393f11741f72b213e07300019d06d891, 0x3df05435249f0732051a70a785569b8696da8381f21f170c85469d2fa6d46205a52e807f5245227620730003f015d13e3f11f707f0000033354bb56d88d88e5a95de74f36d5df0730003ec03601e08d19d0a769b6da1f170c8558698381f23f0, 0xe78925a408d00070c7b737678c53044d4a92fd79051d08d0007b73761670d655107f0000a785569b86901e6da8381f21f15938626e002f0f638a07300003617d19d06d35249f2050735a95a62e806d0007b737603617d19d3ec01e08d06d44e, 0x3354bb56e15c0002fa1394a232d75237835f4646441740145a25b835213e0007620d65551390007b73766d42fa1b73ec70c78c88d2e807f55944d0e71257624a92fd79051d44e89208d61864858f3240146145b735108d0007b737653008d, 0x2e835755261412013e0007b737664801413e3df5a458f26d5b718e35113e00064e65232418e0006184bb26d6505a488e44e05456d13e00089109307f5562e807f0007b73760031b774f2fa6d408d1394a275210932d13e6184bb15c5de88e08d, 0x7b73765660615b61710007b737613e6d917155555689113e0007b73766d912307619d1716166445a233001458f6175ba3781710000761237b73766d935736d2f061701427318e19d0005b85b631e18e0007b737600307f55912544d0e713913e, 0x7b737676288955119d00013e2b57b73766d91765560ad8891760007b737600312614b19d2f41763203576151760002992ea0032f42f04bb0140531761760005b717417665133017600014b1267b737635f3516426150141ae1715b519d000, 0x1e17d6da4dd6e01f183832370c1f200c04105e06682982a06d1083643d907308d13e8972b517607f19d1aa5560ad88d12013a18e88c4a92fd79051d0360007b737664261501427333518e61435f18e0007b737612644d14b55112013a6151aa, 0x89720289213e47804e2264f829008d0005836f15a413e0007b737600321021388c57c47907357978b1a91cf07f08d0003e689607f0005820730730003e610b19410929729953007300044e05457c06d0007b737678c3ec0a769b855862869036, 0x5200088c78b1a91cf07f07f00008d0267b737618e2021a905219451676209351805200089144d51819400000100317617d74c56e56c32018e00051651388917d0007b737604e22629051344d51252c5831760007b737600306d08d57d73957c, 0x51851310b12512056b0680003e68ac08d0007b73760521fe1e63e50b308d02606818f17651851310b1250e712013a5dc0520007b73761fe1e63e50b347804e47922629058110b58252c08d0007b737608d02605221021307f1b15151670d6512, 0x10200065973848147b68c47e57881f8626e069d69b2686da16211d7441e91ec10220e0863144561071a210200061c6204bb10700043629d1020003e61070b60005782686da0310b610111c5901023ff11d0310007b73760b30681761b108d18f, 0x1257620530b675258189710265a00976a6db1a247e14e0b600065a70327900976a3dc6db47e5a811315440b3f03bf1601a200057881f86269b8696da39209e6e085485565947b68c73847e4811023c72d11ea1ec11f41b08b31541c4551071a1, 0x85486239286909e03147804e4792262900b64f852c58226d1a758189711c1a21023241d612314e6197182890680000ca0655a814e0005786da11c78511c00003600d05247b03157881f86269b8696da39209e85469d2687b73760b388d35010b, 0x2891d600061d61c3301d400000306d7b737657d73919174c57c89720253058306147804e29052d1ce0002260b61aa00004e2904f80b600003605277877a73a73b73c77f78073d73e47b00d7b737600335088d0b306857881f6da26869b85569d, 0x1da2894bb1255e31ce7521ce0001825e12891da0001201ae4f810200000303600d05247b03157d73957c89757881f86269b8696da39209e7b73762ce74f85469d85506d1027523241ce12576222817458f31e0b61d60ca0655ab0b60001d45e1, 0x47858306565a70327900976a3dc6db47e5ab11315440b3f03bf16006500000303600d05247b03157d73957c89757881f86269b8696da39209e85469d85506d0b62e81ce0650650000ca0655ab06500000357d1021aa7b73762ce74f739052182, 0xd7b73760030680311b151575210916756d5124bb10b56f0680007b737600357c47907357906800003605277877a73a73b73c77f78073d73e47b00d7b737600306818e57803111c81f6da26806d57d69b69d85486239273986909e57c8971aa, 0x57881f8626e06da3926762681da3c72d11ec11f41b08b45541c1a11a100065973848147b68c47e1621507443f01e91da00070365a47e00976a6db1543dc11369b69d85402f8692795a983840b3f03bf1601ce0003507b73761b118f52f0b6000, 0x20e3f60c83fb4560be43d31a19c0247113fe2ab15e1a154c5e61230240003501d920f5c51a100065973848147b68c47e57881f8626e08556da3926762681a11f61ea1a07473c71e916211d1500c740520e4561c21a000065973848147b68c47e, 0x3fc2e315e0c754b20d1d55c402400012360b61f1410c70005786da39267681f69d0ca77877a73a73b73c77f78073d73e11c1a08626e026865973871f48147b68c47e69b39085588d0033ec1f61ea1807473c71e916211d15009d5933f10c7416, 0x73c77f78073d73e65947b00d7b73760652104902131b706835088d0b657811c6da39226881f6766de71069b69d8621ce3906e068c73847e48171f1a05a90ca0241da3c72d11ec11f41b08b11e45541c3f00c86213d01be18117f1c45af401404, 0xca18232462026d12553002400065a70300927947e76a5a63dc6db11315440b3f03bf1600090001a978b1fe2027b737600306512376288952c58351875210956d0c70001a978b1fe2025158911672fc4901b752d06500003605277877a73a73b, 0x73c77f78073d73e11c0091a05a60ca1211d412612317452f00900003600d7b737600305247b77877a73a73b73c77f78073d73e0242021fe78b1a90c757803111c81f6da26806d57c69b69d85486239273910929786909e57d4901b70091a05a6, 0x1fe00906512376251875210956d0090001fe2027b73760242ea03600d00300918002603147b00900074857d18000003600d5786da39281f69b86986209e85469d2681a978b1fe2027b73760246d46d900349007f47b77803177a57c73a29773b, 0x2730f30b600002603147b0310007b73760031b10b621044e8972fc08d52e51600117474c56e08d0007b73761b11940680b61c227349051312004e56c0b60003e622a1c20007b73761b106851547b1670d65120680007b73760242ea036003202, 0x242ea6d96d429900908d0310b658157947900900003600d7b73760242ea6d96d400908d0315786da39281f69b86986209e85469d85526800321044e8974781aa29057d3503e577877a73a73b73c77f78073d73e11c1a214e1a01d4121123126, 0x85728124602f3902153d431c3910b91f31270f666d3a547b6593a03986a768c7381f267a6af6cb47e48171f0fa35c1e90a175e32b43c4556577441da36e0a83843d01633cd59d5c742240327f2fa2ec25974511a5ad2440240007b737603600d, 0x1f37cb02401701e1a30e65020a911b00318c0361c80b660360535f0b600036d32d60459f0763520ee5390b60000fa69d7cb47b65968c73843c45513d3d01b44563160360000090176b701e6836ec3ec57835b03400d0a71a369b7cb85569d862, 0x901701e0030240a711b8571a30a95027cb0e669d1f38553913a01f20361c81e11631a056748e14e1a23782f014e00005b84a1a20003df0535de4bb1a000001e07635f14e35210059f14b16300048e5c614e0000a78550093913a01f269d857, 0x14e47b6590f673848143c1e913d7462b14ef4f10d40b600014e0a77cb0090171a302401e1c87b14386d933014762c14e0000a78550093913a01f269d8571f37cb02401701e1a30e65020a911b0030361c814e36d32d59f3520ee56753914e000, 0x241a30a900309c29a0f662e56e14709c00088d3505ae3df35262b5af24a0f60000090a711b69d8571f38553913a01f20fa69b2153d439066d28124612739867a8626ec3a56a16a73bd6d76be0176b70b97cb02401e1a30e602f6830033ec0b6, 0x9355609200000d0912f60960eb09100009109234f09100063609209200002400901701e0030a71a37cb85569d11b8570a95020e63911f33a01f20b66d409c0361c81470360001a258f5661a75685671470000a77cb0b66d42fa1b700901701e, 0x6ec57786211b85728124666b3a03a56a16a70910390960dc0eb4a64c90d609100003703925103900063603903900000901702403657711b8572812462a67103a08626ec66b3a56a16a709101e14739f1e16d96d4194092556518762091000891, 0x36d14e0007528a60b60000917cb2bc19e1c309c09203600d0090173060240030a751657d74c0a700009200312313b07660b5d388d8a257d1380a700035088d88e59709c0003e609209200087e1b788c59a0920002a671003600d02400901701e, 0x6af2d11690a700003600d0240090177cb85511b8572812463913a00390964a60dc09c00012317451689151553944e09200003600d02400901701e0030917cb3062bc19e1c309209c3550a705807d0a90b614e7181f00761745390910005f85f7, 0x6613e00566bd6d13a81690000456da6b70432657ce33b39116300846e38d69b6ed0bf6ec6a93963a46b200a39e3b068d1690000430456da7ce33b6b767438f38e6a36a93a639d39867816300000969b11b28124609c3902153d466d127398166, 0x3917ce33b6ec01e67469b6ed5777ff0bf47b65980168c7380b547e48171f16300846e38d1696af71585b0b43e03940d73ae8496c56b26a935c00a69137f39d0f21440e92b80080000456da6b70432657ce33b39116300846e38d69b6ed0bf169, 0xcb65a7030bb0b847e35d34e37d0b11540e54762716800432724120c20e83c816f36e4e158f5665c300a0007ce57765a47e65947b01e0dc2b80e46860ef3c809a1400d10fb5c60430006617d90110007a17a000a0000456da6b70110432650b9, 0xcf03a0006e80087e77cf7d000a7d285105604b87286039467f71539103a24301100000a7cf84c7d00176ec6837d201e6b77ce7d37d57d701105685786085857739439c3a447b6596c76ee6a984639a38c39004b6af2cc67f715391165346838, 0x49704b00009165903600d0240090176b701e6836ec00300135509256e74c0a951351658c0a76ed3062bc19e22c1380118a28716e95e386685325387777077e3a77526af04326206949704500000d73803a0f70384c604300059403a03a0000c6, 0xa950252a57c89164d5157cb12330607d71804500021009165903600d0240090176b701e68300305806d57c73910929764d51509c7ce1236ed3062bc19e22c2c75236e985325387777077e3a78a25e412604b7380f703874b0b10006af262069, 0x3a76af0432620690cb0cf0003e68940cb00000d01e1005165393500c20005a90b43521235390b800019e2bc03600d00901730688d35002401e5271230b42fa5ae61c3df0b50005a961d2730b400003600d02400901701e0030452104901b70b1, 0xc561c1001230d700019e2bc03600d00901730604588d35002401e0b82fa0cf0c50540cf0000450b50090176ed22c19e2bc03600d30688d3500916590246b701e6836ec1b72fa0c53df61c1230c25220798a27ce2c76e986685325387777077e, 0x1e89107909c0cf59c0dc0001417441d90cf00004588d35009165903600d0090176b76836ec6ed3062bc19e22c0b50580cf7521098910d72fa8975a93524900118716e986685325387777077e3a76af0432620694b504300088d03600d009017, 0x36560d13200069b8551c41311321c53f00fb0000437cb04503602444e35218f0e80e90000450437cb0b388d35003602400901701e5af52f84b0a75120e800009165900904311b73848124628169b39012768302f71f7cb04588d350036024017, 0x11b73848168302f71f7cb04588d35001701e8910e856613289786e5a25c636513200089110975204369b39000924628112766d2153d46c068909165911b73848168302f71f0457cb0b388d47b01700327319161d1234bb12254a56f4850fb299, 0x85788d03600d0240170030e82731915e41231225560390961f50eb12200009165900904311b73848124628169b39012768302f71f04588d35002401701e13209c53959c0cf09c00000904369b2153d439066d2462811273986af6c0689091659, 0x85769d7cb04535003600d09c0ca3164563d04210e856627f4d74d30d409c0000e900904311b7cb04509103602401701e00309c28912212674c0795e412309c00009100904311b0e909c2898626ec69b2153d43a56a76a18553913a00457cb0b3, 0xa75ae0580390961f50eb0430000dc03602409c1b75130437cb6d404535000d00901701e3521a710084b0a75290a70000dc00904369b2153d439066d24628112739867a8626ec3a56a16a73bd6d76be09165911b73847b68c0176b78550b9391, 0x18f3cd18a5c127f53a53816609c00039226539168322c0458716e985377068238f04500022c3922656e80080bf7e77cf00a05685104500003600d02400901701e6ec04535088d04369b7cb85586211b8572153d40b33913a53a06a16a709c2fa, 0x14134303974465e45620627a27670c52b0bf0000a73c73cd18a0a700065973848147b68c47e09d15218d7440a700065947b01701e6836ec69b7cb86211b28124602f66b39068c73871f6a93a512747e4812016a739835c74774467a6af204152, 0x2463922653913a066b6a969b39012765973848168302f71f6ec68c47e35c39d6890a70bf17971b71d72d73600d01e84b5c00a809634303945627677455c6d96d45af0bf00001e37e5bf0bf5665c00bf00001e1a748e68c39200d36e0a85c2096, 0x24636e0d30000176e822c2c78711db36e70c0460d351a04600085286525377038c3716af47e36f0bf00004309103602400901701e0033922653910456ed09c0bf27349019109256e09c0003ec0096e801702403609147b0430456ed7cb11b281, 0x460088458538777707ce2b738b6e95c20984b426203873800800022c47b0176b76836e82c78712ce0087e77cf7d000a7d28510a83790560966058724cb3440903ee00800047b0170bf0466ed28124636e04600047b01759a5980bf0466ed281, 0x56e0a905857c89774c51658c74f19109165947b00d6b76833ec1380d30fb6ed22c0080118716e984585374a8777702b75c309a4b426203873800800000922c00303602401735501e00109256e0a905857c74c51658c09165947b00d6b76833ec, 0x9c8576ed22c19e2bc03600d3060916590246b701e6833524900110088716e988d0b50c58528532538777703a70582fa89729738c6af0b889100a48b4b50f70de03800026203873800a0002bc19e00800800000303602400901735501e001092, 0x50212689157c51507d1235e400800003800901709c8576ed22c19e2bc03600d3060916590246b701e68388d0b58a95a905844e3df0541b72fa0d761c89118f1232c70195228528532538777703a78a238c6af00a1050cb0f70de046000009017, 0x8528532538777703a738c6af0380580b100a57d35510574c1380f70de8a21615e303800003600d00901730600835017402401e0030a95020bd71833007d56e57c21003800003600d02400901701e00309c8573060380460082101b70b152a0a9, 0xd09147b65904300817435049f0ee03869b7cb85511b85724602f3902153d458f39168c73866d3a047e71f0a735c5c00a80960390a95022000bd00800000849f35017409165903600d0240090176b701e6830036ed3062bc19e22c0118716e9, 0x35574c57c51676203820217d0090008553918627cb69b00d6ec11b8572153d43a03a50396a16a70964c90eb03800021064d57c1090360000030a900909202400900000156e0240002104901b764d52a8910090000030090176ec68301e024036, 0x935088d0b30366ec68311b8572812462153d43a01273a56a16a703852776203951809365973848171f0cf59c00900044e8975ae03900000d0580390961f50eb0380007cb0090b388d1fe08d1b11b72fc0c20790360007cb00300905803657d, 0x360582da03804344e8975a82210051237181d474f03600000858110b5822995187525638a22215240430000b388d3501090542970732c55a817e0380000b388d35000d0093060080a95020e603939758107d03600069b7cb85586202f390391, 0x56333003800000361c1d433074f5e40380000092da0586ed0362c77706af85238c3a78772538530c11d281e6837c77ce6e988d35000d3066b700821044e8973e55a865922100a0051051230f70de61c16100a00088d35000d0093060080030b3, 0x800300556212300500000d0093060c11d26ed00335088d0367ce81e2c77c767374a00a0a950252712313c71859c28560b2b734100a00088d35000d0093062da00a0388a22215221230b42fa0c561c3df00a0003060080051230382fa29761d, 0x65922c0118717700456e96bf8778658456832b771f5987383891cc47e7650e51df70104300049f58c46900a00000800357457321000900000300d00900a0058a207d28522106d03603810929752300500057d57c21003800074c138036000306, 0x6360770560008972218a20080031164697521741de0460000051a35020a96b700800352875289104350746921017456d04300022c0118717706af77e87774a8537526e968312309356d65904359d86e0bf4817382620694f560409a043000, 0x7b73766d92e818212055255144d0430000088a222100a28507d6ed0051a35020a96b700368322c0450110438716e92fa89785386587777077e6bf71068204612356d33075256e04b4900ba52a49213b05604c47b45668c00a00063604c04c, 0xc11d20051a307d28522100a04681e30618c00a0007b73760030431b774f2fa6d404688d2e804b6203354bb56e0460007b737633032456e6194bb04b0001073df5ab5a858f0460000430462b51d4123556555891043000121126552556889046, 0x4c6590772021675052c905859d3ab2890790ca60c04c00089144e21069b39085527b2021676595052c905859d5983ab07900011b68344e69b39002f65905873859d71f07700065973848186e6af68586a1e01487440580001a31c839f04c000, 0x580772fa2b51890798911670ad07700053d76244d53952a0ee07900005807752807700050200375289156d2c412317448e0ce07700035249f58c1a784b5275296d90580000051a30a950200900a69b39069d8556b700821044e897528752891, 0x52875256d12317448e0ce0090000776830580e65020a90032fa07d2c507958356648e56f52a12333013b56e65914c73827471f07d0002fa0776830e65020037528911de52a1234bb56655656f6d95290d665973848171f59e14a1e574407d000, 0x9304c8890ad00a00065969b39002f35068311b28124673812748171f0cf59c04c0000093500051a388d5277623521a75af5296d400a0000051a35020a900300900a69b7cb02f39004c0580776e811b2812462153d466d12739d39868967a07d, 0x5af52607400a0007628892051a75370090000051a300935088d52712300a04c00500004c2fa5ae0793df04c0000085ae62b30654361c2850790000085af27326662c3064f30b428504c0000093500051a388d5277cb00a5ae2fa5af566079891, 0x4e12081f0180e713a5dc05800058f49f89144d53d04c00000581f0180170030a900a17435049f0ee58f07721089756e5b11266d452a00a00000581f01801700a88d2e86d907705819d89748e0ce00a00000581f0180175278890095ae2fa2b5, 0x5622373ba70c11907900085469d2c92891d60ca5a607d00000581f0182992ea01731e0ee49f35017400321020207956e74c1aa53812016756b2c507900031e0ee12633553812004e56b07900081f8626e08552686da2373ba70c119077000017, 0x53d10b2c50580775622c92891200796206193302e807d61d07900032433074f1b72901a956c07d00007900581f0182996d46d92ea58f01731e0ee49f35017400a8626e08552686da0080033ec53888912016704e50632f2c553d56b1a905807d, 0x76253d56606153807900000a00581f0180170080033ec17435049f0ee31e58f04c5388891201677ae32f2c553d10b0580775622c92890792fa1de2b533061a04c0001740033500083ec00500a01731e0ee81f01804c53816749f8897ae32f58f, 0x3307d0000902ba0900003d305b7f701801709021021357c76150a50616e0900003d305b57d2c810c57c5072021645050900000050172c404c81f0182fa2b507d75253988976253d56606152d07d0008970080031de58b0b307d0002c4539889, 0x7d1233205682482734905872021fe1a958b5072ea2c961928907d00000501781f01804c07908117971b71d72d73665947b10975200a8626e069b2686da00800307d2b25e32db2842895ec65a5902c908a09062f1a845341f31d25d774708400, 0xa0083ec26d12553778b0745680910771b151321309200050450521309100000501781f01804c07916708110975200800307d3354bb26d1255e35371ae78b5872101b721356d50488d2c961d28907d00000501781f01804c0790817522c4008, 0x10908116707d09207709a2021fe78b56d53812349050707900009150584b49009a00009200501781f01804c07916710975209609a51351249084b0920002020c756f29909a0002130b32ea17d0c709600007d00501781f01804c0791670812c4, 0x53953d88913b58307751209a00000581f01807944d89104c01700807d09244e53953d88958350407d00044d74c89112600800350a21d2130b312356e09200044d8912021fe50a21d58c58353d07d00004c00a00581f0180170080033ec079752, 0x1260170085392483df2050501a72c928953712009c4bb58b2132ea5876191a909c00000858888d1fe61d5871b709c00089181f01801709a09c53933d05007709a00081f01844d89101700913b53d07758319409c00081f01844d89101744e202, 0x58712313b3242c92b22890090003ec00500a04c07907d09a81f01844d74c89112601700800309c12300913b5e42c553d2c928958358b3245861fe1a95890a71b700900000861961a2ea33058b0a70003ec00500a04c07907d09a81f01844d891, 0x9a00065947b04c00900a81f8626e02686da3ec00d10828d3ba68c70c21f3c774709d18807d00081f01807900000a02603172210804c00001e03400900a0000083ec00501781f01800a04c07912689174c07d09a00921044e8972025652c5539, 0xb800065973848147b68c47e59370c0b409d3c71ec7462ae0be40c0860b500065973848147b68c47e25c25a3cd3f41521500b10b400065973847b68c27645663a4556217444057430b100047b65a59009a4a062f76c41f23d09c00059038843e, 0x6e02686da3ec07d09c0b50bd07d00007d65947b04c00900a81f8626e02686da68c73847e4810a11e90b474674709d2ae2b11ea3cd23d43f0b831a08b41b0bd00008643d4563d02762a545545e73865902600901e2256da65e31a12800d3f4184, 0x4e5040c500089289744e2ea13e0cb00000850588904e5071c256c0c50000080032021fe78b1a907f09250712388956e4f80c20000082102131e60bd50a5041670bf0007620d65060bd00001e31c00500500081f5770b500004c00900a81f862, 0xbd0000080912021fe0db07f0920bd50750a0930910000080bf09150544d13b21d5040cb0910000bf00812016788904e0911263355070b33e550a56b10b0910000080c20c52101e62130920bd09150a1670910000c20080c574c44d09256c0cb, 0xc20002028972100080bd3204bb5865870b32ea3306200bf2c92890bd0000080035745611aa0bf0008970bd3303352b20bf2c92890bd0000080035625e30b30735640bf00020289721000800358758932488d61c0bd2c92890bd0005e35e4739, 0x69b86902f86285485527b0262756da4dd7fc6e010815783845045f1584802e33f01fa1cb1a67474651cd0c500020244e21000903e0080bd8923e50cb0c23243201ae5892733350c529665212f0bd00002637835f7b565012f0c5000586587335, 0x2153d466d57803431c0bd12700d47b3981a368c67a6af32b59d47e36f07700065947b69b86902f68c73847e71f34c6748380bd00089744e0090bd11500d0c50770341a30f623b2410ce2366d926d62e07700000d3ec10807707700000d00903e, 0x4bb2998980cf0003303246280cf00047b69b3908620090036e80176ec11b2816d72462153d466d5780340bd68c6be1273a539d00d75e47e3986a16891a367a6af32b36f70b2976030825c61d308200000903e69b39044e89707701711b281246, 0xcf6da4dd7fc6e010815783845045f1584802e368c7383f047e4811fa1a63c74051520d300000d0090030341a30cf3df0545ec20c3204bb2998980cf00000d1a30090340cf0f623b2410ce2366d926d62e0cf0000032fa2972b50cf5ec20c320, 0x40415215e3c73cd1ea6c91ec2837463fc11425719513d5434f350f8a988d4b458056207203500003e85569b86983815865947b02f85445045f1a42e368c7383f047e4811fa1a63c74051520d400000903e08265947b69b86902f86285485500d, 0x353f44016212dc0372e44214552e740240043d45615e09d1da3b72821ea1e93fe3d659319a2581107112ab5434f350f8a988d4b456257f07103500059407107100073839285469d69b0080032db2e327603545642263a08643c4556213f6405, 0x7fc77877a73a73b73c77f78073d73e11c11503117971b71d72d73647b0d403565a5900372e34573cc11f4532cb03500070365a57865947b77608a72a38245370603700003e85569b86983815865947b02f86285469d0080033ec68c73847e481, 0x13d2d950f0e65625e588d1d559c0dc0000080033200e60e81fe0b30c20e600088d3504901b75af0e80004b45800720e600011f0d70dc0004361900d700047b65a5900373da4573cc11f4532cb0d400003e85569b8695786da8381588626e04dd, 0x73a73b73c77f78073d73e11c03e8625786e085569b8696da8381580d473848147b68c47e0bd03539211503108239102f85469d00800327645642263a08643c4556213f640415e0dc0b11523c73cd1ea6c91ec28341b7463fc31b064114195414, 0x8b43d15e0e674465e2d11ec1e92821da11d3d620e5934163fe19a1107110be06231a2ab0e93200eb4b457f07102f0000080e81fe0b30c20eb0000080035625e61a10e900015211f3c71ea1ec41b0e600065900917971b71d72d7360d377877a, 0x8b0e67440b11f93f459371103100065900917971b71d72d7360d377877a73a73b73c77f78073d73e11c03e8625786e085569b8696da8381580d473848147b68c47e0bd03539211503108239002f85469d0033ec0dc3f44016214214552e7402, 0xce07358356406200065973848147b68c47e03e85569b8695786da8381584dd7fc39185403143d63a08643c4550fe6213d04013f64220b11523c73cd77d6c928313d3fc19503100065973848147b68c47e8625786e06da85469d69b2ab2ad43c, 0x65165036d03100007700903e69b8698628550083ec77817977a71b73a71d73b72d73c73677f78073d73e0d357811511c6da6e08381580350d402f0315434f350f06288d5ae5af2fa02f00000850f0035620624bb062000008003543016573, 0x803e0774bb5883243df33558988c1b70260030355df0712e873912f6151723570350003354bb65107100000902f31c0170c511502607700800335088d1fe0b31e688e0c232432058b33503112f03536d6035c205403e0000036175df74f035, 0xd300029664e12f0f600002600337835f61564f74f12f6040dc00000821307f5860d300000858833032458921307f5860ce00003e00902f31c0170c51150770083354bb58958888c3df32403535135f64f29612f03500000902f31c0170c5115, 0x900800307702f31c0170c511503e0350ce3200d333058b5836f10dc0f629635712f65202f0000260542050dc35735165260312f0dc0005bf64e12f0dc00002f00931c0170c511503507703e0ce3200d30085871a90db1cf0dc58b0f63df, 0x1e843d0d300000356e3300085748696da8383153142350c55960146042a71040c500081f86269b8696da39209e8552db2dc4590c50008696da8382a72a828d32670c41307a1fa07700000375210916756d4bb56f29958252c03e00084069c035, 0x1cf6da61836d0c55da0145b86380121933260d300027312681f86269b8696da39209e6e069d85526800d0d30dc5381584351a43f01a60123f623801200081f69b6da2548550c83f40fd1181a440e0150dc0000ff70c15a1171a470745223a220, 0x7658c0934f851856e57415c3302730ce0881de52d4790736d44a253058f0770d33780c56000145b801232670c07a1a51ca18541f0120002a63ec0b569b0350058626e001709102f00307f1fe00878b1a94f857420215c0ce07756e3301de273, 0x41e0fc1310d358b33032464f64e3780f60006c21170d34593e831845843f44145a2a10d30002e41a645825d0d300001770c4b32fd51d7900c500000501707f0db1a978b1fe1cf20209102f0b569b8696da8388626e00350080033ec2a6123889, 0x1aa1025a15dc3780fb0003ec8450050b569b6da0174dd32300c04105e06682982a2021fe07f0120c50650db1a978b1cf09102f8626e00080035740f64a25565526d912004e6143785dd5a12730fb0001841f90b569b8698380352a61a43263f4, 0x6507f1a978b1fe1cf2020b569b6da4dd32300c04105e06682982a09102f8698388626e00358450080033ec2a60c51f91840fb3354bb26d15c58973919174f5735a13785a06d95561a43263f40fc0d30120000050171a978b1cf0fb1912ce74f, 0x69b8696da8388626e00350080033ec2a603e51801212674c14b56e57415c3205dd61504e4796d44a252c6140f658235f70c56f0fb04b07707a6041a51ca18541f01200056e32004b64f28401460404b00028d47c60464f0140fb000005017012]
private def sub_c_0_7 : List Nat := [0x2021cf1fe78b1a90db07f0120e710b12576244d0d60530580650c54f85740f61080ad5526d46145a064132432058f01458b56e23504b0120003e63352491263305b624736d3780766180f304b00000501707f0db1a978b1fe1cf20209102f0b5, 0x590f60006c274608b1e928844b7380f300081f8626da39200b0352687467447471fa1853cd3632eb0db00000a07904c07d0120170526d46d92ea08d04b0000b569b0056da0174dd32300c04105e06682982a09102f8626e00358450080033ec, 0x73800944801e2ad81f69d0f300074668c1e945644b3d07384550f300021b81f8626da39200b0352a869b2a76e026801740c43944031b43f2b109a7460f304628c0f64580460006360f60f60006da3926dd6de3936e02e328b43940c1e9767423, 0x6de81f8626e02b13d604b1fa2ae04c0091f91840db0352a804640e00b0b800008b0860f30b868c47b00b2a600b0006c208b0f32b147b44702673800944801e2a981f6da69d3922ad00b44231b00d10832600b0006c27462194100f347b447026, 0x1fa04c00981f8626e01f91840db03569b0170430f62a804628700b00b00000800a01707904c07d0120f30030f65620f600000850f4f354300a07904c07d01201788e88d1e65a30c236d14b1205a20ad0f60003204bb5860f300000a2686da392, 0x1310d30001841f98698381a43263f40fc0d30460000cb5832ea00501704e47922629052c0430430001c710b04300000a04c00904b81f8626e06da1f91840db07907d0120170080030f300b1b774f71857147900b00000a2686da3926de3d604b, 0x69b6da4dd32300c04105e06682982a09102f8698388626e003569d8450033ec2a661435135713a6182972fa0ad1de08852d1742050d370c4b32fd7905842a72ab6030145ba6522540dc0c85cd07a0fd68c21f44a0140001840461a46523f441e, 0x141260140000432130050170b30122ea18e0cb6f10b569b6da4dd32300c04105e06682982a09102f8626e00358453ec2a60142b561835732d5dc10b0735590880c51840461a464e3f441e1310140002130050170b30122ea18e0cb5836f10b5, 0x6f101433075204356c44d04e22629052c0140000030085740120b569b0056da0174dd32300c04105e06682982a09102f8626e00358453ec2a63303df56e56c58712304e2262900c55a00463570ad5a40430000032130b300857401204356c273, 0xb30122ea18e0cb5836f10b569b6da4dd32300c04105e06682982a09102f8626e00358450080033ec2a65740143243201ae0430ce56e1de1090021266187623570c55a00462e813901400032432056d0430002130050170b30122ea18e0cb583, 0xb800b0b30055624bb00500001474c0050050000050170960cb5830b32136f12ea01209102f0b569b8696da8388626e00350080033ec2a67392ce1aa5730435dc42935713a3303df5a45870ad07704647a70c0283d907a1fa005000213005017, 0x500001423c42c23e22443b01400043947022223e42c0140002ae2b12253e34233da62f42418523d40d00b00004b04c00900a81f8626e02686da32600510800500000a81f8626e02686da04b1f97462b12ae04c00932618407d0790080030db, 0x6da3926dd6de3936e00801ac3cb43e2252ae45705c7234533e743025b2244244477115935913d844a1e80280000143e743a46f22323c42b00b00004b04c00900a6da3926de81f8626e02681f918400528d10800b09a4110141013cc3e746f, 0x2682236da3926de81f8626e008631a23c43e74115231b42b47268c0460002ae2b140c3d60861fa1850be3f03cd68c01444615002800000504c00900a6da3926de81f8626e02683ec28d10808e31b00b59009a0282ae40c00b0003db028028, 0x81f2688626e004c00904b00559370c00b0281080460050000467447477461851a522528f3cd41f4231520460001fc1881a83d63c765e42322328c15241f0460006da3926de81f8626e02680287461fc1883d63c765e2af04641631b12b444028, 0x41620e0861ef47200a00065e42315201e6da3926de26841f45325b12b42859262100b00001e6da26881f8626e03263926de21f1fa1851fc1a53f03cd74441f17c15245100a2762e342745b42345725200a0004024583d008645b00a0003ec00a, 0x7471f918865e11100b41631a43e15202800b00074741620e0861ef47202800011101e6da3926de26831b12b23d44443e2d914f44500b00001e6da3926de81f8626e026832670c00a3d63c77471881a865e42315200b2e44281863f010f40e129, 0x15204623f41b08b47541c1eb04600001e81f8626e026800b1fc7441853cd36343a1527466da3926de1fa42302831a43f10e2d829f4423f445863a2e71841be41804600001e6da3926de41b08b23e47543073802800001e81f8626e06da3d63c7, 0xb00504b6d41b747817604b00008d6d988d06818e21004b0002ea2130b30c718e00b00001e6da3926de81f8626e02683ec00a10800b1fa1851fc3cd74404631b12b41b00a00001e81f8626e026800b1fc7441853633cd6da3926de1fa43a, 0x1eb43c4553d062174540342845b17b08640043f29f06500011143a1521eb47504c0000050030522992ea04b5794791aa5810383e504b0000522ea0050032021fe07f18004b00000500300b04b2021fe78b1a90650c71941808896d452d49000b, 0x74601e6da3926de81f8626e069d26841b08b23e31b41c04c3cd25c02802002000002076c45345e1be0200006c206504c3cd1981eb43c4552d93d062174540322742845b15e17b1140863fc40041429f02040c0200003e602002000004c43a, 0x8b63a4744731ec0b241f45330802800001e26874602021a41c63a08b02823d3cd36304c1bd41f1ea15247402000045445d45c7381ea4a12a568c44904c0000281ea4730b268c04c4540280006211bd45b46227604c00076c45345d1bd028, 0x45e1ec6211be45d40f31b2a143a04c0006c202001e81f0356da08b0280fa21970c3f041715d23c3f13fc3f419819b2762274274571bf02800008b63a02845445d45c7381ea1bf3d042141f45324e0280006211bd0287381ea42141f45324e028, 0x1e01707900a00b00d81f8626e001211f01200000300801e00500a09000d6da3926de2683ec02002804c01219923d25b4531ec47543073801200000a01e81f8626e00792680173cd16241f1524757386590520126d46d92ea08d0120001bf457, 0x89758959d3301dc62201200058875250650a76202000002f00835088d0e80eb03912009250501200000900500800300d57807909002f00b00000500800301e01781f6da26807969b8626e000a09000b15704b47b0b468c65e09d0123c700a000, 0x4553f07453ba0122ea58359e1e21e37cf8517ef2fd7e379402800000a02f01709147b68c47e81f0bd2687100080122021fe78b1a906202059b2893201d061b01200000a02f01709147b68c47e81f0bd2687100080030f301256228902021044e, 0x1e21e37cf8517ef2fd7e379401200043625f04c0003e602d02d00012402d02d00000a02f01709177877a73a73b73c77f78073d73e00911c65973848147b68c47e6da3926de81f0bd33b7e703526800b65e09d11f0e63c708b31531b11e1fa43c, 0x3926de31569b3142683d90101fa3c741611d02d00000a02f01709177877a73a73b73c77f78073d73e00911c65973848147b68c47e6da3926de81f0bd33b7e703526808b31531b11e43c4553d06214564223f608602d04c6c97450122ea58359e, 0x7471621601a840501200002800a02f01709165973848147b68c47e6da3926de81f69b3900bd69d26800b0093ec0120e67442d11fc1f911d16004c20e59302d0b108631a19c77c0be43d7112ab0e93200eb0622102020bf01200057881f8556da, 0x1260350000082021fe1a909202d1233204bb5070a71b702d0000920050080035d802058a14121350702d0003ec00a00b6da2681083ba70c3926de0093c77471621601da2910280006da3926de00a02f01709126800b0090123ba15f1fa1a63c7, 0x1451090020000050080031238897621455040020020000083500b388d52288976250402d00000500800302d0200b388d0f35d861f1d514154b0200000080352102130200f30200000050080030355d858a589141126507035000123320507587, 0x2f00b0090083ec01781f6da26809169b69d39271047b6590bd3906de68c73847e4810121083ba59370c0281fa1fc1a51da7447464000be2762e32db40312e0200ca0022021fe78b1a952116788950600200003600500800302d00246917442a, 0x3051af50f0124830165625ae07006e0420444590110000080e81c24b201200000801146988d0e81c25224b22850110003500ee42a49489101100000a00900584502f00231c5780cf0826ed22c87101144e35249f1af14d0925340020006c200a, 0xcf0020006c200a00b00900500800300216a7cb07970284e6ed89b5781a322c2c70456736e98523a725374a7707a738c0f77106820ba01112301247b65968c73847e71f5d80983364c04c12741e7002000578034134321012000008003011221, 0xf92d940d43a21a0af0b01eb0cd05a05c45808743e4750112a34202323cf11240740102021917b3f30110004043c91c102000046242119808923242742f2a51e83d801100000201e35b00900a0006c200a00900269f6836746727b76e0376578, 0x74c51051103502d0002df0f503500000a81f69b3900020081260345110340002df08503400000800348612674c56e02d00000a07976201788900821021350450a78b1a903e0280003c50220220002df0110110000470110110000c00970f83eb, 0x9147b5903da45781f69b39026871000802802d03203403509250c50b5105113b402800000a07976201788900820289750454d2ea03500002800a01788912300800375210989156d50520203400000a81f69b39026871000200800302d03456e, 0x73e11c0d41530e50373da47b59045711f4066da39269b86909e11e26816009f65a3cc45302200b1a413671000835088d1fe0e803959c0921d75055106b36b91673b350b02d00000a0790170088897620280b31fe50402800012300200a079017, 0x3da09f0e54571f91ed3cc11f40e45340601102202802d5085090d90344832f503203589150754a1b70030000085065498970350004674f703400000200a07901702f09170365917971b71d72d73600981f8626e077877a73a73b73c77f78073d, 0x17971b71d72d73659065900b6da3bf3ff1a438208a00500000a07901702f09177877a73a73b73c77f78073d73e17971b71d72d73600247b59070365a65900b0096da81f8626e00bb39269b86909e39026871000500800311c0d403711e160153, 0x300a81f8626e007926801700200d04b09c00500000a6da39281f69b86986209e6e007926801700200900b02f09147b65a70347e00305113f1ee5ee0051621603f33f01f900300000a07901702f09100265a47e47b7030030511ee5ee108, 0x1e847642615117c1c100b4633120080003db02000b00000300a6da18439281f69b86986209e6e02680023da1a41084a040a59042b23d25c25b4534283e100900000300a6da18481f8626e026800247b65965a09c1ed47e10876a1a45ee3f4008, 0x81f8626e02686da25c25a42b02000000300a81f8626e02680020e11ed00b4a04571083cc4774531a501100000300a81f8626e026800262f45341f25d23d1a810800b00000300a81f69d69b0796da01700218400809100941e3f415a7076db19b, 0x870c00300a26800201159002002245341f4603cc3e823d0333da03041b40e45d45e3f93f02a310f4453071ab1ef0110000203ec70c00300a6da39281f69b86986209e00262f3e13d243a46f1013f94281113ce1864763f017c02200000300a, 0x3da3cc4570280003ea70546002800000300a6da39281f69b86986209e6e02680023e740a0dd4a03883da02e3e823e45843023c25c4240110000023ec00859370c01140a1eb15147747643e4573da77c4027112d83dc19b1ee1c14220080003ec, 0x1e85ee00900042e47225203200000500300a6da02218400941e02200000500300a6da00201102d59002f02218400941e02d00001100300a26845341f23d02f00001100300a81f8626e00020284a038809a62f47576c41f03302d00002845246f, 0x3e802e03300000a02d10800381f8626e026800200945341f3cc3e825c03303543c4555900363e205f2a340e0090003da62f46003600043147524e03500000500300a81f8626e02686da00262f3d21a50225903ea45742341625c25a0090323f4, 0x25000800000300a81f8626e02686da25c25a4240370000020050080090333e740a0dd00a02d1080036da39281f69b86986209e6e02683ec48c45876d4664230351a41a625c70c40c3f02d817c3dc47619b1c142702d00044b44c0cd0350003cc, 0x9e6e02680e10dd15101103310840d1fa1851fc3f300948c45843f45742303501d02d0090003db0ae02d00005b3d301d01d0000020dd0e100500300a6da10170502e03f4241840090000050020080093e740a0dd02d10170502e475037431430, 0x2f4601851081a470c3ef0090000020087650e570100940a59070a0224b70080000020087650e511000500a81f8626e06da0093e770a2f943a45741c3e83d200b1f902f0300090000020087650e511070117c00500300a6da39281f69b869862, 0x5ee4771e801100000800500300a6da39281f69b86986209e2680023ec40a5900200363f90093e13d242846f25b0ac42b18423c0111083ef1a50090003db01101100070c70d19570f3d871122d01100000259040a00800500300a2686da3ec41f, 0x300000276900300000200a81f6da26869b8623928696e009e0030050080090113f502f25c25b1084234303da3e717000b1841a642500200000900800500300a81f8626e02686da00262f3e13d23ea4a045742376d46f10825c25a0321a53fa, 0x3600002029e0330000201bb03200002070502f00000246d02e00002027602200000246802000000233101d00000246a01100069f68300900a6e000b00000327b00a0003908538626ce00887800900081f0057ce0080000030b5005000003768, 0x3cc4533e702f4231c90326db3dc03311343f08c23144b03647603903e69b7cb86285786909e03f0440390000372af04400000327503f0006c20031d803e00001e0391876e003900003725c0390000032a60370003db0360360003c940715444c, 0x2f803e0000110220396da01e00a03e05203900003706f05200001102201d4573cc4533e702f02e39203947740c04704b05103e7cb86285700a03f35903900004c06305100002000246b04c0000371ca04b00003718504700039201102201d457, 0x6500005f6830620bb85277e76f77066127d6af0f00692774e10630000030620620000173922158578715777cd0620006da67400a03e0520056ed70222c2c76c305c85277e76f54466106927727d4e105f00005a68a05c00003771005a000037, 0x46a7650e51bb70108000047707f08007f0006c205a77d08000003715f07f0000372d307d00007949707a0000030810790000030e70770000036f107300000337807000000335f06f00000329606e0000202e00680001c904b47704b0000370bc, 0x6f07007307707a11f07d07f0320801f93dc3f30332a415811e43f44141a08c23108140934705140807108233458b0a30852e506900000389208500005a50e0820006c20030810810004e231969d0810000020800800004683da46b46d3e11c0, 0x44b44c05104441908107107a3800a327d6c60824e13b32ce0de08707a0004674fe0870004674fc08200005a58e07a00001102201d4573cc4534233f505f04b06300a81f8626e069b8403926de06569d4dd7fc7b73760393e702f02e06927706e, 0x4b06300a81f8626e069b3926de4dd7fc7b737603906e07707a07f07908953d07a00000319f08900001102201d4230637b73764573cc45305f04b06e07307006f39200a6de06581f86269d69b3e702f02e0321f13dc0332a443f44108c231347, 0x7fc0394573cc4533e702f02e06967868979285a67a2cc07a44e05011f07d07f0320801f96db3dc3f303311315843f50c23108a05108d08e1ad06900005a50808e00005a54b08d00000309308a00000305005000001102201d4573cc45342305f, 0x6300a81f8626e069b84005f3926de4dd7fc4573cc4533e702f02e44e3df05011f07d07f0320801f93dc3f30332a411e43f44141a23108105107a07a00005a58d07a00001102201d4233f506300a81f8626e069d69b06839084005f3926de4dd, 0x3cc45342305f3920637b700a37681f4dd7fc6de69b8620656e004b06968507a06e0770a307d3dc03207f08949804b00001102201d4573cc4530a307006f0653e702f42302e0332a443f23144b44c0443800822ce2c360407d00001102201d423, 0x47701040c19905113711e07f02d07f00002002d02d00000374e07f00003739307d00000302607a00000328e06900001102201d01e4a081f6e006904b0003f501102201d03904b01e4a081f6e00690390006c28610690003f503901102201d457, 0x9c0003db4cc09a00001d02e0110220922cc09608d09712308d00005a61e09700004c2f70960003af0d82c60340920003fb3f319609100004c1c008e00001102201d42300d04b06300a05f3926de07d7b73760694573cc4533e702f02e0321c1, 0x1d4573cc45302e6b30340d909963d0423030ac4086ef07504200002007507500004c3020ac00002004204200052359809f0a700000332d09f0000226db3dc11381f69d69b0686de0650730770a309a4b629b2c358252409009c09d0006c2181, 0xb00001912737b73760b06515df02720b5335dd5f51ae5b56f10e75201180fd40e0b00001912737b737612332053364f5dd20b2265f85b56f10e75201180fd40e0b00001740495df0af0000033570ae00000336d0ad000003247099000011022, 0x3cc02f03343f4533e723144b6af09268505141925208c03647644c81f69d69b3476db11308e0683908407b737609009c0a70423693a92706c60825b70991b20ac5822d209f0ad0ae0b00420000030b00b00007b73762731912985b535f0af0b0, 0x2f3dc03343f08c23103647668509d02e2a444105141908125281f69d69b3476db1130683906de06507d0422c34b60821b658364060d09033a0420003db4e509000001102201d42300d04b06306907a00a05f3926de07d06502e07f3dc2a4457, 0x8204f7ef2fd7906ef0784de3500494b40360000110223cc07804a0a707800005a6220a700004c04a04a0000c604a04a0002df07807800002004f04f0007c539d08200001102201d4573cc45342300d04b05f39206300a06907a7b737607f3e7, 0x820002ca0e43b930d04200001102201d42300d04b06306907a00a05f3926de07d06502e07f3dc2a44573cc02f03343f4533e723144b6af09281f69b39068586a44105141908108c03647669d3470687b73768456c47c409d0420f00d2665640, 0x4b06300a81f69b84006905f3926de45707d6e011f02f07f3dc03340c02e6db11308e3cc4533e743f2f208c5ee09115823105141925244b69d3472a40683907b737684506507a0360420820754083720923b863f0360000202fe0920007906ef, 0x42302e03900d04b05f0630693927b700a07a6de37681f07d06584569b69d6e084039006811f07f6db3dc0332a411340c43f44108e08c2312f25ee34744b05141908109115808d03644e3df0544b50750820e404a0a703600001102201d42300d, 0x3d75503d00003d75405f00003d73503d00003d00373403d00003d73303d00000203d03d0004703e846f40a4523da71443903929e06a3dc1bb04a0000200390420003112764577054774391bb29e3dc0390003f501102201d4573cc4533e702f, 0x10306500a6830680000372b106500003e0656836df00a03e0000223cc3dc0321c17650e541811044225212d70703600001102201d4573cc4533e702f4233f503604243947004a19903305f42c35e03d3dc1972831eb75602d47641812c02d000, 0x54107b0810000372d507f0003e602c02c00012402c02c0006c231807d00069b69f81f0056ed00806a00a2c704568485287476f8636610ef21409a0750000371fc06a00006a07584000400400005a0040040006c204c2e10750006c22e206a000, 0x39000a6e006a00d04b06907f08107808208c3af0d803414604903400001d02e2cc09632e09708c0000110220780e43ad4b50540780000110226af68586a0784ca4b52cd07800000308108100001778c79070944e89278226a5c607658f58226d, 0x8719102c0004674e607f00069b0523906ea00a6da2fd3927f478e85186a3b82110e34ca07800087701d42301102202f02e45702d0360332a444140c0800326db12d41a17c3cc43f4533e71510351113f319605f3fb02c231419878871392062, 0x2c02c00001d42301102202f02e45702d0360332a444140c0800326db12d41a17c3cc43f4533e71510351113f319605f3fb02c4190340087cb0526e26ea00a7c26e02fd76e06a7f47ef7e800d0787ee7e904b67a08c7ed7eb7ec6f53c40f407f, 0x86685207507807f24203400005a61b07f00005a5a707800004c2ef0750006c200319204b0000036c24e203400001d01102202f4573cc02e42302d03603343f4533e715103506817c40c0801113f30326db2a444112d41941a00407584000907d, 0x1d4573cc4533e702f02e04243905136b1511eb0e504200001d4230110224573cc02f02e02d0360332a444103e02c47603481f86269b8696da39209e43f4533e710304444b04400001d02e01100402201e00a6ec0520630056ed03404b2c7221, 0x31cf08e00001720b81f0182c356157032407308c5da33508d00000377508c0000040222a47650810b31fe0f35d860b1ad2956b36b96ba6b43b608700000388e08100000310a07f0000033210780000033130630006c225905100002d011022, 0xc805110f42f44b34706806307807f08732c0ff08d06f09201a5623204bb65406800000335109200001708d5623200924795735f708508d0005d756108e09200081f0180172c320b08d3204bb5e908d00001720b08d20208e5885d232408d000, 0x6307807f08d2fd7f47ef0a682c54282d07800005f79054108d0000033c608700001d4230110224573cc02f02e02d0360332a444103e02c4760346da81f69b40c8626e04a000d1f10421c925a05f86939209e84069d01801703243f4533e7255, 0x32a07f00003713507800004401d4230110224573cc02f02e02d0360332a444103e02c47603481f8626e069d69b6da40c0320424a025a00d1c91f10680870ff54350f4f307806800005f81f69b6da0180174dd32300c04105e06682982a8456ea, 0x960003df0545431c45d40ad0ae1680870003921c907808707800000308708700067618b32a8570870001ae20531e22678b0610740870ff5611c45d209909206100024508a7625350870001c907807f07f00000307f07f00039239086c7c726e, 0x378309a00081f69b01801708706e07009a2731914f35d61c408700001781f69b08701809617404958f09750f09a1c409a00000309a09a0005d35ba35f09a00000309709700036d35731e5c009700081f01801706e09606f0960000037af, 0x9d09d00024854356709d0000030ea09a00008709a09109100003716009a0000371620870006c225807800081f69d69b0186da01703e0610780870ff09a06e06f0700770a309d0960a758f07a4980610000037b50a70000ee5665c253509f09d, 0x1801706e06f0700910490ee0972b409100081f01801706e07006f0965c21910ae60460020b09100005a20307800081f86269b8696da39209e6e084069d4dd7fc0180170803e706109c07805142f5ee07f09107905009a09d7ae0ff061000003, 0x4207d04441a02c0006c231904400004401d4230110224573cc02f02e02d0360332a444103e02c47603481f69b3908620176ea4dd7fc6da40c03276504245306807f0616856610784a384d67839867a26f09105435220530d4dc0de04200081f, 0x2333f803600062127645641d42168c45508b3c73cd1bd1bf24e40e7462a029f4424481142333f803400004c1bd03300004c31202f00004c3e102d00001101d02202e45742302f3cc02d0360332a440c44103208003e02c47603481f69b69d840, 0x2a01bf3d60610000201bc04400002f02e02d0227477462a203e4550b242245623425244941c1eb04200002d74703363a08b03641b03e00002000203603600027645668c41d46b62146d4211bf74674403403612b0360002a229f442448114, 0x63a08b45644340e2333f801f25a02a41607f00d1cb03f08000003f07a07908905053d06e07703f00003731d07f0003e602a02a00047b42b13001f3f13fb19a01f00005b01f01f0001102303f707d00002005906800063605905900004c061061, 0x43f07f09700081f69b6da31402c02d08065e86286939209e84002f02e3d940c0330963c741643e12b09700002029f09600081f86269b8696da39209e6e001801702c02f02e02d0220420441bf0613d63c72a243e44b06873844c45542107d110, 0xb10000200480b000004c3000ac00005a5fb0a70002053520ad0ae5b60a30006c22ad09d0000030250250003c50250250006c20ba09c0000372e609a00081f86269b8696da39209e6e084002c02f02e02d3143150970447477460330962a241b, 0x3016496110563b82cd3327906ef4b02126b33af0da0b10ac0490a700005a4ef0ac00005a5bb0a700002f02e81f8626e009a02d69d09c69b39001884501744e3df05449f4b00a30a76110ac3010b008267868979285a2cc0b10da0a300005a4d3, 0x990000ee31e5b60ac00002c6da81f69b00d1f101801703f02d02f02e0447470477462a284086286939209e08003e45573843025518405f03d75665e3cd0960220b245608643f12b41c02544169d44909d0a303341b6e009a09c3908450a75bc, 0x224550b245608644181f69d2a274701801703f6da00d18405f03d75608065e0473cd43f12b41c02544909d69b84086286939209e7384302551f10a30a70ad0ae1710992730746555b532432006f08c0740000170ac81f0180995b606f1ae156, 0x2d02245608509f0ad4842b87908567c57be7c67bf01b0990a761364c1260844940ac00063608408400002f02e02d0550a311a0a700002030f0a30002734901916134b20550990000200550550006c213308c00002c02f02e04403e02d746096, 0x32300c04105e06682982a82c82d78e86286939209e39084002f02e02d0576f56e720738c69431067e0b40f76686b939900c0006ba6a839b0b400004c0570570000c605705700039033012633549465b08406f6ba6a86584ce1740724d00b1000, 0x2d02202f4550b245602e81f8626e009a69d09c6da39269b0180b105761363305e0664940a60005940aa06600000314b05e00002d81f69d09c69b39002f02e0a700c04111a31005700005a4d90410000176ea7f47ef81f0188450a669b6da4dd, 0x3908406c47c48450220441f118474774603e05f03d0470962a24557563cd7380b243042245625508644143f12b41c02544909d2333f707408c0ac0a62734901914b20a861309900c02500002f45502e81f8626e009a02d0660a863300c0a8000, 0x40e4432a21f244c4b209d08c00004c0200340340006c223907400002c02f02e02d0227380b245608640c09674644b06103d00081f01801703f00d02c02d08065e6e27c276e7e87e985c7b97ba7bb02f02e8626e009a69b8696da39209e69d09c, 0x994900a61ba21804164b6136a886f3c417a33c16d20a3a46e75520a80aa0ac08c00005a4bf0ac00004c15b0aa00004c2ed0a800000388c0a60004364f209900081f86269b8696da39209e02c02d69d09c84002f02e45563a08b03e1bf0613d6, 0x7d81f8626e008709a69d09c08c19174c05704155f2d604100002c02d02202f02503d45563a08b02e03e0614430804311bf3d62a244c2333f865e03443e12b41620e81f69d09d07d86269b8696da39209e84000d40e1f26e008709a09c39008c, 0x8308300002f02e81f8626e009a6da39202d02200c61308c45563a45663409908c0006360ab09900000c02f02e81f8626e009a02d0220b206645663363a08c00005500c00c00002c02d02f02e02503d45503e1bf3d608065e63a0342a244c110, 0x2f02e02d02209700d0740994550b203d4560441c908674643909607400002f02e02d08b03e06140e43b1cb09900009702c02d08065e02f02e81f8626e009a02503d45507463a03e0341bf0873d62a244c11004100c08c12608355f074000594, 0x8b03e4560341bf06168c0873d640e43b4432a21f244c07d11023309d3f84f301f25404105708c12608355f02500081f86269b8696da39209e02c02f02e02d0220994550b203d4560441c908674643909609700081f86269b8696da39209e02c, 0x962a24550b245608643f05707f41b02500003731b05700002581f8626e06da02c02f02e02d0441bf3d62a243e07f31a41604100007402c02d08065e02f02e81f8626e009a69b8696da39209e84069d01801702200d09702503f03d43145563a, 0x3e0420330962a24557380b243042245608643f07f41c41b1eb05702b4490413cd1140056ed2c704585287476f86366107417855e02b00004c30a07400005a3a004100002c02f02e02d02281f6da69b8623928696e009e02504174774603e033, 0x43e44c45644340e07f08307d11068c2334160623f887801f00802a86209765e6a92ee16b3a555302a00005a66b0970006ec8528668673be2533a769803a2c10f72d708008300043650108000002557802c02f02e00a68309a02d022744747746, 0x32c54d44d01600000d32a11e0b10003c502302300008b0b24710ac0000aa0860ab0004368870aa0004523e834027647142241d0990000031c802b00002c02f02e02500a68309a6ec02d02257802b0441bf06103d3d63c74554212a238763a08b, 0x5084af0d901600054a2fa24a62b0b500001654989f2fa89714b50663b88e01600042746a12313b7628890934ac55054f5462802e85b462c33e0930000c60600600000b64f350f0b41230270765d30b40000165af5492fa0b400088d2296d9016, 0xe51eb1ee4770393dc1f11a446a2ab0a950250314e88e5745732100390003e845b30e3f81540e546a3da4060233f31ee3dc14301781f6da70969b85569d8543923903912ab2e134a6de11e1580b11a41f10b40600930167528910b588d229509, 0x1d21928a22211427ce7c001968b81e6847006ff6e40600ef0600003db0600600003c125a27a2824e506000047b01781f6da28e69b69d85404a04a0004704527464114153da3e870746f40a0dd04a42203944c0cd04a00040a43945247b34a154, 0x4e219222118b7ce7c02c76c376f27a5440900390004c747b39206039086c01926e28e01900047b84003939169d6714e201901900069d6ed1d819231f8a22211420197a72c77107706820190004c769b69f0604e20600003926760bb69b81f0c1, 0x5020a931f1d87b07b169d4342aa6dc34a14e35f3515f45bf2260670006744c706031f1d87cb8557fa7b039179e3a02af0600006744c72828576ed4e21d819206722118b7ce7c02c76c376f27a5440900600006744c728200d28e06731f8576ed, 0x3ec59376d47b0196740391c81a30607b737606700e4e219221c22100e00078c8787b737639f5035020a967469b85569d8622e12ab34a00f00e14e2f82af88e07635130457331517f0b62630482e800e00055552704849f4970480007b7376503, 0x3e846f40a76d0dd45742346a45b22e2823ec30e44b3f85931960351540e54061eb0233253f310f4c701604a00600600000e82f0068546766ed3927fd67400738f0060000ac3da3e846f40a4234c71540e51ee3dc1eb32545730e40643971473f, 0x1c00700045227642245c0062a01bf3d600600000600743971473f46a3ec59300e73847163a45b45c62142124e42719522d4100060000064393da3e702846f3cc30c3f91552276db19500e0000ac3e83e746f00700043971473f47b4700ac3da]
private def sub_c_0_8 : List Nat := [0x86268324f24c34531d3cd4397140aa09927600d73f4564704173f84271c82e95930b210d65c3ec12a00e3f100e0006ec6e867412b65e6b701e69b85569d7fa3900b73d42ab1f679e66d1b32ee32931d26752660f1061d10954ae00e0003d305b, 0x28224c0990ab24f3cd12b74400644347073834543929f27645647b12302707629200e6ed00f22b1b000d00f0006836ec6e87ce2c77c76e98668673be86525377077e3a708368b03a2bd0f76af44c0803333777395de00f0002828573927fa79e, 0x1e28e0161c801600001e01635249f2052c414b5c35c035101600001e7b737648e01931e01601c0e753d5371670160007b737626a5bf35701c00001e0163515bf01600001e53932d5c65c201601900035f7cb7ce6ed7c787187474a362016000, 0x3f80ab12b74400644341742745c1bd3d60073f129f4564c747b00f0166e86ec68300e6ed2947ce2c77c76846e985286676f8673be87486525377077e3a708330968b66138c03a2092bd0f76af44c3390803333013776182cf1e40a44b8006000, 0x6103d3d63c74554212a238763a08b43e44c45644340e08307d11068c2330623f887801f00869b69d86204109785784009c09d6a92ee3a51fd1f264320e1d109512b4ae65e10600648215900700024f3cd24c28209947073847112a439345276, 0x2c768405c85277e76f86500f30166133462e33900e00002030900f00002c02f02e02d0077462a209602203e4550b245608643f02a02500a68309a6ec8620976a92ee3a532962900e00002502a00d02b02c02f02e00a68309a6ec02d0220441bf, 0x68309a02a00d00774774603e0330962a24550b245608643f00e41c41b00f8770628780133ee00846e7a36eb66d2ee3286290070000371fb00f00002c02f02e02d0077462a209602203e4550b245608643f02a02500a68309a00e0056ed00822c, 0x86200900887101c00002d02f00f45573802e43b0160613d641b03301900004c2a001600002f02e02d08b03e1bf0613d64442a200f00002f02e00e00f6836df00a00e00004c0372e400f00003700214900e00002c02d02f02202e02500a6ec, 0x2d74b202300002f85179f7aa17762d5512f10230000077b737600d02d0220b245608642273802f02e1cd0441bf06103f40c3c743b44a22d12905f3fb3f018601f00000f0a80160160003a502f02e02d45562973832843b0160613d641b033016, 0x3cd0870224550b245608644181f69d1eb44909d11469b6da40c1f109c39216b5542c20232080d04ae02300002f02d0224550b24222333f700a81f69d09d69b8696da39209e09c3908408526686b162932002378e2fd8567e37944a86ba0f7217, 0x17830b7908567be7c655e7bf3c001b0a338464c01600000700a6e002d00d7b737602f02e0962a287f03f0473cd08781f69b3906ea02366507817830b55102512060f02300000313a02500000700a6e002d00d7b737602f02e0962a287f03f047, 0xd85202d02202f00f4550b245608602e0166ec6e27b785c6ea6c400a7c23767b97c481f6da6e076e7ba69b3927e87bb39086909e7e94ab83b01f74474774641c0330962a21eb41b43987f44903f1140473cd1290873f20232ee66a665078327, 0x57889b70b00d08589548402800000313402c00005a68202a0006c20280280007c87ca7e76e87cf7d07d285d3a439c7ad68802800001985201c01605702301600002300869b04186900a8386da023000878871842023023000840841023000007, 0x4202233526d12508c55e07e3c202c11a03349002c0004364c403300066166702c0006c20b902a00001666101902d02202f00f4550b245602e84587787677e8748658737707cb0280090743386af81f6e930101e02a63709c3df75205652802c, 0x3a102c0006c76a23a303900000702d7446e008702f0224550b24227471eb02e7462a24494560860964412333f781f69d09d11487f66102c6316122161770334b155e0352d402c0004364c30350005940a503300000702f02e02d7460962a287f, 0xb245608602e79085687887139206284039086f84c6e27b785c6c400a02a7a07c23767b97c46e07c676e7ba01f7e87bb74774641c7e97be0962a27bf40c43987f01b0a11f103f0473cd1290c802c30b1b507468903504f6e56f90390f16b16c6, 0x973906ea00a6da6e02fd39201f7f47ef74474774641c0962a21eb43944987f11403f0473cd08703568930b1783c155e01600000702f02e02d0220353b83736490350000202ff03500000701902802305700d01c01638c66102d02202f00f455, 0x78458766fe85266176f38137e46f02300000701f46f02376c01f00000204c03702302300043e4113dd1e934d74041645305d1bf46d02300003734d01f00000701902d02202f00f4550b245608602e01666102801c02305700d02c00869b7cb, 0x48f03d1b941602c0000201b803d00059409b03900000301203700000701e02807a57802c2be06f35664102800000343202c00000314702800002f02e02d02200f4550b245608600e01600a68301f8570056ed7c02c77006ff02307464a023000, 0x49f0ee26103f5b20a705103f0000202fb03f00000307603d00059c61017403700000a0230456ed0976a969b39028124612739867a8623926d76be7cb02f02e02d02200f4550b245608600e01668301f01e07a03706302c2be2bb08103959f055, 0xa0230456ed69b3906e82810976a939d68902f02e24612700e02d02200f4550b245608601668301f7cb6ec0a80282f33922650413a56683986cb86269d02a01e42202c03703d03f5270ad49f58f5c602c00000712700e02f03d35652759b642, 0x45608601668301f7cb6ec0a80282f33922650413a56683986cb8626d76be69d02a01e42273802c57834f04a03f2b005126a04809f02a00002004804800000356705100000e02d0ad05e06604a4990390ee59c04a0000d15c658f5664df04a000, 0x8673802e01e00a6e86ec68301f0230456ed69b7cb2810410972463906a90a812739d6890282f302a06f07064559c0370551740490ee57834f2f449901e00000a0230456ed69b3906e82810976a939d68902f02e24612700e02d02200f4550b2, 0x12505303700005444e02a06d6030b30ad74860402c0002c301a6050ae02a00081f01801702307a09105449f2051a702859e5bf0920ae59c60560329302300006f0702b002800007908905053d06e07702300000e01602d02202f00f4550b2456, 0x4a00000304904900088e0764880490003df44e02c07a01403709f08a16703f2fc0a621351248a1fe48804806c0715881c404141802c0003df44e58b6521c40414180480006c21c60410000030d603f00044e0370b358c51503700044e51810b, 0xf02f45502d7380220b245608601e0176da81f01869b3926de02e00e0168626e001f02384001931506404602c03d39084c07a01403704909f03f2fc0982137a079b48a04807e6c76a264a86b04f04a7a503700002004a04a00030930b794851, 0x1a02a08e73957a57921301a00008109201a03773947957d29c0a603800057c0380852ce60503700002d00e01601e02f02e02200f4550b245608681f8626e001f0230466da3926de01906469b84031501801773805402c08103702a06d02c000, 0x6ba6b40e20487908567c57be7c67bf01b3c327e11a04a0006360e00480005940a003800081f01801716703f51202a00003801a02a0b31fe03701a0000376030850ad7486040370007394796044780a603700003773957d6040a602a0002c320b, 0x25a25401b0a701b00000305805100081f8626e00188456da39269b0220b245642208509f4895180382b810b1256b36c608d56f25a25404a0563ac6c705000081f8548550b90177096e27c276e7e87e985c7b97ba7bb69b3906c47c46da39278c, 0x220b245608601681f8626e001f0236da3926de01906404602c01801701a07a7380141b105002a6e27c276e7e87e985c7b97ba7bb69d09c69b3906c47c484519448951810b1255e00510565134876494900b003c7908567c57be7c608d5527bf, 0x1b00001e81f01802f02e02d02200f4550b245608600e0168626e001f02304601701a07a6da3926de01906469b39005351248a02512004e5dc07e6c76a264a86b04f30b69a6fd05400081f01812544d05151305300002d02f00f45501e00e02e, 0x10b5121200c256c3303356521c404141805000002d00e01601e02f02e02200f4550b245608681f8626e001f02304601801701a07a1b16da3926de73801402c01906469b84031505001b2100542ce10b51212004e0c256c3303356521c4041418, 0x5019448951810b12505305156b4900a648732006b5df8596a80550846b349d0c301b0005940c905500001e0174797396da3926de00e02f02e02d02200f4550b245608601681f8626e001f02373801804601a01407a69b840019315210085054, 0x1e81f01802f02e02d02200f4550b245608600e0168626e001f02304601701a07a1b102a01b17435032f05e2f401b00001e02d00e01602f02e02200f4550b245608681f8626e001f02304601801701a07a02a1b16da3926de01906401b739479, 0x5300008a2fc04300001e6da3926de00e02f02e02d02200f4550b245608601681f8626e001f02373801804601701a01407a69b84001931501b20208e1fe0507521090530434bb64e58b1c404141801b00075210956d053000518515762050000, 0x4550b245608681f8626e001f0230460436da3926de01906469b84001820278b48951512305388976202448b73919100c05752d0566b46c71830380586496686b903c05b49a0ec0380006ba6a839a05b0005940df05800000308805700000313b, 0x8601681f8626e001f02373801804601701a01407a02c01906469b39084542201b2130b358300104303817d74c05e05344d0240af48832007256c64704e22648703b52c04008f4a703508d25a25404a01b00001e01702d00e01602f02e02200f, 0x5421019448951812505156b48706b8596a86a20556b31830c36b44a504800100081f0180172021fe0500240002130b300151651574c20256c3243200245891c404141800100000303102400001e6da3926de00e02f02e02d02200f4550b2456, 0x1931501b0272c30017522fc0312100a62134bb07102a1fe5881c404141800100000307b03100001e01701b20b81f0182c30276da3926de00e02f02e02d02200f4550b24560860168626e001f02373804601a01407a01906469b840315001024, 0x4550b245608600e01601e81f8626e001f69b3906da39201801973826d07e01b6c76a264a5d05ca86b2d030b01b0000c607c01b00001e6da3926de00e02f02e02d02200f4550b245608601681f8626e001f02373801804601701a01407a69b840, 0x12004e56c02700001e01700109203d6da3926de00e02f02e02d02200f4550b245608601681f8626e001f02373801804601a01407a02c01923e06469b84031575209f03f2fc21021302a48a78b01b58b6521c404141801b00002f02e02d02200f, 0x2f02e02200f4550b245608681f8626e001f0230466da3926de01906401801702c01a07a00108103d0490396b36b901b51532f21020212674c44d0274875125830310c46ba6b40cc0010006da39281f8628596a86a20553b649e6b40d5031000, 0x17501400001e81f0180010736da3926de01906402d00e01602f02e02200f4550b24560868626e001f02304607748a07001733b7e773802a51251802512004e21001b47848b01400c0a264c7cf7ef0f200c00012674c5dd01b00002d00e01601e, 0x2419408a1672fc4884900147cf7ef01b2fd6ba6a87900250d56c700c0003a239a6f002500001781f01833b7e78458627cf7ef2fd0f27e349b79403a0c38516e55cc2cc3a84ea08201b00081f8626c66da39200e02d02202f04f0ed55e55d6c7, 0x10000140190140000372c320b57901900020208e74860460020b01400001e81f01800107707307002d00e01602f02e02200f4550b24560868626e001f0230466da3926de01923e06401733b7e769b84084573848a0336b100c20208e1fe78b, 0x2d00f45501600104474774641c76c1eb00100000100d01e81f8626e000e01602d02202f00f4550b245608602e40c41609606a74600100000e01e02f02e02d02200f4550b245608601681f8626e001f02301801704600106f07007300c07a014, 0x2a243b15042b3e924f44c4191ef0160000200d701400000b00c00107f00d02f02e02d12b3c703406a08674640c09600f00000702f02e02d02200c0441bf41620e0861ef45600c00000102f02e02d7477460360962a208643f00c00000e02f02e, 0x10d2823f801b00002d00101465e2520ab01900002d00c0013c712b65e74702202f08624c45605f0160b23f03fb45542101812a3f10180003e60180180003c502101800002000201601600005927645641d42d46b46a62145546d08b1bf3d62a0, 0x1cd3f809902340e00a0066e80037cb7ca6ed7e72c70457cf85276f66130b0120030004c728227a3c15b301200000301200300000d1c802631310a0126b757701e43285569d1592be1f632c88e01200000d1c85774328572be2bb24001e00005f, 0x447462a209600c00107f00d02b87f00600000c00102f02e02d02200f65e7442d10141bf06101840c0194560b20ac45542144312a01b3f10030160060030003fb3f019a00600000700b00c00107f00d00e02f02e02d02204206818828224c061, 0x4743900602300a00f86200901c6ed00868485276f86304566130b37e64a00100000b00e02d02f02e00304474700c00107f00d74412b3cd04700602300a6ec03e8770620138783ee46e0087a36eb66d3290a862900f00000b00702f02e02d003, 0x2e01100000101d00f00000800141f00e0000090063cc00d0000090063e800c00000800145300900000600740a00800000302200600000101100300000b00702d02f02202e00e00100c07f00d00304474474774603e12b0360964553cd0860b2, 0xc01c03001d00001400303201c00001900c40e01b00001801101901900004c2a30190000160067650180000140030111c101600001200f00800601300e4e001400000600759001300000900c00300d00e00601101201200004c17301200000f, 0x180030112a402200002100600800701600d00e00901b09400800001b01c00c01f00637501b00002000e01b19702100001b01c01f00600c53e02000001600700d00600100804d01f0000160060e501e00001b00601c00c01501500001b006, 0x255a00200001d01500601101e00801f0030010176ec0523370056ed04b2c78a286685286707516c00400100005a54800400001100300400300000800670700800000802300901000e02900800001c00600c01001000002200c019443023, 0xb0650020000020050060223e400200001900c43b0050000020140071ef00200000400b00500f65600400000202000e19900500000100301506900400000202000b06a00300000201600d41c00200002101300f00c01001e01b018006002002, 0x300101500400502800100000101500400209100100000100a00100000400100300200501a0030000053760050000017b7005000002012]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 12 12 4095 63 4396 96 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 1581345 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 1581345 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 1581345 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
