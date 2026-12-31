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
private def cube_s : List (Nat × Bool) := [(155, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 1581345) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0xd0630007a64b0002e14b0002e04b, 0x4c0630002c0630001c0630000e063, 0x1802d08b1800f08b1405908b1402d08b, 0x1c06908b1c05908b1805908b1803908b, 0x1002d18b1002718b1001718b1000f18b, 0x1803518b1801b18b1801718b1006518b, 0x1c01b18b1c01718b1c00f18b1805518b, 0x1c02d18b1c05318b1c03318b1c02b18b, 0xc01728b0c00f28b1c05918b1c03518b, 0x1400f28b0c02d28b0c05328b0c01b28b, 0x1405928b1401b28b1402728b1401728b, 0x1c02b28b1c01b28b1c01728b1c00f28b, 0x1001738b1000f38b1c05928b1c04b28b, 0x1800f38b1002d38b1002b38b1001b38b, 0x1803338b1801b38b1802738b1801738b, 0x1400f48b1805938b1802d38b1805338b, 0x1405348b1401b48b1402748b1401748b, 0x456710004547101405948b1402d48b, 0x4da710004987100055671000496710, 0x45e7100045c710005da7100051a710, 0x5a4710004e0710004a071000460710, 0x5e67100056671000526710005e4710, 0x454810005ec710005aa71000568710, 0x5da810005d68100055681000456810, 0x45e8100059c8100051c8100045c810, 0x5e4810005a4810004608100049e810, 0x568810005e68100056681000526810, 0x45691000454910005ec810005aa810, 0x45c9100051a9100055691000496910, 0x4609100049e9100045e9100051c910, 0x5a4910005a0910004e0910004a0910, 0x5e69100056691000526910005e4910, 0x456a10005ec910005aa91000568910, 0x568a10005e6a1000566a1000556a10, 0x566b10005e4b10005eca10005aaa10, 0x5ecb10005aab1000568b10005e6b10, 0x5a4c100059cc100051cc100051ac10, 0x5e4d10004ded10005aac1000568c10, 0x5a0e1000460e10005e6d1000526d10, 0x460f10005ece10005e6e1000526e10, 0x5a501000566f10005a4f10004e0f10, 0x5ed010005ab010005e701000527010, 0x4566180045461800569310005ed210, 0x4da61800598618005d661800556618, 0x4606180045e6180045c6180051a618, 0x5a4618005a0618004e0618004a0618, 0x5e66180056661800526618005e4618, 0x454818005ec618005aa61800568618, 0x5da8180051a8180051881800456818, 0x5a4818004608180045e8180045c818, 0x5e68180056681800526818005e4818, 0x454918005ec818005aa81800568818, 0x456918005d49180059491800554918, 0x51a918005989180049891800556918, 0x45e9180051c9180045c918005da918, 0x5a4918005a0918004a091800460918, 0x5e69180056691800526918005e4918, 0x5d6a18005ec918005aa91800568918, 0x5aaa1800568a18005e6a1800566a18, 0x568b1800566b18005e4b18005eca18, 0x5a4c180059cc180051ac180049ac18, 0x5e4d18004ded18005aac1800568c18, 0x4e0e1800460e18005e6d1800526d18, 0x460f18005e6e1800526e18005a0e18, 0x527018005a501800566f18004e0f18, 0x5ed218005ed018005ab01800567018, 0x498520004565200045452000569318, 0x45c520004da5200049a52000518520, 0x5a4520004605200049e5200045e520, 0x5e65200056652000526520005e4520, 0x454720005ec520005aa52000568520, 0x51a7200049a7200049872000456720, 0x55e7200049e7200045e7200045c720, 0x526720005e4720005a472000460720, 0x5aa72000568720005e672000566720, 0x4569200055492000454920005ec720, 0x49a920005189200049892000496920, 0x49e9200045e9200045c920004da920, 0x5a492000560920004e092000460920, 0x5e69200056692000526920005e4920, 0x456a20005ec920005aa92000568920, 0x5e4b2000568a20005e6a2000566a20, 0x51ac200049ac2000568b20005e6b20, 0x5aac2000568c20005a4c200051cc20, 0x526d20005e4d20004ded200049ed20, 0x460f2000526e2000460e20005e6d20, 0x527020005a502000566f20005a4f20, 0x5146280045462800569320005ed220, 0x45c6280049a6280051862800456628, 0x4606280049e6280045e6280051c628, 0x56662800526628005e4628005a4628, 0x5ec628005aa62800568628005e6628, 0x516828004968280045682800454828, 0x55882800498828005d682800556828, 0x45e8280045c828005da828004da828, 0x5e4828005a4828004608280049e828, 0x568828005e68280056682800526828, 0x566a2800456a28005ec828005aa828, 0x5eca28005aaa2800568a28005e6a28, 0x49ac2800568b28005e6b28005e4b28, 0x5a4c280059cc280051cc280051ac28, 0x5e4d280049ed28005aac2800568c28, 0x526e2800460e28005e6d2800526d28, 0x5a4f2800460f28005ece28005e6e28, 0x527028005e5028005a502800566f28, 0x569328005ed228005e702800567028, 0x5d6730004967300045673000454730, 0x4da7300049a7300055873000498730, 0x45e7300059c7300045c7300051a730, 0x5a0730004e0730004607300049e730, 0x56673000526730005e4730005a4730, 0x5ec730005aa73000568730005e6730, 0x568a30005e6a3000566a3000456a30, 0x566b30005e4b30005eca30005aaa30, 0x5ecb30005aab3000568b30005e6b30, 0x59cc300051cc300051ac300049ac30, 0x49ed30005aac3000568c30005a4c30, 0x5e6d3000526d30005e4d30004ded30, 0x5ece30005e6e3000526e3000460e30, 0x566f30005a4f30004e0f3000460f30, 0x5ab0300056703000527030005a5030, 0x456a3800569330005ed230005ed030, 0x5aaa3800568a38005e6a3800566a38, 0x49ac3800568b3800566b38005e4b38, 0x568c38005a4c380059cc380051cc38, 0x5e4d38004ded380049ed38005aac38, 0x526e3800460e38005e6d3800526d38, 0x4a0f3800460f38005ece38005e6e38, 0x527038005a503800566f38005a4f38, 0x5ed038005ab038005e703800567038, 0x556a4000456a4000569338005ed238, 0x5eca4000568a40005e6a40005d6a40, 0x5ecb4000568b4000566b40005e4b40, 0x5a4c400051cc400051ac400049ac40, 0x526d40005e4d40005aac4000568c40, 0x5e6e4000526e4000460e40005e6d40, 0x527040005a5040005a4f4000460f40, 0x569340005ed240005e704000567040, 0x5e6a4800566a4800556a4800456a48, 0x5e4b48005eca48005aaa4800568a48, 0x49ac48005ecb4800568b48005e6b48, 0x5a4c480059cc480051cc480051ac48, 0x4ded480049ed48005aac4800568c48, 0x460e48005e6d4800526d48005e4d48, 0x460f48005ece4800526e48005a0e48, 0x5a5048005aaf48005a4f48004e0f48, 0x5ed048005ab048005e704800527048, 0x566b50005e4b5000569348005ed248, 0x5ecb50005aab5000568b50005e6b50, 0x5a4d6000569358005ed25800569350, 0x5a4e6000568d6000526d60005e4d60, 0x5ed260005aae6000568e60005e6e60, 0x5e6f6800526f68005a4f6800569360, 0x5a5078005ed070005e707000527070, 0x890620100569380005ed28000567078, 0xa9062010a1062010990620109106201, 0x9946201091462010b9062010b106201, 0xb9462010b1462010a9462010a146201, 0xbc462010b4462010ac4620109c46201, 0xb4c62010ac862010a48620109c86201, 0x99882010bd462010bd062010b506201, 0xb9882010b1882010a9882010a188201, 0xb5082010b4c82010ac8820109c88201, 0xac4a20109c4a2010bd482010bd08201, 0xa48a20109c8a2010bc4a2010b44a201, 0xbd0a2010b50a2010b4ca2010ac8a201, 0xb44c2010ac4c20109c4c2010bd4a201, 0xac8c2010a48c20109c8c2010bc4c201, 0xbd4c2010bd0c2010b50c2010b4cc201, 0xb4e22010aca22010a4a220109ca2201, 0x9c883010bd622010bd222010b522201, 0xb5083010b4c83010ac883010a488301, 0x99ca301091ca3010bd483010bd08301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xb4ca3010ac8a3010a48a30109c8a301, 0x9c8e3010bd4a3010bd0a3010b50a301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xa4a230109ca23010bd4e3010bd0e301, 0xbd623010bd223010b4e23010aca2301, 0xaa0c4010a20c40109a0c4010920c401, 0xa48c40109c8c4010ba0c4010b20c401, 0xbd4c4010bd0c4010b50c4010b4cc401, 0xb4d04010ac904010a49040109c90401, 0x924e5010bd504010bd104010b510401, 0xb24e5010aa4e5010a24e50109a4e501, 0xac8e5010a48e50109c8e5010ba4e501, 0xbd4e5010bd0e5010b50e5010b4ce501, 0xb4d25010ac925010a49250109c92501, 0x9ca25010bd525010bd125010b512501, 0xb5225010b4e25010aca25010a4a2501, 0x9a50601092506010bd625010bd22501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac906010a49060109c90601, 0x9c926010bd506010bd106010b510601, 0xb5126010b4d26010ac926010a492601, 0xaca26010a4a26010bd526010bd12601, 0x92507010bd626010bd226010b522601, 0xb2507010aa507010a25070109a50701, 0xac907010a49070109c907010ba50701, 0xbd507010bd107010b5107010b4d0701, 0xb4d27010ac927010a49270109c92701, 0x9ca27010bd527010bd127010b512701, 0xb5227010b4e27010aca27010a4a2701, 0xa49280109c928010bd627010bd22701, 0xbd128010b5128010b4d28010ac92801, 0xb4e28010aca280109ca28010bd52801, 0x9ca29010bd628010bd228010b522801, 0xbd229010b5229010b4e29010aca2901, 0x728831106a88311062883110bd62901, 0x7b0831106ac8311062c831108288311, 0x7b88311083483110734831108308311, 0x6aca311062ca3110728a3110628a311, 0x734a3110830a31107b0a311082ca311, 0x93943110835431109b1431107b8a311, 0x735631109b1631107b1631109414311, 0xab9a3110bbd831109b963110b356311, 0x6acc41106a8c4110628c4110ac1a311, 0x7b8c4110834c4110734c41107b0c411, 0xb3d64110b35641109b1641109b14411, 0xac1a4110ab9a4110bc184110bbd8411, 0x835451109b145110831451107b14511, 0x831651107b165110a3d451109394511, 0xb356511083565110735651109b16511, 0xab9a5110bc185110bbd85110a3d6511, 0x831461107b146110b41a5110ac1a511, 0xa494611093946110835461109b14611, 0x735661109b166110831661107b16611, 0x9c586110bc186110bbd86110b356611, 0x73544190bbdc6110ac1a6110ab9a611, 0xa4144190a3d44190b35441908354419, 0xb3d64190b3564190735641909b16419, 0xac1a4190ab9a4190bc184190bbd8419, 0x828e51906a8e5190628e5190abdc419, 0x830e51907b0e51906ace519062ce519, 0x83545190b34e5190834e5190734e519, 0xa3d65190b35651909b165190a3d4519, 0xac1a5190ab9a5190bc185190bbd8519, 0x9414719093947190b3547190abdc519, 0xb3567190735671909b1671907b16719, 0xab9a7190bc187190bbd871909396719, 0x7a9062106a906210bbdc7190ac1a719, 0x7b10621082d062106ad0621062d0621, 0x7354621083506210735062108310621, 0xb3d66210b3566210735662109b16621, 0xac1a6210ab9a6210bc186210bbd8621, 0x9b168210b3548210735482109b14821, 0xbbd88210b3d682109b968210b356821, 0xbbdc8210ac1a8210ab9a8210bc18821, 0x62d27290829272906a9272906292729, 0x73527290831272907b12729072d2729, 0xb3567290a4947290835472908352729, 0xab9a7290bc187290bbd87290b3d6729, 0x83549290735492909b1492908314929, 0x735692909b16929083169290a3d4929, 0xbbd89290a3d692909b969290b356929, 0xabdc9290ac1a9290ab9a9290bc18929, 0x7a928310729283106a9283106292831, 0x735283108312831082d283106ad2831, 0x835483109b1483107b9283108352831, 0x9b168310831683107b1683109394831, 0xbc188310bbd883107b968310b356831, 0x73549310bbdc8310ac1a8310ab9a831, 0xa3d4931093949310b35493108354931, 0xb3569310735693109b1693108316931, 0xab9a9310bc189310bbd893109b96931, 0x62d283906a928390bbdc9310ac1a931, 0x8352839073528390831283906ad2839, 0x9b168390a3d4839093948390b354839, 0xab9a8390bc188390bbd88390b356839, 0xa3d49390835493909b149390ac1a839, 0xbbd89390b35693909b1693908316939, 0x9b149410ac1a9390ab9a9390bc18939, 0xb3569410835694109b1694108354941, 0xbc189410bbd894109b9694109396941, 0x629020004a9020ac1a9410ab9a941, 0x5a1820004a1820004b1020006a902, 0x42a02000631820006a18200062182, 0x54302000652820004c20200052a02, 0x4b10a0006a90a0006290a0004a90a, 0x6a18a0006218a0005a18a0004a18a, 0x5c20a0004c20a00052a0a0006318a, 0x543920004c3920005430a0006528a, 0x6d3920006539200064b920005c392, 0x6d39a0006539a00064b9a0006db92, 0x40006daa2000652a20006db9a, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xb4000000a40000009c00000094, 0xec000000d4000000c4000000bc, 0x1340000011c00000114000000f4, 0x1940000017c000001640000014c, 0x1fc000001e4000001c4000001ac, 0x25c000002440000022c00000204, 0x2bc000002a40000028c00000274, 0x2fc000002f4000002e4000002d4, 0x36c000003540000033c00000334, 0x3cc000003b40000039c00000384, 0x55c00000554000003f4000003e4, 0x5bc000005a40000058c00000574, 0x5f4000005ec000005e4000005d4, 0x6240000061400000604000005fc, 0x69c000006840000066c0000062c, 0x6fc000006e4000006cc000006b4, 0x7740000073c0000073400000714, 0x7ac00000794000007840000077c, 0x7f4000007dc000007c4000007bc, 0x88c00000834000008240000080c, 0x8d4000008bc000008a40000089c, 0x9240000091400000904000008ec, 0x9a40000099c000009940000092c, 0x9fc000009e4000009cc000009b4, 0xa4400000a2c00000a1c00000a14, 0xa6c00000a6400000a5c00000a54, 0xaf400000adc00000ac400000aac, 0xb5400000b3c00000b2400000b0c, 0xb8400000b7c00000b7400000b64, 0xbbc00000bb400000bac00000b9c, 0xc1c00000c0400000bec00000bd4, 0xc8400000c6400000c4c00000c34, 0xcfc00000ce400000ccc00000c8c, 0xd5c00000d4400000d2c00000d14, 0xd9c00000d9400000d8400000d74, 0xdcc00000dbc00000db400000da4, 0xe0c00000df400000ddc00000dd4, 0xe6400000e5400000e3c00000e24, 0xe8400000e7c00000e7400000e6c, 0xeb400000e9c00000e9400000e8c, 0xf0400000eec00000edc00000ecc, 0xf6400000f4c00000f3400000f1c, 0xfbc00000fb400000f9400000f7c, 0x113c0000112c0000111400001104, 0x11840000116c0000116400001154, 0x19b4000019a40000198c00001194, 0x19f4000019e4000019dc000019c4, 0x242c0000242400001a1400001a0c, 0x254400002454000024440000243c, 0x265c00002654000026440000254c, 0x4de]
private def sub_c_0_0 : List Nat := [0x9fd4127fd03a2544e80d460009b2815130009b28051200129e885110013026b50d9512b68750f9552ae880004d92b2878004d92a6870009ad2764e80090d27679d0da1d44e87d12a214464e8004d927a3a0008e92753626c, 0x934002a7d50aa245493ae5aa400139288173544000550d0c66a80000fa4f470a72a9e001364eca9c00136496a9a001364e7a9800136494a96001364c4a94001364a0a92001364c3a90002434d6a1b51a82d4700129e604f3, 0x54aaa5550a954c00153aa554c2a95280090d1d253cc09ad3ce86c9da233064fc929cb51ea454992739aa54a1a97532634a292b3a263ca3a9b3a6644a492f3aa64ca59313ae65499a9d26a53000a292ba65ca69db26aa9506, 0x4506097185a0b2c79648008f554d6400058eb256410958e002534c5a94386a7a7c8fb54aa4553aa930a3cc78a9e00136476aa80023dc7caa600136475aa40014928f350bd57c1a75f0001542a915532c002c258c38553800, 0xe01c00529a8a018030008d119e33800a5319e34a618ce00294c6b8d91a13046800151694d29000a2159b186006013c2e525b55866109664b71568e327cc3979b0d5e45baab8004dcb00955560002a9648cb4e95540006d, 0xa00294d450080100044f8bb4ee9553c89e0029ed3ea540029fa618d800234c678d74c2348008d719e34d2f8d200233c69a5d1ac0000600f1a696c6900001803c69a591a400529a8b1a695c690014a6a2d2a8d200294d45, 0xa5319e345458d71a530c6c8da9663825a8dd13d2ec528c093e26262a631512c800a8b1a294c6b8ce98636a598d91c12d44f4bb182292608991692a44c0011769a24f49e000020058bb4ce2e8000080169945d0014a6a2805, 0xa771692853d8960029e53b8b400235a62331148002884f05007226e89e00235a6247b1300025ba8b1c5310004c09863425b4b60012c5458de9840025a8d719d2c25800097694c6d4c00012d4674c097400259a531a92d000, 0x8ad1b40046a4b519d2e46c00096226c5b8a317d2a46a0009612d46749f1362da548a29712b4568c6946300008b713527a4f0009912ec4d89a0013225d8b716c0026289716532264000962a2c6e8b20012cc4b89600225c59, 0x89c0022745ca774f52845c0011a527d318a9150004684c096931a5e4bf1c92f0008b298625a634c6002264528c11b63746f31b1c1fcbf9000961fcbf900116d1847000116cc698d0011b231c6f00116e26a518dc0023624f, 0x8ab1880025b4c717a284558c494a2a8004c09692c25e8a297e2fc5c0011362da588ce9812d4544b713931a544ad14629a5c4be9a2324508b518132c558c494a288008b11992945a001162a14580009662744e0011722745a, 0x8e2462395565d8c80c147200042465aad62e45840af18e4001372841962ed83c710011314444f280601fca6e50838c5dafe0d8c19999da3af192334690011712dc248cc002312428c80022ca613ae75c004623b47680045c, 0x5ff4ad8c93d4e4c807206c4dcccd6f13ea56002951c027ac02958000b67014452a000ccc554725b54a96d000664b649f52a000acd612ff8ff206411e62d2a22abc69664bc2391804f0332ab2ec3046a18baf11031c8002c2, 0x666bc43616f5a14c40024ea5f4c00023e3f282a321fc87d4bc0025b8b90fa1f0008c47f0fe0008b2984fc9f900116530a3e47c0022652c8c11b63746f8e14b62252e0009622244400116d08d2d0011ad3121ba580018c05a, 0x4c42604c00065cc9d71b1794ca999187d49aa9d55ccb1541b036af8672bfd8c4c5a9553d63d52a91552614788f2b22aab325b44f695a884e54c4f331b602c098d04554e001599805feb95760e44dc9d160117350bae97530, 0x41e83c0053c45a8b40045c4b71429e000a769569d8008d09811ca3900119d2d218430000349825babc0c2d340005048caf130acc999869a660016d52b50ccc834add666506990004e2b6867307a5600143a7117cb680046b, 0x2135087f360aae0012dc5c6c0d80004621fc3f8004594c23e6a10008c42744e8008a518236c6e8de22cc6b7ca7e0012c37c6f80022d88b116000dc8b85674f8002d45582ea9e8004734ed16a0f881100002598811000053c, 0x8bd574002588c3570002588a714c004674b47ccf980089d18932d5b0009b013026001560aec608db1ba37d59116daead0004b0dadb58008b6522ac8008d6988a9d580002a543a71996aa153098a7aab29f53f13b55e9e800, 0x54c26299d3465ebf18ab321908602c05630ac7d48ae45e06108baf156abae2053dab409aadab38b07ceae55eabf0cc130004bb0ce198008a680eaf8008a688eaf0008a69aaae0008a757129c530014f2aea534a60022e25b, 0x8b5584004674b4746b00004c09690d21a000158dda9750a4669a00062ebf8dfd33000bed8a1b9a6400054a874e2c003ed1493aaa0404cb54cb4a992764e00998396f5c8bc0df96c640c202a8b8584098000a94e34524eaa8, 0xa646a2999825f8c559916ca681610d30a5d75829f563ab957ab2414aca0012ec14828002299e1ac8000d3d3fab714ab15618a222cc6b7cac6002b0c584ac94a32d6200098e32c650014f2aea524a40022da564ac002aed3c, 0x4c000130a950ec003ed1493aaa0404cb54d5953b2e35b54ad853326301a4dcadd6424ac2c56604c0003586963f59800026152a1d38b000fb594b7afe614614b4b18a7d59400026152a1d38b000fb4524eaa8100261722f0, 0xad2c1834b150b0c81760ce2369deb5800600202b430b5fe5b2b4ae15e0160c2b20ad4000de1e762ac1834d690002fab3a77ad00008d16f50d59c000a90fb4524eaa81001542c321aca00054b000fb4524eccb04c9c1432da, 0x89c4108200089c2945280089c9ad358003e6862ae55eabf0ceb5800600202b52764e0469722f02585b1902fc3055a800300100b4ab556b17c9dc8daecad26feb63240ad5a80031f6321a4402fcad8001800805a4c2d7f9e7, 0x9dc8daec258c902b31f588336b7800234b913baf02586a08b98265ebf18ab324303229a0ce558b095a9f3ad75b6b12224030cab70004ba9921943200115100a0100115111222001509358a5208d86b68004b6d85b0800, 0xae20018e2c00af5c0000580acc9ab78001001f597d6a00026054ad26001f68a49d54caa26588004c576b2d6a626a1983d6e4eca42b78ce664c6034d661964b1998565c6bb1972e12303955647d210b2165c79aa51e2aa026, 0x5542a6bb8001555c2ba5754e62a6572aa94f442bb00024e4555c5715cb5c89e9695f75d40012758f32e6b50da8d4168327322aae2b8ae5ae44f6b9d7400141d7dd084e6450b4a87ae60015bae41cf5c800127372b957d93d, 0x57455576aeea96434d6a1b51a82d07a114249ed0a3cc2e18027155f5e161ab7af24aabdd760015e8c32b8af600064986a0eb96840e1af400161b180ae2098bd790006e42d31caf00028357790d35a86d46a0b5dc004cb, 0x98d31e644c999527a4fca094328a51ca494b396734e79d13a6754eb9d924a49c9492b25a4bc989333fa7fd00a0340a81d04a0b26abc915230a4ebe0004d8a9536c8698135a79c7d8eb1f23b47b8f11e6bc80010493598d78, 0x9ff40280d02a0741282c9aaf28282ba875164a6be90819e2fd39ad26015f89557c27a5011406c5d6cbd4617f22ca5abf8005a4c7c9557e000ac89557c5715f40026c94f27686cc09ad2a254caa9572b256cf390d30661cc4, 0x52ca4cd3d8100042067a7d5a42fc5e2a1b00001360ce0db32e53c9da1b3026b4a89532aa55cac95b3ce434c1987312634c79913266549e93f28250ca294729252ce59cd39e744e99d53ae764929272524ac9692f2624ccfe, 0x9913266549e93f28250ca294729252ce59cd39e744e99d53ae764929272524ac9692f2624ccfe9ff40280d02a0741282c9aaf2829ff19c2c91821245f3aa971e8c5626e48e9d9e94590e212000a53514040080006f55c16d, 0x61c3891fb300d8a88e8c24480369d999b338ffe302698bf1cd219d10009853146200c96e2e25889716633a5a4c8975278074d91529e44d4c66f18723f3326a253c9da1b3026b4a89532aa55cac95b3ce434c1987312634c7, 0x941286514a394929672ce69cf3a274cea9d73b2494939292564b4979312667f4ffa0140681503a094164d579afe5742bd8019cac894a84b02b49139bc4dc4b0a720a570b14c30f9174a59722ea350664c193c284cbd7db14, 0x8ce96a304568be972c10008b298a26a3f3f47a8c4a2c7c55140018530cafe120004d8985314594b519c040068c496e25c4e4b11713206d99729e4ed0d98135a544a99552ae564ad9e721a60cc398931a63cc899332a4f49f, 0xa0741282c9aaf28282b8ceafe576c02b22524b14226e37960569227a0e746122961f23e40026200d18a2e25b4c3164aead2564b917513c2846a0ccd0861cafcc1b2f47f516c119c7fc369213b36603e43627e1f200127a58, 0x53d514002b28484a56928437a7440026c0db32e53c9da1b3026b4a89532aa55cac95b3ce434c1987312634c79913266549e93f28250ca294729252ce59cd39e744e99d53ae764929272524ac9692f2624ccfe9ff40280d02, 0x9d924a49c9492b25a4bc989333fa7fd00a0340a81d04a0b26abca714ee45139cb696f2e25ccba9772f25ecbe97e49962109526614ae9d1a8ab48648cc30d41e840e1278bcd9288149ca517e16b378b5d6c1413a20005e1ba, 0x97e499621093a35e959424252b49425811f2002bd2d21782e54f57a0009b02b86d1f2a01054cb94f27686cc09ad2a254caa9572b256cf390d30661cc498d31e644c999527a4fca094328a51ca494b396734e79d13a6754eb, 0xa1b27e494e59fd2da5449d98728249ce69ff2de54cc494325273d009712aa634a292b3a280cb995731e51c969d340a5d4ac9912924bceaa072ee56cc994b26275d0497932a4cceca0b2f64d5791f29c53ba802ba4525f273, 0xf819d98d7a000bf98b9bcafe0015c0f94e4746bd06e0b4c65720833a20002bccb4eea58b6a845424a56857d17d5e8000f90ae618d3b195be4a54216d5262a43eccba29274e88004d88282b86d99721a4f4a79813066b4f3, 0x3065756cd81000168412e4af4001052c55703e42b9d1af446cc3170632a1c2d58164b60cde16dafeb413a0812822e9429d1000a1185940b060007c857104936bfb3150819ebe2a5b020007c857af416972082afea12be2a5, 0x570746c0a725a41b8c3277b0ab41591bc17ca84e8800252a1145d7f258509725850003e42bd815084a6be11854b32c33adb22b610c33002804f576d8100016abd2e46621f2c20001f215cde57f5a0c1c94a2730d5e94b28b, 0x280bf2c42c41949d0c09185d76240058725242073d88b10001682df37960d4216f17c5015daae2d24f584588000a11371bc178c1ec38003a23e42bd860b4adeb90cf63361800277b0a33d683193795c9509bfb0c0007c857, 0x4427da17c2f00096a3426049f4f12c9d212d6280088938ae16c58008d09829e2593a4220e2385b14000d428422d468a013d5f8cc57db143022098b2cfb0639440836554aee4ed18a294581b000414c7d8cd87252b416f9bc, 0xa76944f4a0e10a5ecce16589318e06a364607060f085000021360068c51712da618d0012aed3c00a9658b0817fc9009b0da0ea8d9d98f285e8a5a241e10a2b1ad8850000113644d25c34da234400002003c548d698e20c27, 0x4608f4002628d716d2c1e63ac71e1016500096930a6c8b29813146ba791340345c4b693e364628d116c028044b31d63b4770ae9b894ad03789d0d4116332cdc4b20a5f8874c0b16636b3c409d217acc51ea4d67cc2cf358b, 0x3511d5682db5f51d8de47706ca214688547e20598a3d4841d46dc608ad4ed28d408c75051808e2cad79808ae302e2d679d206c001308068c51712da4f4c516626c6c8b6cc4d419966eff8bd99c8931822b21d4a2c0631965, 0x549c4150001c24f539d802289c442800b0c7447ca0a0ae16ac48cf44e618372c45cabaebc32506c390662fc1795fc5d0815460d80025a4d898a2cc6289a93e3655d8b6965304680b482abc3255882582ba6e4e8b2894916, 0x9fd2a24ecc394124e734ff95331250c949cf402554c69452567450195731e51c969d340a564c894925e7550395b32652c989d7412654999d94164d5790540a80002a5cac64c302a0009b10532d10b5cd1397fb0f626c42e0, 0x580420702bf5c85bc1b0001709f454a7810a33d8c0820f8cc51800017079980307ae42f8b796957621400118586adc952e5af0c60152ec22e5bd680360009b07ca0a0aecb4e8d8606d32e4349e94f30260cf3a1b27e494e5, 0x5804f42bae55844a8672dc6880027e8b8484001364f747a001364f6460000aed7606d32d38c869ad436a3505a0c9f6838b8a11426850360015d9372742300d82d5716380d8005764dc9d08c036460c0d7d8be27ab9495127, 0x5729d02b92a154cbabbaa590d436a3505a0f4209ec0d64e20a06800230ad13a12a0d4c9d9907f81a001372dc0d4d78000362bb32d38c8694f3026b4f3a1b3d2a34f5a0a8c28323d9f13e67d4fb9f89093ea73ae81a88ab14, 0x628cbeba9825df1d4002e55e64a8939826351d400036689034ae86d6bc2a83542faeea96434d6a1b51a82d07a104f57292a24ec6a1780006cd103695d1541aabbadc4e6456bab145804f4952e585e000ae86d6bc4548c2b4, 0x5810345c30317c9c13b11781a0001b15d25449d8d2283049d94cb4450c5796e8ce4e2b0c2dc0d0002f96d2c30b6d100015d06cd1036b5e81b0bd3a475104c62b8b1427ab949505b6348a16eb3322c2054c0360011d4a013d, 0xaeab963b49427b2c97dcb59692580047654b2c288c940002a6572aba231d8000362ba9c606927aeb5c572ab885f5c98c14027a2fe3aafb5dacbe958853049da0680019e6195c475000b955c0e785e0001b31427ab94952b4, 0xa12ca8004a793b44286cf39ad21a604c1a9152a634c79913266547493f52650ca294729252d46a0b24a49d4b92b5364bc989333967354c9d13a6754eba9d26abcd52aa91e23cc7b8f92023f329000ca194b2a414ca000127, 0x9cd532744e99d53aea749292752e4ad4d92f2624ccfe9ff44a80d13a0741282c9a50e9c45f9085489fc5f4a00000da06c966292789eac05ca4aa06800962ca24a50c6542a657aaba23278002a590d436a3329a0b20a83d0b, 0xa0d3a2bcce92ba49e58cea6292c2759159e55393c2999e33b867cf056eabd3f96f176b56560005a4a20374a9000aae4ed0d98135a53ca8a1d2aa55d0f95b3ce434c1a9152a634c79913266547493f52650ca294729252ce5, 0x1b93c0cf0da89caead95b63308d2ca4dd3117d0aa1041febcaaa67d41a6b546a0ab28002f366a61a62000508b38550cc554b2957ca79ad436a315da0b5e6834c300089d55aa490d29e604d69e743672d46a2139a82d4c, 0x1c15e5399154da0017286d104c9d98d841c09cd369154da001802270dd2a65606d5946195bae4104c5d98d841c09cd3691559400254b000dd2b036a274f033d5bcc3594abc662d924ec718d20aafeb10410ba64aa8c40aca, 0x99f41a685799a25748acd25ab2c139cb19aa6e66a4ac00016955aa490d29e6b50da8c6fe82d06af25748aad552a79cb630d546a4c3f2ca000c011386e952b297298656eb9067a6d556a0e434a79ad436a30ce1cd41598d06, 0x9cd416a65069d15e674cb19d52c2759159e55393c4f19dc33e782af5840645dace032001802270dd2a572986594cb993a4e61ad025606d1041fd8e2f1508150b5a8952645661800556a92434a79813ce665463cf44267505, 0x9a25748acd252b2c139cb19ab4226a1b95acb54b62e15e01047032755e5045da70958001802270dd2a661a0925a0642d2ca5489e0df8cf5aaabcde0cc634b2800227628ca0374a96381b555aa490d29e604f3a1b396a3510, 0x5486fd6a9bc62ab84c196c5329b40026d594c011386e952b94c34ac0b41b593b1c104151781835f8b648acc32d6c355188195800178a9410330c002e5556a92434a798135a79d0d99951a884ac99d41586ccfa0d41e68579, 0x1c83319781900089d55aa490d29e6b50da8d41683507af25749ed085f6c5139a7f3724556aa7817633d57aca00089c3726d95282496b286280649e85a55721a53d0da8d5e682d0603200254b000dc9b5654ac4124b40c85a, 0x4e64553c0cf594abc0c80044e1b836d785c86193c0cf5949b9578aa2baaa9564a793a386bcd14958000720cc5b2cbc9eaca00089c3726d9520656505a0dacb98e05454b21a53d0da8d5e68295d27b41e8427322a9e067aaf, 0x9612780007e0d2cd27380055e9e1650bf5940015790858e9b9444a0556a926b4f3a1b51a82d064fe2f968ad54da064f393d1cec1951b0c0fc03197aca0009b65486e44e066562ab90d29e6b50da8d41683507af25749ed08, 0xa147985c1b9548adcb7c0d0000d8aec0d4dcabd6549e5caae21793d1002fd7db1465f5c64b06bae4c62958854ec615650002ba0da06aca55e9b8938586292c58d2c027a1ae8bc9e1c02e1801c064939d54c9da22ca68ac82, 0x5729cea911895d55288aa993cc6435ace65e1f986aee2d7278002fb1015a8c1d660d21598332b6492793b2ef1cd278001a8304bd583b208ee10e4f0008b29884d09a000aae434d6a1b51a88d0595d41d39a9596142284cb1, 0x2305b5674f6000c643595d4e22688aab94e6462572dc59d4463a8cf55356a78b0d0fcc542b2ea58a6a2792769ec000670e5aff3c8001e713b3c2788003ae769c8cf00011712db917220017231830d3b0002fb3cc2e0dcac7, 0x9f52f265499a9d4167dcbd9355e67bd804e29dd4011497c9ce5fa09a8ab11692271993f2b9cfd1c24f1928e25f86f008ad861cb5ca0d000005749528b9ee001364bc978001364b89700009eb190d6575389159d83815ccf6, 0x829544868e929e604d69e74364ecc193f24a72cfe9e92da54548a9324e734ff9eb2de8754a94352ea65124612e2554c69452567450147b2e655cc794753674d139f12ea87cc894925e755039f32ee56cc994b26275d04, 0x95143a554aba1f2b679c86983522a54c698f32264cca8e927ea4ca194528e524a59cb39aa64e89d33aa75d4e92524ea5c95a9b25e4c4999fd3fe89501a2740e825059355e4ae91451ca548d5240009b2925210009b290d02, 0xa252aa634a292b48a7450195731e51d4da473a689d0f9912924bd219d540e56cc994b26292ceba0932a4cd26a9d4164d5799405769228e4ee4b067ae4ae450aba335a000006727f19038294527ae800155ca793b436604d6, 0x92b3a280cab98f28ea6ce9a2743e644a492f3aa81cad9932964c4eba0932a4cd4ea0b26abc92722b2c6585760014002b85855721a3a4a798135a79d0d93b3064fc92a3f3967f4a8a9152649d209cd3fe8754a94352e8154c, 0xa0b26a5b4b79712e65d4bb9792f50529397c9cd4acbf3508257558450c6f0b7aa1b0c0009491a517610000570b0aad3927890d1d253cc09ad3ce86c9d98327e494e59fd2a2a454992739a7fd0ea95286a5d4ca252aa634a2, 0x50f61cb4a9eb10000949bc50d61c002a893b436604d694f2a2874aa95743e56cf390d306a454a98d31e644c99951d24fd4994328a51ca494b3967354c9d13a6754eba9d24a49d4b92b5364bc989333fa7fd12a0344e81d04, 0x252a19380beb18001544a793b436604d695143a554aba1f2b679c86983522a54c698f32264cca8e927ea4ca194528e524a59cb39aa64e89d33aa75d4e92524ea5c95a9b25e4c4999fd3fe89501a2740e825059355e48a28b, 0x98f32264cca8e927ea4ca194528e524a59cb39aa64e89d33aa75d4e92524ea5c95a9b25e4c4999fd3fe89501a2740e825059355e67bd1fa4140a91523a4349693586b109dec61bc37b61d6c28bb0a4b2ba2e4b0c001422a1, 0x5b04a6c226e516afc8493c258ac592941a000015420a508a8494d7d5a06fc5f2c4500426be8004ef615682b23782f950d8e000b496f9bd252a12c6800a015d9544a793b436604d695143a554aba1f2b679c86983522a54c6, 0x98135a79d0d93b3064fc929cb3fa54548a9324e734ffa1d52a50d4ba9944a554c69452567450195731e51d4d9d344e87cc894925e7550395b32652c989d741265499a9d4164d5799ef6187cd8d44f638c3573afa6f0ded7f, 0xa93286514a394929672ce6a993a274cea9d753a49493a97256a6c979312667f4ffa2540689d03a094164d51fa4140a91523a434969302a37961d4328b2595f53bd855c95d2be800b116114ad7d00082a8057655121a3a4a7, 0x92b3a280cab98f28ea6ce9a2743e644a492f3aa81cad9932964c4eba0932a4cd4ea0b26abea8454363094a7750d620b7a95afa0015449da1b3010550065b29e5450e9552ae87cad9e721a60d48a9531a63cc899332a3a49f, 0x5f8b94404ff000a96c248694f30279d0d9fd4167fd04a2540e80d139fc0014515d2289cd4a9855bf5eec2000a000a90532d55121a3a4a79813ce86c9d98327e494e59fd2a2a454992739a7fd0ea95286a5d4ca252aa634a2, 0x378b6a7f27717c33805a2719eb6d6295d17aa395106b5f82003f326016001380ce50c2f98fb19676b7cae9435b6a29858c810050155ace55802c848e450402c002864e0b6996d249fd3fd8cd6c0faaa68a49d9fc00035986, 0x19eb155c2270164a6be82a65a4b1752e4284a29672d93795fcaed1a278339392fb65ec519eacc4ec200d432661c0803f16a552ae64ed18a294599e8000d660d55a725ef21a86d462bb5e682d06514002bed0005482943270, 0xe813c4f3e88e66c134b817245a04f0000105a0b40004b6e49c90004b6e05c080089d12d34a69001164d81b00009922e4738e6000034d609e13c000060e81d00000601026c4d8004b7171c0380001188ce19c00140105277, 0x8780012dc2584a00225a02404000030083b2764002611b0360000061642c8004594c4760ec0008ce9691c23800026996c8694f30286d46a0b419500b84fe9cc67452afe39872ae464cb8821080628bc2261a87f2671c009b, 0x2604c0002598851080055d42684c0024fa81404001bc61c762bfa76414c984eb913b42c9b03021b00fe7f2ea3ea360002604b47d4fa800378c38ec34113ae44ec9db8e69a5014258789127f00000e021222440009753243c, 0x44e1ac152b867aa1cde09e54b5a9934f2598aa43f32f536a44059295b2cd84d57f61cd050d16d3ccbc00ea381b118236d3fa771b95cd018de2e845d4160484e211306d6f60a581d00119e3594b2960012cbd87b000136005, 0x27631de5803000020638c70011393320500113902879000269c90a60a6741df8791be00c018004baefddf8004bb08ce800089c14c2980089c298530008d0984790f2000984618c300096a351d01b00013b8cfa0082962d7d, 0x2760022cc4b3aa1e40020a64c8e53b2cc134b15c89d9164361b05421863c801ae467c7d43cb9214c14ce83bf1ba00c002690f31cd029d077e3743c8000103746e800ab6829932391c0ae4d42ea3ea00d348798e6814e83bf, 0x9e31dd86b020fcc542b2c59e49c13b2c62d807581a390068683c9d567d1022c26a4064ed220dd48cefc57803000968578af0009753242248c000f99d5ac481500c3c3aa0022a24640a002299f34d480d2413b3aa0012ec3d, 0x9e2c3d3330d64c5b42b2b40060015487e62acc82b47565ab1548c7c9e51ed66479aa51e2aa26600114c93836594454aea7193c4f58c86b9ec6e5809f366c26aac2c75729cea91182db2baad5545b9446adc7519eaa54889d, 0x93c0022ca623346680049da234565843d000c698085864c158ddaa953f44657423000c018c970380b92110005c0acc702660005753889a5944541b48524f2789eb190d6cda7b1b96032124180321038194c8054aaa63f55a, 0x9b00393726e000038760ec000030da1b4000030c518a00235a621f03e00026c05c0b80009a5944541b15d4e200d8a4b15669989ed1717108835b1a8461621eaa55535684e8560fcb9d9949e8eabc001800338668d4380, 0x8c11b63746f1dd565cdc2b000961cdb9b00116c770ee00143679cd698129e433601643146d3910f26c12307626e8edb44232430acbd121000988bd17a0009b090921000018881217d04840026c00c486118008d71511da3b, 0x8e4d41959ed56e2c53b45a629f918a000965f93f20014f0c518a000654d42398db4ee375018df5051918f7ef3d8002597eefdc0055d31e63c0055d4648c8004684c0654ca80027ac398cd582ba159930e558c3e09089d, 0x2bb4684d00315325152a7352b2c6434d6a1b276a351824f4168b50727b4258cd0a0dc1acf35601706e56e31d56f3b0b7a3861ca181715e252bf16eab0856a154a1bb45ac98018008a68e12698a3089a924303ac0784e822d, 0x22aa95f95119632c1f900022a5741b28b152a9549acaa22fca584b106c00152c9d22a9ccae927a314589eb194da60d6e3f2000a9549d7c2daa11650002315f149aa81520d800036594456068034dc9d08c003000b288a836, 0xaf15011405963d44c0006a4dc33065ac6a800028906c0dac7d6e059196b1a898002bb468b6bf2aef40c9eafb6286e493d04a241b036b305b820564d04000cc59057810216592d120012b0c1adca080018026d306b7281800, 0x85b0b40044d3d47a80053c3847080044d41c838002604b474ce98008b2988fd1fa00069cb7a935a22a48da88b0c00036986afeba6c20008d09804a8950011653121d43a0008a8032ba4f57db145da6e4938e4a272b2762dc, 0x56eba6bf9bc450b199cb1e60ab3d7e9fa3a68fa97c6d41c708f542d84f621160d26824b9b114c29af0deb0b018ae50690008b22c0580008d1188a694d0011a13094c2980013600425c4b80044d4588b00053c11362000258, 0x8dd1beacd2d84d0fc002587b3098001fa6828f8f3b128c90f8a69b23fb1cd349e03f7099221e00009921342600096e1f9fb00112cf01e0000018d91b2000018041fb29a002c23181a4348000aa4e83305dacc3ce8744ad86, 0x1988744a9e7176c4966552aa83482d31758c1b5142090b76199cb055faca191ac2510bdc7112d8f11e63dc7c8fa4549eae63c11b61fd3b8dcc0a80c6f0275055e88e31e655bc813000965bcb790015744708e0015623046d, 0xaa94563e49d8f6be23cc7851200055080547610003120b4c5d71a090b6ca191aa35102a896a844dcb70660cb3049e1662c202754a8bb0eaa84f544c7da2b1f24ec7b51f1e63c1e0000c004107c5dec39768131a400055274, 0x3c0c39785863c00019c85a62eb8d892cf5fa4f8f032e64f501672dcb089b8710e458aae16352f5122ecae9264e4b6191cb11062a48d1197f2a957acb0a20780002d9512601448005c69b9448e215215165b2356754a8bc7d, 0xdacc16e93e5ea0002d054638b983606d636b74942890004568d03681a00caea8b50941149d77a26780b81e6178bec3e4229d8bc02d1c064eb18719e0000a4ebba84516c0136adc1a53b02d054638ba17306c636cccdd881, 0x54a9ce434c09ad436a3511a0b2c283cb1a114249393da14c64f31b91713b15b88230cc9d8705763ab846606b504a8c0d04364ca24001152bb4681b40d3c0462be293996aa944af59d9088a013d5da780000820f8cc57686c, 0xa0b4297dd07a12c48001183c04540195da34a2606c948ec26a58aa54e6a5493d1890d35a86c9da8d45a8293da0ec668486b0dd428f35603722e27631d56e8e0b7a8661c5789f929560bf05d42b50abd4001e022a00c55577, 0x10e001465421fc2eac609a13ad82c600050eaa14b28baf85c16bd8c001165311552aa0000a2b59ec27678540001165310fa1f400138a8b5b81623ad13000a1d524a037a5c15c5040013b21142b000a9539c869ad436a30b8, 0xab410002fc62aa1cb7a864e344ec39172bcbb57a28c49a38163ab95669cea95500ab2b84c5545cac9e3ad108ee5c0732dd550b182b0fa64d5016b95545aaeac646d10e3a8a2b43a800029e14528a002268ea1d400226887, 0x6064e00046735a1dc004534d412ce81de3c291966877270479b284b00119c8f11e0011509c1380011503b87700112e271de3bc0023384b0960022a268a800014396f62abf2822864e344ea058722ecca3aa2730a1618e293, 0x8eab718f02922eb195c8fa3c2d80628db1fd18236c658dc8c909c46096002310db1b60003f0620ea2763046d8cb1b91921388c784004620ea1d4004620c41880026c0520a4002c73506115cb0263c05067ac535a0003b9d3, 0x1c0b1d33238552c542b58764cc9c7327658d4100aaea45a628e9a6a490740258772760540044e36e1dc00453a80aa58c86b0fcc542b32d5f87cd5286866d32c4d2c7470a1d3884b0ee74c9c2cd50cc394d8e64ec6b55aaea, 0x4ccb1c93d5263355035c770967986d87e5f8c540acf1b0eb3d9395e1cc9c00a8006321ac4d32661a15a78b1d5d33fc6d8005e89c6158e058f54aaa4776321ac4d2a96033c5810150fcc99868562e0ba4258008a6c6435a71, 0x27ec9cdfb033086dc0031964cb143f10819eacd9904b35a000eaa380960008ac0d3c02697a95d4e2c4aad4aea22aa48c0155f6c51769e624e2003f0db02a0008ac0d3c02697a95d4e2c4aad4aea22aa48c2f40064f6158e0, 0x164590edb808e6645349027247545087a402d5612d6233e78501be735a00233c6b4687840000701067ccf80089c1e83d000897138508a1000991e11d500112c811020011a130991322000031642c8002351b336600138276, 0xa2205665815000bd48a95d4e2c4a57511552460f000381a26aad015a644f4d69270b0b980a8008a62684ed57a7d4caadaf46321ad9b3019e2c3d811ad0acc69709f30961f9869703b02f1789b75962ec71b037220fcd99d9]
private def sub_c_0_1 : List Nat := [0x9b137a6ccdc45b36d1a0004d9369168004d9380db8002bb2523b4b154a9cc93d1893b4589eb190d61b96e1b3000054f01152bb4685557754a9cd894869ad436a3271a0aa2683bf2a11424f350a35a0008a95d5ea9c5894ae, 0x9e2b142b2e9a7cc0944b0317c6fd632340000fc6727651200138b1295d44554c0d1344205c0e059708835b015b93c4c330f5228d02c05658a8d000552aa91e23cb369c92ba88b1a62b2167107e908d02419b790137e3f553, 0x2bb4688a9e002a6b60689a3669c5894aeab54455489daae8d17db14a647985c127575279768800fc36c0a8000066b4f011581a26a8d01536657538b12ab52ba88aa913b55c9ea34566ae893c9e632bd035b365b8b3867986, 0xa34066b91ad0dac82bc02a6486b4002ab548a664e96fa28b568b0bba309fcd68005709e02d8db0000540195d5669cc93d715caae09e8e45f6cbd768cc10a9c64b577a2432cc12bb10a0015c42f10ac606718257621400003, 0x380c006631a2546b56e1ad00057538815aeac509eae5006798b4b0056e36c2d8cc6344a8d6adc3c000254a6d27ac5093afba34064d69b90a8b5552c9da2d460d9aa44fe2ecd68000b41b5901b30009b53c0e49524f58a127, 0xb220592b650001b4c2a766800015bb140f8bd53fac2104bccb7b034501a98db0253c1645d27e61e00065909512c0d8e2c44fca78df069604bd4000bb196c0d44800634c04951bd4dab711a00002ac509eae50065746d85b, 0x5c8c60b48ce6070340001510b5d58a13d5cb2c40195d4e2780d6ab7468c3de10cb212bd581b1c5892bc5496fa22a65550597e40018c2e5650b1ea9554584d018196f4ecbcd7d2bf198c023bb65aee9f94f8ca08cc6de1000, 0xa78714e28004b0f5deb80089a518a3000a8455c7f39f93c0012dc5c73ee7c004622ae55c002f35ca8d24a30366a5bc662780d6a7abf96c5d32580006a450a798db020b22e93f4940002fa068e661cbf8f30cb469118000be, 0x43a9e03586e5084a9749a822eaf9755421946f967c9e8c11b69dc6e41c51a80c6f7af566a09c584c7bde19720be304b1b5074c138270004c4138270008d658cb180000a304608008b617c2f80000a5c8b9000aba7bcf7800, 0x468f082700010b5d4ae8036284f40aae57e46b6232c20f89fc412f392c798b4b0e09c5b0de2e909c000ae80310b5d58a13d02ab95f91ad88c1f13f882585258f330e600bcd52cf394eb1c272ce6344a8270002d3560ae8cc, 0x4140b170a8627c1a945c460009b01602c000b098a0cc4f0afc3596f550c0e4ed154ff25223000468afc67b0017ee980016f30ac0d1a00063417e80163000c696e12a0be001f901510b5d58a13d5ca00cae9ad88c13972169, 0x3cc5a5800cc4f0afe4b06b350a2d4baea22e16538446000b956116388d36a230005cb3685f8cc601368002bf92c6a0c12be5d4c0c651be605368002e952d5da4b000584b95943a60bf119800bf57e5bd81982450c6d6eb34, 0x14f0688d10014f2aea2a4540012cc3686c0029e1eb3d600048892701380004688c4248490008d098448891001165309993320002f96319cc72230004c09687b0f6000b96232da81a3997f0cb19c17e068005cab08b1c46, 0x650b1e1b22a1a21bc97b454106e2b20b77706e00024f770ee00045316e2dc004533706e0001d083a820d5439410000029aa35400229a084100003c4ff1bad15a28004d80209ccff0000203c0780014f09792f0000103786f, 0x264784b010a25cfcdf107409ae00b00004d80108510a001380b03424102acb00000082ac558004b2e15040000de172139b109af0dc01600e8fccb00004c2134268004c26c4d88000081702e0008ce4c899000ac03999f1c0, 0x7c41d026b807e6002aea574ae00226a104200022dc4d4a8ee000453a807b0001f5ac03999f458371572b21eb1d87421b4ff1ba4bdcc12f0014f0760ec0014f0f61eb00093c009b800129c2ca0a3eb5807333e1ecb1cf59b8, 0xac87427f8dd7305800053c1d23a4002c10b3381055601cccf87b1c0600b1cb04583704bcf63b83d6840761323c31952bbf36841bc424277166c4e0bc325e0000200538270400259716e2c0000400a2104200094e428973f3, 0xde21023c276d613499000212b059402c302b3cb595d5ba164cc9a8ac04f4e030043a39871b3e1ecb1eac55b33938097c6e1d2838a3160264785a106f10811e13b8b362705e192f0000102384700158084d3b1d251a2c55c, 0xa771b874a0e28d40637d59a827bc994e02205edeb02c000018bd97b0009b003110220001544a72645806a870716d18b090c69e4c800467218430000052c2584000050e01c00055d1aa35400259874580005582ba4c8f0b42, 0x53ea780a27d9011f89780010b5d58a13d02ab94ae803a35465f904e81a70180328ab04256d0f6582c39898e31cccfa230cb1988759bb03638b413c2beac05a4faa0a0581ad7828c550a2cd418133216653acf2d64be3046d, 0xaa555042d75650c528c93d5cafc82740d380c00162c237e58d898cc4f0afc35aa894f3ce4ec78a2b1e53fd532641658dac11940b00012f3509d149a96228a1cb4c8253ea785d27e9011f899000528a5d3a91450e9c4b4c82, 0x3724fd43b1725858c003325fec629907e61acfeb7b1a372b358084e24c79d6e2d861c0b842800058054aea712102e15c2785f649c9e8e096345c272a85521618d06b60139ce032409c0021eb29904138000150065768d2c7, 0x3ccae5818ba434c0a2121368c000548260d141aa3aa80d6a9ab5085626bf18a8580ad5bd729864ef3c867ac5626000548260d141aa3aa80d6a9ab50850fd5bd8d0555ca61a7627719c58c932875b46e581b13000b356cadb, 0xa6000038082004000025d4c8ef9b5800472cdaa95548f11e63dc7c65e9de3046da7f4ee375018de22ea0a3268c3805c47e5e1200d44835cf21242b46000cd93bab368cb5c0a2b93506697537c0845c981c42434d180016d, 0x6cabcd7f16f13c00005a0aa015f51386b0549dc67ab858acf5439bc13ca96b532603a50679276598aa43f29b5224a56cb36134cb5a309d9e0b5d679e63b0c0dc883f3b22c8edaea6c11ccfa8f24d2809c936b14c14c803bf, 0x9b741e6e508a133749ed0a9beb945c1e036e49e724e30060002702c02a00d528a94f0aa95590813cbed8a5323c049d728e465ebb4665120dab258c0820060001601509ca9454a78210aad5513d0f8b94939ad56ec6036b1c, 0x61b5bd8d0555ca6193baf119e6a08c96e568c38160ba27f3c558ad9ab4054002fc59c4fc4030e05800035afc62a161729869d89dd780cf22eb196c92c0a6a1c018150000541600390d29e604d69e74366bd469b341516d06, 0x350464964c2568a1cf308559ac058184e07eac57e81413c001049bf58c214000801521ae73b19552156434a798135a79d0d9cb3b67354ea993ae744ea9d20980009815209834506a8ea99544cb0d75a842b134ec9c00a87e, 0x9b013827000c659a8e35864b56f92c234ba13d00090c9ed01000190339603351c67800008002a2a43450663551c2aaa65ca1f8c34ec5229dd788cf13c338b192650eb68f330335a0019b4c5a9532d8d27a4ec9c163548, 0x442001323e068c0022595a2b40000300833666c000a94e215594202aa55523bc788f31eaa9c7d2ba9dc0a8983804b18628608c79d712ce33209d58acc13a671c03130003e04c0a98c11b63746f1163b93dacc000961aea7b, 0x5c0b9a88aa69961f99a27a30a335482e88ef1e23cc7aaa71f4aeb13586c9471af38565b4cd30c59c1194312b562b304eb80336440bd99d8e69a4ad38168c2983d2216bae60f0a7a0009762439800096dffb5d00001c04221, 0x17c42471a86562c9c9589e0002000a8a935ac642ab1a4f4c4c642c25665fd721c050e4b1382ae9972c688caf35a00138a772ff2ba88ccb4ec9c08d313000200d6b190aac690c32802a260549e04049c53bd522ff55159cae, 0x2daae1758bf350a1d7612c0169e80009e5f8cc80a868ad4b94c316d5e06b40008004c2782c3190d141aa3aa60fd5bc4f000100054549ad5fec60f31c0632b9434170a0cb3580a77a8e138b68bf54d32d48ab40fcc997889e, 0x1d0e65a790b7320013600521642c00259732e640044d8b63a0740004b51a8c99930003d47b2c44e24b1f00008d09807a8f5000e01c89647ac000494e0722591df00089a70ce18003326a04e99c700c4c002fc664b913baf0, 0x426fe19d8d96a0304772c70c4001310d91b2001863093ccf680046d8dd1be9dd01a82440c9b99288429ed34d2e83a1a7b990009b0020052885100036373253ca814b5acb50f33990009812d1502a00023426029e53c00342, 0x35ac643ed140c52743100013ccc82c1ad6335a90c07d02abf0ec098152a9a6585663e9e8bfaed2daae1758bc3505accca76520bb17780bb0e6f14db138db4ee371c310f40637d41116ef9eb0627c0e65ed2394641d621174, 0x35a9e80045c4b6dbcd68008b2984aa1540001544c0a92102e47c2cc5f756eb5d62ac3144458ee4f65d000055570260549a82d6c4d3b2ec59e45895a865b4499561085981d4000580c41ad8c87da2927553056acc18800058, 0x1781d57c9d80d6ce8f98984ecbb095a865b46fc932ff2e8ab0aa27a8c11b54dc6e38621d77c6f6c622ca32cc5be71c672fb4ee0e83a8008b671ce38004b0e356600047282a36d3b8dd40637d413de8c8b029b0005504e957, 0x648b840a8982daae03a9e750cdbc961265d8c82b70750009c5438bf6de0004f06262ac842ad1493aa9ab306915332c35ae159e1d4b618250cc809587500027831315a292755306959ebf5708152dac91908a9996156b32b8, 0x19cb2d5f33a580ba17d3e0aa45ae3ed5462354e3c47959600138a77228f80003175e6609eb0001782e5603be000cd179181732000e0058600c5435b8d0002780a875616c20f30750002a68a49d996a983109e6421558a86b, 0x7327618c8a950e4b42a89877cb2c962b25be1a8c12865e679c72aa257cc4e3046d8dd1bc459c7598b2c0039950ef5965bf2282ad9f9acb000ac56f0e5302bc9f9800350469792972821a56f3f2000ca1592df1ca8a065982, 0xaa40eaaa2e88f07d63cac88fafceadb1357cfe2b088b4f69ec000f84ac3b93da7b00053aae55e2b6f75fc0004baf75ee8008a656cad8008ce968a714e0008e44c0a98c11b69dc6ea031bea088b464b30b01aa7e60003596d, 0x9052023f3100001602baec81a00054aa00feffc2c0575d8ffc003156481ac3505a0b6c81ff8004ecad83f8576484b02d28c7e600054a87650c5435ae1130b7d0d06a4506093b286674be8728cb19c79d40ac04049dd88b02, 0x13cb85923150ea1f435b1971ac2d7facb2dae64ec0a950e4b42aa7b7e4505882de0d29ec0026f50abe9f99091ca2f59fb107fea3154c869ad3ce6655299d55267c789a11e668c7b9a51f269d795401fe06b24258499742c0, 0xd01598f8cd308ad43a80094c05555ccb0da1518c0620002a40aaa890d29e604d69e74364ecd7a8f4526cd060fa8b6a84db9c3370dbcdd9be0540001513c18970b2462a1ac3a87d632e358596d4f6cd57998202a0000a862, 0x54e1899389e5c7299532ab9961b2aa85463ac793d9435109cab92cb3cc5bd853f2000c11829bb5960016e2dd2509ec004a60fa93555ccb0da1518c09e001299530a95502003a982accb842b07500129854aa8100a9ab5315, 0xc439df998513d299530a90a8aac5506c63d0e564b1d4f6b2ca196f510c28f343a0009d0722ed5c2ffd68b052864688a1bb510ab9840b9872000b7969614ffc00277ae4151f980064eb8d8bca60eaaadf94cb0dafc800317, 0x7e60011f9bb5fac1a9821d8da7a90722c84f0e8004594c48fd1f80063cc753dacb2865bd4430a3ccfcc0046b4c47e0fc0004c09684b3f2000b8d8bca664ea9c313f258c39df9c3a9969c53811a54e0018bae364ea9df92c6, 0xa9ebfd8c2b3584700d3d5589ecc9f980094ca9eb2aab62f32c36aa60d8ce5718aa5f1316a520913c188fc31e7e6b26aaa748729f139278aa55209394334f552612d15babb63c1702811e54243a656b223eaae232bb95d0e2, 0x88c0008c1285d3108003f394ca9eb2aab62f32c36aa60d8ce5718aa5f0ca191a4da9ebfd8c2b35854a8e05550bf1a59905f0004b61e85f19617c0052aaad0f4004a654f59555b179961b55306c672b8c552f87e6ca191a4d, 0x60d0e97683d5f75805c2ae6d55705256471e17c0025d71ee3c004531482900009529f12280c58ab71b63746fa82238a536a6d40012cb6a6d4002ae94a294000a7895a77118a3b698900012cb696d20029e14728e0029e088, 0xc41f1f905f510c0187127254330e9a844f06ec692cf07abec5c2ae6d55705256471e278002a75c6c5e532a6acaaae65bf21541b036af8672fcc2fa0913c188fc57256ec793927824e50d68add884a116e2c9aaaba4dd9bd, 0x3f08263046d8dd1bcf6d2d7e70e800258862fcc0045b3da7b4001bd17ea113912a1a4002532a654e155558aa9968255bb17592ba44f1bd17ea113912a13c002532a654e155558aa996c5d64a74aaa8243686c63cce571af8, 0x4dca116c9bb2d8bf567c3aa5e7f17683d4f03e8843c058eab87d8da6d51221f1ec1481cc440896ae3b41e80089a3b4768004c715c448004b698d2f4501102262b88800098439873000018040fb1f60012dc5c780f000052c, 0x2600153b1794ca982aa0955732c5506c0dac781eb050c4b253a2e9376a109412a5bc9c86603d000c798eacb0c400153a0994c15555b179961b55306c63cce5718aa5f01883e2b73f017da089e63a3494430061c49c950be, 0xaa8c758ab1a8ef1e03f0688f2cd1802c8308701792872d44f24147f90204c0003d64617d53b1794ca9a6586c1521b43e3335fec62951c025ac01872dd026cc96e13e0260018b86d0d8ccc552e35929d1780cc27c9e142013, 0x94c2a55405807ac743987300129854aa80b0154c2aa662ac683f068668c00c21c05e4c10d396d5cc1cc004a6152aa0131825c20f40005f54eb8d8bca654c0f594323026aac548155509dd488584cc381602c7585548658ce, 0x4b09693044e49f1362dc518be97e2ac5e8a11853425c8b49962b4634a29440024f8bb4d5ab800a52965c83390011a1301d2596000b7b0e6147992f00094cc5d71aa70be04c39aab9966142a3230f8bfcb79c061c27800185, 0x4ac7e19a13e1c4b789391b55a9e07c1081dc258e20004b0ef04b000596d5d28a5c11097d040013831952b88e7160040025a8d098226c5b49f4f12c9d212c95228801110711c28010011ba9ba5f00093e9b25c00119e2a25b, 0xbcd779a70be002532a662eb8d5385f02661439aab9962a83609e6301f191a5e5a2c14312c94e8710098003886e9443002363313c1c40007e1532ab15532df92fb614b2cf3b39508c2000a563da7110ed2d7e6710001ed, 0xca19400007010774ee80089b16d06a0d0015744788f0002a92b88e716994000043526a4000a90f94524eaaa5561b0412fe62e6f12a00054c2aa65bf259679d9c8013a4002961f84ac7b696bf33880002f985662cd51389e, 0x7bc9a00046243e87c0025d6fe85c002604b4658cb0004e49e08da0800129a65b1863a95032b043a6194004a654c2a94d4cb1114b1f92083826a532c6577023e16b8a41a774ecb890cb03a092170ca0023446242e85c00454, 0xa582aa65bf241032563d52aa833137274306a4979c778f06588d47942ea9e3d3396fe695c2955510db8dd14b5a85540025d6dcdb80025b7bee140044e34a6940026c01044dbf8000105f99c8002a855d0fa6854e0012dc5c, 0x3f0aae65859658c783633166a7121d3574a274aada5cac497eae0a40ca554328000be9796881394ca98d391b5c0154fc2ab51132c2c9ba658c797d86c66a7121d3574a274aada5cac497eae0a40ca554d2800556a9836335, 0x14f0758eb0003d69dc6ea03504470f05a8b50000f58db4ee375018df504470f05a8d6c002596b6b500055d1e03c0001551295705219442e68800453344650004674b42504a0008ce968ca15500017d2f2d102729953055, 0xb43ac0005f4bc04e532a65a246832a865a01643631e0ca0002fa5e5a2468d2865628b80758730d0cd43280022804e532a655682265bf2154164d131e0d8cd464ac155c4247ab5bab75862c2d488c3adab0eb000965ab356, 0x63269d701a55a932c55059152c790438a3063313a065000bfd8eb044a8e28004a6556a1a3b2a80d6c75821bc5a8002530eb0a8aad432705501ad821bc1765b15a1a50002782f81394c19504b141d6aac3986866a194004cb, 0x66ac642c05563a99865ac35a8002530656301f265aab4bccd58c8734bc002533180f932d55aa854c1ac3431d0b015ab7ae50fc69d7e50413c9780013c5b361d939424e0394732c413c00009ca654c17d2f09e5a246832ae5, 0x196532f3988618d3b19600bd8b82d455732c36b90001298548150aaa1d4e3284ccacc9e2028fb549645548f31e16a0000ca04e532a66301f1544cb55697979a7634eb503586863a1602b56f0fcbf2c389ea2697800318, 0x1a7068698004b106a0d00089a34c698003f07b61dc4200095a2647085b0ec002588770b400114278b92090001c42f162a724f04f4d3c7d59aaccdd40e000330712fc7be0018bd7f778b0def0006ca166bfb25588c90713bc, 0x4dc9d16194027c5b0b6a725be3845fac05ac54069aeb6ad18236c6e3868b0a2c6f8351c2c40ed2cad09668f6824aec69800333190ce0ec6ac0022e25b7fc3b0000bf1c3130dd2cd824aec7b4426ae9452e0884bed58558ec, 0x4949280044e2744e8004684c28590b00089918236c6e8df1c0b2c0e0011ad311d63ac0013a181438bad5a9a7576d6e3221f684ff80025b8b9125a10008b29850e21c0000a89558d1da0019ac4c64abf97257f3ce7619240e, 0x602d5d0e25c4bf60a3221f684540002844e8cd4a02df22e4f96f44c5fcff9809d681cd58a82eb57669ca800022e4f8a02de8c8d5975ab53342f4762d6336440b217b33a5420447342c9a4ad35d68c4e9252217ba5400044e, 0x62e1698c2e40b2c957f3351a6a209e8ed8fab6d372841775fd9244f1c469d5aaad576464698001da501920ed0001b5b2b350b234d420ed648540a00e44e434c0028466b13192ae4648b0ca013e4e4b78708bf580540dd442, 0x8c8d090f21f440b3e39bfe4d31620455c1484e9c2b6e2970200025b895020002a654aaa0548945561642d3465fc1b036b1e7fc000f3d8a68c0000300843c878000540b4c7125000648b0c711500011311f2f36165bc76800, 0x6da495030a26dd5885210f001150510a2001139032060009b00412524a0012ea646dadb400008858fa4bf17e001166259522a40022c90f21e000030084809000026c00c4d89b000636c082241a00160aada1d94caa04a13e, 0x128bf18590f3a65be375375e66b21db574b8db40004a358e2cd60008b66b0d6000aba12825000b0556c0aa6e254a2094adb3f529955aa8494a982cb256cb5fd7f21d4e82520433e61762e0d21f6844d92026821e548a597e, 0x7bcf7d421500544a9441fa5c8bf8768673cc5bd80af321f06a240008988763720ea6e8b2139e8876d5d2e41a000010029e83d0002532a802aaad8b85a54c16592cec4f0c6067ac47bcf7d421500544a9441fa5c8bf876867, 0xe20000aa8894caa04a2ab54d544dd2b3824b59658014ac71cb2b8b0e20040053c3106200053b02b3b13c3180ceb9070c1a603038dd55b567160d141a0014f0f49e9000db6532a802aaad8b85a54c16592cec4f0c6067ac4, 0x1db4ee371e9834d05799a831000580a1d41d09c388d045318237c2d69c6b1f5acb824b580080049efadf58004ac7b61dc2d6821c5a70000db56e324586847b06297b0c6221a72290011a831863000010680d000001002a29, 0x1da54015129254b6d443df6da4fa24001b0443eadb01aa26e959c12344b5a2c3fe002002532a602aaad54094aa55523c479590c5c2d3180ce34e244ec4f033def2840b2c95b693e588f7d3a1500544a9441295b67e9722fe, 0x7206159aa2730cb94698a90aaaa28006b63434c0022766e04e532a6556a493c4cb1541646787c658c95623de534f7c00a791a6002a95548f11e5644a65502500aaab54cc5d7f0590b4c95723180ce34e7627819eb11ef284, 0x5d0610a80005e95e657510996aac342a85521599c10f234a19382db3cec147298456a43c002f4af29da920685b361d71ae81cc5082aa0250ccbaa91e717755188ab98f11f63cc7c8f643c002090b0c68768000ca04e5325e, 0x550055530680d63b57298634e7a4d2a872de5c1871a500129875d67234694d28000d6c6933056ade9c57387e2a06a0f4800664bf18aaed5e89349e57995d44265aa8552aac2c0560d0c996cacd13d61d9390f372c6d8e2e7, 0x27299530651a63ad558a902aaa039af37209d9481a734a1a0359e95a2c109e12c5b2a1ac39e7176c555a07e2dac343280037e5c1871e9000c65802d4380694004a602634c75aab34acd58c8730e6002530131a63ad558a9, 0x5be4a92f0004f0bcc73a2900129a6586d0cecc4f4800027299530596582aa65a4d1c2c616386d0cf5499bd540031dc698000ca04e532a634ebd977cc50fa93555ccb15416475b2c6313b036b3ba9f52963801a9130839800, 0x1009d9389435ecd058a85663eb1066a5e00159865856586d04003315be5fd73869accb7895af6000c757e57f5ce00039afa0ca04e532a65569e2658aa0b234cf4b1863c8a4362c44bc3287231d5f89512f0004dcb0c94d89, 0x4a8bad7112a3f4a21a7482610db51fc083d4839164277200023fc816da002960aa3cc7596891455cd6eadd614ad4b4e3b4e69c0012c41169c002530a90d0aa2b506b5ec000398650272995325e1520543ed6555132d77c2f, 0x4b094628a114370c5f58003f48fe9dc6e3d48b22c1ac84f56d06c607e68340001394ca9832a5e5ecaac2cb2c0e6be93c0d33d2c7836331192b1ea95548ef1e23cac88f54b18c22958932d779a2154fc86626e4e8b0c94838, 0x662bf9c82e763ae291fc4f1c8950e99694e86b1759993dd4ee2c26b348d743da0d42e1ec00453498834004530f61ec0044e348690000aab0562dab3093dc002961fa41b60aadd627d67b8d61ac001574f71ee00116d3146b, 0x550bbd5c42f1009c5f0143258b49432df37e6b034d66196b782b1be642c14ba17f558bed3d1d68c11b63746f11671d66073000c557e1bc35800039afa0ca04e532a64bcbd955a78996fc8550591a6bbcf4955344c618f06c, 0x4980003986502729854aa8996200f73155f86b2bfd8750c6156e11a3dc00032ca6152aa0402f6aca1cd535660ac0f570afe2d85bd4387b234b7cf700050ec2ca187b00019409ca654c1cc3d8eb5569d85489802a1f6b2af6, 0x6775e000a5e0001ce532a63dcaac098591d69317f16f6582a97c4cb0ca6b12a16cafe79d3a31d622390339e94f95e19b0014a800009ca654c1ccf72ab0b23ad262fe3585bc552f80caa11821403d29c869a540006143631e, 0x630b44a191a410b7c738cc58634c004a654c1ccf72ab02616475a4c6582a97c4cb0ca19cf4d7866e34c00a7c00200039ca654c7b9558130b23ad262fe2decb0552f8996194b61e74e8b85888e44f89c9041405a32b0339e9, 0x534a1000929630c7968a4daf050d042885be39c660c95889d0c19a85d6b892f308374b80d134e002000fd21c47e97a369ea41c8b213a5e0008710fc64684978002540e7299531ee55604c2c8eb498bf8b78aa0ca9794d001, 0x5eea593a5790f81cc3980034e4617492a5c82a68a49d554aac36082662c5cc00596335c8a02c55f83283980094ca997b2ab4e49e0551805085008c2ed0ca00009ca654c194399ee55732df90aa0b23ad262fe2de950699bc, 0x5d234c2caea63c6043280094ca9955a761522f9543050d234c0057f2d8ba43980094ca98328735562a6b2aa81015b17e30837c1a582b063cc194004a654d32c55059152a118f2724f05008c0735da1cc001a75c845542118, 0x26158d12e9656c84cec734d2e045085277e3f481ac7200dada61220a4001360072444880045320640c004531fa3f40046a1fa3f4004684c07d0d10000b21b18f0d30000057224dae4adc09ca654cbf9988650e75fcf3b1d, 0x54c19469aab152aa0f71f463c1581eb1d0ca0003498463aba82b1f4001299530130ca34d558a9550202b28015c8936b92760a4c79628cd3dc00253290556261778015c8ade17c5254c2a55453f13ae008819bac75713b0f6, 0x2a65758ca1143689dec9480004a8692881a4001530aa0d2aad73d6f0fc7b8004a654c34d558a95507b82c056adec66b307e0d0bf19789eb0eb704f00094caac54aa863a0f4358264ecc6465855580c84701ee00000409ca6, 0x5501f198d2c5084a44a0a95d4b94c02ef5c06a13a0e258a4205f8fa58eab944148ab05761fd5b8c9589a155c148315c7b9f16e54cab1e42a60012dba03c800136006010558ab0008a6790a98008b698a35a584a314493948, 0x2a60018f0015d419409ae456e2799aca6afe7b95428415254cc0a7419433162a7225454c004a60ca04c00ae456e2798f1ee5502a6bfa84608349931532a6000098015c8adc3289e5ce8f97f57f6082f8e9b3866b2998f1ee, 0x69848c922ac35a548508008a848c918008a64188300094c04c75aab152aa01306b0029dc0ab356320f504a7664232c702c013c0000081394ca99722b70ca2799a9530b282955b1d1521ad540650000057531e2a6c7574981, 0x4d054a60ca3ad558a9550a98348a15fd4ccdf3051fa002530131d6aac54aa804cb840a8014ee27ab2c2f334935908e7522260faaa607a9d9778f61974feb189dab957dc03bf336440ce8fd20c40e39b8158e2848036b, 0x1fac544007e20c48cdfb0e50c7005f9e62584ad72b19614b7434301634b34b684b09cad1588cdada3f40020a50ec10962864e06f85db0d5685b0b6af3246002530131d6aac54aa862a2000ab35a661a143b316344f0b1906, 0xad86b2c3a865b84b0920001fb298098651d6aac54aa854c48c4f566aca48c000fd003298098651d6aac54a775500555331520c2003f32662cb89049846449d8700cd58248c0000194c04c328eb5562a53baa802a2615320a, 0xb002e17d662584a543acea666fc0ea1a1fa936b530aa7c79ab0563ab957ab24142460018cb0037a3f40001394ca98328eb5562a5540fd246162b3124ade1f8d62fc50d61c962dc0ca002530eb5562a5542a60b15997b080, 0x41529875aab152aa00a86b13c28699a872864b16f89e001298098eb5562a5542a62464904f566aca48c00123003298098eb5562a53baa80caa998a9060fc3398b2e24ec61092000003298098eb5562a53baa802a26032aa6, 0x61c284004594c22644c8000022797206594c2a43e2ab3d21f00006500204e532a61d6aac5489802aaa13b9234142798a9061003393812c256a1cdfb0e380dbcf342f632c2913b01634b34b684b09cad158d6d13c00009923, 0x152201488a119cbf99a8be5b489d4e31a6621549e42f64cb6d66ad93346f88bb0d3ac4184eb80336440b219d6cd1cc91a696bae043d07a0011649a92300075854c608db1ba3788b38eb30830004ec9c0d41175e4b38b616d, 0x996aad5400113cadc3287a0d61483eb3507a3393b0520012983e2a854c1e834ccb5560983580113cba409b210ab5998cd720a40f57f1be2d8b3d833082567996f87b0a40018a80113cba55bae40ca04e532a61322a83f2ab, 0x1299530aa55605400a761ccc5471ac31002a53ba90026c642a8ed2fe6957001d001299530aa5561a0c30ed5ca04c004a654c04c0086513cadc3e2a8996aac290560b002d75566252b3abf81d19cc7d3b1840020025307c, 0x4e09c0001549abd976ad22da1940007e1015bc2900094ca98552905562a40a8014ec39901552aa91de3c4794e2509433150fc20071ab458607429055aa049972acd372c10f396d61a07400271650b016447d7c04f170052, 0x556054548014ec3993ba71284a180e8580a4bf0d62ec34e46c32ae804e074004a654c2a9558a902a0053b0e64ee0742c271284a18291ac5d869d48202aa55523bc788f215996ac8adec66a80e530ccbd5a950278b663eaad, 0x30acc83d8004e2a1d70af049a39d76ac6a7e6f15027f1701e8002874eeb687357f614338b52dc5a4456bcd1493b32ec3b230ca6e4328005c6ade65aa95561582c2ea64e612b931e58c338328008d09810c827001299530aa, 0x190c7d8cad258e9fd5caac49a39cec552ac6cf1635544d488cde477722764590d86c101c790c31bf3fde58a12963600025d73c284002604b48e84f0000f83215caac22a1f00032f5b23808aab90f8000d396f2e0bb583a4d, 0xf800170a740b0c644d2fc4e2a1d382760f6bc29a07a49a39d97aed58c6f2c3adc1901f13fad2a285aa4eb0a5522784e8d80f8001782e14e816138adc0f836197a4d63233c29ac61b000229af05eeb853a0584e2a1d13a18, 0xf839abfb0a19c2f8f3b055443342b2c50f4001632b23785098507c000bc170a960b0c6526aed4ee39c4d2f75f8195630574149c13b07a58a1f2a10feb18d808c89d52e1e8002e14e81618ca7150e1f02bac656c39c3daf0, 0xa56aed5b2762107443d8005c2bf07e86534ebb526b3237b4016911b50e9c43dab65b43398387a0001e9782965ee9dd7e2e149a39d76a7228645432d7950745265c9d0ca001782964eebf17085863293473aed0f450d6916a, 0xfa02c002870f8bd07eb2e640338c2a02aa55523b87d9972a2874aa95743e56cae5262a9512813763358f87c0014914a87d0fa0003e32056c6143e0000160a88d2760f80003d2e15f83f4329a75da935992d2236a1d3887b]
private def sub_c_0_2 : List Nat := [0x9c1d4004a654c2a9558580ac05454899002c66b631f49a202b507504e611382e256abaca114188002d3896d22eb496e185190baa9e915ab4b82add6b8b0194002fc5c23f4329a75da9359f3320f41ecb82870f802c1511a, 0x34f1485326a3461ec3d8004b0e083d8008a6c643589a5ca9217db1465e5a83f07a61b0f03da465961f03eb910f40023446239e1f4004684c27383e0008a86d43d8008971392287a0006153b8e619e9c163142b0e14d43ad9, 0x34f4fc4e87a0f6bf03b85666ca4662d4a58f5226126a4ee7403e3271b039901a704ecb197514219ea1d8f5603a661181877000c9d610e61b00018c86b0fcbf18a89d134b94de5879fca1a782d9282b5c8a87c0002697293b, 0x1c0b1ea95548ee2618c868470b96295634d49203b9f30f4ba8c21383a0774b407b48cfa51d877000020db07b00119e359f00f400229a484701dc3da3b0f50f03b8008a88003d0008a6c6435aa90fcc557289a54b58e65868, 0x2d81940000194ca98552ab1520542c0650d0bdab787e5f81d597ae50ac3987027028450543adc5bb61c8bac65842fc3bd0434e1dc0018456b299530aa5562a4008154e050943b2d132a44fa077096ae6b687700114d93277, 0x4b30c04c0008b65d83e0001542655a2e9adb4c825877000c543a8e64e05089fadc0ea0013ba7128559d432706085b05dab40ea002532a6154aac0a8a900216032af60d15bd7287e5f8cbc3a8774ee9c4d3942ace4f087a86, 0x2844fd43ace0f8c658033438061174af22da19400315003299530aa55605454a771cc9c09face284a1c4007e1321a18d05564cb9467ac63444ad6c84e5621dccd16d61b3c63046da771ba80c6f117505be1ef0f82603e000, 0xa4cbc3e2875cb5bc2b09937358076d633154117510f0009351c1e6ab95906f9d01da00229a481be00143afc606b34d61e709cb196bb6f116000a113c5b61f0004a654c2a95581515200432b150fc2003aa1a30a9dc73270, 0x154aac0a8a9002160292fc116bd9901ac50cc1ca136f57002cb688b001299530aa5561482c01d0ca054548990035bd8cae50d0cbc3e27150e39938141117580878ed4cd58c4580094ca98552ab1520040a81d0ca1618c868, 0x5cb1d56312b5621dcd416d2d8c3581cf13af5829faee2703b6b126b14a541c904e001138f11500009351c56040a4d523138001150ef9350000558cb0021e1558d2662feba4d416d5e4490003196007008780003a196532a6, 0x1582c56603a002532a6154aac0a8a90020743288b62a1d43f08009c509380e61c69dd5a2c335004d792df23604c004a654c2a95588b62a2003f0011520540e8750ca26538a871cc9c09face2481a067b1a5b215427326, 0x350a717cc785a91e56447d6db2088355b0eb58aae0df3281dc458004baff43b80040a19434075000975323fc0d00022a1a00ca002532a6154aac098260d6c642ab216002a40a8012849c0732772e069c8dad45bea401e84e, 0x4e039901552aa89dc3589e132c6580055650c849e04e116a423bc788f2b223eab36da5543ac823cc41aadd62ab837cca07709c002532a6154aac0a93c0261ad8c855650c00548012849c073202aa55513ba8613c266b4196, 0x34e5b5841064f4ab23ece4591388921b79be138004d89bd3666e22d9b6490001f394ca98552ab0275994306904c1ac4c801570bb0df9be5fac154d9744f4ab08d8005a4a203588b001299530aa55604c132e115205400942, 0xaaeb4d5f1152360000eae10d21aeb331985ec8095a4d59e6f9839e62dac208300094ca98552ab152054009424e039901552aa89dc0986b0d2ce8130995c213926d65286cf19088b5beb781e8cb682a40934778f11e48d970, 0x4e2a1c732764e00f4d41060ab595c6a666685056e91b5d4c6cbf813001299530130d22a9558150022a40e84e4e23993806b04ca1d3b03d20d5959a14159eb782ab211c0b09603003ccdbd332e122e6a04c9a25366f84ecf0, 0x5e0329608264f89c93c2c5411548951a72e1551422e853b61a3c3078f31e96454f8fac361f9d743e7681e84e00096e2e41507a000708cc21e098002a599620833aff02a00000ca654c2a9558a902a04c358260d20757084e, 0x4c9f13927858b548969c0aa8a763c4798f4b22a7c7d600c348ad5887eb990f92a3f41554242336475de502600096e2e4340aa00253001026aa054aab104a9840b2562c1b1250150ce151913281d6b8999181438a3d3a2e1, 0x9d298008135502a55588254c20592b160d89280a8671d6b899352a25a7016e30d27eb40b72b61c62f85ea745604588300009d298008135502a55588254c20592b160d89280a8670a8c89940eb5c46050e28f4e838c652c2, 0x22a138004a654c00409aa8152aac4088262cc94360eb0a8929943220ce1381333820c46d370e356cb097c54f04c0008304e94c00409aa8152aac412a6102c958b06c494054338546443ac9f940a549c96f8e1a6246c00026, 0x26aa02a0a9556a9813059002204412ff6661b12504e4dc9d09f9405a14a9392df192accc02ec3505bd7884e00129809aa80a8ca054aab54c0982c8011c63915b2c24f89c93c2c65f1548e055453b1e23cc7a59153e3eae0, 0x717108d532e0920012b4a6026aa0008a95562084a1c72cae2c39072001574390720004192bb46a8846c8d80049f50c8d800a7957528106000c818e2df5b649c7580094c04d540a9556a98130590a81383386d638138004a6, 0x8ee7e49404956cbb0dd1bd5f6c062121d0e4749582cf2480f8248005e407d5d2ad824490000593f2d6c5e9fc5fa1550f87200129809aa8152aad530260b2004413180ce1b58e2e4102250b616f6187496591b0e4bee1d849, 0x9cb918c0670dac70248e31c8ad93927858c50276127508b34a19ba60e124001e72dec30a180094c04d540a9556a9813059002208273180ce1b58e3375c88fc40b3f1289b93a27927e502a92d01d69c9445549d833d492c3, 0x2865b9422f227f3b075956000124274a6026aa0008a955620836a4a5c8549530260b2c716dacd27e6e936953000c65729862a4002532a600204d540a9556204413186669283604e00129809aa8152aad530260b200440882, 0x27e3acc30cf5e4b0cba1bd8dac069dc6e30340637afda82b2cbb2652a6002ae9ca2ec000cc9a83f27f0ce1632e80012dc5c7e058c004a6026aa054aab09c1b4248011049297215254c0982cb1c2a649d441ba6062051a30c, 0x1c6701612c6192558004a6026aa0008a9556208a98676301502481521ea981305956cba0719804f0b9464c3d2ac00024ca6026aa054aab54c0982c8011022084a04e0da9298e2e42a454c93a725106e98195656c38d37274, 0x26aa054aab54c0982c801102208249530ce0558c33321e150361565a04fd372841c6b0864a724f0b18c012d38140d86ae63761240015694c04d54001152aac411530cec602a04902a43d530260b2204b7af13505b93a30d, 0x4f0b80c019600129809aa80022a5558820cec602a32854c205998496648703601504c1648795351e9d170af01987e50427c4e49e096d523005c21fd54566a763ec785911e4ab00030660579153000870fe21f0aa4b4004a6, 0x8e5549645548f31e0ab00094c04d540a9556a980088110419d9986c092cc98c01504c16570af032cc82951c02551c583ab62de658000495c329809aa8152aad530260b2004410676642059986c3f24b53a1566301506652e, 0xce0558c33366415036196302bc4ab1834f03246626e87abb0b79175a0054004a654c00409aa8152aac408820ceccc24b3232c605789566301519406c02a0982cb20a547014eb072dead97447134e4a9492786423849eac7, 0x4dc125922a604c1653a0542509e50e8cf524cdd8e08167e250e996f56cbb03912a560a20dd1bd5f64901f1745fb1b4e953ba03504bb26507c0018e2d060645d7612a374a202a00009329809aa8152aad530260b200440882, 0x129809aa80022a5558820920542706d494c90951bd51019c004a6026aa0548015562080a84e0da929721864f0125922a604c164408cc4dc9d02a03e618c2cf383e00129809aa81520555584e0da0044124a5c86193c0cc, 0x3f21644a1280ceb95760e14685bcf35602d2b402a2b90e4ac0849961495885113533a1500025d4c8e38ce800ac079a5301355025054d5c149591c78a400150935904248558cb0004b6f04ab00089c8109200028446978072, 0x60e4a9372843762ed862b62de150001bd2e0c2c2a00094c04d54001152aac4101509c1b5252e40926193c03e5f8151370191780f8004a6026aa0008a9556209530810920542706d494c901303e5f86ed8632f5c86193c0cf, 0x26aa0548015562080a84e0da929530260b21244083e0a89e1903243f2c704a1ba37abed66b035f8a11859273a6348942de25b18236d3b8dd40637d418847b532b990ce9d04b0fa0a80022d8ae0ce00192b205c8c902a288, 0x9c00009ca70920001303e092098004cd99c1240001390c0f80001302b330130000273000a800002a940980094ca98008135502a5558821020982c84902a13836a4a5c8c901f3200a8a218392a4dca105d94356c004004a6, 0x9126740001307c3486900090f22069000153390570000029cc5480014524452000092006bc8a2000004134d41280001304e0933481300004c1501f4d104c00009cf30a8000130150273401300004c124274cf04c00009d0d, 0x266766b9a0000348d00d2000006481a00003486900000234a478d20003482a04e91c348000d20a813a468d20003480a99d918348000d202a676458d200004e6b19d0003482499d1a40013648a33a0006904933a3480026c, 0x36a1381f4e636a0000999d9ca6d40001393a6b400013a226940000134138cd1800340138db9a00006802a0159be680001a00266766e9a00006802a0159b8680001a007c1266d9a00006802722d340000d003e093364d0000, 0x36c000db01509348cdb00036c05424d2236c000db19da046d8001b60a80fa901b600004c2751f36c000da84ea9c6d4001b5026152759b50006d40a99d9d46d4001b502a0fa749b50006d4248549d06d4001b5093530da800, 0x4fe2f8db8001440053c108510574dba7f154a61519e73ae5aced2d05680f42ba1f56cb748c9b700028800a882bab445f2fe548398552a34fc75ced0e507accd0f9b70006d827013a4c6d8001b607c152929b60006d8ced21, 0x3ce748001ad0022894430027b459839e7546c18e71bc5c2c84c096c24ebad3b05939e000511ca64049ce7000a2eb08e50001449e14415d36eb700c8cf4e26dc000a20029e14415d43a331372af21033d6880387e6dc352a4, 0x2c009ed1660e6b05d9ce3c4000e91df60e2ece79d20008a03530654879cef80035a004512886004f68b15d5171c4e7a283a4c18f38ba54877d5b1ca30449d70b1f3767480005a1a6c793aa0a2d6b84ef8000da8a152306, 0x308ca575abd9047e4cb0428b0b5a9da0f28e53cf7147000965ea9ee00028800a883c4c009eb2f2ba7a5520aa0daa8d388ba1909f8f480035a004512883c4c558013da2c6b0f38bb546c195b1ca0ac61093aeb3d2000511ad, 0x19cc1cf396c546a64551e9000004511d24fe49c550575d8a60d41e9000b093f8573a4000511ad00204c0a99d510c009ed164f0574e92dc65ec550c1e23d2a2c36a995485b0c29ac3ce2ed49d725e0c18e527f4e0826b58e7, 0x1541fec217f53079cb5d72614ad0211d23be00000aa44fe79c5f2a36181f8e780014415009a882ba51d372af3d277d839cf3ce2f96d2a360cb440614700028800a78510574a3aaf2109cd800e74dc4f56e32f62a5fd781e9, 0x2ba51d6a80344ec01672844f0391579084e65feb91b75489fc5f1cf0001fc3553336e00051278510574dbb0028f13c722af21039ce787fb0879d7f35e0da77ca3800144054ce8014e6c013c0e489ea209e95da56a1e50003, 0x6b400d163726fd90d1739c7c05e9ce000b053f0563e0000d68a20260054415d28eb5401a276004f4e7b08a2ca113c299549280b7d72372c868b9df3d22f884aaf3dc0026b2c14fc024f48005849fc2d1df00028800a88, 0x6112d4e7969ae46e699b21a2e15ce91f01ca4245eb2255ec1c73a1d5e10fcba1ee000694008a29612d1704b239e000d2801144a20ae9475aa00d672844f089d8013d39ec225a9ee1541a951b0739d5c8bfcb0968b82591ce, 0x59ca113c0aa0d4a61519ee5cac0093a1d1983256043f55e9ccf80573a47e87b3171ca3998c33330287d780552aa534fe9f28e69a4fa33918eea0f70004b70d4fa0004b51a8f91f20006b4008a2508b383515d5aa00c9ed16, 0x4f0391579081cec60dbaa44fe2f8e70001446b400a882ba51d6a80359ca113c1ee532a90b79f26004f6b95166106e4dfd17642728f80be212abcf700000233064aaf4fe2f8f9000144004ce8490a80f8e72882ba51d6a803, 0xfea0951b0e62e388df3260320005115d44e06401a873dc0005115d21032538803032b44e70001440054415d4f051d422d559c00cf71ce5cac00938cc192b01579d217cc395207f28e000510013dc738a3ace5105756aa84, 0x5b851c8aa7339c0655228352a2f8b7aaf56e38c0b53302c00051001032c014414722a9ccaead15b860d498aa0fe6dd51a9461cc60b70e05de064001a51440054414722a9cd801ce9612c49395d4e2abc0cd035b8a4c350aa, 0x9612c493a732bac00e71ee5a2b700198343aa4e1fd5b02cb85768191541a82ba8264eb18848e555ec98701f925accc0b00034a28800aed5112c258927548a0d4a8be2deadd7804b032000510010a80f94415d6007b968803, 0x22b2c258cb29680589ecb536ea10e71ee2dca8d8487e36e00000a945dc1f8f70005dea545507f528a7d76b082d6738001a51440054414722b2c258cb29680589ecb53cea8d8487e49ca4d7796c36e000d2801144a20a3915, 0x4507f58316b400000d2801144a20a391502c4f576cb09632ca5a4b561079cb62a3612bbc40a000006945100151051c8acb09632ca5a01627b2d4dbaa46149383f9fd612a794996b36e001772941027f4001a514400544147, 0x9632ca5a01627b49e5ad2836ec2176a005b889c6427155e78836aa452a5b00b00034a28800a8828e456584b19652d00b13d96ac2176a00548a54b62000006945100128ea208a81627abb4c1cb09632ca5a4b561080183b0a, 0x36e788f396c546c254caef1026dc001a51446d800a73a4f4a1440162309e064cb09632ca5a4b5548c29839fd4505ad831e2000a200b11828ea91853071041b5991b70006b0b62ec28e000d28a236c0054415d28e45539cb0, 0x67880024d104c9d000000266945100151005a584b124e6dc9eae5230b86be1e7378a8d86b271542643485652ab3caf27a4e13d872ab53c4000d28a20026da584b19652d1441274e6058aed2796abb6941184f042064a71, 0xaea8cddb26404b19628e54040005113d5ca574840c94e200d002d15e0619010000266940083e09c289440169612c4939b727ab948c2e1af8c013995d3c4c39520aa0d415d51ad03765799328c4de8000e2f058c54864ad1, 0x51057539cb096249cdb93d5cac02be1185c2789011ac3cec9d51b0d1541594aa03038a0d380c92bc00d6b1b7000264552c556a4227b2b02bc9e901800026694008a251005a584b124e6dc9eae5230b86be3004e6c39520aa, 0x904b582116fae4788001b60025b170d873cf49c4c8565d67885da02406b456b22719e57997abc4f41a4c2b306633d8f10002de2f95e203000c199018440400000a7f4e14a0af0c959ec80c21e20006940980107c13851016, 0x176b84de1e72bb5600196f5e0a584157f0da1b1832cfa590fcaf15773e2c8628fb1fef2a399b04d2558f2125360000511ad00204c0a99d5106dc8aae527b4593c0162baa65521e72d8a8d70d873c49d05da7f4e07299495e, 0x33ab853a0cc66439d38882646c29ff842ae4108003066401b10200050eb456b06d2bcb4101000144789441b722ab949ea7802c574f396c546b84551bc4e86c143ad10dac806622765e6c0000a202a1501f19d2d82a93a0fa, 0x76820000aa084c803631f376c557098208400000ad15ca3242127d35033175b1537610800001144124d81e25106dc8aae527a9e00b15d5462a90100340889c648424fa090d40cc5a0bad8a86c4f68080026c04809000015, 0x102bc51680052ea308b22300033836be0436000512023ae6c0f128836e4557293d4f0058aed585a200c21298350b84dda08a590fced211518b74c231707a2090fb32432000af15741e8440045c4b6f4d078000921519031f, 0x7a87831a208e69a451a48494778318004c8e4d250004b70592400089628c518001440550e95dab118236c6e28c83a37bc3ab27051d245000961e7a3a0006b4008a2a2c89cbfb20ae41b50da7150e728739b95e0c28d4223, 0x414bacd403b4e8c7d8f0cc0b4cc9388e70c60018aae130488000117252b850c80014457401a875a21b42d02aaf0c9101000144150d81e25106dc8aae527a9e00b15d40475d0ca2d006cbd4386d640b410e8cc22e9d1229da, 0x9318aae14505ac8b2cf498000009bc0ae0a9052d145acc98c2280b4c7d250cc4980014027d210928000e74e2168415726145a516800530bac2c9b0000288248543c4a20db9155ca9e00b15d36018d012195a08802b82a, 0xa189e1800cc580325951b70002880099d02ca20db9154f018c9392aa18c559093d600331600c965418c000a25106dc8aa7802c5757293d3c418d761b0498940318004a0b84de1295a09400016b22cb3cc0b1528e4a568250, 0xae4b0cbf8fa1994a126202532a913fa200486a084b315d6ac04f1a2086c190e2a78c11b69dc6ea031bea0d593dee6cb00d51aa00176320440930001693735c8f100034a2880099d0c6bf00b28824e4aa58ae16432c08c13d, 0x3669314caa4440090d42705d642421abd560c18bf955438a9d98c6d13c518749884a88bcf5be13d600226a2f45e0012c3964a8000db0010926740a8a236eb953c0635104f5844b539ec84f130b1ce57568ae1a4ebf00b558, 0x33a0554415d006b45439b75ca4f590ae10c6c225a9cf5f805901299548880121a8662a617589901810d982cf5369e92f000144124ce8155106dd7293d642354f9a780c6c225a9cf3c4c2c7395d5a2a1d70afc02d5607d0cc, 0x5106dd7293d642b85844b539f49c0b15d0074a143ad16169f467ac33e6979762200486a18bd784e0a604f099018cc0112b04f51b522d3b8dc73680c6fa828c8b02653566ac0025983c994004678d6734e68001441242a013, 0x3566cd26299548880121a8530bac21ad660c9786a800002288aed580d287153a7d8c11b47c46e8df5647739b4bc000512882ba9e0dbae50c64f5844b539ec84f12d135689cd580036c004510490a804c2703e4f018d7e0cc, 0x8db1ba37d598c0576ac0e77362b46a3f73d7085fd16446e0012d46a46e7ac000051a83500055d15a2b40030896a73d7830b2d26ac000a20926740aa8836eb949e8636112d4e7a785f8058aeae164278943ad161639c6a9eb, 0x354db8635f88a190307414bacc0a374e815c34a995465b91b800144a20ae9b75ca9e03193d5f8355052eb3026ac73a7102c4a50e2281f4329582c454f1b69dc6ea031bea085a5329c0ca98f46e8dc000a207c1380a849, 0x5601584c95e4f4bae7b25e0006143529949800009d4746e000d68a236c0046aa8836eb949ed27a2c9e031afc02c5751bb1f4144a0fcaec640b74c11854346aeb90e74e2af15806d1969fce5196a507ceb5d6244480619196, 0x4cc458d42dd532bb113a021aa000511b6002a217293da4e058aea985d64a02b2dd4fa89e942660002891b8014f018d7e196198355441b75ca4f5844b539e058ae9ab4e839d38abc2d2b44bfd7b66093198d785329fc72a7e, 0x58c071931283f2b7496819000288db00136e18d7e2882ba9e17293da4ec225a9cf32c3306aa284049f434a98546604d58e74e2af0b4ad144f5e14caa42dc354000c9a50808000a24f018d7e196198354dbae502ca20aea5e, 0xaf84548c2735c2bb49eb00032a1d859964bc33141909504b142b01900015d0025e000b45859861c0af0cb0000260045103e09c18d7e2881aa4540b1185da4f58021d5c29cebe1b72ba00d138c987f56c0c8aa0d415d41327, 0xa93d0cb000026694008a2510456584b124e05abe01928018c3f8aa61cc9d51a8237c389930d500004cd2801144a208acb096249c0b57c0325015228321238d412c564e1f8df30d0c6000098011440594415d0c6bf0db8d5, 0x5285b93300034a004513002bab44c328722b2c2589270fec9ec085a5d26dc0019609c0fa7d9960006582a0499f4658001960266767c9960006580a99d9f0658001960928f4cb00032c139181960006580a83e9ea65800013, 0x22a9cc0b019280c006aa0219349c018630c6000099a51446580099d02aa208acb096249d398162315f00c9406005756898644f3f27e9b7548a543190856e9983f09961ac982196e64eaf5788e3ada12c31800002a55522a3, 0x4fe4245f27e560264af27a4d400031a8802c064a007f154c3979a985465b933000144004ce8c99deca8db800026004d28a25100580c940af84548c4b096249c31ab41aa9983f85764e18c0007e0acc986a8000026d851288, 0x198c6913ad1532a913f9a82de4245f2bd4de000511a50032c6581bf5842ec848e317ca79582f32d24f95eb0d2dc9b4001a536a28800a8802c064a00635ca49c953004f13ba58cb0a186dd600cc6354b0aea2787eb45332a4, 0x961430dbac0198c6913b1d2bab4537a664f2c392702e1c6bc9681df22cb754606c4cc000511a50032c6581bf5842ec848be53cac0b491657a9e4001a536a28800a882ba0580c94060018d729272549e2774b1961430dbac0, 0x4f049e774b1961430dbac0198c6913b1d2bab4536aa44f2998001a514413800cb1960c392702e1c6b41611df52c5a5378590d8c593c80053c9f53f29f1749bc001a536a2882700102ca200c9400c6b94953004f049e774b1, 0x22a0640000135a288d29b5511560ae816032501800634f0b949392a9dd2c65850c36eb006631a44f4b168c3f63a9a936a6661ca928b24e1c64fd911ca3be1653f28c93c058001a50026d45126602ca200c9400c6b9495300, 0x2d4a1150a6a0dab457fb042ba450410cc1968a16f27c250a3d749263be9f000116592a6147800002998f30bc60833150b1f63d514efa7c000b417f13f104c2d350004faa785e2660000040b2724f00656506300028939278, 0x210325252911c2c28fe8822d6f694f8814f80007eb1958682548800002a3c0b551172b293c2900000040b27c51ea4d4829eaa22e5652784f80000b0bc2da9e148000026ca40b0199042e5478001440040b2730329985e1e6, 0x530458d418150ab8d8f84336000164b17360164c0b1f360000d28261440053e0164fa9d147a909613514f4b19aa79cb616d53e9e0840c952238584aef1029d0001a5144098008164f89f53a28f9612c5484d453d354b6a78, 0x104bf0660b94e65a94227ca8a6c170a92534bb19029c0da1b065aeb5a30e4932b75240000a8490a8bb1900350761b582a9c000168155721a76254d0000021240a8164e65a94c27e194c7c9420a50abb01aa920006740a9b0, 0x4e80585e29e1729ccb51e6542a113e0e45f8c2c66082524c52bc5450da8a0d82d163eb84ae9285bc6c0000011449d00b0bc53c799508e46162085ca73524c8c2d5722285fd68a92000004510164e82f14f1e61c8c2c73aa1, 0x5846f992a9d00028968aff278a700024d1c8c2d4d00035a0053a016178a785ca732d479950d16360b96a2b145241b51397f66b5e8411ca61638cd8000144b457fb04228208662f3646cd4c105a450ba58f20a524000008a2, 0x212bc9929a806a8e16b0752a927a3046d8cb4ee370ea31e22637b79b1062ce38480e0175a6be41846b95198b000966082a3000980d71ae0011a0610c20000142e85d000014240480014f0c598b0000044130b49c38d861df, 0x40b273526a40b6a9e35c00000a744f80585e29e3cc2e53996a360a6972a9ca8a62cc58000022882481533a1382a013178a785ca733cca8436a9d62e16a0916a7e4a1179b3519889c67afc634adc94a0a2aab118d8e2, 0x2f2000510150a80faac0fa4d03153a27c7282ac603c353a000020c01800002719d25c4721b27c0009b00211c238000515581f4518753944e80005115dab0758f34608db1ba379c7ab28e8d800000218c0b1ae51e5a9331ae, 0xb06bf0738cc304af5583202fe4a0d133113c55d4e9791a34ec751884e91607d9947583440003e02a6744f0e74f8345ca2541648bde64363523440001307c054cea7c1a22ac7443679811cf40b2364d8ddd84d1a20022c979, 0x45e9492a14479c58433a741fe00131bb04e80001f015092674591a11f6f31ca9a96fe495d225400098dd6a2f0001240a90a2bef30d080000857caf800896684bc8000922881f55b2bab46ac109350ad5420241f4b947213d, 0x1563a0600d04e82c8628da8063fc000a202a676ac39a288476acbcc4e86c93a0008d8ef53a0004d80148e91d000054ce8fa1fee50a211c7348bc569b279c3fc0024f8d8edd1780007c054249a82123e8590ff8e6408bc9a1, 0xa8a4a960ae137c38d7f0ff000c818b92a1c6b847f80009228800a8f4fa18cc5a7f2129f80b0bc508998eb1e635ca64d402456aa394315d5a26c068d451fe55d6b2b037c3398b8e31ccc2c688001440542a03e09d5607d0ff, 0x50c9f2a292a5c25007193e5e40d57e9844e8cd58d2271fe000af2e51c8bf1708cc1964a13a31f4f80010e2a74e8000008a22ba9f484a663cc2f1580ff5cb0bec18ff00028800a7d178a11331e62bab4484ab019e3387fad6, 0x33a7e88713487c1d1200da75266cb23e972214492a06122db848800010144288008d64d09a0008d64388700066ac5c6620a608c6913a9d00042471872616ac07327c0002880084902a9f45e2844cc7993f95d360b447f95e, 0x1f41f474b9445e4703e80002a0f82719d1643692a1a18cc470f0a3b7461a0740e90011ae2a1971d00000a99d0a80f87d0e91563a0602a40faf30a211c734a946287d00093e3642e54a0012cc0b5480005103e09c05424813, 0xa8a62d3f8bc4cc79884ac153a32d8228435ca64688ff51c5786718557a6116f2276347e96783556eac09632329c6550d27e3ac3e84887d2204da1f1e14761a0748e82ceea4590c58141f4000072f859c004542ce3a40019d, 0x547a7d0c662d3f90902d515608bc5086b94c8d11fea38af2663cca7465b0430a3395babd308b7913b1a0fa7f048c6d8e74eca28ea204568be07d00098dcb97c0011a8ff0910002880084e0920542a03e51e9f431816, 0xc60000098b35ca643ea73526a414f2a02d81f4000010c662cd729902ca3d3ea7f178a10688ff51c1f5728e45f8864660cb6401f4000010c662cd729951e9f53f816178998f30d11fea394215e4f95143e8e45348659187d, 0x780f00006302cad15e05737a6ecd3a085d6514000163505b54c0ff000694510260020585e0634e72c05c9089633526a8c9522384e707d540c28488d10007f4d42ed5261fc48800002738b61e75daa7d8487e0fa0003187d, 0x6644f8c5800002288318aa53e79c7f8d102c2f17db0a0fe0f113d2c28af815e082228cc95786a5a057946add87e5f01e0003ae7690f83d2f80005f8e75fe514000490a80585e0631543fd5a1bd0ae344a28bf1cec817faf0, 0x1fac9972b2722a69cc007f51abed78030104dbc180004d80c018000002288318aa53e0585e0ff5686ecf39bd0ae3441e13d49aa34c594519ec818f86d30a6114b83c000288318aa7c0af0d3914530abc8cad00d461036b33, 0x314c31981432f862d22a8d342000ce854026fcaae19442e144330a732e7d03d0a7000975f799700114c538a7000020330660002895a0e77c0af041114afeb443683c0000045104e02c2f0318aa1fead0de8571a2a7cdd83c, 0x2ae62c8c954286088c555c32829d0b8c4136281cf9ae16444874b6814e0022a1122240012ea646fc6b800007010280500004c431062000144451578631543fd5a2ff30b5fc3fa8f2ff5c00b1bd0aec814c1953b0cbd0e8a7, 0xc62a87fab40ae6f4181e62d4b941e2ff14eaf2b90cf366c81438ce24cb08180000021380981507c2880b0303cc2f0688631543fd5a1bd2d4b941e2ff5306542ba8f4fc450c297f6df5fd905707e41fc67aaf3424f60728d, 0x3522acafba23420004ccf13160001f04e32a6a23046da771ba80c6fa82594c78d41d250c0025975c3a40026c04a094000cf19cc806200017ea70a2ae56325a8c02fb14e000009bd568b00b61ba5400f0000a21a2a3c0b0bc, 0x2c29c620ce19e3d85f9d817818c7ed7f37882ab90e7540a18961f52d4bacd419504abc16b23f286768c5a8dab0684e49f426cf31e71443fc0020c41f4547d0000150922f0b086735c3a4e48008b6724d700033a0f824815, 0x17818cff2bc56e6a0b696c1febad502860acef88b92655e7f800001144345478304fe0585e06317e29c678ce1887f98cab45815c8739a82da5b07f9263e6bc575a865fc1f94d941316b58ff0000021245104e1a2a3c1827f, 0x7c1380b0bc1a2a3c1803c3fc69d729144fe18cd416c1febad502860ac799df1175a2abc678c41ed0bc159a25ac62e3046d3614ee372dea031bc34d4162a7bd1fa082ca3507f8004b2ee9040004d80ac1580000228818016, 0x79c510c78004385f0be0001444f4a058765ec810e97c2860015a0163ccb58ddad142e18cc5c6da771ba80c6fa8263ca1ab01ea3c0748e9000b94318168ea3da17b1f81c50c34a3f65e50c00063530bac2b217000004ce8a2]
private def sub_c_0_3 : List Nat := [0x3e757ccb9430001240084e07c2880b0bc1a2a3c1803c3fc69c7fab442eb948a1554fe761502863ccb44c297fafe0956b1bb1d29f9468f5045560d813d392cc0ed14355f0bd9297c65e8fcc7b223e66847480009c7d09b3cc, 0x37abb0748000c6058b696b532a605503c0000045104e07c345478163b02f01827f0787f8aa9a7228b947fab442e3a4f3a03378b59688c4232614bfaaf51d5fd9031c2804a09eb2f43a91553b16044629621942860c00055c, 0x618354000301a2a3c0b0bc1fe5b4d3ab45e0af0de8a71ce33d8c8ff000004318165323a4552c053e6e8f32ec54416961b2485e3fc000010603440b0bc0c679c1e2b437a3a4b51a7540af02b8a756c3101e00053218c0b057, 0x14f0bc3697f81ccc41800049ee20ff000a78218430000020c068a8f02c2f0318ff1aa5b54c8e91541fd6029853ebcd719ba3cc8fd513560b4c3161c2f31e000008ff0603440b0bc0c6ad0de8e92d469d4fabc1aa1f85f8e7, 0x5aab38c0afd078218e90571cab8c4300000228939ac0212388efb21824218000011442e53991437449972d720780000086302c2f068a8f0600f07f8d531e5b636a991d34ec431c31541fd601fe5e6b8cdd1e654416ab92c3, 0xda15d8e18f0005bd819840d4c6d8d30137663c002a05325bc7f8003cc5a54427756e16c748001442089e36f1aa000009e6172c2d3f0d117ab4068800104398a12711a2000008635322a94c03002ca7d429e61724595127e, 0x634c0d500450d8c08ff000006b9474d2a56e450c79fe0b09f54f0fd37a1b98c30f5b88a96b9282bcb116c109378b08c78001746ed6222a000add8d2c061ebd5e11fe000b96952884e49987f8aa53ea60c7af31041fd8c324, 0x48a0024350d9ad51a82d0656e77d8c9fe45eb015e1836027a404b1b64c33472d7f45e0026b4c00121154f80900121a86cd6a8d416831df212b053f009154c69450cc45e0024350d9ad51a82d069809f54f26f212a245dac1, 0x9ad51a82d06a232c65850c654f80c79a756e77c01d2a2788bcf32889529513e12c37eb6117800638c9c658e36649f000486a1b35aa3505a0c77d8ca7d5801acf4b3248a8298e32719a93999a54000c6d930cd1cac717f1bf, 0x31e69d5bd2a3be8bd3e31c48a42465ab05829f98d1280acb70ff4a93cc63c0052a90d4366b546a0b418efa7c638c653eac055e7a5228cd0ac4a16ea8d0dc914001bf0b4a192a10948ab010527c000ac16092b4a80024350d, 0x570b8dfc83fa5ecccff000212ac122b1a196c70dfa545a09140010958321a86cd6a8d416831e94144a0ff31c3cc32e54adc48a0015bb182d269e54af5634c04de8bc5708bc00486a1b35aa3505a0d44658cb07c143195003, 0x5e258cce245000c72b812c37ea191780031e9364350d9ad51a82d06a232c6583e0a18ca80190945e9148a2bd3fcc6865b1c2586fd681fe0014a884ac149b21a86cd6a8d416834f394e7a5051fe63879865ad2952cc8720e3, 0x6547f96027d31e935f0003228add5e52a3d28bd228cd636158b1af11ca9f14c0805f8cc804ca93cc0240024d7f34bd7e3322db2a53e0003f282926999350bb1fc9fc33858cb180049a8a0c131b4147e5762e38a4fe4729fc, 0xa1b35aa3505a0c9f55babca547a5229636363358e57037e4a5431630014a926af11caa2922b1b19ac717f1bf48a00072a0a4f8c7122a45000bad05056250c714c28548a200ddafc5140024350d9ad51a82d06a232c65850c, 0xa0b41a88cb1960f828632a0067f93eac0012abcb196934e9153e28a5203353aaeb0ac0240028a19a61160aec414a400031b4144a1762dd468a280052a0b0c607f86d4f80016027d6395c2c39291fec056f86b48a00160486, 0xaec6d81a6f0d87f8001635849fe4a3032deafc5f8cc5a463c000be196c0cb180090d4366b546a0b41a88cb1961431950037c063d268095849fcefab76305a4d3ca9468d015fa660af5c1920e4012000c7a4d90d4366b546, 0x2563298d963000c0cdf9639b55e979b350e63314f2780d69f0002455849fcff05753c914000be21258d81aa05829f9809bb0d8c09228002d269cc798f00063d8d3013fc2f884b03540b053f1bb0d8c08c78005849fd051bc, 0x9e729e60552aa91e23cd535623298d85951477e54ae45ba4f148000264a595f9835140013f2b10b24ad3fa8617c9f00031b582329228000069158d1635849fe4a30337eb917493c49a9f0c1ad25becd4b6d7a53c2a94627e, 0xa5efe54d80090d4366b546a0b41a88cb196143195290638b0865a9000121a86cd6a8d416835119632c28632a48a00c0498f2c6799690cc4f842559290256a4000486a1b35aa3505a0d44658cb0a18ca93fac25a4a20358cc, 0x11ae2a1512a20012dc5c766a74004608db4ee375018de636a09982ec129c584a00098a35a5834e661f6198000c6801b1c5843385f1095b0b054dab15ae6ed7e0e31c8c394d8002124a16e13c66438d872e31c846578abe, 0x1b02bd4221282ab01e698129e432d7028a117e1291c4ac96c2e21c86fcc23265c87e89e28c7e55e979c5209556c7f29d336441cf94b2a24d1528b326aa9ab12691bed740a0008b8e855300000e2cc598004ba991e8aa5, 0x7e4a31558005084248b15452d279f957a094bcd550000ae4a6c2a84af55fd54800ac07987c8145524a56e13c258c600a0000ae4250550d90cac96c1bf378b9175572508bf01018464c458aa30d3f4a5a4f3f2af412979aa9, 0xa82238bb38b028000ccd422123f8ce29d54c000dfae427958084ab2ae530253835554aaea14520943f95329daf46714b04a00150884d603cd30253c86ab63f94e99b220e7ca5951268a945993554d589348df6baa9800095, 0x59c8bd6e4a90a61280000990d4366b546a0b41a88cb1961431954c094e00cc79633cd5814831a5368298dac12129fc2b814552b41591bf378b91755725f84f01032661a7e81aaaa55612979d7a52ca315346da771ba80c6f, 0x3e014c161e6540c0435009000b49442d80d60b01600019ac6c019bb604799692880d614c2980019ac6c2b1bb50abf4940e55b8c389e08066414c0027d5807485f20a0aec6d60a86540334949e62d2bf9692881cc39435b25, 0x7c058c00003028798deb035403342b86a6046ed8b0e55c6c9d2684a46833836a770a60018b31e6644996eadc27c1280002c3ccc0d503010d405000486a1b35aa3505a0d44401cb1961431950090289f5601d217c1298e0ce, 0x17cb49444a90d6160c7b0d5ca394d3b2756e6fd1780049a2019918f00000c0a0535a4a203598f0a6000c7b035fc5a4dcab75c8398c7800006334b198f376c097e9693723957230e49a63c0031609439526b0e31e002548ce, 0x5540014427251c2fd6212655eac0af22f0000264350d9ad51a82d0694e00c298be17af81179e6604a7c668561541a5809bcafe6f5900e564c9359292655ea414702e536bc0d38ff0a60001216d5d8a6c0006e31ea40000bd, 0xd43398a98f63a1fd04b0e5ca5b55500017c798b49b95c89347330e45e0024350d9ad51a82d064fa9cc048030a69f82b0aa45e16162aaa17c2fd50169372b92b90e661c14c002b55886e4932a055eac0df91657869cb7aec, 0x604a6c002b44fa9cc01aaa7c0b0cdca0924cabd562a037eab4403150d6c8114182604b79760bd22c69d5eaaa000b958cb27306c5580a4e3ce5b586aad0002a82d27e53e2f58186d0d463d8ab270feab0000be0288bd50303, 0x61c5b555000510a60b6a9b00121a86cd6a8d4168327d4e602401853568aa9442723cc2fd61a0924cabd4d8aa4fca7d468bd22c0514c16d0a600001a884e42fcf3486a1b35aa3505a0d29d5028e37ea6caf301560a345e869, 0xd4aa82b84558cad9562ad17ef815e06d34eb9575a4d308129550006061a9692885b0ab4d3a345ca63d56800154af067adc31e57993a8c0fe209782ad0005ad759a72daa5d6c4a9048b7156000154ad18a96b0fea6c402e5, 0x602bf1671e60fe88e54aae63a15d5980064eb1ab92ae0002a804c86a1b35aa3505a0c6e504a9f5546fcf3ab66025bcb706a52ec818b86b0fe2094c2f0306aa8000aa90d4366b546a0b418049b953e49904cc094e00c0a303, 0x22d5d16f57ead85f857586aec0008b0d42a95bae449a2fd392bf0d65b99aa97104ae8000aa00669d7213c49aacd5c86a306b7d9a88252ea30c082f668acc0026c05e0bc0030159c79911a889521618eab90002a98c983, 0x4608c002e458e6a15a0570b0ab9570001541fc4118a52eb1c002ea52f2a58eadc250aec000aa00679d5cab40aead8b796e5c8a5c412ae62e160352886027995c8003ce2a801ab3576c057e1e62d2a2172080278b955cab9, 0x116b911c13c49ac3476abb55cad82bab462a6641187f47cb38f1a494895892313526a0022724949200179cc094eb1ce81683c6d74f180089c78cf18004ce69a39b5d4d2b1c0044e34c698004534ce99c0046a4ce99c0026c, 0x5b022cf196922869d4fb0355aab161b1d19f09156000154162069bb558ab00028856815c2c40d58cab556800154b909e24d61c1fc4131552ea302b91956c78c002aa15521a86cd6a8d416834a700674d5ca9f50a798b4a88, 0x28ab0f329f6061a8252b717ea6d5a31d2d61b54b84a00015cdeac6536000351e615400cd3a9b0ae6ecdeab65cabad1a18449a12825000568c5561b1d2d6a6c403a653600001c86a1b35aa3505a0c4d40a2aa15529d69288, 0xd4328848030a62fc663e05beb794dab66405bd04ab70a6000df9be62c38817b2426a9354d80066ac643686a412c749a80010a14cd396f57e14c00003574ba55985300121a86cd6a8d4168327301200d3e8534fe2a955135, 0x37cc5c71aaa5beb799002f412cd19224d0a60006606b4e4aa8002c44126fd902c5198a6c001e609521a86cd6a8d4168327301200c5527e53e4245d0146021a82985756cc5cb796e52e2097220910ac80660530007985d301, 0x558001590ba562ad56296b232824deae957e69d568003cca25592b658c824dea9b6068a0c13025d22e8d3ab157c465560002de5b174a9b0007982500990d4366b546a0b418018534fea80848be1769f980869196c094d856, 0xab98e9bb55c0018f2c419cab8001e655a4245daa0606164362c5412c79620ce55a000f32734fe16556b020d8c0c429bc536afcd396d5d2ab4001e64e6a253fab255816556b0245032981ab156a214de181232ba55f9a7, 0x3c6c554582e3c600025486a1b35aa3505a0c9cc04ca700679829a6f53c999562ad5669fd592b658c824deb1d5368d181ae45d21b49e02451614c00109176ac5503030d8c090daae41249962adc376c547193e64eccd26ab3, 0x22c5530153e79d568004fe9cd6c2346304f126b0e104ab0458aa5b8a30af2340009bd4586c2bcb75560005b0a216950d94f2a5f00cf848b909e2341f2ad96305852ca2c12234000ba4f1983304afd1a0005c89358713c, 0x4dea78f3ad7824ae4662b22bca2e54b181055fd4dabf34e60d74a340010496bab32bcac95cbe0b00c618ea4dafec3440ab90012a58c31d1055fd5c8005b8a2e54ab300121a86cd6a8d4168327f468ab537a9e0d879d81234, 0x350b28000ccb00391992c7000b9586b2634e79c2ca965b0ad88babb000ac8af2b15ae2e95d0005a52a42d2b658c33159a0066439172b2734e2049faf161ab60b72ad00121a86cd6a8d4168327f00614d6904a4e68d181aad, 0x24c9cd3fa094deab545aba7c0b49662c764ec38dfacc0000251a12600721a86cd6a8d4168327309414d3fa094deab545be053cb4840abb58eac842ab858c5781730334efe414ab15c2b2978aa65980004086c6666154b2f1, 0x602a805daad00014c25486a1b35aa3505a0c00d3fa341162a980a7e53e2e91a0000128d09320990d4366b546a0b4193f8530949cc01a6f53cab545acc49aaec40b2761c6fd1a00000612829c86a1b35aa3505a0ca7804a34, 0x5c8936092b75a4acd5d0cf63aab4f3ad75720a03631e55c001360280500016c30e2522095b296048ab40005309521a86cd6a8d4168327301200d1a1094fcab54f0bb512a8181ad84361b1812ae24cacd6e95e468000458aa, 0x3ba1e55dab2198accaa15c3c81e4002d29e6578a0ab3516c390ea0e7e5620e13848181995d80048ca949bab90009ad6914f298ac8f20cc2b8acca600089c570ae0005c8936092d255c331592ba516209871e76d4b5d57000, 0x980b5d5597655ce2cee88448ce0c3b2ae001434e29767162103838483a1e1570005c89356950d94eb61872ad10478d748cc30645d5f9e300156e36a6b4feb9126a384e70496950d9ad30253aae4fd5085d28561a410a62b9, 0x19e3a98e8b70ae1602887814c5589d87a20e00127b5916e002adc6d8dc9fd7224d4709ce092b7a1b3003ca843c6ab8af1075647745b8fa5725303c8004d74364315e2a8571590fa3c8374839d020e0022990720e000e2d0d, 0x1321a86cd6a8d416830034e612829ad25108d2b0169372add7241245e8e1268ed4fe4e2b126bab718236c65a762243c88b1549f882107298ba58ab1d1c52a586a23174b38250000ae1616314c0009fc5527ea8421e86cd6, 0x8d42704e0000a693470880298c9029800116add690530f215c2c2e564f3b0838820a600138a7734e61939cb01932c6b9926278c608380062ac743f98661cbccb787900022d5bad25645318ab1d0ff2a6124c44e246829800, 0xa0b41a79ca79813d27aa3047b3e27ccfa9f73f0254fd484024dcab72d200cf32d2ac15468888b13414d4aa70ace5bd38814952a416e31d63161caf0581da4e16ba385cab1ab11d72a03e135921724270298008a62704e000, 0xadd692b2242c62764a957e9c48d121000ac95bad22789c65488261c5bd5b2bfa0660c14b1d2420015b969526799692954e159cb79a822e9c5372845672a466183304c615f2fe49a32808af259e5044e00090d4366b546, 0xab6c3a3046d2df1969dc6e56cbcc44d03306c7420a0a5f8ab88b13e5c4484001b956e5a4f32d2a1b35a603189d92a538a2f1988d15b2f3afad958aa8149cc95868ba086a116c02e45e000b791a5b08d0002a84954465722f, 0x4baf489080090d4366b546a0b41a79ca79813d27aa3047b3e27ccfa9f73f0254fd484024dcab72d200cf32d20a6a4c4e12149a3858c4ec5652a55fa7123414c001b956e799695609ad30090a2f4704f0769384e358a54882, 0x5ae07020326028000dcab72d2799695514e24f11a4ec52a8bd1508b81ac543c8800f20013893ca1b35a43280212a05620595c606d9222a050a11b50bb5b08a8002d25aeac5150cc5f88a80014eac079aae15bac848517800, 0x828297e2ae22c4f971041000a4d692952de6a1431174dcace81909198af82000090d4366b546a0b41a79ca79813d27aa3047b3e27ccfa9f73f27e9b93cd2a58c24d484adcb4d51116b718e8584bca54b7a86028c38af2b0, 0x90d4366b546a0b41a79ca79813d27aa3047b3e27ccfa9f73f00180909490a7e9e6ac06e5692b72d214c3cca96308e09e24d1da4e2b155b8c11b632d3b8dc2240a2930802098716f5c6bce81983082c7404800ac079a6b4c0, 0x6101a926d336480e8000630ae0c00b07f5f8c20350d5648168dfb6f5a04b00f8000261242a00107c138510860c6a645503002cbb15b2e30febf0350d1610355858bf3800255bb1844e0e939ae803e49dcca8d5be5040a000, 0x40a01f53218c2b8aa5300581d1ce5f6a3d600535875c8a297f4540005105a24cdbc29800002288180e127a9cd6028d22cb56091260740005100153218c2b83002c2fc0faf30743916185a37ef81852731c207c002fc, 0x454bcc550161729f9399e610ca60182fc6161a8c0a2949abf9f032137c168dd316586c7def886000058f30300c61fd858821aadbd9083c4540000a29906018c0b01f454bcc3fb086163540f80002807c1822a5343918422a, 0x1c2a518ca093f049c1d28d2e04596aace2781a985b350fe0e8002587560e8000011725a93981f000004318165322a94c0140ae07cf30b94e68a9798861c80e96003c0a6dbd68d720da5fd98814000004512990c60502b81f, 0x6005914b086163549e27f51ca816a8e62bcb59580bd452000510010c61fd2727f51ca807193f5aa509862e417a499601f0452000c19806022180002634a0045101602807e6a19a06018d39cb052a738840f89aa326588aa, 0x3ea801d11551ca3d3f83034e8a5182e333418d68ad52bcb59468bd37c2643f2b5582ac18b31319e33834c6d66ac069dd724135ae2c26b14a691c0a3d00028831afc610c2cc1a4d278cd56a86a450a396f15e46000051001, 0xc68a571a3047a2a82ba8d510cd6b90e40a6b00298001541a96730422c1b54ba88000288db0010600500b01f074455479a74528c1718634fea395023d2595ca092b75c8becc0335ae8c1273a9f4fc2f51e8001440040b014, 0x294a4034ade5fa504a50005f8b389fa900002645eabd6271b69dc6ea031bea0976294b7834827426a8ca50002bc53ca52902940012cbcd52000000a9f4fc2f51e800002168dfaa0460000510300280580f83a10c69c8aa8f, 0x23a2c4002611622c40055d0bc1780019d09ca8c29c2623a4c202c29362528004678d6854298006ae9701d0001440c03181602807c1d28f22a69c4305317ef815b9c0460ad971b202941fc352fc0280000086351ca80e9a3d, 0x18c5de1906700119cbb97700001c630c600116ce61cc0014ee3725fa020eaa0a152eca680005407c054d3a5631a5282f0c11626c44b8f26b4e2459a150011662589712e0012c3af3620001f05433a17860b501623c9b2208, 0x11800131bfb3980000a8496eee24b317800001cb3166000980bc1670001242a0132ce190d886400098dbe9b100001c3206400116d189770015744608c000124ce8150a80f8f99c017e5d8b08673986aa329b14023c9dcba5, 0x154a50d3af152efc84646511e5dce63893625984600009c04c2487614025ce637b33e7300045b4665dc000a200213809849154a50d3a970dac74f99265f88fd713f24ea94500a151185dc324322ce5e03b0a012e731bd99f, 0x4003911fb0a64674c931f353419c012524ae6e1dc08c2945d4bb85e162a904b9672f00080053caba830bb800aba5d4ba80089a71846000002668d40aa5282304798d07400a9c3b8a726e29d00200116cc708f0000040a849, 0x510008000a200218c55014350a614a1a752e4554683002c07c43002304b7d8b941104bc401000002288318aa0286a14c29434ea5df911551a0580fa9f060218cd2755f8b398087f27c5518bae25e21b54412817ec74e010f, 0xab06a00b27a8da6c29dc6e28c3aa80c6f687506ac884464d1c56a6559674d812d16165fc732bd0ce000d42fc59c45c9f28e2305017905e000004510143500c031816154a614a01f22a69c4328d52e00abd05aae4add9a8bf, 0x288318992ba058f31b05aa45d3d086000288d28010286a14c15d0600082f1820c605972b355e539c939419629c2580e551e7c1600675aa7985f8ff380adc3380014404c7d0022829c072a8647218c180140bc1a44c95d, 0xcea380a0300bc608d452412ec5d9a92cae42b400141284bc44b800002694510140600082f18202c575b786703e4608aad59602fcb84b156e49d183200ce0005115d004050d403002ca603393d10cc20721405aaabc5f867, 0x1328746618202c7985f8ff56f4cc4baaf22ea393d00315a2c4000a287e89c568001445744ba8e12e000008140600082f18202c19d4711715adbd6a9e617e2c47fab73808c19006700007c5f9704eeadce02306402c400002, 0xb917514262ebf8df067000288010143500c02f1820ce330588862bb4904ba8e62e4ac962ea0bc000cb0011446a02f183530b556891744ea3a7e0869fabec9eae524e4a960086000004510630286a0180020bc19cc1a98, 0x3cc2fc01aa03e45bd5b9c0460c804b8000ce1780101406018c0b28d51c45d672d50d22fd6f2af554218000a20bc0080a1a806018c0b15da48a354711759c60834ade59e60d550672584998bb1c28489c64aff380b010b867, 0x24e050000300c60580a1a800419c43097230a602f2fc0fc501790020002880a1a810c058180020ce25c8c29822ea193805e0c660834add59e2f5582b52102fc6785637cc818b9271ccb01858e30bc000510016deb396a982, 0x5c339d3f0ca1c4cd04b8001440040b36f0040c031afc59c5000a2e524e4a98d2e6568a3c2f2272feba4ef8e32127813f2bd0fc19c43000668cd4c2067000b458e9c00bc000009a5144b397e14003e45580a7396032658b19, 0x8967dcba800280390a516700028800802060058588cc568528952e52ce455398b1000288ae908192af0019525a259c002d555e2fca50001446940080206018c0b31924f2c65828f12e7c0951d25aa4245faaf16200000ab4, 0x30b5e198b144fe13028b301ca9f9580992329e8260000920550f8510aa4a5432a706ab582880002a676119b279414400049026054ce9750981e8bb86533f58aae1970a24943db670980012ea647dc5dc0045909813000459, 0x92054260861620081806302c7985c81f360b55399405c24a9902170ae82894b1f50c9d01aad606a000db0a20022185893da4f5600b36f0040c031a1d1988095a14a4e64a8a01156106ad0b9e63ac6c2179955a356d5e227, 0x1624f40a00006a0c0318162ce2c40a2995e61fc0a00006a0081806302c7980fad553213170a2a280bcc2600025415d7604c0002880080206018c0b0861624f4b3aed6106ad479153cc0d473ad14981a95e27f1960d400001, 0x1ce1313fa8e2bcac1469090d21595e3162fe39598a9930a1440006a0ae2098b84c00028809801004b84182fc0c6059840e149a9cd85af001269cbf8ff6302a835057380a6146a9f5d8464b72d006a000510300980517e308, 0x2058f32e51fe7015b8b10006580081451c144012e1060bf0318165aab44af12951a1a42b2de62caa9138cf5793f18dab030c549261ba62f3f472a7f10c000008025c20c17e01402cdbc318353cc2e40fad55a2c2d39a4d, 0x6018d7e2e10a22185506a0ae13146b176166ad780bf0125c1729fa380c611397f5be9ce581411f12c59a3251ff18236c6e8de3b8f68960a2001051f925a3fc00051060bf00a0020c6058430bf1625c15e2b755443c43000, 0x17e4b49680002c7989697056e7011832725a00000863154058f329f5caa61799c02325b96806a0da6118eb1e4f64b4000140c62a9468510fe008180165685282b92827cc5d71ae262c61043000026004d28a2028059b7802, 0x64e6155e2b72128253fce351f390430000024a55a1094fe9d85caa037c5b9710860006740a851028059b78300c61fc430e425ab4436b3562ebf95522719e15c2d301634adc22152088000288861c8050318aa51a1fc0b36f, 0x88a38288300c60584329027eb54a50bf5542c48797056e2180004402cdbc431e617e2c4b82b73808c193886000004222d110c42067a7f66a3384300034000428863028111470305aa5794687e5acb44010165602198bae3, 0x2d5c8961269632c147a7f088a40a12f01c89395e2f117e51467a2903ea648ca8d5bc1a42200062ec8d26af01c8af0a28ce088000010300c60580a051088a38430e45685289495e27ec5d71a8d0fc1597131630805000014, 0x300a649680019c33d9a8b10002889612662ec8c6729c10c000511a50021100a5242baa38010300c6059481425e0b91271265e32c65828f4fe38d5e0bf452bfc0f8cf53339c8ca8d0a2000511a50020529215d51c00818063, 0x14e1598401f374a6591a0a5d4c788c86951a158000a2002052920025784213995d51c1440b0bf4fe21a092b40880c031b0414e4b4dd2a047a1f82b06962c158000014fe9cd470636467c18a20a644ba98f07e19aa359a919, 0x62eb8e58b233812c09e29c51ebc13f9091969f8f82bd6341f913867088000510010ac144220142ba0c0318162102fd3f8b1608aa865b3514e000008a20a21100a5242baa38010300c60595a2bc2102fd39a7f10d04858b04, 0x12c4f99a02802f2781400033a288552815884d4140280007e23046d8dd1bc771ed12c258000a2028574720350ac000008a24e69f88a3e0212adcef9260a2000d28a2002050ae8020c6059475240881442b0a756e4b093327, 0x66a1a97e2ce608388af1540da8699a49e52e61236af3a7607d80bf88b09ac8215c3c8158002aa19ec102880034a658008a20a80f87d0142ba18c220aa51a0c00b05151e2e67ecb09f92c4649260acc659a86a5f8b38af154, 0xa2000510142ba18c220aa51a0081802856815d8bae30d4bf16713e250c5971184050000008a2028574010300c60581410817e9cc8a0510ac39073af0050000008a20c6110550282109f8848144e64500b0bf1f457546830, 0x668259928ff004000510010a2110318020501fd70857060bf0350aa0285740b2df5a01595b16e530a500f9a7300c217807c0a20001300117a3453f4d41933542b000002008318440501fd708305f82a80b29f3ccc2d5104c, 0x332c2589274e65753c0169a8c226a93d63260d13ae15a215cb82c662ebc08481e57805000013002288318160600080a15d0882a9468280febf17086a0ae144a11410e4bc1859ab2287985f8092e09cd740355d83e064926, 0x2288010199612c6594b44e449d398163cc078d84b561756c9e84b1c05495b8280002880b5513cc5756881e0002897e0024e45753c06302c050f32d5616a1c8c04c5c2050001a504c0045103e09c008318aa504bf035272, 0x4f0058b81525a20d400001004064319ce3dc0a0b729f6121f818000002c295007f050000d2826002288012720332c2589274e65753c2fc028a0d4a8289a8a81844d527ac64c1a1d44e2b568d5b2de2f9782b7096050001a5, 0x64e38c3e0000020080ca7309840c28856000694008a2ab8009390199612c4939f3abeefc288008ce9687a04c000694008a20049c80ccb096249d3995d27a3818cab7a5812c56d5b088000d2801144009390199612c49395d, 0x3cc0093915dab095aac9c747429c001a504c004510140049c80ccb096249d3995d4f13526a83027ac64a452c06a89c568445a356d725620ac1f08c18359c258001a50022880b0024f05c1390199612c493a7756eaf1182c6, 0x34a0045101309c0f8010199612c5394b296825a5a93d06ab92afd5c3e65740b1e650eb553981e02849eac0630a22c46893b0f04e9a58995040687ab26618a0d631be0da9a80a0008cf1ac788d100119c6b0b10002880b1d6, 0x5c87cc93b192ba058f328736075939a78ab957c0a01e1bc1445a8c727678458c096d65e8280991acfa44999b33ed540a0004b51a8498930009753235f1ac00235c543ec264000070a01400044e1f81440044b89c4040f000, 0x24e9cc0b0963612d6ad93d06a0507004b56e050001a50022880b0024e4258d855b14f5840ccb09632ca5a4b527a0d53c15d3ccb548c2e40ac0515e014000694008a20a80f8ce8130920080ccb09629ca594b412d2d49e835, 0x88000d28a20020080ccb09632ca5a27303d2d4220e056e078001a5002288010199612c6594b44e449c0b1b096b56c9e84b088000130010049e00b0142da06539cd49aa1117683003c000d28011440080ccb09632ca5a272, 0x9aa4f58c94844f4b1688ad0f956c2b56203c000d28a20021381f01e5c80093c0160285b5780199612c6594b44e69c8f31b096a29eadd610acaf02228217406986044000058012723607993c0142da0797806315462c3f30c, 0x19cd000c8000040042d8db5ca2007227d02c0000097f1909cc0a00034a004510160049c93c0199612c6594b40285b40f03527abb65a830004000d28260022880127802c050b6a720332c2589274e65740f2f05c81126a030, 0x6a00013001004054ce8a209cbfe6a0145f73553991434ea1c37016032c0c0f300632cd52730c64a79c232d51d60b81800004c28801001100a7943aff5f64f654cd49aa9f45e06e606b7c5d9e757eb59861191c4af80f000, 0x60bfe6a4d54e6450d3be006a2000f29e4fa1b5a00bb540078000a204c004014d49aa9ccd38307c00597f86e2280d436985680a81798e347a9393eac3ade0d40001533a28827319600bed81b3549cc31929e708cb547582e, 0x3ce5b1901b353ebbdb285100000427013004bfc0f17f10011149a9e44e0c01a8503cea7d8600f7bc16cd9851000bf96830749c4fd8626e2d62e85e2be0a000000a9353ca555016c0880000086d30aa541a80004c28801001, 0x4c8f70498008a85643e00034a28800aff03c5fe584b144ea1c1a85166ac018ca4e24ec316f93f5aa3f4f3aa00fe158b68500c600149ae10fe158001a500428800aff03c5fc1acb096289c4029e5261102896d952c1c9e927, 0x3c89c3195d5a45fc1829e526a00b68bc0a061579abf1c6140000a22ba468c2adf14e000510015fe079138632bab48bf8350a2cd56fa4e234c314a87f53ca4cf396d0a0144000a243089cae94e7f15891107c1262580025d, 0x52a7383f8aa5c6a7d40846034c942300034a2880080209c0f97f81e2ff2c25886312d56e36c6e8de89d8c9ed0a34ee80d4124c9cd0c0305401402c0280fe2a961afe5026143501a5c6cd1929a24262602800014400428aff, 0x12cb4aadc6d8dd1bc288a70a02014f2935002f0b6ab857f108230e3614078001a50022897f81e44e18c538512bab48bfcb0962498183190a0118280000021194f2935002f05d96d57e11800002002054ce84e07c16161a73, 0x380ae02800004c004d28a203d351f02714e72c0aecd59624998c22712cb4aad9708db1ba378465debcc70c42570118000010fea79400bc1c6afc2300014404c04afb060000d28a20040057f83003c5fd13cb096218cae926]
private def sub_c_0_4 : List Nat := [0xa2000099a50022882701e06005031b180a0a812707f666145949089052c149cb124c82545ab82300b96c02e00004c00aa0050c294f24e666c2428b299047f54996b0c6000008a25409cd379140d8a2d6813f0a2000b80bf, 0x2898713d468b6145add2bc2d4000b133ab205880016205424c79162000588150931e0588001620faaa0b10000faa90b1000004510540260095001e0601180a3180a018c1730e5fcb8c4013d5a4b609628b2bcb754600e, 0x2fe1194a8510000781805105c05113a7114e0b8000150020f8588a20a2a800f3180c62d52707f05cccc992710d84696802e0000085a88061c5c0e02e516a0000a80107c2c4512fe540a789906c16a5c0e0050570a005e0b5, 0x5ae1b11fd2e2a855d3417b00c119288880a2428308637ae18c0044d31818c000042e21840024f8d8dd428800a5895a96c70888118000060c2018000a20020781716f0a2c60dfab617cf802329505c0000081e05c5bc18014, 0x416d728db16a35800002002200708e44fa2d400001540c284889100004e411a765205853800004288098010a81241701e6308c02d8305d8b8d5b1a72e093871a955d0ccc3f92653ca4d3711827eb496c52c3cea7d84b0d, 0x2dea80538911ac378b810f5a44f4318002dec606b1701bc3ad8733349c3780000234a2880096f0b6379872e50fe69e582939626a0c1926528b703613f5a03ac00002144004b788027a8d16c0b51b669d4998322eacc6f000, 0x1e26a45588c1e83d00025876c3d00024f8d8e1c78800004288009521004f45aa9e526b495c16d1d600000815092a4d4f29f5280dc1b8000042003fb351bc00000a955405bc5380000416d18320122000008a205c0798c063, 0x5be4fc4881453c111498374dc6a1de0e356c3ac001a51440080980133a0541f01e06018d1397f9612c4759275a45c0fc02e06a2440a08016b1094f0445269441d1bd4beb0ec10377bcef0440e356c6a15f5421fcf00279b2, 0x24c6ed9202e000288171261229c417000144c91b2b2024e6f56902e0000040f03005c18c0a17f44e0d4488a71bca79498371d6f78fea4e2d6c240f00034a2880081e06018d1397f9612c4759275a45c07a02e06acd5272f2, 0x4121b0c12c95c69c42c90863eae0c1863000098d28a20020dd498449612c66a2739aa0784082e630cc999a0945060571059640324c1ab805c000131a500228822037102a7a584b19a89ce6a81e02889c1706d0d89c58b2fd, 0x5285ac7a00014449904a8736618c000a25fe3ad8bd7f6484982d28706e000131a51440054984453d2c258cd44e73540f03705c18c0a0eba66f78170001441b4c2a715c64987cb241d6000d28011452c258a73630cca99926, 0x1c2c8162b1f29805c0b800004c61922270b015d9006d30a1aa06afc0165ac1b80000489c35b3205c000131a5144004270020272c258cd44e73540f29e0880b97f81444e0dc31b241fa3d007b0c64a6ec0a000002a4d4f29f, 0x980080203d35139cd50280b80ba9554029d7fb0b30a5b170858378c800a00004c694008a29612c40f4d44e73540a0aa53ea501ba0963205d8430b27a385692b82e005c000010041501f319154a513996b5c2bb42b9bb, 0x2fe0b968b1866443c350914e21416930727a79d840370000c17fb0b50e1b4f3b031f8000510130020080a48265269c8a01e5409fd6d23d02e5fc1830b3cec0834b15358161761850dcc801b800004b458c16f37e16d76017, 0x412b955c0cc5a48109e8421fe0005104921232d68307048578662e1570ac4951010001242a3325c6ad97608121232d99ad060e578662b157c4a81c2e11fe0018c2d102e5bcdfada56c05c000011440508a01e06e2a94f8fc, 0x2fe05d8c2d1904ca41ba7d4dea780f2715161407f9012301b1563335bab604083161c0c40026c0620c4000490a816599318a66b4040929666b89708382300002cb1861420599ae26441b104a50202000513326303fc80ac2, 0x14404c00814904ca41ba6f53c4500f0170603f17fa876181b440d7f62ec902d01700004c010011440524132906e9f537a9e34e4500f17f630cc80b8310b61686dae55d8998662d24084f42101700004c008a209c0508a1a7, 0x1b8140002638381080044e16c0dc0053c4560c40021844e8e126d5c1bf579cc01e00028809801004a800a11490469d94a7f5b42ec41a7d5ca16c2c2b45865b0732f302e000008130292099483753c9f40baa04fe2ec0a000, 0x1c089d0c15230ab5948b001fa49d9aae15be53c0f037ac48151104202e0012ea6488e1080000202a0040983e09c938ec2a0176268f3a9f4d756c52c6da760c4e188770c778ec8370843c5b08760a04dc490d16900dc00007, 0x4510a752a05d5001406e4f14e2d530ab7c9f9175c20dc000375dc93976b082d80dc001a82dcbb584a4e06e0000080253c20126b0803c000131a5002289500149a879c0ba73960a54220a79ab2c4b607d5389349e238, 0x2df39d79b0813c1d6b155c1be6503b8a70000083706b63a110000260020500b81e53d351398a706f354210370000091386b608108001a500428800cb096229d4a81753ca818c85824e0dd9a985440c114e4e73dca7cb7037, 0x5b416c2223d2febed80a389ce25c06399604b2cbb265464cd57998516c0001b95534e0500b81e14e5fd7da380eb58aae0df3281dc538000262880100102ea780a01e06e69d72858228a82413294feb682d84447a55568b1d, 0x610e656e89e4645043aa655be2b2ac5591a2e6c6e0f773805c004598963dc7b8004d801c041581b80012db701a2000028ac15800051002002150098a7ab71b63746fa77406a081753c0500f03734eb942c11454120994a7f, 0x5e65047e0001444f05b000002a7c53800002a4c1b8000260040101507c2880a2a002ea784d01e06e452411a72aaca572a7f0b0b691e85b08829d35d5b14b18236d3b8dd40637d4116cb458e9d32de2f9a24e712e1a5798cb, 0x1a53547f8561fa6ec80857192b19932c51ca3fc000020b0404000010ac158000170282906930a5fcc38700b64e21b54e1705ca3f07f80034a288008029612c493a091541614fa9463a1ac350de5beb84b59813500796f334, 0x16c9349d271a38208a42f306c5b56bd0322c528000a20040d81b000276520a400014546ca40001454689d8001454749d0000034789a800612bbc4092d0000501b8ff49a461768ff0000084011800005c1b8aa14e79c4a0a4, 0x61cbf89e1bd0bc6089e0001545b0b82e32da0d82d1bc5a52a58e9832e2001792f31025c0000ff29405cac1595de5b0b3800002c28fe959000004fe9580000054a15700005c0a09414834a6a8ae3466a0b58a71544b49a8e0, 0x2b00007e0ff2d85280000152a3fc000015403f00009414834a6a8ae3460500b8ff29455cb39351c02d92693a4e3470411482e2bf98706d2dab947a0f40000047e0f4526a789e24d3fa5657796c1e8000512f22e0204b630a, 0x9aa2b8d1958038b90aca095cac659396d44ec397f9bf03800000cc32b20007a09414834a6a8ae3463815ba7757a82572b192da1b864a9c460c9d002c60383f1869e70380002703e038070000020dc1b80014a2b05657796c, 0x26a3857220924cae0b6ad25ae60c8b2b325a0005113d26a000a50f4128290694d515c68c0e1a82d629c968aa26a4ea8e1482ceadd720e0038000b5a0924cb958c96d06c60d59ad722c59c000a224c4980014a1e8250520d2, 0x6ebb41413d0000084d13a0000dc8c2ed5e0934968001e8250520d29aa2b8d194a0384b4ab9581549349a8e15c856578a0924cae0b6ad230689d992b35fe4fa99add0d80700001c2943d0571a3148348d416b14e4b45524d, 0xf8270dd2e0000274ff2ce0000984e0f0564001250f6560ac95800096dea15900114d039580006740a87b0f6000ce92524a0002a04907e0fc0004e1440b4168004d80b4168000041aca50001c0add3ba090b4800a4000, 0x8d0588b10008d1188c91770011a08690d0005d4bb9e12f0ea05a0c78125d40003e0a831c6380007c0545a0b40000205a0b40005c4bb4092f0001f3c2a2ec5dc00054092ce4bb0002b259cb83677505c4ba800092054b4171, 0x26c4d8000073684d80019d244488000ec2f44d8c618e41ed50c917e32a3dc4c9d51ee002351dc32a000248542fc5f800013324648004d698108cd93663240002724031c0000984e0e86300004e26c4d80004e07c368bd000, 0x3ae4f4a42e45e0824f99260feb958cb275fcc3864d2c44e5282d0575feb713ba8c568130aa15e05accc1f8272b05d4869912ee5887b9e14770f0911367905f8c90ad3b48447b8004ba991ce9920000f82a0c62fc0000a99d, 0x2da3dc00013144024048001444547a000026ca43e800128290570d23473547a01c06e4b47b8fc1fe1f486a0963232513a9c27a2140e00017680c9e80056eb907010d0003d00e12d06e4e84a0a41a5354571a315455c539e7, 0xac297eadc6d0740005119d056588000130a803006000005598ac000002998a400024c8255c1a71e83dd68a870dd2a58c8632da9348aaf01764609e8f70000053e93d0000053f9150008255c0f434e024429801762f9692bc, 0x3ce29d68a875ac1b98c86349a4d6260b502e45654af0176760a416c2dabb0a39bc2b0030b13025bf5ac6703a55e95a381162eaaf4561772fc3d504191001574e417e000054ce9aa2ee0001f0151582b0002588405d40003a, 0x9d13a6754eba9d26abc932102a4d4b1a7228a1d3896f2d2b42412ca0d83998b059652b0a179275b06a8d500017e399591aa00069dffb0a57e2ecd10005cac64c01a00005b1760f42da601691970000724107d1ee498f9a09, 0x85e3995f9ab354ae89f92a5c26a80028b6de6f55fae13544fcd580099721a604f39ad29ea95548f11e63dc7c93b44286cc1a9152a634c79913266547493f52650ca294729252d46a0b24a49d4b92b5364bc989333967354c, 0x41482900027aa585d991362000009df322000f38a70392083ea091ee644049bf32e680d11aa1ee001268b55e06a8000a20021380101302845041a711ce07926c8265269c0b8aa4fa688079aa6125ac5d2be34400145a71, 0x2880984a0940009eac0378718e41cc5c6394e60000055bce60000027c0e4000002748e30004ecad8c88aa37e9dd43a9c2ba4b0d8ab236800000d803620005115d2ba000d88aa22a2ed602bc3781497824d1b04046c000, 0x12e1ad7e05e0fec397996f1aa0005100200204e4132902e2a93f1a75ca1608a2d102843d8031d0d425d9ab9910435472a8c57e504b7ad012e00051114368000f38d82d86d05d93d580730de101390934cbae3094395860d8, 0x6a420857a713a40000984e1441243c2440d05f48919f7b6de085878001150be97d0008e0aa9a7ab837cca07739800051001004354d3ae522805c5505812ea7c359e762a1798707f12e0005100100469d729145a205d4f058, 0x3d47490306167267e16068476184000490a8138098780c21a03b23b6ef0b21b9870cc1bdb90610000100298730e000510150a8124be9121d0599edbea28857c30bc40c20000a8490261381f0772d067ce80683a61d82830e, 0x12a8e29652d0f01842f20e2687719c9de0ee1840044e44c7780004e887104389dc000288270492688ee130682164c0cfbf626800000adc4fab9568b150bcc7504a6d4f2c3840b0d5e45ac2f0000a81251c0785cab44fd1bd, 0xd01d91db7783261c37b710e2000098021444d12b0773b81c5bc3f61402a098b776d8448388008a62a05400002a124271872c2fc6030710e2002299e53b80002a04909c04c333396f061db93f10de4d0000490a895a3288e, 0xd4bc9681410e2001ff85f0be000098a200245168830904ca4aa9a702e0511c0751aa25d378953980eab1256ab719636a5711c184878fd600c74ec1c30e25cdbcb99102cd5799820c20000a84909c04d2b2d10f01c4b419f, 0x118000098490a8004b905d154a79bc881612bc8b58a800096a350f300a000020054160100053c45c28000001004b9537a9f5181603fb085c2c54f396b0d4bc96814112e000008025caaac4aa6f53e1603fb085c2c54f396b, 0x20082a013144304b90040ba0508a2d10c217c500171049c4731a75ca0c2413292aad3c028a85189bd3f09a0b01fc7935c64213c03127118c5445804000674511f85a29c4579c0118dbd5fc012de14c6131e440b4015855, 0x11b127c1b1180022988b116002352411160012cb730f00000081314405424861228b442f81734f2099481410425c40b09154a797916b0e20c0aac654a495c448a00082383c1346f261c859617e25a1bfbc70080002483e, 0x1542054f3095e45acd589e0081943424448e74a39a67008000008a20920540984e07c1848a2d10be05cd3c8265205041097102c245529e5e45ac38955008ee12b4601120e8ed53b88d570ca0780ee428af88b68a23068004, 0xa3c9e004f29a18432be73361a0003c06a908c8734a0ca002344623e21840004e07c674730e741b3fc6e85f142014791567805342f8008a692c2f80014404c0084e904ca48a2d12aa69c0b8145ca1842f8824e239838897, 0xa02cc6305c00c1d20505c0000541f0010261dc2e1c1156e30378840b800127c6c6b01bc0001507c00427054026140598c61e21bc2e4040b80000a85407c138280b318c2c8628da8141dc0025d4c8ec43880002667451049, 0x8e699c020000921500999d1440f95fb072fa448cf9791271cc2999507a314bd8060ca3c8c906f20014c0025d7641bc00001004a7cb59d74de2683885c3b465636c73a7621cc40a30de170002636ec1bc0001507c15027013, 0x2fe0ac252870600000105b0560000980100467451017028452411a72aab45948300089344181e4e239e179a24dea7d3f28c134160401d73ceb858ab216145ac3586a24e7e04f0e660eb415f94129eb881585f0d0170bc853, 0x5d2b00b616d1762f15f85b00079c5381c9041f40a01734e011268aa5ca5fc9e826176160130000027f82c00004c0040999d0053526ab1a48aa253fac2014098000a282414c001e714e0724107d1ee3600a1b434e01126ae5, 0xb26f09eac163cc746505f00004c2e05c00127653d10a1b3ce6b486981306a454a98d31e644c99951d24fd4994328a51ca494b51a82c9292752e4ad4d92f2624cce59cd532744e99d53aea749a9dcb0a778e00b8001800fd, 0x380c0299e714f2083e84a604a714386e0b60500ba4d01a2099a80d0001500980d01a0015bae449ac007eae92d85b5798821cc4542d8000380c0299e714f2083e82656eb912685b0be1b913a870940980029c17c4542e0aa, 0x724107d3ce29c8a8aa27a194022965165b09e2bf0461a16b868000006a2868000288248230460015b8be0b6c007ea9617ea6cb6abf0b6000511270ca0002997f44eadd7205b49aa1d6d3001fa2fd74a9b2daafc2f800, 0x5e66f58eae904c0c0000490a80e4130000392083e9e714e0c02982601a17c0229c630adce98be49a8e08a9a01542543285b3886001d55c1be1a0412f35366f4e81d20d61bc3880d0001395c8710002888606f000054ee86b, 0x3402da4107d0b61a08087427aa2c3c05b00004c511e30f0000514f70e80000e00463aba4a51a80be4f0340001442c41f00102a4c82f8000380115b9bd17ec757494a0724f0d405b0002c40081507c289450390006817f30e, 0x1021642f3162a6178000014de1e0000680fe1a00000271a1a00001c538025269a016c6000200d1f92083eab70602087305b57edbc3431d2943309e85b0004043a13d5161e0340000380115b80d538024c024d0603987e082, 0x9041f4d01c0056c383407852c2057930d2d61780029c0120700200d1f89345b1a00b670015b0e4ee3983428b0bc2109505b000124512ad1080000e29c012934d005b41201015a7701a701870e60b82d8c00fc9041f43c296, 0x23016c002e41f84f43c0844ee22d4b2b83808256c08c5fc238962e35846a084abe11800000aac11c00007b335e2230460004ee22d4b1a8302afd990e31180000980209c03c07800002b1c458001b6058663321080007e01c, 0x9a26934c252b259db384d0009849009a0006740a9b212e000248152c824c000153b22380005b538070022e421e0347e0aa23017853af00d45ac48a971180000118f0bc0014e00903801006c820fa6002dae40bc4d44602e, 0x5380242d84d49a43d800fd56ec75748bf2dae64180821cc2054babf3501340005b5380700200d1f92083eae421e4d6262d23b07004613d0f05215c4522dafe54b2f04602456306c1c6ccd6f31f8c91984709312e76df4473, 0x50e1285000016c9342680d1f8071800fd0b6a1c0497f21e280500006deadd7496d1186a1792be140280000fc0392083e89a1544f5459175a0389100a000029d4b96b13400179abf1cc2300006d104cd42d80001a3f00e004, 0x562b405515e6d4308000014fc2c8000a24362bc001262baac96112c150000513f80b00000e0a31400517204d01a3f24107d094c0d438ce24c161602c2150c682500000325054000144f805180009a0724107d16c28037227, 0xacd984a0000347e04d1400517204a0561b8d980d0002800a2e409a0347e01c9041f425227184a1c879355a4dbce02b82daa59781180940010c2272ba4982c2d21844f5601010ae719900af184000ae8bc150424578b2, 0xab0340000bb27a28d6d126580722790c60000357da270385fe4107d094280f38a76122a89ea961765b15b1bf37816431b215823885000001abed1384a0385fe4107d6143094390f09a26840b095e25ac5000052cbc08c04d, 0x745886a8f11e63d47b2af57a458500001585dcbf2081e60012b0f14743c4002561b03686d9755be374b04281be3c40055d42437c004684c28d46e8001455646d80033a4746d00009c4c06c0001a05516faaf19c354000a2, 0x3ce29d848d518c4545513d52c5b15b1bf37816431ac1642388630000560418c8d500004c0104e0200400000d5f68611381c2ff2083e8a01f8454f3a3d176c249e87e5e0318159974607d4de1acad2c84ac0693b049ab5acf, 0x18400006afb44e070bfc820fa280630fc6143082528714643c730e71aa3dc5513d52c2e8b5abe1e85b5690a00003f00681c9041f43c09a0503dd708f7000008a60f7000c287e0a76122046a8001400357da270385fe4107d, 0x37879d8aa8559e1a44000056eb914b2e91546f08090e6404480000136d5d08700001abec0e17f140add722279041f47e30a1aa208730c61343dd74d721fa430002e41042a84093d52c2e8b58c257cbcab90c60003d0b6ad2, 0x5e62ec73abf2240000e00d5f689cbf8a021879c539121845b15bae49041f48a90e176b687313d2ba25abfb17274b7d358a5580450b12ea332691c091400000840114000200a10e64ec2a84128c10000179ae349a2018430a, 0x56e20c7eae9184281852f32d8430000821cc4545000000420c4180001abec0e4820fa5fd138a05c8adc861e714ec24890100b6454870e666a0400000d21879d848a75f6070bf8a056eb9113c820fa448b60c22282a84093d, 0x2001006c2f1ce3094b1185c202c0e8a73cec287b8e61ee0000101d03a0000e0100080364107d2180ad8c8835fe8c0489121e8309692f02304f4a42c617638d8510c0000ac0b2ec5e0cc8c11120000700800401b2083eb18, 0xfa79c5f0a7612454079120000407baff2243dc00319038430518100080358c04d1343095c1452246fc7e30a60e1b007b332240000e010008c648604d18426806afb64065d760fc614448890005942a889000632070860a3, 0x9041f473115224318590781342e880ab41340007311518c20504b220b81646300014ec24409120003dc0800d630bfd0490f614c8cdf90f00007008004218c617f90f09a2687b9c01464487e3070d803d9990f0000340e482, 0x14ec24aead237a3083487e62a2680010c1343194395d5a40358501c0200124107d27aa58a40bb1845b15f8c200043c0e10c1460400200d9041f5851e717c29c8a8aa52c308b62bf5e639c6300021e3dc0e10c1460400200d, 0x1f8c286a8811745ad78abe5e439c6a80001abec0e09a3012083e9e71765b08aabf56c448661ac5e63906300001abec0e09a3000424107d2942a87e1153ce2f984aff0fd0bd8a9011840000800d2183dc4d30a18c79d43b05, 0x21e3ec02b69242d24851122281ecb89597c61ec0004e25c4500019d238448000492144280003e1f63ec000a22b643c000a229c430000f74b83dc003571ee0018c08410800006afb038268c00100092083e8a31844f54b0c6, 0x27a210419a0056adc5030a5e679c5d8c60e6455748d30d8fc8fd1bd0b8c158f2cf874710329d33f84a07b83a4be7b04407b1f60955f5421fcf0012800144124128250002887d8fb000b19591271f6002ae0cc1f49ede010c, 0x9240700000153c0400001c9041f406afb134600080a70f079ca50fc6140a01731510440451c2f01a00006afb038268c00100092083e8d504a528550c21f84555b8bb0560595e1470200006a80d5f60704d1800200124107d, 0x2301fc021a05e6a5c8096e63ac38e005c0002a64e0250000040e49b0380000e04e0a92640e0000380542a4980380000e19d09d25c0e000038056a681c0000702499d92a0700001c02752c0e0000381241f4930380000983e, 0x52c6a178a971022100011a1541fd4b87235021000002100200000aa620200411424e22000000d0204040e0250b82a8592ce5f84603f8280f03889f2c05188242987b000bcc33af20f00000681015429ca53015f810913980, 0x2b8790420005a40340810162ac217086a302b417f2de05ecd00f30b5c87004000001a0408081c04a1703d86a60eb417f0de610b844002f7320780a30b5c87003d80009c2881782f000034080aa5182005b0841000008d084, 0xcecd066827108a30860b60a62a093422580c12a10960b156d359048da220438ea2ec26854bdd14c1600000214c2980000116e2a4000496fe2680000210e21c0025b768220002ce2bc5508b2b25682fdb78fa60825935904, 0x4a1700681015419d8c81e230051783085f8a5cc09350d4c7d6f2d06404ac338000380942e00d0202a8591010f669c7a2971004606f07f0501a9670581c44f96028c41214c3380001ac040e0251e8b48d3a978a428c59010, 0x8000068101542c85386717a0701285c1463797e07b202b84400a652e6d0d380450e5fdd3004000cd58016e302cd0a0adf2ba3d1b7abf14c00006b0803c4d40a30b5c8b48e00800000358cb2003c05185ae437e1ec0001c, 0x52e5b95b1be0ae170353015f84603f9a05e6259600e20b0c882c000412c7442096ab6258001f88c11b63746f31a7b4cc084000034080aa16429c338bd0380942e0a30081a980ace5f84603f93e340c003c10134e3d14b884, 0x2a04e5d058000160270499721600005807d2e02c0000b06741f4b70b00000984996c1600000d0202a85381c1640942e06717a0114615d368a5cb72b60b03796fb0825814c0200001a040550a70ce2c85e81c04a011461b4, 0x12c0010481401a0429987f05cbf03daf0640b40c096263e19c0007d9041625f92616c4340a05c000034083080b80a0b7028000004e705c0000042c4be0b00002c04e02b2f42c0000b01525e058000160ce85497616000058, 0x97e21486b083dc0a053b090fc1780000d020250550a70081f66ac820b055e5f8280b8a1d462711c03218c2093e619c352ce5f8178aa02d632cce9602712c0e92b52d84c3606d444850784020003e682426108ab840eafbbf, 0x6161f82930c5e2b005e96e1c6b05719be008000020fc02e9dc2f05c22a2f91e95d01a0417db0808446273b0419ccd56fa900ce000068100fa172413083dc0a053b090fc1700000402e9dc7e00d020a1d6d1150fa42241058, 0x28c2d720910280000200d020528350de0f60ac80880648cd44105c000010068105f84603f85c64ec642d0570881680000d5f80100802b202c742206d1bc1700000d0200107e0174ee1782e01c22a0951e8be0ce14c5b126, 0x9267c33800a789542f00007c1380d81b0001714e0be22a4208682b37eb182e0000dcc641590d5c8280873350b8000538fc0b45b8aba759042f43e9150b40007e0ff4ed2091e87d0b40000200d020168a506a0b83797f082, 0x1a468d3801b5686a0cd2bd5e23d425d5b4d62963685e10e62018b740ce2144d0910a23443b050128248533480620005114b14c000271371280001f04e0a01400001309c1d83b000002144288004c6fd44880009266c42800, 0x20bf00eae10d2528550171f80109d2b70561ed8c98203c4d47fa76616b7a410cb37e1f5602ec24cfe55784b0a20013d15e0960000681015405c7e0042744603f0520b8adc158d66321b8a529c6026fcd03271482b87fa90, 0x56680f70280080001880d0200502d01e6101488c2fb02e0118c82b63ab915b8c81404399a817000034080140b40798411829539c18800008034080aa1f805c18afc294075708510b80784030b0f62f8c127603c0001880d, 0x5c21440005941417d909180620017208392c6a1752970b20a00000426b2d4e781739478832ac603c000d6801a2c05c000042d2050000043cc0400000496a0340000d008010000100080502d01e5f6c208c07e0a4c240b844, 0x26b2d4e796902e5740f0313c55ca8b99137e45583a2d09a1689ea8b1c888d908590d95f81880002f45ce31186421680000426b2d4e78f402eafd5c065a2e45414191062b05910511544f43a0e26420c4002970be6a080918, 0x295c83382b640c1cdf8690000416930026a05c069cf0b545c1881400657451adaa5639d8384d0b84f48c33204c19d60067000404e40cd63eccd050e55c619c000cb1c8cc82e00014400c018000087882d00000879969300, 0x5605841b215e01a4228765824f50505c5d8310d42bd08a000008133d21d8000105a4c009a80d39e0500b85aa2f5c87a06702c20d783210560c4018cd63ec19050455d8bf013045000054ce84508a000083005a44d4069cf, 0x1a73c0a0f40621155c07660e2f96d2b70560c4000105a4c009a80d39e3d022ab80ca05e8b867062050ae8cb0d2b72958ce056adc3b000280c54950690004f5601010ce000188105a4c009a80d39e3d00a0170b55ca8b867, 0x212b059ab1c1c68299209200068c570315a25fd8a50c0f642560a8703261465ab05e6c683e9281faa104000021238ce43150fa000ce801144ca83d8000086c03b0000ca68c5702b26a20d8a2e42fe114000105a4c00ae935, 0x1254a08c32f6488280eb251643940e80036c006938920000c4aead150e194159a315c3d022b000ed56c3aae456e338733350ea000d18aea180c54382b5a2554bfb140f619c40335124278e6075ac41d4001a315cc528607b, 0x1e80755c09202e0c5688d0a2e422940f8ad60e92b0ee1b6e6c52800570034e7892062a1d8c8835a2b90bfd2803a064c286d5d82689eac355e462c3b0b03a000720cb65e26800092a50b918cb206620749ed891c8c900e800, 0x106c2c250d0032615142af5d82fc7ab063ae8e8560c22eee940c800092054b08c20004e8ae8b256012caf07650d5a45f8001b69586815d1522dd1d0bd000010e38b7000010eb0a9000554ca14314e000ae8756324d4069cf, 0x17e0001895d50e1d58c8836164d4069cf1e80755c0925a25fd8a52827a29c1d0bd032c1d90331ad279c5930c0440640003e09c088110000621d58c93501a73c7a15d03ab44bfb1414e0e85e8db4ac24a9413d3e6cbcaaa87, 0x5e0c2c9a80d39e3d00eab85a2341903073ea51cde569302871908b25d63d4111621e6cc50c56b0749586d8f117e318688d5445589e826b1b8e145f8000a88846a8004ba992098d1000010e68c60000105f8bf0011ae2a1d4, 0x6221d6b3060961d825800274342789d78da21ca336310e0000a9c11bc000020331a2000248150660cc000312baa1c3ab191060657813501a73d68ad660c2fc670cd57aabc118bf000c181895d5aca1c3ab19106c309e819, 0x1aa2361909f26c12c0026482e27c0000211a2340046a13e2340005443c1900015d0eac649a80d39e3d00e9f3062a1d6884a1a09586da3a1bc2b0611770968212b8878ca19100c320960000108710e0022d88d10e0009d15d, 0x1aa0012fd38a722fc00252a7427c000021202400045b120240000312baa1c3ab191060657830b5a24d4069cf1e80742513d2742fceb8d13cebad839bb43433990b1557aabcf9a281ea12c7b83a4bf572afc6d86676a78064, 0x7c054558ab0005755793501a73c7a2b81a08e86f0ac6c6e6c8a0d917eb58af11650cbad5e96c2503d5760f33ea2b0001e73b53c20c18c17e0000108a1140022688a114000548d04a62404489f17e6b86ab6413e0022d949, 0x1a73d78aeb414c86b5b311ca8e4593e42c0274559ae10ee31bd09310e00233c6b3202ac0004921627c000bd0747b07ba5f0ec2a49a80d39e3d15c15d50e20c682af13f195291b81142b06c1446c62ac6f3432ea36445000, 0x1653c56b03250c3cd1d3641200640004e0640c80026c0640c8000ce2740c58580d39ec65898d1164f68114f2662c86b5887000bc09d0d81b427c43999350671c004f318f942780002613c2780013e3686c1f51524e818b0b, 0x57a6a176254ad60e92b0db7360c825bd802c002ae8ef0960002a03e1820c8000312baa1c3ab191064d4069cf1e807452816616b44252b81a04f4258192742a43b0bd5e00e8450f619c310fa84f10ebc575a0a6435ad988e5, 0x1fa12c0001606257568a8710616d8cb0022a194158bd97e0641d0589de434e6032000004dacee0320001895d5a2a1c680756324d44180d39e3d15c01d0942940b30b0322ec5e1091f4c1d4321a19c26865ab02fe578a7af0]
private def sub_c_0_5 : List Nat := [0x57013c2507522a3e0258006324d4069cf1e8ae04901702c0c4aead150e34025115a2e4229456b074958770db7361d40004b6324d4069cf1240581895d5a2a1d723242fed029432022a0a827800062c2caead150e0ac22b24, 0x6160c80003202c0580004b02cc649a918280035371cf1c83d15c0160000c82581606257568a870ca0ac229a35c82b8bfb40a18c519ab1c0f69388a86764acd02ca0a164c68650160000581895d5a2a1c25b1926a034e78f4, 0x62bfc0b0ff35045d382df06a33978abd05a3356f08a00021c450870000065a08a000006598870001d84387600028a5908700028a5887600069400cb00ea0000216a09e0000b2d20620c82293d096000020b908a000720bc, 0x3342b8d18a41a48fd7fae406ac816f93f05245d7f2c31fe131f90938c83b04299313b1cd34b5d2b25c1a989d0011a8cf09d000c9586043126000020430860000a99d08610c0019d1440a414800009038480000ea1d84380d, 0x7c0440880000807c0f8006320c57f8165a446025ab809e1d4520ae06e1d8691a32da21d50a8401a2282506d4d4275902df1265780d2b10340001f04e0340680031902cb488c04b57013c3a87610e034480372daa1018aa1, 0x164b580e98b120074000165be5058f831034c2d8cad215213c0f96d1483fd628375da348390e527424143ad602262ced4f055e55c4500611a6281ec7320630d34b6100c0000985400c018000131362280000402204400015, 0x5c8074c282a09e5b41a8ff06e02c3500b000b9018aff03a6140d324616c640b2d2570bb0190451f2456c38ff19c6d15782a000069922e4062c2d8caff02cb49902dfafe6f01520a252c94a08065701142581c22a094729b4, 0x780000203c06a00018aff02cb498c81a61602c0eab808a4546701c04a0c90d0a930a6d1762af3eb61d8aac045029d6f03a2bc5505ba861e279d8602a0000596903109e5b45712d346614318ff03a0001881a616bfc0b2d2, 0x39082866b1f06a000058315fec640d30b03abb0fa82a5e0059692b808a4546701c04a12c9d0324342a41aaafb0ec55142de2bc08caa28657abc47a8f31e20eaae55f8660f0bb03d286e04558350011391283d00004c2a066, 0x4a12c9d0321524546702a5e00d4d403d440bad5eaf150c828fc82222eabc93323121130fe43e318639c888e3b709639a690440000203407a000248150680d0000165a40c57fb19034c2c0581d5701148a84b064bb01aac0, 0x94454191f5034c2c54ac03906f2bfa0a1ea39575b0c6443444844c35476a78155318724d09f404400005831034c2d8caff02cb480eab80641142581c04a088578635807180e80002cb4818aff6320698580b03aae02281c, 0xafe8298faeb06ac316b14106a0015c045038094548d15e05fc5383a054cbd0e17c8da17a2c26b2a00d5240350011391203500095a264700540a8000042ca0a8000165a4ae02281c04ac642593a0160c57f81d640b7c96287, 0x2c18aff03ac800b2df258a1c251f5034c2d8cad25700c82284b22a0881ab1556818c95ade5ac0302197c1651b47a9060bd1be80d411e07bd0400c000c7d759810c60001100b03ac800b2df2580c40d30b632bfd691bc, 0x440d01100028a8581a00028a850110013bc3d97f190b913b82b018000021ba01600018aff02cb498c81a61602c0eb205be4b14384a01813c0f96d1482b87faed5c2348d1a190546f2bfa0a07401962896618abc08806, 0x1500605d9095bebf958abe05e345860180001501f018030000023be03e0000b2d200c02cd18aea1804418aff2026f550a846160ad721b42fe0698a5090ce07505128584c70848ce560044003255823880e8000028de8381a, 0x1640a9509180fc2aa7387822a1f4150000220596900601668c570315fe0ad721b42feb558a31a044b7c9f95e66aac45a82a000d00658220000180b2d20160c57f8193462ba8600c0ce04427b0b62ac9170b2103e0ad438a3, 0x17638c672fe022000088165a4018059a315c0c57f82b5c85fd8d0225bec7095ade5623281100002cb480300b3462b8278315fe0a871109618455611be064a854206d4d40a8001180fe1e01900002cb480300b3462b827831, 0xc0596903150e2d8069cf09e28e1790137aa840880002cb4818aff00c02cd181915c13e8600c0ce06008ac103a3888482b22aa1c518321506c403000062bfc030165a402c0c9a315d4300601105407c112871466d1720a8, 0x64b040e81800005969006062a1c5b00d39e13c51c2f01604590817a2e45561032014074590200001381f02003a0000119d0260280500002cb480303150e2d8069cf09e28e1780b022c848c017a2e424718b20f01f80c000, 0x2e034e784f1470bc05d17022c840c2a103e080051091c6088592b164616495a860220015093d17608800115584afc0505f0140000bd17582c887102000005969006062a1c5b00d39e13c51c2f01604590817a2e0608a820, 0x6a0000b2d200c20d8c80b3462b82782b56eba45032366abcc2c98221cc741a80002cb4803011106c64059a315c13c158315382d82d9151c6cd44010e56e0c8004ef0f64340c02a0006d0bfad1030000030165a40c5438b6, 0x1964a19aab01cc0d40001802cb4803011106c640581706ac845920a2127281900002cb4803011106c64059a315c13c15831064c501a818164adc710a00f0060000165a401841b1901668c5702b062c500c2b706a28105323, 0x5a2a718f3355e66d18a02f5d4044000540920ec1780002cb4803011106c64059a315c13c18818064a705b05b22a4241ab155c232dccadf66a0bc732b0030000030111060c41929c0b6454848b6030c640b2d22026f57e284, 0x322ba77d0c16c0a94382b00c0000b2d2022114033195709342780d39e0600000602cb480e02509e0458cc2f10628c088000220596900b0ce0440000602cb4818811106c640582b3460645704fa180a80c2c12124542d882, 0x206284150000081b808ad15392d4e79b456e05d8c314a2e680c0115140bcd918162028289eac12120600031d5d2b00d4109198af80b000056044d18ae340c5004a9c02200002126372b440880006205969006022060059a3, 0x62000020180dc04568a9c96a73cda2b72185758c52c340600dd43a3880e88782a22a28179b0e0621118eae927a330d410957c060001010620c4002d12ba4549e909176a11820cb198c5d58a0a052c79538310015706484c, 0xdc0458c29c5a224a5a9cf368adc0c52822a281988310644f4a532f0c4148668b2030000022d15392d4e79b4196c105da8661c0c8b51bd5700c80016a0646e8debbe06400172d7228a4b0678ce6400c80006e088c749e8cb, 0xea1d843cb51da4e2b155b15a1625f83a3880eca5044058b70af2b05ae394ddb2607600000840076000021e6034026844b522a73cb4ab717c28187035000010188b856e5bcb48ff0620000201c22a0945f16956e0c400004, 0x300000206e022c600c03150c7998714206b4b2b00c9170adcb48750b01da5f88796a4e076d6207556ce20ad0761016314a0880b2c3adc0580000081507c270200000081b808b180300c5431e661c5081ad2cac02e15b969, 0x50e6d1720e60a65aa17af3374c51138162026f5508350000100c01c04a28c8a82c50e6d1720e661cbf8b510e85ebccdd0160644049e832000010f30312d2c39720e60580000206e022c600c1e6062c381601c1400955b969, 0x1fec918d1ba06a5b95130d0fc0c8001575e41f81a8001cc2d81d8921914a0190000300708a8251460b14395d0a66d1720e60640d41114a07610113b31058000511630800018203b63a0ec0010164e6f01d800008070128a3, 0x1fe0ec1b96c50c0c8000040a66d0492e452d4a0732273000c1798340680000c2870580c94303b0a66d0492e4a5039913980060108190000081d47f87623421c86cb50760000214a0584200c287064bfe762e4190ae0da101, 0x30a1c192b71461d42c0ff0761da5fa864e021e5aa9c16c618a91ba068405922c306a424b728161a1f819000542a005d8340000614390c2ba0b01927007614c0b892a2f4a1139a03880e88782a0640000c2870580c950834, 0x50c52811035000010160183cc6e4d18ae1465a45c11517ca19870e606489cd01800684f54b1091c6cc8662be302ccca0add5625741a0002944043eac006800004d32064000020180580c8188b850c28d3883b0580000202c, 0x58000370110220000c02c068a1c931a315c0d4d004a0300000c02c068a1c931a315c28c0ca27300a717fcef22a398432f350c0882110108a128000bb2d8ad02280050e498d18ae36943051b140f6a708a8ce638cf49631a, 0x20541f0b125e12c00004032a727786c60a0cc5d2f25822042cb23094001682fe2841140020903289d4e4ef056a1c0c02c1500d15093d52c79c5e16c544c3579881058000210aa3cea881a00044ebfc730225e610880845, 0x6015a0950e28e861b4058c503da9c19e2a057b1c67a4b18d2d029408816000056a1cda20903228c0c227300a717fcef058114250422022a9602a21642e8160000080654e4ef50e6d15093d52c1295104b066128000a2, 0x300c8d01e61461498706852c2e09ea272bab6096142584424718b2664204a9b330b0000020b83722f8dfac20a40000881850e498d18ae0586d0d004b058001438a324d4318a07b53833c540af638cf49631a5a05281104b, 0x56e2e01194a27aa59458cc30645d5f82c000b718e929046000020180220b0f31b906468d138ae2d228cd01800a4c38342960b0a2d1188161abc8198235ba038c0ad0520044000020261500700e000010161b93462b8b4811, 0x34089d5b95d030208a10e6094ac82110177c1280015d61cb60a10580000e43722750e0258a039000010d18ae0220618c2d13cc5a5872b71043985c2c2058b416c0d31e90bc19adc63a4a81c8002940e49e8cc066000022d1, 0x30089c0ccef3685757481622eac80b000072c757482604c000de20a608c7914039000010d18ae0220e4299b4628b911398008a160f304a5e6c8c183044500998f2e94140c000004072044d18ae368b902c1e608a14d8a180, 0xdc058000303462b80c811030574299b49dec51722b744e058411421cc0d1612b25424f4de0cc63a058001a315c04429b1430089c0ccef3680c00c2f364609839b04084a849ea84524059052c163c3280b0003462b829b14, 0x2c0d0c01a044e0c00896956e2f85c2e40301098eac009433046042000010d18ae02c0d0c02270225a55b8b863aba590ac01986a1792be1c4128002c20ae6f10513d508b059112a252f7d590420000258a03400005943ad1, 0xa58680210b62708e076d6207556d2b52d8da2b6329060bc2242d8573787e831a847e65506d42602c00009aae0c6000021a315c0d0c02272d2adc5f0b863aba56014a198afd5929b094a102d8000922881204a000010d18ae, 0x103506a0002891786a000012b20680000105c067000010748660000180b01116c0c02105b0120e9139c40c6000020ed0b60000256008400143ad10dc0c000004022060d18ae060058f35602d2b915b8b817cb081a227, 0x62e0904000014412412024000608122dc0480014b2e92021f80000602c1943308c0ce050fc00b0220604130e17cac83693d0e4bc95f2ea03b5087f078536b854204a0fa000fe20a7801e00016e232b5c3900000c1108086d, 0xd81540003e0a83144500000c045752f20301f94b859102c5deb06c63a9ec4300000c0583281144e7101d06a874198338140302303e87e350af94b8aa27a424402ea0b22000000602c2007d8800000180c2f252e2a840a96, 0x2a5984700009c9104680000c19c0b00b0ca0440c0820dac397993d17c1c8b71a8198c356bae95b85509f12893cb9d8f0b20d8228000060ce058fc00b022061750861041b58713d17c3e86631d4f61e0fe20a1143f82a8b2, 0x2e4228002587d82000000608405aae0683a0234b3a462424d8470900def983780000c058328660281080581144f4b21d1c40755703406a1001544507e350bcc4f1d011a59d2312126c2384806f7cc154000a223c24000049, 0x3f6230000060aa05832866028108319f80160440c07e3506657988c1cc27867ab60de0e92b1ed1002286109f7e687597b1d49c1fd0530d62c859e288e2182300000663a6a15b02c5b0b70de116446aac8daa311c00024854, 0xba1740032f63b4bd1f20a8da17a2c26b492490fd89000020840a9711c0000305502c1943306702818cfc00b0220604606e1041b5872f36624f45f0722dc6a0c22b261aba58f0cc414cbd3dd2f47c1aa3685e8b09ad24924, 0x5f84f55f0e210c0012d0d7136000030115d4bc80b1f80161940c30e5e6cc44987e52e5b0c10aa5f8a104813d1c44f867ab112c0000333102c0e8f6a563f00440c06e7e41b44821d304fcc4505d1be201bc8ab12600009854, 0x1383742c80e87cb744e86114a4846e0a754a3a055936152e9c3080002a0f8598a9000124270a714e001360a714e00004113272fa4538008d04cc5280033a5344e8008d11891b09c000019790110301f94b8862d8608550cf, 0x494184000060c6058fc00b0ca0440c04202819833855118bc97508e61cbcd9889617d570f60680d41bc6e89b10c1b9f906d27a1845901d440cbd0e8cc4501f5592dd8da578a785e41c7a94208984e70ac41146c415400006, 0x27a1ad978621c41b0590710000181810fab8160860cc450c15659210d62d0388a11361ac000060220c0da2b702c02c2c065030398411425641f8678662944058e866000018181b456e33d5086107a3315b31d37819800001, 0x21e044da2b702c02c2c10c0c67e03286e0da1c41543a27a0998b8734146f9423045d2c156b9174e8098000060220c0da2b721e4301505803009835b040c4c745d86c3f82c83e8260015087f3c00fa0000309202206294331, 0x301f8d416c52ea845502f000018088550606d15b816016160318655e60983916e350c356bae90fc4043707160b4b21d02f0e6a11822a704c000032f30aa0c0da016016160088185e4ba81307e52e5b0552a104c00003030, 0xf01540000604c69c088160160c02c1800c61999886e0aaba8495280da4f55b8650c4cc0358930d60000303f2dcc142a80000c18c490160160442a8300b06d15b8665e60981d02f0dc7129433112c610b730504c00003011, 0xe444388008b312d1e06d000c741c86b000018131800c6199988160160c02c1a70221b82aae3072ba58e9830aa00003063124098c05280221b49e86e0cccc40b00b060160d38843f00602aaea0d61b1140b263b508848fe, 0x5d4cc11f35605e000032b2060430592a252e3456599c59c1b54e8f20e4370ad4734ce284388730ee1b40003e2001dc0045c76a1cc002a53242a4390002f41dc028ec3241b43895a0e41b40045c8001c8000490e21c40026c, 0x7c35043000026138380700011b222873001574e586d00116d0a06600001a291a702c7e008a563da634400550000183189204c6029401134eade2901610802c328180601982c3310aa1f8179835c6cbc358cf0801b42c80e, 0x782286109f11ef155194f3ceb5c1e00000cadc5f0cf0dc0e8351ec1ee97c21092a500f040465090949be1b8274840e2a8b27aa915d03c00004cce8480900000303a0d01083306d81e0f03217618e1cc380866a20f00004e, 0x13c7ad98b0e17c0f03206c4502c997b1d5b84049ed421fc1e17503f5c6a741486673e2989192124a29c1300009244033000660b746e8a5242494538640000180b1f80161940886e4341f81e03c000018c1ab719e1085f2b2, 0x5ea841e0812aea88b5829000c357916b0780000314a2021fd8a82f0000181301806e1588082900001808826630b9037014368a1c1300000c058fc00b0ca0440c063124098421a78a46015bd2805e1082a83aab81a03506f, 0xc09837083056c601580000c098a5118202c541480000c060088160160983a87610e03431b189d81b913809052c397982f1540dd5096c04c000abaa22dc0bc0000604c1d43b08701a04431b1844e024374ec02c02c0c029, 0x148348571a3412434130e1060574550125b0bf88d42419cb8d40059212b101680000ca841b8750ec21c06a9c148348130e149a2b8d1a09060574f396c618b5d71abfa000499226e05a048000040240480001507c04809000, 0xfcb609605100001950b042940f0000061460c0da22719e12d5f85315ecc41780004c1d4520ae0ec348d1887412035268e121aa7016aa205ebf8f38126164601680000d090670eb50246084a8005e000030750ec21c06a9c, 0x8aaf88b80e4dcc145d0560000194e01705a28c132ff1ce0c0da051154a595095d5c6afc2c8555aec14360451760893751722c825750560006d0ae8d13ceba96c12c0aa0000303005a6d0ae826544a5c28ae305e0f0689e7, 0x9a1f94b0b641246080b2108a000032a12944617e02f0000181802d36828c288aa542a582b22719e0bc0d04b07a6a029ae408aafa8418201c4f597b301c40b4000060600b4da051154a59508a32ba0997f8e70ac0f4d42d8, 0xa20000303044e1341ab310a6134000061460c0da02d2ba098d403d5b0bf88b98209abfd4e0e702e2495f0514dc46080a2007a00003109a84456945174127e21d2ea63a3f83c0510000185183036889c870355c813400026, 0x53824990d284127101d10f054190002e34ed5fec38cb4dc18c000061ec0981783021857414b15358cf5055875b0bfd4e26e25839c0bb2f2134b0289c4075570878a11681dc639213243182b3cb0ac000511510ac0028bac1, 0x4d25c4bb425792318330002185745097016819090c2518c1900044e20a190000060605741113d5b032c9631d0c60000310c2bb45e942093880e88782a05400171a7604c0bc148560c61901113d5fc32c2b00000c0c08615d, 0x2ba0a41682a024290572d81a468c1da090240000302605e0b41815d0526d05184507a9d9718f609abfd4e0e702e2482b23f0540889ead85fc32c8492c0c6af8311fa33209c3312514e0a8001fa2180983226740c83639be9, 0x2ba0ed11a8b2024619083b00005e8b8aa0b24f43a2c16443899083b0000a415b1841268c570a30ce4f40a2960a54cc1311550c1706590957cb04d42e30544b034a8b05a00000a7c054000030260241b841aff02400003030, 0xc0481582d44e0241903d5c80b400237144006b983d0000180902b04cc6104832a6668c570a30281481683d2ba1a96c03a258c8e2604605a0000302b052a598c20904ca2d1180e666b749f15e664b60c103b5c60f400135, 0x5b81c8150dc63c19813831000cc41493d08cb8d5f8d32122c82300000c0ac1485f350608072be65ecc0710460000181481205609816a4d01a73c5186727a0514b0e744e00d9884021cafc2f9a83040395f32f66038822800, 0x5fca195f0cb350b8c23209258b054582a0d2118000060560a58e8230e8828350510747102300008a0a40902b04c0b52680d39e28c3393d028a58738420060c998846062455430f619642597b1d57cac51f999350458a7ae3, 0x57c42428b1d1a6ba8fd1ca8741f4fe04d0000a40902b04c0b52680d39e28c3393d1ce0514b01708a0c42304d350af884a090a42a19183b048b60288000524f571abf2122c8698594121442680005219c9e82b04c4545f109, 0x18132273001d45707634621d0480d6309340b8000560a41301205a9340b80d39e28c0a0e752c1141884609b4cd7f31717c0a15f8120000180902605a9340b82b01a73c518e70520514b0450621183393d09a17cd4182, 0xab8318581211685c5d50460000f40d50808aa5c592a608a000032e301c165982ea6ac1140000602e0ac1324d0133b17fa0930c68c258ae0620000302605a93406b3139e6001680000c0ae76533412bfcd1a2730c2b82582d, 0x354209eb144120f54b00d39e210c1b2f04c8fc2293b06c45d672b308c4302300000c0980903102e0ac1483d52c60d97a3f01a73e29314412212b91f80354209e82d2760d82f8282d8039984641c50f95889713adaa330a7, 0x4e05b16d2a1ad01140000132d3f0188000560a41ba9634e0b4000060240a40b93b06c0681582605a0c406d086280f4e793d412a5ab9084306cbd1f8450be6a01400e5d4cc0235301f6c74200280000181581202e0b418829, 0x4eebf81401202e0987b0ce068bfd4e0351cec5197b1d0c47e11f8270cc494538270000ad3b8f62180a40b93b06c098210090640d0350461340e8392563da6349107109afb41a0001441f026800002289890460000ac14a86, 0x64bf811840046000030120500b4188ff34eb8d3b19a3060a40b93b06c068960536634202013d63a09c1a03904e000030280240a40b93b06c0c40d02b3066682291759cacd3716c2349dc13915a10908868350620000302b, 0x5b0b409e86919605c0002b146048730292ba6d16c2e417c824112ff033430060170000181582902405c0d02805a0c47fa7614608d432da17c0881ad080a6048000060240b418ae30509d87f98305205c9d83605609c182da, 0xac519b4284b910492c033431614ef01819d4e00c000018158a30520980b81e060575590e70c222c0b80002e9c0158a304c0500f2d856414ab901e0000ac14a9604c1940f03b03c0000302b1460a413017060b6945867, 0x664ac55f14103cccc0f0000a81241c01e000018158a30183981483051619c0a13f2bc4f54b2e42120c9139805bacc8c08cc57c03c0000605628c148260180c1458670284fcaf11552ca302500f56c16494b165c4c54c080c, 0x120c08610f01ea007ba5f8db3b01b812036425922c457d400ba00f0015702610314203c000060240ac51817018398079b45c80797fa2706a12c0600000c0ac5180c1cc03cda2e4052a58ae8260ce0c89ea2730038c8488b, 0x240000300c01668c5750c0320427787b53889c0780000c098060751482b83b0d234621c32a0901a934868e19d8c611380906003d5fab2234030000060560a4060a41a42b8d186504c1d43b08701a38504a4d8840e98c227, 0xc028d01801070bc5180b000018130290560300800b0600bcd195d37a2b80f84f14603c9e812628c85138205fe0280b822212c8c592b10b24ad4300a0001381f02102e0000300c0200c0059a315c6d01585353889c1a84b, 0x85f148278e61eccc4848cb58a08997b1d3f28fd0500713a7f053c6d0c80211620d34cfd00780089a624040000150f8bd18e01f1cd349023f6754038070006740380700001c041ff00e0023524301e0000314a230cbc06000, 0x39ebfc181b4016c50932b785e13c49528034576b900c52c03cc1ac622ac74310124140382aaa201c0000081202400198d0865e9f471ab2252a2c961425c804800006014034e7830368bfc0580c52c24a9413d62849ab92b7, 0x5ca04574b1d30603c0000a00c034e7892060bfcda00b6294a0932b785e13c0708314016193b310d60e4c1ae901c0000500601a73d7f83036802d8a12656f0bc2783c01c0602c1e761aa89828810d8cc4070000140181e00d, 0x14018069cf01c05008ab75cb0ac0b8e6030208078923414a02ba0a1a64f5930b20660759781b0000280300d39e0380a00f124682942e51e80455b818020c3993b3117c34c590573788289ea8464c4a5efab202e00005006, 0x4ac0515b8e6030208491a0a51148212c656c074550951024f59330d1987e4dda90100b60bb848236e2c0e800014018069cf01c05008ab75cb0ac0b8e6030208d001b56c0744086c66006c000061254a01985f65e1fc0e800, 0x24c79752c507e426a12a65651b41605e0d51613590434822009000014018069cf01c05049018022b94d042b56e3d29400f02e3980d81d55215d052b227ac986624e65e03c0000a00cb94069cf1e804008c2b13c1bc1d18d, 0xb4b915b93d57020d4b18365ec751f81258c3987b0be212cc571ad858aac4d40243f253c3509000e1c8fe0711291b42f008458244018000140180703201e034e7b140b4ae00a00c5c820d4b18363b1484952827a00c0d20a, 0x80ac993b0e62810c95ad7024000030030dc89c1eb1401a73c0703509603c000043720380000a00c034e780f00660005ab819201c9e91805c00c00006198391990070000180500f01a73c0701408404049314a5000c1900c, 0x180500d39e00c370a319eae22922707ac509d14a018cbc0c0110fe2a993b3152e7450d2e93500499323e6ad1b48346f4ac635be05d0906604c07a01800005006006034e786e14633d5c0f409e89c06018294cbc3fb31, 0x2a00131c3802e0000300a00689d8a07a13224a9400c27a034e786e14633d5c03d52c60d97ac51c4c99711a854d1b51600847f50884c520a0235b5bf400a2154e8050002880a0140011ac8f814000010090120011acd7812, 0x14633d5c03d52c60d97ac51c4c99711a854d1b5160080bc8fe293140240504c80502e0548901a6c600a0101b03afd0bc00500004c2703e68a0740003e0a83000d80000406c010004c41800d8000266742381a0006740a9a9, 0x7ac516290922a0140400e0960140000601400c069cf0dc28c67ab812489e9400c27a0f54b18365eb14712e2350a9a369068de6352b3264580211fc527c42000a808000674f40150000280309200689e9400c27a034e786e, 0x3de05c0000600a00c3722707a0314b092a504f4849150b2a5c2faa602a0000500600a24801a27a500309e80d39e1b8518cf5703d027b14164ac4150592c4a848aad81760200000a00c24801a27a500309e80d39e1b8518cf, 0x5191be80942a82cc50d2130040080000a00c00c069cf0dc28c67ab88da41a3798d4ac89c1e80c52c60e293140240503d0982ee368243c66f80080100000c02807805006034e786e14633d5c46d20c17a37d014ac636a0998, 0x36e01c1713d006000068020040000500639e00c372271460f46780f5c8009630e619ccc4010000140180186e44e0f407ae400a034e78a319eae006296306cbc4952827a3d2be8082123880a915564cc2368170b24ac8305e, 0xce9c40615d0100000200c018000008131441e406000004018048305382d8c34ec4ee4986731c0100000500200cae1728e116a9340e02514633d990072944f4028000140080306e5380258c01101c68c0c8ae3014315c0d6, 0x630044071a30322b8c050c570358db80705c4f4008000140080300149a8000c00800001400801000028042c600200400006004004840cf038a7012809300004000a20028dcd29070020000100601089cc029c1482b8691a3, 0x21112f001000028010060021b94e01000601c2105b07495a32a5211295c5b009a5958aad8ad49a0604130e5ca05808a380160dcc1d0363a0100080000802002000026104040000084e003800014008030010dca7004808, 0xc0c00480000e0140200100c0d404000004019138070000140129c0040000100400c00c0480e30068c57005000010030039d801000001004018018b60609c4048e030007012804000004028030000180100a0069340c011, 0x200480400a01c0080200c12c0080000401801986004000048ae012000049a30120000480424c02400005]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 3136 123 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
