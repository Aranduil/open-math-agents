import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1755936) = true := by decide
private def ptags_0 : List Nat := [0x6604b0003904b0003504b0001d04b, 0x6e34b0001e14b0006c04b0005a04b, 0x5c0630003c0630001d0630006e64b, 0xc01728b1001718b0003c1630006c063, 0x1c03928b1c01728b0c02d28b0c01b28b, 0x5da7101802d38b1801738b1002b38b, 0x5a4710005e27100049e7100049c710, 0x5aa71000568710005e671000566710, 0x5d881000496810005d4810005ec710, 0x5a4810005e2810004a08100049e810, 0x568810005e68100056681000526810, 0x51691000514910005ec810005aa810, 0x526910005a4910005e29100051a910, 0x5aa91000568910005e691000566910, 0x5e6a1000526a10005a4a10005ec910, 0x5e6b1000526b10005a4b10005eca10, 0x5a4c10005dcc10005dac10005ecb10, 0x5a4d100049ed10005e6c1000526c10, 0x5a4e10005ecd10005e6d1000526d10, 0x5a4f10004a0f10005e6e1000526e10, 0x527010005a5010005e6f1000526f10, 0x454618005ed510005eb31000569310, 0x4606180045e6180045a61800456618, 0x56661800526618005a4618005e2618, 0x5ea618005aa61800568618005e6618, 0x5168180051481800454818005ec618, 0x4608180049e8180045e8180045a818, 0x5e681800526818005a4818005e2818, 0x51491800454918005ec81800568818, 0x45a918004589180051691800456918, 0x5e2918004609180045e9180045c918, 0x5e69180056691800526918005a4918, 0x5ec918005ea918005aa91800568918, 0x526b18005a4b1800526a1800456a18, 0x49cc180045cc18004dac180045ac18, 0x568c1800526c18005a4c180051cc18, 0x55ed180051ed18004ded180045ed18, 0x460e1800568d1800526d18005a4d18, 0x4a0f1800460f1800526e18005a4e18, 0x5a501800566f1800526f18005a4f18, 0x5eb31800569318005ab01800527018, 0x458520004d652000454520005ed518, 0x45c5200059a5200051a52000498520, 0x5a4520005e2520004605200045e520, 0x568520005e65200056652000526520, 0x45672000454720005ec520005aa520, 0x45c7200045a7200045872000516720, 0x5a4720005e27200049e7200045e720, 0x5ec72000568720005e672000526720, 0x458920005169200051492000454920, 0x45c9200059a9200059892000518920, 0x5a4920005e2920004609200045e920, 0x568920005e69200056692000526920, 0x456a20005ec920005ea920005aa920, 0x526b20005a4b2000526a20005a4a20, 0x5a4c200051cc200049cc200045ac20, 0x45ed20005aac2000568c2000526c20, 0x526d20005a4d200055ed20004ded20, 0x5a4e20005e2e2000460e2000568d20, 0x526f2000460f2000568e2000526e20, 0x527020005a5020005aaf2000568f20, 0x5eb32000569320005ab02000569020, 0x4986280049462800454628005ed520, 0x5a4628005e2628004606280045e628, 0x568628005e66280056662800526628, 0x454828005ec628005ea628005aa628, 0x4a0828004608280045e8280049a828, 0x56682800526828005a4828005e2828, 0x5ec828005aa82800568828005e6828, 0x526b28005a4b2800526a28005a4a28, 0x4ded2800526c28005a4c280049ac28, 0x526e28005a4e2800526d280055ed28, 0x566f2800526f28005a4f2800460f28, 0x569328005ab02800527028005a5028, 0x49c7300049a730005ed528005eb328, 0x526730005a4730005e27300049e730, 0x5aa73000568730005e673000566730, 0x5e2b30005e2a30005ec730005ea730, 0x460f30005e2e30005e2d30005a4c30, 0x5e2a38005ed530005eb33000569330, 0x5e2b38005eca38005e6a3800526a38, 0x5dac38005ecb38005e6b3800526b38, 0x5ecc38005e6c3800526c38005a4c38, 0x526d38005a4d38005e2d380049ed38, 0x4e0e38004a0e38005ead38005e6d38, 0x5ece38005e6e3800526e38005e2e38, 0x5a4f38005e2f38004e0f38004a0f38, 0x5a5038005e3038005e6f3800526f38, 0x5ed538005eb33800569338005e7038, 0x5e2b40005e6a4000526a40005e2a40, 0x5e2c40005dac40005e6b4000526b40, 0x5e2d400049ed40005e6c4000526c40, 0x5e2e40005ead40005e6d4000526d40, 0x5eae4000568e40005e6e4000526e40, 0x5e6f4000526f40005e2f4000460f40, 0x527040005e3040005eaf4000568f40, 0x516a48005ed540005eb34000569040, 0x45ed4800568c480051cc480051ac48, 0x460f4800460e4800568d480051ed48, 0x5eb34800569348005ab048005aaf48, 0x526b50005a4b50005e2b50005ed548, 0x5aab5000568b50005e6b5000566b50, 0x5eb35000569350005ecb50005eab50, 0x5ed558005eb35800569358005ed550, 0x566d6000526d60005a4d60005e2d60, 0x5ecd60005aad6000568d60005e6d60, 0x566e6000526e60005a4e60005e2e60, 0x5eae60005aae6000568e60005e6e60, 0x5ed560005eb36000569360005ece60, 0x566f6800526f68005a4f68005e2f68, 0x5eaf68005aaf6800568f68005e6f68, 0x5ed568005eb36800569368005ecf68, 0x56707000527070005a5070005e3070, 0x5eb070005ab07000569070005e7070, 0x5ed570005eb37000569370005ed070, 0x56707800527078005a5078005e3078, 0x5ed078005ab07800569078005e7078, 0x569380005ed578005eb37800569378, 0x990620108906201005ed580005eb380, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010994620108946201, 0xac462010a44620109c462010b946201, 0xa98820109988201089882010b446201, 0xac4820109c482010b9882010b188201, 0xac4a2010a44a20109c4a2010bd08201, 0xa44c20109c4c2010bd0a2010b44a201, 0x9ca22010bd0c2010b44c2010ac4c201, 0xb5222010b4e22010aca22010a4a2201, 0xbd083010b4c83010bc8830109c88301, 0xb1ca3010a9ca3010a1ca301099ca301, 0x9c4e3010bd0a30109c8a3010b9ca301, 0xbc8e30109c8e3010b44e3010ac4e301, 0x9ca23010bd0e3010b50e3010b4ce301, 0xb5223010b4e23010aca23010a4a2301, 0xaa0c4010a20c40109a0c4010bd24301, 0xbc8c40109c8c4010ba0c4010b20c401, 0xbc9040109c904010bd0c4010b4cc401, 0xbd244010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbc925010b4525010b50e5010b4ce501, 0xa4a250109ca25010bd125010b512501, 0xbd245010b5225010b4e25010aca2501, 0xb2506010aa5060109a5060109250601, 0xac9060109c906010b4506010ba50601, 0xbd106010b5106010b4d06010bc90601, 0xb4d26010bc926010ac926010b452601, 0xa4a260109ca26010bd126010b512601, 0xbd246010b5226010b4e26010aca2601, 0xba507010b2507010aa5070109a50701, 0xb4d07010bc907010ac9070109c90701, 0xac5270109c527010bd107010b510701, 0xb5127010b4d27010bc927010ac92701, 0xb5227010b4e27010aca270109ca2701, 0xb4d28010ac9280109c928010bd24701, 0xaca280109ca28010bd128010b512801, 0x9ca29010bd248010b5228010b4e2801, 0xb5229010b4e29010aca29010a4a2901, 0x82ca31107b08311082c83110bd24901, 0x7b8a3110834a3110734a3110830a311, 0xabd43110ab9431109b543110ab14311, 0x9b563110ab1631109b163110ac14311, 0xac163110abd63110ab963110ab56311, 0xab14411072cc41106acc4110b3dc311, 0x9b564110ab164110abd44110ab94411, 0x9c1a41109b9a41109c184110abd6411, 0xab545110ab145110831451109bdc411, 0x83165110ac145110abd45110ab94511, 0xabd65110ab965110ab565110ab16511, 0xab946110ab1461109c1a5110ac16511, 0xb39a6110a39a6110ab9661107356611, 0xbbd4419083544190831441907b14419, 0x835641907356419083164190bc14419, 0xbc184190bbd84190bbd64190bb96419, 0x7b8e5190734e5190830e5190bbdc419, 0xab547190ab147190bc145190bbd4519, 0xab167190ac147190abd47190ab94719, 0xac167190abd67190ab967190ab56719, 0x7b106210829062106a9062109c1a719, 0x9b9a62107b966210bc146210bbd4621, 0xab948210ab548210ab1482109bdc621, 0xab168210ac148210bbd48210abd4821, 0xac168210abd68210ab968210ab56821, 0x7b1272909bdc8210b4da82109b9a821, 0xb4187290abd67290abd472908312729, 0x6ad283106a928310bc149290bbd4929, 0x9b9a9310bc149310bbd49310b3d8831, 0x7b1483907ad283907a9283906a92839, 0x7b94839083548390735483908314839, 0x7356839083168390b3d48390ab94839, 0xb4168390b3d68390b39683908356839, 0xb4da8390b39a8390b4188390b3d8839, 0xabd49390ab5493909b549390ab14939, 0xab5693909b569390ab1693909b16939, 0xab169410ab1494109c1a9390ab96939, 0x9bdc94109c1a94109b9a9410ab56941, 0x5a902000529020004a9020003a902, 0x431020003b1020006a90200062902, 0x631020005b102000531020004b102, 0x5b902000539020004b9020006b102, 0x3a1820006d1020006490200063902, 0x5a182000521820004a18200042182, 0x4b182000431820006a18200062182, 0x6b182000631820005b18200053182, 0x5c182000541820005b9820004b982, 0x62a020005aa0200052a020004aa02, 0x6c2020005c2020004c2020006aa02, 0x64a820006c2820006d20200065202, 0x64b020006c302000543020006d282, 0x5c382000543820004c3820006d302, 0x4a90a0006d4020006538200064b82, 0x6a90a0006290a0005a90a0005290a, 0x5b10a0005310a0004b10a0003b10a, 0x4c10a0004b90a0006b10a0006310a, 0x4218a0006d10a0006490a0005c10a, 0x6218a0005a18a0005218a0004a18a, 0x5b18a0005318a0004b18a0006a18a, 0x5c18a0005418a0006b18a0006318a, 0x4aa0a0006d18a0006518a0006498a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x6520a00064a0a0006c20a0005c20a, 0x64a8a0006c28a0005c28a0006d20a, 0x6d30a00064b0a0006d28a0006528a, 0x5429200063a920005ba920004ba92, 0x6d292000652920006c2920005c292, 0x63b120005bb1200053b120004bb12, 0x6531200064b120006c31200054312, 0x5c392000543920004c3920006d312, 0x4ba1a0006d4120006539200064b92, 0x5421a0004c21a00063a1a0005ba1a, 0x6d21a0006521a00064a1a0006c21a, 0x63b1a0005bb1a00053b1a0004bb1a, 0x6c31a0005c31a0005431a0004c31a, 0x4c39a0006d31a0006531a00064b1a, 0x6539a00064b9a0005c39a0005439a, 0x542a20004c2a20004baa20006d41a, 0x652a200064aa20006c2a20005c2a2, 0x653a200064ba20004c3a20006d2a2, 0x64baa0005c3aa0004c3aa0006d422, 0x653b200064bb20006d42a000653aa, 0x240000000c000000040006d432, 0x54000000440000003c00000034, 0x740000006c000000640000005c, 0xa4000000940000008c00000084, 0xf4000000e4000000cc000000bc, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1dc000001c4000001ac000001a4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5fc000005ec000005dc000005d4, 0x6740000062c0000061c00000604, 0x9a400000994000007740000067c, 0x9e4000009dc000009cc000009b4, 0xa2c00000a1c00000a0c000009fc, 0xa7400000a6c00000a5c00000a44, 0xac400000abc00000ab400000a84, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xf0400000ef400000dec00000de4, 0xf6400000f4c00000f3400000f1c, 0xfbc00000fac00000f9c00000f7c, 0x10140000100400000ffc00000ff4, 0x103c0000102c000010240000101c, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x110c00001104000010b4000010a4, 0x11340000112c0000112400001114, 0x116c00001164000011540000113c, 0x11940000118c0000118400001174, 0x1324000011c4000011b40000119c, 0x13740000135c000013440000132c, 0x143c000013b4000013ac0000138c, 0x1494000014840000146c00001454, 0x1564000015540000154c00001544, 0x15a400001594000015840000157c, 0x15c4000015bc000015b4000015ac, 0x1604000015f4000015e4000015dc, 0x179c000017840000176c00001764, 0x17fc000017ec000017cc000017b4, 0x18840000187c0000182400001814, 0x18c4000018ac000018940000188c, 0x19a40000198c00001984000018d4, 0x19d4000019c4000019bc000019b4, 0x19f4000019ec000019e4000019dc, 0x1a1400001a0c00001a04]
private def c_0_0 : List Nat := [0x2508cc0001b7e615e038003fe8002abf3000f44ff3f20007f8fe9fe0007f0fe8553fa001e89db7be001df1db3b6001f00327a2001e8bdf7e4fce0601b04e2fc578cf4580c8001e03dc1741380081901df981b04e0c92a01b, 0x7e28cd2593d3f27f42a8564010300e2362002c10e82d4768701c0354be4c1300d43e22fc6b254458451258007c07ccfc1018180011a2337c093cfc1000aa8d91aa4b000f80fa1f92048d40024b4989349ea340008cd1a235, 0x7c6f91f29fd3fa001f01e177cf85f83f17c6f91f33e97d07f4002337c08d125a4e25f1e08023646e7d4941f43fa1541c0333f08a80ec7947699c998284b2960879f80000b4152588f2000979004571e0002347c0785df3f0, 0x3ca8dd1d9000700dd22a320f8fa4003e03fc785df3e17e0fc5f1be44667e02a8567ca7f5003eb03892df73ef0671e11e22b7cc780f705d0ac001f01e177cfc1f88bf19e951161147cc001f6bec496001f01e177cf85f83f1, 0x7d20000fa590588ec9893d4b093c8790045cfa4003e03f87fc1401c3e48ccfbc0c46a0b5f4bed27a93e3c03307099d338004768701c0378f09812781f26081d2f87f1a4771f68007c07fcf91f746a15e062333c24a494102, 0x7cafb9f78338f08f115be63c07b82e8560008cdf01fc7d67f4fba354989349e9fc000f80f91f746a7f0ff81c4ce94df683346a0001c3e97da0812ebed00030097a1d7da002062337d29491502c2204a12ca5846e4c080243, 0x7c81591a3e53fc7f11b1f503815d158380669191c82804e2fc67a474a88b09f1114847f0003e03c2ef9f0bf07e2f8df23e54662c10e9ed7cc15cf01ee0ba7f0003e03fc785df3e17e0fc5f1be4466158ff9fc46a0702ba4b, 0x7e24b82ea093f80011a1f846a7e0001292548d8950007c0785df3e17e0fc5f1be40ac8d1f29fc7e615c138bf19e9312a22c48e9342b00020e8d8888b3206869268007c07f80e0334a68adf324c000f80f0bbe7c2fc1f8be3, 0x7e0fc5f1be47ca0cd2625304e0b9f70007c0158fa12a3f07f0ff2333fafad25bee3c2ef9f0bf07e2f8df23e57de99c19a4c8f08f013a1e05c92c002337c07d4800b03da99c003e03c2ef9f83f117e33d16235000f80f0bf0, 0x1688150205f47e868870d24d28ec8947a0001b43926d48c00119be03c291d1ca460f8438c89903ca9a015a390007f1f01e177cf85f83f17c6f91f29fe7dc91d1c87c7de7941cbee000070142537de001f01fe038785df3e1, 0x7c6f90fc3e53f892df71ff3ea8cc581ed20a8e4f61df400940ff02b48c8263d01e8f69450c8360688c8940b440a17d1fa1a21c3491323b224414000330fa340efc7b0004a9f01e177cfc1f8a334122fc0f25106c0d119128, 0x4ce15cfa12a3c2fc1f8bbe77ef01e1bc578c1b41720904294c199050560792c105000f80ff9f23eefb4fa1f9204414003e03c2ef9f0bf07e2f8df20563e84a8fc3e53f88d413a1e20a158003e00ac7d0951e177cf85f83f1, 0x41092c003e03c2ef9f83f117e33d2a2460007f5f01e177cf85f83f17c6f91f3bea7d08e4003e03fc8cc2b3ec7d67f51a2673c2ef82b9f920a7e11ea1e07233d22a2f2004140013f27c938fc0007c07f9198567d8facfea34, 0x20afc1f8bbf780f0de2bc67ce1b4f00cf17e978199e549a9391e1037cc8d9f40007c07f9198567d8fad1c9053fa8d1339e148c7b8f01f80f87e52a24b49c93c3093240b0308090346e8c85803743a8ec16be70004009b065, 0x43503080837494158001000bc8212f0007c07f9198567d8facfea344ce785df23920afc1f8bbf780f0de2bc67ce1b4f00cf17e97819a653ca93927a3c2600a1f325546c4452a8007c07f9198567d8facfea344ce785df239, 0x466415f2a343fa400fd2450667f4001057c07f9179f50667f4002704e29c8c7905000f80ff1e177cefde03f07e28cc2b3ec7d67f5e1bc5468f1933905472f9c369e53c04a85f8cf3e8841f42552009791b23704044459a2a, 0x42a00133c09784f110a8000648d1e09ea3f499d0a1e90bc7a80021442a85851a14000efde02670007b50e82e4aa000fa12a48a000f701b466159101003ea8bc2b9f44720011b2372508bc003e03fc785df3e17e0fc5f1be4, 0xdaf980001b4e47fc1581e06c9453900005c0e410a534e40000d9ff05701d382713c8778f18b54e0000191db1482950ba150da9c400407036858368a53d09c0001db4da9ad0a86e4288580040680b02a0440b808856013c6, 0x27a4110d1e34d69ac001ee06476cffa00056f99f390d4da9ad0aa143d21b9358003dc825f381e2c89441b0344949d4311334328493007d7ce000f720903c9441b0344948c8311044088a85887f40af9c000323b6294f4a15, 0x464929359ec7d4591f5983476fb06926043430df42047d4000f623b1aafb00002b03c961f58004a2f9d142041a0fa10d0d24a48a8c19124d2fa8001010be815f40004a2f98f1a2a0fe81458901434f9c000b42087b1f3000, 0x3f10140001b1ee7b202a091fe418fa1060004b810a644c63060280043d012020004444f4311eb3bc78df70b20fc8a51d1633041bd292261ab010001dc3c42c9f7000168355153ed00006cff82b40101d04a7203c9441a275, 0x47443d1c232072921f7c78481024000573d87adf706f4741f86923b2248c81ca5346244d188003d615c9fc063bc78df706f4848e83f0d24a444c8922b4640e6040000367f8388624a4205248330729d6030000ae3dc831ec, 0x8109090ea1b304189291de1aa86c0001b3fc0b9298330729d42b9ec81478df72310fc8991d0d53048ed18800146205f722a814001048210ae06cff21e25c98c0f163264988f5c0540889e041ec46278d150a30e2204691e2, 0x27a06ced9e83bc78d0a8f720843436a09409010ffa000568e81b0344650140002e043011f5c0400006ceda673fc085298330729d42ba280acf060205d1fe86e020004120860482e7d694c2b92e4c658c991eb80a8111893f, 0x1ee2c91405606476cf426778209e02a1e8104fc2ea098124b89a9ff3da9880f0b51808b6028001fe7e4fc4080007787ba280ac0c8f41db4cef0413a153c62ca0290d0da8890492e27e4d50da623da7fc600b503c8b602800, 0x78cf1c36bc9412f2c952107987d1e6bf379cf3de80288168d8800b643a840003e03c2ef9f83f117eefde03c378af1836a092547d1f99fe0acf1de4bcb4208cd1a3cc79af39e7bd07de0e01401c2222cdf4a1a816000ef1e3, 0x16c001f01e177cf85f83f17c6f91083e546a4a8fa3f32287f85b21d49a33d1990048e0cd2982040e8a85fa4c4ca9402b1f20aa0d5342293044c10f8c11f07750e0623ba001f01e177cfc1f88bf0ac7f9dfbc0466f0de2a34, 0x7f4162460580002b3e03fc785df3e17e0fc5f1be4420f951a8cf2547d1f985716c8d91b91116688d0d028206404fda4a06e8a81001f4b09649882c4760b0003e03c2ef9f0bf07e2f8df22107ca8d45b1143ba44459a25, 0x7e67f0fa12a06e0001621e7c0785f83f116609c970394a82cc0002c0ac8911990e43c7f5f01fe3c2ef9dfbc07e0fc5e1bc54687e1e33c72007e5e4a4e0ae0e1e59e00f81852a13241e8140e3e91660011990020e8d0fe037, 0x4840a521862416048822054528a83f8120001b92123c05220921a2a208189058b60007e4fc0b30000b0fea337c07850f03746c8dcfa9283e815c139e04681f12a24b49c93c808370000b10f0564488cdf010e06e8f0599fa, 0x3fe800f6a620560792123a4c660c1b034180949192280fe2c5028640010141ba1e0650205993f27c190ff1db3ca8260492e26a7fd001ed7e90093101e4c6301142244042d8f21e942afd601bf67f0fe5fdbfc7faff9ff90e, 0x77ef01e1bc52280001b82c0acf80f0bf07e2f19e386d792809e591400006cff82b40101cf5270412fa93901e25c94530a63068300b21364648a1f3a497da7b09f06443419000032025016040b327e4f8321e541286c97135, 0xdc163e03c2ef9dfbc07e0fc4139e0786f1436bc62540000d9db80e7fc1586448a4350aa163d21900001b3fe0ad004070c8158fe9143c27f0fa2282541f1392090c800203a2c03c9441a232494f9895000228f80f0bbe, 0xda8543e0007a27ba03a1e0ac7f4f0a393e89151407c0da8bd162550c82d49a82e0427b0ef3eb4dc294ee2112c67760307c00094cb18c140c8492c882454948891dd000f801612a2287849a9350001750f02e0da1c136935, 0xf45f93f30500b53620c000f45ef9357e6851e93d37a8f54f720d7ac7d4102340c28382f24e3f4001e89e6418074fa80014a2910b9ee000f45ef86d42a784003d1166174f40a514885c9a8007a2f7d0f1ee80e1f1389e8, 0x25c0ccfc24e3ee4d81aa534760b4380007a24d60392a420434f09fa0ca1c91e0844584b92724f0c24c8f32050aa404fb2230004d60392a3c27e90626d0e085d07a1000083c32a0f0004d5064072548f11f0ff25c8b04220f, 0xe0fcd2a13649694d0403320e8c0838007e4f44381357e60a13782d42e8603086f4742012a12e3f07dd1d835466001efa670ba84111800228f05080007e4f449ac07254fccf09fa42043511a174301843823a1001f916275, 0x474fcd1e25327e081039f73d63dc60a1c452440fb80080e154151f64382d0fb8007a21f111a170c24d60392a3f48cd0c3f33f07dc2a9f120e2011d02a0de8ed0e0381a89a4838007a2fc911a170c29391a13580e4a8fd233, 0x4780b52422106a3451da5249298099907000f443e13580e4a9119fa3dc1c1f9a174308cc309071fe4b9160804741bd3726f44e968fb83803e7ac1523b4a44fc99a4303e0020392a1828a4589f647007d03a5202c07c003d1, 0xf84d60392a4467e80fa0f0caf49e9bd47aa7b90a0707e63fc973d7458f60423d97b48f1ed8287b88912bbdd7bc071158b020e798308804903fc003d17e68f016c070aa7c4fb10727c8ed0e03516897d0381d20e001e8bf3, 0x700d51d82d4782112a13240afa0819f603e001e887c26b01d1181f0ca3fd270613cc154f8a4f3f01c1f99070702111da540544c928838000f45f93f34780a016a3b4383508381c040958838004be98098107000f7df93d1, 0x8f20a03920c4769bc0ba1a7d04f8fd865000f44f420d3ea184003df03e0b057a2c17e0d51e9e10709c41a8007a27a106bf304058d3183800007c162233f40d4003d10f84d603bf30e088c0f8651fe7e12724f0c27982a9e7, 0x20a0b057a147a47b9e99e87a901df9bd50669cc698803207710b8553ec18432a074a444816a6e478f642f2347aef60168007a2f7df901f0582bcf71e880e0d4679057e60cd398801a67702a9f63ce85cc802003a94d15a05, 0x44607c163f30ba0d4679050669cc699dc0aa7ec579f63207841c22a4a44489402a4b48150d130054001e8bdf03e0d467c0d17f038f7038070000191db4ce8550806d0ba8791e8cf100415398330ba001e8bdf7e407c1a8cf, 0x4e63e4421df040001efbf202e07c1a8cf20a3e0699de4e62946b8333be074003df7a2fc816a2303e0b0f0a1506a33c828af80efcc1985d4e634cee0553ec7ec1502003a94d15a0505040537a1a02e05c003df7a2fca0382d, 0x6607139bef4560da0c2413f6805050151608840a80002e0d40f9ec1f235901a3b14a448f1855000f7c0b82d44607c1a8cf40a4a0879e34349445290106c80cfd8d70689d0150007befc80b82d03e0d46782c148174401de, 0x15e9cd3a0360687d80e00002e0b51181f0587841c0154b4910999623d88147c92840678c52815000f7de8bf203e0d4679050580b50ac0d81c99d0840f821046094138290560b4174467841c02a2c49942a93143443c14a00, 0x3b80541520314a211039de4e69d00e0b41ac0d1292002249bd1302802a001ef82002a074ee01705a88c0f83519e3e46b9ec3bc9cd3a01c1060d81a22a3f64101500003a0d40f9dc02a0706b884406054003df03e0d46782c, 0x4c607c003f27a2f7c82c0d4e80ccf501d4ce856073c2792f11e381d000fc9e88334287a43e81d000780f28af038001e88150580dc9511445101cfa2454127f13924a464f980b8007bef45f901f0580d46782d3c205c0e820, 0x408a46887f4a44d099a3c4940e41000003e15c0d8204088a02b40843c0b886a584dc0ac379113c40800001f0ae3dcf602043c418fc02000006cff02e4a6960198392229d5148d10400002b81b0583e0f80af4122fc61021, 0x1a27752c2292220a00001b0ae82522c0805c4341026d03e2bc159ef040000172090ae06c86a6d4dc608159113c41bd0ca04426080f79eb42a7a10c0600508ed148822608f12805e0400003007f4760a0000571ee304f61de, 0x50878ef86406a0000abd13c101d22c08050878ff82b0548581680080e06d2290d0540002b81b3b62be0421e05c080868214da855299820567a0f30a3408860140823d68ec300280000b82b8f73bc06cff0214a60cc1ca75, 0x2c69602e8007be2fc9721e0aa001e8bdf420f09e20387f2155fb05d7a4f4dea3d57acf1de4838000f7de8a6742afd5083c27e8f11e4bc70ba001fbbf80aa001e33c87940e0003df15e0b41a835000f7de881503901c57c08, 0x420b9f59e60ba28c30a0420c7e4fc05d00007d0f02e0ae8107b9de3d88640d9fe41282c108b14a60cc1ca304ea91c68a5e452078b18c13c484830082484948c106100094d049dc3d628c3020443082cf60821688ed15182, 0x2af441aa097a4f4dea3d50387fcf51e97ac1543682b42c1b4003d17be055e93d37a8f55eb2140384350492e17e8802b8650c81b4001df3da178328000508242b81b3b6f49e9bd47aa1750f0b37ac4b82b8000ae06cf4209, 0xca98d10136106001f90350fe0cc400007be055049e004215d29a6705c8420487f000f45fd3fb0f8001e88157be0700ec0707099d0a3d27a6f51ea8354121b42b82117ef59072340e0178390007a27e52724f27a1c0003df, 0x162f9d2487d7da790f610e27c908588000560a5350b1000f7c0abd1038825394070e0156049ff4000781b23c4a28a531991052591152524dc058580000dc438f2084000f7c0abd140405c1aa090389c93a8803fe1900f1ed, 0x3fe079318c426c7b4588007be055e881703901c41a1e1622cc4180002af45efbf21068791220245005c1aa09039024ff86d03c85530a637f85909b3fd7fcffc420b04ea2c4588007a2f7c0a9ed0380d5049ff03c80203a32, 0x44a34c002093ca9ca039fe4c6990b18c203c7fcf59dc05c4c129a504940cd180d34329790e8f93d8778300c2000770519de1f2894c10d14a434c000813bc78c6a8d47dc898378d10000545882103e98c0f1323d62c4003d1, 0x18434c390007bef440a8170380741a872412fe83e08319e2c51ea4a18434c0b800036084ff81e05676e039640582bc5f8c4464988f69df25e34c6b0f83d8778318d30008950d06e2028650285f1ac0011f93d3d89007c183, 0x4a20d1252324e8340c1a6b3d88edf60d23be8683e9014328142f8d000006cff82b03c94603beb2c8f9d140d044c77d128d74a48a8890d0000208691de1ae000ef864106001efbd102a05c2b0354120740e0cf17e2c51ea4a, 0x3c0ae039643da77c9b23942c0a9190137ce869021010be814098003da8e40d9ff056944edc074ea8c8683e74d68a0f60134a48a8c191244c04c002090367f8828d005c08419a531a0000fe9054129ca0381b3fe8001581e, 0x2e1580e03580e8243901d16686c971ff03c985318c026c7b40b8007a2f7c0a87202e1581aa0903901c0ea1e4e49d51924a1007fc3208303c0ac09a514d698d2c1ec7f460c1c23b4ce3490a0d60ca9000e8001a606c109ff, 0x43c9c93aa32494200ff864106078158134a29ad2c1ec3068ec690d6434901f405e43204c003df02a0d40e07d0bc1fd2a8640bc0000abd10ac0d5049e080e2cd0d92e3fe07930a631804d8f682a000809e581d000f440abdf, 0x4a01951e8d3026001e88157be0b00e035412178109ff03c2fc678364b6194003df02af44160354120705f8b14c63080f16347a7fc1c8170bc0000abdf0582bc67a094e62fcc825c02e001e881502e7800ec070ac0d50482a, 0x1a4002351921840003e8154122c4003d10e49141a87d000196038720001780a9e00ca0000abdf7a204c1605e0ca0701aa0917e084589ff4008f40f0340569442f0007be0540982c0380d5048bf162178108c42c87b53112f, 0x35c7c1031fe4118a8ff000c418b9d02080007fb0e62a40dc6c3c35240c001b43626a080b4a6a07408180064ad70cc101000694d6b221fe0018733135a3e4001b3368e347c0008786a46b80066adb0610d6000d31890c2, 0x20d165deb9a704708d19b274ee30d1114696c44cc1140006d8e9bad2280022cb4d626c65a91922220022cb4d626cb1b119221e001dd90721c000833bc20e760838008b2e0dc239c73669c838008b31920cc1a8391960f106, 0x710983226b2c41a5195262000831da21e444d2b993b06ce2cb13184d04951c4260c898819b254000e39c43a074dd79300007688310f222695cc9d88b2c4c61341704e9ce03a4648d6ccd997228681913703564a8001da, 0x419d3459714e34d13813b443da6b13324d48da11464a67592310388740e9baf228000ed35238e6c59236c3386e58711400041a2c9da21e444d99a574ee64ec3a4380e0895378262c91ad997228679a0b5933a6ad9c911, 0x8b2e0dcd9b2366691c738f748e9cd110f000444ed10720e00087c5920c03006c2d85f0c61938a71ae06199a220ee9dd41be7367608a3196826d0953246b666ccbb0e6f06e4d03356b86c48380038ec95ae130620d28cc12a, 0x71a6c487b5c344e91d31be222001d43a534443c0000d20c30883b1c21c000ce19d68a41c0000c64ccb0e0906000031aeb623820340045920c0300600001803616c2f8630c88710773643dc538d866689d3ba837c03000106, 0x8ec4d40046e8e04d00034568c66c998003666d1c6c3c262034d019f6ac4c80042b3424c4000f821d065c611135aec9d99aa398d45c89c96c44a898000832c808a0c26584a800114380ea08a00037c701d39140010661e38a, 0x3ba0019335d332648003102064c4b113f6f4694daba73506f5a5b1133060c00131206c398ab8d3686a09e93f3ac6e5bd3a736a588003356d86649f800694d40e813d0004d63919b68f1b49a135000018021978da4d23bc74, 0x8330f005806000758ebb3c38a0019ab76206d9c7c93f36eca0c9000264648e81d662e4fc819dd658418e2c19644eccdc1cc7224fc00310306648eeb2c20c715d99b1392d458c198324000c919d332d88069c57666c4e4b18, 0x32261e50010ae16c2f86002cf0800018734ef800632d48611dd00035c980f821cc41a5135324000d01986c4018ce1dd62ad00d69c97664d40000626a654030000184c899c6a8d71b00313532e67cc91c5306d88831cd, 0x3de0007c1dd1a51aa35c6c76a79cdb32b6c264d9c0c233a7a59b9ee3946b99b3686aee38ca1af62ce58e31bf65479c001d1372e84f7000018d88069cd8330f0059e9000c85ca9bd656d84c99e70011b4c9993000030e09e6, 0x36a60dd3995372695a41e70011aa35c6c1a4774eb9df3a8ede24c4b3c2dea0c9e53cd138f39ef3e06f4f732b6c27c4c9b148a7144ea0003c306624c4b3cb138f7b798b06ca2bb8f8a31562a1f1000c99ae8c23e00000644f, 0x6d66c4fb000184675a63116686c4fa8003ce7507c10e8327c5a51f572272ce63b33e2000ddba77506f8fa8003a879c980f821d0663546b8d84d4d0317620d88e4391376e9dd41be3e2000ea0d63e075c989bd1f0de98834a, 0x330cb00413d6a0ca0e41b86b60100000c3666d18731563ce34e81d63ab0ae1e4498c716898b6077506a0e1a920c0363345b37107dd899a8cf17191421386d2da8c688ba6ece745e8d2e163145f34c022114608c20200034b, 0x8da4d09a8001a43586b8f88d51ae360f91fe438c9135208c55941ad370ecd921cc1fe0023546b8d83486b0f91fe6486b9f12603e0871f73ea4d4c9b2c27ad41a01da26a000fab123ec010fb800008d1ccd8040000107c903, 0x336cf4fc8008327d48a3b372272cfa8001a43586b8f87191aa35c6c21c4c0f89923eaecd9a1ad326e34fb9f83ee0020cbb376843dc91ca344c91d21be3f00020c8d73986c5c8b8d3706b5c81f5000c41a519c336655a3c72, 0x2a17809bd1056805000830680b528a0903c20c000150ca080170217d6804003d10e41940a85e16686cff0007a2194099ff4000781a2293fa000061fc3f8002104213f80000641f3f6000ce004008001adb243307e80019c, 0x2e85a007a2a2c654813a635e85546880028851d31827000ef933a1004e82410a5380e35468a044321846a1eb3b87b0ef00f01e000c7a0904294e03a3a1aa184409de3c6351f72220be354002253b8354f61de0c035400065, 0x4a4bd0a726428280d0ca0b408978893e648681c000a31342195ea03000fc8298442344948ba9c402000208403fe3540046f00f1c63ac7300e000390657a2f7c2f0150267d01aa0922887841a723fe0b82e82110085523970, 0x638828000b10fa7f4ff1141a43586b9ad71a7987c38c1ff1aa35c6c67acfcca3768ee6806880740e81c000657a2f7c0985e02a1c86a9cb4127f4109fe43c20d3902e0ba788f92151005c0ba16846091d0080f45a58cab946, 0x7a21f42f0b133c7f4ff21e1067c82ea152e0788109cb2c6508abaee29c990a2a0c146268442c241a001e88130ca2c43e85e02a1c8fe9fe43c1744182e4e47c84024701e9491523004286505a044bc449f324341800061107, 0xc0778f18c31689650306f40c000f00204090110700084ee7503a0d00108a11c2540e0000a87d0bc195e8bdf162450690d61ae3e07f9fd0427f90f0830ba7c90a9702e881d051656ec835319402aa539771f20001940abdf, 0xaa2cc2a800162fc809bdf7a21943e87202a178e5b256b87e88a0210887f829a6343c554a70834e40b82ea534b00ccc117646091d7d80f2e08ed292154dc839030563e88bc30c054044689386f422288472790ac000f59dc, 0x5c608b9afc426001a4b4f3a483c0000c0f61ec0000c1302600009113627d6289f0000304d89b0001c8ef1e316a49c000153c00b50481e80e2881a2510560a4882274a42086a1de104000f1a2a1042880005e162f443921e, 0x7182cc9702a2764e89c21b8041b4ffa008060781d84e06898d52aa62c84d82113e4547b52401451aa306f0df0003ac6f0df4503780007202a04c2f3d10ca7d01aa093c66fd142040542050f22245420c311642c6548ffa3b, 0x1fab2cffa001580ec27299242000061211d60000a85e7a2194393df340450690d61ae6b5c69a83963fe351f44260d4688b32764e06fa1b1b0298ffa0007613945a9915837c000150bcf44328130e4f7cfa03541272c6b8f8, 0x4123acf18d21ac35c7c3173cc3fe350d814c3186d12143c20d392163feb88b187f31c8a89080002af443285e06a82441a723fe770f5ae205c0843f86031c9611d98242c0000a85e7a2f7c328723e82b41a9cb1664ec9c21b, 0x36a294003df7e4f440a8650bc878419ff0409c81082e4a60cd2381b46017533a101f63e8140a4000d0da13443360a00001b3b701d2290d050854f401b0000c8ed82821a29052a1542e0a00007202af7c098657a2178fa035, 0x774490fa03515a3ad099211f48785982a4361b50a90a5a40c83309c14a0c80003277c854331085740c8003d17be1942f0151d62b41a8833fe17533a104363f564858148ae85289c1f40004d89c4282700005e02b064832ac, 0x3fe8004181e09c0d01ba1e4a27a89702a2764e89c1104c696d14202448a954596426c210210de4a47b51e28f0280d4000720caf45ef85e02a7547f8d61a46b46b8f8208d399e9946ecc5cfbb8d3506fdd09d3772450fa9e6, 0x35ae34f30f87191a86c03508814c3322f2344948ba9c06a001ef8650bc054530570fe2013383920a84062a1b5c21983d2e25722b42c2e70cc000060fe15a0000618c0cc001e88150bc194390137be4a49423841235c7c38c, 0xcc001e8bdf0bc99d082150cc2908405c5922942d85c000f7d33a101c81fc2e2ab0d21696305c000f7d33a100b81b16385c0000303606c0000302e05c0000307787f0000555d2b9138198003df7e44a4942383403486b0d7, 0x148ae55689b036000060ae040001ef8ff0b81980d8860401ec349dc14e9d80d800018338348000cc06d3c07b040001e886502a179efa1e1067fc0d85d4ce840102721a01cc2c2e70d2b25730cd0360000613c0d200235085, 0x25082505a3806a06cffa001060781a03743c944f512e05444131a5b4508091216426c211291ed4782040a1de036001f90657be1780a9292508e1058d21ac35c7c38c0a68051785710099c82a104370244181b0402b565058, 0x4ce0e03e3fc7faff9ff884478208f212713ecdc4c07b512c182383165e651bb36341406c0d8007a21940a85e026f7c391f71a4358fa9d567a35c7c3171fe6b48234e32883dbb0d51bee34d41bf74274ddc9143ccee819129, 0x3ee358e58d21ae6b5c69a864ad70fd1bf2283e07fc6a8d71b0c98042087558bba13a6ee5c61f577506a0e1fb3f88342b1ff1060dd0f02a0da15530a632c0138f513a2764d9540183da591a73b03e48010122406896d0a81d, 0x7faff9ff8841608f0411e42344949389f036058c702060c0c4192b609e23144818000f442f0157e47fc41a1e05480900279118a2423b2f0764594b03200005505a32102080002524540580b0007be054328b10bcf45f9013, 0x71a6a192b5c3f46fc7c0ff8d51ae361930084108a1f58350718bba13a6ee4fd9fc41ad39d81f266ee302b1ff40020c2703406e8782aa514b67a81513b27498d3081d4041b5121642985809b26742a7b5540380840603e3fc, 0x3048c0680d21ac35c7c38c35ae342215762e72c7fa5e800955214012048a0f60c116afba050f6410a48470ca036d1c1e9424fabf4398310002c4b1a0328206c000157a22c432bdf0bc1f409bf23aaee8fb8d63963486b9ad, 0x7c4fd1323e17eafd9fc3f90f8ff1febfe062808190101827b107004000fc83e85e0caf44ff9fe43c0b82984444a3cc70292064001f93d10fa0542f0130ca2c43916303c7fcff21e0ba0b9390214a60cd2380f4544a105a52, 0x3ea755dd0d71f0e307fc6a8d71b0d69cb71a6a192b5c3267e8df91483507002317208d39d09d3772ec0fd9fc3e48340c01e2c655cff8213fc14d0f0d04e40b82ea534ce0cd0823048e03d2922a4ba608b9a6d2e8beca7148, 0x1e8a905a0c250060000b10ca1c80f1ec3bc040ee1eb0c0040003f20261c858bd10bc1940a87d03c7fcff21e0ba7b1071de2c60b9390214a60cd2380f4a4184608714b2040000650fa04c58bd17e4f7c3905e02a3486b1f7, 0x7a21f40a85e16258c0f1ff3fc8782e82e4e40852983348e03d15010030fb9291820fc8e82fa221683dd128b545c28c431415780d4003326d2650188007e404c32bd10bc2c40a87d2c6078ff9fe43c1741727204294c19a47, 0x69c6a018b256b8718c984712cca5af99409e001f90130caf443e8150bc2c4b181e3fe7f90f05d05c9c810a5306691c07a2a020061f72523041f91d05f4442d07ba2516a8b85183568e829bb19e11051560847000fc809865, 0xfc9992e96b2debe57292d0e2001a8b183261a40038e71a23c300000e48205a9e345428c61a120b8001f90137a21f40a85e0ca2c47c10462e0600f1633fe7f90f05d05c9c810a5306691c07a2a020fb8ea9b834a5459238d, 0x4a60cd2380f45404129182030fb83f23a0be8887ba2516a8bd3326d4ba8c0b596f0e2be47e1595c0be83d8710000308587b000fc809815162195e887d0bc078ff9fe43c58c2e82e4e40852983348e03d29182454041f7018, 0x1ce32c12202614254401866161b04610c04cbe53d959232b74388000185e44600002a179f92d91ce32d0130a12a2018586c2180993ca7b2322140000c316200003f2026195e887d02a1785896303c7fcff21e0ba0b939021, 0x1ece58e004b648cc0e30e777aa502988e0002c5e887d0ca0542f0137e40400f1ff3fc060b1a1e0ba0b9390214a60cd2380f454fb9291820fc8e82fa22380c907704b3503dd1285c4cc9b52ea301a01a5981b67721c56c885, 0x6691c07a2a7dc948c107e47417d110f73ea798eab8c3a67d99a3b0326238dc1a5648e34e303277a0c80001302a1f42f0b17a2195f901003c7fcff21e05c58c2ea7204294c19a4701e948c1018454fb83f23a0be8887ba25, 0x14032d980951005acb79095f29ecac94d0f60d5a3965284bb4388000ca04d12a6d4a6215850241006198588c218be53d959232b74400007e404c0a85e162195e887d1ae3e082317020078ff9fe03058d0f05d05c9c810a53, 0x5c9c810a5306691c07a2a020948c10187dc1f91d05f4443dd128b545e171331f73ea9b4ba25d460340021e63aaee9c60ff8d51ae3635972c0c4d41c0096e39c686064852ce30ee77a1c4e98f606414cfb3b96688094a193, 0x4040c86b8f8208c5cb185d01e8a8083ee03028d33a103aae307f9b834a5459238d69c6a02213964ad70c983138ce884b03568e0f4a12a35781601e800026f443e8657e40542f0b11a43586b8f8208c5cb181e3fe7f90f05d, 0x72c0c4d41c0096e343006964852d981c61dc39cdb009526b642196b2debe4ac8be25abe83610c04c9e47e0a9590024003df0261f5e885e02afc8328b10e51aa35c6c1a4358fb80403c7fc109fe43c9c8172530668c123a5e, 0x4ca88048000261f5e88150bc2c432bf21a43586b8f8208c5c0f1ff3fc878171630ba9c810a5306691c07a523040400c22a7dc1f91d05f4443dd12a663ee7d5369744ba8c0021e63aaee9c60ff8d51ae3625e4040c81eb59]
private def c_0_1 : List Nat := [0x4a460808018454fb83f23a0be8887ba254cc358691f73ea9b4ba25d460010f31d577435c7c0ff8d51ae3631720813dacb960e20c4d41c009697804b8d6488088114b38c3b8193bd0d2cc0db0e75b25acb79095f25657d10c, 0xe4099318551067fc2e9fe4e494c19a4701e0c8c1252476839030320002c43285e4b0894109360c8878190000ca2c5e885e0424d8ffa1e106098000130faf44328150bc2c5f901e3fe7f90f02e2c6175390214a60cd2380f, 0x4a48186e0e10c30147bad40c45a52183d000f44328264c6154419ff0640b819000162f4432bf202a1f40985e0e4099318551067fc2e9fe4e494c19a3048e03c80208064960c123b80a18c190007e42c409bd10ca1f42f015, 0x4b60a93081d45080836a244ce8541c07c7f8ff5ff3ff1080585823c028778101282364614e8430007fd0003f07e00058bd17e404c328150fa1783919e0641c13185525c20d392553fe1741723c4b00ccb718248efb007a0e, 0xaa9452d82a4c2075142020da89133a150701f1fe3fd7fcffc420161608f00a1de0404a08f11853c13c000b10ca055e8bf20bc04def87d0e40c8380f86b2e58cf1a871a0f4109643fe800fe83f3da20c2303406e8782aa51, 0x3706959234e38c6799484f4c6154970834e4954ff85d05c8f12c0332e460923bec01e839292060c23a2028f71b8b5431169486190000b10ca055e8bf20bc04def87d0e467819070042590ffa003fa0fcf68830940d01ba1e, 0x30491df600f41c9490306180a3dc6d06248659838b5972c650d420f71a5b470ace0e20006d0f7304754dc1a52e4c91a72cf062650741c66be1c4000b17a2fc80986502a1f42f0720641c07c10462e7559eb0f664829bb043, 0x1608f00a1de0404a08b07b3706942532469ca601899423c719af804000194391162503e18bb5972c650d420f71a1188da970f600058bd17e404c328150fa178390320e03e0823174c6154970834e4954ff85d05c8f12c033, 0x3267f19ba0d384010000b102af45f905e026f7c3e8650e43486b0d71f03fcea9f9208c5cfb8040120c8380640e2084b21ff4007f4f68830760d01ba1e0aa9452d82a4c2075142020da89133a150701f1fe3fd7fcffc42016, 0x68f1b49a47232a051a81e639074a0cb916526e8320006a0d2996341012748de33d028001a53506b6748e3332012000fb8d21ac35c7c0ff8d51ae361d57747d4fcb17208010e61b1648700df914743068e9c1c3ecee5889fb, 0x3d40a89d9374c6984f681d4041b5122a42c899d0a93e0709203e0827f8791fe9277fcffc4201616008094120230a7c0b0001ae3e18bb8c0e26c4fc07b21c6a03880064ad70c987b0001a4e99f662264c3880026a670cd9f9, 0x2ae0400c2720ba0ba052533c60cc940b27dc91c4409a01eb09291453048b91292704000032815162f4409bdf7e41783e8728d51ae360ff1a43586b8f826a010d6b48396190ffa0007e20c0f04e0780d01ba1e0aa0c928a5b, 0x3c60cc940b27dc91c4409a01eb09291453048b912927040000588650e4fc82f0150fa04c690d61ae3e23546b8d83fc9a8640e2015051cb648010d6b487187e0871a86b87998bb2967cde0dd0313e4058109fe0ac8780f163, 0x2c4328727e41780a87d0263486b0d71f11aa35c6c1fe4d43207100a828023b87187e0873af396c908a41a8387ecfe1bf35ad20d435c62e080e91d87740c5bb1f241a058109fe0ac8780f1632ae0400c2720ba0ba05253, 0x4a20a931910450591290d41027782700002a1f4328b147082ce5b5c3f00842b20103c55c0822e7dc06c270006ecde0e90370011aa35c6c1fe3486b0d71f04d4023af35ad21c60643f079838b1700a8281019e6ecde0e9020, 0x690c5c1019409c748dd35f0400000a87d7a21942f0b10261ca3546b8d83486b0ff1ae3e09a8640e2010d6b483291ddc61f821c6a1ae3173cc0dcd0007414cfc6aa0f396cdd920313e437c9420b09c7fd0008303c0d10f055, 0x4aa554a71822ecfb1292fb41c5c10326e1da3dc6d1665a0158003d10ca0543e85e16204c391ff4007f44181e0684a10f0554a282c152632208a0b22521a8204ef04e0011aa35c6c1ac3fc690d71f01909a80475e72d921ad, 0x2281c59bb5c3cc651078371aa37c270213fc87841a720ba0b92983348e03c2b1632ae0400c2527dc608b981b4da990ba14e5f6200003f20261f4328b10bc054391fe43c1744182e4e40852983348e03ce5b242280c931a58, 0x4a60cd2380f33c450e59632ae0400c252454fba051822e62204d26d5845d0a2afb4c8538420007a2195f905e02a1f4098b11ff1aa35c6c1a43586b8f826a011d79ad690190e5b24040e30fc10e350c5cdfba13b0e88dd031, 0x2aa5004288c0002c5e88657e41f40985e02a1c8cf1cb64ad70fd1144c653841a723fe7f81705d4a6960199822ec59d23afb5e203cb823b4dc839031691da3dc6e2d610a001f90650fa0542f0131627f90f05d1060b939021, 0x75e6b4e5b486486fc103a13b0e88dd0311000150537633c230fe8160400003287d0bc2c63546b8d83587f8d21ae3e032135008ebce5b24040e30fc10e350c5cdfba13b0e88dd0711000150537635ad20188213fc87842263, 0x1f04d4021ad6900c432071396cdd921e621cc5c2701641e0dd050d567a37c0b0001627f63546b8d83fc690d61ae3e09a80435ad20320713286780281602c000588d21ac35c7c38c8d51ae360ff0c87e0871a826a1c58b804, 0x43c06dbb194108015319552802140b0007e404c3287d02a178589fe43c1744182e4e40852983348e03c871cb648451ae20a1a2cf42b1632ae0400c2527dc608b981b4da990ba14e5f606c003d10ca3fe3546b8d83486b0d7, 0x4e40852983348e03cdf8324b0954c11727d8949072060c30147b8dc1d01896aa432d206c000650fa178588d21ac35c7c46a8d71b07f86462e4d4101d37187e0871a86b81c4021ad396d21921bf742761d11ba062058109fe, 0x7e41943e81516204c2f1fe43c1744182e4e40852983348e03cdfb246d06780d963020060a8a2a4a4fba051822f01f84409647411d6085f28a8892c8ee1ee3c4beadb08e001f90b10261940a87d0bc1c8cf1fe43c1744182e, 0x4294c19a4701e6fd9231738ce8823837414d1c2b0324b0954c11727d8949072060c30147b8da1d018967a432cc11c003f20261943e8150bc2c4ff21e0ba20c1727204294c19a4701e6fcb1810030545153ee06a2582b000, 0x44a8b85a805000fc8588130ca0543e85e0e47f90f05d1060b9390214a60cd2380f37ec5c19258036954c117206efb12920a41c819a386180a3dc6d0e80c4b3d21966100001f90b10261940a87d0bc1c8ff21e0ba20c17272, 0x1ae3e1c646a8d71b07f8643f0438d401672c6fc9a8046d0c5c101d33cc1c4109fe43c20d3905d05c94c19a4701e11dcb8313a4200b18100305442b22a4a4fba050053041f84b20a2848e95e3780be198cf2225823dc5a145, 0xc81c58b8047187e0871e6350080e98166d0e58dfb2400a7fd001fd09c11dcbba238c0140006516204c3e8150e478c0f0830aa98cb222a10282c251bf62e13c8f037414d1c1d91653011c000657e40543e813162178690d6, 0x774ed9051d26f0dccca19e086ca40f163020060a59423ff028109fe0960f8f41e343cfb93902e0c022129ac0506a141994504824d23a644b203c5c06f4a4ac93697d17a59576005000f4458c6a8d71b0690d61fe35c7c135, 0x83aea9c81fb85468cfe3a540e0599dbba414749b3b29328080004278530a00b0007a22c4393f20ca1f4098150bcf7e3546b8d83486b0ff1ae3e09a8640e2c5c0200571ce34d6b6875eeccf89d33cc695a8b96380cc0db33b, 0x1d88bd852021581e04c89d4f89dc8e8424f40dc003f216204c328150fa178391fe43c1744182e4e40852983348e03c7c3170640f52c25506e608b720a7d8949a3a0e40c186028f71b4384312ce486598120006d043a0cc1b, 0x6184281286b4f80dc0007d7e42c4098150bcf7c32850229064e00d7362e34d29fe43c1744182e4e40852983348e03c6804c35ae387c38c2c60400c2527dd028c11730fc18136a3a2e817d110e91eeb696c9270b83c8660de, 0x16204c3287d02a179efbf20207f80c21e1061741727204294c19a4701e58d153ee0fc948c123a0be8887b9148329b4ba2662e67006b9b171a6946804c35ada0dd3ba0620dddc0e95b4b645a85c1983b117b0a4042b0c4099, 0x6699936c190ba20c6804c0863301286a0f4c30128000fa19458bdf02a179f90213fc8781725306699936c191a0130660ec158c2901188132c30850254f8094003f25b23994aadb04a10c0033b774828e937865265021000, 0x4294c19a4701e35cd8b8d35ada1c71cc66ec907c31734a450e04193cc090b18100308a9293ee3045cc3f26d4745d02fa221ee0dd128b50b88bc210256f674dd0ba23b009000015162fc83e85e0caf7cff21e05c89410a53, 0x30cb30550426f6488c695c570b704a14856e108003df1c8b342d8fd25aae021000774108dd037000054f002d41207a0398f1029450ca040560a46a21e4de7b09b13e16c094003f20ca1f40a8b1026178ff21e0ba20c17272, 0x4c20750106d2c856133a154540e06a08104a1f0f620b3c8ff00913e236ff52421f7fcffc8f83708410ce99c277109d939fb40e7f002000742e88ec0430001f40abdf0262c440a0b229065c69a56d0e38dd18a062ba066079, 0x2627c0028000ca2c5e881302a1f42f0727befca3546b8d83486b0ff1ae3e09a8040c8c5c388053986c59233771ce34d6b680406948a1c00490660d1ff4007f4271e683820c0f0343e878d09a1e0aa0c92d9ea0544ec9d263, 0x77010c004493686c5bd3353ac16c0032666a6d4238003ae6f5a536533e10c0035c6d66f4210003ae79cea13137a3e1bd3106946d481ba732a6e4d2b4806e001c5824048001c638a36409000004892014ef9dd0400021e1a9, 0x33ac9435800332680cfb19658d71a41b1372cd43500061cd20ca866000444831a971a6c4d435c0c80002e326658418d6bb3362725a885c0006ccd284335ad64cfb4a6a07d8e9b516c26a02e00066a10821b4b350e9c2385b, 0x36adb03500071a1ad8cb2c3421ac0019c33ac78358000190ae16c2f714e34879be74cca9b01a20cc6dc3587183707405b9283e6aa10c220160021806d0e2000061c139acd5b61990da0003306a6a4d88dcb7632edb19e9b1, 0x3727059300b001125c68663386658a86d3686c5bd36c3ac1b40034c6a474436800892d819539f39cee4ea9b76f4ea4da1b9624d30cc86b0010643686b0d41c4ccb526c46a035000632cb0d40710004060c86d0d4d49b11b1, 0x1616cd00f869402c00449878418219310b6001893193be10c0005c01602c0006464ccd49884271a6d0d40436c26fcdc80b69071ccfb5b0160000600b832ca9b00660d512625b8a71b1322744f8a01acd11010da16d89319, 0xca2c44181e0aa98c368007a21945882109e7fc0f04f000ec9c81aa34ae343580021c7c20cb913981a8003246b665433000378438f492a0b80000246a8d71b09ab316446e4f81e93243082d8436f40dc001d43ae0dcf48c2, 0x656d84c9b38414de1b719462c13c369ff3fc1100d83e43c58c080182a3028f18807dd0147ba3144417c1f0007a21f4588130e41780abdf02058c368188147fcff19e3b87ac4b0880bea0d60a2211a514772645622e040000, 0x162f443281302a1f43919e042590ff9fd09c0fc231e34542050591b230a74428008730e84200034b0ec400000cc1a9c61dd34a0f9c690f07c001e8bf216204c390650fa178ee86a34ae34d8b8c354ed4d446a8d71b0e39c6, 0xda58c08018296508ffc0a3fc7a0f1a1e1a0fb93902e0c01f844253576b001987328a91d3225901e56c37a525fa9b4bf17730a618b2aec6145ac460000cc23046994652024048006bed68e308d000678cfb716be71846000, 0x8630ca1a4368d51ae361c707ce9cd438e71a1a44008476ace0e320a6f02144603e000f44390657e41780a87d16204c021d66631aa35c6c016ebdb43b83be170331c73ba1a8da83e74e6a03499468e670cf1cc012e35c703d, 0x400900200b3be7747c0373ac0142e3af7570e0351b585ae9835c2f86d0c61a43200a0000200b3accc5dc3683be774028f807c1a40280062ed40ca869000010059d675ecc5b43b83be170331cc0d46d5d338c3ba1ae16c2f, 0x8d71b0029e16f6ee20c9d606e0f87c1dd3b4798f81b93dcc89ac9c0344198d784266864d9819c336d1c0280006e010058f83ba77cf0b7b771064f31f0372c89ac83e32a678cfb336aedc4d703e000da9b01af34ee581f000, 0x57c21c2f941404889170110220000617f0cc0000200b770080eb37a1f0774e89e1832798f81b96bcca1bd8050491aa35c6c0cc6b0d784266864c1bb2a6607681f03e000e85c39a207c000ce19b68e0dc0002004801005c6a, 0x668c10085d77278d17a152e0198b40112c6549318275ea1a40880001857c348007e4195e887d0e42c4098150bcf7cf1a2f0da779f72083fe7f90f05d05c9c92983348e03d1819f3ac948c12582bc060a309e0fc21961a3a, 0x4e0000abf20fa178328727a2f7c5882004801005b7b3c3065dc1d66f43e0ee9e63e0cccd78428d51ae3603e34e1ece89b9650d78ca47700a729cb9a66ae67c03bb7896796271ef8a2ed6298d53dc1b4ff9fe43c9c817253, 0x1664b90da623fe079319361808f1122020dc05c000157a278203a094e48785992e4367fcf681e26c98c348007a22c42f0720ca0543e86d3fe7f90f02e4a6174eb1630649612a9822f8fb1072060c23dc6d0f00c4b4521966, 0x58070ff9dc03e07c000157be05cc88360582bc67a094b82fc0b80002af440b9914a48a8f003605a0e5049ff03c8152891006c0000a9e080e6401b22a3b8789f71293d88240927206c001e881502e7820382d4121a53921e, 0x4160483186205d0192181f000f45ef81502e070f04071440b50481e40a4a1190823e68002b8214ce8420482e7d607c003df7a2054160af0388245fa6203e07931821188800f693625e8f52802b1a69441a01c000f7de8815, 0x240000abd13c08240f40725082d1902c0428001a2510560a4882274a42046a1de05200129a2b4be44cc7a520580000abd13c101cff9dc7dc084f62530240b8090007a20540b81c3c101c168a203e7fcee1e27dc4a0f61de, 0x832798f81b9650d78ca47700a729cb9a66ae67c038421aa091dbc4b3cb138f7c5176b14cf73b90da7fcff21e4e41741725306691d1800f40282008827454948091821469600c0070000540f8170380b5049e002407814a05, 0x2a1f439004016ee0101d66f43e0ee9d13c3064f31f0372ca1dc807042590ffa003fa1382903b3c68a840a0b2464594d007000f44588657e41780a87d0271aa35c6c00802c1037b770759bd03e34ecccd787b1f0774e89e1, 0x1b83c0312d74865a40e0007e42c432bd10fa0542f0130da7fcff21e0ba0b93925306691c07a523049600801881405c000b17a2194098150fa1c8cf1d6042590ff9fd09c0fc291e345420505918246a80088007a22c432813, 0x5861cca2b004c8624a72e900e0003ebd11621940a85e0e41b4ff9fe43c0b92985d2c60c92c255304fb10740540c07c003d11621783906502a1f40886d3fe7f90f02e4a6174cf1d602e58c192584aa608be3ec41c818308f7, 0x802c1037b770759bd03e34e3e0ee9d13c3064f31f0372d79943b900b1aa35c6c666728d7b970f601da38c26e26780886d3fe7f90f0d04e41741725306691c0781c3bc78df701f4a4608b9a6d4b0594af018284278442be, 0x80020073be7747c46a8d71b09ab10694044c1b2c022000ce90738a308f4962366d28c18110000800200b3c2ee20c9d66f43e0ee9d13cc7c0dcb286bc01cce19b32ac7d9d36a35c01c003d10cafc82f0150fa1c8098b1, 0x9c020113ac01cef9dd0171aa35c6c3380dcca806326dd003000008044eb0073be774059c51f2c381399d3307c0d28476966a1d38270004c9881d63ae3e40e35d34067dba027000c40eb33161cc5cde1a5648ca0e201c, 0x582948399453045f97fa644da624ad9655d402c0000400e77c101dd1f00442e00500cc90e59ca76a02cd037104e6780300000a010039df0407747c0110b8c90e59f062e710eb3486bc694138000400900200b6d6d2cd500b, 0x2cabb17f96b256b8c058007a2194393f20bc0543e813162010039df022080ee8f800cd400285c6b672cf801c39409c189d2328d040484f0da7fcff01b43c340b1810030544a12720ba0b80ba533c60cdf724712c22007abc, 0x1f0019a80050b8d6ce59f0038728138313a4024daba6328d058b00b74e6a1c688507a1b4b181003052ca11ff02e7f8f41e343c34133bee4e40b90806011094d5dac00661cc2c14548e9912c80f2b61bd2ea525fa9b4bf185, 0x6b672ce500b6e23099d35041e7c00e0270631a8ef1e303efb9291822fc9b52c16803052ca30860c01f9602bb4741d4a085f6049911115b16e3c464aeb5521e8080007a21c9ef8657e41780a87d16204c0882000801cef9dd, 0x41e7c00e06d3fe7f90f05d05c94c080172c60c92c2553045b9f620e40c1847b8da1c2189672432cc040003f20caf443e8150e417858bdf0261b4ff9fe43c174172724a60cd2380f1a0081c680500801cef9dd1f00442e006, 0xe77c101dd1f00442e0066b672ce500b6e23099d35041e7c00e38d020084b21ff4007f42704607678d1508141646c8b297020001e88b10bc1c8328150fa081c680500801cef9dd1f00442e0066b672ce500b6e23099d350, 0x59e90cb3009000f44588650260543e87200801c029df0407747c0110b8019ad9cb3e06d4e500b6e23080807174ece80e35004e024109643fe800fe84e0940ecf1a2a10282c8f11653006c003d1162194098150fa1c802804, 0xf4458bf20261783906502a1f40200700a77c101dd1f00442e0066b672cf81b5394d400e02701202db88c267404038ba70361b4ff9fe0ac878192720ba0b92aa534b00ccc117248efb007a0e4a48180f8611ee36874062, 0x10ad96b1a34a0240000400e01c0044961a01c0043c00a0180000483202802800008080028073be7747c0113ac170033506b672ce21f0012c39941a50080000480500801cef8203ba3e00885c00cd6ce51cb33866d9d009, 0x66ace8ef81433065405b8d6901c4dcba708e024001a5262d65b29ab350e380580000e0102d8431f0014871e60140280031c266024cd814330654321ad34ad640500020e024051a166ac68d29ad6440240000936a6858680a, 0x5c94c2e9ca02e58c192584aa608b3bec41c818308f71b4189218ed2eab400a000012ca9921ae38ce240880071ce34d901000001c020090b610d8e0f801600004804228cb80500000801c839330b610c7c00521c024cd80a, 0x4542050592022ca640e0007a2fc82f0150fa04c3287216202c049ca0da7fcff21e4e41741725306691d1800f082050ef1e303efb9291824029600c1424065592ca2e22406c003d116202c2f0720ca0543e8090da7fcff21e, 0x22ca6814800016d719299a04e00004824666c90ea9ba380d21cb9b2354e3810000008f445880b0ca04c0a87d0121c87c35232c090089bf380d65af36539470ccd3bd63ac95959c2844d600d8212c87fd001fd09c0f0269e3, 0x2880b0003d116202c2f0720ca0543e8090521b4ff9fe43c0b92985d3aa05cb18324b0954c11677d8839030611ee368780625a290cbd82b000f445880b0ca04c0a87d0121c8ea8212c87fd001fd09c0f0289e345420505923, 0x1c438dc702d000f4432bf20bc0543e872016024098b104e70195196690d39a99d5388d65b79b7340d681486d3fe7f90f0d04e41741725306691c0782b3bc78c0fbee4a46092c0182a25081a88613c1e15f2ff2ba61132304, 0x36a0400e3b176a080d7827380ca8161b2358e25b43593a40a41586d3d0778f181f3fefb8ff21e4e40b92983348e03d291824b0060a894206a2183f09e1148e95f05f2ba889320f717a894168310000542f0f805aacc16800, 0x226fd9132838608000007012010059b51f0d48cb0310066681001137e701b280300001004b1b364d3808024762ed591820354699b7b2a388080000727a2195f90150fa2c40581301217803bdf1f0d48cb005835070fd9fc, 0x40c1847b8f01b81896ba432f60b4003f20caf443e8150e42c40985e00ef7c369ff3fc8782e82e4e494c19a4701e6787c1b2700778f181f7dc948c1258030544a307e1102791d2c358217cae88a4449907b8bd44a0b416800, 0x334e01c482076a6a813b70380ca9921d83a46b1943316de678168212c87fd001fd09c0fc289e345420505918246a80018007a22c42f0720ca0543e99e1f06c9c006d3fe7f90f05d05c94c168172c60c92c2553045a9f620e, 0x3049600c1512840d44307e13c2283c23a57cbfc2f95d4449907b8c617a8941b837000aa45290763838871b8e06e0018ab4e32c0d8003807626b81880000e010058090ca2c5e881302a1f4390f86a4040121b5006c69a29b2, 0x650cc4cd1d56eedc0cf02d042590ffa003fa1381f8513c68a840a0b23048d500390001c9e88657e40543e8b10160242f0137be01c02036014659af3683aa0a41586d3d0778f181f3fefb8ff21e1a09c81725306691c07a52, 0x63e0dab4c654c90ed1d90620d8d91ac6360dda2b286620e4cd1b73aa719bbb5f33c0b4109643fe800fe84e07e144f1a2a10282c8c1235400e40000701201005865162f44098150fa1c9920f80146d5a6036358040d7b45, 0x3fe7f90f02e4a6174cf0172c60c92c2553045a9f620e40c1847b8ed1b81896b2432ea0f400065162f44098150fa1c8cf0212c87fd001fd09c0fc269e345420505920230a7c1d80000e0240200b0ca2c5e881302a1f43900a, 0x76aeb8d7b3300ac69a2b28364668ec9c3700d95a799e0761b4ff9fe43c9c82e82e4a60cd2380f07a778f181f7dc948c1258030518b087e1342211d2c258817cab09c444990788bc56a0f8003d11621783906502a1f41d86d, 0x1f06d5a601004800c1c9bf38009cd79aa844eb9dab58848e4e1342707c659b299a68ccac0d8212c87fd001fd09c0f0269e34542050592022ca640180001201005bd10cafc83e87216204c03bdf0bc054080241f0d30139aa, 0x666700dd027355089ca01c00001c0580400a00cf30f80146d5a601137e7000d99a6ca6598d020364e240d80000e010028033cc02a0d41c3f67f1a2b4603806c00007008f445880b0ca04c0a87d0121c805005835070fd9fc, 0x1c020090ca2c5e881302a1f43901b00a00cf300a835070fd9fc1f06d5a6010048c68d9380712070dfb2a648748e59cc6decc5b819f05a084b21ff4007f42703f0a278d1508141646091aa003800004b28644760e5b2a, 0x3b00dc003346d66681c80000802c038091f0028dab4c038669a299603600c02c1a8387ecfe0100486fce035904e72cd5333844e50d31ba7000b400007016024018f80146d5a601c32c081921bf380d940e000396731b7820, 0x68c00ce634500a798e58373640b1b49966a609dac810048084b202628e7fd001fd09c1c0f688303c1281e0343c68a90f055102094c393a27098505a043c85248b30153031c180ab5140f800007012ca8051b5698e01c4837, 0x2a178588090e404c369ff3fc8782e82e4e494c19a4701e99d080d001405d2922a3bc609f726d4b05c0b40182a20d4490780b4a1c2c8765c81080000400ef445880b0ca1f42f0150e40240981b1f0028dab4c05ac900e19a, 0x5aca9921cb398d65b403904e0dcd934e6a60b0e83ba6d20f8369ff3fc1042205043c9c82e82e4a60cd2380f08458c0f8324b0954c11672e4fb1072060c23dc6d0a30c424167a4350432c3407661200c003df7e4195e887d, 0x89919a1744689b19e18c4789f1a2194488a11a61980539c06cdb19a65606c003516c26880d8000726a988b4b33401400007008f45f90b10161783906502a1f4048130146d4120051f0041a60033cc06c0e1a0334d15a3196, 0x71e6c81b324654710cb3596a86b80e1d06fc58c0f8324b00ad2a9822ce5c9d8bec39808107039340105030500c23dc6d0a3120b3d088dd1caacd4889d1b6808160000080a01400061cd20cb01c00003215c4489518e16445, 0x5805d2925d454778c13ee4da960b80182a25081a8860fc22449078474af97f85f2b4069112801c4318112b35de1fc362aa03400003bd116202df90650fa025ef87202a178369ff3fc878172530ba028da803262d320c81b, 0x432861059e403a57133a1522c0e14c07c238ff16fbfd22eff9ff81a000f443e8b17e4024390130ca02c0a85e00ef7c051b50064c5a6419036e3cd9036648ca8e21966b2070e837e0da7fcff21e1a09c82e82e4a60cd2380f, 0xe1940980b1621f42f0157a21c804bdf7e4028da803262d320c81b71e6c81b324654710cb3596a86b80e1d06fc0681096404c0a4ffa003fa138383b11060782503c0687d0f1a2a3980810f0554b62041283934051c15261, 0x17aacc1f0000ca2c5e881302a1f4390212c87fd001fd09c0fc289e345420505918246a801b80035e71da882d000dbdab1af0580000480701600c9880a8326d5a601b71ec90d71b206cca8e201c32cd640d3326466dc0d000, 0x16204c03bdf02a178051b50064c5a6419036e3cd901c06cca8e8324388069a299a05867cd702d6e00dc369ff3fc8782e82e4e494c19a4701ec880ba52454778c13ee4b0060a89460fc2204f23a582b0c2f8892ba889320e2, 0xe41940a87d0146d401931698069a299a83206dc7b2435cca816b703640d8e202c33e070e80370da7fcff21e0ba0b92983e2c607c192584aa608b53ec41c818308f71e0370312d74865ec1f0007e419402009016f443e872, 0x64c5a632a648069a299a05a0e60c81b6fc1401d38f35cdc0d90363880b0cfb22038740b181f0649612a9822d45c9f620e40c1847b8dc1462416aa111ba39559a8e13a36501043001092130420000240200b00ef445885e, 0x1e10c0ba524ba8a8ef1822f0fb936a582e0060a89460fc2213323a58217c490960f016943b040460c17a019258a9c0c8000980657b019000fc802007016f44588650faf7c048720500542f06d3fe7f90f02e4a6174051b5, 0xef4432bdf0bc0543e8b10e404df900a36a00c98c1969806dc7b2435c0f9d881a68a6699502d6e009c1cc1a8387ecfe37e3640d8e23228540590382c33ed902101c3a01b4ff9fe0a012d0f0d04e4174172674a684019a47, 0x6fcca9921c43a06b80d3456446681619f05a0e5b8019042590131433fe800fe84e07e1c04181e0940d0fa1e34548782aa5b10209415261432861059e403a57133a152300e14f07c238ff16f3fd22aff9ff8190000100480b, 0x68a669b336137ec88cf8273640720d41c3f67f00d1d503a0edd89e670c70a11394034000e583103a00004b3306e72cd73b1034000038040162c4328130fa1780abd10e4025ef8287e4028da803262d320c81b71e6c81b01c, 0x1df90130caf443e8150bc1c85886d3fe7f90f05d05c9c92983348e03ccfc19835070fd9fc3cce18e14227280f4ef1e303efb9291824b055c0c146134221610250000100380b03270001931015064dab4c036e3cd3196, 0x341b4ff9fe43c174172724a60cd2380f03270001931015064dab4c036e3cd319668a669b336137ec88cf82703a095d883d3bc78c0fbee4a46092c01828c1f84d088474b082f9564440987ba2e44a49c0d0003bc78c5a026, 0x3aed4e79c284ee790381d00001c0200b012028da803262d300c9c004f0640db8f34c6fcd9036038dfa0d41c3f67f0cb345644669b081a3aa73d999cb35ced4e142773c81c0d00000801c05bf20caf443e81516204c2f072, 0x287fcf41de3c607cff3ee43c9c81725306691c07a523049600c1420fc80d1d1560be965111121ee8b91292702800005807032700051b50064c5a61bf034d94cd32b6b209e0c81b71e698d9036038dfa0d41c3f67f0e59ae, 0x38064df9c034c09c0d3596ca669a2b46656075999d5028ec4f3386385089ca0030001c80487d02a04c3280b162f440a0212c87fd001fd09c0f0269e345420505916240a640a0007a21c832bf202a1f45880b0260242f06d, 0xe400d8e131015064dab4c036e3c109643fe800fe84e078114f1a2a10282c8b11b52e0740001c06c4f40d00000801c058090146d401b1c262d300e036208064000070160100480a83306a0e1fb3f86d40193169806dc79b2, 0x37e659b29a0034669a301d0da7fcff21e0ba0b93925306691c07b2b62ed78ecc19036e3c0ba52454778c13ee4b055c0c14210c23c3f2bd5768e84c14a0be991110ba1eead1128f604a000038047a22c4058650260543e809, 0x62e659b2b5e340668ec81a68ccadc31c276a074369ff3fc8782e82e4a6094b181f0649612a9822cefb1072060c23dc6d0e10c4b392196d04a001f906500801de887d0e42c405813012f7c2f0150146d401b1c262d31921c0, 0x3fc878172530ba028da8036384c5a619f83206dc796303e0c92c2553045a9f620e40c1847b8dc1c21896a2432da0c4001bb3a6d841500000e011e88b10161783906502a1f40480a36a00d8e131698c90e002737f0640db8f, 0xfa2c40985e0e4028da8036384c5a619f83206dc786d3fe7f90f2720ba0b92983348e03c188174a48a8ef1827dc9600c14611e1f84423a58017ca522204c3dd1722524e0c40000b01201003bd11621783906502a1f4369ff, 0xfa1c801b1c26202a0c9b569806dc7b1762106a0e1fb3f8c90df9c004e095a2b28334410ecb656c20a80e38633e70a11394374dd4188212c87fd001fd09c0fc229e345420505918236a7412800016024020077a2195f9015]
private def c_0_2 : List Nat := [0x26202a0c9b569806dc783609c78cb222a10282c8da003fe1158b996080ca14e9a32302341f00001201c0200b0146d401b1c262d301b419036e3d8bb106bc68d9181d68a669bbb743a60e00000700802405865162f4409815, 0x59c90cb68430000258bb106eedd0e984200002402007016028da8036384c5a603683206dc7b1732c0c59408d3461000000900801c051b5006c7098b4c07067c1f038000f440987d02a01c0480416202c328720427f401b1c, 0x15064dab4c036e3d8808611e1f95da3a29417d3222218c2e878aa9088000038047a22c40585e0e41940a87d0121b4ff9fe43c0b92985d006c709880a8326d5a601b71e58c0f8324b0954c11677d8839030611ee36870862, 0x6691c078406bc6fcd1b23084669a284302e948ef1824b0544a10351221e17f844454fb81280000e010393f202a1f432bd10162c40485e026f7c369ff3fc8781705d4e494c19a4701e10d291824b05080c0173bc00d8e131, 0x16cc5b41960700000380b0120100c8036384c40541936ad300db8f04a6ac128007a2195f905e02a1f4098040e42c40580701200d8e131015064dab4c036e3d8bb1004a72ce23b106c7541c06d3fe7f90f0d04e417417253, 0x29417d2ca222243dd1722524e0f80000b00801c048030146d58e1316980941c1040330640db8f62ec88df9a36482342019f0620f8188000160100380904ac88dfb240146d401b1c262d31a299a0704118bb6f6ee71c20000, 0x5528947900300001c023d10e4195f90150fa2c40581301217812819006c709880a8326d5a601b71ec5ccb35937e68d921c66520742186d02e7fcf41de3c67f9f721e4e40b92983348e03d291824b0060a108611e1f95da3a, 0x86d60c803638c4098b4c036e3c0c8250707541899607cd65993b137e07421b240da05ce61ff3d0778f18393fcfb90f0d04e40b92983348e03d291824b0060a894210c23c3f0355768e84907829417d7fa644443185d0f7, 0x11a303100002ccd0250000248201d00002c1b0190000100480300e02cd91a3638c41cc3a987806ceb1a9398df81c82736c034000060140280000301a0280000a00600c003df0261780480b1621f40abf20ca1c9e8807, 0x4a60d4b181f0649612a9822cefb1072060c23dc6d0e80c4b3d2197106a001f90b10caf443e8150260242f0720da7fcff21e0ba0b93925306691c078174a48a8ef1827dc9600c07e12c8e81a85f2a0888130f745c89493835, 0x6dce7ba30860000583907200001ba908000001b9807c000d303506c000048720fa054098650162c5e8835042590ffa003fa1381e0493c68a840a0b22c4794c035000f445880b0bc1c8328150fa024369ff3fc8782e82e, 0x24c1582b0000121c94d8560001f40aa0b0a4000098810a2000391e30a00003280b0780f0000b13fa13c003d1400134003d13fe12c000b12c8128000651620841080000e02c0d81b0000259504700000dd184400000c21843, 0x2bc174000072f4170000723bc16c000130fa0542f00f01e001f9033066000328b14e41680006505c0b8000650bc1f40a85d0b20002f21e0b0001f90530a60003e9fe0ae000ec02109412c2684f09c0f02a05045414429116, 0xca9543480016258c2e8000ac1b4258570b01641705a4a60cd2380f3b005d2925d45416cc11787dc9b52c05c0301743008614218c32153044bc02e000016194110220001c804a810c800004abf0c6000058b1284180000b1, 0x3b011cd3b8d63006dc30560da12c2b8530b0164172530b81740f8324b01a4c106a0d61b8378611ee3687a0620e290cc005c000025698710001f40a8650c21840007240c1bc000150bc838370000e4fb03580001659c35000, 0x240231c0ea000399d66fa6ccd938f0e6001dd37e3aa6cdbe87300007421b7c0366880805c000da1ac80d032074160250620d81f05c3980d8003686b20340c81d0580941883607c6c0203b307209cf31b6086111dd3ac, 0x3701fc0000468a1f00000a06c1ec1b0000166583d800014d65b40360f01e8dc0360000259207a00002599878000da1ac8360f06f8db83561e0d8003686b21001f1cc7660e4139e636c1703c0000b80643981b3441d40805c, 0x4cc21d620232a6bd8450007e408c118000e4a20438000261f83f000162518428000141b4258570b00b9298593b067c2e81f064960349822d41ac3706f0c23dc6e0f40c4b61219801040000231a10200004b101000003c07a, 0x3610cec3ac6e4d45c308a0421282584d09e1381f8540a08a82885224c4604608a0001c95088c000f441f83f000028ec1cc33e1b4258570a61602d05905c94c19a4701e2080ba524ba8a82d9822f0fb92c01810a1f8440a1, 0xb80000300a11b06a0e08e3f811c1c0366441fe1504007c81ce61e602c09c2205c3b00340c80d00001cfd88e0000240232e11a0000300a33e0e01b3220fe1f0129be3701001f35a100730f31b03480e413844102064db1a7, 0x45c8949380d0001c813026000179110900000282486d09615c2c02e4a6164cf85d03e0c92c0693045a83586e0de1847b8dc1d01896aa432e21700000a33e0842504b09a13c2703f092141150510a44788c05c0920003929e, 0x4a0800000a0700d83e32204a1fc068206de0f8df1b708eec4169d61000340000a06cc881c19f114034dbb690921b4258570b01682c82e4a60cd2380f0b805d2922a0b6609f72580302143f08812c8e96085f2a0240130f7, 0x86b0dc4880000f0c84500000f0c41b000366699c482d00011c3d1c40400000500d37c11c3d1c40326b0d1880040754e904262c0941a802004000020090040080000a01a6f83d047388064d608034672d87bb106a7583e042, 0x136240110761d23dd793025202705ca64132000588072b6270000130ec1d80007250c26c000720129fc4c800012aec4a80016252c4a0000bc1f4328151a024c003f2090120003f209813000065082104003d10e47a049000, 0xe47d04e8000260d01a0000ca118230001621940f01e0002c4a389c000028030783ae0e43a8250f8680368170962482d8500ae104260487dc1604985a05c94c19a4701e948c117e4b00603009410c1f84aa3a1161dc2f899, 0x961342784e1060782303c0682742822a0aa1444fa610a4280a7916144c0c520a5060298538300001c9478a7000f7c540a600004c1803000004c638a50001c804a97148000098d41440000a85e4082800001331427c003d1, 0xda0c93184b0e01544c8410901682c82e0d224d29a58066608b706a48e1ac0786e0de1847b8da1461884b89c486a10538680ecc20180007be32053800012b384e0001624b84c8000e41c0380000141d41287c3402641089c, 0xaa2642c82e0d294d2c1820d41ac3706f0c23dc6d0e10c42712196d0d00000300a0eb0ae1642e06c2280d8250f86800135e01a7103c1d06910ec101ba6d2cc8ec1d977ae25be0d776aec4421d71220e4e132b0601282e81f, 0x600003407604212c2684f09c1141e0504541442911b22c2901e0000d01b40b84b12416c280577dc1602d02e4a60cd2380f4a46092c0180c02183f08f4742542f94a1200987ba2e44a49c3b0000941740f86d06498c25870, 0x2fc9600c06010c28432063044565790120001f51809c00000dd009500002c0280500001cef8760000258b8680000340135e040760ec9c40f0741a402d0600a9ba0300000281287c01a009af0203881e0dd3323a0d201803c, 0x8341f195c1c0ac238369fc0970882b84112a1602985a0b20b929833138805040120ba07c192580d26083506b0dc1bc308f71b43d031071486600028000f81583684b0ae1602c82e0b494c19a4701e75c0ba524ba8a809182, 0x121582b00071ac70da056000028d79a704e104003807620701100000c070da01c0006ccd4b8d0380000581c0240000300a01a009af0200601a0d31ac3661e1c79ba036cc9c00100ec758eb9a705add002ba7340095b6bac, 0x4c3dd1722524e1580000957c1c40005e0ca1f40ac090ca001efa670d40000300a024088eb0780821d9c7056036e3c2b0000140182b1b485606dbfb18834df0e741c84e254472070c8158000070c81900000c84219000004, 0x34f06813c1c35423a1106400a0000500d004d78100300d06980285604ad95ab1a7004000050120f80c42b1d50560a44905b0a007c3686a7dc139080570ca1681725306691c07a523049600c06010c1f84f23a0e217cae890, 0xf07982001c00a091c7b868870ac181b20ac0483e87f3ac7544e3ba884290d39b66acc441281c00002813b65384095958a400001c4e09c0000322089c00001e2007d0000321f8560010661ec3e0600000500608006c0810f, 0xfc22047a3a584b002f8980f2528483054c83d45283c55c070003df1740f0000b12ae07000004012004008000160680d00000c0280680207cc8ce59e60880703a86803635cec38f032d781e07f0f8108128020000180507a, 0x4865b40e000014d680119f0340701084b09a13c2703f08a141150510a446c8c03c0380003929d0780000500607c7982235a00467c0d0680ea034368170962482d8500aefb82c0930b40b92983348e03d291824b00604281c, 0x33e0682505d03e1b4192630961c02a8990b20b834a534b0608b506b0dc1bc308f71b8384312d44865b421000014008cf81a6b40702505d03e1b4192630961c02a8990b20b834a534b0608b506b0dc1bc308f71b8384312d4, 0x33e0684001c374da42107904212c2684f09c0fc228504541442911b2300f00e000014108cf81a0da05c258920b61402bbee0b01681725306691c07a523049600c0850fc22047a3a58017ca509004c3dd1722524e1e40000a, 0x21f01080b0961342784e07e20c0f0460682742822a0aa1444fa610a4280a7918144bf81e04505e2983900b0000243928c0e40000982f05e000098c608a0005880b28602c0038076235c2104200000c980420000283d002, 0x161b40b84b12416c28057098fb82c0930b40b92983348e03d291824da960b601810a2503f0884cc8e96005f1161dc44890136b09810e904655052af30181b0058007beabd5800c018000060ea018000051be33e0683a87b, 0x12eb5121a7e14e19c0980900200004b0701200009874026000143f20740780000a00c0083d87c04a67c0d00d0ea06c0e38f35aed4400680f40a81c83e37cca0ec1ba0841d9de9c26c30ae1642e06c22a1db7c10824507b55, 0x341a04007b0f80940080d0f40a81c81c71e83cd6bb507c6e8df0426f8ca21d876108761de891384d840584a0ba07c368324c612c380551320782405a0b20b8348934a6960199822d45b92386b01e1b8378611ee37051862, 0x140083d99f01a2003401a00272ce203e6506f8d1a0f092170368170962482d8500aefb82c05a05c94c19a4701e948c12580302143f08812c8e96085f2a0240130f745c89493801000018050758570b21703611406c0119f, 0x3b067c048210961342784e07e1502822a0a2148931181180240000a3b075c3d87c04a67c368170962482d8500ae14df70580b40b92983348e03d2925d3045f92c01810a1f8440a14cc21d620232b2bdc04800008cb402000, 0x260000500d012064100010041ec3e0256a2d84d380b000018050010041ec3e02533e034d61b33641e03d38f34806c02b28008040dd41a34eda41141c04ed843b08e3540b4fe422758db44a8090120000484a1040240000a, 0xf60244081b0267986bb860260000300a0260083d8091030ae0d41c11c7f00d1e50387bc0dbb576314c3b45212b09d0381300001e2681c00001e2501a000028030020f60244081b01a06410012002754e787870a72cd303e, 0x4a61642e81f064960349822d41ac3706f0c23dc780dc0c4b5d2197b0440021100e01c0000300a0160083d8091030ae0d41c11c7f00d80d0320800087c04a7380f34b8446d02038f34c0840000a39c7081c81e00002803002, 0x6691c0782202e9491505b304fb92c01810a1f84409e474b0c2f95d1200987ba2e44a49c0080000c028048120160083d8810370ae0d41c11c7f01080e3840e40681904009cdd99f0021e0e583e34cdf01b86d09615c2c02e, 0x4000050060041ec3e0250122061581b835070471fc01604c1080101cdc0e10010000180500b0041ec0488185706a0e08e3f806c068190400480099f042038e103904e6ec3c1cb07c699be0370da12c2b8580b416417253, 0x8541cc0b2070806dcd1b49026000050010120340c9ca3561e03d20f3481a007000014d799407b01a0000080a0120e00e80b0fe6b9a4b4f39e0240000a644d643d80b000004e182069ed7c011a603a0240000a0020481c1ab, 0x71010c0f37c02000001810006001cac22020000030010141fc0d8751f0040209af02209c3b1a2700100db80e000018050010120640680e07004c3f81b0ea6c8d234f08e7180480000c0281242b835070471fc0120340c838, 0x4a60cd2380f0ec05d2922a0b6609f72580302140887e1102796223a5862602f95d12099077007026054000150bcad4098007be01c5e8070002c4b08110000180500101ce3cd9819368090d4c2b835070471fc0061fce31d9, 0x3049600c0600222183f09e0e218d1d15d13017d3209000e3b809807000028048370da12c2b8580b20b9298150ba07c192580d2608b506b0dc1bc308f71e0370312d74865ec0a8000140240300106e1b4258570b01641705a, 0x14a3b8082af00e001ef8bb020000050060020e00702485706a0e08e3f8e3cd487f8546cc9901902011cdc1be08081c0b37c08673c3b31602a0b01287c0560a44905b0a007c3686a7dc139080570ca1681725306691c07a52, 0x1c091c7c2b35306a0e08e3f800c0388003a754dc01961edf00f01640e1001a87c04addccf8490b81b40b84b12416c280577dc1604985a05c94c19a4701e948c12580302144a07e1102596023a58222c3b85f2a0c0848264, 0xfc26844266136b08119562a6be12c86630211008800023148088008a915e2b011000004050060710a83f8070206b8eb1d5370075dd08d03205a0d1a3838100472070c801c000011001e0d7010000028030090020e03fc2a, 0x620500380000c0280480100e7283d1be0801fc091a40ea06e21c2b0601583e89c8851600d1e50387bc0881e0d01e01537407267c1d83d6aa1b44905b0a007c25bee0ae1302c05a05c94c19a4701e9492e9824da9600c085, 0xb024c2d02e4a60cd2380f4a4974c126d4b0060428940fc268442c04cc8e84dac20ee2242f8232a6c08482f814a3a43600c0060000080b01a080e1b16652008d301d026000009ca0f80c40a011000004050073940441287c, 0x3941e006820386048011b371ee2402876374e00048000140040480600e02ce50130280120d41c11c7f0088250f0034101c30ea1a00e81b3b20a80900271e111ba03935267c1d83d006d54368920b61400f9c2096fb82b84c, 0x11d06a0e00400109dcf20700e0000500100c01c0680b386080e50780220940981400906a0e08e3f800c049d63aaee80638034c1021101e744d44d38030000040480300e02ce50130281e00693f0100300000101400c0380b, 0x48e3dc2c2b36671a0d01908f070e79be11cdf0201fc84e81c0200000c00c05001008758eab801f06cc9901b032021c29d00f670c23b593700200000a0060040301035c6c8eb1d50f41fc0cbba34c02c099c300e050fe004, 0xc0260e0060000240341a01800004c2b0120000480a00c06c058000081d4048000081a00400000820002800014004018040240e0011b3394e3c3c07a00a690dd00d70070c3b3bd00800001806014004020080f07280580e, 0x4000010053ac02c0000101600dc28080000300080838c004000090041fc06000008034048000040100e8040000280080501002c01806070008e53850f470ce900d6f86fa1384040e008000063f80180000611c0180000c, 0x200080201268c008000080280c8020000040180600401c00800016009dd002000008029d5]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2
private theorem chk_0 : checkSymLeaf 1581345 1755936 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1014 104 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1755936 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,5,6],[1,0,3,2,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 511776) = true := by decide
private def ptags_1 : List Nat := [0x526710005e4710005a4710005a2710, 0x5aa710005e8710005e671000566710, 0x5e4810005a4810005e2810005a2810, 0x5e8810005e68100056681000526810, 0x526910005e4910005a4910005aa810, 0x5e891000568910005e691000566910, 0x5a2618005e931000569310005aa910, 0x568618005e4618005a4618005e2618, 0x5e2818005a2818005aa618005e8618, 0x568818005e6818005e4818005a4818, 0x5e2918005a2918005aa818005e8818, 0x5e691800566918005e4918005a4918, 0x5e931800569318005aa91800568918, 0x5e4520005a4520005e2520005a2520, 0x5aa520005e8520005e652000566520, 0x5a292000566720005e2720005a2720, 0x566920005e4920005a4920005e2920, 0x5e9320005aa92000568920005e6920, 0x5e4628005a4628005e2628005a2628, 0x568628005e66280056662800526628, 0x5a4828005e2828005a2828005aa628, 0x569328005aa828005e8828005e4828, 0x5a4730005e2730005a2730005e9328, 0x5e8730005e673000566730005e4730, 0x569338005e933000569330005aa730, 0x569348005e934000569340005e9338, 0xb1062010a90620108906201005e9348, 0xb9462010b146201089462010b906201, 0xbd462010ac462010a44620109c46201, 0xb9882010b1882010a9882010bd86201, 0x9c4a2010bd882010bd482010b4c8201, 0xb50a2010b4ca2010ac4a2010a44a201, 0xa44c20109c4c2010bd8a2010bd4a201, 0xbd4c2010b50c2010b4cc2010ac4c201, 0xaca22010a4a220109ca22010bd8c201, 0xb5083010b4c83010ac8830109c88301, 0xa1ca301099ca301091ca3010bd88301, 0xb4ca3010b9ca3010b1ca3010a9ca301, 0xa48e3010bd8a3010bd4a3010b50a301, 0xa4a230109ca23010bd8e3010ac8e301, 0xb20c4010aa0c4010920c4010aca2301, 0xbd8c4010bd4c4010b4cc4010ba0c401, 0xb4d04010ac904010a49040109c90401, 0x9a4e5010924e5010bd904010b510401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010bd4e5010b50e50109c8e501, 0x9c925010ac525010a45250109c52501, 0xbd525010b5125010b4d25010a492501, 0xaca25010a4a250109ca25010bd92501, 0xb2506010aa506010a25060109250601, 0xb5106010b4d06010ac906010ba50601, 0xa45260109c526010bd906010bd50601, 0xb5126010b4d26010ac926010ac52601, 0xa4a260109ca26010bd926010bd52601, 0xb25070109a50701092507010aca2601, 0xac907010a49070109c907010ba50701, 0xbd907010bd507010b5107010b4d0701, 0xb4d27010ac927010a49270109c92701, 0x9ca27010bd927010bd527010b512701, 0xa49280109c928010aca27010a4a2701, 0xbd928010bd528010b4d28010ac92801, 0x9ca29010aca28010a4a280109ca2801, 0xc000000040aca29010a4a2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x564000005540000033400000224, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x774000005fc000005ec000005dc, 0x8dc000008c4000008a400000894, 0x994000009140000090c000008ec, 0xcd400000bb400000abc00000ab4, 0xd0c00000cfc00000ce400000cdc, 0xefc00000ef400000dd4]
private def c_1_0 : List Nat := [0x8d46e38c23b28caec331b410e173b000d5178c464dca7670f8489e61800d5178c466351b8e1889cd043ae4f81461001f0f97d1a118006130d885845801f716351a8008a45a30348a, 0x3f28d4ed04385cec003545e31193b8f4dc8a3118d12a7098f9929e1229c006a3bc5e31198d46e387651b3d0a685d340a076001a90c156990238cf51800d46f8bc6232771e9ba6d37, 0x8c464dc8a3b100567752048320b62b68fc024b15deea3540f8829e64890ec008b9b9164c2ead13c2c51800d5178c466351b373f1fa8a464da38129bc0204778211c8505832386476, 0x8342a0f09841d401173722858754f008ea00351bd166c1bc5e31191eb70a8a237228ea2c75b58ba7500278ea033a801eaf67b9994e00353222f188ca29165405accee3d51800d517, 0x438188003545e31198d46e38853f1889cd05c9a186005334c8aa6001a947178c46514751f00cf075001a9acc88bc62331a8d9b9f8fd4522e16a7119d5191c09c0204788210e0aa2, 0x7e3f514d63ab6826893c0f882438e402050482c1988b34f3d448e066979a6451823486002f189d0d0341780117089f8aef5001a8ecd68ba2946756d04cf04144b2231191ea998611, 0x3545e31193722c3a5b4f25c7a4c48a88705e001a887178c466351b8e1158663682102e45001aa2f188cc6a371c3b34d06680ab51747e429408a00351d991173728d4e238c466351b, 0x3b32146a71190c8a5e46b5da683261a02ad43f214a07d5886cc0705a0b086003b28d91173729c46432f114c68d6a234006831c5cdc8b6c21098173f2149c7c5806cbe705a0b11a00, 0x351762f188c8f8dcc86a08cc0e91ea44421f4e08400975a0b16000351d9471745358ea416d1e0268d001a8871737228802b229dd480b6d3c404f54b1d8006a20048ee450045cdc8b, 0x5195480ce3b82d86003545d14b120b5880123bac4006a8bc62328a541e07a4009bad62003545e3119450f94a7801818180f6f180006a8b9b9148b262c0ba21201dd481205b684200, 0x60940aec73a800d4438b9b91460582c586f16d1d4802b3ba91ea024b198006a8bc62326e7e3f6010281a0dae4345084c0b058b0de2f06d198eacb200aceef50125842003545d148b, 0x3722cecc851a9c468d2f084c6d46c210981860304aec779938487c3806c300016060e018001aa2e6e4522dae831099898b02e9d480453ba91b40b108022e8321b21a614349f508c0, 0x45c5d1418374da6f188cc6a371c92c9a4f2894caa564c6408d471e8fc8644435dad1823e2e95e46f31e091223c0015c78ab1e000d4430c45e31198d46e38d15dae9a050108008717, 0x108f024c241b3c287d4394030003508486188bc62331a8dc71a2bb1e358d2d35c9387800350f1171745060dd369bc62331a8dc724b2693ca2532a9593086d15d9d4d24e5c8f0006a, 0x5c9f1a2850a90c006a8bc62331a8dc7086d1429a02eb93e96086003545e31198d46e38211e05172cf2710c01173e20c9c3c0045cfa8428084006a8bc62331a8da288618462ee38d1, 0x8ba28806e159b024188c46516452d25896c569064c61d2da788a003522018c952904c6003545d1440370acd8120c22db285258652c5c0439c8a003545e31198d46e38435d340b050, 0x1acf4312424072002c0e5326b188bc006a3645d141828a5804da05c62325a108f0361a30b9c866e73011ca20630355844359e85e3e49ac07420001413220359d0883447880006a, 0x2ab755c3e0a000d441162441a00350622f188c9b91443200acd812229452c5a01184423c6d39c341b0588028e5020bd580d56918d67a188f928b01d810002f4c0e48c90198d0e82f, 0x944a6552b0922c966f0f0c84095119f95c3e6eb902661411319a053e1e47405000141c156d81400472123840003545c087e0c462326e4522c802b229b02419591852c4b6282c1ac0, 0x8cc6a366e4522c087e0a2326cbb8e04a6f259349e5129954ac966f19014489a07165727c0a81000040a2ee2e7e5d1f42e0e001a8288c022ec3117451ba6d378c466351b8e4964d27, 0x5289028006cb5db06207000d4040c45e31193722cf81a0aaf896050716838dc2a288bc385281400846cb5cc40e00061164b0245cdc5553a8848371c244da2307bc80a00350622f18, 0x3501031178c466351b37229160e8e474b4b08facdb83e2dc80a8789128807230a80008188b9b916052c9f42ebf25838381402800d4184592c09178c464dc5a6e1514ea22f0dc7091, 0x2e05c34ae1f105184309add040802800d5178c464dcfc7e860088b0a92d665a8040a065c60a2848700604db41a001aa2f188c9b9f8fd0c011665a8040a068a119bc1611043802e00, 0x81c10a23c30884b9050d86898603c10470206ec193a221795876aa100017e99188bc00b46e95440003545e3119023707a6e0d2c15c3e0d000d4040c45e31194522c0a1525acd823d, 0x2800d4208b814fc4302060dcfc7ec62328a45acc7a5a804090a0e818f042230d9bc1a0b60930f0c91c090e82f2b0ed541b001aa2e053f10c0818373f1fb188ca2db85a804090a0e, 0x8040a063d4522c8615208b01a6d1184c34ae6d1541a00350622f188c81028b32d0380a8b60931aa3c30981d415000622e6e4592c1c150e05028000c45d16053f080364b28950aeca, 0x508cc2800353f1fa0d00011fc05001a917178c22a32180201428b31e9681c5c069f964bb0b820c21a26354827b0a84db404001ed5c0c0a800d4180205167178c464b40e2e1b9f8fd, 0x2d8f5c82100010d40e53b15441b0a4321b0e87c42225b5a25c5c200007046c8521083600350106c1a52928980e0d00008532aa9c34000a85d2c18001a87a1700010d4350a8013ea0, 0x352b9904016a30620017a5c3a1f0a0bc005b2e8b05e00763b5dc6416000086a5283840210e0752e5b114b2682b99b226423980840135974b44400021a94a14864361c2587aba2111, 0x291757034000114f0c45320a4c1598c5b4024100d2e27778c02c7119802180f139c44e00862282813171b4620002294422f7f491140d0a0783e6d4b974622553b68a42d09b044200, 0x1419c1ecc711fd0c4d03a000e004b8ddc26503271beb63f8a0b09a14001c0ab6f2a47e37004bc140a00084290c450d01826368d0006a0243114140f0854e3316a31b4403ba915002, 0x7800420f0501d1407000100e0e108314ec55104c3614168cd8249038000e0e109e0da200e898280f00010d4211a035fc2f0e2a0f0350522818a71189190971580d18221686c243d, 0x88c4a262c0700cba1e382244ca78a105ac4016a9042f119064e62800044547310800d4040383c1afe0e06c7d34114cc56419930591302908000975809263300d800d50c964d47cb0, 0x20cc9e930118ac0004350800e0f450521b0e87c40503e888b01c032e9c19241172305400352d12e411723050003501c4014142d12e41172304000021a80e0f104361d0f88051143e, 0x5806c3a8c9b0882737101492c822d0f424a61182022e304001028831139a8be3488c00ce721684000350100e0f100a81afe7f872022b818f84697670740e00021a81afe9a08a662b, 0x88801000021a896355206c400002150a4a70d800d4080a0a01e8a1f0b006074b208041100010d40f45035fc081f4d0442c999040732384c03a2464820000435035fc0f4501d6897, 0x98498201001a8340707a58de1b00a28043d4d820b4a45402c3a5b6d2d06220000680e0f37a5a582c450083600021a840350d839484907800086a0d03c101486c38510f1f442220e, 0x5388000042986c0004350d8340035012488a36049fc0d0a03816a72903c6c5348a943e130026d822e0780002af04000081a038201e964d9bc36014500840fe07034281f529e04cda, 0x3c0984e0377ad060163884c002811088001848a5c4413000200a0d0a04c401048a5c4410000200a0d0a03a481f172d19222131e04ede32b7c202939040006a1f088001a48ab83626, 0x100a048032e8a4a2856a864480040b003229001a882240002c44a7118000a0d0a0383d2445060d8102e258260b1129c26000214844000c040d80506852488a07081b8120987c44ae, 0x450383c13161712c153608c48915700c4c03000141a1407078262c2e2582a6c9222846dc0908122ae0f9e04e0377ad060163880c0005068501c1e098b0b8960a9b2488a11b70248c, 0x5fb4cd006000056a2000490be06418180003922283c0b1032010120f00007244502c40a40984918200000816dc10000060506850ee1537895901316a303c00351002600028342924, 0x57816001bc0e690b040fe590800002bd08000060506850102c031dc2a180b8b56606000b0101e5380c0a0d0a491140e0932044b30b8400e210d06c62a86ebcc3e6d03080b24f, 0x70080a12642cc44030001a488a070083ca7018141a8c08290449659885e2320c9cc0a000a84d6610000183ca7018141a14071dc2a6f0386836a52e87dba6d18a3026100b34c9e0e, 0xd01550050000524010029e5e0b4502c000302290442397a280800021240800050552c18960b11402060000c0705000061a029e14a0a0da294e0c03000084a02802488a018794e06, 0x9bc020000828d8020003002010000c14060200536114b0200a02542283b15008000604008152cb30e0b428010000cb52c16228040500011480b04a2824b3010040a07078040003, 0x4010a804000a]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 666115 511776 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 201 46 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 511776 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,4,2,3,1,6,5],[0,4,3,2,1,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 521376) = true := by decide
private def ptags_2 : List Nat := [0x6604b0002e04b0006504b0004d04b, 0x5e2b50005a2b500003a14b0005614b, 0x5e8b50005a8b5000526b5000564b50, 0x5a9358005e9350005a9350005aab50, 0x5e4d6000564d60005a2d60005e9358, 0x5a8d60005e6d60005a6d6000526d60, 0x5e2e60005a2e60005aad60005e8d60, 0x5a6e6000526e60005e4e6000564e60, 0x5a9360005aae60005a8e60005e6e60, 0x5e4f6800564f68005a2f68005e9360, 0x5a8f68005e6f68005a6f6800526f68, 0x5e3070005a3070005e9368005a9368, 0x5a707000527070005e507000565070, 0x5e9370005a9370005a9070005e7070, 0x5e507800565078005e3078005a3078, 0x5a9078005e7078005a707800527078, 0x5e9380005a9380005e9378005a9378, 0x529020004a902000429020003a902, 0x431020003b1020006a90200062902, 0x6b10200063102000531020004b102, 0x421820003a1820006e1020004b902, 0x6a18200062182000521820004a182, 0x531820004b182000431820003b182, 0x4c1820004b9820006b18200063182, 0x4aa0200042a020006e18200064182, 0x4ba020006aa0200062a0200052a02, 0x4ba820006e2020004c20200053a02, 0x6e282000642820004c28200053a82, 0x5cb820004c3820006e3020004c302, 0x5a90a0005290a0004a90a0004290a, 0x4b10a0004310a0006a90a0006290a, 0x4c10a0006b10a0006310a0005310a, 0x3a18a0006e10a0005d10a0005410a, 0x5a18a0005218a0004a18a0004218a, 0x4b18a0004318a0006a18a0006218a, 0x6b18a0006318a0005b18a0005318a, 0x42a0a0005c98a0005418a0004c18a, 0x62a0a0005aa0a00052a0a0004aa0a, 0x6420a0005420a0004c20a0006aa0a, 0x4c28a0006e20a0005d20a0005ca0a, 0x6e28a0005d28a0005ca8a0005428a, 0x5d30a0005cb0a0005430a0004c30a, 0x53b120006e2920004c38a0006e30a, 0x5cb92000543920004c3920006e312, 0x6e21a0005d21a00053a1a0005d392, 0x6e2a20005d2a20004c39a0006e31a, 0x5d3a20005cba2000543a20004c3a2, 0x5d3b2000543b20004c3b20004c3aa, 0x11240000110c0000110400000ff4, 0x132400001164000011540000113c, 0x1984000018740000176400001544, 0x2424000019b4000019a40000198c, 0x253c000025340000243c0000242c, 0x264c000025640000255c0000254c, 0x268c0000267c000026740000266c]
private def c_2_0 : List Nat := [0x7200353f67d1000e0ad00f6b66d186d2507221dd6b007c763edd00868c35d2000e5766d00f6b0a2ad176d1002a16955221d100d00e0e00d0d10ad20a00d0d1d1, 0x580a0076720ed00f7c2a622b174a620076720ed00f70492b16627c00720e0ad00f7c7686702b3f5e76000a76720e2add5d86006b0e0ad00f868c34724fd12076, 0x72000a64a0a233a5a73b6b00c153840862004bcb4b000e0773520dd8d90e00090f5200d3d40f00d3d509090007cc0700d00a0a000f0a0e6b7276629520521721, 0xa784005a8b525a00bbbc3784000a3d295b7c0087560b76000a6b3d5ba5a772379d9a316b0072566b41423db8a5a7389d9a3172002d2e29b4a0a230b543a5a73b, 0x37860b88562e69b52f69000a07740d7352100ba24e44a5a73b88009b811d8600d71d1d000a07740d73524b643747849e97882f100ba056272d152e5a4eb53b44, 0xdadb6b000a07740d73524b100b0501484e626b767ca0a26991932769000a077352100b484e4b740d0105626b767ca0722d6969000a840773520f740dd64b64, 0x25ad2e000a2d2e154d4443b52e0009540f090085540909000a0773520f740dd60e697781827d6b728492867c6469000a3833375b2d2eb48600dc1384009e8672, 0x3d4d2425ab8100a1a381276b8e4c3b7b007b4c524c00dc2781000a095a922ea8319e973ba15464552972000a1f3837474142b854000a2e555b864443967c4724, 0xa27912915472700726b75278e4c3b27006bda846b0078a24142299313802425ab72000a6907740d0e7352727b8154769b9e2ea6a8312e000a55644142298d, 0x2e100b01559d9a1d4c8031242515a75c4443ad01000a077352740d2e10050b0162690e276d651f5180c2c36bc4c7c5c601000a2e106907740d0e735254762727, 0xa9a5564aa02242505494f3ea50e080f7f8a321d002b177a0f000a4b68070e00575d2f07002a164905000a020400040252cfcccdce02000a077374520f0dd669, 0x80310e073bcf0700cccdce3b000a4d575d61dd43496f222e2313bcb30729bfc0b73b07000a552d276649222e231ab331001bb0b1242e00c81b1b0064552a2700, 0x183796650c5414908ad237007a7f3f540038338d5c0c8a99143f7f37001d37344f2e23181ab31a000a4d1d472d2a6649372e231ab32d00575d341d000a64551d, 0x484e4065002016572a000aaa021d3e2aa03b08cf7a7f033c5903005a3544a60c8a992859002a6c2639592a002a3e5b2a000a07024d47801d2d911a66dd414f, 0x9607000a4d5b24154f878d1f36315703000a07372425494f035ba5027a7f3c63a0320f8a020063945263000a2a02651f1587560c02000a024f49650c7d774065, 0xa3d4364474f5d332087662c03000102100302000a030747153181575d963e224903000a0747031d1a66413e964f33188d15000a0324494f3e43648d1f1d2c, 0x1518417c3d661a2e1b23051dafb30e133b61cf0500664936165d1d000a4d1a000a5518000a641500777d0303000a034d5b072a1664575d7c36870300494f4007, 0x911f00425499211d001a13802d4254919914d29007000305070500071a133d07000a47130007042a200e9166573d44332ca0560c7f9021289907000a5b0e0007, 0x189a4142297a990b1e8005005c0b66497016240c5d7a991cacaf2f1eb90b001cc81c0004071d0ea52a4941a01f7f7a3c07001da01f7f7a3c591d00218a991728, 0x1f0075a0142b9124007f7a228a23a0542b0e22003c285a230035a5323c632200159a070b547fa5321d001c1eaf0b0018158a992b07000102031004054e0c0715, 0x5203cc0805901c15180c0f1eae1000050c321e4c05000a6a0c0021351a05000a730300010402031005480c1d221f0b21091a803514900200228a99241f282d91, 0x3cc08057a7f2310542b0e1f000a6e10000104025203cc08058a9907101d28144605002d1710000104025203cc081c059010212dae1d1405000a601d00010402, 0xcc0803000cb952cf303b4b02000104025203cc08057f7a1f8a2224323c6301000abe713052c153cf3b24000104025203cc081f8a057f543515220001040252, 0x221ecc085024000a5122000a271f00898f2f0500011815a9903e2ba4040004020200354415023f324cbf1e304a7a6202001a2432633c023821ba4a7a30034b04, 0xcb9d3529c9acf113b064b052f1f0d241b220400798f1624004f7e0d0d0018022450271c1c0002505e1e17ae270003624b242400011802051f98791b2f16a9ae, 0x202198502603451b000a5f0a0038ba090212cc08505e2114ae1600014b22450516061200ae22cc08505e14110001c2c9ca0605120d007e79390600010218041c, 0x190b090009020d16ae221ecc08501600010d022150034b451205060a1b1600380209ba0d11215003164b09000138ba0d02091121500345160a051b0616000102, 0x62620980500120d0400040e09021c0cb9520dcf123b02000915040e1a02900f0200041a0209217f090001020409a97f342198133e040038020916c162b2505e, 0x600025e672b0b0006090d22113b1d52cf090006c1c8b611090006505e251709c1c8b6af14060017250d05af3b141d52cf0900036204050600010d184b0a4505, 0x50003028a040003040503000ac10d0522050002030e1806cc3b085867d1231052cf04000206035867232b10bd523acf4b3b030003620403000613090b036204, 0x105043f0100070103a9010008060220020007017e0800040206340700040e040004052b130704000103060204172083070003020702000302019f0600030299, 0x201130100]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 1581345 521376 autsM_0 autsA_0 autsB_2 specs_2 [] 8 8 255 63 200 29 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 521376 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,5,6],[0,3,4,2,1,5,6],[0,4,3,1,2,5,6],[0,4,3,2,1,5,6],[6,1,2,3,4,5,0],[6,1,2,4,3,5,0],[6,2,1,3,4,5,0],[6,2,1,4,3,5,0],[6,3,4,1,2,5,0],[6,3,4,2,1,5,0],[6,4,3,1,2,5,0],[6,4,3,2,1,5,0]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 63920) = true := by decide
private def ptags_3 : List Nat := [0x6c66300047063000270630003b04b, 0x566b5000526b50005e2b5000074663, 0x5a9350005ab25000566c5000526c50, 0x5a8f58005a4f58005e2f58005ab350, 0x5ab358005a9358005ab258005aaf58, 0x5ab260005a9260005a5060005e3060, 0x5e2f68005e2e68005ab360005a9360, 0x5ab368005a9368005ab268005a9268, 0x5ab270005a9270005a5070005e3070, 0x5ab278005a9278005ab370005a9370, 0x5ab280005a9280005ab378005a9378, 0x4398200063182005ab380005a9380, 0x3b28200063a0200062a0200063982, 0x43a82000632820005328200043282, 0x6190a0005d3820004c38200063a82, 0x5b90a0004b90a0004390a0006990a, 0x5d38a0004c38a0005d30a0006b18a, 0x6cc120005d2920006aa120006e192, 0x6dd1a0006cc1a0005d39a0006dd12, 0x6dd220006cc220005d3a20004c3a2, 0x6dd2a0006cc2a0005d3aa0005d32a, 0xff40006dd320006cc320005d3b2, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x110400001084000010740000105c, 0x114c0000113c0000112c00001114, 0x168c000016740000166c00001664, 0x16e4000016d4000016bc000016ac, 0x19d4000019bc000019a400001994, 0x1dc400001a1400001a04000019f4, 0x1edc00001ed400001ddc00001dcc, 0x242400002314000020f400001eec, 0x265c0000264c00002534]
private def c_3_0 : List Nat := [0x603d41150e000b71393472737475763b387734002728523b000c06333b33000d23244e3b004d25264e0d00060b0c000b3a0c0d3b0b000b800b00648182068306, 0x1b04000d37562222002d2e575515220037320d0d002b2c5557220d21244f250d005024264f240029272854290053292a542900152146380058595b5d5e5f0e1c, 0x4c1f001d1e4c21000e64301d1e4a1b007b7c0e7d430e007f7e7b0708440e000d373205210e0d002423254f0e00562d2e570500340b595b5e5f0e603829220405, 0x427a0b0010421214430b00583e6305000b3404656667680d291f1c2f1915050400052b2c570500451919002048191a49190017184920001b1c1f1f00214b1f20, 0xa3c3f14134401000c06580e02291f0b35272807013a474017083c430f080006580e3a78073f090a4707007807084407000c2f2b2c163c0b0b000b3651781179, 0x50005026a070001066905000258040001021b020002011d1e4a0300010c06310200330101000c0604585a5c030e025e0d3a5f29611f62050b35272807010818, 0x302010630010003027002000407026f02000533046e04000506016d05000433056c05000502076b]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 666115 63920 autsM_0 autsA_1 autsB_3 specs_3 [] 8 8 255 63 55 32 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 63920 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_0 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_1 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_2 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_3 G hModel
