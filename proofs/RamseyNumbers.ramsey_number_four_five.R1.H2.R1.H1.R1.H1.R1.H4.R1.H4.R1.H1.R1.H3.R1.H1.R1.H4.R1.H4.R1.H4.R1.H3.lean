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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 746529) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 1581345) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,5,2,3,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 783988) = true := by decide
private def ptags_0 : List Nat := [0x5704b0003704b0004f04b0002f04b, 0x1f14b0006d04b0005d04b0006b04b, 0x5714b0003714b0004f14b0002f14b, 0x5247100007a64b0005744b0006b14b, 0x5e6710005a671000526710005e4710, 0x5ea710005aa710005a871000568710, 0x5a681000526810005e4810004e4810, 0x5aa810005a881000568810005e6810, 0x524910004e4910005e2910005ea810, 0x5e6910005a691000526910005e4910, 0x5ea910005aa910005a891000568910, 0x5e721000527210005a6f10005a6c10, 0x5a261800562618005ab410005a9310, 0x5e461800524618004e4618005e2618, 0x568618005e6618005a661800526618, 0x562818005ea618005aa618005a8618, 0x524818004e4818005e2818005a2818, 0x568818005e6818005a6818005e4818, 0x562918005ea818005aa818005a8818, 0x5a691800526918005e2918005a2918, 0x5aa918005a891800568918005e6918, 0x527218005eb118005ab118005ea918, 0x562520005ab418005a9318005e7218, 0x5a652000526520005e2520005a2520, 0x5a272000562720005a8520005e6520, 0x568720005a6720005e4720005e2720, 0x5e2920005a292000562920005a8720, 0x5a892000568920005a692000524920, 0x5eb120005ab120005a2f20005a6c20, 0x562628005a9320005e722000527220, 0x524628004e4628005e2628005a2628, 0x5e6628005a662800526628005e4628, 0x5ea628005aa628005a862800568628, 0x4e4828005e2828005a282800562828, 0x5e6828005a682800526828005e4828, 0x5ea828005aa828005a882800568828, 0x5e3028005a3028005e2f28005a2f28, 0x5e722800527228005eb128005ab128, 0x5a273000562730005ab428005a9328, 0x5e473000524730004e4730005e2730, 0x568730005e6730005a673000526730, 0x5a2f30005ea730005aa730005a8730, 0x527230005eb130005ab130005a3030, 0x562e38005ab430005a9330005e7230, 0x5e3038005a3038005e2f38005a2f38, 0x5ab438005e7238005eb138005ab138, 0x5ab140005e3040005e2f4000562e40, 0x5a9340005e724000527240005eb140, 0x5a3048005e2f48005a2f48005ab440, 0x527248005eb148005ab148005e3048, 0x4e4b50005ab448005a9348005e7248, 0x5a6b5000526b50005e4b5000524b50, 0x5aab50005a8b5000568b50005e6b50, 0x524c50004e4c5000562c50005eab50, 0x5e6c50005a6c5000526c50005e4c50, 0x5eac50005aac50005a8c5000568c50, 0x5e725000527250005eb150005ab150, 0x5e2f58005a2f58005ab450005a9350, 0x526f58005e4f5800524f58004e4f58, 0x5a8f5800568f58005e6f58005a6f58, 0x5eb158005ab158005eaf58005aaf58, 0x5ab458005a9358005e725800527258, 0x4e5060005e3060005a306000563060, 0x5a706000527060005e506000525060, 0x5ab160005a906000569060005e7060, 0x5a9360005e726000527260005eb160, 0x5e2e68005a2e6800562e68005ab460, 0x526e68005e4e6800524e68004e4e68, 0x5eae6800568e68005e6e68005a6e68, 0x4e4f68005e2f68005a2f6800562f68, 0x5a6f6800526f68005e4f6800524f68, 0x5ab168005a8f6800568f68005e6f68, 0x5a9368005e726800527268005eb168, 0x5e3070005a307000563070005ab468, 0x527070005e507000525070004e5070, 0x5a907000569070005e7070005a7070, 0x5e727000527270005eb170005ab170, 0x5eb178005ab178005ab470005a9370, 0x5ab478005a9378005e727800527278, 0x5e728000527280005eb180005ab180, 0xb1062010a90620108906201005a9380, 0xb1462010a946201089462010b906201, 0xa44620109c46201094462010b946201, 0xa9882010a188201089882010bd06201, 0xb4882010ac882010b9882010b188201, 0x9c4a2010944a2010bd882010acc8201, 0xacca2010b48a2010ac8a2010a44a201, 0x9c4c2010944c2010bd8a2010bd0a201, 0xaccc2010b48c2010ac8c2010a44c201, 0xb4883010ac883010bd8c2010bd0c201, 0x99ca3010bd883010bd083010acc8301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd8a3010bd0a3010acca3010b48a301, 0xacce3010a44e30109c4e3010944e301, 0xa20c40109a0c4010bd8e3010bd0e301, 0xac8c4010ba0c4010b20c4010aa0c401, 0xac904010bd8c4010bd0c4010accc401, 0xbd904010bd104010acd04010b490401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010b48e5010ac8e5010ba4e501, 0x9c52501094525010bd8e5010bd0e501, 0xacd25010b4925010ac925010a452501, 0x9a5060108a506010bd925010bd12501, 0xba506010b2506010aa506010a250601, 0xacd06010b4906010a45060109c50601, 0x9c52601094526010bd906010bd10601, 0xacd26010b4926010ac926010a452601, 0x9a5070108a507010bd926010bd12601, 0xba507010b2507010aa507010a250701, 0xac907010a45070109c5070109450701, 0xacd27010bd907010acd07010b490701, 0x9c52801094528010bd927010bd12701, 0xbd128010acd28010b4928010a452801, 0xac1e9290ac1e7290a3d84110bd92801, 0x3b1820ac1e8390bd9c8390ac1e931, 0x5b182000531820004b18200043182, 0x4b982000439820006b18200063182, 0x5c982000641820005c18200053982, 0x42a020003aa020006e1820006d182, 0x62a020005aa0200052a020004aa02, 0x53a020004ba0200043a020006aa02, 0x6d2020005ca02000642020005c202, 0x4b282000432820003b2820006e202, 0x6b282000632820005b28200053282, 0x5c28200053a820004ba8200043a82, 0x6e2820006d2820005ca8200064282, 0x6d3020005cb02000643020005c302, 0x4990a0004190a0003990a0006e302, 0x6990a0006190a0005990a0005190a, 0x5210a0004a10a0004210a0003a10a, 0x4390a0006a10a0006210a0005a10a, 0x5c90a0005c10a0005390a0004b90a, 0x4b18a0004318a0006e10a0006d10a, 0x6b18a0006318a0005b18a0005318a, 0x5c18a0005398a0004b98a0004398a, 0x6e18a0006d18a0005c98a0006418a, 0x5c20a00053a0a0004ba0a00043a0a, 0x6e20a0006d20a0005ca0a0006420a, 0x6d30a0005cb0a0006430a0005c30a, 0x5c992000641920005c1920006e30a, 0x4aa1200042a120006e1920006d192, 0x6aa1200062a120005aa1200052a12, 0x6d2120005ca12000642120005c212, 0x53a920004ba9200043a920006e212, 0x6d2920005ca92000642920005c292, 0x5cb1a0006431a0005c31a0006e292, 0x642a20005c2a20006e31a0006d31a, 0x5c32a0006e2a20006d2a20005caa2, 0x6e32a0006d32a0005cb2a0006432a, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1b4000001a40000019c00000194, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x774000005e4000005dc000005d4, 0x8ac000008a40000089c00000894, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xde400000dd400000d6c00000d64, 0xefc00000ef400000ee400000dec, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x1084000010740000105c00001054, 0x10c4000010b4000010a40000108c, 0x111400001104000010e4000010dc, 0x11440000113c000011340000112c, 0x11740000116c000011540000114c, 0x11a40000119c0000119400001184, 0x11cc000011c4000011bc000011b4, 0x12440000123c00001224000011dc, 0x135c0000134c0000133400001324, 0x139c0000138c000013740000136c, 0x16640000155c0000155400001544, 0x16ac0000168c000016740000166c, 0x1764000016e4000016d4000016bc, 0x17bc0000179c0000178c00001774, 0x17fc000017f4000017e4000017d4, 0x199c00001994000019840000180c, 0x19f4000019d4000019bc000019a4, 0x1a2c00001a1c00001a1400001a04, 0x1cdc00001ccc00001cc400001ba4, 0x1dcc00001dc400001cfc00001cec, 0x1dec00001de400001ddc00001dd4, 0x1e1400001e0c00001dfc00001df4, 0x1e3c00001e2c00001e24]
private def c_0_0 : List Nat := [0xb16c2b0dea002c1be5cc7aafaac6acaaafdaf2bdbf2bfac2abab6af73000b06f97aaaaaf2bdbfabf816ac002f97aab1732a9aaaacbeeafac2aa002c1be5ccb0400aa6aaab2dbb92aeb6aae002ffc0701, 0xbec0048512922fa002bb889e3332f9002b145df0390ce78d127393f94e2c3aadb001ccab0fb416c1ac62e486da002b145df08e0d9b040074a1833ab10020b8e0ebab000b42bcb3abdb3ebf7aaaa001cc, 0x78d0dbb000732dbb9e19baaedba2db002ecbaee8001feb66e5ba6e6b9c00732e6ba2e7b9800732bbb42ceb3eaab1adab6d3e3ed40be6fa810ce3da14bece3335fb7b22339935769e0472db001e476510, 0xb1b0e002fdac70c48df0390ce7393f94e2c3ab0d0011a3ae18c30007313e3ed40bf6fe810f685118489ec764e3bf40048523922fe000ce3920473923bf400732ae816e7baaebbb0e3791d543afc001d4, 0xc4000aba05b930ec4311b1a19aab0e001ccaba05b92f9bb6e8baae7aaac7b26cb8cd3388de4337110030eaba05b92fcaaac6b1ef9b26cb8cf0f43529331cec40004a50d8530f002ae816e4b6efcc36aa, 0x3ed2b82f17001d77d516c5800759f44571500305c1b14002ffc1dd3c4c00b930e78aaec4312c4e2333de34a50d73b1200312abae4c39e2c410e4a933855e333f13002e4c39e27910e4a9cfc480088b0f, 0x9112a369dec74003d4f6c6e274a90e8571c0012b43dd2860d1c6c00c65394e91894dce4ff1a001dd7b129c6400730fb4a2acc6000732e4c39e2c06ae815db74f13c5304c5716399e44a933888f53da2c, 0xc812a88e083f62e4550a8db20002acbfdd38b0eb3d9e194d39c64dc842433551575b20001cc3ed2bab31f0031ec40e9c7319c4000c630cc69f0c730f81cdcab31d43d3246539936314dd089171e00253, 0x355d677d15c8400c7effaf2bdafb1074f204d3214ab2288e08410fd8bd0b45a37c80004aa23821323f6368b915c8800bfdd38b0eb3da537c2224e53293626454d575b210031fbfebcaf6bec41d3ab105, 0x731e1c893a4e13e50252c8c00785d246b22001cc82e273f8f78a22d49f20002ffaf2bdafb1074f1fc80ea3d721ab105c8933938eb45e18c7c0088a0741e2e4550a8db22002ff74d348890c4ca1874a26, 0x43d32c31d286226370d577f1d4653c8c6454231d002a9836ac371e1c8b23468eb5021448a1f764ea36a40c8800aa5294cd344370f73b24830f53da27c9400aa605c80d178722c8d3a3fa3f8f106c9000, 0x3da3489d33c9800731fe816abab6afac0ea3d60dacd0741aac90128c8722002ffad2b2901f34222f481d68b8ddacc00732b2aceb200325c75dd4e53a460e9851404fe53c740073325aa605c720dc8928, 0xabeb0c8a0ec9eb4acb28836b3421398bdf242d2036a378b93c47dcf4fd029491f002b4acaff3a4f67ca3f36ab34222f42e0a8dcd047c0587cdc432acca0007320e815063f60d3db268b128c9c003a4f5, 0x732a9c0aaec1709c3b12bdb0bbd6ddbbaefbd2dcbc6f3bcb12001ccab3123ef12002b143d1aab1f036712001cc4a10f74a1833b0e002e4aba05c3b0178b12c4f17c511fc12b3002ffc7eabab5fe8171d, 0x7b0cc38ce4851d948ae9001ccc2ec08fac2b2ec4b26c5b1ee6001ccaeebcaf705afb0bc5cfbbf6ac4a12bb96ebb9aeaba6e500317ac717002bb469237c0d939238739d443d0c4fe2194cce3aa2cc5c00, 0x775394ea4494cfdc3800732fd7851a4e9d24f9407b25235d388ff0e000d9392384e9ec77529bf400aeebcaf6e57fa05b9b09c3aeb5013f4a6b1469f094ce44e5ddb9400ba5e1391ce7b118bac004693a, 0xc4800732fd7851a4e9387493e50252c880073309c5efd7851a4e9387493e50252c7c007312843d34748e4751dd46317001ccb1abbaf2bd7fa05832c5c270ec2ec0b12c2c38007330e4a10f4d1d2364e4, 0xaf5fe86705afaedc2ee8baae7c2728ab2fd415077853a4e243ca400731284d132c9df04e93893728000d9391dd4e53a912533f72700312aeebcaf6e5b1b0ec16beaff0b7ab1f887224ad0f4d1d278ce4, 0xc272bcb0007332b3ed28ab32b0032b43d344ca183d8f489b2b002ac41507cae1848e003a4f58d2274cf2b000f63d210cac00bff0b7c72a00312b8f07b66dcca6a9abaddb8adeb86dfb8312001ccb66bc, 0x4612248e34419078c72f0030f81cfc419078512248e31c3c00bfde2cb72e0032d8892943614cb400b3ad0b3f2d4a533435e488dce33f2d001cc78f1bc8cd182cfb41e188d11a4e64e94d2acb400c0aae, 0x4e53a5013f94f2e001ccbff05b432cb3acfcbb09c3e3b4a5334d10d73b233460b89cfb3de288b527cb000cbe3b775ce4e53a5013f94e3b001ccc3f1bc8cd182cfb415078623b8d11a4c64f8a0ed8ec00, 0xc02fd7853a7c8d738e347a133c8800ca322c7c00cb2d0c16bcaf6ceb96cfafec67ab1f8872db9400aa70eb972c00312c4f2ac93120032caa605c2725c760cc3f2fcbb1bc912a439cf854cfc9000775ce, 0xb8adeb86dfb82de002a97fb1200312c0700b96e3c1edcca6a9abaddb8adeb86dfb82e5001ccc0700cb2e5bdb0bbbddbbc2f5bc6f4bcaf3b940073301cb305c02e5abb09c7f224a10f4d1d2c9ee500301, 0x7c13a4e24db7c00865d4c65394e8e994e074aa35779083362f86d24b8800c62ac416e0393194e53a94e4e4aae1001cc7853a4e23649931949ee7a53f399fcb8000ca2fdab1e1415074e93890edf002dc, 0x7871f001ccbf71a393237490fc1c003ed2882e383a2fd002ae76ebc8170baf6bfbf1eab1b0d7a80073307c4af0bbf0bb86aeb9e19baaedba2e200312bc2efc26dfb8400b8ede86718b7ee14d132b88e4, 0xc0302c0ee2002e27ab09c3b12bc2efc2f17c8ce475319462e2001eac2722aa70eaf31daf6e6c3800731eac1ef6c2ef5bbef4bc6f3bcb220030db1aaac1f1f7cb1a4614073b07000e3391f3465d94690c, 0x4e4ef90f1d001cc815063f60db963fc66344a5334d320345e145d3874a524fb10001cc4e53a94cfe4a238b9400b96e2bff13cab01c5ebcc12bdc9f1dc42beb8800bff0978b2700302c0f17002e5b8abb, 0x3de1c8ad214f53e92805002ff74dff41f2842d2075a1c3e0d2828d50080536c020020b8110cca000bfdd347dffc420e8160d3de1d42d20829d6870d2c74df01401380d18120b4331d00230491cf4aa35, 0x3ed288e31d00310c76e5c90fdc40004e6e58d52ac9000c663438ce44cd347a31d000d741907c65394ea44c4000b8b2ac0405aa717c17060140073327c06ff47f04c91d37ff068171083b1d3f002874f8, 0xb8400732e2c5005abb17c02e1bdb0bbd6efbd2f0bc6f3bcae200309c4329c64e3392e17a12a7f1cfc610e7fee1001cc4a1f07491a432e1b8400c27104e53ac75f094ce44ab1a93ae17fd0cac729001cc, 0x816abab6afac20cad2b2b45dd7ed393a6407ce0d375088ba2f4832c002a97fa05aaeadabeb0832b4acad138ce4331f37660d3aa0e422144922fca40073128432b1b8800016e2aeeceb42cfc2ee17aadb, 0xc41fecb1218ba0cb8aacaaeadabeb0ad2b2b453e501d0920e07853a8ff1938df37a0ea4aa0e73d084922fcb800732a97fa05c420cb8aabab6afac2b4acad1ac53e503297cb2c4e53a4ce4ecb000aa5fe, 0x1cc016e1aa6d17fa05af30ec26bdcb30bb9ac0b1ac2b16c401400aa5fe816abab6afac2d1c420cad2b2b8aaccb1218bb2ecc0e4381f24e53a90253409d0cb0007853ac64e37a1fc4ab30001ccaa605, 0x3f928ca2383c93a94b0e00310b12e1c3800b85f074917b8400390d9b87284e0d57dae1001cc7c0d98e3284ca24355f645537742544f6e1001394eae57c0fd36644b1000732a9b46bcaf5feb02c4b0ac0, 0x4aa3abad0b8bf30002a97faabab6afac331ad2b2b8ad18fdf238ce4c7df3cc0ea839088ea2f42f30002a97fae2ab0fe41ec1b123fcc400732a97fac6832c5b030bc430e8912642a16cb8007330e4f940, 0xbdef3bd6f4c3400aa6abab6d17fabcabebdac32eb9ae2cc6b4acb30502ebcb332ccd088363f3a6e6002a983a403ab330023a8bd0bcc800aa5feaaeadabeb0cc6b4acae2cc1394e8e99025393a0d4213f, 0xcda36934f944a527513f38ce47f334001cc4e137916543eb3600105366367c138cd400c62ac414d9b8334001ccb9b0dbdb0bbd6eebbef4bc6f3bcb2e001ccb8b18c36acac6da41521bbaef8baf1be2f2, 0x4fcd48af39001384de4fce000b66f0bbf1eb7f1e001cccd318ac6d9bc2efab3364ca363e504cdce47512344a2f7751c4ea45cd800b65f04ea4d949124fdd47f0e3cdc0073318ac6d9bc2efb13344cb35, 0x94940b8243390fcc6606cec00411058f73a001ccb9b2eb66f0bbf0bc6334cd905c7a39499314ca3ab80fa390ce75338ce53a9493f8b0ea335edcb8007ba2d93f399493f94e2c3ab39001393a51c94dd1, 0xc3b3e74b37cdc00390d57520444b3e001cc8d9053e5df8e20bcf53aaaa1993652c8d2935624c8c0082e383a33d001cc4e137c76543e9278df3c001cc499314cb38ceb3b4e53a93b1db12538192acec00, 0x7c93ab131db980073323bbae6bbef0bc6f2bcef4bd6f6cbb10c89ffc8800cbae6c2cd6c8c00cef3c8d9dfc8cd6358007333bb1a363e505c8d28cdd3ab11f0819ff3931ac8c007312877e4d9492981a24, 0x3f24341105c8e0bcb93289323002128b0f8cb8007ba52354fc892434c532ceb23001cc3e5268db22001f07491abe0007313e5031d9493abdc00732e6cbb23bbaefbc2f1bcaf3bd2f5bdaf7c8a06be31f, 0xc4f1a002ffb4301c0b04b3b05c1acfc4f3cc22f7be323c3e3bc6b1b34533c823b00301c0b04c1706c4effb42ceb3f3cbdef8c89eec8d394eae54613f3f64891235416364c513799d539b23003229493f, 0x94cea46615c6800c321848f374fe52850e9cec008b2533ab37003227bb18c8e16caceb355f0cac00c8b23859eeca2184150c8d93179a283532b001cc4852042a4a8d8fa41632c8c00c051fc0f05c1b2b, 0xaa5feb3e0e903334e4ef8fd07b961c4851e8c703001198c50c46a38b9400418fd8fee5b3c00c06ffb423bc6b3cbbef0b3b03c1706c4f088ec00b3acfb3800c6b18bff227bb2b74f0cbe33b3d8d58ad3f, 0xc6b2b951f04f527859d093cd543218c0c00730fe4a238cac00aa60cad31a001ccaa5febff038311fccf064223acc9274c50b7963974617374d47cd393a9197ca153413f40a2bc0c00aa60d8fce9c1800, 0x85a02498e077f41001cc4c90c77e18928d54f616d0000731f09513d49dee85a4f3550c8633f002a97fb3b834f53da0eca0fd3fa2ccf800aa50641e0e910eacec00732a97faabab6afac3034e137456b2, 0x4f94094b3e00303aa5fecfb2b7c1d64852042a188d9df380d58e232891094d32493724001f0aa5fecfd16d023841e0dd05d6d08e08da434c4ed8a1d6001cc77dd049b42000d1355d67d9d8461d6001cc, 0xb953d498027461777e4a3512187002001ccc0ea97fb244e917cfa1874b254990a7ba16357240013acfa183add2aa5fe77e4dd00d54821c89325c94007313a935df8624a748eb3553d892524a740001cc, 0xc532dc4dfe001cc016e6bff2a8eea9aaead7faafac30300a0cc691facb33c19088eb3249d3142dd185e3677ce6351f34e4ea465f2854d04fd028ac05001ccc0ea97fb24b3e0e903334e63fcf8fc41e52, 0x2b30170a7faa98ef107ff0dc79fe002b3af2bd47f2caf8d6b7f0d7f800acc05c2a3b47c028311f002b3b46d9bbaffc34d67a800016e4ab9db8170b7f9eab6c0500005b91dbc2eae817017891fc1305, 0xacb33c1908b7000acebecf0d6bdf22c3734cd9058e5314ca3ab82cf390ce753394ea524fe2c3a8cd7b6db001cc3eacf002b37fb09aa63bb8e40c361c3ce258750b900008722442a1c002a9b72deb7640, 0x7fab335aefbc307c7e067c93ab131d35800acdfec26408723b74eabab402abe0cc6b32ac2b2ccf06421fe00240af2bd7fab3b6f12aaeadabeb0b72c68321cb170eb021c001ccb16c500312acf31c6b32, 0x744dd351f34e5197c9cf3413f40a2b008007312787000accd6aa712872c6832c5c42c0c3a244990a858d6001cc49926000d6c49ea7fab3b8b30bad40870007a9feaccd6c630dac6f848ce4750d6001ea, 0xc3dfe002038c8d4486167a80042d168dd1f002b3cf002905044164245a32431178e0d6002b3014d600a3bc9f0a00800359ea7fab3aa712aaeadc0c0247eaf8331aac2b2ccf064223a8713142e3677e03, 0x93ce6351178a0f6355d2765404921475c0085dd1351fe002ff009f135ab3cf3227d1dc47e037fa3b41507c8e3690e164c4d48ddd73b70f75c00730fb8ec00aceff009f147cd6cf3227d1dcca1ea3d9d7, 0x75dd390105b10f6c3f05c5e1a48d2275631375d70020b8110fb1000bfdd774eb3009f1cf1dc90636c3d323db1c82f207523b4392a48e4990000aceff009f1cf3227d1d7b3d048d9314c90a859fe459f5, 0x86edb000027730175f02c1305c5313c3eb30170a902ff7c73cc89f441105b12db43f3a8e1313ba4d949294a4008cadb48925752483454074adb001d58c4ddb6c00c4f089000000ab3bfdf1cf1f477301, 0x75c000171200ab37d0d5383418d90a75c00344ee7c129002b3014027730abfdf1c073cc89d7c0b04c1714c4e40c3d298d9314cadbb7243948fc01400acceec764f4ee539392ab7000c3eb38a3203dd0e, 0xcf9d27d000016ff009f1c4ab3aa6abab6afac2b2c69dc3bb2b4a5f075d324d1e735609381f4458ed4ee039110975c007d64537df4002b3016ff009f1c4aa9aaeadabeb0acb1acadf08e1d74df389521c, 0x7c712acea9aaeadabeb0acb1a771d7ca1073fa1843117c812a4ce538b2343b1d700005c4aff009f1772b33d9d7c65f4c5b153421d42d1f37cdb90e34ce13475c0001712bfc027c5dcc671b345e14e117, 0xac2b2c69d78370f3f10641df58e23cb6d384ce529352601400bfc027c405c49dcacea9aaeadabeb0acb1a75f0fc571639a0d3f21441d068e23c45d2a8c5ed46edb001f4c85f5001cc4a1f400005bfc02, 0x171938ce47a1e14a9387f33eb8000732f5b7c007d23b82edd001ccbaadc002d97561b336db00312bc1f5002c675dd7002c8c0405735ebb2b02b36ccc120cc15d700002aceff771f1016a9c4aabab6af, 0x74ae6001ccbcee500005acee07d132b87194d0e4935f04e2e000002ace4b4e1379524c872e100002acee08cee14e137ce32b9521cb800000ae08cc05acf3e92d264c6523f243ceb12b050ab8616b8400, 0x8ccd78fef1bcae0002e0bbaef7d6ea484057c8e4acee6784024fb3e858f2ca23b3fa3eba800016e0bb9f2392b3bbdf5b99e138df3749d94f940cf91e74248859243c9da880d4ba8007313e4f8007d10c, 0x8753d3e22b3f0007313d4f400bc005acee2b06f2001d27c117bc400acc02016f6b7eeebbef4b96ea8fac0b2ec5b1ac7b26f0002f1bcaea002b300805bdadfb82eebbef47cae538ce47d6e67a2ea7f12a, 0xca0fc8e132432e14d1e73560989af240dce4fe533b13b83a45424fc0012446e4a8ca539110340c008c6493f6f2002b3016f0aa6abab6afac2b2c6af136728bc8e4b80ee45e0d3f10673a0e8c5224924a, 0x89904916123b612000fcb6405391d4acf127d6efcf3227bae03560b811324763641245cb93b3f64440c00016b3bc2f13f33c35b22c8cd97ba16ca0d53f000016f0bc4e4b82b3aa6abab6afac2b2c68d9, 0x82d253dcec4ca1d8d6e1438fd000fcb65f5bbee0014e475103848ce80d1d3a2f28652240c00accfcc4ad97d6efcf2e08e132b86364d10489a45470ed80e03002b3c4ad97d6efcf2e082e044c91d44a36, 0x4ee33015d27c11d750e37f1de4a903000fcb65f5bbf12b8005accfd3673541dd27c1314c91d7a5d4800d03ba283f400accfcc4ad97d6efcf322b800540dd27c11d750e335dfc756004fcfd330ee92211, 0xbbf124411381f35935064e53a9110300322330f63d6dd3f22c94247504e97b0fd002e001402accfcb67127d6efcf0fd905044164240ce47511c8ca2f48cfc002e03f4023f312aced97d6efcf24141242, 0x4e90300219b6d25b65f5bbf12bb6e8b72e7cf104416328bd3f330f63d5d482e11450d846dde45000b65f5bbf12cf3228693f942e03f11dc753f002ac4491481d394e9069113f0011444a4d45000b65f5, 0x7d6efc49d3866edba2dcb9f3cc89eeb6d253f503c60fa941fe5022b3ec00730fa3e8004a0fb3e9278f4fa00312b65d3866edba2dcb9df5bbf3cb6d253f61ac88fcac65091ecf8bd034fd14365077c243, 0x40f0c4652294dd4868f63a6525062d7e8d0450003eed9b6ce4489d440c003ef12016e03f140b6f1db75223ba143f400b65f5bbf1274e19bb6dbba2dcb9f3cc89ee3ee46858fc500fa921fe490fb002d9, 0x88e1b43914000fbb64fdbf1e240cf588e1b438fd002d93eefc78a228690d40c003eed97d6efc4b3cc89ee3f650c630cbe103451d586ce63a8f5349fa94e2b504fd002d97d6efc4b3cc88fd940fbc62f8, 0x7d6efcf322451ee348f8754cf8961c4c62a92c0233c00b65f5bbf1240f3cc88fb4890e7521a33dde464ec942e033c008a6e03f140c76dd8acee450003f4fbb6503886ec450cf755e443903000fd884fb, 0xbbf123ecfd40f3cc89ee33e1b489d486925941190365249ce638dfa3e941be22c3440d001ed7790e819414b22a8d0d035dfa49c004eb1d4a40d3b4d0951e08700d002e03f31db74ee49400c48fd40ed9, 0x39c00b65f5bbf12036ae33e548b4e739c00b65f5bbf12036aecf32233cfc94213c0af8c04e440c00b65f5bbf12036ae33cfccf3223d0f68a4fd002d97d6ef036aec4ade74ee33ec00732fd33c00b65f5, 0x33cfc940fbbe123469d480103390dcc0717c1506910ea466013f4003eed97d6efc480dabb3cc88cf3f2503f61848dd440ce73a65239c00b65f5bbf12036aecf32233cfc94103330f67370c39cf58b141, 0xab8cfcf3223f1ee3ece73f6183d2298aeb13a12275649399417e80d00312036d97d6efab8cf3f73cc88fc860f48a6b1c0717c14e839e503eef875200371068c644464e8000e7b65f5bbf12036aecf322, 0xce22a870fd0000dbff28b11e23ec003f1404fae0016b3391fb3a2a9c4aabab6f0abeb0acb1a3fb2bca0d53ba2b3a0003f13e50005391fbacdf4b823bc760b354ee8ace80000db14e7002d9c49f5bbc0d, 0x735238c1eb414e0aa6057e5034313dc9a2a7e8d03f4007e5e5499030000d344e8391eb736188113e8edf9aa605380fd8c12042a208da093c4d07f9e0870fd002188123baa6057d1224621f8fe433d4f7, 0x4ca49794d58410940a32859204240039301c0b04495278330549400371068c5270000dc0702c12ff802078350dc51e2c264049400862043723baa60d3f4003a0e4734d13ecdc3f4d10000d3f5213a0e4, 0x39118489274a4dc8e231420da8ca4573d3c458ff76e524c9028d9270000248a07435e281903424ea4a21f4a4003911800922cbd0d78927425033812890e1087cef49c00354e0841280000dca2388c5f4, 0x3fded49c003a0e47aeff3f5253ad0980214371298c4ea3fe154940003522425e1766e6395db769f84590900002488e449d2981d0d78903425288623baa60d42400034dc8c50836a32915f3459290000d, 0xd13a0e4735eb49d1a495228011977a353693f002ff8162278b054cd3441a3c4a4003a0e47adcdbfd2780123425270000d3a0e4736ff3723849d0c43de249c00370e8391eb736ff4950946614910da, 0x505250000d00af87653e38ce57e5da4821634a0187cda374f290cfd0000d346f1be2ee7c63335ce4001dc8ccd737000034e839301735eb34527469253f5223ae00c0b04371294fd0e40cd587a24428d1, 0x35d07bfde23eee6ab2388a53a468f23f652494fb000d14950740633be1250000d3452535e3381af8ab2e64baaebe5250000dbff017700578b27be119b9903c213eab229c0b0481b1441a0e348f87b62a, 0x78a3b332f94bafe49ee9424e40000d346fe9212076a3236d27000fb818dc346ac785254e91a3f5250000d48925850d141e3381af8464f53a4cc4fa3bbfe4894aa94560e7ccda49400034e44f8dc008d1, 0x39213734e335ccc3ede14252145e46bb9db4f53ecc9fd36cdb000dc008e484cd1734e3330fbab0d7749018ef2942400036e6b92ae76ef9bc52e4fafa852fb3ec00034dc344e44f8fb81925b9ae4aba05, 0x36800034d1372f84f80236ce438ce5369f976920858d282201438da001d94650e778e40000234613734e335ccc3eeac784dc749018ef29370000340284d2145e468b93e415fcccd0237000034d137002, 0x94005b814038cd77a10945dd97fd2a331ed8511b35c00415d9439090000d43d17785050000db99344aee4aba057aeaabe6c640800034dabbaef7c5db35ef6b7e3ebd2eab94dc000db344dc3691a43de1, 0x7e116368004e53a3a6224cd34938db0000d346f14f8d7785174e1ee368057adcd4e8e43f6433750e4663536800345e135ce3765e84393381e34330ee84dff810fe36800034d136cda372f14f90278538, 0x836528d0cc4b1cd7b5193300035c05500cc85207440fb0013eaba05ace3b942ac39000034d1b9ae4ab9e2884e3330fb37000aa6ae33cdb0000d346f135cdab99344ad02aba344e4db4e9f784ce5415da, 0x4f9e14e1ee45dd9332213920d768d089617870e40000d4f8fa451fe4810b49230ce8e40000d344da371e145dd97a138bc53e390fb940ccc62a933000034d1bc4da371e14e0e445dd97a13e35e50c613a, 0x38ce57e9e6870da0000d346f1368dbaeccc38ce5015e27e9e6870cc0000d346f136cda371e145dd933221391243e8cc0000d346f14f8da371e14e1ee35d2042d1f8c1e937cfa0000d346f136cd7368dc, 0xbb9dbb99e8371e1bc0d78012476523476468ff223e6d0842ce3c8f38a0fa001cc3e4f90000d344ccbb9dbb98da7a0dc7a4d0896283d8e40000d332ee76cd78710b4d61774607340dc0000d332f0bb9db, 0x344ccbb9dbb99e135d33372078d1e9340ee8a0d00000d344ccbb9dbb9af035cda7a0e4802073e9103edd94f52148e4636800034d1332ee76ee67a0dc7a6f035e4785cd080123489d93ec0003520344cc, 0x4e2ee7c8dc000cc035dd3ba273de2835e1c42e1736800332e478cd70000daeed1b92ee8710b33ef1340e234400034cc3f24a91d2148dd834000034d1332ee76ef0b98d07a0e3395fa7a61c33000034da, 0x3ba27880f701000034cc741d84faf174aee475f2368003300d784da0112042d11b91db739d84592d399ef01000034cc784dcb92ae76e0588eaa45cf5b19da010e6010003321c4c617744f739a2777cee, 0x3d4d283ce5000cc034e23a1dd35d3a3b9eb82ef6364e0b7e414e2ef8faf4baae539000035e10113335cdc399e98710b744e3000cc034d779cda428dc0000d331e1011e9398da485207493e7b938bb9f2, 0x89cf53de288a8fb3b0fb000cc7b1dd4b4fb0000d3a0f6356298093d481d13e8003300d38ce23a0e44cce57c9174e0fa3d8d58a53d745ef458e5000cc7b20b860e0406433e8003a13a3b9eb82e27364e0, 0x456ee76df28710a409e079cee4f133938e5002ee76e0b36618b7501aa63e8330640800034cc745ef48116762ee7c91c3ec003300d38ce839638380fa3ed33774d73f61c42dd13940093e283b4fd0024e, 0x435cd84f11b69050000d48520409157b93d4fa4a40800034cc48121bb9db7c90a79ddf4ccec882273dd02000cc4ccf63ba139390d4e4ec4ed1e73a51855413b000034cc38ce8394fb4f5d07edee7e521, 0x34e34d1dd35ee6431f44c8e8861e73d8d539a294f5ef8a8ed38c0038ce8394e6408e3000cc409d076105bb9db499e74cd0d84cf63d62740800331d04f93d76105d09384de54414003300db92ae815e3, 0x41400034cc4851276105000cc034e638ce240aae76e05789e3884f63d6234d5e0459d1b3e3a364d8845020000d431f44ca183d8d589102000cc036e6b92ae76e0578e21bc4f64fa3b4ba04be8e5000cc, 0x36633818e93d5f6776274d738bb9f239400330f6818d98e0ee7d938bb9f239400034e3394e840905431f44c903ac61877ec681a24364d83c8f4912bbaa8ef838d8000ccb92ae815e3884f6416188123b, 0x3300d774d739238380fa3f61c42dd103800034da398d838c047a5364d40e8710b744040000d330d838ce578404368dc485204d5d24f9ee4e2ee7c8ee4ea20930ed368003a0e5bfde240ce5000cc3960b, 0x280a0000d330e3360da398043a0e2038dc799e0390f73b5ec7cb38459d14f541940e581a29364d582c04000cc7b0f6ab22c3810190ce5002258a0f639000035353721c42dd137000aba23884f537000, 0x293e3f213b34083d0f8aec0eaaac6b23017aecac12ccc14080020d8320e4180e0000d3313d0100caec0834de07452045a1e7c91c02000aa6aece9268240c002280280caa6ae4533a49a09028003ccf8, 0x3d009348d84f53e8a8fc020003300daeebcaf5d07b9fb4811585ebe4020d3600002ea9ab80c4500b000040280803a298acfc500080000d3d0f8aec0eaaac6b2301015cd7aecac12cdb33050380003404, 0x481d07613d02a373c51c7d8da0000d020048a20a3d0093613d4fa174800a02c0b000cc3f0cd349cd7add8c30ea4624e94dec7752c02c00034cc480fb760de4920102800398d57a40900004028088280b, 0x50600cdd0138c003321887e3b48a0d7390138c000352144e1f370000340b3cebbaf2bd3e0da3713d741ee454f1af9e08de0e378da0000d330f3aecd04f9d07b9fb454f1501f29464f4e8dc0000d330f8, 0xe67a4e80240885a024f40c3e4dd7ea0e3340b0000d0200402cf33e2bbaf2bd368e6025e97820b89ce83c4e08d8dc38dfe7e916365dbafa418b9268360ebad013fc0f024000353d9424638d1abf923, 0x340902004399e9780e802d207453d8ad41368cd371eb8a20aab1284000b000e8010cd3c1cd7aeac3821040653c30dc0000d3980b481d1010094f62b5061503e09ce8ddaa60e368000350a44eae88c0f, 0x3413e85a2b7b921ce2ee76d0a8273aaa60d8390137a3203000034cc00c0b024044800a7421e8dc0c47116aedf203000034cc02c0902004336ff015cd7adf900d3d4f8d385f0c4824f87916461f200c00, 0x9513a4e1f202000034cc471167c8090000d859ee48515bb9dbbc2e67d2297e4ce860080000d010080240b00c0c4f6168adee48541ce215bc00f7e609ac73aaa60d401018f4030000d00c0b024043ec0c, 0x48541768e838a29031379400f86249ac4eb7365346408000cc7d12e78c0f000cc035db7c9f4b893b94deb4e80c0000d3312045a1ebb9f24700b0000d330084f53e3f0d04821e808f9aa6d181409d0a51, 0x36800034cc3693e7d00fab9db815e345a3bbe9fe8cacf368000340c356183350c4f5db7f916368003300d3f2188b12143246ab9e388efe4b0cd0000db9af176c0c0000d00c04020e67800b7453d85a2b, 0x20098dc040313d028d0028003700c3f0cd7e4f4338d80380c000cc4f80f7ecdc000dc024d085d3e3c5ee02400034cc4800976009000cc0353d741ee7ed214f14103e1894cf23700002003398d2780da]
private def c_0_1 : List Nat := [0xaf901834090000d00ea9ab9318710b74617398f3342094fa3b412168c9210200003403022bbb92ffc02e2c08030000800c04368098dcdc028f80313db3cd8aa408000fc946548b62a3ac0c00003368dc, 0x4d623038d2398047bdd102c0b000cc0340902003345e34d62376c0a4f53e3ecd034d160300e0000d741ee4540a000cc0340800cd1af2bd011318710b74617398d377de7341354fa08741fb3792145632, 0x34c0003517348000350c33400036f103800025374e2544f80a859fe02c0003515024000350b02000330033461c78de44d404000cc0100334408025e34d623038d202d3d4b62b00c003300902003345e3, 0x341fe020004532238800af2bd38000034de37800732c237800036d537400732d437000012a98160cb00084c5d102e3677cdc37c0b001d18d9df7f8d34f8da8a4fe37000035ea3680003a4a380cd34a38, 0xd33003aa605aaeadabeb0859d0780d43864c8940291ab7392b27c9f34e4e10031aad6b63900000ccc03516bb9f27cd3b38c00036d734400036d602c003440402cdc376c337abf382ae36c08cf0e2, 0x4e8f2836504012a851ed73d1b3a8003300d00c04481d0858e38dde0b3cd4aa605384e5774e6b99e88a24f3b93a3ca0d941004aa1473d243a400859d03a0d591a2843df4860e6000034cd348a1e8354e5, 0x33a293a8000340482acfaa605b44e9780ea4850a8800637cd8824d80000d780df35636b98f293cd8000033300679c0a7b8d83a1347c8ec01800034cc00c0482acfaa60574216398e5b99e87762893cee, 0xc88e2b60f43ccdb8b406894d10000d330030120ab3ea9816d13a4d8019d0858e6396e67a1dd8a1e14ed3a3c9ed9412a0180000ccc0352142a20018ea35407b98df786363c806000033320937c0101ce8, 0x4d500400362283500101cd90040000ccc00401000cc00c0701c0002aa9814fc03a5035618360de348d9758e00000d484de0000dca0d80013d01a2534400020dcb0c0b37abf346e4ab8e002c00cf0d1, 0x5032b344d2490e00240000dd938000331ce3440003520024004f40a3440102537859e035001000d14f40a3a6a983205b440185a29380fc3a0fe8d807368df004000350a3800002aa9816d1380d47d007, 0x824d334c0034ce3351ef37cd30000d47cd40000a49a24341df4d33834000331e734000006a9814094f9263f22a030d077ce34e254024007f8d438de003000006a983205029fe024e37bce13522a030e6, 0xcc7c8cc001d739c01bff01c0809b4ed23400075ce700408aec0902c00036aa02400aa6d1b4ad302000004ddb00dc004000200baa60583001024d034e168a4deb80fc5032b3fa043ba2b004004f926, 0x38a063ce2a018010000bab9d739c01020d036f3c364e2334f4860d00000d364d90033d365d278517364003400bc0b00ab9d739c01022ef350dcbdae5b7ef437000036ea37000330d34e4d4000037ccd3, 0x860cccdcd038d417f80b0000dbf8d00000dcfccc0000dc8c0b0000d3580800001bb806330d33513b7c65101237b3ec08f8e7b2ec7b24060000dbc006001d739c01004000040802eae370dbcf0d03f322, 0x40802ee435ccc4d53378a3a8cecf412390313e8eeac03cd03460434cce0200000efb34c00036fa340000040eac4ce378d28b602cdc0c4bc0a0300000de4330000073cc880a943180380b85a463570c, 0x2000004080300b008053f2cb33ec9aec09b1c0500001022e4abab335ccc0253378ac7b26cbb32cd0300f03ab1338d244b373452c03000006e435ccc4cde24fa3b03cd03460434cce03c00036da03000, 0x33c00ab107c9a078010d33c00036c13380002c01ad0cc0000b01ab202c0002c0c03c0b0000dac00f0000b0300e02c00036af03800020098140c000080240bab40b00008026ab02c00022a90240001805, 0xcf4f8d400008b44d3000cf031f434000030cc018013f0cd7ac0d338cf0000db880d00001016a9816abab40e03eb2ad0cf336183d8eb8373b33400004fc016a9816abab40e03eb2392b4339cd33eb7, 0x6ad626d02509400549450d4e2000d61a8e1000d618c63000d61d0740017d54020378009a1579ccdd0026d9c66e36cdc000d69c0db000d69acd9000d635cd70025695cd70025599d423580035006028d5, 0xe662cb626c636f99e540e7138c938970659aa0847d5fce9000d61b0e7000c7131be5b8b63980035864394003587338c0067e689a4d99b0dc3766d519513787418ce13898362db227435081701f490, 0x399986b07f370009a2693666c370dd9b54667c2538ce55f58c3a48f3998b660b6261be5c04e094006cd8c3a69ba7e6da80869a66c364e9001b3630e923cea6c8c7385be5f49d2a9ae3a40026c635f4ea, 0x2f0e209400a1e88a3e89a44aa2ac333a5ae50ce731ce25fc216c89b3ae959a4e2000d69a8eb000d6398e900293a50e6000aa2ad83370009a2693666c9b5460949c631b33a4dc23cea6c97d384250018c, 0x544f126c63378f10018c3b079544956cd8b5b8f03787460c9d1e9be5c0553c4002acdc6b8ed3bc555c0f0000d6194ef000d6178ed000d6174ec002689a5463666c9b4252a8ab26d9f6b8e731cdc6c8e3, 0x67d6e51c790d017520400025a96cf3000d6970f1000d6974f0000253c025000f1394b5271515f8f0378743c9835b98b2747a5c18d154f0000d6170f2000253c49c2d4e51e16e62cf03c0006cd8c3b079, 0xd6a2c4000025a04eba0a5e9a4f0a54f13a4f3a0e91a3c403d0aa1e0f50cd9f51c412198c520170940035e581e0335b8f50017d678e13d000096813ae69978f03c4f3a54e9a0a83a468f2f085101b3, 0xa389ca34f95bcfa138356804518d8b2409a565990a840001503d0455497f0844500144540323d17e39da0085652b9811d968615801143753445000d6a30fa0016b3bd7a3e4003ae959a4f8000d61acf7, 0x3e29d3e0001166d100900d17e698e32f4ea5f4f53e0000d09c1e56f0d0009a66c3649000025100f71357e2a8f4114761d045000bc2f5881d800a1e88a3e89a2a9009440a44f73184d3a5445f8aa3d0f8, 0xd4223e29c9b69d2409d1e9700880010045088352ac253dc4d3d17e5acbd39db4274eb9a47a1e5743e0009a281a6c222746c08800635b421c6c000d608822000221b04e51422000453e29e114001169c, 0x32a7b6a5959f07c9fd5fa00fa002689d6769a4eb394e3158416ccf73e1941406e5a4f9002689d6771167a9ee7c9fcdd25d95564db1ed606a0263e00057e8036c009d2693acd99b26f9c8db1140010045, 0x66429268009a2759d9b32f2693adbe2d9b23f44c5b883211ae3f4009a2693acef2da759da773e0459e9583767b9f27f36c7d6b95220c14640fd0004e31d7a6c8b63ec009a2759da773dcf8115949e8dd, 0x9f27f36c7c585a9098f9002689a4eb394e39d4f93ea765bdb39dc9a3e0456527a560dd9ee7c9fcdb3f4621f08e5f0620026865559098fd002689d6766ccbc5f56f9a4eb3ecfd6f8b66c84c50d6e26959, 0x1e47f9d14e1798821c8c685020008622e874005d1790160c791fda1404002ad014040022c806850100255509000025e9865f3fc002f47639cef6d0fa0004008a749d67735e58114f89e8dd651589ecfd, 0x7155f580bc0c17d5143f41000a0c4c40c0035901178962617e620aa2bc87232749d56166e769e1a19e4809ed529f67e408320c5475694b0fa805c436408005115b0e83052d02000d64045d409010017e, 0x2827e57e802dc002598ba050096a5b9725d97a609888931e636bc89002814025a96e5c9765e982629d4966390466e786d6792267b6827d1f67e57e8022400258986418b5b9001788798da03186a1f4a3, 0x9725d97a609888998daf22400a0500a08965b98b40e5a96e5c9765e2245e3186a31cb721da0714a02f15f5f4110fd45224002598b31e81402825b90396a5b9725d97a75224b7642786da792327b6827d, 0x2dd9b40da921c645fdb3200ca6a064002814005ea09afa0c8798e5a96d7f9707a9766098903000d62aa742bd612586b63197190a65b98b2243e31d480c816569bd090b700281402822596e62d0396a5b, 0xa09af97a843c25a96cf12dc003949b6316f5b98b15102000d6a14b7001013b496261021919f3dd033956f63cb721d9b26d6e62c5419000a6d7f6ecab200a0581a869d5f08cb7000d640901178982a8af, 0xc03f51505000e3259033dd8c0410616c5a5a57619c10001715205804d7641800a1e882dd9ba24f7630e5041045c5481614b5d8134140016c495b9b72e10400177530b80598e56c1004000a18b7a1d02, 0x531612b8a114c5b42506000d642509001b1629095bc5a125725f87e2299c5ec6e424001748e5f9090015b5583041800191013b496260e3414875fcab202749616035c103958c5bcf76a05009c6e56d69, 0x9d0d7419092bca65856e0f9715116b0c45952c5900101191053b4dc9d25835d062595160c805801c0c4136854c584bc0f1ba51c17424005bced258984194b580800e983418005bd8c4181c09c31671b0, 0x5f8af2987f585b3581053282f671542fc666e466001616b42a414009654696a5b3c4f03fc64982624040096546164b62d59225499219915f8a41fd61580150c5475103e19000260963b5011910537258, 0xf17e50c18080170c95d2050a6c48e1256f2380032853661c35bc8b42800668b629caf299055bd5e0f81841909002814026a9a54351c5c4180029cb69654696a5b3c4f097a6098a6339da01649921999, 0x264866457e2907f585600543151d440f88e0010198e5951859198e763466000749654696a5b3c4f0164a72da5e9826298ce71999a31909545052917723866000a7239445443d14dad2380029e74414af, 0x42c002d90b5bd482e0176dd7750c4842c002da81429435404a0f97e42c0006156080325f94c5843d4280029d5260c18299435bc3e23800370649654616570239922995160c170fd06190009654616495, 0x2814316f4294712c4a16d7e5a9771a03e5410d000b86dd7712147060175590c000a754983060a651d6f0f90b0006b318b6a066a9a6953985c2399e2150ba3e91170002da819aa6996a5b9725d9790b, 0x5ad8712d0c000b66217e4294712d6b16d6a5dc685410a000b6a041855832584ae581ac09d0a0006b318b6a066a9a6953985c42d9e1da8fa465a96d0a9725e9745c0028142d9e4310d5bd884284a51d0a, 0x6cc8e000d61705c0006b2da819aa6917095428a754983060792bd475843e510315815c1fc5c000b6a066a9a45c2546b31a953999e1da8fa465a96e5c9765e428c16dd0c060205590a000c151d5012868, 0x585a90a4cb50d9a0f8555d1010006496546164c631d9a254992196e6657e6cc3e149445316d0588e0018b6c885198009654640663198642385c29cf260d0b298866cc640025951864170a723983218a6, 0x5b855525705d02c16d7325d5a638110440096546164953c9015457e17d9a32da96648117c00965463c85917d430c82c5855d2045f00259518f225459155495d02c16d4c5cc3107c815557c17c5f000af, 0x5fdba2307e00074384766c8640025951a5a96cf13c0641988e98cff17d6e1f8865f8af1fc3e585605103117c0017d6e9654616411668541f9441f80096546164cb151a95d03c1554c664311f9601f800, 0x1fd7f549826316f068411358564da91b47e0026851a759d95160d7e200415816f0c49956484000599a146372759d8769a4eb2d47e60d7e210415b96b15c7e000599a2693acb5261572bd610bd60200a2, 0x8c23876619b2318c71319a5b88b20d7e130001f8ef39db4230bd6188c0006123861000ef39d8d238009a07e1d9b2318c71319a50c99665590a484000981666855d46372759d87e210af5842f58080, 0xd713061a04eb9a6581e0aa0cd515f9472184105d6f130001306118c610007e1848e230610007e370d7960842d98d5c04e1f80017cf59a2693acd99b04c9b4f81300017cf59a2693ac64210611304c, 0x5604c200f4238761380035c4c38cf738860a04eb9a459960ec2a99a67c4e105741300038ce53dd8c6cc602f08b618600004ca1e88a3e89a44aa2acdc0cce95457e1d0e750dae080c66c89b3ae959a44c, 0x3acf93e8f4130af561610c44e51056135b32d5b2190c750dad0a4220004e3e4229d0d7962693ac625f8400c42f5115f55c561347d6cc8e2d4766c96e3d0c720d9a138003e4229d0d7962693ac6210160, 0xa1e88a3e89a44253a4c66c89b3ae959a4420004c104409a269560eb109b2318e1094622694404c1c6e842000b62d57a3ec426d0420004135e581e0f5218335bd4851c171000035c4008a74960629a57e, 0x218400d16f520de3947460d6b0d4340002235e749d65818a769dcbc10544108453e27a375945627b3f4319f1619fc7c36c45000220ccf410800108bca1e88a24252a8ab0ccf7545830807450c3300042, 0x353c86362c40000340d4f00d0000d0353c434000220cd460d400088333cc34000229643300022114250d0f70cc4213544378201d16b15c3551d0660c8f2716f0880011422a6e9fa726da829d10490, 0xbc305b713800104456044c558300755461c75134000d4e53dcec6304c000e110045000340d425978f731840104dc378f4541515589c1e4215fc9d1e992108000884139c4100259519421786563441, 0x1585b169765a4671580038d485d01750c3c0fd61608311dd55158000cc2252d602b036689753009e6d84e000350cc2210a759e2799ee7d9f8db3d0c1688ac581a10704d1389f5d5b50dc435317604843, 0x14400965463b18c5203f164966618b324a605d966ad5c1f4285483f00259518ec5225a96cf13c18c3965e38c565d1b20fd430803267d612bc3f0004b0fd7f0fc009654696a5b3c4f03965e3b0e32e177, 0x3b18c394e731c3f144592599862cc9298b8659ab67d771f5045fc870fc00965463b18c159b2668511283e67c51001b239659518ec38d43145691694c5dc32078695798708451000671ddbc5e05a1456a, 0x88350cc429d6789e67b9f67e36c4e0403107161684ac040000d4330884310a759e2799ee7d9f8db040af585a20bcc0529a16d812279776d444040000d433089510fcf73b1ae668101f410000f796546, 0xd5510fcf71306c6b99a29c8910c000d4220cc429d6789e67b9f67e36c43040411144c13951511562bda2300c1685862b43a6094b1d4305501000033139602b1616881f138000cc3107161684ac13800, 0x5c0a7050a06e16c2201d0003521c1d5781d000220cc3504086109610bd5b57d4a2f0ad0d87b5b0121399d6942621d5e0501d1b1c331c360003508810219482f0c0125771044513182619541d44e00022, 0x52d600e814000350cc22040bc3d086109610bd4a57d5b0d81d3019c098146b43f39c2855814000381f5495c0a7051ba05000088330d43604086109610bd5b57d4a520bc3d19d0999c1181d694381f549, 0x109610c43207d4b5819d0a8280d83f39cc717d831995c0eca7259700a0000d46c075ae668a728d901643600035630a62886631c1d6699016428000952599a074000d4220cc102f0f421842520432bc14, 0x630136e8172d506040003182770c3f000220cc35040bc3d0282bc142184252d600e54c0c81f0e0363182a199b129038000330883552c3f39cc717d831995c0eca7259700e0000cc220d414040bc3d086, 0x5814b2f0ac0e5a757d4c0901f6c4a4285ba0a0000d43408833042633fc862f0310714c5843c0518c5bc27124536a1b06c4a10500004dba05cb5418140003308835040bc218f4050280e0310714c0f03f, 0x69a50500008835630e52d45f1995c1bc1d259435d055108000d0ff982620fc000cd616a42a0e0000d43408833042633fc145814b218ac0e42869d5f530c0118245bdb1058280003408833042633fc14, 0xa994c702a70f0276b54b32458aa14a0500035aa50a00035aa2068000d03308835040bc98c863fc1452d600a1616a4380c81f6317c0fce52d44217c661183a5706f6e83625943554551d5495c18454ca3, 0xf01c04dba070000883352d600ecae60c3c0003408833050de0419b6bc253fc40990cb995c107cc0531c009d4b1614a9983600035088330429f0519b6bea1094ab26c780698b5baa332ea47042807cc0, 0x3c8362f263678ff0fc635b81c1bc525a94c0c41f0f17c050000d03508833050de3c8100da630fc635b8ff2f19e219a90705416d8c5301f059b1070000d434050de0403698c3f18cff218bc1d0e35ad6f, 0xd8000a4360f0360003550d473c83c000350501098c3f218cb630e5544b5520bc16c3e5f4741bd6a5f182154c01b1a46e8a30d8000d466678b52d98c648ca164966601c000350d0220cc10050de38c74, 0x1415f56c7c6281205578108000401c6a59b98c3f2f014395512bcae295a46c4c00d8000d4220cc140419b2194898c3f2f01c32d8c395510d8ae0f5606a14c0981c000350cc1066cbc21a630fc1c58436, 0x2906e5e1a828439000220cc350501066c8652036630540f01c6a6630fcbc108ac2b95f5442f38d4b5f439118506c0a1628815b8b61b1790b03b59839000350cc3c0419b218366301c6a414521606a02f, 0x1e17d0e4000d544520ec0d8000d4140419b2f2632183f071a90d98c0e4661019e2d8af29192545b116496301986186e070000d4220cc1066c860d98c071a9051482f0540e54c168490f5b1544e35f569, 0x5304a118ae52d695f02f1d554040000d0220cc35050360401c3fe63978253b03b305c132cca14c707014c5f04652c2f109ac1e1020ec002b0ae58c42000340d4ec38c10070ff98c395f4b70ec000d4f2, 0x3f6be630e40000ded00c0000de807000018d0352504df3894404050000d01407025978360ed512a810304ea0e59e5b854040000d0220cc1c0503b544aa0d8103fe6397825704cb328531019e701ac, 0x67d7e3dc393956f0ecb610c66118cb150810f1990ac2c5782c000351996e1504600043bbaefbc1f510c00accfc7d0e87843f10d3e2d8964e0b2249c710c00730b410c00730940fc00040356ed9221c3b, 0x31dc55f4bc15800041b367ca6144000d434198113184698cff12400040330d4495b82567d610f836138590459a044000c4325704e000100d4333c8782584667c1d404c71240032cc66a446000100d4af, 0x180600017f29d9e15c603086172062001cc310610017f29e81401c5305876dc682e150630180805d55860000c315dc815c00178920fc9621d7f29c56678bc6206b714c315dc816000730c515c003186a, 0x1741f0f94419400a0500081475404b29dae2983e6316b17462002814025a96e5c9765e0602067db32e0176dd775581e175615203d08000a0500304206dd562e05d63020002814017f29c623186a31d7d, 0x96e5c9765e07d9e0806251c7312d6b1285b6cd772e0200010029dae548a62bc18631b36896151c5d07c3e5101f002814029539a8fa465a96e5c9765e3186a31c625f4a76b952298af0618c6cda258547, 0x12451500d13a005aa605aaead0380facab4cacd2381244f80ab80fe360ee8adfe4e0aa2983b2d8200e50939c5c080002583f10c92a0695400e61788940c58a3e911806515c203086172020002814025a, 0x3c825978ea5b85408c000d035088330d94c5854f16c5a094ff9794b31a63a7ea106aa3a9028a9aa70b1691dc7555023aa01a000353c8635b82c000100b049144205f8f70e4e52d83b08000004350cc2c, 0xa0000403508ccb0a4256cd9f0f15016ce31d0e11bd885a99b6a087154a2669891fc2800036068230a0260a56406800040220cc2332c2667d4b0e828000230783c54054384256a423000350d0f45f5a9, 0x678280783c5405b38c743c8406218b5dc4b1a16a06800088330d0105316153c5b16a5e0b1691dc7559d8511028000360682806800040340cc220a14c5854f16c5a094ff978c698c2c701692f8771d585, 0x781b00035040220683638cf25f83d06c3c0b16e5dc1506c0004036068e35f83d2b874620435a844079640bc1b5517b1d41b00033679a41501b09560110000883312da406c4752c4300035040220d81a, 0x6c00088330683632cca14c706b14c5f0422b0246a81b00034040220cc360681b5305b1683d67d7e38cf75f5691b8393942c66dc03fcbe991a39943752a66068000d4102f4856ed6e2d82c0001b5f550, 0x8421000340401a06e5e0e4f76cd9f109b7688a506c00040350881b0e4f76cce35f41a0d8bd091c5198e72e1875dc7716c5a5a442000d615824000100d4e35f41a0d8e5131b306dc12f42c6ec542d866, 0x32818661ac5787f084000d0100cc220865e06d7e06836105b3319b7688ae0f5606b14c048505d821000100d01b5f8419789c104000403306d7e069a2294ae6dda15804d10400040f406c451055062156, 0x1419d6c43d53012104540f17805415000351984005550104000403408833086633fc1b5f81a0d8ae0e99d5854b32c2f6795f2f4ad69424000100d41b5f81a3d0211d8bd2147439ced0918b541c57106c, 0x1b5aa6fcad2fda5054000d0100d4220cc210e41b5f81a0da633fc156ccb5198240a4ae0f5a85814c09815000335f1611bc29540290019d6c4a5090000403408833086633fc3906d7e06836091a8580ca, 0x13cb504d7609800581ac09c210003304015689610a432679502f4e31d18806c000d035088330965e270790a96f5305306800040220cc360681b5f8210559b7042532cca14dc06b14c2b83a5f14b0bd54, 0x5302666e78686799ee7d9f8db0dd4a0641d085ac708c8064000403532c5231db30f01d05d6e074000cc2204035055600c54c098cb149b30f0175b8f22157d098000cc3504022055600c54c084666b1b3, 0x674150e5c198cff0757e2b9606a027074000d4e33b0e55f56f0b05b07400040150c4325416438cae5f81b000100d4220cc150659f5f82a3b0f75303914ce55bc1900035088330401506a7506cae58031, 0xe82852c31090000cc21580c609da8084000401538cf75f5500e4bd2e4172c0b67281d000100cc220659d06d4c075b367c2406400040330d41967415074f73197e090ae0f4215bc79074000d0100cc19, 0x5ac290f16e05c290003509419120f46799b1548766829000190557d54048234175b826000343184698cff0900004022064150757e090172e0b50f1770e4483d01d0003408833064155bc3b2da5e084ae, 0x32c2b06d50530e304d7e04c000d4152b83d0a8135bc7908413000350a8ae064152958a098f20b03c5904809c1369189228130002b05d8b0b0000403d6cca562882098e30a42a00035041b3054743c988, 0x4db3098172e0b50f1505dce316c2904c00074e309826000104e13e1d064620760e4262e8b109dcb09800730b309c00730bb098000d4220cc190557d540850c96e53048074000d4220cc100541d19824, 0x2b81d00033040155f8205403205d616ccae084200007418c760e4f4080000041008805aa605aaead0380facab4cad38b44e801d3e028fe500d1348e0490da37e36b80d83ba2b7f9f40711b00d3008015, 0x24c1d000010403508833500d13a005aa605aaead0380facab4cacd2381244f80ab80fe360ee8adfe04cec2557e1e41d17caf5844e0d83e5b972144500919804c000d4105f8150806607426385b30e021, 0x16496660203702407c5c328506f54b5b0a40496104800631b36f88607c1f000b5298b85457705c5b51c2400259518f73b18c394a62e19f6b97729d041b0200019257818060000d4952441d7201d001cc, 0xf8480d96f5b416058000419f5f8f70e59b06018000100d4510497e3b0f70e59b06012000351e102060000cc220d4514e13e2a8af2999b58446308610756f0f83c0c8183b4122483f15c960480096546, 0x72416001cc2a4160003308835a3c39a499b3a412a5812000d6a5c1200012044110003304035044ec2557e5b8aa2bc3e58436138311fd6004400060aa2bda20581111811000332a8af5858b6c88d0783c, 0x2b8ad061614143239c3c541886085c1204b1a17907400088330d4190567566e783d2799ee7d9f8db061500c94c584480dcae5b94a5808d2583057418000353c8e162c1800010094f7318c21857e058a8, 0x815f4aaead0380facab4b80e85032b3f81c34538348d8380ee4911b8ac037f92a4c24c04c1105419048f40581d6cd9f060172e0b50f1771200a000220d433042759e2799ee7d9f8db3d019054f70857e, 0x100000405aa6abab6050380facab4010fc335eb034ce0100000405aa605aaead0380fac8e4ad1f401002aeaac41e0dc9ab7ae2b901000016a9815f44f80a94137ce2510100400001040224f80a016a9, 0x140008833530280f405000d0004d435406030cc33c100cc040d4220532b500d13a0d2381243f8d83da2b7f81cb811b00d2a4c24c04c110641566c1da68f46cd9fa6418a60172e1770f0480100001804, 0x5bc32530481694b5a42e0b4711ddc600c00358720280034001350d50180c330cf0d0350125e0532b500d13a0d2381243f8d83da2b7f81cb811b00d2a4c24c04c11064151e41a2716f0141b0c82354040, 0x331070100000cd0006ac01000330d034c0c00408024d4354cf0d0100d40608833052e03a140cacfe07007344d2360e03d92446e0d8acda00d087f92a4c24c04c11054190125e0157e38cec028e55f550, 0x40501002ae4010000300aba0080000c020080001005006b80040001001adc050000b00408390010000500cd001001c980400004024088340500004]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 666115 783988 autsM_0 autsA_0 autsB_0 specs_0 [] 10 10 1023 63 1086 66 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 783988 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,4,2,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 891552) = true := by decide
private def ptags_1 : List Nat := [0x1c03518b1c00f18b1003518b1000f18b, 0x1003938b1000f38b1c03528b1c02b28b, 0x5a471000564710005e27101803538b, 0x568710005a671000526710005e4710, 0x5a481000564810005e2810005e8710, 0x568810005a681000526810005e4810, 0x5a491000564910005e2910005e8810, 0x568910005a691000526910005e4910, 0x5e2618005eb410005eb210005e8910, 0x5a661800526618005e461800564618, 0x5a4818005e2818005e861800568618, 0x5e2918005a681800526818005e4818, 0x526918005e4918005a491800564918, 0x5eb218005e891800568918005a6918, 0x5a452000564520005e2520005eb418, 0x568520005a652000526520005e4520, 0x5a472000564720005e2720005e8520, 0x5a492000564920005e292000526720, 0x568920005a692000526920005e4920, 0x564628005e2628005eb420005e8920, 0x5a662800526628005e4628005a4628, 0x5e2828005ea628005e862800568628, 0x526828005e4828005a482800564828, 0x5ea828005e882800568828005a6828, 0x564730005e2730005eb428005eb228, 0x5a673000526730005e4730005a4730, 0x5eb430005eb230005e873000568730, 0x5eb440005eb240005eb438005eb238, 0x910620108906201005eb448005eb248, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0xa446201094462010b9462010a946201, 0x9188201089882010bcc62010ac46201, 0xbcc82010b9882010a9882010a188201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bcca2010b44a201, 0xb44c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010bccc201, 0x9c883010b5622010b5222010ace2201, 0xbd883010bcc83010acc83010a488301, 0xb1ca3010a9ca3010a1ca301091ca301, 0xbcca3010a48a30109c8a3010b9ca301, 0xac4e3010a44e3010944e3010bd8a301, 0xbcce3010acce3010a48e30109c8e301, 0x9ca23010bd8e3010b54e3010b50e301, 0xb5623010b5223010ace23010a4a2301, 0xba0c4010aa0c4010a20c4010920c401, 0x9c904010bd8c4010bccc4010accc401, 0xb5104010bcd04010acd04010a490401, 0xaa4e5010924e5010bd904010b550401, 0xbcce5010a48e50109c8e5010ba4e501, 0x94525010bd8e5010b54e5010b50e501, 0x9c925010b4525010ac525010a452501, 0xbd925010b5125010bcd25010a492501, 0xb5225010ace25010a4a250109ca2501, 0xa25060109a50601092506010b562501, 0x94506010ba506010b2506010aa50601, 0xacd06010a49060109c906010a450601, 0x9c52601094526010b5506010b510601, 0x9c926010b4526010ac526010a452601, 0x9ca26010bd926010bcd26010a492601, 0xb5626010b5226010ace26010a4a2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0x9c927010bd907010b5507010b510701, 0xb5527010b5127010bcd27010acd2701, 0xb5227010ace27010a4a27010bd92701, 0xacd28010a49280109c928010b562701, 0x9ca28010b5528010b5128010bcd2801, 0xb5628010b5228010ace28010a4a2801, 0xb5229010ace29010a4a290109ca2901, 0x240000000c000000040b562901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0x12400000114000000c4000000bc, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7740000067c00000674000005fc, 0x7cc000007ac0000079400000784, 0x82c0000080c000007f4000007e4, 0x8ac0000089c0000089400000834, 0x904000008f4000008dc000008bc, 0x9b4000009a40000099400000914, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbd400000bcc00000bc400000bb4, 0xc1c00000c1400000c0400000bec, 0xcec00000ce400000cd400000c2c, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xdec00000de400000ddc00000dd4, 0xe2400000e0c00000e0400000df4, 0xe5c00000e5400000e4c00000e3c, 0xef400000e7c00000e6c00000e64, 0xf1400000f0c00000f0400000efc, 0xf3c00000f3400000f2c00000f1c, 0xf5c00000f5400000f4c00000f44, 0xf7c00000f7400000f6c00000f64, 0xfa400000f9c00000f8c00000f84, 0xfbc00000fac]
private def c_1_0 : List Nat := [0x1990b600052b246633004bf4b94d36bc01a3d2e9401adad6b801ab97d02c585096b35a000d10b5800230e9921a0002aa078438902400c2d88241a053f81400095c424008f4fce7ab, 0xd3df6ff80c0e0b07844ba6363b2d9ec22f7c002f10e193788e2f164d85e2e002798c67b300466341ed9002e2984bc522a16d88035184d86c50e4f318cf08000a87578fe31ec4003a, 0x21119fcc92d98629156db74e05d8c604011e8fc82ff71b95eb2973bde76457d925fa4d800047b498dbfe23138cc5dfc017fd361efe00c2e1afe0097e8ce679d2ebef597cd69af998, 0xa150e8946a4527074bc0e10440a4da3305148a85c2d1845979160011029320a0021cf024c2002e372b9e57291e4ba611381d8e0846873c0930600b8a6d18598c4582f82005c68342, 0x92611792711960332819ca422fb0f46c62473b63c009a4c6a301a90e64f540c0a3f70c00c8e4b0000bfe171f7f0069b217f005cf0b86b98031d87b98023d7fb8dcb2b94b9e033741, 0xa25168f5191c96915293d2aa728aa4a6ab56abd633a23ac89884331ed2d1233001e10e2613002b290ac80137928dc743f9d000c48e76c9003657c8f22ee788c4e2a3f20cd48b61b3, 0x9fd02a162cde873c33005f23c8bb9e206740c284884461d3242400be22e3d73c462715a4bfe3b4f8619a5d33a8c06a43793d502c26fc19802f88bc747ae788c4e2a3f20d963e8343, 0xb538cfd314ba6046114dc32140f36c2e7e00b5836620015891c6e3000cf0f1ec46866130004c3359bcf4c00141a1d128b9ccfcc00033399e5179acdccb3d33d0cd0e600984c51600, 0x54741a2a88034334b1dfa677d9922ec97b9fd96f584b359ed169b5432625827af2a20064a946131004c52e9811845370c8503cdb0b860008c3a64dfafb63b25eecb7ab359ed169, 0xc21088cfea5e04b6611eb8d18db6eae4a25279a5838f9058316754833ca1c5d811c1d30133d54001f1aa0aa800a988a968c30d4c00984488cc28ca9803399fa9000679acde7aa351, 0x1616949570026d3423ab0029c79a7c7a8343a251a9149a9e1084467f5552e9844e0cb6611eb8db6dd42144a4f34b07e0c0f072cc650e2e85a0353001e63d4ea7d068744a35229353, 0x52036961ca6361e74d28ae548003cc7a9d4f212f2af584ba6112110cc05f6170f37daca419361e6545200140a41f8f180a4003e41a974c044330f808782f0eac0002a98448443301, 0x3cd3cc71e2161148bc6fa5d300f0886600fb0f3c9acfa0b805b0a96e0c8a6de7499402002a2fdd2441f94d089f51004020006d2df34c0e535b0f35c945be003cc7a9d4f212f2af58, 0xa913015acdac000d0ebe6b2000888432fb52000f31ea753c84635e61148010a9bd2e984483c46110ca31f61e79359f417ab9517eea1e1410801002a5b8535d3a47c284fd5c014e, 0xd0d0e8952a354ed74898e0e924231d2f09715e5301a155cd342400b889ae6bc1102a29153826c2f18b88004cbc0adcc001239cc2a233a0c7a8543a251aa74898d248463c22f2ac2b, 0x4c225202349a30a023004b9e8f56cb68a74c0050282798f53a9f43a251aa74898d248463c22f2acdf4c60d482b0080400156fb7c00dfacb7c002211a606600090cce71e985468342, 0x6d104be625d230a656113c9ec9512a8c166963c01f61b37879341f0a44c0200a01e6b55ba753e3d1f9048e4b27944a6552ca6098462249a30d625282f0ecda2015574850cd340140, 0x360a1f0830054106019095958b85b224342643bd1ea6c143e12a00369ba1489001e0fc3a3f0023f202b002814e3cd3e3d1f90006b52392d6e4f2894caa594ca69088d317f0f512d9, 0x9a5400de97a1c546c4025450f01aba92e8e4404c7f13741ca24d72e220001e890602ce875001bce2750d42697421118f041e03d1e9500006a08390958fc385c2d92bac1321de8f5, 0x65273971300106013f0e0201ad6226c53f56040007e1c6104c8797a2d70815b13e65339a18f66c96f0b4590363221e237392012af0143a431107e058208e5117020001a87a2697, 0x7996149316b800b04f5e2d801abc3e531195cce592a00d584970815b0cc202d3920c50ef190d63288003b122350f4710600402484eec1a8d23872006acf28b994ce69999a89a6e2d, 0x14158249500c8645249349e5129d60418ed474085d4117609ca6a210802ac635e2fc324474d6058ec004c5fc5875001aa6229cc5c0630caf1d000d59580321914924dac086cc64bc, 0x4a840025690eb24524932da6211199d8fb27944a47699ab31c584307abda800ab18d7819ac404582c006ac249500eb020334c8a1aec7108d43ce26a8b0c4de87cc4cc195e08401ab, 0x898d78197d87948d6159d8fb27944a47621502a4a8f32431c86445908401ab092212a012b4875922924996d310818d78a4158ccec7d93ca2523b10aa1a8326bb60a821006ac2488, 0x89310a821003c97c3f62129880065c00807042b84aad4006ac24884a807585690c8a49265b4c4c6bc080cd32110ca91f61e10bc84200d58491095080cd32012b4875922924996d31, 0x90886c76c9fd92dd65b7d9ae1675b5a26369865a82000d5a20ac124a80643229204066763ea66adac9349e51291dada62635e085300d0ab1eb3920e3cdb0d437421f80f38329fe09, 0x523ec3cf26b111f9053783eb108191214044006b5f6334cd5820311b288a6ba260f90c256f1bd841780b148844006b46756080492a2d4989520eb188723a21006ac24882b2540210, 0x54a2001ad63af06699ab0242a6f4c38422cb7d9543cba881002ec5899211000d6b1c6699ab400226e4c3f0381d79b62100f653fca809624481200d6af020383c0cd3356368353011, 0x3c0cd3244444b84a861db102a6f4c38422a47d8786c4c7935944ba0381c00f980648dcc8620035abc080e0f0334cd598f9244320dccb803ec2a6f4c2903cf26b440a61774c4ca832, 0x883981e5483aa06803006af5a4231af002101c1e06699ab15a452493ca252070c9c1300d0ad65f3920e3f1c2f36c44cdc250bbfe20e6079520ea8018096202006b6532a962f02038, 0x42406260f820c890a0048035a101c1e1780319d59f30018844dc9840322b21c04bcdb05173ae4523b4301c01ad19a66ac101c064e098400342b597c8c438fc70bcdb113370942eff, 0x7b06b10184100641766a81803f01001f6362628974530480357ad080e0847831af006334cd580e1537a6022fb0f0246236822dc1e2c038035a101c1e066994c3ec3d5670c404a17, 0x88642b000100357ad0084070423c0cd3379bc18eecbcba80ae57401c542b174c00801abd6908c6bc00840707819a66ac020181cda0d22261081152095f6860f3c9ac097e415906f, 0x1c1e01a3349895ea293620178110c856002c006af5a101c108f02101004669901a4d20250380357ad4c108c6b6d8c5c0600d5eb42038211e0660101485265612a41ea0d149b100bc, 0x1c0094a122b25403ac90ada45269200401add584070423c0840202038b0ad21912da49260100357ad080e084781080802334cd581a2c31ad978157cc522a310e05ce113160035a10, 0x12a41ea293620178192c0562a01006af5a101c004f27e19a6404a51d13d6c074c6c62e07006b756101c0094a013c8e89ebc5b1f86699ab5c42b148ab782e70188722607006b75610, 0xa158e827e1080a697799dda657545dd2c93fb95956d6698d9e1968b55a40200d5eb4203800d0a827e19a6642932b095ea29402ac1c698580801abd6840700252804f27e1d0cc0e93, 0x900003abd6d0a82029095b308b994ce6d381301e753c08000ff3e038035baba1506fd6cb1cd2fb339922edb649fdeecb84bd5996d6798da21969b500801ad080040200d5eb47001, 0xa150405212b1ff308b994ce6d3813042b55caed7abf60b0ad5687e438e4d6b87b3e05010006ac03ada150405212b1ff308b994ce6d3813042b55caed7abf60b0aaaac330624e1a64, 0x1280005271080356560d0000202d5eb484795a2d4fc3ad60e592b81b9c906ed138480002d5908200000eb75742cc50405212b22d6b3299cda7026091f820390d2b11202006b403ab, 0x59d51e50619408290e0b8bd042f001bcc0708736dba542ebde0267190035b87ca0b321910d8723a310047b2b88c6e33138b1600005ab00eb484743d25d303d98b276449130000528, 0xa0d0e895aad908c82f46a51346528b669654488126347a55200800016adb4423128d901b103408cfe84bc8565f59bec080e580100002d6eac245690d6ab642060c48d317f424561c, 0x908c5dc8d0d945a00e006b405ab09098ad21a0d0e884202230a0daa598a6347a55200800010075bab35848ad212101142506e9452831234c5fcf32d871f204006b405ab35848ad21, 0x178f662c9759240800178c45e0000cb4620000cac5e006cb68a6200000b57ad09098ad2121011ecf84983a622002000406128b74400000a85b2da05994a8626708001abd6a4df056, 0x123b8d66c7a88800223c21c56247f668e2d27715c44000e889fc9b2c0711909308314222006b52a38006b52632000056a31006b52012006b820120d56e4323928844a047a3d69820, 0x91c969820108945e22352887a5305b6c7e3b5d84cbcde7d86ddc306b078840c0e4203600d6a688400d6a287e0000ab87a00d756c25311c3ac4422006b402221100044a5648ace2bc, 0x70ba5e2407d8d110b97801ad4b97800013a17401ad4696c00015095c006b7c194cccf989441c462b000027a230007e31140e5704400005683f006b824f47a8a8d8311906ab721, 0xd6e1c14000d9adf0572886a42dd6e0c1b05e7c965c2bb1d900ba600a0a98c645d02a22c30301801ab0301800010502800742e058f62e4e8291c522097d780a006b52464000053a60, 0xd801ecf43585800f87b9b01c00d706cd6f67c11035212b15ca25bad8180c000d9adf05728868572103028280e7734c5816389780c00d68582c004ba631d198d0782c00d6e502800, 0x2d80005352c8035a812b0035733290035732220000463208035a013f90001ad0081c0e00d6a2c2c00d69e41c000221cf006020000c0e0b11035210d9000c006db74a84000188c2da, 0xaa9780004150382c071b9105a5239967465b9ecec5a00d68b45a00d580b5837006110e78070587e31039009e41220e454c9291586e597016c5c5c8b450262a004e6753c2e0000537, 0xcab8ce31d0e258748f2486a4524108945f2e2888401ad4d99801ab1d0e801ab3f18c006031998c000d580a8666006b68863006b68260006b7205e00010542d130406f312f0dc01ad, 0x531140001538bc0004150b46e14cad14c06371898142c2f64492718e870cc421095c16fc0c04d824d7d93848965c99636b21aabd3c45128005a041bd14c063120a84c0a0a0b0bd91, 0x643f02618609389afb70094722f041146a7725af4a867660200021020de8a6031894722f150b44c0a0a0b0bd91cab8c92718e870cc422b82df81809b048a651f11400014e1940001, 0x5880c2556488a62d12684c01ad4602c00040502801ad1982800040402001adab020000404010002a080b44c37050528b951617b2260318e848e3249c6371d0e198848f4b084ae0b, 0xd0c48056108a54a641d2f0b0197284c000a108c4ac3910800081a90c8849241038c56300eaf2344d1080005261000014041903816230d94193310eb403000050c9e8f5138c43521, 0xacbe5ee2c0e145b02d00028083a12984347d18900543214bd4c86b5e16032e516000083a27ad978158a4545c2a000ea43225b4904025000288232359b1ea22000280832099ac3121, 0x7a3d41a151395c7ae418844561a3e0c2426205848000404295781506d65f21c79b605051502e478300002808321682c46500695c5a00050101022082f065210d0c48056068545257, 0x2b834660e0598993310eb4066000401014462b834182152acc74623e8b465210d0c452f57b9ac50be19800083a27ad978152fc545a000504c2600d6a642600050102610112f05a12, 0x82944240130dc00415288448401a800142c1948434312b0e452a57abdc206b28af9522819800100405118ae0c068cdb42f10a95663a12868ac2a190a5eaf7358a17c0c000280846, 0xd04644a5920ac403d0001010135e0b04e070d48a482015a94605d0b06422e01a0b850bf748f02ecd7d03c0e00502a4782e006b53016000102c07201102a522c96cb9148a8b80e00, 0x160cc6a375e0f442400b0ac32418a8cc01ad8b90400040404c182c198d46ebe5e0f54a302e8585c1908a9050fb5fbcc3c486b14dd217871be20c2260f40004198b178be038c4f8a2, 0x60cc1661300194a225e2f8605d0b08c5c3b0c845494514219f6bf799403c3c02b59bd573785d8405006ac0a05000386ebc030900c0005020260e15e0a29150b9c2303700010260c, 0x204c44105e0480a6005d168c1b06525be5d230580c11520645cfb0f3c9ac281f2fdb83c030035602a4030000405030660e3002cc205081384cc998a183b45283ac0a00020281013, 0x10342a212bd64583079128061f79b60a2020001010130ab79721c6c3987817891c18b132380c00040981844105e0480a460b00822a40cbec3cf26b0f80ea2010000403010001408, 0x3000140407180161b64cc68a230c075d60500028240202838c00ba286e6202000082405201184c1a164894a35922f0402b02800041210a945a2c150bc0a00020202605080897806, 0x5800080507100580d2b81c000a020080a061d094581a230c4ac2a190a5ea645d1ac32bc02800080552b240c1a98c84283812656602bd22f00e26d40740c00d6e9c0e00050c4ac39, 0xd01400021f80c0004040080a10112f00e0c0b1d50a0d0a89caf597cbc8383479b6006510100008130381420225e00822a40cae9f61e793584e535103000070d02c0e0005094161b, 0x348c1000034ba0e0001808070404c060c028081a152b806b2f907871faf36c05ca314730aca8a80680002ad008000e0b5e03000060802c00061101c0005030180005058140003, 0x8014767d048a590e1219be0005000290c7614814001602811ac04000580e047906000120301018a4020002a12098782c000a045f615000480806088440012060103214000342c12, 0xa8302c08098182811010600a091da18ec501b39cdf107e05cdae980804d001000282a0b02018040809850221002ae8fa391b27d903e36806000f80b34b40900044280c07060080a, 0x8020b03848264100800020dd880800010600c56010000416024f8040005008107c010001428ba0280002180214c0a00008454401000381410]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 746529 891552 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 343 52 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 891552 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1006240) = true := by decide
private def ptags_2 : List Nat := [0x5614b0005604b0001e04b0006504b, 0x64063000250630007414b0005a14b, 0x526b50005e4b50005a4b5000564b50, 0x5e8b5000568b50005e6b50005a6b50, 0x5eb250005ab250005eab50005aab50, 0x5eb258005ab258005eb450005e9350, 0x5a4d6000564d60005eb458005e9358, 0x5e6d60005a6d6000526d60005e4d60, 0x564e60005ead60005e8d6000568d60, 0x5a6e6000526e60005e4e60005a4e60, 0x5aae60005e8e6000568e60005e6e60, 0x5e9360005eb260005ab260005eae60, 0x5e4f68005a4f6800564f68005eb460, 0x568f68005e6f68005a6f6800526f68, 0x5eb268005eaf68005aaf68005e8f68, 0x5a507000565070005eb468005e9368, 0x5e7070005a707000527070005e5070, 0x5eb070005ab070005e907000569070, 0x5a507800565078005e9370005eb270, 0x5e7078005a707800527078005e5078, 0x5eb078005ab078005e907800569078, 0x5eb478005e9378005eb278005ab278, 0x5eb480005e9380005eb280005ab280, 0x5a902000529020004a90200042902, 0x4b102000431020006a90200062902, 0x6b102000631020005b10200053102, 0x541020004c1020006b9020005b902, 0x4a182000421820006e1020005c902, 0x6a182000621820005a18200052182, 0x5b182000531820004b18200043182, 0x541820004c1820006b18200063182, 0x42a020006e182000651820005c982, 0x6aa0200062a020005aa020004aa02, 0x6e2020005ca02000542020004c202, 0x6e2820005ca82000542820004c282, 0x6e3020005cb02000543020004c302, 0x4290a0006e3820005cb8200054382, 0x6290a0005a90a0005290a0004a90a, 0x5310a0004b10a0004310a0006a90a, 0x4c10a0006b10a0006310a0005b10a, 0x4218a0006e10a0005c90a0005410a, 0x6218a0005a18a0005218a0004a18a, 0x5318a0004b18a0004318a0006a18a, 0x4c18a0006b18a0006318a0005b18a, 0x6e18a0006518a0005c98a0005418a, 0x5aa0a00052a0a0004aa0a00042a0a, 0x5ca0a0005420a0006aa0a00062a0a, 0x6e28a0005ca8a0005428a0006e20a, 0x5ba920006e30a0005cb0a0005430a, 0x6e2920005ca92000542920006ba92, 0x6e3120005cb12000543120004c312, 0x653920005cb92000543920004c392, 0x6e21a0006521a0005ca1a0006e392, 0x6e31a0006531a0005cb1a0005431a, 0x4c2a20006e39a0006539a0005cb9a, 0x543aa0004c3aa0005cba20005caa2, 0xffc00000ff40006e3aa000653aa, 0x10440000102c0000102400001014, 0x1074000010640000105c00001054, 0x10a40000108c000010840000107c, 0x10e4000010d4000010bc000010b4, 0x113c000011240000110c00001104, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x143c00001324000011c4000011b4, 0x1494000014840000146c00001454, 0x1564000015540000154c00001544, 0x15a400001594000015840000157c, 0x15f4000015dc000015c4000015ac, 0x187c000017640000165400001604, 0x18d4000018c4000018ac00001894, 0x19240000190c000018f4000018dc, 0x19a40000198c0000198400001934, 0x19d4000019c4000019bc000019b4, 0x1a0c000019f4000019e4000019dc, 0x1a5400001a4400001a3400001a1c, 0x1ab400001a9c00001a7400001a6c, 0x242400001af400001ae400001acc, 0x24440000243c000024340000242c, 0x246c0000245c00002454]
private def c_2_0 : List Nat := [0x753b1def07892a900e54ae8694900210e834a4000e2a60651c0145071d0f441a300152af20d1400634d50a880074a90df42a18027139064ee84002ea527139064ee8200311a09b40, 0x420dcacc711d302e18a5b7400bd6190296002d9a08544a092456962752dba552b2301ac00c5353add00104320e341e8562350d30314d0029d5a3fa60007e4b6ed2c007c9c5280143, 0x17a48ba4cd3518c00b05cda2d53a1c464457d38004f1b1e69a00280dd5f240048a47249180124130a004020066c5e13037ab91cae7745068744a30f68f49a505418ac5896cd0dd, 0xcee4726944ae592d97490d600981406f243d02e48009c4c29b4e4602e60009c4e6760a09cca9ec00d4c661300013c6caea7801ba5e35ce2720191c9676199253814c0278d95cdd, 0x92210c4413d4c42e18994c400c36013e6400515304731003a4df30004a92b389cca02b3b9348d260aa7a61732442189801a510b14ebc11910f42c001406e7a92001baa04a9ae7139, 0x3121082493d1ad4eb81192d3a6b0015c6a170c2cd8036358019b1784c0deae472b9dd0dd501ac585d31cc262159d1b2774e1ed1434a2a608458003bd28e2ea213b1e2ef785380095, 0x8bc2606f572395cee83226e874164934acc73e1d0d039118c6940c50d302e18a59f0000e0aaa694393e00286f435ba9d8ef783c5e6f2358006a6ba52c4186b0015c6b42379f02a0c, 0x589ad967c2d1642e18618b000cb4b92cf800163253664a0b362f0981bd5c8e573ba287461ed1e934a0ad0018b1118c698960b860d67c20b0c804c5c9ac009b321f108ba071f000cd, 0x1e8e8413e00260e975ce1da15779d1e029789ac002c3208061466750deb0384c5dd0e473b94c800a0039329f2699000cd7ac0e131772395cee816324c89ba0d0e8c3da3d26940c, 0xf1c6942778ad9e0ef4da8192e666cc1d4ec32001d0e766801931664801a21f6295c9ae16c131920071b91caa000369ea1f68a6c002c18339eb0384c5dc8e573ba0d67c0ace0d86b, 0x3a318b429331e184b616860ae825a30074c6000b0c83d1026e80e350056709138d28d92299cd04e349abc66cf0779ad930962990013773ba19200983a9d86b00190586ba0056706c, 0x311a0ba5a4784cdc1f3f9ccf23714101b8c9000b0c85d4a506712a0aca24d23498298c623416984185187d68a8570dc50406e31800642ece02a94a0caa512691a4c260a16080607a, 0x228414ce40005824713625d702a70800588f0a058246c4eab43c71a50a864b86e8018cc96d0b09a5a4ca3c2816091b13aad0f1c6942a192e1b8002ea50280b47a7cb4da003185940, 0x3f87c6c6163001ae8f0a058d8da0033a2ef5504259a5a57b30d9300b0fd045d25b5c000105c8e4acc0031858c96d3713edd25965981f6c0f5aee464801c80105c8e4ae4003850402, 0x340dd02c9099b83e28398d8008f4595192006318c587a3a0d8268f2e121948218150c436001d0fe1f371845236408d8002c633244030673d6131750335b47a3a1f0b4299823d0213, 0x91a4c260a6d1e8e8dd18328b8c2331e0302d5a2083e3a4c0d800da3a1e8c4dc0c308a8484137400b45187db80010188d0375b36830a30f8a150da003097e546d0018c63160d84062, 0x720018c16082988481439388a96330a9ba003bab020c600056705d319911e0016318c7381b05428cc47b0840994f8dd9236002a55e4843a0852544cb0800c64d18c5836a24aa5126, 0x319b1ae1608374f09c4b138708b2700152af2216d02504c8c194656b858cc8716b9c008f1b0b07a2072395c8004ca7ca05b3b8542c8b1d950f0e500330ba636e80a9412708f096ad, 0x92188608b67329eb098bd1540cd983a5488f052329a8b0053d808f000c1949c2d064349d5e0b5160040ada83443219000361623dc8e766174c64e0f374054a0938496325680800cc, 0x333e45cf868bd9ee2c000b06c02458f4406234490b664561111ed77084c14e40c8697e3b2a1e0040051af450e400174c74070801289aa035c006e440a11e00010d8587a3a16c8864, 0x4901c2ae6311a9ed0a7bc31f10d7cc3df5101a01c01090381c00139c4e47a029d82a793d9f4fc6c0b0ab95329f648dc6c00013e87a9b311a06e2c6a96db4c9060d8006871d00b4df, 0x2a03400f67b99000021ea6c0e621b8b0d075379686d4c4e8ec48b81b002940f08ac566180fa8c6c00341886c757d0b058001e0d0e4784015048601b0007a9b5038c0538098da4b23, 0x4b1a800451f9dd8c1572a3512000b044ef4a4e8f08aa735002606f400d05909628d800e6668b000071ea6dc602311a06e2c1b0d112806fbfdfafb7cbe0c8d10e0b84aa8068457e9d, 0x5001c1a3635346130a8bc60c90c8cbe21b1a7cc3e36fa884707834a626590122a9c8c024038007a9b5001c6c0d0107cd46a000b84aa8699a8c066449c8783ba52642ac60821ca227, 0x5c045160020965b089001993a113500004f581c2615178c191402c86465f10d8d3e61f1b7d442231c8ec4a81458f44e3f1490456420d0f0d52c5f080d8014e0ab741a00010f536e3, 0xf8b84ad454124d4893aa2c3c62341503c005422cd4d40f34c948d0b044eea7288c9141e001c90e320a9dd1451468003c8d0b05536c20f0002c10391812c384d800ca5f28a340082, 0x83224001e098085c6a92a9246e93492912000f04c042e3307e713903cec14dc542b834191411d786a0001c041e9820094d10f8b9b6a01631588560f001eb09500b09400038086cd1, 0x140018ac42b1a400623f8d06e00399e43d23928d8c47f1ba056d421b00270140a9990e471b0027001498543c000101c3c13448d9a22e351a64b2303800050844b45eb038bc120f05, 0x8e47611123e5163d138fc524115908346a962f8401a000101c506730b45eb0384c2a2f18864661b1a87c6e211c2601c00070107c5c73140946c85981bd00370a9f87adb500b0d24a, 0x6807db6e3500a06a2c85821890c870da1f1003800aa56710d8013074ce272a49dcf06a0012899a8280001c6020013d607098545e31043212a191982be21b1a833e61f1b83bea2111, 0x8e40e150c86c3e209d4b92c3e00010222ef581c120b0683c2213188cc6a371c854321b0f88191f0f97d0bc3624a029ce4124cd14680d0001c04cf170bda208000080e20180be7a0d, 0x7c40020445deb03824160d078442631198d46e390a864361f1025058254ea28f43e0006808111784bd631198d46e3903854321b0f88180cc4b100001a020445e12f58c466351b, 0x7c43635067cc3e37077d4423908753b1def078bc9e60d1031de81f3e5003a020003404088bbd6070482c1a0f0884c62331a8dc72150c86c3e20647c3e5f4072b12d961f311f03a20, 0x38d09a577d0201a22a503d62b70b8ae96070017d2c0f06800301a50ac44408001f108262081c23320c069422215a980e00462409e07000080e087ac0e130a8bc620864254323305, 0x4212904d1cd281eb10c05e9607000086026149259cde693d612641e3e1fcf97e020007ca0274cccf65bd60709323e1f2072f2558e552b231081113300301a50888574703800f940, 0x5d52872280002260861a12932ba158759c200051552af431348c99328ac3e004e99a8007043a494cf183419c1c0eb6d402c620d80e0037a9012080000a809d331f00f02184041b00, 0x40003f404804586180d03508085088856a6040004c1d04020003458888720d0680028160927c401f001993a070a058241f102653e4d03800402811528e23415ae84000069b04c1d, 0x18530111a800c69a048d00020110d0c499090ac000d04a69541d11000eaaa0488000080f9a01a094d2a83a1f0018cea1d06800f4af0902000072c92cb4604b8200e00041e95e12, 0x1987c241aa43048c525b8cc002b1007c7a49a40cc301a4d3044c465d8cc004f19a31801119800feb40893c00140b048c68e549184c8624800c499090f400180bad06e00198706a35, 0x102a8eb389ccecac1905a954462420a4560003bb83e602a95840aa0c05d801f000086c326ca8058e9753b0400003bb83e20158d06adb500cc9e14249ac942c3487c002b100d06a37, 0x100002609462752e53481e4903a53880005d400983e0003bb83e972a9584075550ad802c050511807000080eee0fa5c40759c2a8ac554cae9800a46054e06d148b0000203bb83e97, 0x2ea005617160cd461f3a2781abd200240025542f438413a8cc00800427c1a1fa58b00007402752e544fabc1a3ba60ac0020098253a972a2bd203b29a9d0647048000e995d07c2820, 0x441001000038256a140b22840572c0d18e9f180a056140027c102814000a477470e68a3400265741f100000e20048502c5d400ae748a0bcecae58164f18e339e8c14609000800e09, 0x974aa572d9602400090449427230f0200014038256a94100ac102214044dc2539a2038413a8200033518a000080f9d04428088cd7a9e20088008820094ce28000213e2c1107c2290, 0x289dd1c38a602000800987ce884068ee9814001a0c4540980012800906034be0884cd05256304727c088017c5d0f9d03a395884c003d4207c22009c4e4261e91c964c189dca25e19, 0x1da65742912800233866054220004198c00740044a21ca60891c1508800047d1100010663014470c60e000100745054200936a596e27088000470048000e0804a00229d4b8502c8a, 0x3019822130307944293a210762700009641e000094a060001c106033044282502014000503012540a9407a4d23020027142060140a00038444a159c080561100020cc6004888dac2, 0x3004c3e7442034763f3901400010401c449212c8c301a92af8061c0180010663001c22149c4e40a270c8a2760192c8c02000289c320704180cc110a04e85415aaf84c58420a00008, 0x6194c86b9008000605a10340c010b862701504198c08460110a6c30880004ab068000601041800e050a83514182c0800a0001820c0070aa4515232c49c4129074a81a0003a001066, 0x170bda3038bc2a1f0c8681c0094018140001880b85ed181c262f0a87c321a030001c10603300c0b380a84c02945a898e8840e8ed54721f8040005018041066300602f42030342254, 0x118ca8aa40e800020702954101c18a85344b0d0655a1119044000503954109a25d013214191e15a3d0e000220e6604c2800011ec2600012c02200008b85ec80400002562c251c110, 0x88701f4c523a43800008445e9a03814f082110b47e15a42903800008c45f383604400026c82000010281caa084d12c383150845742d0e9c95a0f9c1b00e0000844380702954109a, 0x38c4222350840e81a16ae04a00008143a1f100bc62236751494a47487400994f934400000aa9341b0f800020504071329f26a685d1c68c262f188dc66341d000045e314d2859c4a, 0x8c41233058d41a37078e4228024a62082405000043a050f8405e1ba005020000087c3a07028968026108414c2a412e02410000043a070d041707115040001d50842706c13000021d, 0x9e9b010000282c301e07064453b0b4e80e000081c3a100e01534d713021714c0f0a832bb02800020508071ae264d0740e1a091e1043f152ec10000084010e30e0740e05173461317, 0x38607c743d02c1a194b27070525c1885a0c00110b60903270180b000040a0b038382a1009b74781b109380e00011d82000028040e0b9d4ec32060682042c6389081c0002cea773c, 0xa01d41800064e01008000040a070c0301c121184cd0629c8eca13b5f86418000088c78e13a80e8013001d0f40b0900002070803433474b2701c2334188a40e001d0f446070000a01, 0x42b54e1e0c8392c9c2e114f468530b47284038000a010c0203c1953ab40e31151a0c4a65b92072740700002050386010313418819389ccec32060694088bf3a0ec100000b84061b, 0x3838629f9d822745c2d840041506008000503cec10964e039329f2903800010281c5e5d31b389530a288e98170730cb45b0103800026b008004c202e41c009c4e41000028043007, 0x1c10031000c0001319d4062e77344d64a01800065d040000a0700cec100e18a7c045a319d4062e77344d64a010000a070083804ac108c676089d1e15a160bb85462e010000a01, 0x40a0303820b45957b0c460a0ba400816110380002041e15a0f068000e08062bd520b05800060508036840c0000e70080001c0202018bc621131b389530a288e980f3c1c87e03, 0x602ca002000040e9f0580002074c80800010280c0e08178c4162306839945c010b41e0a0b8104416482208e01000040e310588c042d068bc1cca2e30d7a470780004083929c1e02, 0x812060380c02e40080006050b80c00080380c080300018160c22024000903018000901254040004014074204800040b0280c100700830125e22391520a47859ca221f0200002]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 1581345 1006240 autsM_0 autsA_2 autsB_2 specs_2 [] 9 9 511 63 325 45 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1006240 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_2 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 503712) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a471000564710005e2710, 0x5a481000564810005e8710005e6710, 0x568810005e681000566810005e4810, 0x5a491000564910005e8810005a8810, 0x5e69100056691000526910005e4910, 0x5e931000569310005e891000568910, 0x5a461800564618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5a2818005e8618005a861800568618, 0x5e4818005a481800564818005e2818, 0x5a8818005e68180056681800526818, 0x564918005e2918005a2918005e8818, 0x5e691800566918005e4918005a4918, 0x569318005e8918005a891800568918, 0x564520005e2520005a2520005e9318, 0x5a272000568520005e4520005a4520, 0x5e6720005e472000564720005e2720, 0x5a492000564920005e2920005a2920, 0x564628005e2628005a2628005e4920, 0x5a8628005e6628005e4628005a4628, 0x564828005e2828005a2828005e8628, 0x5a2730005e9328005e4828005a4828, 0x5e4730005a473000564730005e2730, 0x5e933000569330005e8730005e6730, 0x5e934800569348005e9340005e9338, 0xb9062010b1062010910620108906201, 0xb1462010a1462010914620108946201, 0xa44620109c46201094462010b946201, 0x9188201089882010bd862010ac46201, 0xac4a2010bd482010b9882010b188201, 0xa44c20109c4c2010bd4a2010b4ca201, 0x9ca22010bd8c2010bd4c2010ac4c201, 0xbd883010a4883010bdaa2010a4a2201, 0x9c4e3010bd8a3010b9ca301091ca301, 0xbd4e3010a48e30109c8e3010ac4e301, 0xbdaa3010a4a230109ca23010bd8e301, 0xba0c4010b20c40109a0c4010920c401, 0x8a4e5010bdaa4010bd904010bd8c401, 0xbd8e5010ba4e5010b24e5010924e501, 0xbd925010a49250109c925010ac52501, 0x8a506010bdaa5010a4a250109ca2501, 0xaa506010a25060109a5060109250601, 0xa4526010ac506010ba506010b250601, 0xb4d26010a49260109c926010ac52601, 0xa4a260109ca26010bd926010bd52601, 0xaa507010a250701092507010bdaa601, 0xa49070109c907010ba507010b250701, 0x9ca27010bd927010bd907010bd50701, 0xa49280109c928010bdaa7010a4a2701, 0xbdaa8010a4a280109ca28010bd52801, 0x40bdaa9010a4a290109ca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0xa400000094000000840000006c, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x55400000334000001a400000194, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x69c0000068400000674000005fc, 0x78400000774000006c4000006bc, 0x894000007bc000007ac00000794, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xab4000009940000092c0000091c, 0xaec00000adc00000ac400000abc, 0xce400000cdc00000cd400000bb4, 0xde400000dd400000d0c00000cfc, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xefc]
private def c_3_0 : List Nat := [0x569314200328edd0e97510598690395990ba1211a4b2439800ca821db307c57399d0ae001f2440e272b320e6000e1fc9c7350a88ae570012c76fb399cc00a15115d98006639cca65, 0x5083d92ca3198c0065230b97ecb0183d6ca2003a0f07e261c80065369a076cc1f3a0d2cd673a5d4724115ccc7348938fe198034602d36ab59b0d96db71bab607a848c2e6595c009d, 0x51000105603b21b600663a0f0a248938e4bf00020ac546428800651db307ce8319d122082b1cd90782a18c00651db31d04e3918d00810b98c00651dba1d2ea75bb082cc349cd44ed, 0x194d06d1dba1d2cc750f8825731a411a9d331d100810d9382e7e2b800ca3b660f806bf6da456ca24ea740065078413acb2327400651db309c03743a5d4a2262d96a0f2c2856246, 0x2b9a0c07c0c1bd3a8547970708c388093a0080404ae684ea40e22703b213a000f899569d003198f0e4723c52290018cd00929b198e623680100810c1a00065743ee2a3b2594d2863, 0x41484e6c3600166b4302740065318ecae6d4a12e006852406070583c26150c86938529d3d860e08c5106c4cab14800ae68481c44e07642880057342151c5c1c230e202460020101, 0x7f3f4d06c02814006334138367d029c0307b3793c54a8078cd3c0500180182a53859745c2eaec5400319f49c681c1bc307c3014544a80529828ba2e01576050003c6a9f510004cc8, 0x580d8629f0280026145d32cb8314c8340065318ecda9425bf1fefe7e814e29d271809e7c068314e150b2e9965c18a6418000c320a47906a9c2a166283400651d9b5284b4e98df8ff, 0x230454a0c0c8b952082a9d5344006800ca844690018003298cae3b7f9b5284b7e0a5fcfd4e9380a8f4601400651d95cda9425a749c637e3fc52fe7e81520710e030f6183e1c0a20d, 0x5905000650c8b826b22325012c663988260032814c6e9753add8cc3495cd04e4ebb4b20d5d025223e0604d8cc7310340019120b9521300194c60574ba9984e4e965d6ec769a4ae68, 0x3c1f49814001941a0531ba5d4eb761a4ae687684c28412323574402c024eab2018416c1300194ae6334014d20d74ba9d6ec7684d98ee783c5e80c4a210080922901eab64d244224d, 0x4a2100809229016c9a088f564912683000650998c0ae975330ae681f1048c8d5d10012674880d6c106583cf07d26054006534c02030274baa39068f41e3f089042e430c91286460f, 0x9800ca410680180c1308300057319a00a6966034270080850182e122a572150e0a4ac734a01400b65296c52000883d961c001e0fa4c59ad0be15001941a6302ba5d4cc2b9a02a0c, 0x328e858002b8150c04060056c0906a50b3004c820aa871384d1e243a8a5342a1b3284e0032914540032900520002a1c58571208940a71b09000fb8004d1e2c1129cf816120004901, 0xc014814164114687810c51c8f428e06c715603c3cad599303c00748505cf3763c9de3a0a000caf01d000caeb170000a862b810180d00a656c094a1644e966401ca815518b04e00, 0x590e812f1799347a91150004e054315c080c0680454480f165da9404a44802c74bb05c1e000150c5702030b22708805468718a1498b5588641e8e479c47040000a84e5702a18080c, 0x6b9c43d01153599ed16ab4c580032b38540032b343c002b89c22054301018011487940b90e32c5869154002a1342a4060130015c4e1102879402c430101801748b9d80d2cbb5dc94, 0x9a5d08270087062851528c788b418187e6b16000ae0543010180d09a104e014b8706285081d49ab411141166b030a800110e32c8e2c428559e1e4723ce2380e0003c2a0f0020030, 0x81400054315c080c008344e134225c38594a25412580c9a494a34d1006291428f0260002a18ae040603426974209c021c080c4ea2a160906c224b1f14e0e0e0000a862b810180d, 0x1426804085c021a3b034389b1784892323308800c9650482400009d832cc390f8e81c00194761900014d0de87c6cc62f00a6c020002b7a2b1b178684aaa09800ae054304cd10f, 0x32b84580032b88540032ba8440009a01021700888d212139d8380d4d848005925a6c4e000284d00810b888e26e348046412121d8ee1d2c92ce8a53d0f04c284caf48412001948c24, 0x1969843000196421c001963e120001426010908a20e3748aa342c180c435113b07048010001620804085c02763f071549b0610ccc740d9c622258c45838006fb80620032c646000, 0x17c72491d8f4944a126aa5240d60686439229184492326c3640607082f938520180002292c1fd26b5290c1461000245b40742af4040700208fc7a080c122da042157203018009885, 0x280426fa01ba5ec227b8b80eec7cbb85e3a553c44af308158129b3b03406006331cc41000195f007000143c136834806aa12c522cd403c5e211201800cb13038000a1e683480213, 0x1538dc8e514040a6e60326c48323b02ce02d1bb100c0007059880b0001406071404cd231160a9c601069d80809380380cbc030000a07140b472bc3798416bb048000a8e478e40e00, 0x382b8686f0c05d047104099900100014061a038742669188b054e3138c94a28008dcc87057058406f0ba08e208133200c000280c0e064a2a8483264b28c803000140607099a4622c, 0x58dcc8c9178900e7004058ec0b0001406ca178900e083b25050c4058b4e00b000040a9d0e820000101c000c0000bec06000284c02030d1a462071607454e3138c94a28032bc4660, 0x381c00060580406050f4059e25552e93a082e2142a113d85cf8232f22c0c000082c0aaa4eae8b8081017514110002c220b0000406051901c3c2f67a602880409a82e15088000605, 0x1a85000060181c027d3897c36b409800101108018060c069d8121838024001005a6c20000804c2253080000c033484c00120884020000881c0a2809000100b550440007040200006, 0xd8240003088141010030250270020b4ec0d4418488b749054040a44ae06a09000040c03381f0fa71108540001018440a0b040400c120484c2e813e1c008022f8b4ecb10683d12c4, 0x50240e130907d620f19b0c020003814222b098000e03031bc0e000380d000a0000426090001c06013d80400050081806070a2cc12393805cfa710d81c00010300c0eb30485cfa71, 0x880c1c010001006063800c0007028e4080000820ec0100004200d00800021006004000209005780200008206101000021209aec04000482810010304008023b2241a01000041608, 0x401]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 666115 503712 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 162 38 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 503712 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1037984) = true := by decide
private def ptags_4 : List Nat := [0x5e671000526710005e4710005e2710, 0x5e681000526810005e4810005e2810, 0x5e6910005e491000564910005e2910, 0x564618005e2618005e9310005eb210, 0x5e281800568618005e6618005e4618, 0x5e6918005e4918005e2918005e4818, 0x5e4520005e2520005e9318005eb218, 0x5e6720005e4720005e2720005e6520, 0x5e2628005e6920005e4920005e2920, 0x5e4828005e2828005e6628005e4628, 0x5eb428005e9328005eb228005e6828, 0x5eb230005e6730005e4730005e2730, 0x5e9338005eb238005eb430005e9330, 0x5eb248005eb440005eb240005eb438, 0xb9062010910620108906201005e9348, 0x94462010b9462010914620108946201, 0xb988201091882010ac462010a446201, 0x944c2010ac4a2010a44a2010944a201, 0xa4a220109ca22010ac4c2010a44c201, 0xb9ca301091ca30109c883010ace2201, 0x9c8e3010ac4e3010a44e3010944e301, 0xba0c4010ace23010a4a230109ca2301, 0xac525010a4525010ba4e50109c90401, 0x8a506010ace25010a4a250109ca2501, 0xac526010a4526010ac506010ba50601, 0xace26010a4a260109ca260109c92601, 0x9ca270109c9270109c907010ba50701, 0x9ca280109c928010ace27010a4a2701, 0xace29010a4a290109ca29010a4a2801, 0x34000000240000000c00000004, 0x14c0000013c0000012400000114, 0x19c000001840000017400000164, 0x5640000055400000334000001a4, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x8ac0000089c0000089400000774, 0x904000008f4000008dc000008bc, 0x9b4000009a40000099400000914, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xdec00000de400000dd400000bb4, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf1400000f0c]
private def c_4_0 : List Nat := [0x3f1915535914077107001f5a1c1b451f0005443c3e11480f3d7a7b247c5a7d2d7e3e00443c111100053c443e400f482e255a3e00014b4c0e050096a501056901, 0x1f004b4c07031e5a151c1b4515003b0543115a691b45282a5f291d5915006c6d0303004c4b053e1f3b43075a691b45282a5f291d590700332e1e616e8520841b, 0x50005037982838d96071e1b5a0300443c0f070003753a03004c4b05070315443c1f2d481130682f12540300053c445a691f24278e488f11401f003d450f2548, 0x30515403d3a4b4c0e211b093f171f00030575152109a13822a03b1e17501b455c2a150003054b4c0e443c071648093038641500727339090079828da6092107, 0x12651f0055561a150003053c0b0d4d0c0e15581f20502447462c0c000302046b20004a49321f000306086f150003054b4c0e15401f443c111719571812650300, 0x5b2c0500753a17000c05170921163a16000c38221715167423184e17000c1f0c00031f0938170b74154439076364321f001615171f1f000305195742180d4411, 0x50379173d1b5a1e0915513f0209000503793d177a7b7c7d7e5a090d3f1957531a35520900794d4a421019673f130e41090003050c16172109380b743f391b5c, 0x9f023f140f610a0005a6af170a3d7a7b1b7c5a7d0b1eb17e817f800a00b21e0b000503a617a7afb0a8a91eaa5aab1bac84ad86ae8788898a8b8c2a475c0a0a00, 0xa005d5e2b0a0009750a0b09001b0b5d5e2b0b000509750a1b8384851e691c2a285f291d590b000305097576770a5a1e859697a084a29878a399a49a9b9c9d9e, 0x704d080e000a25246667310e00030a0b248d8e27608f90919293949530623637710c000903050a614427060d01704d080b000309833d0a2a5f470d4407252666, 0xb302e4a680d2f3c1154120b006667310b000a055a0a000a0b0c0a00240c6667310c000503090c690a0b248d0e302e4a4f0d110c000903050a0e614427280d01, 0x1090508070007056105000b014d0100090501010009030d0b0007094409000b07070009030a2d967e1785847d7c0c02077a7b07000a6c6d340c00030a098d, 0x70102036a010009030506030009030a020200010a090401]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 666115 1037984 autsM_0 autsA_0 autsB_4 specs_4 [] 8 8 255 63 71 31 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1037984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1045664) = true := by decide
private def ptags_5 : List Nat := [0x5e2c5000526b50005e2b5000057063, 0x5e9350005a9350005eb25000564c50, 0x5e9358005eb258005e6f58005e2f58, 0x5a2e68005e9360005eb260005e3060, 0x5e6f68005e2f68005e6e68005e2e68, 0x5e3070005a3070005e9368005eb268, 0x5eb278005e9370005eb270005e7070, 0x631820004b1820003b182005e9378, 0x4aa020003aa020004b9820006b182, 0x3b2820006e2020004ba020006aa02, 0x543820004c3820006e3020006b282, 0x6990a0003990a0005d3820005cb82, 0x6b18a0004b18a0006a10a0003a10a, 0x5438a0004c38a0004ba0a0004b98a, 0x543920004c3920005d38a0005cb8a, 0x5439a0004c39a0005d3920005cb92, 0x5d3a2000543a20005d39a0005cb9a, 0x5d3aa0005cbaa000543aa0004c3aa, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x112c000011140000110400001054, 0x1544000013240000114c0000113c, 0x19840000177c0000177400001764, 0x1bdc00001bc400001bb400001ba4, 0x1cc400001c1c00001c0c00001bf4, 0x1cec00001cdc00001cd400001ccc, 0x1ddc00001dcc00001dc400001cfc]
private def c_5_0 : List Nat := [0x3ca3256a207408cd429cfa9565cd0202ea83d900e8cb9c400ba7945611940d3a954080baa31de3da7149bf8700800b042d56183005cb032c, 0xd62c0025284a1d104e4463820058442000618e9c0b0c01cb71618059b52655b99382000d4abd8b2082080400432100009822d0400ba04080, 0x6034900a566e093c0010c9224889000469864440014aa4c0c0004206636518b1ac0a1344d418b00082594684414260da8b01a8583d80c06a, 0x8c70580042d2a9102891966200046c28002021188b52352d9062131f32200020220f0c30299080020f044c18930287800202312a90849886, 0x42060b1e84a1382fca88000410b106048664143a71c3c0010418baa404482f1c035070e0008d0a3debb1c140577cf16ab0a140021030ec8, 0x8002d9080010602110b01a040040ac420008183000a10200100410c163d09812199050e39385004c79682fca8f004e1402a3c0478a70580, 0x404181000428a02000884808002026c0800a062433408001049408002107810014223]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 666115 1045664 autsM_0 autsA_0 autsB_5 specs_5 [] 7 7 127 63 53 16 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1045664 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_3 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_4 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_5 G hModel
