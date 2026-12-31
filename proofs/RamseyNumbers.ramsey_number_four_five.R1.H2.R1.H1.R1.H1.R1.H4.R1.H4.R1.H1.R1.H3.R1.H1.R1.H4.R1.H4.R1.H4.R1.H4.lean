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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 746529) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,6,5],[0,1,3,2,5,4,6],[0,1,3,5,2,6,4],[0,1,4,2,6,3,5],[0,1,4,6,2,5,3],[0,1,5,3,6,2,4],[0,1,5,6,3,4,2],[0,1,6,4,5,2,3],[0,1,6,5,4,3,2],[1,0,2,3,4,5,6],[1,0,2,4,3,6,5],[1,0,3,2,5,4,6],[1,0,3,5,2,6,4],[1,0,4,2,6,3,5],[1,0,4,6,2,5,3],[1,0,5,3,6,2,4],[1,0,5,6,3,4,2],[1,0,6,4,5,2,3],[1,0,6,5,4,3,2]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 1581345) = true := by decide
private def autsA_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_2 : autsA_2.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,2,1,4,3,5,6],[0,3,4,1,2,6,5],[0,3,4,2,1,6,5],[0,4,3,1,2,6,5],[0,4,3,2,1,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 255408) = true := by decide
private def ptags_0 : List Nat := [0x5e47100056471000524710005a2710, 0x5a8710005e67100056671000526710, 0x56481000524810005e2810005aa710, 0x5e68100056681000526810005e4810, 0x5e2910005a2910005aa810005a8810, 0x526910005e49100056491000524910, 0x5aa910005a8910005e691000566910, 0x56461800524618005e2618005a2618, 0x5e66180056661800526618005e4618, 0x5e2818005a2818005aa618005a8618, 0x526818005e48180056481800524818, 0x5aa818005a8818005e681800566818, 0x56491800524918005e2918005a2918, 0x5e69180056691800526918005e4918, 0x5e2520005a2520005aa918005a8918, 0x526520005e45200056452000524520, 0x5aa520005a8520005e652000566520, 0x5e472000564720005e2720005a2720, 0x5aa720005a8720005e672000526720, 0x5e492000564920005e2920005a2920, 0x5a8920005e69200056692000526920, 0x524628005e2628005a2628005aa920, 0x56662800526628005e462800564628, 0x5a2828005aa628005a8628005e6628, 0x5e48280056482800524828005e2828, 0x5a8828005e68280056682800526828, 0x524730005e2730005a2730005aa828, 0x56673000526730005e473000564730, 0x8906201005aa730005a8730005e6730, 0xa9062010a1062010990620109106201, 0x9146201089462010b9062010b106201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0x91882010ad062010b4862010ac46201, 0xb9882010b1882010a9882010a188201, 0x9c4a2010944a2010bd882010b4c8201, 0xb4ca2010b48a2010ac4a2010a44a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010bd4c2010bd0c201, 0xb4c83010b4883010b4e42010ad22201, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0x944e3010bd8a3010ad0a3010b9ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0xbd0e3010ad0e3010b4ce3010b48e301, 0xad2230109ca23010bd8e3010bd4e301, 0x9a0c4010920c4010bd683010b4e4301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010bd0c4010b48c401, 0xbd504010bd104010b4d04010b490401, 0x8a4e5010bd684010b4e44010bd90401, 0xaa4e5010a24e50109a4e5010924e501, 0xb4ce5010b48e5010ba4e5010b24e501, 0x9c52501094525010bd8e5010bd4e501, 0xbd125010b4d25010ac525010a452501, 0xad2250109ca25010bd925010bd52501, 0x925060108a506010bd685010b4e4501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xbd906010bd506010b4906010ac50601, 0xac526010a45260109c5260109452601, 0xbd126010b4d26010b49260109c92601, 0xad2260109ca26010bd926010bd52601, 0x925070108a507010bd686010b4e4601, 0xb2507010aa507010a25070109a50701, 0xa45070109c50701094507010ba50701, 0xb4d07010b49070109c907010ac50701, 0xbd907010bd507010bd107010ad10701, 0xbd527010bd127010b4d27010b492701, 0xb4e47010ad2270109ca27010bd92701, 0xac528010a45280109c528010bd68701, 0xad128010b4d28010b49280109c92801, 0x9ca28010bd928010bd528010bd12801, 0x9ca29010bd688010b4e48010ad22801, 0x40bd689010b4e49010ad22901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0x12400000114000000c4000000b4, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x55400000334000001d4000001cc, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x674000005e4000005dc000005d4, 0x6c4000006bc0000069c00000684, 0x7ac000007940000078400000774, 0x7f4000007e4000007cc000007bc, 0x894000008340000082c0000080c, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xac400000abc00000ab400000994, 0xaf400000aec00000adc00000acc, 0xbcc00000bc400000bb400000b04, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xd1400000d0c00000cfc00000cec, 0xd7c00000d6400000d4400000d2c, 0xdec00000de400000dd400000d84, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf4c00000f3400000f1c00000f0c, 0xfa400000f9c00000f8400000f64]
private def c_0_0 : List Nat := [0x61110f2a7088a257aa001d1ab0898d8578843d980767908ca5e0122f26d554f119bd6da9003fdde2016aee9e00b0db2636d13cc401615e1ec4c30303c662003a4c660009853ce874, 0xd4db754605d0a3565f34c01852b2f110fc7908ea4009272178d0c19590c2479d5800e931b0db2da60a8d488daa2fa49c85e34304867953848512bd5002c36cb698263002f390fc69, 0x3fd3c44bd15081ddac001d210d5b0db2da2730546a5aa2fb93565e340a182ba219194faa001d2c3086adb2da60a8d484f002f391226961110f211958a174a7236a801086ad86d931, 0x3a585ab08d4ea8f6601debd3700788942479d4800e8d5b0ea8f63b84183525fd60bcf21150a6b5aabd72d90606d7800442c77eb801ad5d88c58efd68004029776b4012978094f212, 0xd6000e9a973936c36cb6ea8bf31d60bf5a793faac229ad72d9060698800e9a97393755afb0db2db315e211547908ca5e14f119bd6d3100178d0f0d7802c29b803c4247912cc75400, 0x2f9c157b200586d96dd82f04a9a786c6502905a0b60001603907b100586d96d1326de3acd8003582d940305482d600176831503e51ac00586d96d98ab358bc130c1e331000945ef0, 0x720d3223db000e9a9739376079b0db2dabc4287367b54d3c363b300586d96dda03e5307d70196db5005850699116d00161b65b50abcd82b26328883bf65007888818bd4c07f6600, 0x2f1bd54225e8a85329db000e9b3d4b9c9bb03cab2c36cb6ed8bdb50dede0d29d60b536b6a79bf6a00b086c1cd34ca80de028e6dc007473934f3613f28439b5da802c36cb6c0134f0, 0x308f19bb5006a6c3004d099585f98ecd82ea2a06cf3310058446bd5b080e0986a02c68e8d9801fee9102f56a3736b526200b0cc760acd9ed6511077eda009a7808c16bd4c081e000, 0x5844c3a4dbe1d631078b50731006a6c286130e936f8758c4612a150310486004c5e1a9b0ab0bdb52fa6d0c1c759a6542a0618cf886001e488c234ca8540c43218007472398c03b, 0xd981a386d01a6366004317d567fb0a6541b201c736600786a6c28698ab36c5fda97935b360ba8861b3ca180161076cd33b3004c6c29b8017b6bb675b0838443ced8000f16998fbb6, 0x83094debc6c5b8625bb83776c003a219e1a9b0db36cbc5f5b86227145c1a114233350f2b6583ca878969550e00071f90e7732951b92d0ca1c0161128e534ea076d80086b097cfeab, 0x9502f7000d9ab10cf0d4d86d8874cedb6e251c8b1ee8318edc00bcb70c6e0902e1955db7001d15886786a6c36cdb0e578beb70c44e28b8342284666b2ca9b6002b10cf0d4d86d8ea, 0xa8d9ea768aa5a6af6aac56ad7ba47964feab036e8015b2c9fd57b9dd0000c038e6e401614c5aed600dbecd5886786a6c36c4ca836db85e5b86227b844120702e2af6c00b08945e9a, 0x51ed800eb6107088795b8036700b0a6d0cf0d48950ebc1889df1100c819d2b737a1c0086786a6c3b3566df6dba5e09472eadc0bd052a14ecc0074b0db2c563b70c44f64b83422166, 0xb2800f961d9a6d0da943ee558ab5b83cd20c9521c0074d9c02c29b433c353624c2810eac2f6d56e0f34eda556531d90f9630faf0f8005023d23b6db001591095014c6aa6107c883e, 0x7821b670043a66ca5b3e6d55cac129f00161b13c10db38021d33654dea4f8eb61070aa41469f00161b13c10db38021d33653e26c1866951a5582513af0f8003a240fb65115917963, 0x6a7a82003a4518846a00003a255e3c000562f3915c00439acd48d0ecfcf6572b3690e00439a8d6ac5d1583d503da340074a254af3512bd0cad42430783aaf43802814143002c362, 0x4fccb2a1498904d701ecc007c3f8995856a824b52003a1f10f02572b1aa1d784fd0c7b1d509d6d4a18c28940d4a81042a9519c1e104b258013fa0caa1e2d3380d0696086a4000c, 0x1e9019c40001d2104dadb047a406756c0065314aab600a823eb6a2001d12da93e21c3a269fa18f6bc55bc28456a1b568839750be81b3730f0ce8c954401a0609a5800a0516582613, 0x562b8926831502541007274920060ba8863d3cb3946516901892ab6a444541c1a04a444900395c6564b000e87c4b2b0acaea8546b87b72582a55da9d7aa95fab562b2a2ad9a18243, 0x31191cd11001f09256560767ed543caa1ee581095e0841d039d68316c44007c24959581d9f901b1a9132ac0c0350394002f5e098603a75ab800743e1012c87a8544f6907224aa41d, 0xd4800e87c24959581d9fa1a8543a2101b0d54b21e815b9543dcb02780e9d6d4169f40c104f39400746a991b446460340e13ad800e87c24959581d9fa1a8543a2354809643aba8111, 0x24800e87c439012c492b2b1b01d9fa1a8543a2445cba946312b694200027ed86aab366a041a536c616d0120817708e8387f4a0025129090b4ffb60001c20da9418766003a11878da, 0x9f9ed0d42a1d13528c624a8921024800e87c56355290f9521c3b3f3da1a8543a26a518c45020c5c046d184922c422e0044900126522d248003aae24898603a75a50001d782f1d439, 0x4398dd6c2799107c646728c825215a41a4ba4081cc6003a1f10eac6a8767e863dd0a8744d4b111894248342682080ae20074b094722975124013f422e00a96001d0f8ac6aa510e1d, 0xa9572bb5eaf874805f43841189e231381eb78cadc0074319f09256a81ec3b51a9100bf2a941a450c25d1108ca731800e87c2495aa1603dd46a55caed7abf53aa55ab15951074805f, 0x2333c86546e90400743e21c80492b17ea151a9105e7403490000743e124ad50b01eea352ae576bd5fa9d52ad58aca88805f31add2066611107c41671040074319f09256a8580f751, 0x20542a27b7224aa553aa124d0124590d96c1234249d9faad5f416cac5bab572515ccb1744c5e2ee63001d2a151a9390810861c509a43233799e5524800e84034c2187141d9109ad0, 0x4584915824da84227f1844a12ba3e3103c576c91d6a2a108d5d047000088e82440848e003a10116c308e0b144ec5c7c367c5b808d88281084f8005ac546ab700315f4503e000e841, 0x5b20c0ad9000b4702374b480074bfdfb047ca25ea0743be5090cc10060b0784a788d7a2a103b96e003a5fefd822030d16124d91cf944bd40e877ca12188e003a118d6c43e00080c3, 0x111c20447002d9060631800e982c560c832b8a1a21240c5e10644e5d2b588cc1795cfce4089111647001d08041318ed868b3004b058a3fa84601123add831284ae9a4d9c58c88200, 0x20cac8114849a08fb530542a27b48d484e11a9ae9175419112ab576eb0ab15a5139520dc0c11c00592e405ca003a1065714344262640c111cf63b45844fca117ae8c63816415d224, 0xc19f8228b1dd44f752c21f08200c11f9222f60a6b5cbd1487ddc7e004acd06072d4122e5001d25668300476b50a8a2ea44423331ca003a11c82408430c9a3b681248c44661240074, 0x211422f094ae2600a21f222003a50e04003a509e6003a60b14493db05ce4d45b0cfc84508bc2529780030411948c024853f0031631248027f961891c0074201065647249a1cb82, 0xc2ed3223ae00130821056c00741d3e1d64d1830c9a001cbde5bb41d214332c0b261041fa780108a14d0e7692d0ccb02c984107e86003a136840061a2e27400044c232b180490b13, 0xad5a9456b2d1ba38714c81d2f5f1cd81e0000d950ef60003ddba58af800e958ac000e953a9800e964af000e963ae800e932990010c7b79c0a2340a150e9ebc268eab72d0abd65820, 0x958bd784d1d41e5b5b0585608e836d8000305e214722f7bcb60db40c83c0b05b00008e2724e2ab8002010558d578572602718cc986f4cbe60f96299d76a35ea9d9aa967abda2b169, 0x17870252478001e0bc1c8be3ef0000c0752078000e83b1d8008041563548ef08a36ab87bb00f0aec420800e83c1e0028142b0211429a1c8bf692d95c181e1982ba4df60005028560, 0xd0d8f47a4b269b4e571e15474c7428731c9c49c3e1e0020990b30f559b61e000b6a31c003a696c8003a68ac6003a646c0003a63a48009f9ec76c3303c228009fbc2848b3f2114239, 0x230027e390da1344009f8e83885ca8027e7b20901b4611e629e0c3a1635cf039215f208cb064b279487cb4725452e44560d41368012aca8402791004fc807b20985e0c3a140dcf9f, 0x408add03570cbcb83926af0b800a21af520020451b53f3da19e70209a0b4ba84c510d7a5001b8431c4081f500045e567e7b433ce04c82313a88fd97d6c72bcd2800e84e27000e846, 0x79c0883a92e2edb0ff4c9ba38d703a045ce91c3865e591c935784d001c4491c40811b0009f9ed0cf38110228dad4970dda88e264e25c004fcf68679c0881146d6a4830138b623804, 0x20901e06126d0a92d71d2f29f44a2d1c9a009f9ec8240781849b428a36a5a39d12f10897183acb89c41081ae000a83409042e000808bcae8a5b2fd29389ac82680081146d4fcf686, 0x73934005c09860200782b60013f201358742cfc51b47b433ce04412a8ea1f955e2152f4fa211a8aa6a3d2715a1c6d8e49a3c8692c164c969b27a7ca63b228215b5c013f3da19e702, 0x3022d08a1094a60e631609070e96d0009aac9f9ec803b61981161b42284252983bacc62c1b415d2706b8025b200d849429f004fcf64120451b44d61d09af2d1ce8908d84fa5cae61, 0x5184508137800813f3d935583b61a2cc09f0e21542110dca5d5066c8b46f05749bc9a0026ab27e7b200ed8660459053ed79793990a76d0460cd91709070e94f801593f3d90076c3, 0xa11572f9f3c663403a142b1743b233759e434f80038a10d934835c08ab13e28302eaa2d72329e84556eb3c869f001d2a4d7004c26583c54a63f84c61a64892c7cd271364f802a182, 0x2a800824d2027d1742cfe805197cc155b43a3c2988cad5c986a353aa555ba1903370cf5c8836801614cdb2dc31b83ddba902db7400ac5d0ec8cdd6790db40026904801c5086d3ec3, 0x6195072f8ac296b446512b4c859793680041268a0de55201855a814fab0635c619de5a770036072772a1dc003b3030d3e0026904809f45d08ab97cfe6340286d1519e465d0e872be, 0xda454268094a49200231ad90dd001d30edc0035f1f516d000e9863b800824d379545077a8b5db4ac5d1194f4296b78a84467950007720934df516bd4ea8282a900635c96d55bd57, 0xc2490a8da26800df89c562f0788c29ddb951a9d52ad58aca88c9283384120540012610411409d744d00104804d37954a983c56130a49c5e30eeaca1491868b6d62710dc6eae8652f, 0x1da2caaba8ca114212949dc583874c78484e641dc004984101aa4d9f9ec768b0927caaba8caf506631ac1e5c193b8027e7e422845e129495400498c904de4dc1e2b178c270c8f4ad, 0x24c21aa408c9367e7b4f8ed16555d1dc227e5eb650635834b8304d0012610406a9367e7b1da2d3e7708ca424693f955751920ed85ad21c0a9d28212504fc0024c209a406acfcf69f, 0x4d18f5c63001dc9308203567e7b4f8ed1655433ce044d208ba502b5aa09460d242335224779dc004984101ab3f3da7c768b2aa19e702269057ab65220c0e4a461eb522115bb8ee00, 0x34a49c81221b18b09c7d05cfc008cbf8d6770013493086a9027e863dbcd3e3b8122caa775391a886308ca4d2123fa6d6e630010092d59f9ed3f081da2d421294a10aa8679c0a890d, 0x2200089b5219618c4300110b2c72200082633793493086a903078ac262f19246d374ee46358ecf551a9d52ad58aca88fd2934391224408b1cb29c7d05cfc0024b547641319be1040, 0x3d1ba380738a6488002213482633790092d53f27ea2d7231ea02987d0102f1c7f1c4ee0031926107e13934826f203553f516b9194e7aa9d50ee6baad5ab1595110df4175001c3516, 0x820c8200c102814002010492633790c5183c5613161e193f880002098cde4d24c21aa403f27c4f516b918f4a73b911fc43478102f1521800ee4426904c66f20125aa7e4fd45ae46, 0x3d93400ed7f12408a00801c9a43410ac9200200a0890bb61a89a00203b5fc4915835408203912356c35124004076bf886282242ad86a24800516d22000f641954a0c0617110c002e, 0x204c03d32b64cedb5113b5c8a795198dca6909248c600d597cd23e6118c0074229140049219103d6c2180080fe7682892d626e0f1443c262cd58c6d4909200218ac1a82218005061, 0x3f8008028225b0d4dd2a358fc00205e48e45009e48e00249fa7f610f12400491090e1327372a0b4e2319ed76b0300ec487c4c9dc6efbd7ea9cc5f3f0003237428dc00e1931a4ee00, 0x678f400474d87024eb5a800560d412b0007923c25da6e2308550cd51968fee1730707aa165844fe003c9248f30991fa12ed371f08c21544cd9aa32d1fd24e10e270003e2cb313612, 0x954a0c2d6230f47a003c9248eb51ead838851056d50041e80080479786d421204c1d6c001e9647a002491c827b3c8f4572830b8438854d8807a003da8d040d02412506170b989e3d, 0x9508418825a8008e251ca69d4fcd8ee042825a8015c9c1d2f04a3975270012f1caf04c3075a70008b61adab9953f800804923a707a6a6ec25ac4156136503d001248e9c3d9fc82ac, 0x8bc1a360b3984d140729414a4002011d6c1c508203611832d400476bd46f47f5d2196af3a2408fe0018ded7400201248e3d3f9a96b5c3f4259a461e8008e9c5aaf04c3a98a6dfaeb, 0x441a36d3071ccca9b3ea345ced0980080479786d420983c6da80f331c8fa9a17235da51001016ac323b2a54529786d42098c41e360c3904d120728c142600202d654470e2843608, 0x195e434384192401796bd46f57bbec0d0c1ba4bcf0102c0d1a903d00100924709916857abddf5a1034306e92f3c040b0346a404c0074bf06c00402491c7a7f3cad5861328871421b, 0x44801af51433ce0544a35207a825dac0fa244cba4fe8950a6c046d8da24000307c351200a5530fe0041538fa0020ab24266000d42e82290008045bc8f6843224cb86a1741144003d, 0x33068708333000801329124a32c971989ccd62085762474a356c8b3c9a95c999583ccc0020070121283ad8004050a145b2b07045328b3523400131e924644e291998889248011221, 0x389755214004fec379cb028f83284828001324e5828130004ca249330cb2f9fcce8050c2cd9d33ac65006a58353a9419ac4138797af6121240017cf3180074ce1d00074cd3080013, 0x952d516794e1dc000a2490c5044a162ad87ec636a48660010261320504e12ed0f5b267354c3fedb519b81048710a35e72b42291a74cd9dcf04f3d3ccf96ad1711dc9e340b1e09200, 0x1007a4584bb6224673bfd9a6012050f0e23b800800a099990c7b79c08ef0976c46d8987fde0082438852ed1a229199a7871182df75b8dcccc005aa2cf29c3c000cc0a219055942, 0x154accc0021904141a1c20c9200208282632cbe7c7b99d00a1859b3a6758ca04c220341e96310a0430010014661e91482493f1040040330f48a0a09a18f6f3811dc8641561e25441, 0x20885dac42710400bb964ba853f3dba1f2131e139aced231c56241004fd1ccd3304c001305104a243293a15849964b9f24e66b1048bb3322cf2945726256300621414005b2850a11, 0x5b091f28d449040041964b8862e9f9ec784e6b3b48c2444be49200a14fcf60a82ba4488c1e139ac78253288600964ba853f3d829764115ba20821460f09cd63c1219241002ee580a, 0x433ce0546a40f5da2e713f8a322650ac947d859fca2003042f55b21194400409f9ed0cf3815108a6a61b74f0d67f15c92009f8de5e360c2106e009f82a592ea1104862e24a399ac4, 0x9f9ec14381b9253224460f1ac461e944774271144000a208e06f3f24a64488c3d8f1ac46433ce0546a40f5da2e289e254ca15928fb0b3f944000a208e06f3f24a64488c3d8f1ac46, 0x100a4459f926d8515d9ec144646085d0987fbd45613bc0524ee2bb182eb6fb9dc4a40024945773f3d8287ab1293b5182b1e411ac48253387742711480021743fc5671849480041, 0xccb4309d42094ee009fa153c263a00080515dcfcf68679c08148c10ba056664c5110e457d04c26009f99a562905a10cc009f8a8188533000a2bb9f9ec145284b58563c742304252, 0x978cc30840c8027e340ca143200204fc144128aed065209938a63d22a90ee8ba030c56e8109f830110441826009fa75081f3f00080522084ca651270f48aa49fa0d760a353d44274, 0x20a6d15443513c8b40519040023693a6560e20801773f410642649198565e1642a6c46e91703a4a3300125773f4106426a1422682c22748b81f261980032bb1c0dc320009cfc6a19, 0x412ec664127ba4488c274b42a844e88866009f8b89e0f958b01c84278027ea1428385b2b27801773f41064260a0b214822e74890469e20800813f09a082c85508cd76193da19e702, 0x4c66350ccfe0a4338c25ac2b26ca09e00098d67e7b053b5182b1e4a254d630119c43da11e08600098cc6a199f9ec144f74891da8c158f2512a6b1808ce21e90c82000c84e7e0a, 0x83220013f3f1dc0a068d9f800854dd6c414e3b801dc7e0701618520013c8213198d4933f0508530520a424564d77134004024cfdac7158aa48a46471442a0e04418a4004aa68b651, 0x8102832331a924824d74bd9fe2176a30563c6b11a8cb1a4148fc7f0c8008213198d4933f3da19e7020513c9aed460ac78d6230f68cb1a4148fe7e4c221420f0305a0e4d000380a15, 0x1027e7b0506506991223079625004c8a466b0e06a4e2839d462b198ba80740b4b5f01511a74a3651180081233025dbe51088541106198027f43a7855792d1d0ac00139f9ed0cf3, 0x958385884198014285070b6523300526974d158027e19419ed0cf38102932244608c7b461593a90ed1742c867f3e88c013f3d829183c0ca0c7a4e76b585c4a21ac090ce1dd09c42b, 0xb14cebb5eb359ed169b55ac42bd1c091ec1900100153f431ede702098650623a2514926a22d1c7035619f4564e3fa3048e97d8b85a130010066993522d6ca1428445b2916800660f, 0x118ae58500a9d46a2b0004c6596984ca663da8d4ea957ac569459fd058abb5eb359ed169b55ac475f0c8e0a6183b0ac00914d16046002004c6596cfe80503d22cc2640a463343c27, 0xd0114322b350b44e2e960e0a6a40c80080131965b3fa0158f4d42d138648a352828c5c0014079e82d000642632cb67f403d984cac533aed46bd53b3552cf57b4562d35ab528ad75f, 0x710b400401684c322e14113156cc607a48da229a916c37f2d4500009866613284bb48c1e6bccea22e0004c3396cf8f74046144245a002004c3361bc91c3c6a7f0ac00401965b3e3d, 0x504e61320c8ac508c0f5b26644a8c25ae45473356a2d10bfce22454850a2e208cac2469490280040098645628054c2648c0f4cea2d722a3ad84466ad6da2784af448ff372a0c65a, 0x7508400914d1783c00439add8d76d0f6a324c61831419004264e1335851aee2a8b04c014001acaed7a88500040054c2656c99db6a2276b9148ca7098008161bc914026a458040040, 0x7199c84ca1200254c9338fdc62400036541033a4032004c23cb418000282930992b502e20cccc26ec0f08540984781c206e82c3830e02c189d4130002902ad06ca820902e380bc65, 0x30d16b51400266570a00261320a04c502b9995c26002002aa2d7228acf4a713e0ca9841580056e32d1907ebf15800ce5d21300560020029d88799d45ae450c064f424140004864, 0xa9d9aa967abda2b169ad5a9456baf88db018001001413984c829516b91450871586062a7230921218005b2db6e984c82818a8b5ea754b955ee758ba56aeea2bc16830005ad70f22b, 0x1d099fa18001008a46123584600054c264d7bd0f6a2baa14cd4e281e1595e18004c264130c35c7b51a14cc508709800800a0c2055a13984c88a46358a056a766d8a6631d8576a35e, 0xf400e4252c2a8420020098e659558780130994cc26187f3b432e21087832002002826ed984c83045140acd562b64cebb6da8d7aa766aa08d4e31b3d5ed158b4d6ad4a2b5d7c72be, 0xb64ce6b6d9bce67419539e48c236b0907e8f7199c84a4600ad229a2d86400400504411065c0546d2e15801473b12000800a09861fc6ab65b6613299bb44e233d065308f108640040, 0x10014184dc01e3ac392fa181b0c00033281603d061b0003052820c80081b039c3566b70c002613209bb430fe0cb5ef43da8df2661b2b5fdc46109800800a09861fced984c88a6a, 0xc0f4f66114ab503420d9cc471b979c9b09a118008013249ecc2e21d86ce65f11b505200051007a7b433ce0546a41fcfa61409cd6634ad881d00d1180081003946d64253ca6c121b, 0x200f4931b59027688b035096237113ec40002004c927b11c25da204dc0036721dc6d640912a003600200f4f68679c0a8d480c1fcfa738dacce55b1026804ff8d1c44000051002649, 0x3c38856002002a12130d9253700100f4f63ba112dc5271e1e94acbda0bc0e80588a445011100081796bd450cf381510131b04211341f362c0520020025163ba112c98e2678f04600, 0x5313044000d8f426493da6e002011acc44281dd09c46178eb04000099ec7a1b24a6e0020118a1868b14849f4988385850000504c929b0d9ec454061a2d4e121e3c45622004fcf660, 0x67b309661594335a2c001002649101ec7b421db887822ad86dd828162005a23262c9982f30ca4460020028791b8692cc2a5658bc5a00200a412fa838585800090c100280002880b3, 0x6188026493d8490a305ba9c563c10000401b09924f68679c0a8d481e8ee84e2760f0455b11a8410305ba00c27f088b24afa0a88c00293b8b000401d8b0991b168210008001007822, 0xd8ee1301c0e0020eab0e165261c0021536260d8001440049155a465384c922bd8155161100100261b11b0d1620168ae1b290484542090002916c33d8f14f402a9845a000506c468b, 0x66b0d4e81099c84abc422a8bce21d3625e200002880092284586ad2329c26490e401d67212af1543a2f3883800200282649049155a4653845861b66a04e62655af8be2571269b0ea, 0x958581704048004a2f4d4add415064102a004c24cb41c000ecc0cd0c800800a04914264956a048ca708b0d9a1b0e08135003989956be2fb89b0ea0cec6541100028800922ab48c11, 0xa546a754ab562b2a22d3ea02172ea81be1a09800800161bb08ababd04400099fd86f26f849f0120005100267b248248a111e0b4f4a7d806cc309768659b130e0102abc4209860eb, 0x6eab424000482880010e8444f8ac5e3248da22a2c9c7a984c8a81362052a353aa55ab159511698a15091a52412004a598681f3902a0005004121d984cab827c562f184e921e988da, 0xaf09daf53b30448b5409938627a66854428f0b83644110000412980b835d015001026132354cecf57b4562d35ab528ad61e801c84a585504c000a200043a1113e2b178c923688a12, 0xa185881100024800a0084822a7270f6aa6a6eab47951aa54c260000900120a08cc2656c99cd6db519bb5e72459d29c484e231415adb1f84800400500413309904ac56c99d76db51, 0x1eab48c15000488144229a828140002822016e8b55a14000482702090002413798480011009ec2600088050c12004c02211000280209204c8221209915aeda1ed46484ec60ef14af, 0xa32bd014804060c27f3e8b13017333a01000090541440008442614539168d481ed08768057889d819148b1429b3f8216e08000242c1400be930170c8002a0a3d0580009098289c3c, 0xb03140120d8401c0f9586000080a04402090b04836170641004030247418000405022010b048360d0602e560c000440214042113425090002a400902826010a058121153914763d, 0x783a55051781c0ab80300012130505835299598420ad8281c1e000484c1816050681f28954153e28038197206000442808008242c1b09031401a0c4140e05034741800040502201, 0xa04ac8a2a110080008060042a4008858040d3302e80cb2292d61120200c001604850220101a15375b0bc11d002021b63a02000581201032802f040100c091d0180012080b0283406, 0x28242c170280028010880c08984107c0a0001050029a02000040108a100600008242c110505006a04c208340282ba40e054b4743e7080008001604030024008854068250008200e]
private def c_0_1 : List Nat := [0xa04018056c010000802a100800080c6181000040622c0a000200e840400014072e018000a039601000030485834030001006110a6d00600]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 746529 255408 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 534 46 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 255408 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 457376) = true := by decide
private def ptags_1 : List Nat := [0x7104b0006504b0002d04b0001b04b, 0x5c04b0006604b0005604b0004e04b, 0x5614b0001e14b0007404b0006c04b, 0x7814b0005c14b0003c14b0005a14b, 0x5e64b0007334b0007924b0007324b, 0x6c0630005c0630003c0630001d063, 0x5a4b5000564b50005e2b500007c163, 0x568b50005e6b50005a6b5000526b50, 0x5ab250005aab50005e8b50005a8b50, 0x5ab258005ab450005e9350005a9350, 0x5e2d60005ab458005e9358005a9358, 0x5a6d6000526d60005a4d6000564d60, 0x5e8d60005a8d6000568d60005e6d60, 0x5a4e6000564e60005e2e60005aad60, 0x568e60005e6e60005a6e6000526e60, 0x5ab260005aae60005e8e60005a8e60, 0x5e2f68005ab460005e9360005a9360, 0x5a6f6800526f68005a4f6800564f68, 0x5e8f68005a8f6800568f68005e6f68, 0x5e9368005a9368005ab268005aaf68, 0x5a507000565070005e3070005ab468, 0x569070005e7070005a707000527070, 0x5ab270005ab070005e9070005a9070, 0x5e3078005ab470005e9370005a9370, 0x5a707800527078005a507800565078, 0x5e9078005a907800569078005e7078, 0x5e9378005a9378005ab278005ab078, 0x5e9380005a9380005ab280005ab478, 0x4a902000429020003a902005ab480, 0x6a902000629020005a90200052902, 0x531020004b102000431020003b102, 0x4b9020006b102000631020005b102, 0x4c102000639020005b90200053902, 0x6e1020006d9020006c10200054102, 0x521820004a182000421820003a182, 0x431820006a182000621820005a182, 0x631820005b182000531820004b182, 0x4c182000639820005b9820006b182, 0x6d9820005c9820006c18200054182, 0x52a020004aa0200042a020006e182, 0x4c2020006aa0200062a020005aa02, 0x4c2820006e2020005ca0200054202, 0x6da820005ca820006c28200054282, 0x5cb02000543020004c3020006e282, 0x543820004c3820006e3020006db02, 0x5290a0004a90a0004290a0005cb82, 0x4310a0006a90a0006290a0005a90a, 0x6310a0005b10a0005310a0004b10a, 0x6c10a0005410a0004c10a0006b10a, 0x3a18a0006e10a0006d90a0005c90a, 0x5a18a0005218a0004a18a0004218a, 0x4b18a0004318a0006a18a0006218a, 0x6b18a0006318a0005b18a0005318a, 0x5c98a0006c18a0005418a0005b98a, 0x4aa0a00042a0a0006e18a0006d98a, 0x6aa0a00062a0a0005aa0a00052a0a, 0x6e20a0006da0a0005ca0a0005420a, 0x6da8a0005ca8a0006c28a0005428a, 0x6db0a0005cb0a0005430a0006e28a, 0x4ba9200043a920005438a0006e30a, 0x4c29200063a920005ba9200053a92, 0x6e2920006da920006c29200054292, 0x63b120005bb1200053b1200043b12, 0x6db120006c312000543120004c312, 0x5cb92000543920004c3920006e312, 0x4c21a00063a1a0005ba1a00043a1a, 0x6da1a0005ca1a0006c21a0005421a, 0x4c31a00063b1a0005bb1a00043b1a, 0x6db1a0005cb1a0006c31a0005431a, 0x5cb9a0005439a0004c39a0006e31a, 0x5caa20006c2a2000542a20004c2a2, 0x543a20004c3a20006e2a20006daa2, 0x5cbaa000543aa0004c3aa0005cba2, 0xff40005cbb2000543b20004c3b2, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x107c00001074000010640000105c, 0x11140000110c0000110400001084, 0x113c000011340000112c00001124, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x11c4000011bc000011b4000011a4, 0x1324000011f4000011e4000011cc, 0x155c000015540000154c00001544, 0x1594000015840000157c00001564, 0x1654000015bc000015ac000015a4, 0x16740000166c000016640000165c, 0x16dc000016bc000016a40000168c, 0x17840000177400001764000016e4, 0x188c00001884000017ac0000179c, 0x19b4000019a40000198c00001984, 0x19ec000019e4000019d4000019bc, 0x1a1400001a0c00001a04000019f4, 0x1a5400001a4400001a3400001a1c, 0x1a7400001a6c]
private def c_1_0 : List Nat := [0x45a7c626435e0e4af1294be512a974b0012a964a800956a06b06003a1ecc9820028dc180c0802d21ac0002d37ebf800f0bb0d5f8017bbe5f4008240ad4802541df000831209d697b, 0xe634006a966170d87c4627158b2c63000271288536ab6eb2c8f8b002359823c5000f8be10e2400d24988f1000228b5727611e1c007e4a0bb0c00c234f0a00230b97584005a7043b, 0x331bc45c8800f8be106400071339bd701d103af1800beda6d56bc61dd758dc389f138f5726ce031c1ab8018f12884e87b5c2f8c78f001d4f98e0f1d0f663c78016ebd31e38016c, 0xddaed8a4002e196e10da9548264eab498a4001dd443aca000d4765c89f2020c319d7193000984b86569a958b9c66432400bedff02ae130970c7735119588ec664322b92d8b5a4ae, 0xca238448b1c2edc0318fb50a4ae002fb2a27c49f4eccd2296d1b97001005ca4139f4ec713365571960034d2821ca8008104176191c711c1f57ea452003219451165482040a96d36a, 0x52894429b55b2c8f9d000904e7c5296338003a9f0cf9b001f0eb99c3290cf9a001005d98c29c4fa246696470a5cc8032587c419b30003b2e44792002b85c408264b2796932fb2ead, 0xd1000502b70e840040168f1758ad000084417c67c00ae3a9f3359e3baeb3187c4628cc37ceab8007c3a9ab3785c361f318ace8df3c00c5623397cb4daad78dc49633aa55c0873a00, 0x1be8733a41389596dd3a26c8f990009442743db017464d200240a046297323412499b29c97e025c96d1e64012b94e8c01997c2e88587c46631d8a388a4783770a97459900300fc1c, 0x41da7023e46280686b33e0e49269794a5d2895694004220119018641e0b02261f27468cb0eadd7a6440000d42712ab14280c16007837c2ba34280002bb3f04200b4eef85d3cf15a0, 0x13e40eea4520033d93570015d993520208f721200004016a02fe723cded2d2f9468e5c80001033246352b901a5d30f07d1d40000848c500d0d6745b87980da3387d5eac126980186, 0x15a3124d22c6580169944a6572d3011307930020af6ae002b948753e668eebacc29000ae521dd7421c4e6170a4002b94845176597d97caa8b27903ea34b6a4006457e5bc9800ecb9, 0x19ce2596924d40dd1066001045210882aecb9a88cf2cc6191180609824b2637e5c0076c909c48c066abcb267506600104521055c775d3cf0f88c564e302fcb32da258cb8031421, 0xcd0f19b8b8e0008c6acb8b4818641a3ad36ab5e63339ad2abc40d175698503c2ec2e382f281917b824eb683eda00345d4dd260a13adac0698016c0de9400935096f3400c8b48b799, 0x974bf4c0022142319600659971c0065c5a4035119b51cc2bf3143cc5a81186c264922a606d00239a6122bce398c433638008e24d439a388f06ecd57a83421c363a9ce29d30004ea1, 0xcd47001864766a380016b548d9e13e191d98cce41b400201dd7588c56706ed5002032e2d20368eeba79e8314379068639966ce99aa96b5602d69cc689d4a9c005ed2c960064f4679, 0x14c6e7d5f88f0800c2335a6548e0013846171ddb40047250a89c002026b3098ccd00004065c802d4e5f6d36ab5b69268d1bc70eebac4e373a5833295702140000d4468e67580cd, 0x799ad48004029100008e61c810452105480031614eebac3e1c006e3134926775d08f0a006d6170d87c4628c392ce8f316a052a3038e1158a5b0e723c7000da8e613144550b7846da, 0xc9982713ac1c3c63078993a38009e4f61e00371bcfabfc843801042090948aebfe4c2e6080c00dc18004e274170c43a793e9e85c011c871b9f90f17438004e16c3df66e8e0024523, 0xc334e1d89c9198eab810c7000800c04b0cc08762724663aae04212001f57e23870015d69b55ad001809292086e871f57efbc86953d432a5067f1c55601cc285d66cce205c0480169, 0xb5e9440a86892c9edd8c42f265ec0aa000d2498804eba0c334de6789b7490a8132214e3e54003219b33881701800200301217470dc7d5fcf19a384f36c3612002fe1c284e36e7800, 0xd12a00080091005aa8c3303118a29a79b7a20900080a437349277bb4daad7a54f1506ea8c40ac507747394ce4b68aa000d249da6d56bd2ae99aa85499c9692540019aba6924ed36a, 0x439dcd2b9158a1d487001c64d69b55af2589c69a484af7c09cc08760e010e00402930cc05444e1cfc5400180fc822bb253c21624cc755c085f80080dfcc13c000b46f8a898013cdb, 0xd1dff032d1f14b06344632c4018004e2750687b54009369061aa18004115c873eafdf6ea21060eeba11a1c017f80181d400b4daad67143ae8d2765c8634a4257b1c4f804421c0071, 0x210f869824632ede1d7e000eeba0e3ec008d666434a425789dd477c12bc00d5132aad96db73a8016fb8076e5746a8002480522a10e2d6924ef769b55af4a9ea18de833f0c3565193, 0x304630649cb249a320189d16e1d57801827fc04800169b55ac24a80c1c64c805221c5b7fc0abc6f304f36df7203e4b1d4af0036d3d69b55aedb6e1e3f2418389c8000602946e2600, 0x652399a1e4b8003040821045c723ca0902274725c71289868e5f2e4b0024b26378b4001240291508716860e32657ded2c8d940df4730974bc3000092a0307193201488716da55f93, 0x9d05a76160025ad2182041100979c4e9513097cba550f89cff0720a08c68b48a3a5801389d0605c80a18e283079fc3d50004b5a43040820ba5193d1dff032e1d94a5f83980c4708b, 0x1700024b65e644319217084eaa01e20000c36e8f05c0030915a4180004a6d4ca6d8a9d51d1d4a5d5497d56ad306d55c24004055424181710208418e0b52d4f0b4a2a354a98480138, 0x84a31963746a8748774e1352c00412d5077c12805001c0f3246e8d1923124d615b8872555e80400c05d1b9263246248785950b349a800004978b64008c562e22985262e00287242e, 0x4b004007e3b9b96382131f0ea6757802ff69c18c4fc77371f526b1c038077081ba71424d540012e421d8c516ca12878ea7c602e8ce97004112d8f602eb04253a9f0ce97001007c34, 0x13aa52e00bdda6d56bc0dfcfc774b2580096210ec628b751d4f8674b000dd04c1259d4753e19d2c001f0d118cb848813837693789a96004a2532b96806d393bfe04a5834baa208af, 0x11c39d0664b802d37fc0948778318c2116ca1c2a152005137c3ca8004a2532b96806f769c9dff0252c1a592e2413aa93380280d1307c542eb1e1e1db292c00339b580e811aa00024, 0x23196228c00116ca1307546b85f148ceb26d00114c98d86d7eb9371b5291a1817a10af0010208a94125f28a21c22993080d8c17e943725c0040821052e2413a2954813e0e300df, 0x733b450aa0060054aa5c2f848b25699d54002089d5e9c1836a546e5fe4040675c2bc00419528dc0268e08922be384a80041290ee38bb9500164941308860915c2f917942a92e311c, 0x13ae17d1c3619d3f944b002512995cb4c044c9a55022655000810420a5d547d3b208dc6db4da8eab8b5e55d43057a5c009b3b1355e00821055e813a9f2ff81359b4ce521db7172aa, 0xadca0d86b4bbcc2c009f25a713a0b86834008bc58a04f87c1e0a8964150b89c69c5642600d15efc3b5e9ec3c1a0023d9c1a0d002512995cb52c40821052e602264d54956a2090222, 0x17001bab81e258001c1415d12120c1e912000e15c509030afda489108944eb85a8196032c0345d87044800ea991922401233984a7c900b4da981a8795c01399b868001aad05a4523, 0x3d294a7150030e061c9b5350a2513ad40d93c03a20e00c925c4229739b1d0c8c4a14c624683ad58472c461cc001e23064476c32000a16f08d2e001707050892be472496109d5403c, 0xc08c502b5e30c5c97c90f342cb948c830000906050b65e1848b88170005c1270b98387a398603000092f16c18730012f927341c78cb1934b17150e09178e194b84008d4994e5200, 0x6025301740882c0c29b93c931236c00180934d9a6e2a4c05d038129484ba089893cdb1238500a50009038255d2ad6064708007a433b0904ea5528026d4ca6d8b472f970b80012, 0x9580024f9a6c562a00b084a6d4cace8eb92eaecbebd3098d7e67609ac5400765c86e0e00b13e5f200092949ce6818ba61291209d0aa50013830126dca448273991974df1e8cd18e6, 0x70cac481c5d1a88ca16696dc200419dd1046c02398e5b14646560095e45a43c228c918cb70a0cee88bfe00c0c7920a4c8eb70800362849ae98e45270c942cd2fc61188812aad6064, 0x52860252b7334d9a549836c5c45812788242122e8226d404684a5f2ea988a005286024f98ac0882425d3fcd4ef7b18256000c0494a7a5e3e60f1581c088642603fdc2ef7b1814a00, 0x6d8a48a0074bb4d0db0004a07150c0ba609c27288ee5c22ca599902a21440b8420995ab234294003a1842c8a00090614a45818ba2b304f37ca8d3274a4482742860006a36bd53c00, 0x1e048dc6269138649c65cc2342e35c09ce42148a98e9e00060250317456609c274a48a9e231cd6c1b6f348a6450004a0715174c0309c274a544772a171999022a9436c3610805475, 0x23001aa26b7012db69b55adcc0060334a8e1000494a4639ad836a5000608c624a118007a5e06d4a002286024b9219f93c7a5e3e62b024190ad37e90384c0ef4f00030455c90cfcde, 0x142785d1598272524e4f0008a1809408824241a218f804f0008a18092794a762191979151440906424431f0046000608a9e529d8867e508f02446371cd6c931413900e173469566b, 0x19ca5968c10060004509118d46d91a794ae17cc5604427fbd8c04600061384e69330a6e100118d46d919143012984685d0220908727e41bda326990190c127528002446352d830a5, 0xa61848cf83c2ec87003e94a3c541ec609c3325271a7884f001baa0101380018b15366c44304022843192e8502b6b1180136a606a1e4500048304523288ee3d20c085d1598271c24e, 0x15c3b10d6193bc006129c75426c272947a775d08dda005137c46a50058a9a9e529808cc13f9b8a6e180a84d84e1ea89be2323000e8b70fb8400f77c10d4a000c5348b3ea050a8762, 0x13a154a0094a846a613ea78002815b0c9c002310484775d3bd3c534b9180018a69167d40a150e9936230b06c8f67385daef219f54a542e0f61918270cc949c69a5c8c000c1dd7428, 0x140af14976b2e094db001dd44384f00174df1c13800189b5348b3ea050a8744a31189cba6f950b8d34f295daefc806d86c2100a8eadb2300030854209934ad223bc0030a43b40024, 0x2fc68cc7c12b99de000c10c7a7d849b866d36d80144df0e27800182336d3d0220908eeba0888c502b94b58644600061b646272782d84140af14976b184650e4f0003046819393d84, 0x2322992fb1427836db77c24be5d46a854d003a9f0b266699f46a4600095cd0000061b6c9453bc7e8d508d494d33a9b9ee25733bc00b053159ee000c325147d3b1b8c2d32893d1a9b, 0x3b1209eab12e6d183c87000d24d49c2c006e80b4e020080962167c80800b03c4941c6669d142c008c5012e020046a849a6d6db4cd27d7bc00eaef7b8010043778011ccd0e36c0018, 0x7c00120cfd15fdf0785dded6a830fc9d263288c60de392cc41d6dc95c9c006724334382b72cac00cf48070e26988a862a4b2db364e001209542a01e454008a480dcc4738a00216a1, 0x5e9ee5969b5606d63e752325800bda0d62250fa31c03e960024e60890d089179580148f893982247f6091301389d0561ef8001e61b939380120cfd15fdf0785dc9ef6b50fadd7a64, 0x29120cfd14f9f04295cb0f6321a494e1268614a5105830dcf6008dc306f0c00496204f09ca0a513860de4a0088c5cdf2892af4f65251b803e7b0029256424833f45121a444de71, 0xbe204010030174a100c0c7842638a9a064558962a8c25be000a19468e5b2e97b0174011bc42646f324d222ab9a92c4a7b3a804007b20106087b00290f704212baff938b45c5e7b, 0x7c144969b5c454020068b2cce3c5c3e000ba6042d42768745a5001a686a1f3e7c2ac4b9b1e455184b00800d66488244c5157abe000ba6043a2d0b00a9248623244002005d3021676, 0x3b491570ccd8995804c9aac003c83231404b860003a265ba208506002d962773f18962006b1f40221148ad1892063ac78702a9d5629f31ac400dc4f87d3e005d302170e3b2862801, 0x58800a67d1a8dd6280008a03899128856a06583470070762ac007d1a9dcfc4d7c200522b75b9cc880002e9004827aae2e80002e9810b3b459566488245a01dcda0100005d30216a1, 0x7dc78603a4fbe0b2946987216008c11d40dd113e00019a1864014ca6cd8350f9f449fe2c6f801571184ac4b0b1002ad14c98497d626ed10d4ec4d5137c38ab00325147d400d4021c, 0x5e1eac54da64d886fbd11aa18fdc11916f0e160d99c8f0fa3c00ff301e1761f87002904217bfcc0523c2ee3b181e43000e051af0f470883f6934a859aa3a5c6d922969f85801c0a3, 0x1be8a06713799d00b08a9e8014db137cc14c2938147819b06a1f3ea050832bc3d5128d0b88bf91f073567df71e7e8cc7a5c70be11ab545890ac940c8020e260fa818a4a0da351a00, 0x29a2993092f9613d11491bb448012b544d6e025b6d36ab5810007a4994cb89067c453c712c689188012b544d6e025b6d36ab594c009b18120e880002ad20cf88ac4325c4f134ec35, 0x2295c001829a2a527a509a8da5729800b87a669e800f729c011a6e69b00f48029800a7007ba4d607a6db4cb8623215a328d0006008513d00030f7809f526efcdb4c085129800f493, 0x43411e441184b530aa9536900002010e06860012c66b8428003099258ccea840006114459f5028544a33b50880132650a334000030459f4d90c9a16200014d22914001839cf82d4d, 0x5adaad78d4c018a1806ba3400184032440cd6995040000c201924646881ac852594580e5c2880001842b590a00949e89aa14680030461414c3657311a9a6c0402104e2042c5e51a3, 0x1580030806491856514e08e528d351b5ca2300061acc94be4b083261a340018400adacc923214965172ca70a233f1440018403248c2015bb9ac8d4e21496513f3970a20000604a27, 0xc800304640324402315868c4c042216d8512a4d88b3ea050a894676b0854c46b8b034004320608412a002d36ab594400185b0482d580d0016c129f33c2d36a606a1e1200335a654, 0x883c49324781a882fb15800301967a40a04c883c4cb24781a882fb158003019b3594476386d9046000c4be5da38b45ca10a8914846000c4a20a2000062994db10b832df9944e6935, 0x15c4a402e884208c863b410d43a4f08c00ba601a8c92423000301a67a40327228db6dc2818c11e08624ae9818135bf1e22e0006040199acd26423a7d40e4cf4814a158115c44e068, 0x603419678a1201b118050c76821a8824e818040018118699e284806d746a50970f4cd0200402000224c9e4b4db9940751e0cceda23481000180d4d432cf142403734990804672, 0x5fae42b28198c1288e388e22313284482a001736a54691980328a2840e05c00394e27415878540004939804712224e2741587810019311c5c460093e4cc1168914046009148cd804, 0x1c499531f24802ff811db3d20240da511cbf5c9c4d238932a63e460033d201b5f8920f049f010f669369f928755c054604dbfe05b03b0ea2c6600824f8087b67a40e47941204481b, 0x230b9d4af0a802ff811db3d20fb1742116ca1c2a06600230c05c00824f80890120ccee2e0a8c08c15005ff023b67a408c7d3b12438d3669c4d238932a63e46005ff023b4a238e269, 0xc80548875d2403703cdcfaf900025ff02331d8c54d121b9484020005a6d57fc0dac76ea458cc0018008683286820548303170027c043db3d210483854fa82b4daad633349b74475, 0x62090243058f77d4833ca2fbd15b7059bb735434000c06920cf0d8a03201172e9802081608f700cd80400180d33c502e600b4320152080f6427fbd8c0200006034cf140b9802d, 0x39bd822fbd1058dcd21945f277b4194c3804003fdf2600b00030040b1ec2a000c06a073e0b054089067a19f7a2be86c5b7fc08c477122947e423702002d36ab5c40de7c19e09d41b, 0xc95c2548209085efbd1306126e1cafe323c24389b62a2cb442c000c0129b4cb11167d40a150e27364a9fc58150006008459f5028543a64d85836850440018008680841212902415, 0xfb898a3c09000300422cfa8142a1859e8117b1b2354d9b112145e84532c51390064aeb5120487a8e51120240002064af4d093ef4582090003001021167d40a150e8b47a6d32c513, 0x7c378b0110001002dc73985a4eb2515630110006008459f5028543a2d1c22f6093d4d9197a52e914aa48100018008108b3ea050a874d9b045ec4485532c513608542cf436468bc12, 0xd38872555e86800011e1617e1a0000425800ac612411c706482395727dc4c80b00002155bb9c5e4a6c0540001361ac8f9f6c314641500600ea7c40864221200004081131bada061, 0x5e8a000010b10c64cc6c0f12c2f2813d41a44e88000010206172bf629a8c2414833df616000040818c009968120b28034920d8f0beb95f9a8c29e6784800016638864396286c0001, 0x31190b78c15850280000b9d722051121b0d01a990fc20003351c21100000216100a0343c49345bce20e9743a00128983a8e5129c9a5e6c370901d0005886cb460960c883b9f88464, 0x6e650500002004d46b73874000102074ea250a37998e235651447762af46a564a050000102074ea255c050d4a23b9707ebf2d985642b0a00002180209572e7101707e8a649dcfce6, 0x75eae379b9de2eb7607000241409000281d14094581400004582d330b9a4eb6e128aa8c160000263333ac5c003e2482a2d00004301d142e5bce73632158a5120dd142c002b4d8b7, 0xebec1011c706728864fae45c030001d7cd10a82000b86e858343c6886c0e00018140600048200a2402800020e0500c0f7728db2db6eb8dcee975bb00c000113ad40c51b65b71b6e, 0x100144771f82c000400824061fc02cd6a24351994477691286b184a164140000ae57e660480008012190572bf82184320800010ee7ebd9883207000042403c02cd6a24010881607, 0x398088950380004031502170be04a1a6d4d039a08895048029878518d80e00018ab001f59ad44807042e17c020100003800187d66b512008120a6f02cd667709f928418e0c0e091, 0x122e1584a03000120201ab5741e0289c0cb5c69440a000c0080e0a0745a2e5027a5426601943606170500251a3224b52a600700008010101c1203153ccd4de92258d80a004da9b62, 0x29254f003153795811818486ead450900c00008601402563780d285181c1c52018a97d03338dd648a12048003c1a32c22009468ecf2db4038001805008062a8b45ca04f4d04d3a32, 0x40818012e57ec63518520cf0cbed3d04040ea063815c21a8310180002040c008120701ae57eae35185e6051180800040080c540a029a9bc064b00c00010c0080d280528c0e0e, 0x1082c000200824d06676028000401004d405030257489148301200018210c403acda9a075289b26b5048000801011a81a105c2241077030000601011dc168671d329b621b1818205, 0xc482c7c2965820120001004063419364100001381774c1b01c0004019a80a09360281aba04218807c9b5340ea51364d6a05000080218c482c521e06b44e81c17a601a00010041e2d, 0x1b828000500b781200b10380e000280802e803000080301004d4057481d0c7704819122906014000302008026a0281d0c77703a41266693b0945a65a304209000100405701a9d2bb, 0x10050c960202064c76c8a4a0d804000120303060088681bc46f7d4532446fbd118808000c0080a068bca00e5260b506c4492028d8f10380004180480e2f28039498236210fa0509, 0x36018000802c9010000581810440400002188b82c000a008040008034da9a44050000e026702000020380699621b14982070000c0c0200814106c26491a8d9301a064fa008001203, 0x6010200a03008800200010040621010000801460040002018a40c0003024069601800100701390040004024b808000100218848200004018247804000181404020001006]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 1581345 457376 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 521 41 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 457376 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 449184) = true := by decide
private def ptags_2 : List Nat := [0xc02b28b0c01728b1c01718b1c00f18b, 0x564710005e27101401748b1801738b, 0x5e6710005a671000526710005a4710, 0x5e2810005aa710005e871000568710, 0x5a681000526810005a481000564810, 0x5aa810005e881000568810005e6810, 0x526910005a491000564910005e2910, 0x5e891000568910005e6910005a6910, 0x5e2618005e9310005ab210005aa910, 0x5a661800526618005a461800564618, 0x5aa618005e861800568618005e6618, 0x526818005a481800564818005e2818, 0x5e881800568818005e6818005a6818, 0x5a491800564918005e2918005aa818, 0x568918005e6918005a691800526918, 0x5e9318005ab218005aa918005e8918, 0x526520005a452000564520005e2520, 0x5e852000568520005e6520005a6520, 0x5a472000564720005e2720005aa520, 0x5e872000568720005e6720005a6720, 0x5a492000564920005e2920005aa720, 0x5e8920005e6920005a692000526920, 0x564628005e2628005ab220005aa920, 0x5e6628005a662800526628005a4628, 0x5e2828005aa628005e862800568628, 0x5a682800526828005a482800564828, 0x5aa828005e882800568828005e6828, 0x564730005e2730005e9328005ab228, 0x5e6730005a673000526730005a4730, 0x5ab230005aa730005e873000568730, 0x5ab240005e9338005ab238005e9330, 0x8906201005e9348005ab248005e9340, 0xb1062010a9062010a10620109906201, 0xa14620109946201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4462010ac462010a44620109c46201, 0xa188201099882010bd462010bc86201, 0xbc882010b9882010b1882010a988201, 0x9c4a2010944a2010bd882010bd48201, 0xbc8a2010b44a2010ac4a2010a44a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbc8c2010b44c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbd483010bc883010b5222010ace2201, 0xa1ca301099ca301091ca3010bd88301, 0xbc8a3010b9ca3010b1ca3010a9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbc8e30109c8e3010b44e3010ac4e301, 0xbd8e3010bd4e3010b50e3010acce301, 0xb5223010ace23010a4a230109ca2301, 0xaa0c4010a20c40109a0c4010920c401, 0xb50c4010bc8c4010ba0c4010b20c401, 0xacd04010bc904010a49040109c90401, 0x924e5010bd904010bd504010b510401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb50e5010bc8e5010a48e5010ba4e501, 0x9c925010b4525010bd8e5010bd4e501, 0xbd925010bd525010b5125010bc92501, 0xb5225010ace25010a4a250109ca2501, 0xa25060109a506010925060108a50601, 0xac506010ba506010b2506010aa50601, 0xbc906010a49060109c906010b450601, 0xbd906010bd506010b5106010acd0601, 0xacd26010bc926010a4926010b452601, 0x9ca26010bd926010bd526010b512601, 0x9a507010b5226010ace26010a4a2601, 0xba507010b2507010aa507010a250701, 0xacd07010bc907010a49070109c90701, 0xb4527010bd907010bd507010b510701, 0xacd27010bc927010a49270109c92701, 0x9ca27010bd927010bd527010b512701, 0xac528010b5227010ace27010a4a2701, 0xacd28010a49280109c928010b452801, 0x9ca28010bd928010bd528010b512801, 0x9ca29010b5228010ace28010a4a2801, 0x40b5229010ace29010a4a2901, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x784000007740000067c00000674, 0x894000007bc000007ac00000794, 0x8f4000008dc000008bc000008ac, 0x9a4000009940000091400000904, 0x9e4000009cc000009b4000009ac, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xbcc00000bc400000bb400000abc, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xe6400000e5c]
private def c_2_0 : List Nat := [0x95dbaff28c02b53c1335276fe000b2b95822c0002fe110b2b2fe004f194d4eabf802dc19954a0f95f000653e1456aac4419001a1d6e9368640085459042000afdbaec10038661807, 0x8614a41213f4b25a7f90002dd6fb84daa400a8dbae33098ccae5739b5d26c009a5d66b369b002dd71b7d450d5f985c2e55295dfe547dc0928a50ca88019cd76b1be251328e04015f, 0x7a002dd2a901f5eb51b7bb5e958b8486b35dad572b6ed00578f0a70a0895b21002ad581390002a36eb7c81daf47ad62e078aca8eb55eadd76b8f500546dd369da02793d9f4ff024a, 0x76801db52b73d2578056a3c2633473d000eda95b9ea7c7a4a5e800a95ba54ed95ca5ea14480bc62c57680156ad1123520317a802556e3ebd640ed9b3d15a8d110c520ed0005026ae, 0xa250d180053294552a003158c409480190c61fb200180478cd90c61fca0000790484013040480013aa351ea77603841e8241b3cc0e00768b5e800b7549daf4941f25780478cc5cc6, 0x9e4f67c8f642305c3f484ae6ca6564fc4610549bcb62b6ebc07b2b004d8170b0d8764536004221a1d04c2e6c00128a9ef2b003b51ec843202773c9ecfa528ca2840472a9fd028342, 0x3bd440086402b92023084a47ec7a33bc383a92d1c0086404a25743118425345480fd8f467787075259580052285551801448402c1511a2800381d92d1000ae5608a860094219013b, 0x1b8f22c4f4a09d665e2fb98bc006625422cc00024250ba9001df0805d4418742525ea2006244c6951004ae8f45a1a391f51a3802a21d923be103c78424e551003ca1725058f220f1, 0x84a47ecc05c2d7c1da897800c840218bc23081028e3495c2220bb0e075e50b97c9c1e772929b02cc003228f2b43202773c9ecf95943954d9193f1fd443b527942c17103bb31e2f9, 0x75ba4dae6004c263324fa8a665b20a5d000076a010d2b2f2b92023084a47ec7a33bdf23a1dbca17273b9916aa231978012b2f23d990b0583e205e000744324660028e8640320bc23, 0x958b68f51125612ef3ac95c76ca2f9cd675a003be1073ac801db3016c4c4897799286d6cb6d6001337317e0d043c54400a7550928e000821516e6234a994aa304ac005f2332a5400, 0x768b64ee31b57400ed16c4e19591b075c75c003b4bc2dad4c12ef31b5b6d84a89d643a7f97d6c00ed2f0b6b53098ccaa224ac25de60bac95c76b36517eb0007697a6131992b84680, 0xa2800bd30ac2142148a4929175a79075df0805c4eb6fa889cab80035ba9d86d4f333015b003b6b45e16d61e4fc0e891df073cd60015a2f4c26332ac56c4933ae5743aef841d2b000, 0x255728b0bac80580ec719aca50c00801cd2a60002160b98522924aa2495589d3f824dc486045dccb341005c60100570bd30ac2142148a4929175a0ebbe115989d6e2345392759648, 0x7480216e8ac87a8a00a89b6994da853a9f2a001b9cce932ca88e484aa0da8d6308b0d6f05b156b2e9001b9049431185f2fb78a544e6b59b54165985ca8015a2f4c2b01042a2e9149, 0x85d4817598e2c9bed80f4a8df37814e4a6e4003b67137003b66f2a0007436ef7217dc800a2876115906389c400ad00446ac9b50cbd3098cca909d4f526954b74caa8a1d8456418e2, 0x9aac8b6d820b39640076991b000722c964005907611590644d6ef45900112e29b4c2175205d66381e6ec9dce4a37bd1645d67bfc865358a5458b2002c9b03759001c536319b52ae4, 0x56aac45434fa70dc457524d026d21981a2fc0885da8fa2c89db6b406ac800d82dbf0bc002f56802b279075df080583226f45bb62b6fa889c802000088e86acad17a6131993a66734, 0xbbd022d57c95458da5aac09e5e002193f3098cca5751600912ee4004815aab1155db04159338b754525551a901438800edab2c8000156aac44a72f2193eb29851e565e003c99a01, 0x3690da2116a604b2f473b6d0a200685e12e90000538ad558893e862f50d94ef22a69ae177a3556e442a839b4e9000055aab1150cbce24327d38e46017cdcca77ba88a5d36a11aef6, 0xb64d894f489d64ae3b40ce00041252de6c002f48002ad5588a90864fd26634a9952dd24a6e94a98a7a8ba4014890526954b00a715aab1127d0c5ea1ba4becd7929c8b4ca6d3a9f50, 0x44789c7b49c7ce84c553f1a21708c26141fac00240e9abacaab542f00556ad9c3749560b658adb63b2516cd56b45a4111e271ed271f39ce000edb3d5800edb2d1400e990004a56d, 0x2d2295ecf1c171cacd001be3f1d04478e84d6556800f41233ab000903a6aeb2aad50bd38ac2dde8247e4e0013866c81d35759556a80156aac454325582d962b6d8ec945b355ad169, 0x84d64401fad9beb51d6a820ab1e499d19a0073c08f06367bfd14e82a0e9aa812ad6c000156d0cbd2074d5d6555aa4e2b0b708039562266bcab4fc0bbea12200fb9e04615a0a96049, 0x14bbeb80076c31ba6432001db42a10015aab112914e289c00240e9abac8bc0156d0d5755aa4e2b0105b8399a176bb3ab4cd0033402ada197a40e9abacaab549c5616e10072ac4511, 0xa1178945232004005e748059a8d56aac44909c482773c9ecfa7f5ca1a5d9c17ae83a12200fb9e055e778eab6f22f00050fa3089d695e001916e3b103be10f0849caba00379916e3b, 0x90ab55622a42193e9ca4d2a634b991794e96a65359b4ea853dd20003804cc4521b459a0003c8403512fd329b4ea7d40cc5d7b178000156aac452074b36768d484f27b3e9c4fe8141, 0x6edb69b6ca68000f216eddef2f2bdc82fb7e0d4b876b79b360b6cea6801db7c90001db7a7900242521b2ddb05b67374000756aac44016e9913e9c373a8cccd4b175ec84143340007, 0x66802420774d5d64ad558899b549c55520cd0001e42cd74aad5b4d9dcf27b3e9fd028342295399c5bae334000790b35d2ad55d36773c9ecfa7f40a0d08a5436c5712f5d0bd380007, 0xd4b8ae1c6517d660a84e01f7123c021f0df33020000750d34c74e002995224a6802420756aac44e9abac99a6440a36ab546edb6ef6cbcbcaf720bedf8352e2b9feb12f5b959c496, 0x43240c810a30eddee40001c109063b147e08004840ecd5708d012b125628e0820b90100003c85e8f3295b6d977bcbcaf720beb34474e042a1405d04002fc08040024207799499a01, 0x724bc421d973c800521ea5de02b720000ecd5708c1080483918ec51f820000790a9e62809954500009081d9aae11821c88095bd04840a3bcc76ef84564500a61020000790b355c23, 0x433402230f2b1df080902e44c40d8dc7b19921ca50f0390000ef253480002515415e40003b3686cc11b30000790d0cc810663300007908f410cd00861e4cc1a4481e0d8cb30003d, 0x4840f48a4d2a974c71bf6a29900074ff2f39002420704006768663b167864644f67ccc904fe8141a1148e4104ba65c85b940d14312a392c84df1a00130d30951c00071fb210c64, 0x668743722600000f2104334021045a148c1d60422480b0c31124352300010cd0e8861092058f988c0004859a081a4c664cc8d82d666e233b194c03040c8c0090948e52e4ccb0fccc, 0x1a001321d974b0fc99003d218361ecbe5a1d3f4b9c60003c846931990219a465b88d58c07187a100b6e50266d82096d9c460001d3ae63750000073246d3a0b372cdc600038200212, 0x7301800a9509b0da615037da01224a0d90f4893e00c06004840e0866804693199119e8e3860dada724ccb2d8ef844ba660b3f092b0dc97904b0821187e9aa1361b624a06f8480cf8, 0x848130d048000e34043340c0b840ecc90c433d00c00038d0800866806363b77c20520611a3904f41b33a5e580300242298d8edb8404b94a5f1497161040a0fad184287e818826e, 0x4ab0469142c216e3400992188698cc9329b231f0cd107603cf46b242493d1765808c4618100800078619010cd05825582348c2038b700c34f4c38d4406e1891a78d66c761180007, 0x4846808668196e028db11b846778a0cc23a0105b0ce2d9e60e020001e421042a1999319919801210f1c90a52230000f21030219a0b8402558230e214052f290080121038219a0b, 0x3d9d23e97250180007908059a081a0083ac077c21580b118280c4014b092e2896488a42f86319e80200484fc3897318a4f4860a000076680980ac118203b080580588911c0be4406, 0x11cc9d333040000406040746958401ac00070eca5203a1fb1c6800038755aab1107401210392ad9498fd20f75759022aa28aa090100090bd2daf3290a000bb5f0e8100090809df08, 0x3a2b556e98fd0c4536673602f090f8824902739f0d9224538070615c3dcb834004840e02009ac10ef84030f67456aae3e2225339e929480e05f22040000f2135808101d1a2ba6358, 0x4008460e74c7eaf36591ac7490615547354849bc2ece358024207abac83aae0747c46ad46a06aa56aa258dee26705e127f0f95604e76598cc2e0358000f210400802ef84018187b, 0x4b92ad93f144fa773d9e248000790890df3b9fcf27d3d488000e014029e52901f8bc4cc77b518d60003c869086a4bd1004a67090680003c8410340e9ac212b4f8200121038d03aae, 0x400686180e312331006b10000b05465880003ab556226180242070437004ae4908c1cad74c663f573f87c94b25d9bea9554823670c00033a07026c18dcebb004840e02958d0d691, 0x21ae1fa0003b0d8cdc8c9ececa580a50de5b48c788c4f4aa0cf063163f992e7588dc86b8680024207aa2994b553ca311f0412b340121038704719081d9230182a98f0c60001d80c3, 0xa4218db4998ba8df3253544c3076300242076230186086e0080357593195812669be3e764a141a0fd630000e7f01004f67686a95286f2da44ab1e6893d2a836a1c06a6c772c5ce37, 0x44a6cbacf7f94c8695588b0960072ae06e9b0001c026c3698e20b84ace4964b004840ec66230186086e00a90867327a93313692a95324da5e961e2f40cbc009081d88086e0098c9e, 0x5f00186461b26c0007462f91e3f2580242072f31988c061821b802009292ece118303cd85640d76128692d188f1bbb9ca5d0f0024207011299cd8abaca63557a4caa9349acaa6e4b, 0xb047e287b8f4709755b1552c764a2d9aad684dbcdb0f40808d5812b514d126d5c5ac240079b6206be5c1b4bae77fb24a6434a8b0eab14a140a6005f5ad7c0036bce06d82eb9dfe37, 0x68950240003422b2084b13648d42c8480007032b958080482c00c30582001210380810dc093be10063d9d019198fab5d24aa187c40bb0300242070437004016030d88c62f55d641e, 0x1d0b1825d0001c040e11878a6ad74bcdc417744243ee78118c3c0081878a6000381804ef84564f674042b824aa818782400908825f092905d9c1e0001c0d08ac8212c4d00848f922, 0x1c161e11b0c2406009752c562f1f21ad126174000688350a25e0001c1623568081c1203174ff09c005e20fb3b97400070588dd2e20f30d5a02070480cf30bc243ee7811dcc68a, 0xf0000e0b11b0d5a02070480c012e8792c73651399c17849fc3f023b9e214f63e05c005d0587846c3090189a811d228bcd42c94492db0f0000e0b11ab4040e03004f81687344985e, 0xf0000e1e0588d56ad010380d103d1dde21f0d4585e000380816237485c3cc3070180274652909c4d3796d2c848e9c5ec7c17be570af162c172420f0024207abac9235452554528d, 0x385d24a74fa88b62f0001e4217030092e4ab65269010144ee793d9f4fcd6088f470f41e0001c16020708d5aab6185c3ca74b5682e00038782e0b11ab40c01179f02d0d38bd9ee79, 0x824246f5328cf0010047a387a090024217058485e1d618725e184bc0ca40b000485e1d05b0c39010085c04793b425b462509a8c2f90c0000e060083c3008880040017550bc5e00, 0x4fa29c42c743047406004840eaeaa29c04235201aaeb2aaa411b38010000e9f7317c0c0003a9d0a8094a407e2663c128c020001e42020b87802924f841226b008000e1e058180408, 0x34b613806000040eae4b88d9c7d848815a1f81018a69673825208a7a1b492e55c2c0a8256781800094095a307a8aafc700900004fa31190e9f5183094568b01502400073bc61b663, 0x3c840cae568252e4a8fc781a09004840e01568195c0e8f9299c7d84c44401f0cc09b0e7049a114e01898502cb22024000143b6462396102401210081d5c1225008de97670384606, 0x5c15272090001e42ae030241cad0b928de02030023f1e0685c000700c8412065704c460b2547cec5065838000242a44680b0001e4206570244697255b2931f8f5201a10258a01200, 0x3e99d9c873a24c9a846b8c41c0003c84020256818f6ae8f9bd2ece3ec2622200f865eb026c4c5e8e7994d26b2a9b825143140a1c1ce004800c2cb2203800ce6c39e04635d9b52ce5, 0x67ba16038212e03c0003b391a817a1352c843c18c58ff67ba16038212e030000380412063dab82e7405a4c404d84b69087d33b5d0e310b800029767080fb090b8000209031ee12da, 0x64bb8841e5c060001b2a0e1081e0001c0209031ed5c97671f430320f135267329898c2cb7d11c62b0451b5cab82a0959e180000568277d0c5146d3637a147a130012c843c18c58ff, 0x31ed5c187387c35098b1f4f4ce5a9d1264d4b21058180001d56ad031ed5c180f869b4e530971fc18004840e09012ad5a063d860e86f49d263a4da41e92c8448c28f06316045d0b0, 0x34b613803004840e6f2dd2690090001c032156ab81c1f0b82404ab031ec310273bc4e86f0b0460093a4c74aa4da4355a49642244d871188d5d0ee43ac070035c00c00070082556ad, 0x120a01c0003ca520bd1f838000700c840c7b5680c944eb65263f1d49a06907a399d0820e3e8c1e6bc295b406000380554ae848803ee7854084c617d1b0628a0700002070100c12ce, 0x6fc3c86114c02c0007572b40c234281800069d54c480600019208f948fc0c00984c6642499a994e9e4f98c0c000300c180e4b82c060003c840c03061ec956ca4c7e3b483d0401c80, 0xab816235581804033216c40b7ac4a520f5468a4649389b5c9a12c08582325918e00c0003c8402060100d0a9aac4ed0d29484f0b63f9ea898f3e190c67f13c082c9898698441600, 0xfcbc1c000081c64f463b15203f03000020701ab804064bb38460b6c2deb0324680800070080d0c9f733d0d2b7058000e010100d5c0b118190c9f7306448b7301a526d7228180007, 0x3f8ecae810988e12aa5102a9cb3069a1c312899b540df089c5f0060001e420e0180882b7321495d2c971fa5e200faa9454e0b80242070180882b7321495d29480fd1ec71dcb25c38, 0x300807319902c83335b89004009081c0403a427c174986528a54ba629ea20b0000642070100c0d484327c320ba4cc5f90ca54c8a54ba8d300c0003c84020201ab8c8415b8181c17, 0x9dcf27b3e9fb3b022b943c02200018080e72964b8fc3797a3e861f0700242030101d0c64209496e7294cb25c373f23e5f430f82c00030080828060000986030001c0486070080121, 0x403e301f10c941c0001c840e01030090c6494838161311b91908f6388864985044dae5a07931ace18799428000380c032143192520e05d0d1c8f900f4227d0ab902200908180e86, 0x4b84400010380e420b434ee793d9f08c2b434723d19209f928dece07002420701a1aaeb2058396e106c08d9d432db3416000080e4207010190c6494838221311d1028e46c322268f, 0x10180e0101c84294309d102f2e08889460e4325c82525039e045c0c0000e01018080d430987c43250b802420708a181c1094a3d4cc879050000790a181c1005cee793d9f4fd224a, 0x30090c0b070402214a188826a30b86032c7149020c78839d969113083db60b0000406079081804114303821290a089462583320803fa184e880b159d1e0fa5987cbf185b03c3200, 0x6b0b970af21ad858fa338cd10180000407210381804113308e8615235213a9ea49854a6f5bc4cdc086c850000b018081c241b4cd32110003a420b99038000b90cc41c009080c0207, 0x181c0c020c4ccc824049bc20e71185418ac93c9a3d1c0d9c1dce5328640007908381603010180211331184615972b286526b85266dd04830ded98f47024708fc2cec1b4a3b89e83, 0x5860321b123d2181e3b0ac40b47398830003b0acc2b4100020b073c07801210181e91490d1bc948511d0d3aa54f1843600018056f0c3e854d285733add8612432c34000702e4201, 0x4a9a8c44765844000303834300f3782516230650e3c124ac7cec4f4a03c000e0380e4333535228749119290a0f0002c0e0203061e2247a0454d068649e86163a076300f06c441a00, 0x312508e950a06c12000080c04060988e8866861a5b20a044441400070341eb708cccb60d000040606010341eb70c0442623a221600793032dcc487604400070683d6e1878d0d3a9e, 0x4f0503c1b103d218040000406070581a420d0b89012b7459bc4615065823d1c095863f0b3b1f9285027b5d2a836b1c07cee7f2e85c3c5c2bd1004020001607120342e092da78149d, 0x6800140467030000b0180642097a054200a000380203014840807a4266920906054cc8525069528b0550c12000200c040e79b39980c0002c08f41b3cc12000701c160d0b81266a6, 0x48324336038000e0c909281c000382ef007000380f7703800260d061601a000883a5e1300044247e088001e0e97048000e07cb022000703404033903c000c06c84a40e0002808f3, 0x4008035401c00070188c060005834f010000280c047e03400070882416060183416007688e6131994cc202d1249d52369787c392e068001a074101c000e0382c04037181c0007, 0x8080a01003b40a05000081ed9010000c020400800030583142030003013212083000120b82c000b0702a240a0002c0c0d3b82c00110342c0c00038082204a901c001002029f004, 0x1c020e0637c0200020241403]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 666115 449184 autsM_0 autsA_2 autsB_2 specs_2 [] 9 9 511 63 388 48 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 449184 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_2 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6],[2,1,0,5,4,3,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 257904) = true := by decide
private def ptags_3 : List Nat := [0x5e4710005a471000524710005e2710, 0x568710005e67100056671000526710, 0x524810005e2810005aa710005a8710, 0x56681000526810005e4810005a4810, 0x5aa810005a881000568810005e6810, 0x5a491000524910005e2910005a2910, 0x5e69100056691000526910005e4910, 0x5a9210005aa910005a891000568910, 0x5a261800562618005ab41000569310, 0x5e4618005a461800524618005e2618, 0x568618005e66180056661800526618, 0x5a281800562818005aa618005a8618, 0x5e4818005a481800524818005e2818, 0x568818005e68180056681800526818, 0x5a291800562918005aa818005a8818, 0x5e4918005a491800524918005e2918, 0x568918005e69180056691800526918, 0x5a9218005ab118005aa918005a8918, 0x5a252000562520005ab41800569318, 0x526520005a452000524520005e2520, 0x562720005a85200056852000566520, 0x5a472000524720005e2720005a2720, 0x5629200056872000566720005e4720, 0x5a492000524920005e2920005a2920, 0x5e69200056692000526920005e4920, 0x5a9220005ab120005a892000568920, 0x5e2628005a26280056262800569320, 0x526628005e4628005a462800524628, 0x5a862800568628005e662800566628, 0x5e2828005a282800562828005aa628, 0x5e682800566828005e4828005a4828, 0x5ab128005aa828005a882800568828, 0x562730005ab42800569328005a9228, 0x5a473000524730005e2730005a2730, 0x5e67300056673000526730005e4730, 0x5ab130005aa730005a873000568730, 0x5ab138005ab43000569330005a9230, 0x5a9240005ab140005ab438005a9238, 0x5a9248005ab148005ab44000569340, 0x910620108906201005ab44800569348, 0xb1062010a9062010a10620109906201, 0xb1462010a946201089462010b906201, 0xa44620109c46201094462010b946201, 0xb1882010a9882010b4c62010ac86201, 0xbd082010b4c82010ac882010b988201, 0x9c4a2010944a2010bd882010bd48201, 0xbd0a2010b4ca2010ac8a2010a44a201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xbd8c2010bd0c2010ac8c2010a44c201, 0xbd083010b4c83010ac8830109ca2201, 0xa1ca301099ca3010bd883010bd48301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd4a3010bd0a3010b4ca301, 0xac8e30109c8e3010a44e30109c4e301, 0x9ca23010bd8e3010bd4e3010b4ce301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010b4cc4010ac8c4010ba0c401, 0xb4d04010ac904010bd8c4010bd4c401, 0x8a4e5010bd904010bd504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0xbd4e5010bd0e5010ba4e5010b24e501, 0xac925010a45250109c525010bd8e501, 0xbd925010bd525010bd125010b4d2501, 0x9a506010925060108a5060109ca2501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac906010a45060109c50601, 0xac926010a45260109c5260109452601, 0x9ca26010bd926010bd126010b4d2601, 0xaa507010a25070109a5070109250701, 0x9c907010a4507010ba507010b250701, 0xbd907010bd107010b4d07010ac90701, 0xbd527010bd127010b4d270109c52701, 0xa45280109c5280109ca27010bd92701, 0xbd128010b4d28010ac9280109c92801, 0x9ca290109ca28010bd928010bd52801, 0x34000000240000000c00000004, 0x840000006c0000005c00000044, 0xc4000000b40000009c00000094, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0xbcc00000bc400000bb400000994, 0xc1400000c0400000bec00000bd4, 0xcfc00000cf400000cec00000cd4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xef400000e9400000e8c00000e7c, 0xefc]
private def c_3_0 : List Nat := [0x6ea30e4cb6e80214f939650004d2b3cb26007f50eff60c7590976266cea76549e50a7b40c9002ff8e76298ac3075e4400fea1dff1d80766071f3a9dcf679900050a818f004b53f8e, 0x608868400943a4cd4000459fd43bfd831c67c8d92c53a9dcf27adda1501ba007f45aff8e33e47244b8264ca8eb781dc8cfcca18dbadd002765116821188e4a214a94cac509dc1efc, 0x3a23210990045a08febfe39bb427629b22561811caaea9528e80124cae6347d4633580066e8022d047f50eff60c7592c53a9dcf27b8fc9ba92f2a7595680998d23220c08401d22b5, 0x518b012ac84001e5163c37400dd8b411fd7fc715932eb5225e52ea2a41e50e932a6400134c306328983c412507005ff1d162b37608fe2a99d9d42752992e2f9528e80124cae5831a, 0x85230e0ee77000c64263b1c01904cbf8f0777e25eff60b2589bf08944a53c454e3ed592c0d07980bb38c20010b89a3652008a1193ccd85be8e7280037f217f5233929144f07e1713, 0x4cbf8f0777e25eff8ec9b74a9927745232b17311808ce5fa21dc00c8265fc783bbf12f7fc764e1054c93ba28e6232799d0b89a3a1000c8265fc786edff1c5425e49e0464f31e16fa, 0x46011ae1f005fd262e85b05461d10889f6c03a9c57707003faff60b258b20993c63b26dd4b9ddf9084c3b9bf071cab026b049c2d3c9c933b800a46704d28c183a4dcd07004213190, 0xc9b75269172abe1310110ad18ac6e32c7c707d32c00ee703faff60b258b20993c63b26dd83b7dcaaf3b3ec3f154a33494ac09076270b4707c017f4f1183f0b64ad92309882fc7e2b, 0xb258948c79632d22bf1006158fc221d1f4d7004b2ff0b609953c176f49d8a0f65801dce0c8265fc78bfe3b261f52329970b608883c207e2fd006e5d07c00febfd82c962c8264f18e, 0x3b069bec049114017f85b04cc9c6f39259094486a22c50603001904cbf8f17fc73b9c01f25e49f6d72511a2afc3a42d969d0f8011c74661d001904cbf8f17fc707c96fbc93b9c160, 0xc8265fc7822be9bb7fc764c3e4c2abc41867849b5da8958b94087362bed741b30000c03f630fc007639b7ce8007f376ff8ec864c3e4c2abc418ce33d82c9624c9e13c9c22bee58ac, 0x305721f5bafcda1f005ff1d90a5d369d51a95514cfeb058acd67b45ae16f70fadd7e6d1f802d9553687c01904cbfaff8e6ee4cf01f2a99c98f1670308afa3a3ec8c3f961801800, 0xa5e0ab16218d370759b353b095ab3d470b5bb454b0d5cb5d52bb5e1f87c8a605bb14352c853d93873879b9f8f13d1f1288893c652e0c001bde4a94604624730005f0e60002febe45, 0xadda2a534c3572d754ae87ebc6022add8a1a96270e65f30a66069e2a93de21f000c160ca098c5d29e00244dcf14a221bc0f93a5d31194c8026aa039803217fb055dfd8ec026418a6, 0xc86387f2c0d2ad8a43208808ab331191903f00154986864134acf5228002e5f30aa87c40640fc000cc85fec1577f63b00a6a58fe5d2fc1562c54d98e0eb366a74cb095ab3d466785, 0x25b99746f36b487e007f5fec01fb25881990c70fccd2c0baa98a3e20084c0b26415096657805c018e0d2ad8a4320880c0c8312ccaa4c333c4cc00269599e60003faff600fd92c40c, 0x4012ce8c47abbc12660005e16febfd803f64b1033218e96429243f26958c26020371542b100657cc440245e8e22a19400921f901b8aa15865623f006394a19552fd8a26488855e67, 0xe2ad80c514a487e2084a456067263957672383482e0033195fd7fb007ec9620610db8ab2007212b1141cc00650bc2dfd7fb007ec962066431c4d2b18086dc55900421c84af52228, 0x607ec9620bb0558669642852dc20098cabf0c830017f7f5803f64b105d82ac1f833218e0e19486dc2009a1266001814a65002ad80291f801fd7fb007ec962066382f0b32998e6a5, 0x709c0017fc7194e0e1269819f1d03994000c361999f1d039c000863633ccc0008c8e247803b3cca000b832ff8ec04fb033d9d4ee781f000329f7fc73b2974ea685c017fc73fac190, 0xc01013381c69c0ac4d30a718c2f11b7cc2000bdff1c5425bd138000b832ff8e9d4ed553ca44f4e743a2d1d32009f5067e73004b02f7f0cb14ca4050184e0aa39000197fc66344a31, 0x5f002753b54800e49ebfe382e1fc98331923bae354176beaa6f979bdde94000bc5dd5200822c422c5bf03940000f85c186c433c93c009605eff8e391854aa9269c80017065ff1d8c, 0xf85c197fc71cb269e822c5414339cf678a918af8cac532802fea0c707c2e0ca19ce7b3c54e030583c26170c724f41062ddc9ac6580e02623138ac5af8ce54653608ebe00325ce2f, 0xbfe3b198d3313726602b270c84330895421c3828c362161af0e8f47c210db0c300005e236f9c0001f0b830e06639325ca23330002f7fc6634181f38199c278c719c96ca6991ce400, 0x26ac5cc1c2a9321ece23198001f0b8314661421a99a640005c197fc7190c26c26b94c20030264cb7f7933c8661558703621862b0502661984001f065ff1c862b394c8003287c2e0c, 0x66bc13a4231b1e48ab242b01f2b742601800321195e6123000c0650f85c197fc7211206a78109561b333d17a862b01c38e6879548cd923002fe60328303e840b9a9e04255a431c6c, 0x25bc0c26775a69d3172d994001706134bcfb320002e6131800185c25951e0610005c96600005cce46000302e5c0f8025b494f85c017fc70302e1f3298132a99e4f4e7432319ca84b, 0x5ebecbc9c75a69d3172d96c00990e046252b038399eaa1a27000c5558386d2b4c8002f2e979cc0017065b67d749edce797254dc45f6f390002e0c2e12cc867759952e660005c185c, 0xb99d2e3a14290285b000302e61394c0e76db012ccf63b2d9ed36a2d934ca7a52ac56c99b608050ac6e12450005faa8509900264232b071e9747a0005c1861394c0e76d2e12de067, 0x3d1e8000c0b99dc061b697096f03c2f5f67a6287023127416938000752032ff88be04e6e44338f4000b830ce5b70184e53039db6c16314596cf69b519523066084850005fdb0ca00, 0x32da8b763b4d96ce5b000328878a33eda7482016c001706198c36d2e12de067394c0e6a99e4f71e5b700a28878a33ed387a60ab07e490335450000b830b84b32186da67108898ab6, 0x5838028240005c185c81198966430db4ce5b9f5d27b739e5c95371125bd943112000181725972042853998c36d33cc0e6a99e4f71e5b48b044222092cdbc692d800193039d8218bf, 0x2d80182ac1612c000c0b99d605c25991cc2430db5e0a7110a260c139a491aac8838c4c696a2a9a0b4021bcdaf3140002e0cb6cf8d93d7db4e783d548a0000c0b92cce5c810a14e24, 0x34b7872358d09000a46708840bf5d1b8b60031db448282dcf8465c5498450000bcf0c2000bcf4b80014119601f30191cc63b689260732588840bf62ae9325b3796c00bd6781d1322, 0x30134b2f22c8002e4d2680018172f18000c915b85c83727449de412700100715d96800a4540a098000b93050000f918c063123c2da284824d1f30609ccb62e53888420859aadac5a, 0x14b54d200339a4ce0006510d20006518ce00981cec16331d9ed26632a45830609048000cb5198000cb298c002451cc0e6936088842c055930b4cd0422dad2224164b20012319a04e, 0x302e5d3d000b330398904421262ac5c4a6fb58243a1b020ecf03690a4e6f00031366d004c0e6a9309731e2451965be123b19d9a6911084104c62b5a90482c80182ac488fe2006, 0x6b124b63240339a28f41451de442c0005cba373391e88784648832898c8002e260e22f134b9d83c448abc11e5b00090de59578b89820593140a0991338b0802d960007a2c0a1e258, 0x260a4241408370ec5966bc07c6d4745452001c44c7c44860f8009403468b200981cc48592c305584b489255edf88354d2121c228ed1378110b0002ccc0e62437abc5c4c102fd5458, 0x6e130422057afd2638192019cd14a0250514779101200101297432370259c32001289838834052e760f1122af04a0e000601f0f80017c98f80058981cc48c156245263f16c415edf, 0x981cc48a36488842c062aac56e570ac4b40e1bb365694459e2311a021ddea32001607c29981cc480951888424c602ac7e486332456e52d335a0084593812001496260731212494ab, 0x728486c97159d8848c679e1d71c2704800172a93801128d10928f021000b029190247d303989220c0488855eb51713040b21c265c21180070350e228007cca1c0e00017228e0003e, 0x94f8e45c649844aa9090010a867a8480024981ccb0291f0246445092adb82157ad5262e2608164384cb85c8111a07225250281c805f8f824001c0d43838002c0a4643e120a95edf, 0x5284800099cd5ada1235a15e2090005c181209000ba3c0aa90240012024d6906f848c04d1f3f27d74369703864308a4eca9b7dc412000605ee4290005ee61c0009012906f9adca6c, 0x6682800091204960e00aabdbe140a8007c09093990c6c421a9e815001e89c287884800e0819e816009cd5adb6e090f8020b008014ab11282c000105c5802000b8302412001787a16, 0x3282416c15609872d48ba1c2c0005006607354984b98f0482c44c15624a20266a2a9b887a4034cf2b8b8d42a000482c02240acfae85c0e18452a9b8dbce0a3181dd2e4c6737c146a, 0x12ab090aaa4054000a00cc0e6a9309731e1c33854982160315565a155219a48043584a000a93015303982416010b085805a4941872d6558a99a080e000020a981cec16331d9ed266, 0x398902aa325824161c1004d7ec559095ad13248683c446ac36288b0e0000b224395dbc250002a60730482d604c3d0a094f16b2552cd48c8cc380005006607354984b98f0a9303867, 0x801e0821b21bedf4740b000140905804481557b7d2e144d41a2eb0261e85016788852ac0912282a00054c0e6090580448155192c38971d26a0d17262484110602c84a15000041530, 0xa5024002404804160a981cc2a3e09399601657a8d6a4b102fd8aaa4cb2874337504656786781d1318008001215092c07c0a981cc16011208828c15637dd492160fe20c9133706f05, 0x163f5445029b8c26000905402095191c2caf11d82c2978a2519c2009ac96e813cc9838de8097c260016235981c0003076160000412a60a8001412090002f4c090000209a58280001, 0x4b9fedf70122144d20300a194da2384c000c1e8a0001243095cc260005cac25000559cf111890000c1e08c00172a07800150902402af5188c2c47b05852f144a33826b960a052692, 0x188a4000909054260b429392960b089c526012c5a40310b3684e000abad9431148002a010484c164751a9c4c205cb04a42d5109c00150491d7ead13898001509024261f2307a28f0, 0x468c1810d89818bed9511040c000480426225ca056e8336861f01800054e6200002402120a84c16278a890da29b7dc120af0f3c106b9103096e6e0980024158a88cf429300962cdb, 0x5c9b42ccd41a0970f90d83400010a8481213112e448830c45428060f859becd4230526926043436060000424150484c44b9122056e188a834fc1441bc1f1020f211cf6060d852692, 0xb0a385a9789a89d062068002a033d08d48060004c06030004812150088044b9032501af08a20828fd05a16c13160d86649117ccd7f389a00db1359bcd80600090540209032502622, 0x412068a0357221098922a7f068000203048482ab88a13960a459a148e51b0042c2254bb25d631098002b206d0a020000080c24090aa0d047d122a1704e1188420b07ca16c0c1, 0x8240c1e4a2bd46248aa10ea833fac1721c0a014351e86a2c0a000082572ef808141e9873c609e025b814000104ae180710a0001201090181a9412455067f5cc0842845c300e20d, 0x9028160a0005e9a0b000340b140782c0a0009850160b000242a060900c1a058a582c2971782e2a102709548b6758980e110203a300b00048064e42ac02800030922a7f078002403, 0x182a0a0900412948a8903c974d5bee00b420355e0c07a04f2b99588410b8083ce367c08000248612b942000008256f55078001953060002f5206800195005800140104d381400, 0x12ba862a56484dfab77c038081973becd07c6446092075700c0009090182a0302bc12915084090960b08c148240f1e49ee7098001212030540af04a454210242582c23090b6c5011, 0x28540c076483862284bca80e00020142aea648c41c00030542405300962d2118a51b4070000c2a1602800061f020000a03018000609008542406780792915084090960b08c14811, 0x4020000306bbc06000700c081d018000a0451810000d04805720e000281881068001624060001c1405800140f050001c0a050001412058301a0a000382b70070000e09b78380004, 0x140401019ec02000181e56030001012015c00400020400e32020002818033c80c000b034540600018341c0201000080962834000e020840800040159a050000c1c04]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 746529 257904 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 298 57 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 257904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,5,6],[0,1,4,2,3,6,5],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[0,2,5,1,6,3,4],[0,2,5,1,6,4,3],[0,2,5,6,1,3,4],[0,2,5,6,1,4,3],[0,2,6,1,5,3,4],[0,2,6,1,5,4,3],[0,2,6,5,1,3,4],[0,2,6,5,1,4,3],[0,3,1,5,6,2,4],[0,3,1,5,6,4,2],[0,3,1,6,5,2,4],[0,3,1,6,5,4,2],[0,3,5,1,6,2,4],[0,3,5,1,6,4,2],[0,3,5,6,1,2,4],[0,3,5,6,1,4,2],[0,3,6,1,5,2,4],[0,3,6,1,5,4,2],[0,3,6,5,1,2,4],[0,3,6,5,1,4,2],[0,4,1,5,6,2,3],[0,4,1,5,6,3,2],[0,4,1,6,5,2,3],[0,4,1,6,5,3,2],[0,4,5,1,6,2,3],[0,4,5,1,6,3,2],[0,4,5,6,1,2,3],[0,4,5,6,1,3,2],[0,4,6,1,5,2,3],[0,4,6,1,5,3,2],[0,4,6,5,1,2,3],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,3,4,6,1],[0,5,2,4,3,1,6],[0,5,2,4,3,6,1],[0,5,3,2,4,1,6],[0,5,3,2,4,6,1],[0,5,3,4,2,1,6],[0,5,3,4,2,6,1],[0,5,4,2,3,1,6],[0,5,4,2,3,6,1],[0,5,4,3,2,1,6],[0,5,4,3,2,6,1],[0,6,2,3,4,1,5],[0,6,2,3,4,5,1],[0,6,2,4,3,1,5],[0,6,2,4,3,5,1],[0,6,3,2,4,1,5],[0,6,3,2,4,5,1],[0,6,3,4,2,1,5],[0,6,3,4,2,5,1],[0,6,4,2,3,1,5],[0,6,4,2,3,5,1],[0,6,4,3,2,1,5],[0,6,4,3,2,5,1]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1116960) = true := by decide
private def ptags_4 : List Nat := [0x4c0630002c0630001c0630000e063, 0x454710000640630005406300034063, 0x45e7100045c7100045a71000456710, 0x45a810004568100045481000460710, 0x454910004608100045e8100045c810, 0x45e9100045c9100045a91000456910, 0x460e100045ed1000456a1000460910, 0x45461800569310005ed21000460f10, 0x45e6180045c6180045a61800456618, 0x45c818004568180045481800460618, 0x45691800454918004608180045e818, 0x456a18004609180045c9180045a918, 0x4565200045452000460f1800460e18, 0x4605200045e5200045c5200045a520, 0x45e7200045c7200045672000454720, 0x45c920004569200045492000460720, 0x460e2000456a20004609200045e920, 0x45a628004566280045462800460f20, 0x454828004606280045e6280045c628, 0x45e8280045c8280045a82800456828, 0x460e280045ed2800456a2800460828, 0x45c730004567300045473000460f28, 0x45ed3000456a30004607300045e730, 0x460e3800456a3800460f3000460e30, 0x460f4000460e4000456a4000460f38, 0x5ed25000460f4800460e4800456a48, 0xaca22010a4a220109ca220100569350, 0xbd222010b5222010bce22010b4e2201, 0x828831107a883110bd622010b562201, 0x7348311082c831107ac8311072c8311, 0x7aca311072ca3110828a3110728a311, 0x728c4110835631107b8a311082ca311, 0x7acc411072cc4110828c41107a8c411, 0x7b8c4110834c4110734c411082cc411, 0x7b94511083545110735451107b96411, 0x735461107b965110835651107356511, 0x7b96611083566110735661108354611, 0x828e51907a8e5190728e51907b96419, 0x7b94719082ce51907ace519072ce519, 0x729062106a9062107b9671907356719, 0x72d062106ad06210829062107a90621, 0x835062107350621082d062107ad0621, 0x6a9272907b9682107b9662107b90621, 0x72d272906ad27290829272907292729, 0x735472908352729082d272907ad2729, 0x729283107b969290835692907356729, 0x7ad2831072d283106ad283108292831, 0x6a9283907b9693108352831082d2831, 0x6ad28390829283907a9283907292839, 0x8352839082d283907ad2839072d2839, 0x64b820004c3820735694107b96839, 0x55400000334000001140006cb82, 0xdd400000bb40000099400000774, 0x10240000101400000ffc00000ff4, 0x1764000015440000132400001104, 0x27540000253400001984]
private def c_4_0 : List Nat := [0xd1d0cf33464ca2690069cbcccd686800df69690069de6900d50654da00d5da02d5000651d800064bd7000638d600dc04070600dc040400d80406d60400d6d7d6, 0xc6dd00cbd504d4ce2f6715d209d1d05e4bcddccd00cbd1d0ce47219bdc00d4d15d66bfcd00cbd3d04dcccc0006cbd3d051d14bcf384734a6cc0068ddcb0068d3, 0x3f3ab29e60e100d0cf37d1ce1d557d253285df02314495e100d4d3ce2c27e0e000d2d1c6bc57e000d0551d1b538edf00d3d1d0cf474d34a5de00d4d3d209150f, 0xcd312dd04d1d0cf4a37de010100d0cf37d14ad312d20cd418ce1d55dfd90102e07de13231579e0b583b7ba94f0100dfd90201d0551dd20cd4cfce7de12f3231, 0x24045e01d418d20cd312dd1dcfa99adf5785451bd9023144955c00cb04d15ed418d20cd312dd1d1b5c931b00d0cf7d7738df00cbd4d2cf3f3ab1a900cbd418d2, 0x18d20cd312dd041dd1cfce5e5c2c2127c61b3ad90285444245abbd630200cbd1ce24045ed418d20cd312dd1dd0cf5c474d34851b45d9024495ab285c00cbd1ce, 0x34457785250100cba9dd04d2d1cfcee0df25329a1b5745851b00cb68e0d3d2d19a5f1b57625c1b00cbd4cfbca53f5c0068d4d1d0cfcec22b3e97a1461b00cbd4, 0xd30f15d209d1d002594ab1dd3464a60200cbd504d4666701d30f15d209d1d0cebfbc5823492950c57e110200cbd4d3d2d1d0cfce180c12041ddd0102e01bde47, 0x402c764512a63dcb20c3459ddc9413bab0200cb04d30fd415d209cfc7b264debc410c00cbd504d415d209d1d0ce672f66cd0247dc5554b70200cb04d4cf4267, 0x68d4d3d2d1d0cfce634f11287b302c27bd662f4285433a74b0080e6098a2461200d4d3d20d1319c80c00cbd4d3d209150fc40400cbd5d30fd415d209d1d0cfce, 0x2f31bec822609d1800cbdb0503d4d3d2d1d0cfce121810160a1b7d2a2fc8be3d4885b63f1200cbdb0503d4d3d1d0ce2c27baca4866b61b00d1d0938e481800cb, 0xd1d0cf183851541b1d573a851800cbdb03d310d416d20a040705cfceafb52c3f6077c82f1d00d1d0cf4835a81b00cbdb03d20ad416d3100705d1ce1257217d2a, 0x2800cbdb0705d15dce25d04bd3cf7d4d347744a483111d00cbdb03d310d416d20a0407d1d0cf18474d3485383d42b34835a31800cbdb03d310d416d20a040705, 0x8059140810160ac00500cb68d3d0db07d14bce25d25a1d30284ccf335227d42c055d03363b4044bb11b0745f145910160ac05c00d1d08e9248590068d2987a08, 0xcbd30fd415d2091319c71800cbdb0703d4d3d2d1d0ce10160a040c184b250547217d0c00cb68db070503d4d3d2d1d0cfce4b255d5a1d30285233464c5ca011, 0x180068cb02db07d4ce1d2fd209dc180c03d30f1ad1d0cf52348b48354ea3590068cb02db07180c03d30fd4151ad209d1d0cfcec7512adcb252348b48354ea31d, 0xa6180068cbd5d30fd4151ad209d1d0cf02db030c071d4266184b5154691b8a0b11c50200d3d04e1b1b00cb6802db07d4cf1d42ce2f181ad209d0599b307a7433, 0xd4ce2f19d0cf3818d14b857721180006cbd419d0cf3818d14bd2573a855c00d506665900062f540006181d00d5cb02d30fd415d209d1d0cf5a60515466b04734, 0x8d630068d30ed414d210160ac05600d50b0b00685651006820200068cb434300cb06d4cfceb02c3fdf380006cb68cf1843d419d3d051d14b3882a20e2f0006cb, 0x2e2e00d506601d00680e0e006808080068141400ccd0dacfd6d4d2d1ce1d54595c182f384320510b7463d90301558f180006555500ccd0dad3d8d1d7cfd61b56, 0xd1d251ce20182fd0cfd6d7d3d869dad4962e31ad743e5c00683e3e00d50631310068cb5b5b00d0cfd6d1d7d3d869dad4d2ce14080eb9c3201d96ad2e2f00d5, 0x2669dad20b1d790231776200cb21630068cb6262006826260068393900182fd0cfd6d1d7d3d869dad2ce5b205c0b601d3b7902833143745c00d53b3b00d55860, 0xda01558f5500060d0d00d5061c1c0006191900d0cfd6d1d7d3d869dad4d2ce182f5c82393eb9266296ad2e1800ced1d0cfd6d7182f5c8243d3d8d43eb962a663, 0x442d8678231b00d5232300d506444400d2d12f5590025b925a00065a5500d5065d2f00d4d3d1d0cfd6d7d8da6918191c2f55db030c1b8a1800d2180d021cccd0, 0x34300068cb302d0068cb1a1a00d4d1d0cf8a48355a131b1987130006421b00d1d04818d3ce1b132a917a201300062a2a0006131300d3d04ecf35d148d4ce1bbe, 0x684c4c00684646006833330068cb52420018d4d2d0cfce13141a0834ae1dad2e40962d7b75301300d540400018d4d2d0cfce1b195459ad1d282d7d77303400cb, 0x393eac5900130c01d310d416d20a04d1d0cf4233464c8f4a5037a15200d2d1d0cf13423346528d1a02550d3d821300063d3d00d3d04cd146cf3348354e9f5200, 0x1a08348fae0a30550d3d851000cb470a00d2130c0152048c0856040052130c01d310d416d20a04d1d0cf4a503753590e5b5194b4600400d381a10e0e00d4d2cf, 0x371613ce6023ad96402d8999093400cb090900d1d0cf33460e1600cbde130004d90301d2d1d0cf104233468f1a02550d3d82100004d9030118d4d2d1d0cf8c14, 0xd350cf37340e51ce2016d4ad962e4000d2d1cf603b883b0004d90301d1d0104ad350cf3716d4d2393e34883b40ad3400cf43d43ed23904d90301d1d0104ad350, 0xd1d046517a96311300682b1000d5170e00d4d3d2d1d0cfce04d90301104a50371316340e5b20513b9640232e5294b009040068cb655200d1d204d90301d0104a, 0x6121200cb3a3a00cb573b0013d452cf3ece1014041cd20b18d3d1d07a162a543182963d17c7b22b3400cb4d2b0068cb5f170006251600d4ce1014041cd20b18, 0xbd1d0cfce14103e52133442b03b093a07050184732407001805120500d1cfce45160574400700cbdb07d1ce25d04b0547217d050018cf821240450006454000, 0x917f222200d2040b07d40e13ad171cceb015123899312100cb15150007d4040ed311d20bd1d0ce42464cb8c1231799b0121300cb2c1200d5111100041cd40ed2, 0x4023841200d4ced30411d20b070e13ad17d0212bc51215cf30d1014024762300d1d3d0212b04110acf30d4d20b070e13ad17c5151cce127744a42f5108db030c, 0x17d0212bc515300a0140841100d1ce1216d2040b07d40e13ad51081c18d0db030c918b482200d4ced30411d20b070e13ad17d0212bc51215cf30d10a1c772201, 0x12303ab21300cb3f1200d5491100d5360700d4d2d1cfce040b0e1c0713ad0851391216822211040023111100d2040b07d40e13ad081cd151cf39ce121682d311, 0xd3d2cfceaeb93926732300d3d00421cf07d111334ca02200d54f210001d0cf0407d11118d2ce0d1c02138983370a3b637cdc17190006321700d419d20d18d0cf, 0x1118d4d2ce10231681887a393e0b0e26c10b00065e2300d4cf1bd23dd3d0042107d11118ce237a1026aea0391000cf40d41bd23d01d3ce2a1723103e73230018, 0x40718d4d23d1b40020b1c8912303ab20b00cf40d41bd23d0118d1d0ce0b20465128ae17143e730b00d4cf1bd23d18220b1408ae0b0022cf4001d3d0042107d1, 0xcf0407d11185aa23100002190bd3d00421cf07d111d4d2ce41373c0e1085a41614770e00cb271400d0cf30a91000020118d2d1d0ce0a3b637cdc170e0001d0cf, 0x6610600d3d0042118d4d2cfce0112303ab254dc9b0e0100d5060e0e00cbced327d42cd2d1b266bbc5580e000e020118d2d1ce103b63dc761701000e02190bd0, 0xd4d3cfce123a082a5431179e1463bd0800d0cf3043d2d10155190b18ce087d1a8274200800d2cf3ad4124301061d190bd3d00421ce2d1474c5c9082e299c0800, 0x150fc5c92e299e0f0008d2d10155190bd3d00421cf071185a40f0b00cb0f0f0008d2d10155190b3b09850900d3d00421cf07d111ce6314a40e00d201061dd155, 0x421cf07d111a4832b1c05060001db03d3d00421cf07d11148354ea7030018d2d1d0ce19011d06080e090b0a0f7d31179e010009080ed201061dd3d00421d4ce, 0x1f0200d0d1d218010c03041a020d8b4622010003010cd0cf040718d2d1ce050a3b63068e311c1375040018d2d1d00adc7d0d060001d0cf06301305050001d3d0, 0x401031f010002016d010002016f040004021e020001036e701f0400020103030071721e0300016c6a6b]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 1581345 1116960 autsM_0 autsA_1 autsB_4 specs_4 [] 8 8 255 63 225 40 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1116960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_1 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1548144) = true := by decide
private def ptags_5 : List Nat := [0x2d04b0006304b0002b04b0002704b, 0x5a04b0003a04b0005604b0007104b, 0x2714b0007404b0005c04b0007204b, 0x3614b0002e14b0002d14b0002b14b, 0x7214b0006a14b0003a14b0006614b, 0x5a2b5000562b500007414b0003c14b, 0x5e4b50005a4b5000524b50005e2b50, 0x5e8b5000568b50005e6b50005a6b50, 0x5ed250005e9250005ed150005ecb50, 0x5ed158005ed350005e935000569350, 0x5e935800569358005ed258005e9258, 0x5a4d60005e2d60005a2d60005ed358, 0x5e6d60005a6d6000526d60005e4d60, 0x524e60005e2e60005a2e60005e8d60, 0x5e8e6000568e60005e6e60005a6e60, 0x569360005ed260005e9260005ed160, 0x5e2f68005a2f68005ed360005e9360, 0x5e9268005e4f68005a4f6800524f68, 0x5a307000563070005ed368005ed268, 0x563078005ed370005ed170005e3070, 0x5a507800525078005e3078005a3078, 0x569078005a707800527078005e5078, 0x5ed278005e9278005ed178005e9078, 0x569380005ed280005e9280005ed180, 0x429020003a902005ed380005e9380, 0x6a90200062902000529020004a902, 0x531020004b102000431020003b102, 0x4b902000439020006b10200063102, 0x3a1820006d9020006510200053902, 0x431820006a182000621820004a182, 0x6b18200063182000531820004b182, 0x42a0200065182000539820004b982, 0x6aa0200062a020005aa0200052a02, 0x4c3820006db020006530200065282, 0x6290a0005290a0004a90a0004290a, 0x5310a0004b10a0003b10a0006a90a, 0x6d90a0006510a0006b10a0006310a, 0x4318a0006a18a0006218a0004a18a, 0x52a0a00042a0a0006b18a0006318a, 0x6528a0006da0a0006aa0a00062a0a, 0x4c38a0006db0a0006530a0006da8a, 0x4c39200053b1200043b1200043a92, 0x43aa20004c39a00053b1a0004bb1a, 0x110400000ff40004c3b20004c3a2, 0x11440000113c0000112c00001114, 0x116c000011640000115c00001154, 0x1544000013240000119400001184, 0x1584000015640000155c00001554, 0x177400001764000015a400001594, 0x1884000017ac0000179c00001784, 0x199c0000198c000019840000188c, 0x19c4000019bc000019b4000019a4, 0x19ec000019e4000019dc000019d4, 0x1a1400001a0c00001a04000019f4, 0x1ad400001acc00001ab400001a9c, 0x1afc00001af400001aec00001ae4, 0x1b3400001b2400001b1c00001b0c, 0x1be400001bc400001bac00001b3c, 0x1c4400001c2c00001c1400001bfc, 0x1ef400001edc00001c6400001c5c, 0x1f4c00001f4400001f2c00001f14, 0x214c0000213400002114000020fc, 0x21840000217c00002164]
private def c_5_0 : List Nat := [0xfd006e7c348200413ea850008487504b824b004d52848400676d51fc00423d3fa874008d92523700b0bb27372f972700c3bc8d92522700af7424002722248822, 0x846e2a00918c512800282d0c0e000ca42a0c000c0e290c00242769633774fc22849a4b50712570fd8244753a27008d9e3a3a002769633774fc222484707d82, 0x8f8a5603003339953900839d212100246963270e28742a22031c519943b1b2b3b54446b7aba83303006d7b333300899bb7bab8b944002223032d000302012603, 0xbc3900bc363600b0bbc3dbdde03600032d2d00cad9da2d00240319270003ca240024270e03b0bcc3282e36960300270e24696328742a222d041e0321854c8639, 0x5d5f62ae5d0036e04bb1b2b3b5b7704d529e75009a923170004bdcde5600afdbdd4b00dfe04300bd39c243bebfc1c0390039afacb1b2bab4b6b7b8b94300a5, 0x747040ab17487332002223755e9a48497f48006c7a865d9a923575004041947000a7aa32320036c7c675c48e69c5b1b2b3b5b7705d5f307b991862006d91185f, 0xab4948717d232576051b1b006e7c74498c965a4e9e7600ca5f4c7696184800a8c48e69a6c5329a924134a7a9ab756048178732006061a37500698e5d5e5fa732, 0x32b20eb3b54844291c4d6e685d5aa2a0593200744293a83e4d0041429342006480b7bab8b948003639c7c6626489a832e04b1b32001b4d529e1b009a92744134, 0xb7aba833020002202221854c458698530400220e0f0d1e1904882302000e294d4468221c0201ca190100220e261e07020c151702005c5ba044003639434b56b1, 0x32360e010204072c4d44680200cacbcdced0d210d317060700020e3669634356846e74918c5104003632010e2202202c0c196963434b56b17eb2b3b504519946, 0x6c7a351e006a78311c001104cacbcd8d925c5b555d9d8c99131acf8166d114172b0ad3150094703ba89f384e4fad14006a783013004d448d11001314112b0400, 0x16d31e00d6d41600118d5c5b8515007472413ea81100ca041115745f8c5d545c9a9e1c1a1e0a2ba3a15881663c0a0004cacbcd160a170a00080acfd3d10a00, 0x5f675d549a1cce1acfd8d11e0b21172b756590410a00676d572b006b79335d6e7c342100ca0a1815cbcd8d925c5b555d83677b13ce1acfd89c8bd114170b1e14, 0x26880b02000b8d925c555d677b130b00ca745f675d549a1c0b000232360a6963434b5684629a926fa882411bab7d710447253a05951d0400cacbcd0a18151474, 0x4e97494aab140004c3130002e104040004741304002d2403371319566e68141300df521400020324e1372a1913002403fc281804002d02020036320204221523, 0x1304df564bb1b2b3b56e685d5a1b0e181c7b30b71800a8a6698e5d5e6da774704017731c002d564b999d4e77494aab1b00042d0324df564b22198d925a5d837b, 0x119a2318640b07002d0424130314745f5d50a7df4b7c18a882a9608717750e4d292c07070013042d14df564bb1b2b3b531b718000324146e185d5f14002d0324, 0x11000b2403cd11000324cb0b000a01010011130101000b0a0a001103130a0a0022270b14230b00111315140003110b0b00071339110024130314745f5d072219, 0x181b04f21800071bc91b000413c81b00151318f11800180324f018000324ef18001504be15000713bd1500110114140002e41400070402e202000111110011ce, 0xcdcfd1d3160500211c6e5d61a21c0042652b3d3fa81c00041507fa0400041b15f904001c041bf8040007131cf71c001c0324f61c000324f51c00181315f31800, 0xe0ccc16cd06060006d80fe5cfd1d3d7d506000de310d01fd206d30600050d2c20e310091f0500e51a0d0005e30d12cc1617090500cc191600d8e5231c2505ca, 0x20200030b021804050200ca0e051606292ce31008170500090c06000e05062c090c2205006e7c420cc3a8ee310c00f4fb2f0c005da29199615eaef4fb2e0900, 0x2030111ed0100110103030003ec0300030715eb0300030715ea030003131be903001b1303e80300040324e703000324e60400140a]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 1581345 1548144 autsM_0 autsA_1 autsB_5 specs_5 [] 8 8 255 63 165 28 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 1548144 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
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
