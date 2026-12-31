import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 457376) = true := by decide
private def ptags_0 : List Nat := [0x1c02b28b1400f28b0c01728b1003518b, 0x5a471000564710005e27101401748b, 0x568710005e6710005a671000526710, 0x564810005e2810005e8710005a8710, 0x5e6810005a681000526810005a4810, 0x5e2910005e8810005a881000568810, 0x5a691000526910005a491000564910, 0x5aa910005e891000568910005e6910, 0x5ab410005e9310005a9310005ab210, 0x526618005a461800564618005e2618, 0x5a861800568618005e6618005a6618, 0x564818005e2818005aa618005e8618, 0x5e6818005a681800526818005a4818, 0x5aa818005e8818005a881800568818, 0x526918005a491800564918005e2918, 0x5a891800568918005e6918005a6918, 0x5a9318005ab218005aa918005e8918, 0x564520005e2520005ab418005e9318, 0x5e6520005a652000526520005a4520, 0x5aa520005e8520005a852000568520, 0x526720005a472000564720005e2720, 0x5a872000568720005e6720005a6720, 0x564920005e2920005aa720005e8720, 0x568920005a692000526920005a4920, 0x5ab220005aa920005e8920005a8920, 0x5e2628005ab420005e9320005a9320, 0x5e6628005a6628005a462800564628, 0x5aa628005e8628005a862800568628, 0x526828005a482800564828005e2828, 0x5a882800568828005e6828005a6828, 0x5a9328005ab228005aa828005e8828, 0x564730005e2730005ab428005e9328, 0x5e6730005a673000526730005a4730, 0x5aa730005e8730005a873000568730, 0x5ab430005e9330005a9330005ab230, 0x5ab438005e9338005a9338005ab238, 0x5ab440005e9340005a9340005ab240, 0x5ab448005e9348005a9348005ab248, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0xa44620109c462010b9462010b146201, 0xbd462010a4862010b4462010ac46201, 0xa18820109988201091882010bd86201, 0xacc82010b9882010b1882010a988201, 0xac4a2010a44a20109c4a2010bd48201, 0xbc8a2010a48a20109c8a2010b44a201, 0x944c2010bd8a2010bd4a2010acca201, 0x9c8c2010b44c2010ac4c2010a44c201, 0x9ca22010bd8c2010bd4c2010bc8c201, 0xbc8830109c883010ace22010a4a2201, 0x91ca3010bd883010bd483010acc8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a3010a48a30109c8a3010b9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xbc8e3010a48e30109c8e3010b44e301, 0x9ca23010bd8e3010bd4e3010acce301, 0x9a0c4010920c4010ace23010a4a2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010bc8c40109c8c401, 0xacd04010bc904010a49040109c90401, 0xace24010a4a24010bd904010bd50401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010bd4e5010acce5010bc8e501, 0xa49250109c925010b4525010ac52501, 0xbd925010bd525010acd25010bc92501, 0x92506010ace25010a4a250109ca2501, 0xb2506010aa506010a25060109a50601, 0xbc906010a49060109c906010ba50601, 0x9c926010bd906010bd506010acd0601, 0xbd526010acd26010bc926010a492601, 0x8a507010ace260109ca26010bd92601, 0xaa507010a25070109a5070109250701, 0x9c907010b4507010ba507010b250701, 0xbd507010acd07010bc907010a490701, 0xac527010a45270109c527010bd90701, 0xbd527010acd27010a49270109c92701, 0xace27010a4a270109ca27010bd92701, 0xbc928010a49280109c928010b452801, 0xa4a280109ca28010bd528010acd2801, 0xace29010a4a290109ca29010ace2801, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x44400000334000001d4000001c4, 0x56c000005640000055c00000554, 0x59c000005940000058c00000574, 0x5e4000005d4000005bc000005a4, 0x774000005fc000005f4000005ec, 0x7ac000007a40000079400000784, 0x9b4000009a400000994000007bc, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xac400000abc00000ab400000a6c, 0xbc400000bb400000aec00000adc, 0xbec00000be400000bd400000bcc, 0xcd400000c2c00000c1c00000c04, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c]
private def c_0_0 : List Nat := [0xd10029299d0800a07e3daee1d6cceb280f00483e432a3899c10ab032bd13645220c9c71247985ff14cfe80007525bd33e0059278e03b89ca4f59e0057ee176c958ad765b559ad39d, 0xc5000f67e872eed99dc7e39942103be5a019802433d8dc562f1400c662f16003f1ed770eb6675940780241a0f910e80f5292e8eea4aaa562a9788a6d469d50c5002573a47c066271, 0x1ecfd0e6554f0f9da55b2dd4b50aea9b4ea8546a56f292c5687025baf1a0065323178c000300f00c5800f67e872eed99d650840ef9684003290cf680f529d08ed554aa5e8a998a, 0x58195e8134968e243fd20518ead12d4d55a400509ea62d2002e0c3d18021cbb118898ebc345c187a000628f67e3d634480cc5855f6d2802eb1c8d94e3c00404f12cc2af4dba4518e, 0x439d660d1198d1c7a8000e856d7d3802291249515e92f259511c8f584c27216049c42ea26ab1c543e88e9801a010e8e1cea03bfe008547ac20265343d1f0c723851d9a5003a88c2b, 0x4a01a98d3800fca33d941d470d043b3fa44e88747a594035301983a5e1321346980050751c0f67e874a210fb4ae9a29a74e8673ebb5d6a01a2363af0d170618340023048898f2f, 0xaa556ad57ac1fdfd280686c3c4183a75ae3ad3000a0ea381f947a68a69f4a2b58194c2f47dc4920937acc4b3a500141d470d34534e7e519ef409dd281c97007a3350a3258448c3a5, 0xaa2aaab56abd60ff014681e629d1a10dc899001f8f650751c3410e118898fa3342984b53aa2655555ab55eb07f80e980e9d21919ae99001ecfd0e11141d47011b1f466853096a699, 0x381ecfcf757bd1689b063eda461190a1d2f700438965f32aea0f6c0d1752ba37bd22d78b655dac56ab2da6ccf700141d4703d9fa1da0d288c449963e8c979f343d1f1145369c4b53, 0xa9149629d5a1c0563f595042c5e74d9800240f2ca2670b1003158f7b9fb1aeb061c1f7130f3e00099283a8e07b3f439ef14cfaead98b6557ee176c958ad765b559ad2f700264a0ea, 0x3d9fa1d8f7bbe2cc0c6554f0f9da55b2dd4b50aea9a75a7542a352b794962b4382156416893a4065e9300c00f8c563dee7b3f439f6d2805899553c3e76956ca5a85754d3ad3aa151, 0x6162d42c013aaa954b50800f67e8700c4616d088968bc5362dee2554aa88c436bbe000c6639c1ee003411d66b40057ee187cedb17868239c5d816001ecfd8ac65c2ec03b000c018a, 0xd080c42077cb42001948679327ad14a476aaa552e98b47c4056651b0000d1013fa3e74f8001ecfca15da8ce08515c013a802814964eb738458000019ecfd0e118882da17c5318670, 0x3f2ed470eb667742b453628344501bfb16253faa5b64605377180063484e18b004221241c5000f67e872eed99dd0a8def66a552e98b412a9adc0054aa88d66001ecfd0e50aeed99d, 0x9302edc003d9fa1ca15ddb33ba151d82dd4c60b0856a9a552ec00050d82dc7b3f439776ccee8546035a29b141ac6105f690949e8278d582145ac6b7000aeb57a19b1a0050d82dc7b, 0x3ae528a0d080391fb7000a07b3f285760380236dceb94a2834200e47d7a004c082107c3f41d7a1c10000fc7b801491afbb028576a3019e8221389c6530604522de5211b1043ae3, 0x2939ec00050af5607b3f2ed46b12815df70030236267a75ca480964f47c346b83b00007e50a8d80b1282f5649e162f40050b01ecfca15d80d7a90b71e827194522d05260e87242bd, 0x5eac0fca301d813a264c9e86b14891844c003f28547604e91980703dc39776cceaf582b001bacf41109bd0ccf067bd48a251bb922e2613001807050af5607b3f2eca05775c002280, 0xca621026001ecfd0e01a85776ccee844c2103be5a1000ca433c993d4a7443b2eaaaa54aa5d329b4ea7d42a203001f942a301af560c03809964504ca74f4358a448c22600300e0a1, 0x68ba3b4f540013c47a39c731958be56007c976a4c09e6891cf00053ea15160001f70030a593137a4284aa5378bc86435668c800a15ed3e56a1000945e398aaf400ad7182d4200, 0xa552e994da70c9e0a1958c8010e5ddb33ba15197d2d082eb2c8ad86611e56009bd211ca1508021d6ccee86954ba65369cf095d3d815229d42a3084b4dd1ee3988bde0002ea621151, 0x12af18eb30809a88bd17cd290510dcc5f712430c800a16935c123b8406c3d37508008c4420385f60950800a0033d9f946bb080986446221019b08258edac3200439776ccee8546aa, 0xd8788c449bb34ab600008c2a1656e85554aa5d3168255e2cc21445e8bf0718c1204a3015680176109a401025373d4400862c2c26800019ecfd0e1908c2a16d0a8554ada552e98b4, 0x2800cf67eb028da4d70adb8763d8441c3c6125cddd2af41580011494dbadc0043161d36e0011888cd5112ec0004da8896ad00140067b3f438651494d442aadb0218b0e919001f6d2, 0x9b8980032569f8f603b06288b0ec62ead8107867688d8bae85544738dd1d972345c71a005692f1caf890a318008728dae15b73c19187c90581e18074ab1400875b1e19d553c000ad, 0x3f0c95a267db4a003c22bc0c2989bcac511f578adc4ce2b09800b07485656008a4a4a68173ab820f0001ecfc268a4a6dd510a8980032569f8f603b06288b8d0a8d576e2133c11f2b, 0x4aa3a52ad0028dae1e13c20b819570c8002651b5c3c2718c21ce5c130005836893a4c0260000cf67e28098f59f4cca01aba5107832a3838f01a002800c4da775450e02600140067b, 0x48a63ec40d82400e104951360900110584620385cd2b94a0e3f234b97a4138579a04a0b532e80032300b256ae0003564704f00cf67e943a84c32220b08ce156982c4b01300210fb, 0x3d03564704f00cf67e2a3ec644416119c31247a39c5311b8c8007e3d80c1ab24f1c04c7a2a3ee10a36b8c82b9e892186400872b974a36935c862704a290d1f94a58a8000acae2e10, 0x303e540d001ecfc091089176090000cf67e87035649e38098f4322a28da4d72189c128a434a5423b62440200900056241e04824004416119cccd95d269466a5bbd9d4c129500026, 0x8006875149b9c10cc2893e12f200c000fc7b01a8d7609875b33aca07e853a50759c02d29054f1c24567b88a20f00068382083c7cd616001108ce1054a434408403c0176c3e482c18, 0x49ecfd0e5ddb33aca0c265d729380582c000d08040003d9f976a3049e81e350c4a43508133aca06158ac0561800024f67e875b33aca380584c00049ecfd0eb6675940304029f2d0, 0x6526546160884e8b2f130c9f68f981c5aa4517aa5c83a0b000127b3f439776cceb2946031fa74c05c583c9e236191059ee22b0c800099c82d598b168c8010e844f92f09a01c44c00, 0xa7e1b0524c2e104c00ba5cc40008703552aab310dae1800024f67e87035940f110580009019ecfd0e5ddb33aca0c4a02c08053e5a12f1d04c1e0f001ecfcbb01862502004c3ad99d, 0x6508c3aa307d9ae5712a5228c958a1c162504f1108ce2709055a0f004a97a5b6abb0d054001ecfd0e06825ee3254aaacc436b8c801a1b95c568256a8c801a1ba882e571a552e9b4e, 0xa703c12ca0188c16bb9e300a27f761c4282f97c99b07a0ed4a13508a1c163202e00c007b3f4381b75d08802c09650c846a3b30981e7117b541e0001cc0f52a3d9fa1c0dbae86e809, 0x5f2d01e00a9d7ec370bb64812bd6aa980c0d0011ce26876024007e3dc38120d0b0604c0301800f67e87036eba1100581372b880deeb412a9806003d9fa1c0dd0dd44172b8d2a974d, 0xc15de7583bc602f37ebd5f6f77c0c00046a3d080dd9152d8772748a36507e3a28beda0d881a348b316b1d4972688b2d046b2944b48940c000282f6ab6017260ec2e123a0b00171a1, 0xc18c998503842c281d9314000a352142165b798c226f51599d60700028c7e3a7da1d611d2ba0162500028cb70b1fbed0e59580c801a1ba882e5710488c06bb0b0604ad56c02cff81, 0x39b9cf60024e8406b8ba882e5710483e954ba6d3994a4a930305835eb54173c9d1c2163a8f200d4b19098cf4000e96e4cec0a1c000cad0ae2ea20b95c41e2352095aa0b3fcf3053a, 0x229045ecb7d99520b098a14e71a790d4300001a9194b8d0dd44172b883c300924940f423059ec3a70934c82851761ec00495180d490b8a8fc5efb66144b33c582410ab131c86526a, 0x1a9206d57f0bc721da45187450592785c6e232c634b01c15e62df46940007c2727160453735a3649399e1e4500068406b8ba882e57104b281e235228c8c9e0c124a07a3dc0daafe, 0x9495cc0789386000035213938b01f8ad0eb19398cf1293d000f82301a90a00b68be83b0b8a8502c7a27271606e14485d05f2800006a4592785c6e350a562b08f3a0b866771e80023, 0x3e1ae1d223506000030c54ebf61b85db24095eaf9aa060300006a40c2aacc437286001a101ae2ea2065292e5710788c12183e1404ad5059fdf5029d0751b0b3d2c93c2e3710962b0, 0x560009203563f0323f842b000642481df300a823d20ff94e7cea91962b0009c580ad42006654932000705e4e1e0fc2cfc0001c3cf8b7073ec3c1f859e800c86488ca00001d31870f, 0x31a71603f7dc9cdc788a2ec00d8c0ae800036ce84fe51603b0fc9956325649e1711886ef6c2b8d4ac0000d469c372b5f8072bb7d5c000c9823aad0000db249323bd42d82728d58bb, 0x21b615cae001a8077f03bf03310081cdd4f6571f95c0005a3c06a13f2ecb6568aabd08bb00125d8f342040e6af7a954c7295d80176a11fb49384e50801f727272714235752840067, 0x6e86954b031ea98ac178957aecc9947287a0000db20d28686954b035329b4e5660aef83bc5e6f57bbe5f6fd7f03e01f93c0c82d74bb592b8d45b2b4795e845600006d9592785c46, 0x12af566acc9947287a0031d58bc629a9580001c0c0f2e80840e71a98a21580006e86954b0300ca07a81b55fc07178e65d01c9840e794cacc72d97cc667341989c15114c8d894f400, 0x3b05d766b5e2bc98bb0000e1e7c871acd4af8b3b89610b7a7a32071734d780001c3cf90e5912496f1081cde9143398f18e97e44da4855d801d9152dab8000dd0d2a9618031e94c2f, 0x3f9b0989f2808d5e4b591a988f6399d62c180008d5e760bc462c108ca31d3122f310004c2dba2547626000070fd0ab8ecbb4fb1c986b742f00003879f16f0e285b576bb0008c070f, 0x80d7886e6398a87c3488a9c000797040e6f598bd8b473002a9867514a2d4ec1119e8012391224ea0072398864c000181ba101d2a96183d0261f633e592cb0e5bd9ed0bdb4daad6bc, 0x850cc3d3193a342536640642400d0944fe9f618a8eacb00034e2a615311fc7f619d58a00150f86911620001a1850686a955ab55d540601940f409ac564ff5a81b55fd5bae01cb75d, 0x3f31d662928c45fc3e03000fc177f49c3e7e0068406ec8aab88e516cab07c508551832a70003430aa261100ca801b9486d306348f8dc506854ec565849b29f238a8012a060a87d11, 0x681830a41fb2844c950cd25211150ac50b18c990ce35790a800b089194ce947a0a8000d1791550240008448c90c0001ba10181830aa5013088e55410da60c6e348f82a539c5b234, 0x3d9389c0037139604e00146753c04286531673a28a4b08b99928f456000101194a84000606861942201ae149a1aa2a2aa46ab55c54cf28d60fcc115003434c610ad534aa59f80003, 0x1132549a16a82da3263e0703aa390918d6e825b3ca2ac6d9a82c16000340c186500d70715f05044c95268448d505c98381d90c2c54163547958ee271719eb1170900006068619422, 0x8d01401266f04c11312700150e422890000606861942201ae148715f050481617aa1c837153fa160b1d49a3d090e1aa42160007483119349e248215000480d0306194035c1c57c14, 0x594664050000c1a060c29342165732a2ab87611d7c1da45187593ba88044c9125cb297128c0c0aa34e1f0c4fa054c4267888c9e2482028022a1d2293815310884e5d18888a80a94, 0x306006b865089f47c51859484602e84b8cf3dd52ab56ab9feb05c0016ca3322e0017c9f2393801a1ba882e216b92a054003f3042c00018340c185c32b4216764555c475f0740ad5, 0x51a70f8fa0e4a542133c17100b13015e4e5c0045a2e8b2e0001ba10181830b8ba88194a40e858140b6ab8c124621dc5cb720b0000c0d0c32844035c685f47c51858125c6a858000d, 0xc1858f63267858000506e8406060c2e1942215025aa4e0b42d485c1f9b9920b3fce8107c3c3ea521c0b0024f12439b800060686194226480f42b8270a812d505814ff3a044f02d0b, 0x12d515155228b6ac325855eb07f81bf883121b8d5ea672bbd9f67802801c8327f074b748a30e8640005945b6320003742030306170ca110a8120564a909cd5059ff053a041708cdd, 0x170e033e43c4c185232844c9152a0480f22b44140b03510223098d142806000170e186500cf90f110a81e2654115a20b050dcf13103000060dd081830a4652e04405150242c0f, 0x54831b812288594eb31a1428b430801800aa261fd967a0b0000b8701c3c4caa26115ca4354aa1a60c6e0582b45498494e12000170e03878988aa8a249c3d0a1f06e54c81a0428a16, 0x1e2446b2993a4024002611086e5190000c05c380cf90f13685a6a97336430473caa93f442214150e50803863270f42a263d94c511012000170e033e43c4da1032a898455439486d3, 0x2611064a869aa5b20c23b71d816090002406019f21e05c3e844d54aad5aae1865138440b153eab07f0ec547e00030170e033e43c4da1090c9541865138440b0a2a1a32681516861c, 0x69aa4620c0849c3d0a898f6531444018000503049ab87d080cf90f238993e3f761e688500c29194320a38e8a08183809c00341bcf4c10c089943f000180b87019f21e26d08487eaa, 0x1358ec965b3da6d56b032dc06b887b54ecbc3651687110806d901b000180b8701aa89844192a1a4d354830240002e1f42033e43c4c06093548e9f280fdd879a2139544c220c950e5, 0x4d0fc000602e1c24265b80d710f1fb4df90323078847669514701594c5224861c0000c05c38484cb701ae31189c864418d27d9003c1b128e64339902207e0002e1f1012c4e4323a1, 0x18091c0e30406c000602e1f4390c400c2426c8e261f635c2dec965b3da6d56b1c278963f063ec36251cbf8ecbb7431cd61b000180b870909a1c384f12406b887b4e0676a2d0c2030, 0xdca80b87d080c30ca5c089922a0787470139882014fa9a86a7b145716cd6687b4049649353b47000c38619545a1c99220a988e00005c380c3618523297022133245432078528b43, 0xb2594ff671c5a6d76a03000f9a10194566ec2808c1c17b6beda58e0f07df9209081d136f770e0000602e1f43900186e54380909b22b8872dc725b4f9403e737e4c032100acfc3600, 0x93cd00c00c38340a00018170fa10d81830a4652e04426648aaa83207d541756abd60a27f760528b43930c03824662859ed02480c001b030170fa1c8620061213647130fb1ae21cb7, 0x361c30ca11327422615551535519559a95704560a27f59bb02945a19c860d00900007870c32844c9d0a917026150c9500f6a02c113a289fdd814a2d0e4c301a84438e41245078cf, 0x649fed0ec59af6d21405daa4c70b5872d96d7ec84112cb79c998ee979a44eb1679682400c3e2321a10c32844c90304ac6a0b26471365289feceb3765a4296aa2d0ed672b60180003, 0xe07618380000c0c0dd08619422150259354548caaad4ab02015579d564a27fad3b1675b0a1c24d0c0e06c00060686194225b84984c136848000303036c7a1b2596ce51500619422, 0x5eab9faa60a07017261f8000606068613aca5abb0161417c99b41c0e8ba423f0000c360606e8430ca110a8123828e0b06bd5716d4c148602e4c1c1c00006060686194ec598501726, 0x9d564a27fad2d5d95b0a1c24d0c0e0fc000303034309d6508961a115025923f3f8954cda058ba753c04201fa1a8ec40c211758fc0003030374218650885409648fca259c14ef0608, 0x258010e575812400030303430ca11324242a1c1ff42090d8954c0b9d021fa1c0d4f1b43f51a00811c8ea2c7e00018181ba109061942215025926d581353a3faa0caaad4ab0201557, 0x1282f04da9d60c8c0851a71fa1c213ea4d0b09850e85b373d8c2060000c0c0d0c32844c9d084854090d8e0fe2553368173a9e021fa1c930fdf4b12492ce84d3727080120028df640, 0xa4018809c3083c24d53e93e144d6710d56210d2c60e2e34bae20110d8004a39b8305fc6f09002a6a807802e018608a984b8368340003030374218650899212522e0541b1c03c127f, 0xdbf414064e03e934aa5849aa7d27be93e1d2f4a82821345302400b0c3e1ac926821e92c390840003a4d2a961212c1a98120000c0c1c4c52036d4053e8fad57f04883535406c0098, 0x58448143568928e9267a0749abe09000fa6f3443d61122693cee797a8e0000d03048367d345856c1200355fc2520d4d501b0000c0c1b7e82824213eb55fc4109001f4d11e0840003, 0x6481812475a099d8a919051a945a18206024700900005d08b40003028619422030496ea3151a208d50d8945afb54c4920351bcc02400018181a121c411aafe12d4c1e18228b594a9, 0x8db19102a708a800050c32844065ba8c48d57f105f62b180000a031684830ca113240d046abf8140848115c2de1544856c6380768f481d0ac00351bcc054001680c0a18650885412, 0x906194226481a08d57f028113a1503c7391c9d1f219517e5a5d9708e623799cde71bcdf1f219f526891d022000181430ca113240d0404029fcd518048564593b446e7497498221d, 0x34bba2f6f392843898a083400050184430ca10829a8fd2008400051686194221803424113e8921f0db1d92cb67b42b8f312939b562c626920289c791ca3228413442200018b40a30, 0x1406060c32844c9090441b046abf8140820a5d380f934d4c43909869d93d1781800051684430ca110c01a12649f4490f86d8ec965b3da2d2aeb51e6d76d10a709e4d59bbc286d, 0x28204cbf17851ab260586800034b25e18180000c0c08090b57eb4098000a2d05036e211b91302400030141ac33a8a422000300d4a0d000285a20050001005ba82800050300d7208, 0x5f940469c0789ae5710da5930610d52164ae2a2f4167f9bce80e1c26949490b21989981a00035629d170700006050b40a03b95c57e237ec312e620d3b0360b3fcea788d0d8000c03, 0x368a22eb234985b10c219899c24002311317140023e84903bcc42400134c0fc110000c050186994bf4e0783f287e3fa192b4b080db1f9021042000f25a6e200000c1405030205a0d, 0x590b902ea8804042000300c0a210d32830bf284a1f8103b890400f100000a03032fca1280807dfd0c4b18440b21447e408410000142d02818060db95c5f9283bd1045489baf5aa24, 0x3f8115eef5900402006cb389a24000180a03068617e500f065309c07d1a6afd861811c621cb7d9c43110000a030303434ca0c2fca00710888401e0ca601f467ec30c4396710d9853, 0x1d858091e00801649e138100008050145a180d3284222a409ae5715eb5402512ccec0200050141003168181a260c069942111522e5715eb54402421b7d988f4815df53a9ab79fa4a, 0x96945803167265a0480b0011e907081000060280c1a185f94034ca1088840014e07c190c85b7c77250844e834236a4dd2010000c1a05030699421110817e0107b943e0c7f4327661, 0xa8058000a168200a26b9026e20a00018060d5f80480468607c82d56c81058b0310900200040285a05018181a46223f4084cb95c6954ba6d3965141b0591ae1059553604000b41b3b, 0x4ad1d8500bc9e880c07041c5451a0440006068145a08009f48e0a19131524407b943c113402568ec2807c2f20a20c42128a28d19c1659450ce9674c28da01000340627443ba3cfd, 0x5f942a955ab55eb04c223941ea994064347f6abfa60c40d0000c0d59005d817894fcda3177c50c61a00018060516afca0516abf87c5ba3d20321600034102d02930880f192a48e68, 0x8afca04c223941e32548680e0c9b49c76170abf5ea5a0d0000c050183402115f94098447283c64a969868207793cfc1c3b82355fd14470f867260d0005a080300c0a0d1934c0211, 0x8afca0230b06852275788208d57f0f8431c0c83c000d148fa231f198d110f69b95442000300c5a0802834983254d52ab56abd6022165f9101e0e3fc9dd817100000a060680d6401, 0xd0015e010d288e919462263a1a0000c1af50d0f5fa5540bda3a3346464340006c46383313bd998640d0000a08130945eec0b000102d030141a0300d50644caaaa4895607b96af58, 0x12475382c0e000060606b5402ec372fd080b10ac9ec36492513919120b84200018355e652aa71fa442fa8a2274108000a0601805d86e2808d94070acf250f5420655e1a59154c6fd, 0xbbe0ef179bd5eef97dbf5fc34219e01d1aca7e87164222310c849c6619cbab17aa00ef1d85a2c3b1c0d001b224671dd6063899b4440003014060d46bf57e500380438526610c4e3b, 0x21b4c6221dc4e4f3f3751e128f081c194210000c0c0d593557e014e2c08cd967120086d31b3045131dcfce421000382f270b800102d0280c0c0d078282cd55f9404c01761fcdd82, 0x3bbf00e805889c0006018145abf280044eef36bf21607651c01627001b916937409c00030699c0312939b8b0ef7e9b50a427e0880003030345a05593557e5000a71602123361b2ce, 0x3b871f8220000c0c0d028057ed50b94164211219cca4621b3044937a1dd291421176174713b7e4a8f08499941d108000c0501835aabf2800448673290d98537e908ba278947526f4, 0x3f92994ef742b5141d00014a00b41b2a2c108c89c00060680c0a1a4983c1416108905c015fb542e5047c9844fd862410c1d9e4bd947f3b841defc962b50222000345c43210f626de, 0x2144df8770e0001a060183c14160d08402bf6a85c484323089be1c498b9fa8113cbceefc0e8740006018340a0f05058484323089be1a10bf5030c00afdaa170e24c5c50934f2041d, 0xe0000c030683c14bf00859aa1a0b884389c580b03400018341e0a0b06842d5008905c1c8949cdc8677bf49a57213f038000300c1a0f050583421120b8864600afdaa171137c381d, 0xe8000a236505657274307401308d22038000300c1005168297e50131470577c1de2f37abddf2fb7ebf87160230bb295c079e15908af0b8005a0d02944a02c4527046ca5781cad3c, 0xe9470577c1de2f37abddf2fb7ebfa36788f2b02e4e9b651102a9c108000a08032c814266a8945f1b4a2465cf229874000504018060a5f8982f046a8945e1c0e85c000d0ea71602c, 0x113544a2f8dcc1208d93cb86c316f8840006018200a2d052fca02628e0aef83bc16ef30cbd5eef97dbf5fd1b3c9423cac0b31c9de8af49a115c22000180608168141a17052fca026, 0x28e0b06bd5f942ef78bcdeaf77cbedfaff805d16dfa17590880f3c9415816952118d5ed975210d31e110000c03028357eca11a7160466ca74da63898880005040181a17590284c21, 0x280980217590860851c15df07785ede6f57bbe5f6fd7fc02e844249e01d94234e119b29d3b9c8c8f20b8000a0d4795817274db2888154e0900006018b40a080683c14260d0044304, 0x11144b33b108000a0805099ab2e1788800030683c140110c11208d939dd484621b7c42001680c1a170d03c1401289664f3b999dd1a5b5242dfa42108000c03040b40a0d0d03c14bf, 0x40284cd5980bc4800018182e0f0500442248240cef12939616486108000a081680c1a210b8681e0a13004a25999c9cb6bd3bc31b2fc210900006018145a170d03c14bf280842007, 0x28144b33b99a340e5b7e8509aa48590828000283594f44e85085420a000102d0280c1a06330297e50134a048512ccf2660b2daf5949b57c3032294210a12b28f364d2677502c0005, 0x82165f6d22002c000116a411afb9d988a2fe05800240100800100501834020f1302834171082c29046aa411a2517c9c441c8d8c46cdf008000c051680c1a01078682e210599814bf, 0xf90560d56c8b0081a00018020d01afc1614483eda40f2343082d567364c00489a202e000300c020d0902d7efd8203c1c57519008c2067058280000835f6d22003c000d0080c16fd]
private def c_0_1 : List Nat := [0x823566024471325e34088001a12028286411548782200008340a17050c898a92228da40c0b800060d032fc2e1a483f6080e4e2c05885593aa26630b8000c01018357efb6903c8d0c, 0xd905949b6ab38081032981071f888a124937b01000170884400030680650117db481e4622130141a86188c0416704400010685c22a32311098e11223c22000300c1a17940457e0e, 0xa2c10e8f7e902954ba6d38a0cc4c8ed81479d1c00eca0c0005a052896f29930b8001a03221301446708111e8e820100006068040605089108ce16993014bf283ec1e1a0c3f61862, 0x7ec102840072c0588742ac82d15900bd2a636cc21627203c940e00018340c122213014bf02242080e0a2c058b242a1c2eef320583016000202406018345a05221301404484117e0e, 0x380026041181c000200a8c0800068480601168208c4426528154ba6d3808077d83c34fd8602c368d20b3936a29dc01b2c001264040004014060d0300422042213014bf280988c90, 0x4b541000018051c0c0002012038200c0013008101c0900030102d0902410000502e880c0001c0a110802c0013029400a0003810020c010000401690040007088102a0a0001c0aca, 0x200828173f008000e01020780200038040a19010002604050081806040041a120182423380fc490d37590f8b04c0e8040008]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 666115 457376 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 458 54 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 457376 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 449184) = true := by decide
private def ptags_1 : List Nat := [0x5e27101802b38b1801738b0c02b28b, 0x5a671000526710005a471000564710, 0x5aa710005e871000568710005e6710, 0x5a681000526810005a481000564810, 0x5aa810005e881000568810005e6810, 0x526910005a491000564910005e2910, 0x5e891000568910005e6910005a6910, 0x5e2618005e9310005ab210005aa910, 0x5a661800526618005a461800564618, 0x5aa618005e861800568618005e6618, 0x5a6818005a481800564818005e2818, 0x5aa818005e881800568818005e6818, 0x526918005a491800564918005e2918, 0x5e891800568918005e6918005a6918, 0x5e2520005e9318005ab218005aa918, 0x5e6520005a6520005a452000564520, 0x5e2720005aa520005e852000568520, 0x5a672000526720005a472000564720, 0x5aa720005e872000568720005e6720, 0x526920005a492000564920005e2920, 0x5e892000568920005e6920005a6920, 0x5e2628005e9320005ab220005aa920, 0x5a662800526628005a462800564628, 0x5aa628005e862800568628005e6628, 0x526828005a482800564828005e2828, 0x5e882800568828005e6828005a6828, 0x5e2730005e9328005ab228005aa828, 0x5a673000526730005a473000564730, 0x5aa730005e873000568730005e6730, 0x5e9338005ab238005e9330005ab230, 0x5e9348005ab248005e9340005ab240, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xa44620109c46201094462010b946201, 0xbd462010bc862010b4462010ac46201, 0xa9882010a1882010998820109188201, 0xbd482010bc882010b9882010b188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010bc8a2010b44a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd4c2010bc8c2010b44c2010ac4c201, 0xace22010a4a220109ca22010bd8c201, 0xbd483010bc883010a4883010b522201, 0xa1ca301099ca301091ca3010bd88301, 0xbc8a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010bd8a3010bd4a3010b50a301, 0xacce3010a48e30109c8e3010b44e301, 0x9ca23010bd8e3010bd4e3010b50e301, 0x920c4010b5223010ace23010a4a2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd8c4010bc8c4010a48c4010ba0c401, 0xacd04010bc904010a49040109c90401, 0x9a4e5010bd904010bd504010b510401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010bc8e5010a48e50109c8e501, 0xb4525010bd8e5010bd4e5010b50e501, 0xbd525010acd25010bc9250109c92501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a50601092506010b522501, 0x9c506010ba506010b2506010aa50601, 0xbc906010a49060109c906010b450601, 0xbd906010bd506010b5106010acd0601, 0x9c926010b4526010ac5260109c52601, 0xbd526010b5126010acd26010bc92601, 0xace26010a4a260109ca26010bd92601, 0xa25070109a50701092507010b522601, 0xa4507010ba507010b2507010aa50701, 0xbc907010a49070109c907010b450701, 0xbd907010bd507010b5107010acd0701, 0xacd27010bc927010a49270109c92701, 0x9ca27010bd927010bd527010b512701, 0x9c528010b5227010ace27010a4a2701, 0xa49280109c928010ac528010a452801, 0x9ca28010b5128010acd28010bc92801, 0x9ca29010b5228010ace28010a4a2801, 0x40b5229010ace29010a4a2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xf4000000e4000000cc000000b4, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x5fc000005ec000005e4000005d4, 0x7ac000007940000078400000774, 0x9940000089c00000894000007bc, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xaec00000adc00000ac400000abc, 0xbec00000bd400000bc400000bb4, 0xc2c00000c1c00000c1400000c04, 0xd0c00000cfc00000ce400000cd4, 0xe0c00000df400000de400000dd4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e6c, 0xf4c00000f3400000f1c00000f04, 0xfac00000f9c00000f7c00000f64, 0xfbc]
private def c_1_0 : List Nat := [0x782a100a456aa000f0540e0a86c7028120c862575400011541500552ab61b46142b45bcb70d8044b0100154aada30a15a2de6c25830b36f2001e111b945005528a15189350615, 0x1156aa0c8623b9a0003c2116bc802a81e0ad56c36886874371daa802a8140945ad0000202158aa0f58401558606c311caa800240f8ad54001e0a8280f540e86eab2b0903e2b54, 0x3bcd2d19bce03cf4ac8b84b3a003eb25de484c94878dcce0000808032ab36000207c26ac8b84ad000022b556069a00009343e9f4000456554001e0ad52aa0cbce6ad12a0e86e3b54, 0x8401f3e8c522344da0000115aab0f67c0004a351f3c003e812af56cee723111309e9b8b7778a46c2f62b1d8c3ace0033961ce00008ad03ab0240a8bda0f59cce000fa04abd5a4323, 0x21f6af56ba6725fa0b0ab7434aa4d233d7523c3344dc8798738003e8c49a1c41e880004b0ab40e9223921aa47000114d08831d742003e813392fabd5a312330adc539ea452694a3, 0xd26791c8ba409292a6a569000043ed5ead74baddaef78d00c49ba241bc2d1a400010fb57ab612e921919de699b3829a9583a4d233d75c1607403126e89070cb468c00dc879874000, 0xd2800088c62828748dce000fa04abd5b3922901de3111871856e295e2f46a2d85c4400043ed5ead9cd19bf48ad52586951888d24c3485be78539c001f409a337d5eac07562a8141e, 0x77925324828c74a2003e9e0e29654910e123d3800fa04abd5b3d48a4d2b4c7890c8f37a1531c34c003e812af56cf522934a91481787791af7383bd282f3ea4529cb4c003ea25063c, 0x22b4f009d39441fa14494400043ed1d0689220f2af5644800087da32588957ba4429556a4d233d7514935e74700010fa6c105290946a3d2691460001013a756945de1828800f0c9, 0x30a6f50000224958ada3334270c0e06e09477794195a714a2c76b442178c2e8a3002592e979e74e003e8105a8b42cd4533697c40cb3c4f4ea714700010a3a74928c929641d191200, 0x2ab61ada0943039a8389c208957d17890b43f88f5000022b51278562a80b0d09430380d6d2489248a32092ad76a9bb5050773220428302c1d23dd4ae350000b93c6682d48000866, 0xd5254264823431a21b06c3754003e81154acba55ead4aa4d233d75c260f0581b4daad76cb6dbadf70b881644ad3c22647a80dc3027aa4912490d7d4000e2707e6a80004449e154ac, 0xdb69d00530c4d3c9b1f9adaade31eb80104d66b000ca2f2d04cb0d66b41ade8681758002c8f59fad003d9a4752b343580090c8c0a4886a541a6e7b6ac0004cd94554ac449de6870, 0x26bce00001488062f344800fa04abd5a23a69acda6f2191cd0ef22cd94512aad46a925ab2492026d72880008ad28ab0f10c0da24389224d19dfa7286acd8cdd66bb5600022b5590c, 0x152e15e3e5d8a1f46417218040002694179f561e15a1985845b0ab0bca5e65d3b399264b2535d02d6150095ee81f0e5760200010fa77872b73eac0caac2f0036a52044a2aa4dae73, 0x143e4c82c4294400043c02d5b9f56068210b15000087dabd5ae911d34d6eb769b5de6f78289e245203bc3913a505ab5579f0bab032d885846000226b5d9a5d3b24c949440b58daee, 0x94b981a2b86abc723d5abe400d6580c1dc003e812af56d35d2eb359b4deed77bc2274a0226b34b02a90c8e68770fe8a44ac55366199b38849250d6b1202c824a9b9dc2b5c2bc7ab5, 0xb980c007d0255eada69acda6e5179962e975bb5def089d280a43239a1dc3f22562ab3671491249082773e5d3008686c2cd9864a5cc0301800d2305ac0000f90b0cdb4b8578f5f200, 0x2840800040f0295700002e2e6f900482427828800fa04ba69aeb57ab5daef789acda6f69b55aed96db75bee089d2808a2f32c00cf00b39c8a40ad55a4c1d7225929a6ee58aec7cb8, 0x8012d589307040e47385a50324582b20b44b001f40957ab5d34d75bb5def00330cd66d37b4daad76cb6dbadf7044e940477919e0170055ab2e40e0842c32f91f345905a829cd2703, 0xcba4d4ba180e976454a350e42849c0ca04b0034590af2b969270539aec007d0255ead74d35d6ed77bc00cc3359b4dd12bb28da6d56bb65b6dd6fb8694ef2305aaee4f93c00a04b1, 0x56280127200010faaa04aacf008919112c71cd3bc1e108b020007d02146af56ba69aeb76bbde006619acda6f69b55aed96db75bee089d2808ef233c02d57727cab6000e25ab0210b, 0x440c092c8371652b04241c52449005848c3d4aac0e049491240004550253e08509c8d47200010faaa04a7ce59f3c285744424c8646776d06e180f649c4e0a93900132971f2e80004, 0xbadda6d779bde113a501944922a91cd344138600c007d02146af56ba69aeb76bbde006619acda6f69b55aed96db75bee089d280897223c024e523565ca69617c84e181b86b681a6a, 0xabd5b09749a1de4407b0e914692a560c9149415233d75c160512c25b8c0c31724000087d01d5ead7490c8e68779158747a1ced2a1910a4e82919ebae885400021f40557ab5d34d35, 0x26d896e5830b3404003e8133f57ab679188da452694a45289892003e8105403abd5b0974b492241615681f48aa51dc69583a4d233d6abadaf0570b6606df6db7120007d020a80602, 0x1000fa04abd58939ea452694021500d58a305692440300010fa03abd5ae935badda6d779bde113a05b934b06166924007d0200c0557ab596e8ad55e7c1cac084b2c9a024dd6c631, 0x3a8920c71000998ac71d1440004528a8913724a344cc5638e896003ecd66c49000113a5e75bb4d448004260e7515000fa022200c007d0255eac2a2400892bd0181c3f225e697383b, 0x5107f4a784927d683c2fa58e200021f4960a53079541f03a7c78924b3d44a107a24801a0308da2f1c0a075e492000103caa2c9c8140c5a66af2ef2db9c3a1b8e9e0005910ad4e400, 0xdbc05f17050323a5100050252f78680707100010047d9b92476c6620e91c4ba293470fe99874a200024dc922a28b18e2231da8f4a1f11800087d9b92454516312d8ac738a983caa, 0xf2993c5c28800084b9b92447082887d548b0f2394c241180008023e88e11372492f4a5162b1c74c6128912ca6a2935fcff0e9440004d288e6e49258ed88c61d238a296139c5e21d, 0x8bc51c46238000087d0f268b484762496c70061b9b0b30cb9146836123c9b1e8d8c8e000148da1ea3000784822599f91f611e8a630cb0a248000453278b8ec751a8e2000212d549b, 0x38424ec9214a3e7f40a0d0a86a37696dd8a41ed11970a0a2d4a200663c89eb500164c43d65a90003e66050c6cb7893a890a51801f6fc0a24800040f269085a769c0d6b7718a4186e, 0x35b716ee21882818fdcd05000043a879541f4d211da3e660402863490a51e7205031b39a0dca828008bc50da92004fcfc7000008096611a12ce499ccee7b3e25c20a21f38879449a, 0x2e2d818517806c311c2d800082325e7c281e042a8240f8a9440004d0a98e33724a3848c4630e846001185342710a0000404288aacc234259c93399dcf67c4b0f2893459761c0285b, 0x41a5944733b09e10782cafcda516d4303644001f4040425e7c284411879541f41a59448a2dc20547313ad0f05f4f8a8007d0101096230f22b3e14222a83e834b0204a76632ce123a, 0x8106c06000084bcf850461e55020881d06145e01b0c47010000212c461e510a893374d112125acf85010aa6d8643b0b8e5e4141d001f404042588c3c2a24cdd359f0a111541f, 0xcf080462a5038c886a2192d3edf289169b4ea7d4074c117b5da60e2d8000408a614400020452c96003ed2488003ed205400041604600022344000022103c00040803a00018312c14, 0xc5a34007d1e210007dc51e000733c210e6003e80ab08400012b27800012ac730000b1272001f710710000b0e440007b3c44150a80008ad1c00004c31b00154aa87c28984b20c3a1e, 0x227534006e43cd092001f49a4d00552aa1f0a1b0e14d2892c5444389c8e678d2a111a1d14a81c68f541a8f69f6f818daf8368000c0e87018018c47a3c013098e1554ab0c23c0004, 0x9703c212f53002a9550f852f32e2dc3147a5d00e182a40e8c52c6d3680040c51d29001550f8503c7338227449061c7c72a300021128900552aa1f0a16cda4dd024934eb769a8b600, 0xa2ec1f0b0c861e4d93a249284d2620dae8917b1d48bc001deab0c0c464f6f23a25098536aaec0154aa87ce073d29dc294d2892c541d14aa12d143a211f8a06f838b2a755002a955, 0x66394b8bc001b6a9550fd84eeaa5d83e16190c3c9b27433aa1409a11aec00103cc495400aa5543e1436d84eea6552f0210b890601cd986469244d4c25c9c6d001b54caab0d52aa1f, 0x5d802a9550c8623a6d00552aa1f0a1b577795e1e6585b860614727d2e80f6386db04d2304396c0154aade43e148745a301977af168d9178dd20bc001ee60928c134d0985038caa6a, 0x9385c786933b84fc00aa556f25b0fc334e18994a8f31393aec2e3c34ad86033409f88a58001f4089db2d910eac5587d40611e334b16251296c621450f000146dc7cd24d502692c23, 0x89a293a62789d0b2f25a85d22910037dbc6b4e801409a3321046cd45000b754aa87c297936ca8b1168c1f9682f17240b000339a1407e001b4b6583f1600154aade43f32951e5772c, 0x33a81c06b2c002a9552d962c2773f041550b89299e2190c038e8d91e40cbc3c00160b754aa87c28910c861e4d9864cce8924a3c49a4c3f35cfc002c1dec25baa5543e1485b62320f, 0x5a050d26a8b461d62fd2a2800a04d21046963f002aa1f8e42db00f45430b6b41ba41803b36800286b6e2dc705b65179501d63a90b6002a105305b000f2a9550f860dad9865841f15, 0xf850785836d86f28a8ba99210d5e1f83c2a3092dc651355369c9fa783aa127192440020480a520003f05114678b1e4d3276dad8f6308f4c8409018a2800b46ca290eda1ba2800e1, 0xaa860320f084ad2000aa87cfc145be950673381361e580c1b4d0f02f17d508a003adda6a3680216d8331600154aa87c283c2c1b6c3794545e1aa64824453a561a8c731d1e002a955, 0x816e607b194ad8a371b801206c3f0748990541c4e47846a3cf6f295980505b1bae4b6000263d2000aa5543218998600154aa8f00e8a0f851b90f2c064309099e9d13a00f1600154, 0x87935309611a447a4569a5c1c3d00552aa1f4c0f00e7e0a449be0e1ea5c7a008735c989100552aa3c03a283e581b93462962d8e04ef01b80148c72d802a9551e01d141f0c42db132, 0xaa87c7807450dc401d4b1f8285849114da3d00552aa3c03a283e7e0a0dc1f0b0c8607a1d18aa12d05491808aed1b800047da29140154aa8f00e3707c2c30194507c281e2d8b85f17, 0x11561800552aa1f1e01d143740880921d4b0f4b04d48a40309dc842e65305003c207b2728a573f1c1515c070000a7ca20000a7aa000022749d00022709100078e631381600154, 0xd38a69a2a2892d46000608db88c0067eaa7c1e150707b0ee419a2945000088c3d8034a3d5b83012cd85844a80011b342261d38f40003420f16e3c000e0a8801e0000e1899cc42e37, 0x1a2010c506489162b5033771c0157a28007d00804019968ae07cb50001c305c649407ed507665ecb82d2b80004cbaac00023ee555400046514c000464d4a00011f724a4002599a11, 0x5780400454625b3f5566844d061436425c201728c0037381cd206c03e7eaa1845115189666a8c7a112a3734e1904d360ae92892c5444c89c54872529e14c8d5523f1b9655e615cb3, 0x599700f9faac2c32185c2f8b4067b0180007cfd54e07322a312ccd08b70130b0cba60a37481b03050649716634121ed0cb1226432271521c94a7853235558dcb2af30b5033771c01, 0x179ef202900800e07322a312c07cfd559a116e026161982ba4030173168020003e7eaa7039915189666845b80985865d3051b805003459971923f58818742240a1d9e4e304100200, 0x3edf07800031f6fa37000200c0600012fd80bf8180007cfd552070398dc023c3e01b4a3f668461724049856e010003046b71f800707b0ee419a2903001147039a400e45463354601, 0x5b951389a451add46a6d85e4e0e3145a546f1ca4de0812994c00044e2700007cfd550611858256e011b950c23c4528e5c86520b8405400022f6a400012f4a300044d10b5b8251400, 0x1745dac4a6c904fc1a40d84990b6b840940003e7eaa188c474200e0bc9d0200009340f9faaa0c3453668307eb74e268d65f6c24ec24161c61dc540020c0f9faa860230b77d8412c3, 0xd01f3f556e15103a7978402000d00a43c81001a05e862a0021ef306128000103e7eaa4d2a0c4f638250bde10c13a58341185bbcde1a001500e01189ec719f10136aacd0609d26f0, 0x1b840001a080300f9faa850a8198284406010c69c521e3d880543d1d92dd2c428d3a9f51a922a02cf1954dd06a2a000ea5a82398648a000680f9faa84616096e1534fa014878a800, 0x822e09d3f44801cd012d16800029e008001a250040f9f0c2713473340bdd2543519ebc6800022ba6700008fb5c2a000115b178000207cfd542014089505e7b43225472e5219c789a, 0x1712e5c5130d39d34f2d5406504741807c000d0300f9faa9282003298660a914e8094061513a4b48943ba064af5c1387c94588a004000d0300f9faa9282003298660ae92d180d494, 0x959d468944010404000d1280f9faa850223ed38302003298660a010c0f404e924968402a259469d4fa80ca08e830008001a0601f3f552504006530cc14281100860d002249ec402a, 0x9a36167600490484944c120b211783dca0626a02400070c201a434074ac12000d128200103e7eaa180183028092984433051f009389a398bca867af57cd4db74cd0d712b02cc1ccf, 0x1e8f022a3972494886100b802000d12820025b81f3f550c2713492048642e532124cbe5e5441128112ac9daa0e048000e180d12820025ba70d6ea009cc5e5433d7d259f4d5563f61, 0x44278597d45df2f61000010fa854d8b2fa8ebe5ec200000824da6a35ba81c000227812000112924133691518960380002020100008ad010000f9faa804344a080096e091be948ba0, 0x1605c00044706400020e07c2e181b0b616ef0c85c00f0861bc32000222c3000188a64a170000404dc038388a8cd025947a797cb43e79aa8464d250d81c00080304022003e8102065, 0x628ac640000adc0e174b265421d219a832986fa7c342762318741a000d84a2d7789c00058b834d2d38c1183400010043e1caa855e10c0505d9b170e89cec0d0c8618b281b0cddf2b, 0x5b81c344d19534a24b15075426a6fa7c78a9303ed500d34be2306e1e000020213aa4c03797aa24a690dc98780014d345451258dc00010e89c32c4630e84e0000a425f2d92e407019, 0x2b9fc7a0001039082366a58263c0001c340e19068000200a1046cd4b1843e1c51e9e5e11928c8000203adc344d360ca9a51258a88871391e11a8f1e07eaa150b4c86c523f8680001, 0x17080000197534a24b1507552fb301040001010f4343c509a93edf090162e3e00008021a1e2dc0e1f0e04ed1550a8280a126cc69be16353c510e32f164e9034a8cc984f5fb599c3b, 0x8d3bc2c64738800002aa9f83e1a000040e1a1e2dc7aa1101352c991390c7c9803800041a1e2dd202e1b9ea5d9009080400001004343c1ea856e3eaa83c82200eaa5506017000405b, 0x11930ac1950c612ed31598c0ab2118000412974981e1b0acc42c0f00008024a2c01c3412268c59a1911b89ac2050a6498568c25da62b31815642000008340a0f8702a186c8146c25, 0x6688000022501c3412101b01f4d2892c541d221c4e478468b99a8f0f8542d321b148fe0f00005f64a2c45c0e1a11a1142a93a9d1f0a78c014c6df17000024a2c45c0e1a66b59321d, 0x19388150c3e06e6412000080e1a0903cf4139708102271ba589a0f00008020f099e80eb7d2a0c12ec20324b85d54880000203868244a8b8281eb710078e6ec381af44d9078007e84, 0x11865c4a105430f838628e98c25778b230778a37c1aba09000240f1005c4e961000004120781db881d39985aec42a303e96100001e0709129b84540bb34e6609000040f03868b04d, 0x8082e1f0a8496e0f03868641c04bb1e10c331ac14eb613682d280698e2b2b378e48ec30e800041f0a83c0e1a25072180a6d45c2c0d9405c00020083c0e1a0908094cd2c05c3a32, 0x3344dd88506986fb2697deaf82cbda382c00010043a170f8541e070d478361698ca01a20d028f4f2f0884400020083c0e1a0dc31e012612dc12ec331ae2aeb3798c8f2b618e44000, 0x92dc15a541824e6ec381009a4a33324b85d5481c0002008496e0f038683e150b874220a02c302d130de9c1ba0953b0d6b41a1ff5c50050000c080b058007d022b5590c0db69d005, 0x564b65f7a06c982010000502a020d858000faa854001305c30280003828040b0580024020504c26000600d9a120001c06030001c180c0003c2a1100028041f078000e14050000207, 0x485000150884c160c00840060589824e67017950cf5eaf98ec11657b3c2821262c0120041254441400058040c8204000140500838020004402130785b4e06030000c08080180004, 0x8205e2605869a510e9182c35ae65c0cc0800820342f0d0285c0017301a9a105732e087a95833c421700221d22b592bcb3ad80ac09e284a85c000609038c20e000082c12033a1b461, 0x303a40a0001830041608854161300840280e020161a0d89c5812464125450040000c181057b3c4209000480416098041603080265f16309d1d0fa4a97898b4580980a00022b6181b, 0x3048c206000143c110003416b40700012041d83400050786012000301024290280006100600404140701161ad5c3980a43443a4660400030060108008280e022c35ae65c2092a33, 0xa381c0002018386605000340ac501800060c0141404000300c26fa03000120e0189006000202816030083c0e10018001146080000a010c838000e03040bc06000182c02740180011, 0x600838062b008000a010149c0200010241c350100008130903c020b038040008]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 746529 449184 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 411 58 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 449184 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 1150880) = true := by decide
private def ptags_2 : List Nat := [0x5a471000564710005a27101c02718b, 0x5687100056671000526710005e4710, 0x5e4810005a481000564810005ec710, 0x5ec810005688100056681000526810, 0x526910005e4910005a491000564910, 0x5ed210005ec9100056891000566910, 0x564618005e2618005a261800569310, 0x56661800526618005e4618005a4618, 0x5e2818005a2818005ec61800568618, 0x526818005e4818005a481800564818, 0x5a2918005ec8180056881800566818, 0x5e4918005a491800564918005e2918, 0x5ed118005ec9180056691800526918, 0x5e2520005a252000569318005ed218, 0x5a2720005e4520005a452000564520, 0x5667200052672000564720005e2720, 0x564920005e2920005a292000568720, 0x56892000526920005e4920005a4920, 0x564628005e2628005a2628005ed120, 0x56862800526628005e4628005a4628, 0x564828005e2828005a2828005ec628, 0x56682800526828005e4828005a4828, 0x569328005ed228005ed12800568828, 0x5e4730005a4730005e2730005a2730, 0x5ec730005687300056673000526730, 0x5ed13800569330005ed230005ed130, 0x5ed240005ed14000569338005ed238, 0x569348005ed248005ed14800569340, 0xb1062010a9062010910620108906201, 0xb9462010b146201089462010b906201, 0xac462010a44620109c4620109446201, 0xb5462010bd062010bcc62010b4c6201, 0xb9882010b1882010a98820109188201, 0xa44a2010944a2010bd082010b508201, 0xbd0a2010bcca2010b4ca2010ac4a201, 0x9c4c2010944c2010bd4a2010b54a201, 0xbd4c2010b54c2010ac4c2010a44c201, 0xbd083010b5083010a4a220109ca2201, 0xb1ca3010a9ca301091ca3010b548301, 0xb54a3010bd0a3010b50a3010b9ca301, 0xbcce3010ac4e3010944e3010bd4a301, 0x9ca23010bd4e3010b54e3010b50e301, 0xb20c4010aa0c4010920c4010a4a2301, 0xb5104010bcd04010b4d04010ba0c401, 0x924e5010bd504010b5504010bd10401, 0xbcce5010ba4e5010b24e5010aa4e501, 0xac52501094525010bd4e5010bd0e501, 0xbd125010b5125010bcd25010b4d2501, 0xa4a250109ca25010bd525010b552501, 0xb2506010aa506010925060108a50601, 0xa4906010ac50601094506010ba50601, 0xac526010bd506010bd106010bcd0601, 0xa4a260109ca26010bd526010b552601, 0xb2507010aa5070109a5070109250701, 0x9c907010ac50701094507010ba50701, 0xb5107010bcd07010b4d07010a490701, 0xac527010bd507010b5507010bd10701, 0x9ca27010bd527010b5527010a492701, 0x9c928010ac52801094528010a4a2701, 0xbd528010b5528010bd128010bcd2801, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x554000001d4000001cc000001c4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x8ac0000089400000774000005fc, 0x904000008f4000008dc000008bc, 0x9940000092c0000091c00000914, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xc0400000bec00000bd400000bcc, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfa400000f9c]
private def c_2_0 : List Nat := [0x641aca4ad5b12c129d0480259369b9bab62d7a90ceb168ace2733a7b3ddf0650d1295a9c298253b5c003d5ecf79645a2af8adb20344a3bd6c012c7ac5a2b369bce2733a2908cef5b, 0x8b4b25b368acde70f8974e65f3a984c665339a026b75cae9a66ae874a552c06048016c9c16574004a1b949595c002ddb253ad80258f58b4566d379c4e674f67bbe0866e169d6b75c, 0x71b3cc658002751cba0b98d828238110607298801e6f4381c000954b06660001c12d5b2f003d69351a7d2a9752a653a9b2e00025eaf67bbe1f2fb7ed6c862d56a74972d003d5ecf7, 0xdab40c1805812a044231bd545826251a211010011cc10896000b44d0c088004ea552d302c019c2b906b357059472e82e6260a08e044181c80c0071b3cc4b80037d700d673866258, 0x4bd62b178c1a0785d8ca0d586b11b64862d569d53a1843cc0b64e44a047282599cca80666140429e03000b22a4f0180009343d478f67bbe1f25d7da0d58fd011aca55b96cba5e9d, 0x3588db2740c01016d52c46e391e8fa3972b808b4174008a27924b85c80098d36a19d70008a30d88892e278011444af0228e003d4862d3a960012243a3d2a960ca25244c230000514, 0x2333524f5048f174ac3410cdc2d2c27430136703014ad33145a6d45ebbd7a008a2f49ebf440597a00452f42abd00319aa5f67001252e6854022cd000080c468a025eb158bc60d03c, 0x28801c2c362171c2001d959544e26349c200049a17ad95b80a28062333524f51e2e95818061d19c2c08b49ceef2880d820f44171140e5fa28000303b717e0007821ba0f0000a2806, 0x8cd0e96467d531f94d7f539ff4f7cd420613273ec141167af098cf00225284c7d8020101813e40009342f5b224451d56e028a0188ccd493d478ba563498ee13314414c6608485874, 0x288459c5667b1186f928800060a362b1c45f2eb4da84f7c80092388a4562c3d67b0d88b44d21cb8890504578436c9b1de2f091d19e001c4522b168bc607a767b3dc76566c90e8949, 0x522fc0656051b1689a778042474008007a4373be800686cadc22ce2b31168c37cbe4011444ae5720069b50cebd002e188c32e22800f5048f174ac010188d14342497ab76c8911475, 0x90b0e8010000812f51e0188cba562e5f251452f0d0e701b6448b75ec51689a0e9d030123abbc02cf079f9207f4887c02000083802007a90c71148ac587ad924be9c2890c81d2cd6, 0x89d686007000e07ab703000051403118a28a00cb91d500080002f5048f174ac031457a660111886585684c18ce008000c515e80914b97a82478ba56118d0b76cbe578012695982ce, 0x389d80f2362c9087250349a4f2894caa56510536c06e9741a8fe003e2483851004ecec711c4160d07844240c3d8510d3b0ca8c422553aa556ad57ac5640e794aa5860f37a0500e00, 0x21d1948061ec556ed98bc62351c8ec7cb63b2b2a9e2f2271b578d562a2498e14a0b8308049868fe0008b858ec10e0bd40c5002e8581a5b20c08bc00270ee045d0022d478aa90013b, 0x5620e87440c010163b3aa103680001fd344324cee78da6a8187a765bb667a5b1daa89c803a06024fb08b85823b00138b676160695883083ec22e160a00013ba1cf0fef59ed109345, 0x43a552d305e224a8556c10964ac1c935020200025ea3c3400a28019e50e7b442eab100874aa5a60895e1b0a8d9218b55ab34e938728100801e2f206af000f5048f0051400cf27a5d, 0x8b96e311f8d47638a4001d0ee3a5e000033ba1d12bb3c9ebd41342a0cfa7f408ac5e311a8e474051f2db60846e162b16e74328f4308440000133ba14f27b417ad0e893e9fd00035d, 0x8f96cb0785b86c7a8462800033ba1d12bb3c9ebd41342a0cfa7f408ac5e311a8e474051f40154b7200d13555215e06148785200277439e3d4693da22e8362da2a128ca4030f62ab7, 0xa04562f188d4723a028f96d0055523143083210e954cf1684d3ad50280800185b815aacf2622584116780126d108b3c00019dd0e895d9e4f5ea09a15067d3fa04562f188d4723a02, 0x190a5d87d000541cec67800b8d509845b2b5781781e9127a401cbf62801ea01ae86106378a108b63a5533c5a134eb540aa4003d4842c3a200000104bd6773ca1d0a7b3ea25067f5d, 0x3a574faa41d135543a00009ea6b2908d88c33a1255a653334da84f520003001ae80812f5419246e428a320d62356a913cc4619718a053eb658c133e800306001b65cce34d84d9e7d, 0x5690dac000486cbc9d6280004f57b3ddf15c5200004f58a48ab87d00006ba020c201b06b290e8aa9e6230c145c3e8e8007d08ad00a03719f400b57800c26b43e800300200a01b023, 0x3d5ecf77c008a72f28002912e04bd62b178c4648ccda82291c3a0000802f5ae8e8fb305222572872db15ac6b1236084ac26a047282591cca8504f8a842cc15000a0596614000c9, 0x7b3dc5548970e9f0a45b270681a11ab0925062a755a170a114de2f390600a0c4d2a89893690442800a4541e6f44aa58281400521422e6105cde8da84c02e00380b88a720c0451a2e, 0x3c3d474021235836b923024b0b71ec500211613c1140a0d345cc660183da6d44413cb28b1183846003aa18482d76bb95e47118002e3a4004834000a00548504e1e068170000802f5, 0x5b891ac1b232e4462a053c05c556c1095866238b5808c0b06c00140b8e8b0023c091ead60d91972b7118a814f045af82a470031186b4169805c0069b509e2d00319aa60150002e14, 0x649d0481827bb02a323f0b0000e149f89e0056388be47003c5e457230002e3a8a025eb158bc60035d0d96d0f1f11850b0d66c8b85c0004bd6351d8e08c00140b8e8b001ae809ea78, 0x2da1d3cc461c7c462d1604434e66c00cd69a6b3643c3d3a8040017008eaba1b2da7a2887013d56803171adb0e221028582c002b007143b30d885c232d536115db188e5f33360dc2c, 0x920ce865330bda6d4542a43e1a0002428178402400090a05e0e090000404710b80002023b0500001010260c0900004050504800030401001ea090080828178a4547517ae962301b, 0xa4c1ac1a290b058000105c02d6982d8580434ae806d92184cea35112a152831b0f1462c0005012014d06eb6683242446d151af4382c003a1d26a118002e4309910ea1b0005c0242, 0x17210303a2320ce84a17ad836000a05c6e425b11800171e175063a00050bc4b5b8b800140100646bd924aa4b289349c5a00014c0582d053c5e46d1600005307835c3603168002e02, 0x22010be830d8002e143a9e07054000248f0b8694000145b270de2fadb253460278001309854308e00014c1d60a78bc8da2c000082e14980b0d66c78bc8dad76380c469a1d86e562d, 0x500217631aca4d6151983cd9542a4dc365b28c083c4194000020a00436b4980b1e6f4292e86aa8548c49e0078bc8da440000828179806c586b294388ed05e93ca03c343642654, 0x32425a2b82c00028172a3653a131c3195a4e2780004170a4c036b401b5c14c6221ac9e5402b654e9d1c4bd5a662b871a0d13706c0001542a46c570000a601b5a00dae0a2213ca04f, 0xa13e6003118f4d0540c06cd652569dd6c5e2cb5414266395d70bd50938b20009869a0b85eb089c590000828540dcc1aeb505110d65227815aa136496034e42f2e1a04f000256c68, 0x161b088f17931c512b178b56c3a1680004170a13e60031195030681e9645846419d0b6ad36111aaf17931c512b178b56c4a2c80002a8548a05000014c0ca66652f414cb2d8000417, 0x28439a0472c800042d0dcc0140b36155e0d7639dc66035b304463a5c13c00020b85037302a13c06594e8e05ad5060295b2f639397a2d0000829302a060b29d2d1dc9e031184eb6d9, 0x31a41ba195f9ec5021180d584a02d08400170a0058e4435948b8d06b06982d12c19ab6d36a0c150a90f96000090bc248f0e87b5a222e898c0b8000113c5a1b983558c036bad4884c, 0x78bc85030170d458b5018ed84842d060ee3b001acb8210000404149806c5a4f2c96170b5018852219041e920dd10189b828180d584a02d080000200852601b1693cb2585c2d40667, 0xa06042202d2b16e4a02ae17a9a0e8b40002009dce82010800e2761b880000204cc0362d27964b02084885e4f1140c06a2e1d9fd084c0c2a9781b0000812170a08212591693e6021, 0xc030422d1db54b0594d288983c552d88a2d0005c122f6c320781d84af4b20004b5442ac278bc3ad85ec2474580044d344c5c2a88e39591121d0f8893c00029800c0ae71d8000202, 0x3a01174f13589158d8820fc9412633b03c4c1b070f4920ab49a06e0a802087c5300c9800821d8e2a91aae86eae3a25c08de528fc7e0001006609a2b80d464500008021764b483730, 0x56060b2211200012018488d7aa30e09000020b824280198349922d2a210920684ae17a451a9fc38045188c2a000a89ce8045d1ac48ac6c410984a09318389201b881c293d0100027, 0x82a1b98068063b6bb9ca80a151a46ad81084834000105012150dcc048c705111ab5b16c25a01a6c344c81a00008293063828895b0d8b8d0d06c0685a00120b970bd5a078cc54, 0x6a84cde546c320784f12210ba43680900022332655439120002a1b63bbd706e238b21c1a0000803300a868ae24512685cb8638b414d50a80004019800daee7518285460170b57a24, 0x1f80002c667074983f0000a60151204dae1a01ad03400098c0a8130000802150dcc150a92b89006a31d9bcdcf37a0c448006c320be5d69b503e3b0000802172b854373051268340a, 0x1ba806654508309cad120009a1d5009000c27815834000106e60151204c340a6ab187ec82fb602a00010502f3001b5c144412054366f37319c90e23b40383f560dc789c199514e05, 0x641101f5c26a45a61f0d80004240a86e600a77868de2c0000803300aad4061b5a35414ef0d1b848f37a2a152311200004170a06e60155a80daa0a77b1d686e164388ebd0e0915849, 0x5a80d342c0d9bd840e7814de2f21403800020b85260155a80c46240d9bc0cc24d0b0885356cbc5a0e0700005300183d2267482fc1c0e000042e14014c02ab501a6858a95406ddec1, 0x805400020082428172d0e05e214e0482709171765e3c422b02012001e51e954b064f8920e04c0002009f0ae9228af41e000105260151203826c22d3045e121083800020a0926015, 0x1e9795a1b000242e01010501f093e15c5c0664a1024b7340545e214e040404a560480001010516cd81012820830a8000202079f0ae120a84800090b850b4b61c4245c3a2ecbd08c8, 0x1a0d6087c542a46c2c0005c02472181e1c0700004040e0903c8e7c2bc39d4eb128900001010241f093e15c246f181503615100e824000485e12150817478ac1000012140bc265e9d, 0x38000202070481e7c2b854401b569943cc86302c4a816bacc7c2c5a304aa15000e47cb41600002020a8481e7c2b880a8271631840000f071282c000241f09108e858540d8542a00, 0x63338941d4e05400835604020000701ce012000080e12980441c000100412140b838f85707c242424038b80cd264a102a1c213184a6c0635d64811f0b1681a03800480e0781cdc15, 0x80001202849b018ac592552c5d710701ae058104380057378801c000380401238702a443cc4e1f110a800280200929aace0aa70f2570d015c4a7158700002009e4ae033e0680014, 0x28844c35710910a980c87cf41900008020a0e2cca8351082dc403122192e193d07c4e0003838904172890000c13950380064a101815000240401848b9928408054181c981e4f825, 0x10d6c3af1790a0200007319aa8356060a8840f141e2f21409c00010104c32835602c32000080826150c9983e190000552a869b503e1f0000802130782838c96cacccc6469b504e18, 0x9802892036db5c227021adcd205711e0d65205b2574831104400020b8241c010a01a120f098e16ed51500c0ac951950ae353f81008000a03802020804c1e196ab180627332103005, 0x1e42426106aba1d2193332016261084000172101020000102403090784caea25180c0c00008502e020484070068484c1e0408a89d0e90e32432660f20ca81802001a6d430864012c, 0x3701000040b8488610000482e09010041c14021248c3c8484c1e0608055aa0334d6db6440200002020905c12140211879090784c200334d6db2db0e11020000905c1201010380846, 0x3824106709c1800080081c01022115a209806018216a80c0a11542a4ae06538ec5605000382004010502417568826084063540a036306042350ea7506532311078db088000812, 0x30002e050303034111e0e9061f33048000e0235568b66c15422000080808140284820573e1e418b66c118a45b4189c160c0000404170295cf8063c8f0d00c0538cd8ac2e9983e0c, 0x7187966811f091620d57b7c80090001404010305c206533190260f5e87014ab7180c46241e0210c850c02000070705810e50400004010705c0a790303034d5088f0240b56174cc1f, 0x2a27496130786006831e01db6e33580400140301404010383854c60f27496136a83c06a7679e864297601c0004043201208000400a0604804046c1308416954b4c0267c849783625, 0x3010053a0100004285a0080002045b00400020701454020000c0a060f00c000207318060001024040000811b002000380c040285004010b821aac6153383cc8]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 746529 1150880 autsM_0 autsA_1 autsB_2 specs_2 [] 9 9 511 63 286 43 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1150880 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_1 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1285792) = true := by decide
private def ptags_3 : List Nat := [0x526710005e4710005a471000564710, 0x56481000568710005e6710005a6710, 0x5a681000526810005e4810005a4810, 0x564910005e291000568810005e6810, 0x5a691000526910005e4910005a4910, 0x5ed210005ed11000568910005e6910, 0x564618005e2618005a2618005ed310, 0x5a661800526618005e4618005a4618, 0x5e2818005a281800568618005e6618, 0x526818005e4818005a481800564818, 0x5a291800568818005e6818005a6818, 0x5e4918005a491800564918005e2918, 0x5ed11800568918005e6918005a6918, 0x5e2520005a2520005ed318005ed218, 0x526520005e4520005a452000564520, 0x5e2720005a2720005e6520005a6520, 0x5a6720005e4720005a472000564720, 0x564920005e2920005a2920005e6720, 0x5e6920005a6920005e4920005a4920, 0x564628005e2628005a2628005ed120, 0x5a662800526628005e4628005a4628, 0x5a4828005e2828005a2828005e6628, 0x5ed128005e6828005a6828005e4828, 0x5e2730005a2730005ed328005ed228, 0x526730005e4730005a473000564730, 0x5ed13000568730005e6730005a6730, 0x5ed238005ed138005ed330005ed230, 0x5ed340005ed240005ed140005ed338, 0x8906201005ed348005ed248005ed148, 0xb9062010b1062010990620109106201, 0xb9462010b1462010914620108946201, 0x91882010ac4620109c4620109446201, 0xa44a2010944a2010b9882010b188201, 0x9c4c2010944c2010b54a2010ac4a201, 0x9ca22010b54c2010ac4c2010a44c201, 0x91ca30109c883010ace22010a4a2201, 0x944e3010b9ca3010b1ca301099ca301, 0x9c8e3010ac4e3010a44e30109c4e301, 0x920c4010ace23010a4a230109ca2301, 0xb54c4010ba0c4010b20c40109a0c401, 0xb5504010b51040109c904010bd4c401, 0xba4e5010b24e5010924e5010bd50401, 0x9c925010ac525010a4525010bd4e501, 0xbd525010b5525010bd125010b512501, 0x8a506010ace25010a4a250109ca2501, 0xba506010b25060109a5060109250601, 0xb5506010acd06010a45060109450601, 0xa45260109c52601094526010bd50601, 0xb5126010a49260109c926010ac52601, 0x9ca26010bd526010b5526010bd12601, 0x925070108a507010ace26010a4a2601, 0x94507010ba507010b25070109a50701, 0xbd507010b5507010bd1070109c90701, 0xb5527010bd127010b5127010a492701, 0xace27010a4a270109ca27010bd52701, 0xb55280109c928010ac528010a452801, 0xace28010a4a280109ca28010bd52801, 0x40ace29010a4a290109ca2901, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x5ac0000059c0000059400000574, 0x5ec000005e4000005dc000005bc, 0x7940000078400000774000005fc, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x9b4000009a4000009940000089c, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xaec00000adc00000ac400000abc, 0xbec00000bd400000bc400000bb4, 0xc2c00000c1c00000c1400000c04, 0xd1400000cfc00000cec00000cd4, 0xd7c00000d6400000d4400000d2c, 0xdf400000de400000dd400000d84, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf0400000efc00000ef400000e94, 0xf4c00000f3400000f1c00000f0c, 0xf8c00000f8400000f7c00000f64, 0xfa400000f9c]
private def c_3_0 : List Nat := [0x1acda6b001acd8da35800e8ea75000e8e974800e955aa800e952a9000e947ad800e94596802170e743a0007486ba0007491432172c65cb606fa7dbf1fafe80409960074424e874, 0x5385022df868000a0268c34004a26396b04784c2400701c208e0003a0e07000279bce0003a42a170c86c38f21b87980f047679bc0070371b8006e37b88dc000c861186d001d07e6c, 0x3824c3682263cc610e84d25cce53b234264c001d126a8190c08ee587002844c870c9cee5251d61a10471300142479d8950d733951a1387002844c84b9dca75084351c4c00030130d, 0x33d50573b002854973395188d099cc00232b248e400389c8e6e5388019ca72b1c00142a753d970f74542a553aa556ace9753b1dcf17950e892da356e906b2f9b1029e369b99e56, 0x261c0e276302e080820550e892da356e9073a500e974ca6ba5d4ec773c5e4f57ba40da720d2786e4b738410c8b4792c00507c23c003125a3c9600491dc6f09001d06e37001d08040, 0x3fd28014246a31cce509b9800749ecf400749dcec00747ea2c00747e130014265c3dd14ea1d129f2da356e904c381c4e4733b100c08236c24342f25a78ea492580284cb87ba29d4f, 0x7412df4fb2622dff0181ce60b519d41ea53ba9cf2a93daacfaaf3facd01bb5a8450696de12820fe4b000b8207fa5802847d46235cd4a6e84dce2e0b1fdba0046a30fa0b713904a0e, 0x3a5d534760e1dc9f2bcc660f09acb25cec001d25f350042a16dd2f9b1029e369b904b887cd0007423c3c00a7490b20e007d3ee0a003a4d206003a4d5bc003a431ba00a132e9d0f, 0x4113880a82e9796218001d08c46003396e5f7800096dd913fa6d0b45b78990382bb26637274c93c56770009707379ad509316bb00107379bc00ec279a2150b6e9b1029e369b8de6f, 0x393b06e4e4f060012e9acc25456391ec0472001d0472e984be54003a4aa4a003a494de0025860dd34878b53e60499bc9e5d2f2c4300067ae0c1340012de071230b13c773417c3107, 0x498d03cb51a9c56e091b0021277360d400341a8d932340012ce522781b99eb83048c010f18048f122000bcde720011822773780096186ec8a472c85cba493537cc24d27944a64b2b, 0x830020d048200030364d265f2791b9393c812b025c4e31448c004b7cbe8f2fb2622dfd231b1b9e0464f138be921a0756a0a3c1f07036003e4f2fa7d93116fe9192e690f4f93cd060, 0x7dc21329a2622dfcff80c8e0906923c0e2469a27814682fa092438200d12618000606c994d12e10f93cbe9f64c45bf9ff018241a466e04cd06a71878d14e9f3593d272400389c628, 0x3891a689e1397d24360d075368012b4d48415316472933e0181a6d66a1826076a81800740e881901a7cbe9f6797e139fafe2fa9c622f61068002f133396e5f1b00096187cbe8f236, 0x9a01369161ab44a536a295766720b540c000ca083c216413cd0fe4f18018a85b0c86c003487902780b8651817001d09a193c2087e056d00884803a87834000c3b1f28d461f496f0, 0x793d060f001b8973487a7c30062c1e84c1b7cbe8f28c7d8dcac3506131c88b128d936190006096ec7cbe8f27d46235f64c45818dc269a0d52471878683205061ad3e786685c6036, 0x4f1ad242f0ead434001b938ac9e0c80096ee9c4ddbd03764cc6e4e99278ac0f00060960607bc0e2469a278d04e851e5062c2c9dd506d202080c0003060966e2c4d21e9f30064f093, 0x369dc0c00079e5d81841975dc4b9a43c5a9f4998036007138c161a003b80c18079f434e3a503c00ee0306096190d1ba687187a9d3e6b3605c9e935a8c034000cbb80c4b781c48c76, 0x2f2c47e0007a4cf86b36b388c2c3b8d800748c86c00748c068000607c5c32000303e40180001a2c0f00019f30a98bb03206003b80c1825a311a0f3ca0dd85d0d06cdc24781f08c2c, 0x3316a62270000c3f878ede6f54e1d5ee6931105981063abd1e4b0042914852810400180303dd2ea758fe0f21120b0ee6d3c104b23b79a70ea6237b30580007a0cde0253104005d, 0x2713d0e8c469881ad1328116c1509b5c96000303c7e6d3d964d61227b21929c7c080ca912e96cbc534c3355a134700420d92780214844494cbc007a3d8ba00031a4821063abca04f, 0x1fc1c586c16000300674ba9d721120d87f074f0b096b15916c7cc86494c58000303d64b141a78d262532403b223b9b4f03e4e994bc5368b358a134702020e01f0000c0f359649678, 0xa3d22921057b051e47001b092ce24801e675278000d138f90420c15594096003a4446c00160d93c3e5c27e1e2c00018d469640f8006c233386c000306242e9753addaef78bc84836, 0x200ed503b0003c0c3e38b38d6931f91d0412460342abf669948e0003129e6f53abde2647238000c3e5c27c94f37a9d5ef138f91ca259001d1f041851e6412185c30e247a1d128b46, 0x8f56e907325a0c9e494f16448471d8381c00078187c82369dd0e8c46a0c821d06858eaaa1cacd565b24275483c0728c1c0062aa8a65b0014072a11c8022c8c3d21c2641738582c00, 0x75a0d0e4146aa05ae60b01c2c00541c5ac076c2a490505001c00710a2e19ecd5b1985800360e9242400064300607c85d2ea75bb5def1793a0341b8d0b287108dd106d1c96c4a3b46, 0x1684dccc05501c0e00032a12630408300e05668c9229829b28a0615481c00180303c7c8137230182c74ba9d683439491b2111a48b01631b4408666b2d826160003c0c81369f1d2ea, 0x64300607ba5d4eb74484341b8d50e211ba20da392d894768d1ead92e91490b000300f03038dc9f1f48446e9753addaef78bc90e8c46a0c9e4129091021736830f8163581550cd, 0xcb30221a2084160c62805c0006643e042662ea6034000303c7e6e67824c6c864ad4426608a44b4532f3355c134704002d80c8001e06071b9d2ea75ba0d60267c545b14884486c17, 0x9801c0e1370640018078180e16071b93f2111ba5d4eb049b4f02d6785cd6b14916832d1481983cc80b800300f03038dc6d3c01c2c2d678253e3e9088dd2ea75bb5def17905d243f, 0x753ac5a7836848f63f4980d4ccc2c04800180301c2c0e3727c7d2111ba5d4eb0b9dcf646120fd62b22d0f53a532f3258813169e1261201a98260007b3ccc6366a99a213470401019, 0x878589ee62501c0018034841c23373a5d4eb76bbde2f24f81c2c1379bd5ee126785d62b24818d90c92981c00063733cd6921f8f9f0582098d986f082c18c500b8000c1807c8446e9, 0x181e073ca1cfa0e091e0da350ea046e6c539185ee6070000c0f0701cfa873c8d03c35411b424000781cfa791c10126a8878c1cc0e000600ce990ba9d6ed77bc5e40e3701c80cf, 0x4d038401f40919cae760040667f098001e06039e4da35070bc06be5a91814814f8f80600078180e79368d45e710707502465a394ec3101a6d981c1309578030003c0e791c1012612, 0x6a4cd6a7670dcdc814f8f806000303c0e79091e0da3501838b8a7362047c9f2b829c40d441f8400d0003c0c073c9b46a034c8c426885fad88c0d40a7c7c03000181e073c8d53231, 0x3683504401c2a21eb4380081256664351c7e080c9ce02000181e073c80c6835070f96e0d2b435107e108340006078380e79018d06a095cb883c0c4ca20420d0003c0e79091e0066d, 0x54034000f0301cf2031a0d4da0d410e080a887ad0e0025b841329b182f89c1c138957a02000181e40039e470a88780c1d0e19269cabf7387c20c03f8cc20000303c1c073c80c6835, 0x7c2c06000137406000303c0e790700c683536808220d410f8122144051cab6230313c020003c0e79018d06a6d06a087c0e01045327e0a3948c1e4f2d412090003c0471039e47040, 0x5d088100003a64180d0000c1e090300a0a4c45c02047d4d421280c82021741f651844497060020cf914390102b3f8200006643243e0c0000996090001dd2ea0380006067581c0003, 0x6691408a26d90c10000183c040e15388ae6e1a331be32541ad9d090a1b51c8c4100486dc51114200004a7d710f07000060f048080d052622e010210b21941e3ea6a1094821841097, 0x78241c6e4f1dc0a926705020875a9bc0a0003070a2ca639505cac08000060f060dd047b3683000742683000030483c0434040301c6e138a9c457080c1506b67424de6d462350414, 0x102132950287990660633cec275c8140002078181099028790e9564324c8db4da58448a009987c71182dd6a6e12b5018000103c12084a9f936991a0384e0c3b814db0f410140006, 0x6798cd6cc68030e02f04000060204040d676681882212000256e9e230440009671193c1d0604000050780d25092e1b4f80c0003c0c0901a1d6ab9391d8e06b040000e05028000c03, 0x29e01800040261e0c00020e20a0003410080003c0c0504030223e07049267c3582820870400006050303c7c0e1c170f06d051ed0e1d09000106e1333c186b06000060204048dc0e, 0xa000066b05000060a5380c0003081ec20000980c6e030004c2081098001c3e09800240e07000226e090001405018400c0d08b387c6b0724cb857091ed721d08800180f36840000c, 0x30380a524d9f83815652b0aa05000280a9302800080806826440b0003c22100101c240a462342c2905a55a404020001e0c04050040309a302a8d6691008a26d9082c00080342226, 0x580428b500800080100800120d0884028080604c060f014899842028a5bea20a9111cdc00804000707834100c]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 666115 1285792 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 232 48 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1285792 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[1,0,2,5,6,3,4],[1,0,2,5,6,4,3],[1,0,2,6,5,3,4],[1,0,2,6,5,4,3]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 980400) = true := by decide
private def ptags_4 : List Nat := [0x566b5000564b50005e2b5000057063, 0x524c50005e2c50005eab50005aab50, 0x5aac5000566c5000526c5000564c50, 0x5a2f58005eb350005ab350005eac50, 0x5a8f58005e6f5800524f58005e2f58, 0x5e9358005a9358005aaf58005e8f58, 0x5e3060005a3060005eb358005ab358, 0x5ab360005e9360005a936000525060, 0x524e68005e2e68005a2e68005eb360, 0x5aae68005a8e6800566e6800564e68, 0x524f68005e2f68005a2f68005eae68, 0x5a8f68005e6f68005a6f6800564f68, 0x5ab368005a9368005eaf68005aaf68, 0x525070005e3070005a3070005eb368, 0x5e9070005a90700052707000565070, 0x5a9378005eb370005ab370005ab070, 0x5a9380005eb378005ab378005e9378, 0x4b1820003b182005ab380005e9380, 0x4b9820006b1820006318200053182, 0x52a020004aa020003aa0200053982, 0x53a020004ba020006aa0200062a02, 0x532820004b2820003b2820006e202, 0x6e30200053a820004ba8200063282, 0x3990a0006e4020005d3820004c382, 0x6190a0005990a0004990a0004190a, 0x5a10a0004a10a0004210a0003a10a, 0x4c10a0005b90a0006a10a0006210a, 0x5b18a0005318a0004b18a0005d10a, 0x4ba0a0005b98a0006b18a0006318a, 0x5d20a0006420a0004c20a0005ba0a, 0x6e40a0005d38a0004c38a0006e20a, 0x6c192000641920004c1920004b992, 0x52a120004aa1200042a120006e192, 0x4c2120006aa1200062a120005aa12, 0x4c2920006e2120006c21200064212, 0x4c31a0006e4120004c3920005d292, 0x5d39a0004c39a0006e31a0006431a, 0x6e2a20005d2a20004c2a20006e41a, 0x6432a0004c32a0006e4220004c3a2, 0x4c3aa0006e32a0005d32a0006c32a, 0xff40006e4320006e42a0005d3aa, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x1084000010740000106c0000105c, 0x11340000112c0000111400001104, 0x116c000011540000114c0000113c, 0x11c4000011b40000119c00001184, 0x12240000121c000011dc000011cc, 0x124c000012440000123c00001234, 0x12a4000012940000127c00001264, 0x135c000013440000132c00001324, 0x13b4000013a40000138c00001374, 0x14840000146c000014540000143c, 0x166400001544000014ac0000149c, 0x16ac0000168c000016740000166c, 0x1764000016e4000016d4000016bc, 0x189c000018840000177c00001774, 0x199400001984000018bc000018ac, 0x1ccc00001cc400001ba40000199c, 0x1cfc00001cec00001cdc00001cd4, 0x1de400001ddc00001dcc00001dc4, 0x1eec00001edc00001ed400001df4, 0x20f4]
private def c_4_0 : List Nat := [0xd0d61c376a87114700acea4756ebb601efe3edabb2b3aab5a6a80100ea5647eb01efeceee300ea47e6f0e3ec01e4e50100ea47acf0aba4a5a7aaf000acea56ac, 0x5d070e0f5f560002074700f65e0700b1c9d7e0e702232b875207020001e7e0a4d1d2d3d4d5d7cacbcccdcecfa5a7aaabadbfc1c4c5c6c7474b72020200aec8, 0x55f15500475601035fa4a5a75d36226c7a00474a71056c007a197b17187c5f0056470319096c20218f1a00191a7c1900a4a5a75d5e0002e1a9e25d00f95656, 0x218f20001a5d85a95d00564702035f3e3f550f067c055110165aa140a900560147035fa4a5a75d7aa937234b72065d005647035f550f064f7c0551101640a1a9, 0x8fb60db800470222b6510f2a5aa140b700015537234bb600564709f10c0d8fb10001b9b7b8ae00b10703f87b0700a4605d21ac0047566b09208e210047560920, 0xc500c17f28c4008986252a7fc10056475f0703f77b1250583888008266660085b96688bf1e1f8f66004756036d8d12bf003e3f9ab900560147ac09b1b74a1b36, 0x895c4a0fb74c3433948e00011b36898900011c378a8a00020185acc3c0c2668825c4c5342a7ea21e2b8d80151c72800001ac856625c41b7195352b7ea21e148d, 0x6380bc88126d581d7700478e85b98dbf41764f190e636dc617776d000136284ac6004140c5410001c5369f1c3787c5000186981b379fc50056470209b1208e8a, 0xac5f077bf7774d7393c709208e8825248c97417700ac8525c7588d1d66c7004112bfc700b996bf00933435959300470256acc3c0c2b2b3b55f07f77baebabbb8, 0x470209550f0d8f876a0c11515aa140c90056024788a441c7d8dadbdcdddedf2c944d25f7851a6ff8c800786f386f00024701e8e95a0e0fb7b64a36c700025647, 0x2af2c51179f3b700b192b792000147365d224a920e684f3ec90001b1924a2336c9920056014709a4ca36924a1c0c8f920056470109a4c9b6370d928f1bca0056, 0x564777ac85b8d8d9dadbdcdddedfca973824586ff7f86f0047562009ac41c88cca00470188a441c7c85dc9b60f4f9268633f25b7952bc51069711bc800b6a4b7, 0xc7bf834f6d1e0ec65169106f00470177ac6f397025936141c8c7c9b60f4f3fb7952ba21071641b610001a1a4a5a7aa5d92ab68638dad3925af9e1db061610002, 0xdf25941d414f0e661b4a5930190001668659366600103064660047561a850319a97639678d9e1e1f1d8f1d0056ac77618e66636f418d081d586100478e85b9ac, 0x19004756195e5f03751a397025937bac80201d7e345d00475601b1097f4a1b1d0047565e5f037599b91a0002564701ac61031a5d5f1985d8a9d9da76dbdcddde, 0xb60f0d5a578f460c4a512a0600560247a4037a5db60f065a7c051051050001424386981b379f5d00470256ac194e5e5fb203b375b51a39702593aebabb5d88bc, 0x681d952332c552420f5a4f103e69711b23004702a405063122c55db6510ff25a4f113f79f31d00b11d3122510c0070630606000106b136224a0600560247095d, 0x223d8d9dadbdcdddedf2d94166309b18a894a5c330f4c570056024701d8d903466c334c0e0f595c161c377c87111600011b366986164600470201a405062d0c, 0x7b1258505a63682d3a0e5c1b36869a3129953100594a315c005c953235c548423a4f3a003428485d3a4f5c00025647c3c0c25f0309b189594a312a735a005647, 0x1909bc68883199b93100564709208c5b004243a243001988575a00311a57000102475631a4a6605f07a803f7aa7b6bab12095bb0adaf3100014756575f0703f7, 0x1584583a150015a22a14711500560147025f0321b2b3b4b5aebabb315a827b07f7197554c4381b58495cf1f20e533e3f6015a23014713800f379600056475f03, 0x930bb9250b00474f83960b25680b0002560147195a435f0321b2b3b4b57b07f7aebabb31828c20682538c4151b4f5c0e15000147c41b5c0ef1f23e3f26607e1e, 0x1600011943a05b0b5ea46863bf25931d9532a21071641b150047020b5ea41946056c16945c340e4c05005647195f035a435b0b630b0047565f035a19435b6815, 0xb5ea4a1c741100005015ea40ba31b366986100b00015ea41c37876a110b00025647190ba45e05155723d8d9dadbdcdddedf2d942c241650f7050070f83978, 0xa3721b44186e67341f811500250c0c00242c970c004756115f030673932d06005647115f07f7037b12585021062d0c683a0e0fc6b6060002a45e0be8e9102311, 0xf773934d0c8e85159a3628c616a30e1c4c81350c000147ac1b853e28c6710e174f67411e8d16000247560501115f0373069307f74d0c8e85b9216d7b12583729, 0x7b125821b2b3b41c3745879a482b25349516000247560105115f0321b2b3b4b50caebabb06b863857b362816a3911cbe8fbd1500560547010206115f037b2107, 0x34900c000256470105115f07f7037b125821b2b3b4b5060cb8ae8563babb15b60f16a31b44c18648bd2a35be950600025647010c15b60f115f0306b8638507f7, 0x7b512a4a1b698f170d74553f06004756115f0306751a07f77b125850250c3b150c0047560105061a115f03752507f77b1258211b446990172674150005a39145, 0x8c677d131c6a080002474e5e74532a04730900560247115fb20703b3f7217bb41250580c7363b1063b4a592a060002560147115f030c63b10973067521b2b3b4, 0x6054701023ea39c086c4a71f1f20eb1f3f4534f09633742411ca187f581352b4c0800a46b09000502475606019ca33e28092237943327304c84500f0a0852, 0x80b10a04208000556470601020436a3379c5f036821b1205b1c4a2e876a621308005e0404004756755f0304004701023e08363d5e6574531b04707b28176402, 0x453c556a090f482e4a71f2f40900f58b090003042108000747f70700085604070700084756030300045f08000602a45e0b10a05d04000204080200060501369c, 0x7580f000b0c04140e0003047b04000a02860c000a02690b000901081b0a0003070605a39c099b5b4568635849bf253091090006050108070247a31c9c405850, 0x2f05000105069d05000201081c010002100a070f0b0906058b813c2f9d02000e075007000b090c2e10000905069b090009046e0b000b041704000f094409000e, 0x3010467010001021f0100010e058d0100090c42050005030b260300010363030001036805000147020d010005014b010005090b]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 666115 980400 autsM_0 autsA_0 autsB_4 specs_4 [] 8 8 255 63 178 41 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 980400 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,1,3,2,4,5,6],[0,1,3,2,4,6,5],[0,1,3,4,2,5,6],[0,1,3,4,2,6,5],[0,1,4,2,3,5,6],[0,1,4,2,3,6,5],[0,1,4,3,2,5,6],[0,1,4,3,2,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3],[0,2,5,1,6,3,4],[0,2,5,1,6,4,3],[0,2,5,6,1,3,4],[0,2,5,6,1,4,3],[0,2,6,1,5,3,4],[0,2,6,1,5,4,3],[0,2,6,5,1,3,4],[0,2,6,5,1,4,3],[0,3,1,5,6,2,4],[0,3,1,5,6,4,2],[0,3,1,6,5,2,4],[0,3,1,6,5,4,2],[0,3,5,1,6,2,4],[0,3,5,1,6,4,2],[0,3,5,6,1,2,4],[0,3,5,6,1,4,2],[0,3,6,1,5,2,4],[0,3,6,1,5,4,2],[0,3,6,5,1,2,4],[0,3,6,5,1,4,2],[0,4,1,5,6,2,3],[0,4,1,5,6,3,2],[0,4,1,6,5,2,3],[0,4,1,6,5,3,2],[0,4,5,1,6,2,3],[0,4,5,1,6,3,2],[0,4,5,6,1,2,3],[0,4,5,6,1,3,2],[0,4,6,1,5,2,3],[0,4,6,1,5,3,2],[0,4,6,5,1,2,3],[0,4,6,5,1,3,2],[0,5,2,3,4,1,6],[0,5,2,3,4,6,1],[0,5,2,4,3,1,6],[0,5,2,4,3,6,1],[0,5,3,2,4,1,6],[0,5,3,2,4,6,1],[0,5,3,4,2,1,6],[0,5,3,4,2,6,1],[0,5,4,2,3,1,6],[0,5,4,2,3,6,1],[0,5,4,3,2,1,6],[0,5,4,3,2,6,1],[0,6,2,3,4,1,5],[0,6,2,3,4,5,1],[0,6,2,4,3,1,5],[0,6,2,4,3,5,1],[0,6,3,2,4,1,5],[0,6,3,2,4,5,1],[0,6,3,4,2,1,5],[0,6,3,4,2,5,1],[0,6,4,2,3,1,5],[0,6,4,2,3,5,1],[0,6,4,3,2,1,5],[0,6,4,3,2,5,1]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1116960) = true := by decide
private def ptags_5 : List Nat := [0x4607100045a7100045871000454710, 0x45a810004588100045681000454810, 0x4609100045a9100045491000460810, 0x5ed21000460c100045ac1000456a10, 0x458618004566180045461800569310, 0x45881800454818004606180045a618, 0x45691800454918004608180045a818, 0x45ac1800460b180045a91800458918, 0x458520004565200045452000460c18, 0x45672000454720004605200045a520, 0x45692000454920004607200045a720, 0x456a20004609200045a92000458920, 0x45462800460c200045ac2000460b20, 0x454828004606280045a62800458628, 0x45ac2800460b280045a82800458828, 0x458730004567300045473000460c28, 0x460b3000456a30004607300045a730, 0x45ac3800456a3800460c300045ac30, 0x45ac4000460b4000456a4000460c38, 0x45ac4800460b4800456a4800460c40, 0x569380005ed2800056935000460c48, 0xb4e22010aca22010a4a220109ca2201, 0xb5622010bd222010b5222010bce2201, 0x828831106a88311062883110bd62201, 0x6aca31106a8a3110628a31106ac8311, 0x6acc4110828c41106a8c4110628c411, 0x835441908354611083545110834c411, 0x6ace5190828e51906a8e5190628e519, 0x829062106a906210629062108354719, 0x8354821083546210835062106ad0621, 0x83527290829272906a9272906292729, 0x829283106a928310629283108354929, 0x83549310835483106ad2831062d2831, 0x6ad28390829283906a9283906292839, 0x543b20004c3b20004c38208354839, 0x653b20006cbb200064bb20005c3b2, 0x1140006dbb200065bb20006d3b2, 0x994000007740000055400000334, 0x110400000ff400000dd400000bb4, 0x1ed400001a940000165400001214]
private def c_5_0 : List Nat := [0x46545e3233778b009c8a0e0f6b54008d8b545353008c90915353008b8e8f538b008d9293538d00529d9c00529b9b00529c8a009e528a520052a09e009e9f5252, 0x959745468c8d9414545e8e009c538a3233778d008a529798409635941412343e6d8c008a5352979840963594149a1b8b343e6d8b00529c8a959a2b941b0a9745, 0x45999896959422388e0d018f737790081931136113008a9c539b8c9746459995737708316890009c538a8c97468b9840459a9995292e86844c51858f008a9c53, 0x8a5253999413178c97468b9a090c8035008a529c999413178c8b97459a080b7f14009c8a52538c974698404596359414136d01625413008a529c539b8c9746, 0x2e140517386b636604093a7626277b0400538a13997e804d14009c52538a9a999897959445408b468c131714356b018f692a612f87854d13009c538a50518461, 0x95040a2b54658d0400529c538a139a996104057e4c4d830400539c529b9a95042f0c4f9998976b6703080b27864a82883f04009c53529a619998969594840b1e, 0x529c5397960437941698429a950a1b2b0925292e7c0c2f600900539b529c9a4e952b0a9704449909664a080b820900529c959a2b0a9973660809005253139a, 0x9994171b7e350053529c8a9794041613999695660e086573332417386c6220260052539c8a099796043794169842139a999522276f7b17517e394c4d79894814, 0x95091404050c4c722d7e0400529c99140405099a95737f2e0c009c049a95262e0c04009c538a97963794169842139a99952529327c65510c2f0760350c00529a, 0x786c1a14009c8a5297940415139a99954c08722d32357e5f0a0c009c52539b979636941598419a994a0517386e6347080b884e1c4f707d3b0900529c8a139a99, 0x727e2d0100529c538a0c98970441139995074d168901653233780100539897952a427416009c528a0c97940415139a990a1b1465720714009c8a539995943233, 0x9c9b529798013e4396349412999508193a6e6329410d680400529c538a139a99989796959404411536090122272b7a6e5035394c4d79894901008a139a951401, 0x349a9995302b04064a097525292e7a0600529c9b95309701439998070329416875060600529c9b959a2b309798013e439634941299860b1e2e6e366875060700, 0x5f751e2c820700529b9c0999054a0697014394129a98950775282c880b1e5f07009c9b5209994a9798013e4396349a95252e7a824e07009b529c9798013e4396, 0x539b069798013e96349412999508193a046e633123290d6c641f0400529c96970134941299050708193a630500529c9b0999054a0697014394129a9895070329, 0x1295070d635f250700529c9b530405069798013e43963494129995076e36256831786c1a0700529c9b53040506970143941299989529416831786c1a07009c52, 0x9907201e080a86486d3c393d857d510700529c538a9407200696970134129502243c3d5e6a0f0800528a9798013e963494126d620202009b529c069697013494, 0x3e06050407030b864e021d202118816e714b252a7801009c528a9a05070b9798013e0403860a0e0694129695025e240200529c538a04059798013e963494129a, 0x10203010003041158591003005c5d1004005a5b10030001020200555657110200528a9b9c539495969798999a1301123443]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 746529 1116960 autsM_0 autsA_1 autsB_5 specs_5 [] 8 8 255 63 70 38 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 1116960 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5
private def autsB_6 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,2,4,3,6,5],[0,1,2,4,6,3,5],[0,1,2,5,3,6,4],[0,1,2,5,6,3,4],[0,1,2,6,4,5,3],[0,1,2,6,5,4,3],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[0,2,1,4,3,6,5],[0,2,1,4,6,3,5],[0,2,1,5,3,6,4],[0,2,1,5,6,3,4],[0,2,1,6,4,5,3],[0,2,1,6,5,4,3],[1,0,2,3,4,5,6],[1,0,2,3,5,4,6],[1,0,2,4,3,6,5],[1,0,2,4,6,3,5],[1,0,2,5,3,6,4],[1,0,2,5,6,3,4],[1,0,2,6,4,5,3],[1,0,2,6,5,4,3],[1,2,0,3,4,5,6],[1,2,0,3,5,4,6],[1,2,0,4,3,6,5],[1,2,0,4,6,3,5],[1,2,0,5,3,6,4],[1,2,0,5,6,3,4],[1,2,0,6,4,5,3],[1,2,0,6,5,4,3],[2,0,1,3,4,5,6],[2,0,1,3,5,4,6],[2,0,1,4,3,6,5],[2,0,1,4,6,3,5],[2,0,1,5,3,6,4],[2,0,1,5,6,3,4],[2,0,1,6,4,5,3],[2,0,1,6,5,4,3],[2,1,0,3,4,5,6],[2,1,0,3,5,4,6],[2,1,0,4,3,6,5],[2,1,0,4,6,3,5],[2,1,0,5,3,6,4],[2,1,0,5,6,3,4],[2,1,0,6,4,5,3],[2,1,0,6,5,4,3]]
private def specs_6 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_6 : autsB_6.all (isAutWord 7 515576) = true := by decide
private def ptags_6 : List Nat := [0x7804b0003904b0001d04b0001b04b, 0x5a4b50005e2b50005a2b500001e14b, 0x5ab250005ab150005aab50005a6b50, 0x5a4d60005a2d60005ab158005ab350, 0x5ab360005ab260005ab160005a6d60, 0x5ab168005a6f68005a4f68005a2f68, 0x5e907000563070005ab368005ab268, 0x5ab178005ab370005ab270005ab170, 0x5ab280005ab180005ab378005ab278, 0x631020005b1020005a902005ab380, 0x631820005b182000621820005a182, 0x5d3020005d20200062a020005aa02, 0x6218a0006310a0006290a0004c382, 0x6da0a00062a0a0005aa0a0006318a, 0x4ba9200043a920004c38a0006db0a, 0x4c3aa0004c3a20004c39a0004c392, 0x18840000110400000ff40004c3b2, 0x242c00002424000019840000188c, 0x254c00002544000025340000243c, 0x2644]
private def c_6_0 : List Nat := [0x1e6e2c41201737022001d3c7df860064c1a7c1402c6a041001a305860208409743a60502023060c0060b963400b9430047162c00d182d88b, 0x100010804011a44b04400042048200a1981120058552184098635f1620edea028984001626185521841722f5e134098680161548610ae115, 0x428a003000c20300b5b47081000a912420006181800215a03001460b04200aa080c3465e1c7397070080042c40800c2688002028500085ab, 0x30805e810004112020008226100010450180042d382000c0b202001a0]
private def chunks_6 : List Nat := c_6_0
private theorem chk_6 : checkSymLeaf 1581345 515576 autsM_0 autsA_2 autsB_6 specs_6 [] 7 7 127 63 34 17 ptags_6 chunks_6 = true := by decide +kernel
private theorem solve_6 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 515576 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_6 hmM_0 hmA_2 hmB_6 chk_6
private def autsB_7 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,5,4,6],[0,1,2,4,3,5,6],[0,1,2,4,5,3,6],[0,1,2,5,3,4,6],[0,1,2,5,4,3,6],[0,2,1,3,4,5,6],[0,2,1,3,5,4,6],[0,2,1,4,3,5,6],[0,2,1,4,5,3,6],[0,2,1,5,3,4,6],[0,2,1,5,4,3,6],[1,0,2,3,4,5,6],[1,0,2,3,5,4,6],[1,0,2,4,3,5,6],[1,0,2,4,5,3,6],[1,0,2,5,3,4,6],[1,0,2,5,4,3,6],[1,2,0,3,4,5,6],[1,2,0,3,5,4,6],[1,2,0,4,3,5,6],[1,2,0,4,5,3,6],[1,2,0,5,3,4,6],[1,2,0,5,4,3,6],[2,0,1,3,4,5,6],[2,0,1,3,5,4,6],[2,0,1,4,3,5,6],[2,0,1,4,5,3,6],[2,0,1,5,3,4,6],[2,0,1,5,4,3,6],[2,1,0,3,4,5,6],[2,1,0,3,5,4,6],[2,1,0,4,3,5,6],[2,1,0,4,5,3,6],[2,1,0,5,3,4,6],[2,1,0,5,4,3,6],[3,4,5,0,1,2,6],[3,4,5,0,2,1,6],[3,4,5,1,0,2,6],[3,4,5,1,2,0,6],[3,4,5,2,0,1,6],[3,4,5,2,1,0,6],[3,5,4,0,1,2,6],[3,5,4,0,2,1,6],[3,5,4,1,0,2,6],[3,5,4,1,2,0,6],[3,5,4,2,0,1,6],[3,5,4,2,1,0,6],[4,3,5,0,1,2,6],[4,3,5,0,2,1,6],[4,3,5,1,0,2,6],[4,3,5,1,2,0,6],[4,3,5,2,0,1,6],[4,3,5,2,1,0,6],[4,5,3,0,1,2,6],[4,5,3,0,2,1,6],[4,5,3,1,0,2,6],[4,5,3,1,2,0,6],[4,5,3,2,0,1,6],[4,5,3,2,1,0,6],[5,3,4,0,1,2,6],[5,3,4,0,2,1,6],[5,3,4,1,0,2,6],[5,3,4,1,2,0,6],[5,3,4,2,0,1,6],[5,3,4,2,1,0,6],[5,4,3,0,1,2,6],[5,4,3,0,2,1,6],[5,4,3,1,0,2,6],[5,4,3,1,2,0,6],[5,4,3,2,0,1,6],[5,4,3,2,1,0,6]]
private def specs_7 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6)]
private theorem hmB_7 : autsB_7.all (isAutWord 7 2072056) = true := by decide
private def ptags_7 : List Nat := [0x5e91580003754b0001b14b0001714b, 0x5eb258005e9258005ed158005eb158, 0x5e9170005eb358005e9358005ed258, 0x5eb270005e9270005ed170005eb170, 0x5ed370005eb370005e9370005ed270, 0x5e9278005ed178005eb178005e9178, 0x5eb378005e9378005ed278005eb278, 0x65d0a0004c38a0006aa0a005ed378, 0x65d2a0004c3aa00065d220004c3a2]
private def c_7_0 : List Nat := [0x84300130f4a10800c17810040482df0401021ca0410048022420061058040175a45586c30c05997235806975c05dd8d7, 0x31018410020510400813840020540c00838820010c3013350]
private def chunks_7 : List Nat := c_7_0
private theorem chk_7 : checkSymLeaf 1581345 2072056 autsM_0 autsA_2 autsB_7 specs_7 [] 6 6 63 63 17 7 ptags_7 chunks_7 = true := by decide +kernel
private theorem solve_7 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 1581345 2072056 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_7 hmM_0 hmA_2 hmB_7 chk_7

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_5 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_6 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_7 G hModel
