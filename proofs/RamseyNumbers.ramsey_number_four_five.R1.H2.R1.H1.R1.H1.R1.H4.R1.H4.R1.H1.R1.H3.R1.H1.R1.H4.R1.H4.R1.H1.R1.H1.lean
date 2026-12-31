import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 104096) = true := by decide
private def ptags_0 : List Nat := [0x1007418b1000f18b1c02e08b1406a08b, 0x1c01b28b1c00f28b1402728b1c01b18b, 0x4d4710004947101807838b1001b38b, 0x5d4710005947100055471000514710, 0x5d67100055671000516710004d6710, 0x51a710004da71000518710004d8710, 0x4dc710005da7100059a7100055a710, 0x49e710005dc7100059c7100051c710, 0x560710004e0710005de7100051e710, 0x5a671000526710005e471000564710, 0x496810005d4810004d481000568710, 0x49a81000558810005d6810004d6810, 0x59a8100055a8100051a810004da810, 0x5dc810004dc8100049c810005da810, 0x4e0810005de8100055e810004de810, 0x526810005e48100056481000560810, 0x554910004d491000568810005a6810, 0x49a910005d6910005d491000594910, 0x59a9100055a9100051a910004da910, 0x520910005de9100051c910005da910, 0x5e491000564910005e291000560910, 0x4d6a1000568910005a691000526910, 0x5e4a1000564a1000518a10004d8a10, 0x4deb1000568a10005a6a1000526a10, 0x564b10005deb100059eb100055eb10, 0x568b10005a6b1000526b10005e4b10, 0x526c10005e4c1000564c10004e0c10, 0x4dcd100049cd1000568c10005a6c10, 0x55ed10004ded100059cd100055cd10, 0x5a6d1000526d10005e4d1000564d10, 0x564e10005a0e1000560e1000568d10, 0x568e10005a6e1000526e10005e4e10, 0x568f10005a6f1000526f1000564f10, 0x5a701000527010005e501000565010, 0x554618004d46180049461800569010, 0x456618003d6618005d461800594618, 0x59661800556618004d661800496618, 0x49a618005986180055861800498618, 0x5da6180059a6180051a618004da618, 0x4dc6180049c6180045c6180041c618, 0x49e6180045e6180059c6180051c618, 0x4a06180059e6180051e618004de618, 0x5a06180056061800520618004e0618, 0x564618005e2618005a2618005e0618, 0x568618005a661800526618005e4618, 0x4d681800496818004d481800494818, 0x598818004d88180045881800596818, 0x59a8180051a818004da8180049a818, 0x4dc8180049c8180045c818005da818, 0x460818005de818004de8180045e818, 0x5e2818005a2818004e0818004a0818, 0x5a681800526818005e481800564818, 0x516918005549180051491800568818, 0x498918004589180059691800556918, 0x51a9180049a9180055891800518918, 0x51c9180045c9180059a9180055a918, 0x560918004a0918004609180045e918, 0x5e491800564918005e2918005a2918, 0x496a1800568918005a691800526918, 0x518a18004d8a1800516a18004d6a18, 0x5a6a1800526a1800564a1800598a18, 0x5a2b18005deb180049eb1800568a18, 0x5a6b1800526b18005e4b1800564b18, 0x560c18004a0c1800460c1800568b18, 0x5e4c1800564c18005e2c18005a2c18, 0x49cd1800568c18005a6c1800526c18, 0x45ed180059cd180051cd18004dcd18, 0x5a2d180059ed180051ed180049ed18, 0x5a6d1800526d18005e4d1800564d18, 0x4e0e18004a0e1800460e1800568d18, 0x564e18005e2e18005a2e1800520e18, 0x568e18005a6e1800526e18005e4e18, 0x5e4f1800564f18005e2f18005a2f18, 0x5a301800568f18005a6f1800526f18, 0x5a701800527018005e501800565018, 0x514520004d45200049452000569018, 0x59652000556520004d652000554520, 0x49a5200045a5200059852000458520, 0x45c5200059a5200055a5200051a520, 0x45e5200055c5200051c5200049c520, 0x59e5200055e520004de5200049e520, 0x5e2520005a2520004a052000460520, 0x5a652000526520005e452000564520, 0x458720005167200051472000568520, 0x45e720004dc7200045c7200045a720, 0x5e2720005a2720004607200049e720, 0x5a672000526720005e472000564720, 0x554920005149200049492000568720, 0x45892000556920004d692000496920, 0x45c9200051a9200049a9200045a920, 0x4609200051e9200045e9200051c920, 0x5e492000564920005e2920005a2920, 0x496a2000568920005a692000526920, 0x564a2000558a2000518a20004d6a20, 0x568a20005a6a2000526a20005e4a20, 0x55eb200051eb20004deb200049eb20, 0x564b20005e2b20005a2b200059eb20, 0x568b20005a6b2000526b20005e4b20, 0x5e2c20005a2c2000520c2000460c20, 0x568c20005a6c2000526c2000564c20, 0x45ed200051cd200049cd200045cd20, 0x5e2d20005a2d200051ed200049ed20, 0x460e2000568d2000526d2000564d20, 0x5e2e20005a2e2000520e20004a0e20, 0x568e20005a6e2000526e2000564e20, 0x526f2000564f20005e2f20005a2f20, 0x5e3020005a302000568f20005a6f20, 0x314628005690200052702000565020, 0x59462800554628004d462800494628, 0x596628004d662800496628005d4628, 0x49a628005d862800558628005d6628, 0x5da6280059a6280055a628004da628, 0x55c628004dc6280049c6280041c628, 0x5de6280059e6280055e628005dc628, 0x5e2628005a26280056062800520628, 0x5a662800526628005e462800564628, 0x554828004d48280049482800568628, 0x458828005d682800596828005d4828, 0x5da828004da8280049a8280045a828, 0x55c828004dc8280049c8280045c828, 0x460828005de8280055e828004de828, 0x56082800520828004e0828004a0828, 0x5e482800564828005e2828005a2828, 0x496a2800568828005a682800526828, 0x564a2800498a28005d6a28004d6a28, 0x5a2b28005a6a2800526a28005e4a28, 0x526b28005e4b2800564b28005e2b28, 0x5e2c28005a2c2800460c28005a6b28, 0x49cd28005a6c28005e4c2800564c28, 0x564d28005e2d28005a2d28004ded28, 0x4a0e2800460e28005a6d28005e4d28, 0x564e28005e2e28005a2e2800560e28, 0x5a2f28005a6e2800526e28005e4e28, 0x5a6f28005e4f2800564f28005e2f28, 0x52702800565028005e3028005a3028, 0x5147300049473000569028005a7028, 0x496730005d47300059473000554730, 0x5967300055673000516730004d6730, 0x45a730005587300051873000458730, 0x5da7300059a7300055a7300051a730, 0x45e7300051c7300049c7300045c730, 0x520730004607300051e730004de730, 0x5e473000564730005e2730005a2730, 0x496a3000568730005a673000526730, 0x5d6a3000596a3000516a30004d6a30, 0x558a3000518a30004d8a3000498a30, 0x526a30005e4a3000564a3000598a30, 0x5deb300059eb3000568a30005a6a30, 0x526b30005e4b3000564b30005a2b30, 0x4a0c3000460c3000568b30005a6b30, 0x5e4c3000564c30005a2c30005a0c30, 0x49cd3000568c30005a6c3000526c30, 0x51ed30005dcd300059cd300051cd30, 0x564d30005a2d300059ed300055ed30, 0x568d30005a6d3000526d30005e4d30, 0x520e30004e0e30004a0e3000460e30, 0x5e4e3000564e30005a2e30005a0e30, 0x5a2f3000568e30005a6e3000526e30, 0x5a6f3000526f30005e4f3000564f30, 0x5e503000565030005a303000568f30, 0x5d6a3800569030005a703000527030, 0x5d8a3800598a3800518a38004d8a38, 0x5a6a3800526a38005e4a3800564a38, 0x5e4b3800564b38005e2b38005a2b38, 0x5a2c3800460c38005a6b3800526b38, 0x4dcd38005e4c3800564c38005e2c38, 0x564d38005e2d38005a2d380045ed38, 0x460e38005a6d3800526d38005e4d38, 0x5e4e3800564e38005e2e38005a2e38, 0x5e2f38005a2f38005a6e3800526e38, 0x5e3038005a303800526f3800564f38, 0x596a40005690380052703800565038, 0x5e4a4000564a4000598a40005d6a40, 0x5deb400059eb40005a6a4000526a40, 0x5e4b4000564b40005e2b40005a2b40, 0x560c4000460c40005a6b4000526b40, 0x5e4c4000564c40005e2c40005a2c40, 0x5ded400049ed400049cd40005a6c40, 0x5e4d4000564d40005e2d40005a2d40, 0x4e0e4000460e40005a6d4000526d40, 0x564e40005e2e40005a2e4000520e40, 0x5a2f40005a6e4000526e40005e4e40, 0x5a6f4000526f40005e4f40005e2f40, 0x5e504000565040005e3040005a3040, 0x5d6a4800556a48005a704000527040, 0x5a6a4800526a48005e4a48005d8a48, 0x5a2b480051eb48004deb480049eb48, 0x526b48005e4b4800564b48005e2b48, 0x5e2c48005a2c4800460c48005a6b48, 0x59cd480045cd48005e4c4800564c48, 0x5e2d48005a2d480055ed480045ed48, 0x460e48005a6d48005e4d4800564d48, 0x5e4e48005e2e48005a2e48004a0e48, 0x5a3048005e2f48005a2f48005a6e48, 0x5a2b500052704800565048005e3048, 0x526b50005e4b5000564b50005e2b50, 0x5e4c5000564c5000568b50005a6b50, 0x5a2f5800568c50005a6c5000526c50, 0x526f58005e4f5800564f58005e2f58, 0x5e3060005a306000568f58005a6f58, 0x5a706000527060005e506000565060, 0x564e68005e2e68005a2e6800569060, 0x568e68005a6e6800526e68005e4e68, 0x5e4f6800564f68005e2f68005a2f68, 0x5a307000568f68005a6f6800526f68, 0x527070005e507000565070005e3070, 0x91062010890620100569070005a7070, 0xb1062010a9062010a10620109906201, 0x994620109146201089462010b906201, 0xb9462010b1462010a9462010a146201, 0xac462010a44620109c4620109446201, 0xb5462010bd062010b5062010b486201, 0x998820109188201089882010bd46201, 0xb9882010b1882010a9882010a188201, 0xb5482010bd082010bcc82010b488201, 0x9c4a2010944a2010bd882010bd48201, 0xbcca2010b48a2010ac4a2010a44a201, 0xbd4a2010b54a2010bd0a2010b50a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xace22010a4a220109ca22010b54c201, 0xbcc83010b4883010bdaa2010bda8201, 0xbd483010b5483010bd083010b508301, 0xa1ca301099ca301091ca3010bd88301, 0xa44a3010b9ca3010b1ca3010a9ca301, 0xb50a3010bcca3010b48a30109c8a301, 0xbd8a3010bd4a3010b54a3010bd0a301, 0xac4e3010a44e30109c4e3010944e301, 0xacce3010b48e3010a48e30109c8e301, 0xb54e3010bd0e3010b50e3010bcce301, 0xa4a230109ca23010bd8e3010bd4e301, 0xbda83010bd663010b5243010ace2301, 0xa20c40109a0c4010920c4010bdaa301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xb54c4010bd0c4010b50c4010bccc401, 0xa49040109c904010bd8c4010bd4c401, 0xbd104010bcd04010acd04010b490401, 0xbd664010b5244010bd904010b550401, 0x924e50108a4e5010bdaa4010bda8401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb48e5010a48e50109c8e5010ba4e501, 0xbd0e5010b50e5010bcce5010acce501, 0xa4525010bd8e5010bd4e5010b54e501, 0xb4925010a49250109c925010ac52501, 0xbd125010b5125010bcd25010acd2501, 0x9ca25010bd925010bd525010b552501, 0xbd665010b5245010ace25010a4a2501, 0x925060108a506010bdaa5010bda8501, 0xb2506010aa506010a25060109a50601, 0xa45060109c50601094506010ba50601, 0xacd06010a49060109c906010ac50601, 0x94526010b5506010bd106010b510601, 0x9c926010ac526010a45260109c52601, 0xbd126010b5126010bcd26010b492601, 0x9ca26010bd926010bd526010b552601, 0xbd666010b5246010ace26010a4a2601, 0x925070108a507010bdaa6010bda8601, 0xb2507010aa507010a25070109a50701, 0xa45070109c50701094507010ba50701, 0xb4907010a49070109c907010ac50701, 0xbd107010b5107010bcd07010acd0701, 0xa49270109c927010bd507010b550701, 0xb5127010bcd27010acd27010b492701, 0xbd927010bd527010b5527010bd12701, 0xb5247010ace27010a4a270109ca2701, 0x94528010bdaa7010bda87010bd66701, 0x9c928010ac528010a45280109c52801, 0xbcd28010acd28010b4928010a492801, 0xbd528010b5528010bd128010b512801, 0xace28010a4a280109ca28010bd92801, 0xbdaa8010bda88010bd668010b524801, 0xb5249010ace29010a4a290109ca2901, 0x6a883110bdaa9010bda89010bd66901, 0x62c83110828831107a8831107288311, 0x6b08311082c8311072c831106ac8311, 0x7b883110834831107b0831107308311, 0x7a8a3110728a31106a8a311083c8311, 0x72ca31106aca311062ca3110828a311, 0x834a3110730a31106b0a311082ca311, 0xb3543110935431108b5431108354311, 0x8bd4311083d431108b9431107b94311, 0x8b1631106b1631109414311093d4311, 0xb41631108b9631108b5631108356311, 0x7a8c4110728c41106a8c41108bd8311, 0x72cc41106acc411062cc4110828c411, 0x7b0c4110730c41106b0c411082cc411, 0x8354411083cc41107b8c4110834c411, 0x939441107b944110b35441109354411, 0x9414411083d44110b3944110ab94411, 0x93164110731641106b164110b414411, 0xb356411093564110835641109b16411, 0xb41641109c164110b39641109396411, 0x7b984110b35841109b584110bc16411, 0xbb984110b39841109b9841109398411, 0xbbdc4110bc1a4110b41a4110941a411, 0x83545110bc1e4110b41e41109c1e411, 0xbb545110b3545110935451108b54511, 0x8bd4511083d45110b39451108b94511, 0x73165110b41451109414511093d4511, 0x83565110b3165110931651108b16511, 0xb39651108b965110b35651108b56511, 0xbc165110b41651109c1651109416511, 0xbc1e5110b41e5110b41a51107b98511, 0x8b9461107b9461108b5461108354611, 0x8b1661106b1661108bd4611083d4611, 0x941661108b9661108b5661108356611, 0xb3944190bb544190835441908bd8611, 0x731641906b164190b414419083d4419, 0xb3964190bb564190b35641908356419, 0xb3d84190bb9841907b984190b416419, 0xb41e4190bbdc4190bc1a4190bbd8419, 0x7a8e5190728e51906a8e5190bc1e419, 0x82ce519072ce51906ace5190828e519, 0x7b8e51907b0e5190730e51906b0e519, 0x93d4519083d451907b94519083ce519, 0xa39651909b965190835651906b16519, 0xb39851907b985190b3585190a358519, 0x83547190b41e5190bbdc5190b41a519, 0x7b947190b3547190ab5471909354719, 0x83d47190bb947190b3947190ab94719, 0x731671906b1671909414719093d4719, 0xbb967190b3567190835671909316719, 0x9b587190b41671909c1671909416719, 0x9bd871907b987190b3587190ab58719, 0xb3dc71909bdc7190bbd87190b3d8719, 0x729062106a906210b41e7190bd1c719, 0x6ad0621062d06210829062107a90621, 0x731062106b10621082d0621072d0621, 0x83d062107b906210835062107b10621, 0x939462107b946210b35462108354621, 0x6b1662109414621083d46210b394621, 0xb3966210835662109b1662107316621, 0xbc166210b41662109c166210bb96621, 0x9b9862107b986210bb5862109358621, 0xb41a6210bbd86210b3d862109bd8621, 0xbbdc6210b3dc62109bdc6210bc1a621, 0xb354821083548210bc1e6210b41e621, 0x83d48210b3948210ab9482107b94821, 0xb4148210ac148210abd4821093d4821, 0xbb96821083568210731682106b16821, 0xb3588210bc168210b41682109c16821, 0xb41a8210bbd882109b9882107b98821, 0xbc1e82109c1e8210b3dc8210bc1a821, 0x829272907a927290729272906a92729, 0x82d2729072d272906ad2729062d2729, 0x835272907b127290731272906b12729, 0x93d4729083d4729083d272907b92729, 0x83567290731672906b1672909414729, 0x7b987290bb587290b35872909c96729, 0xa41e7290bbdc72909bd87290ab98729, 0x83d492907b949290ab549290bc1e729, 0x731692906b169290abd4929093d4929, 0x9b96929083569290b3169290ab16929, 0xab9892907b989290bc169290a416929, 0x729283106a928310bbdc9290a3d8929, 0x6ad2831062d28310829283107a92831, 0x731283106b12831082d2831072d2831, 0x83d283107b928310835283107b12831, 0x7b948310ab5483108b5483108354831, 0x6b168310abd48310a3d48310a394831, 0x8b568310835683108b1683107316831, 0x7b94931083549310a41683108b96831, 0x731693106b169310a3d4931093d4931, 0x9b9693109b569310835693109b16931, 0xa41693109c16931094169310b396931, 0x93989310b3589310ab5893109b58931, 0x9c1e93109bdc93109bd89310b398931, 0x829283907a928390729283906a92839, 0x82d2839072d283906ad2839062d2839, 0x835283907b128390731283906b12839, 0xa39483907b94839083d283907b92839, 0xa3168390731683906b168390ab94839, 0xa3968390ab568390a35683908356839, 0xb4168390a4168390b3968390ab96839, 0xa41a8390b3988390ab9883907b98839, 0x7b9493909354939083549390b3dc839, 0x93d4939083d49390bb9493909394939, 0x731693906b169390bc149390b414939, 0x9b969390b356939083569390b316939, 0xbc169390b41693909c169390b396939, 0x7b989390bb589390b35893909b58939, 0xbbdc9390b3dc9390b3d893909bd8939, 0x7b94941083549410bc1e9390b41e939, 0xa4149410a3d4941083d49410a394941, 0x83569410b3169410731694106b16941, 0xbb969410b3969410ab969410a396941, 0x7b989410b3589410ab589410bc16941, 0xa3d894109bd89410bb989410a398941, 0x5b18200053182000431820003b182, 0x53982000439820006b18200063182, 0x6d18200065182000641820005b982, 0x3aa020006e1820006d98200065982, 0x62a020005aa0200052a0200042a02, 0x5ba0200053a0200043a020006aa02, 0x65a020006d2020006520200064202, 0x432820003b2820006e2020006da02, 0x6b282000632820005b28200053282, 0x642820005ba8200053a8200043a82, 0x643020006da8200065a8200065282, 0x4c38200065b020006d30200065302, 0x3990a0006e5820006e50200054382, 0x5990a0005190a0004990a0004190a, 0x4210a0003a10a0006990a0006190a, 0x6210a0005a10a0005210a0004a10a, 0x5390a0004b90a0004390a0006a10a, 0x5c90a0006410a0004c10a0005b90a, 0x6590a0006d10a0006510a0006c90a, 0x5318a0004b18a0004318a0006e10a, 0x4398a0006b18a0006318a0005b18a, 0x4c18a0005b98a0005398a0004b98a, 0x6d18a0006518a0005c98a0006418a, 0x43a0a0006e18a0006d98a0006598a, 0x6420a0005ba0a00053a0a0004ba0a, 0x6d20a0006520a0006ca0a0005ca0a, 0x6430a0004c30a0006e20a00065a0a, 0x65b0a0006d30a0006530a0006cb0a, 0x5438a0004c38a0006e30a0006db0a, 0x6e50a0006dc8a0006540a0005cb8a, 0x5c992000641920004c1920006e58a, 0x659920006d192000651920006c992, 0x4aa1200042a120006e1920006d992, 0x6aa1200062a120005aa1200052a12, 0x5ca1200064212000542120004c212, 0x65a120006d212000652120006ca12, 0x4ba9200043a920006e2120006da12, 0x64292000542920004c29200053a92, 0x6d292000652920006ca920005ca92, 0x543920004c3920006e29200065a92, 0x6e5120006dc92000654120005cb92, 0x6cb1a0005cb1a0006431a0006e592, 0x6db1a00065b1a0006d31a0006531a, 0x5cb9a0005439a0004c39a0006e31a, 0x6e59a0006e51a0006dc9a0006541a, 0x6caa20005caa2000642a20004c2a2, 0x6daa200065aa20006d2a2000652a2, 0x5cba2000543a20004c3a20006e2a2, 0x6e5a20006e5220006dca200065422, 0x6532a0006cb2a0006432a0004c32a, 0x6e32a0006db2a00065b2a0006d32a, 0x6542a0005cbaa000543aa0004c3aa, 0x654320006e5aa0006e52a0006dcaa, 0x40006e5b20006e5320006dcb2, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x1440000013c0000012400000114, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x204000001f4000001dc000001d4, 0x554000003340000023c00000234, 0x584000005740000056c00000564, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x67c00000674000005fc000005ec, 0x6c4000006bc0000069c00000684, 0x7a4000007940000078400000774, 0x89c00000894000007bc000007ac, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0xaac000009ac000009a400000994, 0xacc00000ac400000abc00000ab4, 0xb0400000af400000aec00000adc, 0xbc400000b3400000b2c00000b14, 0xce400000cdc00000cd400000bcc, 0xd0c00000cfc00000cf400000cec, 0xd5400000d4400000d2c00000d14, 0xd8c00000d8400000d7c00000d64, 0xdec00000de400000dd400000d9c, 0xe3c00000e2400000e0c00000df4, 0xefc00000ef400000e6400000e5c, 0xf3400000f1c00000f1400000f0c, 0xf8c00000f8400000f6400000f4c, 0xffc00000ff400000fa400000f9c, 0x10240000101c0000101400001004, 0x1054000010440000103c0000102c, 0x1084000010740000106c0000105c, 0x10bc000010b4000010a40000108c, 0x111400001104000010e4000010d4, 0x11440000113c000011340000112c, 0x11740000116c000011540000114c, 0x119c00001194000011840000117c, 0x11dc000011d4000011c4000011b4, 0x1324000012440000123c00001224, 0x1554000015440000133c00001334, 0x16740000166c000016640000155c, 0x16bc000016ac0000169c0000168c, 0x177400001764000016e4000016d4, 0x17bc0000179c0000178c0000177c, 0x17e4000017dc000017d4000017c4, 0x18840000180c000017fc000017f4, 0x18bc000018ac0000189c0000188c, 0x19bc000019a40000199c00001994, 0x19fc000019f4000019e4000019d4, 0x1a2c00001a1c00001a1400001a04, 0x1de400001ddc00001dcc00001dc4, 0x1e0400001dfc00001df400001dec, 0x1f0400001ef400001ee400001e0c, 0x1f3400001f2400001f1c00001f0c, 0x20140000200400001ffc00001ff4, 0x2044000020340000202c0000201c, 0x23240000210c000020fc000020f4, 0x23440000233c000023340000232c, 0x2374000023640000235c0000234c, 0x24540000244c0000243c00002434, 0x255c000025540000254c00002544, 0x27540000257c0000256c00002564, 0x277c000027740000276c00002764, 0x27a40000279c0000278c00002784, 0x288c0000288400002874000027b4, 0x29840000297c0000297400002894, 0x29a40000299c000029940000298c, 0x29d4000029c4000029ac]
private def c_0_0 : List Nat := [0x74600072536a34934c36d0b074500005334c0eb74339c7440000e705334c7430003f272536c36b3f105574000075a75b73d3bb40375c7407477417437447457463bb00080261980300078380230d80380580200078380230d30d00064476f644, 0x39c0e971b0003f272536c6ea0553740573f37463fd3523bb7113cd7131cd71571c71871b7197180003723730557460003f272536c3fd3523bb43f43d05736d7466e96eb7113627131cd71535f71c71871b7196ea0006e96ea6e9000725744745, 0x5540234b2390eb3f380e0007253423df1e93521473a63f236c3fd3bb74443f71b0550b074736b34a3c10b31d00e91583a13793640b117175c02680c41080d0003583a90261d023e3c280c00003f43c03e34c0cd75c0000540e834874700039b, 0x34280e3dd1e93a680f3fe36b1cd0283bc42581081100002523b36d8100001d023e3c680f00075a33b3bb1573f043d43e80e05537434a0570e93f337939e0b014d37b80e0003f043d43e75a33b3bb34b36c0e91d139d80e80e00075a39b34a0b1, 0x3423df1e93521473a63f236c3fd1cd80d43d3bc00171b05523b0b036b34a0b33a180e3980010003fd1cd7253423df1e93521473a63f236c43d3bc71b05523b0b036b34a0b31d00e93a134039836438081100100100075a33b3bb1573403f03df, 0x6e934a0e93fd3740573f371b0b07463bb1cd0013db80d1581483c13833cb7473d08110ea00100080d37c37a14d80d0001d13fd0b13ab17114d3b880d0007253527186eb6e93f236c6ea0553740573f37463df1e91470011481ea3b6001000725, 0x5571b34b0b00e939d6ea0001471e91481ea3b63f20003df7253523bb3fd36c3f27406ea0553740573f37186eb6e971b34a0b00013bf23b02942415780d1e93a61d03dc1481ea3b600100038a3d50ea80d0006ea3f272536c0553527186eb, 0x37443402503e04240f81100039d34c05343f80d80e0007253423df3521e91473a63f23dc1d07403fc7400007253523421473df1e93a63f23dc1d03f136b0013bb6ea43e71838123f3be4061ed3a314b3b93b71581703c17400000b00b439c718, 0x3523bb3427403de1481ea3a78127181ce3813db23b23f3bc42480e1573723633b93b60410283b33c214b7400003df7253427403de1ea00136a3f080e0b439c34b0e743f3bf3d523f8110ea34a05505640636704004243a8120003473a00560e8, 0xb439e33c0cb16f8120060274251583ba3b815717214c3c00060004063921ed0424113a34153b500600600023b23f3928120001cf38123b23f4244061571ed0423a343a14b0cc3b93b738b14a80e00043d43e7623723730557620000013df725, 0x3a10b33f17460ea43181300004004241180e0007253520010061d11cd3d96eb6e93cd3be3806ea0b23f174000039d39b0b03cd0000013df7253523bb75b7406e975d6eb75e3623cd3da75f76076176205337237336a35f0573cc1cf3f180e0b0, 0x8140008137253520010061d11cd3d96eb6e93cd3df3db3f234b3660b236b3f16ea43e3d40543f10007253520010061d11cd3d96eb6e971834c3cd3db1473df1e93723733497400290278138130007253733723a63523bb4251583b680e4390ce, 0x7253520010061d11cd3d96eb6e971834c3cd3df3db3f21471e93bb4251583b681443904280e40741136b0530cf3793790008151e91473a60b31d037b3793dc3641d11cd3803bc15d23d0264253790003dd3de1d181500003f3413580ce23c37e, 0x1580cd3a272d3d41ea3f24323db04204014935d40e0267300000541700e834172d0003df72535272b6e972d6eb7307357317323f10000010061d17253521cd3d96eb6e93cd3f13793807400b236b37900000123f72537902723d36b379000813, 0x3dd3661470553b935a1717320000e83c11581573b93ba1711734433d614d3dd1e93a63b114980c0b13fc1d023e3c202635a35e36600200200072537936a7363f13423f00010061d13df3523bb39d39b34a0b40e734b38043f02723f055425407, 0x61d13793fc36a3f07363f17300b239c38074323f4070020cd03e34c0020007253523bb0010061d13793fc7300b238023f23d4251583f036a7363f139c74343f3423df3a272d4430ea3a03883f23d40027320020003dd7321e9026410732000, 0x3f17606f376133c76200600600071034272b6ed72c6ef6f26f13f10000023df7253523bb75b0063f076275d76175e76075f3f000072536d3fe0063f343e05734b36c0b20eb39d3f000000272536a3f000637900075a3f336d053006000001725, 0x6ed0000274244220281573573cc0000023f372536d3f037305743e3793fe0013df3523bb6e96eb0063cc35f16f1cf3a53da1ef1eb4394060cb02923d42537f1580b23ad3a039e0b10060003bb75a76375b7113427136e975d76471575e71675f, 0x14d16f3b06f100037c3ad0b16ef0000023fe0011cf0063f372536d3f037305743e3490e739d3423723df3523bb0420403a543a16f1ea3dc14d3b71471573823c03cb0ea6ed6ed00072536a3733723523fe0b340223c3cc4053bd0d00401cf3ed, 0x6ed1ea6ef3dd4391e96ed0001ea0ce3896ef0003a743b0b11e93893db1ce6ed0000010023fe0063f372536d3f037305743e3490e739d0b23793523bb6ed4066f102923d3814251586ef14d3b437a0ce3b40000e705740602923d3814251586ef, 0x1ea3a73f00003790017163bb75a7117157133df0003793bb3b40006e870f33b3790000cb0e50ae3e40060000017160020007253523bb3df00100236d3fe3f33793f037237305743e0063423490e739d0b23b43be02923d42580e1586ed001000, 0x73c0527300520006f970f71075a73c0e673070f0006e973f7306eb7417420063f038c1471cb1e93a67300006e973f6eb7410af7423e50cc7300006f97107393f37160003797126f20003791476f10006e86e96eb3f06ec6f06ee3f30001cc148, 0x3dd14d80c0004014028157400006ff70070273e00037915773c0006f96fd6fe0003426fa6fb33b6fe6fd6fd00073973d73e73573500073973d73a6e80e673b7307350006f97117320007396f96f900071670f0523486f90003796f971073975a, 0x23a3c181381681743e70443d70681981a71b7083ff3a870a1d170b3ac70c14981b0006f974681a0000013b43df23a1cc3830b10af8187096fe7007027047067088190006f934981800037916e8170001700e83778160003ba3b980c8130003de, 0x6f936c82500042342182138e1d18220b282338f0298240006f934b8230006f936d8220003fc3fe23b82100081c23e42142381f82000081d81e02581f0006f937281e0006f937481d0006f936b81c0003826fe6ff23973c73e3de3dd74038c, 0x82d0007393487356fd6ff02736634b36c82b23d3fe0b423f38182c00036c1d123d3fe82b0006f27326eb8266fe7017033b481839c70938d82782839002782970770582a00040c40d0d182900072581023c4258280006f98108270003796e9826, 0x73538f7396fd6ff33b3bb34237536637336c02882d82e1d10253fe3901cf0b239b82982f03e1ef4394060411e90eb3c005644142c0e882d0003663754073a50530eb14d44035b05616e3d282f00036d36c1d182e0003683dc0251cf3813fe0b4, 0x23e1e94153690000eb82f4070e816e03e3e03580b183200082d82c4227393487356fd6ff33b3bb34936a7450b00b13fe40235823e16e42682f83044215a3be4061cf16d3b70423dc14d3a58310003f882f83000005505744182f00082c422348, 0x3698100253fd36d0b436900082c34873538f82973933b3bb6fd6ff70170370570770936936d0b40b03fd36900082c34873538f82973933b3bb6fd6ff70170370570770982d34283240604204040743a0530ce4403e042c16d0b00563573fe369, 0x33b02815782c35782d23900183100015816e3c182d00034836970f33b02815735e82c0006e833b33b00034873973533b6fd3bb6ff82c38f42282d36934c39d39002534936a23b0b13fe3580b216e83036900082c42234873538f7396fd6ff831, 0x36636835d35b14d83600034836970f37383402736a83537636d02823b42483500036934872500135237382d0273580b13490e63c182f44223c0e542434d02883500037302733b83342623902815735783400015823a35883300034836970f, 0x33b23d23f4000af34234c1cb1473a60411e93ec43603e3ec00083534836970f33b00182d83602582c42402736c23d23f3fe82c00036934870f33b00182d37636883634c36d33f0280276e94246eb3f123b1593fd6f31d16f53d96f76f8836, 0x283cb3ec35515d33f3b50253b500002783636934870f33b82c8333750283cb3c183533f3b515b35523d23f4000af3421cb1473ac3b500037533b83703e3a53b223f0413703b50af1473423b50004044101700413af83700035b15b15d3b8836, 0x83335800172b3ec3ba3b914d36682c0273b500038114d00139842742423c3fc3fd3be3801730b241e39d0e582c00033b16d3c040814734272c0cb3ec00034836970f33b82c8333b54262390281573573b500036934870f33b82c833835027375, 0x36934870f33b00182d3b93ba35e3b502715b36636c82b23d3dc3bf3fe3fc3a31ed1737180414310e58390008373fe3fc0b40b039e83800014d1cf3dc83700036c3fd02723c42483500042642715d82c00083134836970f33b3b5381427398158, 0x44136d0b20e602583239b81200034836970f83133b00182d3583ba3b982c8353b58388378393fe3fc0b40b081281200036934870f33b00182d3ba8313b982c3583b583942423c3fc3fd36a8373663be3801730b20b441e36d0e583239b839000, 0x1e90417064384367080cd7098320003b583134836970f33b00172b82d35881216d3ec3c01473420e63c14434428350eb39e3960b123d3fc81200036934870f33b00182d3583b58313ba3b982c8358123660274243be38023c1730550b43fc36a, 0x4206e80e543634004170f00071f3427206e80cc0cb34139a1586e800015716d4203b50007163583411cc0af34237000034836970f33b8313b58128348334274263cb02737583682d8320af37023f23d40036900033b3426fd1cb1477003a6702, 0x36971633b02815735e72200071633b14815834273b73a72100036971633b37014870f71115871270f00036933b72414871171f34271272183471372271572371716e7194093b571a71c1ec14a3b170f02823935770f00033b7117123b5409342, 0xce34973681481200016d1473c072400034136971670f72b00133b7113427120e672c0cc72272335b16d0563b64300417230004084420414303b305517135b35b00036971633b71171272234170f0013420e637537635e02782f16d41c723000, 0x43a3823c015b0564243c73e123c14d36a3c902515934c36d3a23a80cd00439b00400033b6eb6e972b00172e3e772f23d73142473323c73436a73683100071633b6eb6e972172b0013b61ea72e72f7317337348123e641023c8140007217161ec, 0x136971633b7213583417236eb6e900402872237537635e02716d38f42223c3fc3fd36a23e0b23f539b0530e844300400036972172370f00171633b72435e00400400036971672135870f83533b7236eb6e93413ba3b98140418311ea1e93b3, 0x83672200036971633b70f7236eb6e96fd34135800102872237537635e70102716d14770338f4228313fd1ce0b13637090253908297057077220007168311ce0b136339b0250b23903fe7188310003fc36a23e0b23f539b0530e844383100070f, 0x3693760eb05344036900039734f0273690003c17164093970eb39f3990e923b3f63e11ce0cf35f40f03f33b00036971633b70f00172b00472214816e34240972c0cc72302837537602782f41d00400042039a0e5723000004722427426027, 0x283690013bb23915735736900002800416e3c14097161487113427123b53403570e523923e44344272b3fe3fc72c0cc0cb33b02737336c03f23f3b135c36900072b72c4090cc42539923e36b02841f3400cb0e536903f42e05316f35c35c, 0xea3f623c38d4220b002739036c23f3690003797393bb71271173d7306fd6ff3fc3fe0044423d76ea3d23f63e123c1ee42270f0273737220001474224213a61cb6eb6e938d75c41023e3fe3fc36b0b002739036c23f70f00037916d1473d7375, 0x7306fd6ff72242415a02635337335974523c82f8303d483141c0567390003d23f61cf8310007396fd6ff00402737336c02623d38d3fe3fc0b023f39072200037902836972115873973d7123bb71116e7306fd6ff37534035723e3fe3fc3cd722, 0x42602771675a0017633bb3733df1483c13cb0541471cb43d3573a60561e941976402583234c36900037916e3c140942071614816d37334236103f7230e50cc3404364370411ed3b13d814a71600037936900472115873973d7123bb71116e724, 0x42340b05582723b8213f87458170293a73ab3ad3be1ea14d80c3dc1d08300006f273282a0b173942140b23c3834121ea73900082a6f27326eb8263b436902742223c71623e3fe8210b03907390003797243ba3b982c716000379004369739427, 0x3a76f27326eb8261ea8343900b08224003ad23e80c1e94134150428360003a71ea6eb82682723b8217453ad23e80c1e91d04133dc04214d3e33be0578340006f27326eb82640c43643803f0427458320008253fd7396f27326eb8263b4405421, 0x3790410d03403471477500006f23b47327508306ff1cb8386fe73574c0ae38c83983a74c0003793f083a0006f974a83900037974f8380006f27323b48253fd6eb8266fe7017037398303690040273a73ab832705836707818709830000422, 0x82c84400073c84284300037972484200037914882d8410006f93428400003a63e46f183e38283f00073c83d3b483e00037916d83d0007356f273282002838e4214238243fd74c82775083b81843b4390ce83c0006f983083b0000400cf34b830, 0x8403a64013ff8198413ba3aa1cc80c1e923a3c139b39c81881d8471ee0cf0d03643dc3e237705484871b3ce8490003791493ba82d14a84800043643803e84700040135784540505671b3f78460000288448358450006f98358350003b93ba, 0x83c7350280418243fd8460b184900081870939c6fe4013ff81984638d6ff7018278288257033900278297077058460004013ff81984084184335784623a8498443f702871b4058460004013ff8198408413a635723a844849056041028405849, 0x6f273283f84981c84b84d81d82b23d3fd0b123c38684f1cd81383e3f73f905782b0006f23b473281784e3c184f00037914884e00073542238d23d0b13fd84d00084b81d81f42202982b84c0006f982b82b00042142381f84b0006f934a84a000, 0x81c02742142382183f00084a38e02783f0006f27326eb8261d18243fe23d83c0006f27323b43dd3de34738238c7356fe81b70170383c83f74084981e84a81c84c39082b38f0b28293fd7050b170770982b00038c73581b3de3dd34738283c740, 0xaf8406fe1cb1cc6ff23a2393cb84d00084d8406fe1cc6ff38323a84d0000ae84d1cc7326f223a23939a84d0000ae38338c23a1cb72071f84d0006f971f71f00082b6f27323b40b384a38e23e3698428138490006f27326eb82683c82583f0b3, 0x7017033b40b18187098273908297057078490006f27326eb82682b3dd3de83f42284985085381583f0003fd6f27326eb82685081c8213cd74c4233907500040b08528530006f985185200034939c0cf43943b03f8510003fe40084d85000084d, 0x3dd3de82483c3fd8250b139b38d81870982a23c81d81c84f7160b381383e3e40d08477057078240006f27326eb8263b43dd3de38f8493fc3fd8548240b284a39b36981337583d8427473f523e8240006f936a8540004226f27326eb82638f6fe, 0x74874800037974182a0006f27323b43dd3de6eb82683f74082438382a3fd82523c42242138d02781d84c3900b083c83d3f73f90578240003aa3ac80c83c0006f27326eb8261d183c3fe38f0b21cf38782a0006f27326eb8266fe70170382b3b4, 0x84c0cc0af3a77408552393cb8560003791588550003b43df3f338323a74038c0ae84c00082482b84381383f00037982d82b0006f23b473282b8246ff6fe82a00682400074282a83974882674974b73f6ec83c6ee6f082a0006f973d83c0006f9, 0x23a85c0003798333cb14837085b0006f985a75737275700043643775704037385a0006f97558590003797528580006f976d76d00037976a76a0003797677670006f97637630008248563df82b85781373c8560003823c00e585700082482a83f, 0x15885c23a3a43a914b8310003791481ec1cc3db4003a914b3ab23f1d13c98310003a73dd3cb3c038203f0264040548310ea39d39b0e73fa8153ab3f880c1713b88150006f98314413f87448310003dd85c3ab80c14b3b885d0008151cf4003fe, 0x85684083f6fe73e70482483974d83875185875385975675781b81373c85b3cb23a85d7403a781581e8188310ce38785c0008310b38310006f93790ae3426fd1cb6ff2393c00ea3e10d083043943b41385b85103f0ce3730273bd8313833dd, 0x83f81783c00037973083f0006f973a73a0000ae0cb0063a63b43df3f36f181382400082417000182b83f81384073c8578130008248568406fe83f73e76370476576776876976a76b76d85c8553cb3c173c2397408193a817043e76e43d81a170, 0x38339a84e7323df6f28172393f841b8250557300003b17504364051e90563d73d70006fe6ff3fd3530b202538f82223f6f00006f96ec6ee0003796e96eb7306ec73d6ee3f36f03c182d37500623a37d3a70cc6ec00039585573a83c3b438e73b, 0x3698556f23b442142373281715a6ee6fe6ff8216f037523c23b4023750008556f27327213b48173756ee36942115a4230b33403773d76f023c3e57300ce37500036983c0b33a00b27308557213b442134838c8170261d03f83bd81a730000369, 0x85a1ec03f0cd3633e30560e743d85e0006f937237304085c00082d42523b81f41b3c140283f1cc3b53df8560003793b53b50003573ac0561593f94423b717383f00042523b41b82782273081a02941d82d0006f937373000084e3753833d7000, 0x3f844140742b1717163b802615d4243550003533a203f85f0003796f93423f043743604034b83039d0d139b85c6fd6ff85b3e385e74371640402685e0003bb3f375a3c03821cc3f03a735840040274a0b374d39d39b34a74f751752753755756, 0x23b83f0b334005642044223981a82785e00037f3958308300008501d03f883000023984d3820ae39b3f83f800084084e3553a70ce3f80003796f93423f043643785c1cc3a76fd6ff85b04083034b39d39b0d185e3cd0b485f3e035572d743, 0x4090018213fd8543b50b30b223f0253403a039e3800560ce1d14433e03460e785600082d42581f41b8500b38308228540258560002394203820561cb3403df3b583000042581f41b3c123b82d85685023942005683085e0b33b53473df1cb82d, 0x6ee3da7440006f982e82e0006f974474400082d3ff42581f41b3c14203fb44273c1cc81a05583f0258608611d18620006f93628610006f93618600000560ea3573473b56f13df85e00042581f41b8562398304200ea85600085682d42581f41b, 0x1cb8403f800082d42581f41b3ff83f86205636e35702573c37142623f37100082d3ff74437f42581f41b0018218543b51cf02583f3a823f15938033f0b483f00082d42581f41b8563ff85e3f544344286281a0550e900182102574434582e1cf, 0x3b93ba15d41d0550e98238560007443c14093953910ce40482d3e672c0b13cd39d3fa0e783f0000cc1ea84082d0006f972b74400041b4253c140981f82d74437f3953713f80018213fd3b51cf1d03db1ec3a215914a3ba3710003c18303f80ae, 0x35c00072b72c4090cc35c81037e3bc8630e70b04414433e33fe0e51cf23e3a03950d10e93e235c0003a10e544305316f33f8630006f935f35f00041b42534137d3b90b30ea15d3fc3fe44344233b33b00039741d0e986200041b4253c184084e, 0x3f833b0003713c14090017443b583f8568266ee72c3f10cc72333b3ba3b714a35f3d83d935c33b0006f337737e0cb1ec3b13b700041b40974472c0cc8620017236ee4253c133b15d3b714a3d935f3d835c33b00035c3fc3fd1cf35c0006f935c, 0x37141b4093f885e4203e43fb44273c81a0550e93578560410af40e34f03f3f800033b3713c140937f39539182d0ce40e4370401ed35c3451cc3f33b739d3f80004014020b43b70006f935c35c0000401ed36135c00041b33b2398304200ea395, 0x71b7360ce7377388560006f97318300007443c14093ac41d8620e982d39272c0ce8403e684e0b13ae3f80000298250b223f33e3ac15d3ac00037141b40933b3f800174483f3b585e3573a685644204172c81a0550e940e0cc03f34f33b00033b, 0x14a1ce3a885e0006f97157150003797137130000ea0d044340e0531ec3bc85600042039a0ea83f00033b81e81d37141b42500183f81c3b53f80b38568623a00290b28253f80007440013c140982d72c72e84084e72f3b93ba83015d73341d734, 0x6f93423823f01cc3a71ec43643785c35534a3740d083f3550006f94394100cf02534b41504283f0003f833b81e81d37141b3c140939583f23985673c41b0003a68563a03a137d3b784e73271371585e3df71771c86271a856000379719862000, 0x1eb0ce3870ea85614980c85f3ab37a0090b24000090003793ba37c72470442b43d0e78560003793c08563ba3b886472417237c7044283d20e84280003793ba3b872417270442843f0e78640003793de14980c3b93b072485c704436856000379, 0x7024020af1ce38c7020003a23771cd0b038a7020006f93603600003ae8442397000001cc0af8404280004093c141b82d8393f83713b573c3df74b84e6f13c40093550006f96fd3423c03826ff70085b7023553de3cb3dd23a3a781534985d428, 0x42870084e7198402390ae8153934100ce33b0003c140942084484e8403df3600e58571ee39340e0ce8150003a681e84e7328403df3607130af7153fb7170e586271a71c1ec14a40e7021ee7190003798576e93a23776f33f123971771971a71c, 0x41b43a0cd03e34c4030000d01ee38741b00035581e6f23b484f7328177218133d73481e93f83d70003796f970f3f80003483c10263d700035584b85533b38381784e3df37100036983c3d73753df84f33b8173550003c140937133b3f841b355, 0x7137153df71771a86273d00037915716d3c04081ee71900035581e6f284f3d773272182a8133486fe84a4036ff3a070f3d700081e81d8470cf81c3e80b270f0003796f940340300038302670f1e940a03f40340300073d1e940374274173f38d, 0x3868210cb43b4390cc03f34100485542583c0000018408577326f273c35f3db81534638a0e53d03d505383c00081c3fe0011d18253e23a414d33f3ba82f81781500023e36981c74200072184f84e73f2393b785e74100035f73d71c73f000732, 0x290420cd40f41f00004203e4394370cb85d00000185774472c37e3868280cb23e3a685b0003ee4010cc85681737837d0b38560003fa4430b00e53868560001730573ba81d85581736933b84b00074484072c7326f235f3fc3fe81c83c0b037e, 0x3d04434394330540e603e35135100037b38a14d37b0000017326f284085773c3db3d883c1cf8253e23a484b14b3fd74472c35f85685b0b00b18223e385d37d34085581741f8100006f941f41f00044144341f05681036b37437e1cf0b036c3e3, 0x44244305305734f0eb3990253bc4041ec34f0008240cb7423a683c00085538384e3df8408177233553607193713a03a17417423b73a685e1ee3d93511ed8100007440013db73284035f3d86f272c85773c83c1cf8253e23a484b81037b0e50cb, 0x3776f385600073c81784185582b33b40923e36982d72136085e1cf3d98100003fb0e53a03a13b772100035581e81d37185538384e8403df3608177197234098100e544244383c34f05703f8604371ed34f00034134872184e3df81740981e81d, 0x7a97b700080131f7b600076f7f57f77f979e61179f31f3186337b40008027a76117b47b677776f7707757727a70008027b561162f7897b47877777717757737b60008027857847b500080262f7787b40007a77b46117b57b864b7b67b77a7000, 0x2a75ca86c0007a72ab86b0007a72dd86a0007a73088690007a731f8680006336248668670007a733486600076f8648650007a78027fe7f57f67ff7b47b685b8640007b776f7f56157f77b87f97fc7fa85b0007fd3267b800076f7707727a8774, 0x5c986f0002c12c286d86e0006b56b432586d0008687dd7dd00086986a86b8667c56507867b528d2ec2b95c47dd0007a72ab86c33428c2e86972a73065e37c50006402e82e800064028c28c0007c57dd6406400007a72ab3082dd3346242d8306, 0x2a02a00007a72f22f20003791a61a60001501648758760002a73062d85c78750003791641640003791501500003791a01a00006d46d38738740006e76e633a8730002a13022d232686f8708718720008027b98710006447ba8700002d83062a7, 0x86786c32d6bd8770008657b58678558174097dd7866e76e661586e8728741a02d35fa8760002d88765fa5555fa0008178552a73061a68772935fa2f230060c5fa0007a73003000007a72932930002d83062a78755d92f22a05fa8770007a7, 0x31b6a387b00064b6447c77c87ca87964231131664965032687a0006403163160006403113110003103156548790006403153150006403103100007a77c66258780003273356167c60006407c678e0007a778e78c0007a776f7b578878c78a788, 0x8026417d57fb7d68800007d66837d600031068668431176f7b77f57f77f97fa7b47fb7fc7b87fb00064466387787b87d87e87f00080264187e00076f3158796546a568531231e87c87d00080263787c00064478878c78f78e76f64b30f87887a, 0x31e88800080263688700087e64230f88600076f88465378e87d87e88500065376f6530007c768388400076f88065262e87b88288300032732e62569831488200076f64b65188068365231488162e67a31162e0007a7326334662615311881000, 0x6155f000064488587d88188688b6d46d32922f187386b8695f05f000087e87b78e64478878c78f7c788788b68831c88b00087e78e64478878c78f7c78876df6a488888a30f64288b00076f64b64431131688988a000649650326889000688689, 0x88c6d46d387488d86c10788e6545f000080288e88e0006533106366a431c88e0001a408012044d88d0006446538818678558173b53a61a032766387787b6a488062931d25318527453088c0006af6b118d87f00086764487f3278835f086c32d, 0x8857c55e600064465387f31167a8892b11852b254d88f0003791981980006c36c432c88c0007a73082dd2ab2fb2c929a5c82dd0006448662a13022d28813268856bd32e86f6dc8760008558173b53a63b78658766445f06af6536b187f06a881, 0x6c46c32b12b207919b55654e49218532a8808906746696223133283336232b10008027fb89000087664488565331669732d6bd8697c57c50007a77c688f0006442e828c8558174096d46d387486b86a8692dd5e65c088c8831982ca88f88a316, 0x1af4920007a71ac1ac0003791ac1ac0002e828c85581740981e81d84764476f8765e61a02d332788f6637c588a3116af6b187f8892b16e76e63213252b265487e3102b100068267c30f2b200081d81e06a31185581740984786b86a8692dd5c0, 0x8910006bd68d29f2ff5f35f30003272f72995f32f700016a0e14dc7c500037916a16a0008558174092d31a08717868707b53275e66bd2ba1832fb29a54e18c1501645f318300037918c18c0003791831830007a766364a3205e60001ac6e76e6, 0x5c74dc55530018c6b318d2f75f38918926be6bf64578e7c731129e6620322ff0320003e25c55de1dc2ae55d1f61b28935aa0320bf55b45c1e70320000a51255aa5aa0008026188930006401b21b20006401f61f60008026178920003293306c6, 0x5c31e70000bf6e76e686e1dc8717868707b58892b92ec6021dc00086f6dc7c52d960c1dc0002c12942f35c60bf00085584e3df8174094427dd6e76e686e2e828c41d14a3d98408103b583c8741a02d31835fa6976dc7c52942f33161a62d960c, 0x6373126020008027fb31031131b6885f30008027a76e26e06956223157b764b6cf67231068368556031b31a31278e6596236323203366636123305aa0007c72f77c95600006567ca2f70002ae21c56029e0000bf8717868707b58892b92ec28d, 0x1a05e21d555e29e13e5aa12502149d0210007a76956223156c96e06e25aa3346335f356078e88031b60268731a5aa0007a78026e26e06956223156c95aa3346335f356078e88031b64d64632b6d86da3256b16b33206586bd33061732732e678, 0x84e3df8173b574174281e81d84784081c8103aa36083c8263f185614a3d914b8253403fd41f0573e20d13b241d44233d3a64095f028c2e82b17dd4926e76e608986e12d0322a13022d20bf5be86d18c1dc2f21e786f6dc7c51a62d95e04dc555, 0x62f78e8707bb7c97bc7bd7bf7c17c32f731555e6b46b23147c433032061649d00076f31631f7f585b7f655e00030d31068668431176f7b73197f57fe7b962f7f77ff8707f97b67fa6157fc7b849d00067d6823112b100037e3bc0e7032000855, 0x78b78a6c900031b0208804831796020006b26b425c5e20006d66e06a83211276ad29e0006dc6e66e786d84e14a3d93df8174095be5e21d52b429e87e8802b15f02531852bc6a851b25c1d500031b49d5f000030d49d6837d676f7b73197d57b9, 0x1a62d95c92f24dc5551a01d504529e27a02053a4835e260216032568278b7f16ad7dd3117ed31a6830200007ee7ef7ed00065c3116876853197dd0008027ed78b0001a63197b531b60288078f61678a3306646020006c978c78a0007a7786787, 0x8691d51600002a73062d85ca1d50008558174096e76e687486e1a02d35fa16000084e3df8178553b584083c3407418263f185614a3d941f05741d4420327423a63b74098662a13022d24926e76e60bf86f08986e12d86d8676dc7c51dc18c28c, 0x85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b8253403fd41f0573e20d13b241d4090c52d96dc6e26e31ac1dc1aa6aa4dc2aa0fe5120c50007a70fe0fe0007a73201dc00016086b86a, 0x3fd8263f185614a3d941f05302142c7423aa14b8250573e20d13b241d4423a63b74090201608676978682942f32c13164926e76e68746dc0c512d1a02d31a67c55555c760f18c2aa2356b36e054153f18d27464c69931b26f2b10200003d734f, 0x85614a3d941f0574427423a60207867b50c516086b86a8698686502b92ec28d5c40200000c58558174096e76e687486e1831600002a13022d21e70c50003d734f35581d81e85538384e3df8173b537184084772383c3403a03a174136081c810, 0x31d1a01980007866a487d1a000088787e64931131d61b6426df17924b3331831980006c469061d19831352668b2691830007767771600003d785538384e3df8173b537184035581e81d34f84772383c3a03a174181c8108253403603fd8263f1, 0x88b2aa89087d3102b16b187f65467778e06a31710751288d87c67931a19800080263551200076f7c77c88797ca6af2b10006af6b03152aa00088576f7b531186731d6a46dd6df1a03241a787e6426d72b424b17927a2da51926f000697650198, 0x7ca6536b187f31106a60287e78e8827c86c46c368467466911519b0fb3284d267918819800076f89031065467710788d6cb6795fa31a6e06020001aa08412744e5fa00065277c53a0007a777b5260007a777926f00076f7b56443b788519826f, 0x87e87d3106b16543250200006448768743276bd6636e776f77177377516026f87732d52669753a3166536b131132167c60f7760006d66dc31b60f00064476f7717737751608558173b53a687640986b86a8692dd19826f86c1d552669753a316]
private def c_0_1 : List Nat := [0x6201980008027b70210003d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b8253403fd41f0573e20d13b244233d0533a602142c02064476f8761986e76e687432766377688587b, 0x6e633885b32e6dc6d732d31d66285b0006e63386bd6b832d32a6336473110fb1884d585b0008027a87ff00002164b77b7a93107ef0008027747a90007a86727707a977277477400080262777b00002164b19886b86a8698681d5697779000802, 0x4926e76e687487312d3256736d033885b7a87aa7ab7ac7ae7b07b33296b832a66689331085b0007b27b17b30008026267b20007a77b07b00008027ae7ae0007a77ab7ab00079b61164479c79d7a87aa7ab7ac7ae7b06176647b17b27b37a8000, 0x3a67796e76e612d40902164b86e8408103aa83c8263f185614a3d914b0d13b249219814d3b77ef87385b6d06a02123382a52942f35755da8752d16336dc7c53161a62d95c76b355b23518c1bb52118c0006d755b1a655b0007ef02164b1987ff, 0x3fd41f0573e20d13b203281f41d44233d3a67794926e76e608918c6838846852ae18506478e48f87e28b18c00067d7c728b78e87e2ae00012b2ae21c23528b0001bb0f31f64e12350006400f30f300064028b1bb00084e3df8558173b5741742, 0x2167133981e68581d68306481c36048f55107b1d72d14921c31d70006f94b34920006f94c72d100014b33d81d4926e76e608928b48f2ae00002185584e3df8173b574174281e81d84784081c8103aa36083c8263f185614a3d914b825340, 0x11e1206d02ae00002119874285584e3df8173b581e81d84784081c8103aa36083c8263f185614a3d914b3fd8253a634040967168388468518406478e87e2ae86b86a8693391d56e567d2531d71ad63048f31a6e31d700088061231b33066348f, 0x3a63b787e63e61330f24b32c6895513112dd18318300087e64218317918300002166787e77b4c71206840fb18806844a55100079b61966730e4c70000801a40f33106604b332c3116672dd61d17c05f4454b300065a65c06e10719088d4b3000, 0x8026285750007ef0fb1fc2911880684b35516d055b0000801a412044a5510002a54b34b300021211e4e34b300002164b8687ef2ae7b58558173b53a66731a408033a4b387e61318378f32c78a5511830007ef0216730801a464b8688558173b5, 0x642a608033a55163e67f0920ed1f61bb01e2d14df1c31c56ce4ff33630f63048f31a6e301e00002101e2a52d16ce23201e0006400ed0ed0007ef87e63e30e30f57567f5510fb63e0005756d030e2a621287e5da2a60000f31f61bb4df5da000, 0x640f95511830003d785538384e3df8173b584072337135581e81d34f84783c3a03a17417423a686a86b02019881c8108253403603fd8263f185614a3d941f0574428691d53aa14b33d3b741d3e20d13b218c1d77ef2ae02103218355b684184, 0x3a686b86901e6e53396d06ce0a966132c3287a86c12dd01e0007ef02164b05755b6841840641835513860920d521d0a91bb87e7e31c31c57e47e532c7e60a900061466130e1c50004c766632c1c30008027e01bb00028b2355b40a90a9000184, 0x41d44233d3b702002118c1d77ef2ae01e8736732a655b68401e0000203713553d734f85538384e3df8408177233b581e81d84783c3a03a17417423b781c8108253403603fd8263f185614a3d941f05744241d3aa14b3e20d13b218c1d77ef33d, 0x7ef0212122a55da49287e0a94df45300b00b0006401f10a90005756d030e2122a587e5da0200003d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b8253403fd41f0573e20d13b2, 0x8253403fd41f0573e20d13b241d44233d0323a63b719802164b7ef55b1dc2ae6841840640200805510920ed2d100b6ce23227465169d0a93156b42942f32c131687563386800b0003d785538384e3df84081772337187e88630f28c4ff0a9000, 0x2c18751f10008021d71d70006446113201d700081e81d78687d2aa6b187f49606a18c00011e1206d20d50007a733502000001e3d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b, 0x13e5da2a11522a501d18c28b2351dc69d6a231601d0003791521520007b502014b81d13e2126d208018c23528b1dc69d3153166b413e00031081d8796546b187f49606e28b00086786c2326152350000208721f123200032d6441d76a22942f3, 0x14a3d914b8253403fd41f0573e20d13b233d6d41a45510fb0ed0a91796883110a900087e78e7c87b50208558173b56d21a45510fb0ed1c388113e17988a6af7ca18c00087e6424cc1791790000201dc78669d6a223531613e0007b502014b33d, 0x4c76b56a86e06d648f3210a900033332c63269631348f0007a733532028b65131b2a60007a733532069828b00064476f8816837c71790003d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f1856, 0x65118c00001e0203d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b8253403fd41f0573e20d13b241d44233d3a601d87e78e18c2a50a98663022d21790c58810bf86f1dc2a6893, 0x3a174174281c8103aa3608263f185614a3d914b33d01e00b0200d58253403fd41f0573e20d13b24423a61840640a976f86418c48f3110c567a0a90007a748f48f0008027b776f32033580869880631931b80463530f48f00002076f28b1dc319, 0x3aa3608263f185614a3d914b8253403fd41f0573e20d13b241d44233d3a60a98901bb4926840fb1fc2911880685514b36d20a900002076f18c7e10c50fb1880686d45514920003713d785538384e8403df8173b535581e81d34f84772383c3a0, 0xd13b24423a600b0200a96d38662a13022d28816441d728b0c50bf69f1a623586f6b53115aa19010706e5fa4d86da32529e6e42a632165700b00001e00b0203d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c810, 0x88478e87e2aa32249249600076f88488578e26f0a952677e77d49200061263078277f7807810a900001e3d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b8253403fd41f0573e2, 0x25378e87e6305120f31f62802351a62d952451e1c82bc42c2e857d0e14ec4ea1832126d21830007a72de2de00002049681e81d6d369f4cc68388418406478e87e3156b319006e48948900076f18c0c54cc0001dc76f64b1d7771773775160683, 0x8173b574181e81d84784081c8103fd82502048918388068378e18c79f4cc5604ec6a255b1830008024ff55b00076f7707727b777555e77762f7784ff00080279e4ec0000200d549669865185584e3df8174098472de1ac14a3d98407c718431b, 0x67168388418406478e87e7b22127a92a50fd1a155e44a0a04742535b465100b0007a757d5b40008023357b764b62632033764a61232957d00081d81e07c55e0008027746283122a50002ae2122a55da21200049684e36014a3d914b33d8553df, 0x2118c48f79f4cc0208804ec6a278e55b5600a000001e3d734f85538384e3df8408177233713b535581e81d84783c3a03a174174281c8103aa3608263f185614a3d914b8253403fd41f0573e20d13b241d44233d0533a63b700b49618302164b, 0x65532e23588c3113162dd6806af33a3216e413e0000206d36d40a078613e86823531168033a67e0fb1fc2914b313e00002076f4cc1dc6a265186818318300002186418c79f48f2ba3114ec6626868892c929a2912942c15ce183000496685687, 0x6d36d408012069765031131d2356dd6df8871a70841274501a600078e8558174090a01830203b569813e8662a13022d21791e70bf2351a686f6b46b53111071906804d886d29e6e42a632165713e0000206986517b50a06d46a26d313e64487b, 0x78e13e1dc1d71796556d46d31a412008001d1a629e2353166af3133148825da88c01d0007a75da5da0003265da7c65da00032d5da5da0006d36cd6d432e61c61e32c5da00088b88731186764231d3146dd6df6b01a708419006e49429e000020, 0x66766188c33a2dd6e413e0008558173b53a60a01ac3b740981e81d0201837b501d87e88013e1dc7862a66512356301852533112805338668686a201d0003106446552aa65488118d06a1076d46d388d13e0008558174090a018302014b33d81d, 0x6e88d13e0006b464786832c6e41c533a5330003156b48682942f32c13168756331ac00069869d32e31588c6b41853161a600032d18363318500078731f7891830000a031089013e65169869d31b31563064733632c66113e000337612328329, 0x1dc13e1bb2125337e46b47e38682942f32c10fb1fc2918754b36336ce31168033a3366e400b00010719006e88d5330006b56b38682942f32c131687563321200002164b1dc7b56730a07ef1988903102126ce13e1c31a63371ac6b3533107190, 0x37972813e0006f972a01e00084073b01d00037135581d81e3d785534f38384784e8403df3608268173b572383c3a03a134074181c3f17428108563a68253fd3aa14a3d941f14b05733d44241d3e20d13b201e00b0a001d19802164b7ef673, 0x34f3b481f8210b238e39d39b02823e0b40d13573e383d0e74403aa0003e240635537100035523f8223fe02973023d02542135500073a01d01e13e29134f42539023d3fc3fe71835500037972734f0006f972629100013e1fc13e0003797291fc, 0x3837071e94390ce81870935500073a01d01e13e29134f3aa8210b239d0b40d10eb3e33b20003900d10eb4073aa00073a01d01e13e29134f35538f42284f3b47163713aa4253908290b40d13fe41623e1ea3ef8131e937100073a01d01e13e291, 0x8131e91cb3a63d700082484083a6f18133b200073a01d01e13e29134f3aa23b8220570423e33aa00042235584f73a01d3b47163e84141ea8131e93ed85380f37100073a01d01e13e29134f6fe7017033b435542238f3713b241440c1ea705813, 0x3793403fe36b00105662616e1584424090551710cc36c33e3a10b436c0003b937d1710e64426260003791ee4b36eb7506e93cd5fa0003da3d81cd4b300074843643884781e3ef7493e78180b30cd39d41f0008310ae39b39d0cd3ef0003b283a, 0x17113424b371214c36c0e51583ba3b91713614311580004b317114b3d93be1cd36236133e36100015d02780e33e00037916e1583694424350551710cc33e3950e91580003793fe3fc36b5fa3e73a31e97113424b37120cb14c36c3e15fa000, 0x6ea3cd0ea44216e3b93ba4403a33be15b15d41163e3413660e833e39c34c0d163e00037900116e3b93ba3fe3fc36b43505433e74563e0003cd37334b36c3e16ea0ea4404420544350000d00cf3b643903f36c0003793a33e73e15fa3fe3fc36b, 0x3fc36b0013e13e71581476eb3f26e96ea63e34005640843144244002816e3ba37d0e834939c37705416f3584338280d140e34c03e1580003793fe36b3e13fc6ea3cd3a30010ea43144216e3ba3b963e14b14d3dc63e0003790013fe36b3e13fc, 0xb00cd3e33ee00039d80d0d03d13b314b72a00073081e0b33e11580ea05563e3d33e20cb72872900014d40615d7263fc3fe7277280003e240671823f3817270001cf23d3c57260006f963e63e0007460ea43163e0006f91581580003795fa3fe, 0x3bf15d4143a743b40634173b74115923c02635373b00037e40f0cd74100034143a3e34340d07180b484a37885482305514b0543ce73b0003510018438413b93db3ba14d80c6eb8263fd3e23e81731ea3bf43b3ee15d41423c37e40f0b137d72a, 0x6eb82674400173b1ea43772e72f8307337347467188223e303e0cd81873b00085473674600014d3bf15d40643b3a741473b74643a3e34340d07180b484a39b3fc8230e81cf0553ce73b0004063bf74182115923c1cf3a23d10cd71b74600014d, 0x18438413ba3b93db14d6eb8263ee7281733bf15d73b8223fe3e31cf7413d102581a73b0000013518418433db3ba3b980c3ee6eb82672817373b37d38614d3bf15d3d57180b43fc8548231cf3d105581f3bc40f7700ce73b0006f9811770000, 0x7708408181ea0b08138507720b377700038739d1d00b03fe7720007300cb0e54330574400e716f33c77000073000141f00b04272939f7390cb0e543140881a4053e123e73900085473081e8408180cd4391e98131ea3a77391ce73b739000351, 0x6f17783710003ba3b914d7780004228253fd73a01d81f23b82704082274c0424023e943a84973974c0001ea8136f11e93b93ba37d3a63d772973900041f81e85473943a77739f0b37293a33e18501583618131ea7290006f9361361000854001, 0x1d01e13e29134f6fe70170384f3b471642502781d81e82004240141640d1ea7053837070b170974c00082281d3aa0273aa00042142323b23f3fd3aa0003558253fd73a01d01e13e29134f84f42238f3713aa3be74c3908290d14161ea8133ca, 0x82a3716ee0e683a81737d8136f13aa00082a82437100073a01d3b43556ff6fe82a6ee0e683a38335500084f73a01d3b47163553fd8253713aa02942574c0273e23a43e882005715b4013ed3bf3b81e914d8133db1ce3550003713558253fd73a, 0x36100000b34172977f37800141f43a03f3613ea8401ea8133871d07800000cb0e543342e0533ea0003e18503ea81c1583cd8130cb1ea4393613610000b33a33e10ea17174c44005477f00044344217374c00000b3413ed00073a01d3b46ff6fe, 0x1473ba3b982c7a90006fe15c73c7874234126ff23c8217893fd78900084000184273c15c78738e4230250b282238f23f78900037978778700015715c4217870008260cb6eb38c0af7820003ba3b63b91e980c78100000b3783611ea8133871d0, 0x8110e605434834800043044344205305586082e8110004043e023c80e0007326f23df84014c73c8577e10007326f28400af23a3837e00003df8403833c10e67c600043a3b33a77816f13de3dd1ef43b7827897a98420013b423a3dd0003793cb, 0x8293e83e70b23480003a784d6ff84323a35771641202882900042a4290e96260006f934c34c0008407e07493dd0003b33a73dd8403df3483b63b90cb37d3400e64306261710563d436014b3480007c67e03df84043a7e183d3603da3d81eb80e, 0x1ef14b3a41ef0003b33a723a42800639a41237d15c82e00074843684782e7328403626f274971c73d7100007101eb03e36236200043682a1cc34c3e70cd39c39b0d10b23e882e00043a3a734874843684781d3dd82a6fe34c0cd39c39b0d1626, 0x3e084805383d73c81141e44302572d3931ef0006f93ec81100043a3b38403df7e13b63b90cb14b37d8600e604243043217135d0003a743a3487108403df7326f282e3b381d8618221ef1ce1eb3a23e014984835d83d0548111ef0003d93d81d1, 0x116d3ba3b980c3824373e683c1ce36d3fe4023e90b304239d34b0d134b00083c1cd3c915d23b42483c0003db3c414d23b3c983c0001493c915d15942482e0003793f23f20003a743a3487107328403df6f282e7441ef03e35d3da3d81ce3a2, 0x37f00434a00043a03e3a73487101ef01e1fc83a29134f3f23b31ce34b3fc3fd3a23e07890533ba3b91493bf15915d40e40f23e0423578230280b284a36d0006f93793c000900116d3ba3b982e80c34234b3a21ea1ce3a734b0003796f93c0009, 0x1ea3c43db72e14d72f3c973115973373481234103f85f34983c3fe3e98530cd72400039d38a0b38530006f934200171672b3823ec3db3c423c34a3a88490003796f93820013427243b93ba71614d3c915d42423c1593fc3533fd0b30261cf34a, 0x3d102505640e35734023e0ea3fc3fe3cd3de0003443bf3d181f15d80d40f0d10428233440003796f93c43423de1483c938200172b3ec7163ba1598493ae3583a70267241ea3723734364370401480003796f90013427243ba3b980c71672b1ec, 0x74c05436100000b37d3ba3b972978003e34177f41f3613b63de1e93610003b93ba1fc36d14d3db3de0003a743a3487101ef3f236d3db03e01e1fc83a29134f3b31487893ba3b914b3de05317340442d0250423818230d11fc00003e3bf3d5344, 0x4233ec00073a01d8136f101e13e3aa29134f00b3ed37d3b94038547458183617721470b31470006f91471470003793fe3fc36b7127111476eb7503ba6e98510b039023b15d42214700000b37d41f3b93ba34100172978003e3618400cb0e542e, 0x7037057073ec34c8227450b07093ec00073a01d8131e96f13a61473b43aa01e13e29134f6fe7017037057073553ec7090b13580263f83ec00073a01d8136f13b93ba1e93b63a614701e13e3aa29134f73081e8180ce0b14393b133e422836159, 0x8541d00b337f84a23d00442202642d00084f74238e42142337581f40300073a01d8131e96f13a61473b43aa01e13e29134f6fe7017037057073b63ba3ec3fc8541d070970a3dc0ce70b3b170c1493ec0003b43aa73a01d01e13e29134f6fe701, 0x82b70470670872b00000b00174442d8406fe81839c39b84170984f70137570370f7057073750000cc72c42d0003b141015a15a00073a01d8136f13a63aa3553fc85442d1d03403d20563640263f83f800073a01d01e13e3aa29134f3553fc3fd, 0x16eb6f18428268131ea3a73b378915c78785441223c15a00073a01d01e13e3aa29134f3553b48131e96f13a61473ec8174034083f815a3753e523c0b138d14700000b0ce37572b0cc73582a85573f7c61ec3750008406fe81884e6ff73e709, 0x13e3aa29134f35542338e42123c8211596f038e00015c73a01d14784e1ea3a701e13e3aa29134f3553b484215a82075038e72223e4223fc23c15c00073a01d1471ea84e01e13e3aa29134f3b43b643b43c84215a82004083b82339d0d115c000, 0x543ec4414430ea83d37d4030006f97433ec00073a01d14784e1ea3a73f201e13e3aa29134f15c3ba3b938e3ec34a3db3c71ce3f83fd15c00023d15b3fc3a91ce3f80003aa82073a01d01e13e29134f35572223e4223fc23c3ec00073a01d01e, 0x14700015c73a01d14784e1ea3a73f23b43aa01e13e29134f6fe7017037057073558423ba3b943c1ce23c3c443c0008543a870970a82e70b70c43c00073a01d14784e1ea3a701e13e3aa29134f3553b41ce23c3bc37e4214220b17223ed81e84a, 0x42272238e0006eb82674472e73372f83015c0003aa73a01d01e13e29134f6fe7017033b470570715c40385470914783d3f53ec4430540e83ed1470003aa4033fd3fc43c15c73a01d14784e1ea3a701e13e29134f3573ba38e23d02838f84a0b2, 0x1d3b414715c73474642342182740300014773a01d01e13e3aa29134f73074538f42340b02985c40c38f0003553aa73a01d3b414715c73474681e38e23c73001e13e29134f3697220043a740c83285c38f00073a01d01e13e3aa29134f355421, 0x29134f14715c73474638f73740338e40d39002600481d84a70f03e39c73801d00014738e40d73a01d01e13e3aa29134f39040a38d0cd39000038f3aa73a01d3b414715c73474601e13e29134f82742238e81d84a70f02982338e00038f3aa73a, 0x6fa3aa00038e00238f3908131e91cb3a638e00001d3f339000038f39038f0003907153900006f971439000038f73238f0006f271338f00082435537d0e60cc0af3e538e00000b1478170cc40935500001d85514700073a3b401d01e13e3553aa, 0x44281a3d23f61d06fb0000e60af3fb6fa00038e43c6f00003aa4036fe40a40d3d74221e91cb3a643c0003826fe6ff73c23981b84e1cc3ae42200001d84340d00000170473e40a0003796fc4030003aa4033aa0006f96fb4030003aa3aa0006f9, 0x3e503f0526ec7117120064367193ba3b93ae2390ae82c3820261ee4106ec0003790060cc37d3a03a116d4424430eb0060000af35883974b0e682a7326f273f1ec0ce03f81381e33c6fb83d0e53ae84834d3da0561d03f66fb0008130e60af6fa, 0x84e7327137153df84082d74874971742886271a71c1ec14a4363b11ee8577022390e53fb14a00083974b0e60af82a7326f23586fb43643785c6ec3da36004086077883d73c3b56fa4424434080260ae04140439334e005053350005000379, 0x82b14a70400002804105640570300001d23970200001d73c70100001d73f6fc00040338f3aa0023503556fb00001d00b85534e35000083974b7487490e600540934e00082a7326f283974b0e600537585582b4364373b533b85c36914a360005, 0x70500001d6fa70400073c8403df74973f2397046fa0088173ba3b93ae23a7e01ce3973a83f515d84816f3bf6fa0003df3fb4434427e01ce85e3a83f53ba3b900800800037900800800073c2393573a63df8400e57033a081e3600e60af3ae3e5, 0x70b03e3ae1ee1cc23a36403f41441615d70b00038242282a70b83a23938c73570b00082a83a74078270b00082a83e70570335723900174472e72f8307337347467070ea0d00b33e170a00039b39d3cd3e90cd0d143770700081d81e84a8470d0, 0x14a14a00083e8400e534070381d81e3601701700008407488477491ee17073f2393b70af85e37d17000083e82a70a34070b70384185584e81d81e84a3833c18470cf81642a43d0e970a00083e3b93ba82a34070381d81e84a8470cf70f437239, 0x8560cb70b0008408267326f21707443f142d72c70a85634103f0cb3b117000033c6f370a0008401700cc00517000084034137d85f0ae3ae7e01ce17000001d14a14a00074883e70a8403df1700e57493a13402390af0e67033ae3e581e36082b, 0x8188540280cd40e41223c71300084740b81e02871200070c7484364388470cd81e34381802882a7497e023a1ec4127110000cb8401e98131ea83a43a0d173b36d1ce85470c0001703b63a770b84d7e03a81ce1700008408267326f27443f172c, 0x8187120006f27323ba3b982c3a63ae0cb1e96fe8136ff1ea3de85436a23c3c47120003796f93c000900116d3ba3b980c34236a83c1ce4023a77241ea43643785c36a0007116f27327120cb1e96fe8136ff1ea7131fc36d14d3db71100043a81e, 0x70c39f3573ae43884781e73004271171223a40b40c02771400043884773004281e00b8443990280294054060557120003e73e80b27110003573a63ae3b93ba71182c71270c23a7484364388477490cd81870c0006f273271243643884782a0cd, 0x35083974b7017027043a63ae14a3dd0af1ce3703f500870400001d73f23973c6fa3a600817084835705486181e70c0410080003a600b3ae3b93ba37d70c7140cb8401e981383a1ea43a3de7308540421ce3db14d72a0573e272870c00000b37d, 0x6f074840338f6fb3aa00270471a3a73ae71c0ae37d7220000cc42d00574471c0007496fc7143dd84d0af8444274267151ce3707173f53ff05423f7303533f902916f35671a00083d0e537d71700001d3b571500001d23a71400074874982a6fc, 0x72d00001d3aa4030b03e33ec0eb43e84384172f74000001d02673173a00001d72443643704081d81f4070570533e043e0b08438413e972f02673173300037983373100001d7001cc0b138372f0000d182304204081d72e00043743685c724000, 0x4364373aa40373872d39d34c0cf0258230424073ec0573e043e73784384173415c73a72f72d0004364373aa40372e73382372d3e974072d0000b00b43fd74000001d3aa40343743672e73382372473a7403a23e03ec72d42b3c13b58411cc700, 0x115c70f84173475074685235800482870800001d81870939b72d3aa4036fe73e73a72b70684371670823903e3a681d75070800001d73a70084d1cc3a68137501ee81f36441603f70800070670870600043743672d39b39c0cf72d00001d724, 0x73300001d73a84384171672f3ba7002393a81cc3571593834250ce02841681d03e70800001d72d3aa4036fe39b39c81870884743881d34c0d171162673a72b8437008293ba3b91cc03f00436842577815d3c862600001d81839c39b3aa403708, 0x102823915735776600001d85584e3693758133c64126f11cb1ee3a637500001d62672d3aa40373a70876376573376876976a76b74276e7434093c137503f3707080000540e83ed74300074276d7420006f976c742000733767733000379766, 0x7303aa4037003a773c6f13f00ce42638285c3950290d063e34c43f43d0e73f300073c81e82a6f18430093c04293630563f000037936900475a0013bb3df7664267a93f33f01cc74a3a774d74f75175275302775537375603f85a3bb0003793bb, 0x3f03c085c05642a43f43d0570e734c3bb00001d3aa4033f33a78131ec3db4220ce3b93ae8312393ef39d3783c042b14b0560e73ce3ef0006f11cb3ae3f300070881e62672d3aa4033bb4253f31cc8198133536f11593ba3bb00001d81e3bb425, 0x72d3aa40370881e3753bb8433b942923a3a73f33ae0ce8134228312391ec39d3783c03db36314b0567783d13ce0e73bb00001d8433ba81e71672f23935336e15902842542900001d70881e73062672d3aa4033bb23a3a73f38131ec3633ef73c, 0x76885876975376a74e76b75674275774f0ce3a723a4090e843d43e76e81a74f00081870974f00074e85974e0006f975474e00074a83874a00037974e74a00001d23a1cc38372f00084d3aa43c4033bb3f34297080007020093c442900001d626, 0x76b76676600001d76a76600001d84175a0006f072282a81e7243758187083ae72f7540ce75500001d3aa40374f8433b63a76fe81e81872475285484d8293570417540000ce0b13a775200001d3aa4036fe83900176374d73e76574a706733751, 0x7107670003901cc7083ae70000076740338f6fb3aa0023a735870076c6ec76d6ec00005402603f40476d0007323df3da3d86f284817076c00001d7007000006f082a7663ae70876700082a00b14775a84e72b7633c17650e873376e768742769, 0x40374f40d3ba3a73b67547677808131ee3dc7820b17363e03e60e871440973600001d8433b63a73ba75273673415c84d23a1cc3a84098133480e81ee3bc3dc14973600039b37e0d01493777820001cc15c7347460b11ce37e7800003a7438348, 0x84d23a1cc3573a88443c678138302882a0b17053773c60006fc7677016f13823c43b23713bb7670006fc7008133f31cb72f3a60af1e93bb74f73637e3e67670008130ce7244047380e83c17673f315c3e67347373e60000b17143e67670003aa, 0x6ec38f7220003c67016f181384e3907670096ec0006f072282a3bb7557666ec7673ba70070872f3c63a674f3e67877827893c60004364381eb7890008133dc1ee43684703f36878700001d3b63a73ba1cc8133481ee3c63dc1493c60003a73b6, 0x7bb7bc83000079a79902131831982982b00082828b8290008206dc8688280006976dc86682000080279979900080279a79a00074574981b00080d3b981200072280c80d0006fb75a80c0007227347a900072215c76600072240d755000001002, 0xcd23c40f40e02783800039a3a100b3411ef02676d03f3934044430e78360007e17193b383200001d7197190008026357c26350007c08327c00007a77c18320007a77c07c00007be8327be0008027bf8320008027be7be0007a77bd831000870, 0x3f18578113a03a139a83685435f70a83839323c3b783e3da4b31493ad83800014c1d03a383e0007326f28408263f100183d73c74481183670a35f85473081e39a3a13a085715800b7408381493da14c1d03783f90b20573f78380003a53ad0d1, 0x3413f21ea3a71ce3e03a205414943074c36705684f0007106eb82600b34103f43a3a77810cd1ce39c3fd0b484900000b34143643803f3a734871071000000181d6f184384215a40b4364380281eb36784200000183d74400b7328406f282673c, 0x3d96f23ba3b914d7320007326f274400183d73c8118366f200082274400100b3418427328616f21cd8541ef85f84883d73c81183684200082200b3416eb82634c7458423ba3b971084984f8133831e91580263a640e41023e84200071081d00b, 0x35f7456eb82638500084282281d00b3417107326eb15a8263ba3b934c38514d8363f21ea1483673b302814b4123c202615a0008133dc1e91581d03a683600000b71015a3b93ba37d3413db1e93f21583a63891d077f74038538500084200b861, 0x3ba76774400182672c6eb35f35171c8383ed37d74c03f0cb05442e3510007170cc8380007678266eb42d3d977886176c74472c3b635d1ee1ed35135100076774400140d4033d83aa83273242d42d00000171973273200083838573200084215a, 0x5fa4208493ed7323a03a14b33da82284f3ad14970a6f302684270a0007011ce23c3878424244190b20e782541e02984f00074472c0cc3a70b123c84284900074400170181139384200042039a0e64200006f95fa5fa00001d3f13f100042d3b9, 0x8633b985f42870a71a0007017148494281cc00b39a40338f3b23aa00274871a4280008137e06f184900072280d4033aa3513a735871c03f7173a140405472174c8630ae3b985f70a7210004033aa38f00274472c3558263f170183d857811408, 0x3a13b783e00014915938172100080d72171a1ef8493c642871a00080d4033aa35174472c6f676c1703b61490cb1ee38a84900080d4033aa8263f135170a8426f86f36f46f60006f46f66f400072280d7214033aa35171c3ed71703f40405474c, 0x6ff40b6fe83a73538c38c00000b8493b243643884781e73004240c73c3f08403df35f8571eb3da14c3b83b33a31ec7e038b3b740137a3898373df00040b40c02740c00041f0ae84083a1cb81384900038f0024033aa70173271985782483e3a0, 0x35b35b00070140d83d4033aa0e63ed3df3d83da1493530260544193df0003ed40d71983273285f7146fc14983e86114c3df0003df3a13a04364388470cd0d181e73034340c38c1eb73c3da39a38214c23a3a33b71d014c0006f134738202873c, 0x6fb6f184e81340b0007673a735885f03f3e005440b6f140c81340b00070140d6f13901ea0010093bb3c440c00038f40b00271d71571e73a40b00001d73d40b00072280d71a4033aa35170183d42870a7448114203a13980263df71c02581f376, 0x35171a72117070183d35b4083a735871c85f0263a170a7c60cb00a35b0006ec6fc3c64286fb3a71ec70138f00283d4084033aa71c85735872443743640b7193603da4b30404028600ae00a3a03a14203e376d0eb44200a00042840b40b00040b, 0x6f18131ea3903bb42972100070182c83c6f140338f4b33aa00271983d74c0e67327146fc83e1cd14c86114c00070182c71a83d3df74c71a00070182c00100271440c38f3a76f185f81382e1ea3903c43bb71a00001d73140c00072280d4033aa, 0x1cf39e8600b233d3917e023d3be33d0000571714417e00008263516eb3f11706f86f47350007170e672100070182c14771a14c72183d74c40d4033aa0e63ed42441915d05441e35f16f70a33c7140e74023980ae39800000100281938f3a7402, 0x4283a735871c05437a4424430eb33d00072280d4033aa35139817014986133d74c0e67e03ed3b603f05440433d0003c600180c74472c0e60cb37d7e000072280d4033aa3c674472c76c3518387210e53a71ef3b63401ee04181381c1ce3fd735, 0x6f500080d7224033aa3517016f51491593da42783271973a71c6f26f200080d4033aa35182684f4283f170a6f36f56f86f76f500080d72283d7014033aa3513a735885f02670a7c64203b200a84f00072280d35b4033aa33d3b970183d6f6419, 0x84f0003377196d66e331a79d0006e66e433779c0001dc6f72a619831b7195e662832e79b0007a879b79c79d4c732862867330e62800002087e7b25b45f033763071900069865131b6f700064017a17a00064024c24c0006402b52b500076f64b, 0x78e6287c732d85e86200085b61531185e00066264986885b0001dc8536ae86885a00079c85384f78e30e8597c75757ef33a8530006e78563378590006d66da31a85600079c79d84f8530001980216856737ef33a6806613113286336157a832d]
private def c_0_2 : List Nat := [0x216717b00006f587e86385e7b219879d33732d63c7ae31668d79d0006f57ff0217a87aa3297ab7b37ac7af7ad7ae0007ad7ae7ad0008027ad7ad0007af7b07af0007a77af7af0000217b56f51986466653156b4868316185615863000198, 0x1986f731a8646e157563b89178e30f7c765d31d63b00061288d32932d69289100089280332888d0006b56b486486400080231730e6418640002a679b1dc6f785a33786879c84f31a6e186287e61279d3293326c385e6c47b032832a2a579d, 0x45079d0006f51985f05e632e3307a879b0001dc2a679b6f719833785a79d6b56b463b89189687e62831332d68b69232963b0003153176b38960000216736856b519878b8918946287f232d7f38953286c18910007ef57532c8950007ee7f0894, 0x88063b79b79d1d56e66e784f12d1af08918406444b0fd6728988736d079d0002d68978980002751a251889700072289186a8691d51d500001d1d51d500001d86b8910000216e379d31a7ef68579d0000216e26e31aa12731a0816731201a407c, 0x6f51980218997ef6726850680fd89a3366e71dc33721269f89b06e89900089b10789b00018819044889b00001d2122120006f52a589a00072217a24c2b56f51988986d08731dc3371ac69d89900001d1ac1ac00087e17a24c2b57b26f5198021, 0x1ef3b640943223c1ee0262b535c1ed3fc3fd85735a86038824c17a79d6308998681d56386e06a889d89867189e3156942db1a827b51979d00031131065a89e00002187e7ef67268531231e89c63289d00063062132133664f69631e89c000722, 0x8a112211b5138a200001d2a88a100001d2a18a00008668731d749688189f0006b46b232289900017a24c2b52db1a827b5192db00072280d7b26f519802187e35b4033aa3516f23c63b976c17074414915972c8613bf16f1734408387210e53a7, 0x2b58988a28a464d6945f32db6e28a200086787e3153168a36b469749689f8206d25f057d8a40007a780257d66333061732e32762057d00031631531031165a8a300087e2b524c17a8988675126306e02db6943153166b489969789f8208a06d2, 0x3103116778668816dc1d78760006534968206dc86821700080d7225aa86787e8387214097173513153168a36b464e6b269e4962972028a08662d23028208766e71e78a112210289c4e72171e700001d1e71e700001d87687600086787e17a24c, 0x32066367f67d32733867862000017a24c2b526a19a2cd5172cd00069487e31031164e6776888668818a48a585e67e8a632b8a73336c08a80003156a93173256328a70006668933108a600088031931b5128a50006446538818a40008676aa217, 0x8a02d230232b0bf6c16b96c332e3298aa68e8a789c31e6e70a00a000001d0a00a00006666788a58aa00001d0bf0bf0005f37ba8a90003205f07ba0007a780265356064d65968778e32088066331a33061732e6376203123200007b962062f7ba, 0x72280d87e8387214097178678a25aa2db1e78768a86466532cd8ab8668686971e700080d7228675aa87e8768a86536467178a95121228387214098a16a66306940a06976d38aa7195106e71023212128ab00001d2948aa00072262151287e, 0x3216140202115106d36c12868a02d23285cd0a000001d2322110006e76e63251c800029710251010200080d7227175121228387214098a16306213a73510a06d32a471921111b6e74e83213361c86965191aa0a000069464d33231031d66b8a2, 0x8a87968a80008a88a80008027958a80007221d585e32d21166628628600087087164486531931168223228600086886665023200080279710200080d72269487e8387214097176537ba5126216306a68a11222d81d50a06951022128961c8107, 0x2cd3322db6c16c36ca86f3293276d16442d23020c528628600001d0c50c500001d2a286f0007220a03326c16c33305126213296d38a02d23022860a000001d86f2860000a02866446a432d32e6c30a000087e3101022865128a88a9865286000, 0x2b58387214092cd8a28980a02866aa8ab8ac6d36d10206d78ad79c1ae2812e151a0a00007221d52dd8718708ad00001d2dd2dd00001d8728ac0006c16c38ab8666d36d13298ab00017a24c2b56626156b93114966d71ae2812e151a8ab000722, 0x8ab0003107fc3116776628667fd0008656157b51d51a07fc0003107fa66b3118656157b51d51a07fa0007228ac7fd6773112868657f78a67fa00032d7fc6a47fa7867f77b57f70007f97fa7fa0008027f528600080d72223d0b21e787e17a24c, 0x87c61431b32f6986123228af00002179a7998653112326d487418c48f89068667467c88733631c6806df31e8ae00001d1f11f100072264617a24c2b56948987fa7fd8ac8ad6d36d179c0208ab6e711519b07912d1af08944f7fd0006c06c2327, 0xa00007986376366a53176360007226468ac8ad67767e8981f10208b087364769c1c81f10000208ab6e711519b07912d1af08944f8b00007228ad67e6776888746d41f18ae69d1dc33a6548af1f100019848f0207b57866b16af88b87b317512, 0x2b563666261531131668e6b42cd49665f6e61ae2812e151a63700072289186a8691d587d78685b7b52ec2b91f15c463600001d28d1f100023d0b21e787e17a24c2b58800a06463107fd2db31d1f185b6628a46b11d56776365126a531a533679, 0x8b30007a70c80c80007228ad8ac87e2b58b07fd8b26473108b00008ad87e24c65f8b16e76e61af28151a8b20007228800202114965126f78b10006e67fd2e164765f3108b00006e68748b07fd00072288087e21187d5122a66a500031517a24c, 0xc83511701491593bf16f3b91734408383b676c1ef1ee8577214324093a723c3fc3fd81335c02635a1ed3be23d0e53880b279d1e787e35b86180e3628600a06378ad3158802cd3326473108b16e76e61af0892e167d6d78a56851840640fd44b, 0x31650a4ce0ee0a000087e6378ad31517a24c2b58800b223d8b22cd3326473108b16e76e612d1af51a28123867d6d72908a550a6850fd8b10007228ad8ac87e3158b23108a331d6478657fd7b52111a08b200072280d4033aa33d6f23c674472c, 0x1491593bf16f3b91734408387214093a723c3fd76c1ef3b61ee0e54321ed3883fc0b23be23d86080e36235c02635a85781386135b87e88079d2b524c17a1e70a03156378ac8ad6a56e76e612d1af8b02cd8b36478b151a310682650281238290, 0x64287332a62c5131781224ce6d708e28152511b0003113188846a500001d2942940008726502942f32c187529400001d77650a00001d2a73620006dd6df8870811aa1274511e70008a086f8740ee00080d72233d6f23c64033aa74472c351170, 0x3aa35133d6f21701491593bf16f3b917344071776c3c674472c8381ef3b61ee8578ac8ad87411b6e67214321ed8608616e70891af0e538835b12d4090ee3320a078e3a723c3fd3fc0b23be23d35c02635a1e736232d50a89329426a19a6a562a, 0x3164ff7f57b47f61e70006407de30d00030d7fb6837d61e776f7b73197d549d7b962f7c28707bb7c17bc7bf7bd1e70006837d667b76f7d578e7c92f73151e73167f57f64ff79e61179f31f3186331e70006b46b23143226341e700080d722403, 0x8ad0a078e72143235c40902635a3a723c3fd3fc6e76e61af11b2b524c17a2cd2f78a25608987fa11b0002b524c17a2cd3156473107c71e72e128151a2f70001e73107fb6866847f430c1e70001e76837d667d67b7df30d7d578e7c92f7315899, 0xe57214321ed38886086135b33211b0202116d36d46dd6df1201a40801a70814501278872f71a07b511b00002076f28b1dc6513195f06dd2f700072280d3324033aa33d6f23c674472c3511701491593bf16f3b91734408383b676c1ef1ee857, 0x6b331649d0001bb2f77ea7e230d0008027e92f70000202f72db6de30c79a79928b1dc5f06512db0007b58847868902b130c0002f71a07b52f700080d7224033aa33d6f276c3c674472c3511701491593bf16f3b91734408381ef3b61ee8578ac, 0x29411b0002e128151a4ff00089332d3277e66632db87b8a81024ce00079a30d7997e47e52db0007228ac78e0202116d36d48711a40808702db49d7b588478687b62e88b65131d29e6dd6df65531a2110006d46d379a86530d7997e41dc5336a2, 0x7220a078e33d6f276c4033aa3c674472c3511701491593bf16f3b91734408381ef3b61ee0e57214321ed38886035c40902635a8573a723c3fd3fc86135b8ac8ad11b2116e76e68747fd1af4ce2b524c17a4ff1e76b865f2b13278708a6871318, 0x6b06485336de0006f564487e64288631465164a32762f00088332762e00072285b21188431879f2ec1f12b90c54ec5136bd8743270c500072289186a8695c451300085b10285e3111d58658a82110006375608902b185b31131d7fc1e700080d, 0x1d56d36d449d8718a81a408088c88487010262e31131d87b61b6dd6df65132c31a29e64829e00085b66288b1d56de00078e0c56de88b6621d50c500078e0c579979a88417964431131d62a61561b1d588787b6dd6df66333362e32762f31a6d4, 0x80d7220a078e33d6f276c4033aa3c674472c3511701491593bf16f3b91734408381ef3b61ee0e57214321ed38886035c40902635a8573a723c3fd3fc86135b11b1e70c50206de29e6153118844cc49d0c500001d4cc4cc0006de0c502078e866, 0x16f3b91734408381ef3b61ee0e57214321ed38886035c40902635a8573a723c3fd3fc86135b0c50211987ff6f58841d57ef85e32d7a87aa7ab7ac7ad7af7b386211b6841880680fd2542bd5516d02751a22d651d0c500002166767332811b000, 0x81740949d00002157567330e2d600088078f29e00001d29a29a00078e0218847ef6f57ff7a87aa7ab7ac7ad7af7b362811b6841880680fd2542bd5516d02751a22d651d1e700072280d0a078e33d6f276c4033aa3c674472c3511701491593bf, 0x79e79d00087e62b30f79e00012d1af08944f79d00080d3b629a8892c18aa49d49d00088a6af7ca77600080d72278e3b64403b90211986f57b58847ef85e1e729a78a29e2d68731dc2125336b42c18aa49d4cc00044043e2f32fb5c52c93b6147, 0x35a1ed8600e53884cc7c877649d79d8a64c719b0797bb6d66e03336da6231ad08517805b47c79d0002a67b47bb00079f6827b400030f31b63479f00080d63378e8843116623b949d8a64c711532c19b0795aa3336da79d6e667e0201dc310651, 0x8027a37a30008027a27a200087178687078878d00078d78c78c0007a778d78d00072280d0c56330a078e88431166235b33d6f24033aa3c674472c3511701498611593bf16f3b91734408381ef7214324093a723c3fc3fd76c3b61ee85735c026, 0x7b579d29e78c78d68418667c0b23be23d71731c7bc6e36da8a11221ad0857bd8aa3165100fe4dc4d50fd19666711507944f1220006576ad3217bd00033331e6677bc0008808708716444ec7a86647a67a07a57a17a47a27a30007a27a37a2000, 0x1d2a14dc0002a12a26d42a10003628a16e24d500072280d0a078e88433d6f24033aa3c674472c3511701491593bf16f3b917344083876c1ef3b61ee85735b8617214324093a723c3fc3fd35c02635a1ed8600e53884cc0c563331166249d8a6, 0x40902635a1863a723c3fd3fc2540c563331166235b8613b61ee8571ed8600e53884cc49d8a67a31226e05aa6d84d51ad32f6c02ce26a19a51c12200080d72267c3c674472c8387214090e56da1ad7bd33a12d8aa2f34dc6cb7c55f43021ad000, 0x63378e7b588431179d29e68467c78c18678d12217988a65250a6746b10203216d46d36801a11200fd4d412200072280d7b579d29e78c78d4033aa33d6f23c674472c3511701491593bf16f3b91734408381ef0a078e8847214326842bd76c35c, 0x5603166978a02d23025c312200079a79966249d87087118c6dc6823191ad00080d72235b33d6f24033aa3c674472c3511701498611593bf16f3b91734408381ef7214324093a723c3fc3fd76c3b61ee85735c02635a1ed8600e53880a04cc0c5, 0x841aa1274504cc0007222ec1f12b95131ad00080d7220c50a078e33d6f276c4033aa3c674472c3511701491593bf16f3b91734408381ef3b61ee0e57214321ed38886035c40902635a8573a723c3fd3fc86135b6334cc1221ad3112ec1f12b9, 0x6443b97b58847767c86844d46696741866c46c311519b3284d26790fd4d200029e78c78a4d462e4d40008027b764b7b56c94d40007226f51e785b2dd1e700072278e1ad7b58843118671986f51e77ef2dd78a29e2d688c1201a408032e6e26e3, 0x1d84128e28d71612200080d7224033aa35135b33d6f23c63b976c17074414915972c8613bf16f1734408387210e53a71ef3b640943223c1ee02635c1ed3fc3fd85735a8603880a078e0c51224cc1e78678662327996442dd4d279a0a000080d, 0xb33a66f20003cd81d34c83b0b043839c0d16c900079a79935b4cc28d7554d22ba5105130007224d55100002c22f435b5c14d500080d7814d200079a79933d28d1f92005614cc00001d29535b0007222f433d0007222ed28d0007221221e7000, 0x8227187c200072280d0a040d3b943943103e1734337c10006c98223fe3e98476f272e6c900039d34c0428238250b26f200080d7463cd6c98470cf83b39c6f27bf37d6c90000b179d3a77bf0000ce72473873779d0000013aa40340d81c84a705, 0x7e20001ce1eb7de3a27df00001d8487de0003aa4031e98131ea3c600180c3b93ba74c7308257c58230547c94403de1730413d53657787d600034c8220b47c90006ec6eb82684a81c8258230b27c50007220a06ec15c7347466eb8263e87c134c, 0x81e6eb82685c75004139d3403577f673b1ce3a71ea1ec4377fa0001cb5fa0b31d023e37f7f60003613857f50008190e60b18187e90003ed7d63c600180c37d3aa4031e98131ea3a73b93ba74c0543de4403d00d00571ce39d3d53fd0b47df3e3, 0x80e00001d73b73b0001730e74407fd0003c600180c37d7e28223857c97fc3fd7e20000d00cb3cd7fc0003c600180c3aa4031e98131ea3a73b93ba74c7e28547fb7fa70c7e20007017e937d7f57f67fa8137fb00001d7fa7fa00000184384e854, 0x84a39d4407fd8b03d53807788b100015d0278ad8b000005517341a8ad0003aa4031e93c07e239c3ed7d63c600180c37d3b93ba81d34c8223850410407fd7fc36773b8833fd77823f38089800001d8728830004073bf80e8720001eb8481cd3a2, 0x7e20003c600180c3aa4031e98131ea3a73c03ed37d7e27d68988b17f583a3577d60003b93ba0cb84082339c1e981383a1ea43a3b33de04281e8546ed1ce14b14d1480284123c223c83a00039c3c08133c600180c3b93ba74c3aa4037fa0d0054, 0x72c1d01cf8573d93d38101703ba3b91491733d571f0000018177447168444038113aa39a0e68b200039b39c37e1ce3fc3fd0b28b10003c600180c3b93ba74c39c8230b10e83e04403d07e23d589877815d3803d00003bf4071eb89800001d84b, 0x3ba3b974c8b300082d1ea37d4030e53aa8b40008266eb0013550e68b23ed71770176c37d0cb3a63b671f23b81035f05403f42e8b300001d42773c3ba3b987272017344081000001d87217016f72000040371f38f3aa7200020e50ae7443fc3fd, 0x8b80000013aa40375a40d3b93ba8443cd23b1ce0b17e942538623e0d081c77f0048b70000018b33aa40375a40d8441ea8133831e93a680f3fc81c8211583cd42583b0044398520ce8b60004093c11ea8b50000018263556eb7c68b34097158b4, 0x81d1fc1ed0000013aa40340d35775a3ba8448543fc3fd3a815941642502823d81d4143de6f272e8b70000013aa40375a3a740d3b68448b73fc3fd23e41242581f23f75041437f1ed8b81ed0008b804084a0cf0d03888b80008233650cf04184a, 0x8448b58b67813b63f21ed37d1fc7f57fc0d03fc39523e1ed0000018b33aa40375a40d8b58b67813f21ed37d3a73b68443578b723b7fc3997133853de1fc0000013aa40375a3a740d3b68441ed3578b73cd23b1ce0b17e94253db3860287780d0, 0x3953d57787133db3657c57df04143a3950008133c600180c3b97783db3d31ce7df7e23fd3fc3e30b20b439d7130003c600180c3b93ba74c1734400e88188b10540538227c91fc3fd3950003ed3580b123c6261ed1fc0000018b33aa40340d75a, 0x6c97467c27133d071039c7bf7c20003953c600180c3aa40315c7347463d039c7bf37d7058233b93ba75004039d3cd4377fd0cd3e37130000013aa40315c73474670770f7503e74387116f20d13d00003aa4033c600180c1e98131ea3a77d63d0, 0x40d3b96ec6eb82615c7346c97bf3e843739c6263d07c942403e15d4158b900080d6c93e88b34377467bf3ed37d8b60d039d3cd0cd3e97bf0006f975c8b600080d7463e77107d67bf8b300039c39b0b27d600072280d0a06ec40d6eb82615c734, 0x8133de1ea84500081c70f0b21e93fd8133861ce8c000080d23c0263588bf0006ec6eb8263fc3fd7d68be0006ec6eb8267557667bf7a98bd00080d8448bc00079a79933d28d0a002135b5137c28b98ba8a05e88bb0007223028ba00080d7220a0, 0x82639c40d8c28b13d03a71ea8c300075a7003903b61ea1ec15c8c14367247341ce73735873839b8528c20007043aa40370074615c7348c100072280d8be6ec6eb82639b39c40d6268bf8278441ed4258223fe7d623e3ae3573a68451e98c00d0, 0x3cd8c90001473fc81c15823c3cd35883b8524390ce8c800072280d8130a040d3b91d023e80f3dc3bd76d77836436633e0553be8c700002120e1f85638c60000218a00a07c28bd8ba8c481320e1f85638c50008458c38c400072280d37e6ec6eb, 0x39b39c6fe8408527500d08c06ff1cc4228431ee3773dc3ce84842200081805443d39b39c84002676d38d37e23a8433b68cb75081c70f0b27813fd1ce38d0003e13480b21ce3fd8cb00081e3640268ca0000013aa40340d14735e3400260b3854, 0xb274339c38d00081881a0e84404220003dc1470563d23bd00402638d8540e81cd3ce38d00084081839c39b05438d3a703f42c0cf8524371e982d81338d00081805443d39b39c84038d7164223e140542c0b223e03f84643a81d03e38d00043d, 0x81c74742c42e0ce7470008131d037d3870b342c00072280d40d3b61ea8133a66ec6eb8261588367f51d023e80f1cd38d3c24220000013aa40340d3a68131473b93ba8c81d08c93dc8ca38d77840874c23e37f3bd42202635836623c0553fd440, 0x3d484a39d0557408238cc00001d1571570003791571570003b141015715700080d3b68cb0008c77c28ca00072280d0a040d6ec6eb8263953b61ea3a63b974c7c18c78503fc7478c700072280d40d6ec6eb8263953b61ea3a63cd4220cf83b39c, 0x34c8221ea0b08cf8d000072280d81340d3b63a66ec6eb8263fc3fd42c80f7d638d8ce8cf0003a68133b93ba8cc8cd3408ce0000ce4044101570e816f74c3d644114905681c1d023e3c28cd0003b63b93ba0ce4041570e816f74c3d64417780ea, 0x3fe1583cd83b4398b60ce3418d300080d34134100080d72281340d3b63a63b96ec42c1d023e80f3dc37f8d20b33c23407de8cd3778d20008131d023e37f3bd0b334005681e3640268d200080d7228b48d10000a08bd6ec6eb8267553958ca8cb, 0x81d8228d685203f4228d78d800043743683b8d700034c3680b41cd3fd8d60006ec6eb8261e93d08d500080d3ba8d40008c50218a00a08ba8c68138c48d32b98d48c50008a08ba2d25c38d40008d00a08bd6ec6eb8267558cb8d18138d23fc81c, 0x81870f03f8d78da0007143f38d900080d7220a040d3b942415d8b96ec6eb8263ed3588b18137811e941041580e03e82280e00042441015d0ce41581837e03e80e03f36880e00001d80e80e0007556ec6eb82639c8458c38138d58cb37e8be39b, 0x7783b923c3c337e3c215b0b137837d42c0ea8db8dc0003a67050d07104057303cc8db0003793cc3cc0008131e915c7347465fa01e13e29134f40d75a3ba3583ae3a742c1d079d8da3dc62681878282284779d0003aa40315c7347463cd79d39c, 0x1e95fa15c73474679d23c42415d8353dc3811ee1d04384368de0cd7d684683500084423c4248135fa8dc3578dd4384368de05640523d83583500081d81e03e8de0003ba7820410b170537d8dd00023c8133ba42c1d00b18dc7827898dc0003dc, 0xce3ed8dd0008b64108dc0007222ec8bb0000a01e775528d8bb8bc8c58ca8d080e8460007558d48458d877f80e00080d7228b90a040d3b96ec6eb82639c39b39380e36c77f3ae3a68b139583577f00001e13e75a81340d8448d929134f3b93ba, 0x3fd3fc3b96eb8261e93f23b683738d0ce36682243904202541538d00072280d40d8446ec6eb8268bf8df3b64108dc0ce3ed8dc00072280d6ec6eb82640d3958df8353a71ea8df0007226ec6eb82640d3951e98353c41ce8df00080d3b64108dc, 0x8ba8c58bc8b98e135b8131f91ea2008cb5612b92d28e25c32a05645c41e48460007a71e41e400001d2a02a00007222f28e20000a01e98e08e10000a08e084577f8e00000a06ec6eb8267558dd38d8e000072280d0a040d8440263ed6ec8b98dc, 0x1d10261ef8603ed0410400e63763a537600082f4323a50001473b842d7013ad3563a571400183d40d4037e170a3aa3da6f88548261eb3f13a23e06f405384241e02535600080d3b88e400072283d8e300079a7990210a07551e781284674c8bb, 0x8468d47018e37554033aa6f67c67154208b23b200a8460007224204200007227157150008d47554033aa7018e34088e47e13564b340b7446f672c0263766e86f60006f96e86e800000140d4033aa70183d4081473a783223c3da3608543fd, 0x543ff8ea40172300035f3dd1ce8ea00001d4044191ec2393a73f51ce8e900080d42d8e800037918218200037919f19f0007220e68e700080d3a78e600001d28e8e50007554033aa8e37017c64208b23b200a8b2000802804804000805806806, 0x73f0570eb8616fa3a078940841b6fa00038137c1cd14935371e00001d83974b35074874972323a3a700571740885773182a73f73d4367241ee71d4b371e85f71d00001d35082a74874973f83974b7c634e3707178108e900842639a72323f0ae, 0x270293ab86115d1cd7893b885f85c1ee3e23bd00700700037900700700001d83974b71772481e73082a74874973f71e8986fa44073d0e73ba3b873c7e14083da3877890d004134d6fa00001d72073c41e16f0e733c73d00001d81382a748749, 0x8027d57230007a725725700080d3ab71d00080d37c35000080d6fa00800001d83974874974b35072323a3a700571700741923973c3ae00700001d83974b35074874972323a3a700571773182a73f00885740842471d1ec03f6fa73081e23f, 0x1dc6e76e68653115e85ac2a025773d1d602e4747d501c5646d258420d2570007227d57d500016c0504757d50007a716c16c00037916c16c0007018e340802119f18279a7995c151d2c42d77d86d27312a364c73d0008657d73117237c778e731, 0x1d2372370007a72372370007223005840008d47558e47e18463da8e878985c4033aa8e73508b23567018e34083c04b385400a41b3a00b43e242871d1713bd02181e04136e2722510080077248e679a79935b8e53ed33d28d19f182730866, 0x86531100a72478900700804136e2512722575841ca5c151d2c42d77d86b264d6d273132364c67b3361ca0008d47558e47e14b38544288e63da7018e33c04088e82bc1d602e1ca2372ad21b5641ca00081e73067b4c80872370002371ca5641ca, 0x3b21ca00082f4422370008d47018e34087558e47e184679a79928d8b28e53564b38544288e61ca2b95101ca0008d48467558e47e18b23564b38544288e679a79935b8e54033aa8e73ed33d28d3da7018e340802119f1828e881e8661dc6e76e6, 0x3aa3a771c3ab37a3967e13a93780b239600072280d40d4033aa3a771c37a3ab42d3da3871490b23534001cd39600080d71a33f00080d76725700084681e7308d48e47018e37557e11ca71544244323735681a33f4b33bd3d20eb85402700a396, 0x51025700033f3c642825714c67b39671a00080d5ac67b0001cd1ce3a71ec7241ea82d4034b38613aa83e3ba4c85ac0007243b93ae37d38e7290cb85c4394c80006ec4033aa3c64288e671c25733f35339614900a3da83e33f00072280d40d403, 0x7d500079a7993c66ec4287018e34038e64083aa71a4020ae4208e525739600a73d2b928d51025700080d72200673d0002576ec3c67018e33c042871a4024001d03da14933c4033aa0ae4208e58e671c3a140879a79974c7fd28d3e30cd7242b9, 0x8cb8ed1ee8ec00080d35d8ed0008e579a7998eb2ba74c51028d8ec00072280d8388eb0001ce8e671c42e4c800000b3ba3b937d3ed1ce1ec1ea40338f1703aa0027de0cb71786142e74c4c805442e00080d1708e900080d76c8100007558e870a, 0x2577448547d58ec1f81e781279a79902135b51374c8bb8ba5c18c68e22a05645c41e48c600079a7317997d87d98ef0006bd79a7997d86b268b7311c864c6903288ed8ee00032f3306cc8ed00081240381035f3aa8e972c1498614c88137c68ec, 0x80d8f68f70003aa4033583f303f70f43743683b8f60008e67558d46ec8bd1ea8138f48e08d38f500072279d8f400080d3588f30006ec6eb82674580e8f18bd8131ea8f20006ec6eb82674580e8bd7558d41e98d38e08f100080d7528f0000846, 0x3be3c31731594078f70007244391e98f50008e68f28f36ec6eb8267558128d403f8f539c39b84577f8c34048130530548f78f93fa0530008133aa4031e93a639b39c37e8f83dc8363d61d00cf1733fc7278f90000017de1cd3773fc0b38f8000, 0x8c60000538e66ec6eb8267557241ea8138f48f53b185c42d8f78368fa0007227de8f70007303aa40385c8f781384e76742d3b67451ea04243842d00085c81881e7303aa4036f13a61cb7f500174585475a0423ba3b975243833e3b13f2836778, 0x76c00174673415c1e98543b93ba1737286f272e0d139c3ec8fd3e08fe00043a3de0cd34c8fd0008133dc1ee14b3b38fc0002c42bc5ce2cc5ce00001d29b8fb0008138462577448547d58ec6eb82681879a7994d22ba2c28c68b53837e98f08fa, 0x3a73b93ba1ed8223fe3e38ff4253bf23e7788b73db1ce8ff00015d0254147300428ff0003a71ce7783b63b93ba0018543fd7463fc1cf76c39073415c1e98fe3bf3d13d515d8ff36d02503e40f6f272e8fe00081d3670568ff0003b63fd3fc1cf, 0x8394038c174b3aa6f00007783b63b93ba82c8c16f08ff8543fd3fc1731cf76c3901e97286f272e4123de81d3670288c10003b93ba7783bf15d41440982c3a76f08543fd3fc1cf76c3908ff6f28b10cd7433e08ff0003aa4036f000175a7813f2, 0x3b673637d70539d72a7505fa7f63b36f28db17140672a0003bc1730323ec38134673015d0424068c100074882c8273bf3810328c16260cd82700070472d8c100040915d41482773081b0428270008278b13bc7438270003a71ce8fe6f0700714, 0x3b67788fc7000013903a76f015c43a3e97347463cd7500d070f37d39e0b139000082a7783a73b93ba6f070000115c73474682723c8b18c13bf15d72a7410cd72e4366f000070000115c7347463a73ba3b977882a6f082723c8b18c13bf15d424, 0x1ca00001d33b33b00035b8fb56e56e00079a79928d33d70057f72a0007222fc70000082b8718708ef7da8462577448547d58ec6eb8268181e702186632679a7991dc6bd8138c67248f038335b8fb5ce8cb3908d53896f000080d3903900003b9, 0x2078bb72e56e5618bc8aa8090007222f372e0002001ff81372a00079a79902180b82b8718708663261dc6bd80a80980680484681e7308308317be7c06351ca2577448547d58ec6eb1e78267458ee3148806f02071f920072a82f56e33b41d027, 0x80940335f3aa80b8e556e6f08d48e48e37e14423d281a56e0002092021fb56e56e0007154098d481271c74c80a80b00080d72271780a00079a79986531131656078e8807237d77d802186682b8718703261dc6bd7551e772a8d48126f074c1f9, 0x86679a7991dc8466bd1ca31656078e7238807d77d856e28d33d7008098b23c68d48bc7448546f01f18aa8ec4cc1ca00001d80980900029528e29b5e780900082b87187086531131656078e8808ef7da79a7997237d77d80218663261dc6bd846, 0x8d47554033aa8e37017447d58098544206f642000072281180900002156e6f000018c6826dc31956e00079a79986502131182b8718708303268317be7c06351ca6f769888078e7c356055b69233068b7c41ca00002182b871870326865311, 0x4c200064005d05d00078688584600072280d1e98131ea3a76ec6eb82640d3fd1ce3db3ee8270d143a3ee0007781ce1488270b139b3860d08270003b937d7fc0d03fe37884a14b04137f35723e82700001d3ee3ee0007158b28090003791a51a5, 0x64024d24d00080d72223279979a7b56442dd8660a01e96ec6eb8263ee0b43fe0b284a70340d35723e37f1cf3657c93b91d56de84624c1a031087905d27c6546886776b14c25333178c10816238c600051287b8c10008024c24c20006f94c2, 0x3b96ec6eb8267c90b43de06a3fe0b284a70335e35723e37f14b3db3658b81ce3a50543e003e3e31733be15d4250264178ee2598fe6846547c819078e60287e60200079979a0662544c48fe0006f94c44c400024d2e82b658e8ee0006402b62b6, 0x3e003e3e31733be15d4250264177d686a86986623265079979a8c68676023168ee3786536af6b18ff2591038fe6846880650fa4686020006f946846800006a06b6b38ff00072280d8672328666503166537766b16af79979a3a78138690a040d, 0x9000007a80216f57ff7aa7ab7ac7ad7af7b311b77b67289a3123288038c60008027fe7fe0007a77b67b600001d77977900072280d0a040d6ec6eb8263ee0b43fe0b284a70335e1e98131ea7c935723e37f1cf3653de8b83a50543b93a73db1ce, 0x90307c07e6d03ee0000216836842540662d19030007a80216f57ff7aa7ab7ac7ad7af7b311b7c90b43fe0b284a9017d66280f906487e46a05d09a4be9020008024be4be0006f94be4be0006f946a46a0000770796c09010008027b766567132b, 0x7220a01e98131ea3a786a86940d3b96ec6eb8263ee7c90b43de3fe0b284a70335e35723e37f1cf3db3658b81ce3a50543e003e3e31733be15d4250264176020217ff6f57797b685b8002dd7fe8c69008a67aa24d8ee7ab2717ac7ad7af7b3902, 0x3583ae03f0b373837d34073773415c1ea81379d8378cd38002502623d42573700080d3b934c39d3de0d037b3888c000072280d0a01e98131ea3a76ec6eb82640d3ee34c39d3de7500d081c6028c03ee00037d3400b10413fd84a0b260200080d, 0x15c1e981c6eb82684a0b281e81d8131ea3de0d03887781cf37d7d63b93ba3e00e83ec3444343440006ec81c6eb82684a0b27d681d00175a40d7370b137d0b33573a67050d083a7370006ec81c6eb82684a0b27d681e81d00175a40d3b93ba3a7, 0x23d15d4119029043840d00b33a690200037d39e3880ce8373b63841e938400077872690400000183d37f84a1cf0e583838839e8379020000013553a78266eb76c3b60cb1ee37d1ef0b18548370000e83ec4347380006ec00140d75a737746734, 0x2e80453d14be26a6c08951110d345e90600080245e45e0006f945e45e00080d7228de81c3b95c028c00f3c50254187e23e39064c02752776d09060008024c04c00006f94c04c000055e04e0366d058c27590600003004c01a5c890500000183d, 0x217ff6f57797b685b8002dd7fe7a89008a67aa2b67ab7ac7ad7af7b311b90590624124c08b87e6286840684c626a6c089511105b45e08b0006f94c64c600064008b08b0006402412410000216f57ff7aa7ab7ac7ad7af7b38a67a88c681c906, 0x6699053166536af6b17ca90606a1037c878e87e3106886770fa32c4686790649070006af6b110306a79979a6446c466d62e0f90644689060007222326442dd79979a86662461a86c6de78e30c90500001d86c86c0007220d034081c86a869891]
private def c_0_3 : List Nat := [0x8263166536af6b106a10390611190866b6c331088e87e88290800080d7226503166af7ca6b165379979a6ec3fd86940d3b919b44c87f1903a865423e3102543bd87e8ee78e2597c84c46740683286799080007222326442dd79979a8666506c1, 0x6ec40d6eb8263ee39c8231e98131ea8c03de7500d03887783a737d0b13fd34481c1cf8de7383b990208b23279979a7b56442dd86686a90862486c6de84631030c87965478e6b190631790990800062c3286299090002326448666500a06ec6eb, 0x9050793169069070000760756c490200080d7220a040d1e98131ea3de6ec6eb8263ee8c082339c3a73b97500d081c37d3880b17783fd3441cf8de73890208b8662326506442dd9079080756c490662e32731667a62488663608b00080d7220a0, 0xa040d3b96ec6eb8263168ee6536af6b19068ff2591031118fe65466b19019b44c90a0007222326442dd79979a86665086a8696c16699053168ee6536af6b19068ff2591038fe68867706532c4686790f99080007222326442dd8666509026c1, 0x8b84a70335e1e98131ea3ee8233de0403a50543573a78c073b1ce3fc23e3b93fd37f1cf38015d42502641739c86a86623279964479a2dd7b590790890a62486c6de84631030c63665478e6b190631790990600080d72223279979a866650869, 0x3a51ce0543fc3fd23e37f1cf38015d4250264179060217ff6f57797b685b8002dd7fe8c67a87aa2b624d2e88ee7ab2717ac7ad7af7b33056d00803289074c080387e05b08b00005d24c4c09070002d730558c30500080d7220a040d6ec6eb826, 0x6c466d62e0763272071fa67a4b20654b200072286a8690216f57797b685b8002dd7fe7a82b624d2e88ee2713056d06ce3286c02ce2ff5fb77900080d7220a040d6ec6eb8261e98131ea3ee8c08233a786a8693b93de08b84a70304035e35773b, 0x4dc20f02032788f6636e528428356f6001fb8905c000080d72240d7783db20110379979a9066c16697c878e87e61231032165467731732c61490600080d72264440d7783db4b21113282084e56d18fb88c90600080d72264440d7783db35e813, 0x7df88342543a3ec02604041777986623279964479a2dd7b55c062486c9056de8464b231030c63665478e6b131790908b00080d72223264486665040d7783db6ec0b03fd3fc3578138698913162b62e88ee6536af6b17ca5c02822012879066d4, 0x4b288b30c87d88e78e6b165461a31790961d5c000072221436230656a4b200072229a2fb2065683ee0007a721921900080d7220a040d3b96ec6eb8261e986a8131ea3a73ee39c8238c008b81d8227030b035e3573673fc77823e3803db15d8b0, 0x8662326506443ee5c03166536af6b125b6de06a7795c000079979a89031068866b6772534c406466d67932c7790006506443ee5c03166af7ca65387e88b78e4b28827c86c46c366967432863632f3336e06de00062369631363600079979a624, 0x9088036c024a07820a4be4a02624c007b07b0000218a67a889526807524a4be9080008a68a389031025206486c6c02680754c690500068877969432b32a67786c0003313326e06e231b7790006401f71f700064005e05e0007222198698916ec, 0x74107b00072280d8910a06ec6eb82640d86908b3a63b68b48132198d28503fc81c3cd15883b43903f3ed35835e1fc0048ce05639c37e3bd8d65c00211987ff6f54b28687b685b6978003ee7fe7a89007aa05e1f77ab7ac7ad7af7b311b90587e, 0x8687b685b6978003ee7fe7a89007aa05e7ab7ac7ad7af7b311b90587e9088036c024a32b0784be6d026207c4c007b00072280d0a040d3b96ec6eb82607b74c3953b61ea8c781d34c8228cf7477180b03cd42243182539c8521738b08d61fc433, 0x36d79a16077377516000076f77136d0007f405d64164205c1fc00081d84a36d0d008b00072280d0a06ec6eb82640d89107b15c7347466c93e87377c28698b37bf39c39b7d662614a7c93fe37e3a68528c235835e8135c02190211987ff6f54b2, 0x88468368584678e4f336d36d00030e31287e4f30008656846546888862aa2b131578e6b16292011033ee3178c187c62c12321621011c4f342200079979a68465462f3172b136d78e3ee0006f564486732d61561a61d86690936d0007996446f5, 0x24d2e88ee2713056d06ce07c90790387e6282fb2c95fb74700072280d40d35e7fe8651fc8007b66446f516086686742236d31087e88b62a64226f32d1f552653a62f88267488c6d420f07d4a65c00005c05265260007a777a5c000079979a7b5, 0x7de3a88351ea8fd86a8ee90438208b04136535e75039d1737476508683162597996536af6b18ff8fe79a2011036846546886771901fb0654560f96791a408047748e4ac2701621c158516200072286986a3fd3fc8660216f57b685b8007fe2b6, 0x86f88f4b456f07d2845e103600072280d0a06ec3fd40d3b94560f96791a427747752851803603600005d07e2751c14ac00017a1a246f1c100080d7220a040d6ec6eb82607b8b98dd3958698dc3fd3fc42423d1e93c43b915d34b8983ec4173c9, 0x69858503600001d5855850005282155850002a830756a5280007a721a21a00080d7226af6b110379979a7ca6536f56440a06ec3fc40d3fd3b915d90436535e6eb8268983ec6846546886777c81901fb06578e87e17a4ac03601606b69d20f303, 0x8b98dc40d6eb8268dd1e93c43b942415d3c97de3a83fc3958693fd23d34b8983ec4178351ea8fd86a8ee2822e824d2b69048b817343238208b04136535e75039d8446508683162596f56536af6b120103631088e8fe60006b2832386e502021a, 0x6d05e16ce6711a47476845fb7a88a662832887e6c08a386c0360007222fb2c95fb5fb0002b62e85fb5fb00080d7226ec3fd3fc40d3b931025406618660047428323807d6e521a1dc5856987470000216717ef5e100080d7220a06ec16282207b, 0x6746690203286d416200080d7220a007b8b940d6ec6eb8268dd3958351ea8dc3fc4243fd3b915d9041e93c434b8fd8b889817343223d3ec41738208b04136535e3c97de3a886986a8442b624d2e88ee2821628220368662710211986f530585b, 0x86a8ee2e824d2b63fd16223286885b0216505fb2718c67a89008a63052540666d06ce2d132c06f6c04c626b06f0007223fc86986a8ee2822e82b63fd6446f58895fb8663162596536af6b17ca88e8fe31006a87e60082278e8822837c86c46e5, 0xfa1627996446f579a8895fb8666543166536af6b17ca2011037c845678e06b01687e8969066796d462320f31a4b462107d0360007226862e82b686986a23286885b0216726505fb2719008a63056d032c1c36c087e86c8a31620007228693fc, 0x77803600080d38208b34b0418fd06f00072280d0a06ec07b8b98dc3fd3fc40d8443b96eb82642415d23d9048dd3951e986a8698353823c93c41ea7de08b34b8fd3a88987500418b83ec17339d35e3654175c024d8ee03637806f6866881fb065, 0x212866337f81627f92590007222143062f31ff1621620003628aa56716200080d35e07b00072280d0a06ec6eb82640d07b84403677f8bf3fc3fd7d603600072280d07b8b90a040d8446ec6eb8260360263ed35835e38d8131ea81406f3db148, 0x6626ec8656332597b55c078684688b8903106885fb25374700067e6886867996446f579a8896545e16af6b106a25b3254c46800645fb0003163158865e100072232d6441626508a03025c00003023063625c030200020e2145695c00006f5198, 0x78a29e1986e67bf6dc30f32e7b27f47f40007f484f7f40000217b56f578a29e6e71985e66bd61632d30f69760f87e3362a56d033832b6b87f400061663432e7bf00068265d1dc77a0007228aa2f31ff5657750007222fb7730006f96ea771000, 0x217b56f519866229a77320678a32d77529e77a2bc2ef7f48441dc6ae31b6d62802e05928c78cf0008c72536868c70000212566736892538808b38c70000217b564b67078f78a7a86673288b30007228148440007a73098140000217b56f5, 0x6bf9060008028ff8ff00024a24e6418ff00079c0217a87ae8c611b8735756d03386b832a8936663128fe0007a80216f57ff7aa7ab7ac7ad7af7b311b8c666265090090587e6289086578036c031332b6b56d01dc8738ee0000786c06be0758d6, 0x22f26957390d0000216f57ff7aa7ab7ac7ad7af7b37a89063284be5758ff90c0007a80216f57ff7aa7ab7ac7ad7af7b311b6c066590890587e90b0000216f57ff7aa7ab7ac7ad7af7b38c68fe8736d287457532b8ff6c04be90690a00026826c, 0x1f790e87087118c6e76e66823196dc2143620246d708312645457900012b21c57945502402400072288929a2fb2068aa2f31ff56590e0006400f40f40006ec81380f81c05e3fe3c16626f58cf7a88d68ee8aa1ff90a1dc90b20a90c8038ff4be, 0x2f611407845224900031668d2f65b55f109b2874de2f600032732e6cd90f0007226ec81c05e0f46eb8266448d645e1140de09b4be22290f6502f33162495b524900020e8a010b4df90f0007226ec81340d8d53a680f81c66279a8657990f405e, 0x8262d14620a15f10008024624620006f946246200002167368033a5790007226ec81340d8d53a680f3fe3c16625797b524978684688b3108906885fb2532f60007226ec3fe81c5c08670f405e1f724988929a3262fb20690e3166af6b125b90f, 0x9080000218d645e1146c066590831087e5f100072225905e02140d8d53a66626ec6eb82668667e6725790642fb8d64c645e09b2fb00072268602167267e5790646f519866229a2fb20632d63305e7756505f107f6d06ce07c2fb0000216ec6eb, 0x20665d77507200075507b6ec81c81325905e0f40217b56f58d51580cf4398f33fe8cb3a66626eb8268c72fb5f129a77320678a77590829e6502bc2ef0c10724620a210b4c04de22207200045209b5905af0c13104a487e30f0c1000114078452, 0x87e8809052522ef5b02fb0004c73146572fb0008038708716441dc18c6916670c18648806573130c10008138aa1ff5730c10006ec8137558d53a680f81c00407b8f33fe3c13836626eb8262f66f52590f405e1f70726885e66825f17001dc29a, 0x3666222f37e8be80f3fe1cd3dc6c020a39b1580cf8523687c18708715c081c07b8d66441f705e0047277714178f33c18122695e64a40c16e76e66dc1af3192fb77516645208560f67c0c100080d49b4520006676c03fe65086d8ba32b2622fb, 0x37e8be3fe1cd36807b8d68cb3dc8f30cf4397c100472777141790d05e3ca81215d3c80723778038ff4be0c11668926677a62fb49b0008708716444ec7a07a57a17a47a22fb0008927a330e1660000a07556ec6eb82639c84577f8c38138d53a6, 0x2802e05925af00088068389024b8a662b62d32c5730000360a07558126e76e62831af4ec19947908560f67c4ec0000a07558126e76e61af7a36bf60f19b0854794ec0000366620a06ec84577f8c38137556eb82639c8d53a680f81c39b158852, 0x368708710a066284577f8c38136ec6eb82639c8d539b7553a680f1580cf85237e8be3fe1cd3687c15c056e8ff90681c07b8d66443dc3ca72777100441781215d3c80723774398f33c18cb4ec0208445732bc2ef2535af28b31b6d65b0000, 0x47703707c5206742c42bc2ef2536f77c85af63078e0720000a00368be84577f8c37556ec6eb82639c8138d53a68cb37e80f3fe1cd3dc39b1588523688f307b0cf4397c181c00472777141790d05e6626448d649b9064be5b06820201dc65149b, 0xa08be6ec84577f8c38137556eb82639c8d53a680f3fe03666239b1580cf85237e1cd3687c18cb3dc8f307b43981c00472777141790d49b90e8893166b16af25b06a6537763ca81215d3c807237787f32614b3c102084467a6d46d31a4277538, 0x25b4c449b0000a08456ec77f8c38137556eb82639c8d53a680f81c39b1588520048be3fe0cf37e1cd7277714173687c143907b8f33dc8cb03666290d49b88932690e3167996536af6b179a0726e76828741c832188f65467c30f31087e072000, 0x3a66621bf2684a08921e417455217400019b1af47c65d0008a68be6ec6eb82639b39c4c65b01136c06be2685f100045e46a0ed5b00008f37558138d53a66ec6eb8263100fb06687e4c646a30f1bf09c4a44a400079988a5fb79a6af6b106606a, 0x3a680f1588528f32530cf4398cb2bc03637e3fe1cd3dc3683ca07b81c0047c172777141781215d3c82f63777470723e88251f705e38366249b90e8708d68715c056e8a64a467e5f10646806671af08919b65d17447927f60f6d62a6174000755, 0x366ec6eb82639c39b8be84577f8c337e8138d53a680f3fe1cd3dc1588523683ca8f307b81c0040cf7c172777141781215d3c82f63777476628708d68928715c056e6850644c62680c10c10000a08be6ec6eb82639b39c84577f8c38138d5755, 0x2de28058e1740007223083080007a73083096e730800088932690e32d6246533161740000a00368be84577f8c38136ec7556eb82639c8d53a680f3fe39b15885237e1cd3688f30cf7c17476622531740c188990e3166530c10007c778e0a0755, 0x7714174393dc3c18cb6622f63770c188068667c78e17490e8708d67a38715c056e8840fb0668a646a1136c01992684be24a5730206e76e61af08927f4790c100067c88066279964487b79a8891746523168906b13133215da6e73082e62b424b, 0x3092600802d12f60000f305d6f56d02a507e11e46230900039b39c6866830688a65b01132f60000a06ec6eb82639c39b84577f8c38137558d53a680f1580cf0368be3fe85237e1cd3688f37c17470723e882507b81c05e8123ca15d3c8004727, 0x8f30cf7c174707282581c00472777141743907b3c18cb6620c10211986f57b52f629a77320678a32d77529e7f42bc2ef2538441dc5af6ae6d631b0720006f57ff02105e39b39c8c67a88d690b7aa7ab7ac7ad7af7b311b2f662825306487e4c6, 0x77f8c38138d53a637e8be39b03666280f3fe1581cd8520cf3687c10726820c102067a6513261d70720006826626f55e677a1dc6517ae29a7732067750c10000a06ec0368be84577f8c38137556eb82639c8d53a680f3fe39b15885237e1cd368, 0x6e06ec1583fe8708716447558128ba20e8a056914058e6b56b41901e14d86a825f1050d93215ba6da27d0d90008aa72e5f458e00037914014000067c6d62a64a40007223074a000001d3ca3ca0007a72ac3ca0000a07556ec6eb82639c845, 0x4172490c70ee6e76e66dc4a08a11408ba58e86d35b5f433d07200065087458e0d91400007223030d90008d56ec1580cf4396628708715c08676447558cb8443ca1d728b4a08a14a42e05ca2d90c72da3e80d96508aa72e1ff3165f55671e10c7, 0x31b2490006e768232167c60f4a400065388b88e8906885fb2530c70000a084577f0728ca0720008708716440720a07556ec6eb82639c84577f8c38138d53a637e8be39b0366628128d25c081c3fe1581cd8520cf3dc7273ed07b0041737713d6, 0x720000a08be6ec84577f8c36eb82639c8138d58d88ca8d23fe03666207290e88939b1588528f37473166b16af25b06a32637e1cd7558120cf7271733d681c00407b0564173dc3a65c024937787f4a402067a6d46cd6d31a427747707c6746c6, 0x32a82590a1d733769d0c70000a084577f8c337e8be6ec6eb82639c8138d58d88ca8d23fe1cd75581239b1580cf7271733d681c85200407b0564170368f37474398cb66207288932690e3166536af6b10c75c02494a48253e802049b67a253174, 0x1988be8d87477556ec6eb82639c8d58cb6620c72bc2ef2531748252f629a77320632d7757f48441dc5af6ae6d631b0c700002174705e6626ec8cf90b8d690c8036674f366686c1740000217b56f505e66229e67067c68378a7ef8a690b2f68d6, 0x7558126ec6eb82639c39b8be84537e77f8c38138d58cb8d88ca8d281c3fe1581cd8520cf8f307b00443972774705605e1734173d60720211986f50c17b50c73168ee78a32d29e7f42bc2ef2538441dc5af6ae6d631b0720008458c38130c16f5, 0x688238d58cb3b18b60ce34149b0000217b56f529e78a6838a68038952f60003166f57ff0211747aa9007ab8a37ac87e7ad6287b17af2490000217b56f519878a32d7f41dc6ae6b431b3156a879287e0c717400078f7907910c70000366620a0, 0x6620a07558126ec6eb82631665024988029e67068667c68365778a7ef8a67a811b1882f63136b51dc6e76e68731af6d032b6c019b49b34c8221111290b04d13fd09328326c52f4d80000a075581219b1af1886ec6eb82605b08507565d48a178, 0x11b6838a67ef2f603667c6868800a02590c14d819832c6d032a49b1d73376b368d6983133306576a616231c6e049b0000a075581219b1880720366ec6eb8266e76e61af49b34c8221111290b04d13fd09328326c52f49b0000217b56f5072036, 0x8507506465d48a05f1847c582305e8d507b3b18b65fb0006ec6eb82634c8221111290b04ca3fd08c28326c5255f10000a00362590c14d80217b56f529e67067c68378a7ef8a649b6c032a6d08731d733769d49b0000217b56f529e78a6707a8, 0x6eb8265f108507506465d48a05f1847c582305e8d507b3b18b674700049b0216f57ff7aa7ab7ac7ad7af7b362887e0a07558128a60366622590c14d831086c6c089517c19b67e7a811b1980726ec6eb8261d763b8646301626e03336da1af5f1, 0x7af7b311b1dc33767c62871963c63031631a68d6aa6e333274700049b0216f57ff7aa7ab7ac7ad7af7b362887e7a811b8c60a00362590c14d80726628a631067e86c6c032c8955fb6e78fe74763079b32f6cc5fb0000a07558121af17c19b6ec, 0x8c67a87aa7ab7ac7ad7af7b362811b5fb7b090066578f32a6d466688d4f35fb0007ae6f585b65074778f0008c67a80216f57ff7aa7ab7ac7ad7af7b311b86879c7478735756d03386b832a8936663127470006f58687a80217ff7aa7ab7ac7ad, 0x78a29e19866232d65077a1747f41dc6b36ae32e31b68d6a86d632b3216ce69d6808592590006f51980366620a02590c14d849b5fb29a77320632d7757f46501dc6b36ae32e31b68d6a86d632b3216ce69d6808590c100049b6f57ff021036662, 0x7910007a80216f57ff7aa7ab7ac7ad7af7b311b8c678f1dc6e68738746d032b3386b879000069d68d32a32b6668936d431232880378f0007ae7475fb0007224d84d800001d8754d80006f566229a7732c92598aa72e2c15c549b0000217b56f5, 0x366620a00728bd7550c18131ea8cb49b7907a88c66f50218126ec6eb8266e76e66dc8738741af3305756d090032b6e06d68a66c033319b6964a41c86a67e431c7e31bb17c5f108579107565d05f7c570375034039d0c012944f7a000080d3de, 0x3128037a00000366d66e00210a00728bd7550c18131ea8cb49b6f57ff7aa7ab7ac7ad7af7b37a86628126ec6eb8266c06653288a657533319b6da3216a631c68667e6281af87e17c5f108579107565d05f7c570375034039d0c012944f7a1000, 0x6f57ff7aa7ab7ac7ad7af7b311b8c67a16d06d432b7a10008733281d780369d32a6668933127a10000366620a00728bd7550c18131ea8cb49b7907a80216f57ff7aa7ab7ac7ad7af7b311b8c67a01d76b369d6983307a132b32a6d4666893328, 0x1dc6e760f1af5f108579107565d05f7c570375034039d0de12944f2f80000a075581217c19b0366338130728bd1ea8cb6b36986f72156e06d63336da3211af6a65f10857910752b62d765d54360e05f1e44a07c560c7030394bb4bb0007a8021, 0x5f15c50850647910752b665d54305f1e47c57033574b722f1b94c62f80000366620210a00728bd7550c18131ea8cb49b6f57ff7aa7ab7ac7ad7af7b37a87a16c03286d42f88126658a619b6d05757a011b1986ec6eb82689031217c68867e4bb, 0x69664f31a4bb0000360a00728bd7550c18131ea8cb49b7a80216f57ff7aa7ab7ac7ad7af7b311b8e61986628126ec72e2c14d86333165fb7907a07a16c06653288a657519b8ed6e06d63336da6963216a631c68668867e6281af87e17c2f8, 0x8a67a87ff7aa7ab7ac7ad7af7b311b0a07558130728bd1ea8cb1988126ec6eb82668667e86c65a6286c087e32819b89517c3178966964bb1dc3336306e76e01af2d85f10850647910752b665d48a05f1841807c55495487500c939d44f1110c9, 0x7227a07a20003aa40375a40d3b90cd8fd4340407e24327a00007558138bd1ea8cb6ec6eb82608579107548a0687c575039d11112944f79000072230660e0006e033331c6366a65480003223146344d80000216f57f97f8286036662650900, 0x216622f86509008a67a86f57ff7aa7ab7ac7ad7af7b311b8c61988126ec6eb8260c931018887e62867c2f66573136b51dc2003144d86e76e68fe8736163302151af7a16c019b54860e36256733d79081d34c8225f10b07401783a28237a27a4, 0x8262f86507f977a9007f88a62867a424988068667c2f66571883136b51dc2003144d86e76e68736163302151af6d063632b31e6c06e019b60e36279056781d34c8225f133d0b07401783a28237a22f80000360a00728bd7550c18131ea8cb49b, 0x88068667c2f66571883136b51dc3146e76e68736161af6d032b6c019b79081d34c82270374007b82307606b0664865f100001d1501500000360a00728bd7550c18131ea8cb49b7a80216f57ff7aa7ab7ac7ad7af7b311b8c61986628126ec6eb, 0x8bd0366627550c18131ea8cb49b7aa7ab7ac7ad7af7b32f88aa6507f977a9007f82865f162824987e0c93100c10000360a00728bd7550c18131ea8cb49b0216626f52f88aa6509008a61507a87ff7aa7ab7ac7ad7af7b311b8c68126ec6eb826, 0x35e3b63b93ba0040413b34053de17105634c44074c0b474339c7900006ec7556eb8268bd1e98131ea2f83fd3fc49b3e03447437034093578c923e40e5f100080d8fd49b0008e60b10b00c934c7fc7912f800080d37d0c90006f57ff0210a0072, 0x14058e8ba1400001e98132126ae6b41c821521a8443ca52821200072252852800001d5285280007222122120001dc20035b33d6dc7b17e20007227b17b100001d7b17b10002153072a85677b10007222942940007228837a500080d7907a4000, 0x3ec41714088929a7732c949d79979a7b521263332d88b84687d3106b167e65432531763f28700023e2e824d2b63165bd58b6af6b128726b09b10350c2120001e98136628706448712947e221214028b21a8443ca2155281400000ee6dc4a08a1, 0x23523500072250a50a00079979a7b584688b87d8903106b168867e6543251c88af49d0000a00728d08d35f16ec7556eb8268bd1e98131ea2f83fd3fc0c10366628127037507a434035739d23e74037f8231cf0403db38015d8b04257a5432026, 0x88929a7732c98aa72e2c15c587500066281279964416079a88932649d50a32d26f90f2350205263166d46d353a6536b11a427708080f65431087e3135da31468d69d68f32a8590003c600180c3b93ba19006e25f47780f00072223523500001d, 0x7e30fa32c1bb46a24c0644be67900f0458ba8a02d25be00f0006c075581287087156e6658a619b26c6ec2544c60686808ee6e61af2830894798ee00031087e6be6c00201d728b69f68d32c3305488ee00080d7788cf0006820201d76518c7000, 0x6b31dc6e76e61af28308947900f00019025f06e4768fe0000a06ec7556eb8260728bd8d31e98131ea2f83fd0366628d00c128781d7c58598755f12ce6c087087156e6658a626c3fc84a0b28c06be1110d03400348672b68c70c97e48ee68664e, 0x90a00080d3f83f800080d35a9050006668a66836856650fa0644f32ff46a8033d10dd0340000360728d00c16620a08bd8d37556ec6eb8261e98131ea2f83fd28781d7c585987587087156e5f184a0d03408122ce0346c06658a626c19b00f8fe, 0x90a90b26c26a6c090d0008fe6b31dc6e76e61af28308947990b0000366620a00728bd8d00c18d37556ec6eb8261e98131ea2f83fd28781d7c58598753fc84a0b25f10d03881cf34403e0c973881219b1676c02ff19a3ce3bd9053f84181ed026, 0x3fc84a0b28c05f10d00c93888cf1cf0c17c58598758c787087156e34004c03426c90d2ff3bd23e3a84ec0201d769f69d32a4ec0000a07550728d08d35f16ec6eb82628784a0d034003666204c8bd0c11e98131ea2f83fd81d7c58598753fc812, 0x81d7c58596623fc84a0b28c05f10d00c93888cf1cf8758c787087156e34004c03490d7e490a00f8672b681226c4ec6be8ee1116867e30fa1bb46a24c06551790517a4ec0000a06ec7556eb8260728bd8d31e98131ea2f83fd0366628d028781d, 0x87587087156e8c73fc84a0b25f10d03881cf8cf34403e0c97383408c081204c03490d7ec4ec6c06672ff26a3ce3bd3d13f81734064181ed0269052cd2f77eb2560684c60340000a07550360728bd8d00c18d36ec6eb8261e98131ea2f83fd287, 0x3c53bd15d0252e841858b17324c4342f787e1407eb78e4148842542bd2f05902f00000a07558128036c026a29f5933c53bd15d0252e841858b17324860a4ec0000360728d00c16620a08bd8d37556ec6eb8261e98131ea2f83fd28781d7c5859, 0x3a86be8ee11168667e60a6801af28308947990a00081e81d0f918406444960a00003400f0360728d00c16620a08bd8d37556ec6eb8261e98131ea2f83fd28781d7c585987587087156e5f18672b63fc84a0b20d03881cf8cf34403e0c9738812, 0x68368529f4f33c52f080322e2f00000a07550360728bd8d00c18d36ec6eb8261e98131ea2f83fd28781d7c58597ec6625f184a0d034072e2c18aa86731600f0345c501a2b68753fc0b23881cf8cf34403e0c97388c08124ec26c19b2f023e29f, 0x90b00f0006668a66836856650fa06425646a4c60998ee0000366620a07550728d08d35f16ec6eb82628784a0d03408bd0c11e98131ea2f83fd81d7c585972e2c18aa86731600f0345c501a87587087156e3fc0b23881cf8cf7ec90a6668a68ee, 0x6b46b26ab1dc7bc4a46ad0340000360728d00c16620a08bd8d37556ec6eb8261e98131ea2f83fd28781d7c585987587087156e5f18672b68c73fc84a0b20d03881cf8cf34403e0c97383408128aa72e2c131600f0345c501a2f08ee4ec26c19b, 0x8947990a0006674c76862560684c690a00087087156e0348c76628036c06674ec31587e4c76866572561880683136b51dc6e76e628389f4ec0000891af47589f00065032b6947793318806575aa3136b569c89f4ec00026c26a6c02f000065a, 0x7556ec6eb8261e98131ea2f83fd28781d7c58598758708718c75f184a0d00c93fc56e00f0346668a66bf8ee6836850754f380300f00087087156e7558120342f04ec07919b90a90b0340007558126ec31587e90a19b8fe6b51dc6e76e61af283, 0x6836850fa0644f380311107546a2870001e98131ea8e66ec6eb8267551ce0343db03400080d8270340000a00728bd8d31e98131ea8d00c10366626ec6eb8267552f83fd28781d7c585987587087100f29400f0000366620a00728bd8d00c18d3, 0x67c6867550c981333331c6e36da2157bd08512931644f6a91453214f76a61241240007a71451450003791451450002f83336e36da31b6d64ec8ba8a02d20bf6a86ad3210bf0007220bf0bf0006c66cb3364ec0006e06e231b2f80006668a66bf, 0x4c78846862542bd18851c0bf00080d9044f70000a075581215d0254181240000a06ec6eb82607200f8220368d00c18c78bd8d366264487087129456e7550c92878671e981207919b0bf8806837a31111245aa6e032c32f6230f205b45e0bf000, 0x403573a523e14041442515d0bf0000360728d00c10a08bd8d366264487087129456e8c77551e98131ea6ec00f8227913fe8126eb82684a3440b20d08de8c00c93883e37381737282870bf6c06672ce26a1244164f741802690519a2cd87e78e, 0x1ea6ec6eb82675584a3441400b228728700080d38428700080d08b1400000a07550728bd8d31e98131ea6ec00f8227913fe8d00bf7c570375035736523e1cf37f0bf0000a07550728bd8d31e98131ea6ec00f8227913fe8d00c10368120bf703, 0x31b00f00080d4982bd00075570375035737f23e2940006ec8bd7551e98131ea7910343fd6eb8268b82877032123652120008bd7551e98131ea7910346ec6eb8267037503a507b34035739d74323e2123e04170cd0250264162120001e93db813, 0xc18d31e98131ea00f8223fe7910343fd0bf88929a3267732c987579916049d79a26f50a32d52623502053a31667a6cd6d46d36b11a406a2128cf1cf2947c584a3440800d08de0c93e37381731244163c54f723e4183a802687f2bd32267c6d6, 0x2ff58b34a0006627996446f516049d79a88932626f32d52686753a3166b14a402021a3ca8446cd2122bd00072258521200080d34b0c10007558126ec6eb8268cf0bf1483a882e0bf00080d34a0bf0000a00728bd0366627558126ec6eb8268d0, 0x2071dc68d32b6ce69d85317400064610232634b8a83845e668d8e51f928d20035b56134b0003843278ae38400072238438400079a0217993273846513840002072fc2f420038438400042342529529b56538400032632d90f7e268d34b00026b, 0x6d06d427530529b0002bd66277358b26b34b19832d7e268d8fb32e1746dc1d821a84429317400072229329300001d29329300020729b2fc56829300001d2931d80006627551ea8cb2c90217b56f578a29e19832d5c52c11d865077a1745657f4, 0x3658123c715d3c93fc3fd2870366796d40206e76e61af08934b6860661884903840000640f91fa45734b0006c06be0758708718ba2d258c26258b4be05d87e8935fd05b32c62332f3332fa6e05fc2d82fa0006620215fb8c67a16c06468a632c, 0x8bc06f07b0264172b682e3a824d2e83168b81734322bd72e17429b8708713820d039d3653c92876626c06be6462081110752fa3843286d187332c18c8a63840000a06ec6eb82600f0728bd1e93827558131ea8dc8e60bf3db0c149b0d039d06f, 0x2b624d2e834a38465004b2623052fa88925904b0006c06be2fa6d06ce3282fa00058b7736c02fa04b0219004be8a605d89587e05b04b0000360a06ec00f0728bd8dc3fc3fd7556eb8263951e98131ea8e60bf3db0c149b8123c715d8983ec23d, 0x9759f50c33322a61022a0008658a619b87e63d0f263f8951af0898c744f88612967c2fa0000720a06ec6eb8268bd1e900f8dc8131ea8e60bf3db0c17558123c715d8983ec3fd3fc23d8bc06f07b02641749b8b817336582e3a8287395036662, 0x2bd2868657f87f92c139572e6336621028a832d2d860e06f36507b3fc3fd2871fc3820d039d3c91eb82e3a86656c06be8a620811107545e2fa89031024c34b68867e22a6800651fb0b50894b763c21b22a0006c023d4be26622d58d5950d325e, 0x4b2868656331fc8a87f832d7f972e2c122a26b2ff33259325e69432b2fa4be24c89362a32a34a0009016668a66bf6836850754f38032fa0000a00728bd03675500f8bc1e98131ea6ec6eb8268dc8e60bf3db0c149b8b88123c715d898173432, 0x6e06e25ff5f34570006d66e03336da21b08512945c42300060e2d826658d3840000a003675500f8bc0728bd1e98131ea6ec6eb8268dc8e60bf3db0c149b8b88123c715d8981734322bd1023ec3fd3fc23d06f07b02641736582e3a8287395662, 0x6e76e660e2d83843191af08958d47927c2816d734b00024d6622c96c06be0752086652c74be05805d4c62f787e25405b68667e7eb78b34b7ec8946803257f12c70006400580580000752082c987087138442332f2c76e34574a02c700058d264, 0xa07556ec6eb8260728bd3951e900f8dc8131ea8e60bf3db0c18123c715d8983ec3fd3fc23d8bc06f07b02641749b03666234a2ce22a2e882e3a824d2b62c96c06be0758708713820c08b81734322bd0d039d3653c928719b2c702118c56e8c7, 0x2f06658a634a0000720a06ec6eb8268bd1e900f8dc8131ea8e60bf3db0c17558123c715d8983ec3fd3fc23d8bc06f07b02641736582e3a849b28739503666234a2c92ce8706c06be22a8710752b624d2e834b89305d4be3846f06658a622a000]
private def c_0_4 : List Nat := [0x2c98708713846f034b0000a000f0728bd8dc7551e98128131ea8e60bf3db82e3a80366626ec3fc26b38209b8bc6eb8260c149b8b83c715d8981734322bd1020d039d06f3653c93fd2873958a838463304b2c72c98a666534b0008656338a832d, 0x1e98131ea6ec6eb8268dc8e60bf3db0c149b8b88123c715d8981734322bd1023ec3fd3fc23d06f07b02641782e3a839566226b34a2b62e834b34b0000a000f0728bd8dc7551e98128131ea8e60bf3db82e3a86ec6eb82639503666234b86504b, 0x49b8b88123c715d8981734322bd3820d039d06f36507b82e3a83c93fc3fd2873956622b604b2c90c02ce8706c06be8710754be05d87e89305c2c780402118c80563431904b0008656331fc8a832d4be2fa42300022a0a003675500f8bc0728bd, 0x3675500f8bc0728bd1e98131ea6ec6eb8268dc8e60bf3db0c149b8b88123c715d8981734322bd1023ec3fd3fc23d06f07b02641736528739566234b4232e804b04b00034b0a003675500f8bc0728bd1e98131ea6ec6eb8268dc8e60bf3db0c1, 0x28b6985fb22a0000a003675500f8bc0728bd1e98131ea6ec6eb8268dc8e60bf3db0c149b8b88123c715d8981734322bd10206f36582e3a83fc3fd28766222a04b24c24d87e86563378e8a832d8842fa8932412f04c606668668888604b0000a0, 0x23d37f6ec6eb82639d75581224c1b287e63d64289378e2238842412c70664c60770186c06be19b2081114de08c08e63f34b2831af18652f08e00080d37834b0006866888862c70002bd8652867f87f91028a866263332d6e73081d721a3ca212, 0x87420f0d960c2cf4b72ce2ff0775995938a61d325e64d4a607008e0006401d31d30000a07558126c06be6650760308a649819b4b700080d5594980007a72cf2cf0002d28ba60c4570006e66625fb8c67a887433a0766d032b3386b8423000865, 0x8bc6ec6eb8260728bd3951e98131ea8dc8e60bf3db0c149b8b88123c715d89817343222a06f36507b3fc3fd2871fc2bd1028658a866263332d3c93820d004b82208e4be2867f87f92c172e2d860e3ec23d02641737f82e3a86e62831af423457, 0x15400080d5574230007a72bf2bf0000a003675500f8bc0728bd1e98131ea6ec6eb8268dc8e60bf3db0c149b8b88123c715d8981734322bd1026622868656337f88a832d7f908e21a25e08e0001d73ca84421228b6985fb25e0000a003675500f, 0x4322bd65086d20035b33d7e27b160e2d858d27c6e127d1c65ff5893156942763054230008708711e98131ea7556ec6eb8263958121d721a3ca84425e2126b56b46ae19060e2d85fe58d2bf27c4236e115414356a25e00001d154154000379154, 0x25e00072245745700001d45745700020f2a23035694570006828708711e98137556ec6eb82639566260e2d858d45727c87469420f0d960c2cf0375992ce6be6460302c64be6740581fb4b42c60007556ec6eb8263952e824d2b61e98131ea8b8, 0x1e900f8dc8131ea8e60bf3db0c18123c715d8983ec3fd3fc23d8bc06f07b02641708e2e882e3a824d49b2b604b8220368b81734322bd3c928766287087125e6e76e628342372e2c131629b2c67e26dc6b32158a14a01c845769f87469d275305, 0x2bd1021988a888955b72e1741740000720a06ec6eb8268bd1e900f8dc8131ea8e60bf3db0c17558123c715d8983ec3fd3fc23d8bc06f07b02641782e3a849b39503666208e2b624d2e825e7732c958b08e0000a07556ec6eb8260728bd395, 0x8a604b0007556ec6eb8263956621e98131ea8b84322bd10226b34a2e824d2b62c917438425e7e221a3ca84429321268d6ae3161740006e66e77556ec6eb8263956621e98131ea8b84322bd10226b34a2e824d2b63844237e26dc31668d32e25e, 0x8cb4088dd8d138d81304b0000a06ec00f0728bd8dc3fd3fc7558bc0366628126eb8261e93958131ea8e60bf3c73db15d23d0c182e06f8983c949b3a807b3ec1738b80264324172bd10204b82208e26b34a2b624d2e81748702f08713846f0665, 0x18b18b00072229b2bd0002ba79a7990212ed4d56982d330386f5c329b0008d48e43568e37557e117444240385481a3aa4283d28e600a73d25e00080d72208e1740003ba3b840d7e14b308e00004b6f60720000a06ec6eb8267550728bd00f04b, 0x30f7cf34a38d0008027ce34a00002118c33f00085433f30500002186679a79985b3268708716f03198d48e44207018e37558e819f1a58097e14284088e535b07235625e3603da8e62bd17428d33d7895e904118b36e27227825a5372c6000379, 0x6e76e66f08657d038d88068665767c64c78e3163365606d289006632b30d8936c07e41c864f4234a642300030579a79902119f18b1a57d542871a40227227825a5374a600081e7303053c68127441af8ec6eb82674508990119b48a188423000, 0x8e52c604b30502186685b3268708716f07018e37d54a63fa28d33d5e93fb0003c66ec42871a8e34038e63fb3fa4423aa71c0ae3a14b43fa00080d37a4b40001730eb37a37a0001ca02179a79985b3268708713196982c604b81e73062586633f, 0x4b700087e81e73005d3db3630560284aa3bd1f650a0007a720b20b00072230230200073081e6eb8267450298188545823f27244b48f04b74b70003974143d02c42bc6034b700085c0424384b40000270294250290008093fb3fb00079a79935b, 0x3196256983148666f08b23c68d48bc74404b8a03628548ec4b781320e2145774b70008b28d404b73002186679a79985b32687087133f6e66e73c67448548ec6eb8267450898bc8a033d28d8806f01f92004b78ba30258020b50a1ce8e68fa1ec, 0x79935b8e533d7448547d58d48ec6eb5134cc8267248187458f04b43e85575593d08cb2c45774cc00072256e5770008e52ed2bc5c156e00080d55955900038b3897785590007180cd3e95570007018e35e950c00002179a7991ca85b326870871, 0x5f45820006ec6eb82675536a3db1488cf36a00080d36a36a00069879a79902120e21458258a20058200020e2145875820007226ee51300002179a7991ca85b32687087131962569831488028d33d4b78e535b50c3c68d44cc04b4b700073079a, 0x3cf39d16f0ea41a5990006ec6eb8268188547fa85c0340d036a8f539d3cd0cd3e95950007553573406ec6eb8267458188547f541f0b11ea8e658500079a79935b8e50218a03028131f920056f20b50a1ce8e68fa1ec50a00002158236a8a0362, 0x7306ec00175a40d3b93ba8b033e3e25fb0006ec6eb8268188547248f07457304b481e7558bc41342404123c7f559f5e900080d3ae59f00058585c6ec7553405958cb1ea3e84391ec3596eb82681881e7308128d440841315d0278b04157280cd, 0x7225e3053fa50a7d550a00074402179a7991ca85b32687087131969835b86633f6e73216253146e66f08d481204b74c73081e8548ba60e8ec51374508982f58250a36a20e21458a5993f20565e97244b44415fb3a52f57281ec3cf50a00081e, 0x80940b0004208d44285fc17440b50c25e40b00079a79935b8e528d33d4cc50c3c650c00080d3ad5fc0007f165c7ed31278b5f800002186679a7991ca85b32687087133f6e76f03193214b750a7158d48128bc74c8a03628ba60e5f858a0001ca, 0x35138e6eb1cd8615ff00043c7455fd00074881b7675fd1cd86134682a71834600081d7671cd5ac8613468135fc3f35fd0005fc84d5fc0007303ff0b08183430af1ce38323a23c4213cc5fc00081e7303fa33b80b02774541d82f41d0008d440b, 0x5900350006c06be2683750003fc3fe2523690003fe33b73085c0423e715843a8131ea6fb35f5ac34600081d34600b14736942533b23b81700100238f84e3758137244046f15fd82481633b0003465fd5ff3511cd5ac8618136f13460005fd826, 0x8b281281e30581a17340585c4145fd28f2ad29c23b1593e33590414392cc2bc2df5d12ad00041740f2fe2cc2c42bc6015fd00004b41d8b28bc3c687e81e73005d3056c089288000402835735923e1841993fe34636949047c37541402e04d035, 0x83643a1ea2ad0001ca04b81e73030502179a79985b3266c058a7f17ed78b65c87087131962569831489288087e86633f6e76e641d28d33d4b78b23c68127441af17c8ec6eb8267450890290352ad4063be85c4b48cf4121ea83603500042541d, 0x86604b30573081e05d0358e535b50c3fa7447d58ec81251374c17c81874582f2ad33e5fb3a57284123d44b71ea3fe7243e98f00cd5ce0c939d29d0ea0b38db0350006e76e61af0892834714b700024c8ff3fe4120007304063be85c4b40428cf, 0x72e60e58258200040b31032b86c8a250c00064664d32b40b00002179a7991ca85b32687087131962569831488087e8666f058a5f865a31540b03532b86c8a203500079a79958a7f17ed78b0211ca85b32687087131962569831489288087e33f, 0x3c66eb82674573081e0292ad81a3fe3e304241458a3573a63f970358a0003c623e3bd4051d08131ea7fa3e858a1cf3db58a0007228c258a00002179a7991ca85b32687087131969835b04b3056253148808666f03c68127444cc74c8ec8ba, 0x7248e659f6011ea8138f48f51d03b142d3dc14960300080d3a960100000b37837d3ae3a90b35ff0006ec7558d46eb8267458120c97298188545950d08137725950007556ec6eb8260538188548fa8f00c98e68f259f8d439d3cd0cd7773e95fd, 0x538188548fa8f00c959f5fd0b38d48e68f281272985c59563e3f63fe60c8f315d23b4063c317316e16e00072535200116e3fc3fe14b3d11cd14d3d83ce37c6eb0540b06e934916e0000537555ff60360c0006ec6eb8268188547558d48f00b1, 0x8708716f031962569831487e88086503531650c89204b30573081e4a63c681258274482c41d8ec28d33d6eb8268187450292ad17358a3750b03490b125c2533833995ab67b23b2fe3bc0350000b08fa8f038339967b16e3490007556ec6eb826, 0x87e05d8800356f04cc58250a82f7f15f82ad7ed65a5fb78b31541217c50c4714b76b83fe28103500002179a7991ca85b3268708713196256983148800358d44208094288e535b07225e8e62bd33d7242c45770350001ca79a79985b021866326, 0x81859533f8f08fa35200080d7fb33f0003c66eb82659f3573a60b12bd7127037132fe0006ec6eb8267557033952bd0001ca02179a79985b3268708713196982c604b73086633f6e66e73fb3c63057448ec6eb8267450898121af81e625423314, 0x8713196986252c604b30573081e4233148803fb3c68127448ec6eb82681874503541d8bc02928d2ad17358a3490b00b125c2533992fe39723b3527f550a40f8cb2bc57703500072250c5770002c42f458f50c0000cf39b39d74050a0006eb826, 0x1ea8ca8131f83fb8741dc6a272e8aa1ff5612c60007223fb3fb00079a7990218688668918692196505641f83fb00079a7993952b91ad2c68746a21dc2c60002c172e8aa5c12c60008656a26983168a556078e1ca00079a7990211ca85b326870, 0x8055e63208043273303166517da6b28897d93147318805ab00079a79902131882932e3195e65820000d920f86f56342300004b0a079a7992c67c28bd8c48131f83fb8741dc6a272e8aa1ff5612c60000a06ec6eb82675504b79a7992c68cb8f2, 0x6973188718704238138e01e91e700028d1f91e742320033d35b5614230000211e71f928d4238653115826985ab8a578e56055b6a26b53268666921c82077008fb3ca84421a5684230001988718308317be7c06357e41028a830d8658705f05f3, 0x7450292ad17358a3490b00b125c2533992fe39723b3527f550a40f8cb2bc57740f00073081e07e0806d258200002179a7990358ae1ca1dc8742321f18128d41e72c674c8bb2c600028d0a004b1e786531175579a7992c68bc8b91ca1dc874868, 0x67b50a8cb3c31ea8cf3e827740f88078e5f85606b206c80f3154ae5812f70687ea40f0003147c36166347c43305f80008bc2c602179a7990358ae1ca1dc87423273140f7d840f0008bc3c67448128d479a79973081e8548ec41d6eb28d826818, 0x7225815810002fc8fb5e75810008120356d46d38d41a43c674402179a7998ae1ca1dc87423282b8718308317be7c06358688bc2c673081e8548ec41d6eb28d33d8268187455820292ad17358a3490b00b13992fe38339723b3527f51f9200, 0x7991dc87423282b88078e5608688718308317be7c06355f86b23158876d464569b32840f35b8e58126d31a487069728d33d58142388c6c28133321f86df5616101356860003791351350007558d48121aa6ec6eb82681e74558206c084494610, 0x81e8548ec06c6eb82681874558268674c82f8bb2ad33e5fb3a57283d41f92001ea5617241648f01ec5576104970c94ae39d6df05e0f40621264640620008024644640006f94644640007221641640000358ae1ca3c67448d48548ec73002179a, 0x1ea8cb43086a2b939b5c48dc2a00bf56f3c73db15d2103c90620000ea0d043043000072286949700002179a7990358ae1ca1dc87423282b88078e5608688718308317be7c06355f86b231588740f35b8e58126d46d38d41a43c6744697865730, 0x8133821f92001ea8cb43086a2b939b5c48dc2a00bf56f3c73db15d2103c91e70000358ae1ca79a79940f35b8e58128d40211dc87423282b8718308317be7c06358686976d48805f869b0620c51e72c605374c5138b98bb4978e18133821f9200, 0x15d02733e7283a53d41f91ea7248f01ec5572c40c93db39d2193fb0ea5643bd4052a01ee5db4152d406200002179a7990358ae1ca1dc87423282b8718700628ef7da7db7dc40f35b8e58128d48686976d40c51e72c605374c5138b98bb4978e1, 0x8ae1ca1dc87423225e23725730582233b1e70007a71ab1ab0003791ab1ab00002179a7990358ae1ca1dc87423282b8718708686d43c68d481274440f8e535b0627318ef7d87da7db7dc1e773081e8548ec4cc74c5138bb49781874582f2ad5fb, 0x36e27e25126752f1e70007a727e27e0000622574204288e61e728d8098e50358ae1ca79a7995102ba2c60001e706280902179a7990358ae1ca1dc8742322572c67d525700072280d3df2c600037919719700081e7300628098e302179a799035, 0x33d0d95e806200079a7990358ae1ca1dc8748686970627558091e70c56f60350000358ae1ca79a79906280935b8e57018e34081dc8741ab0212321828e875582b8718706d46d381e1e728d33d58188c1972578e44203567e11743da2c6789041, 0x2079a7998e535b07286f6f682b0a087175587081232706274c8bb1ca8131f82576bd77320656229a8b98e12c60001e70a01e93fb8e02570000a08b98bd3fb8c48131e700003579a7990211f920020f56f1ca00003502186f79a79935b8e528d, 0x3497e93831f920036e2c600003579a7990212c68098bc8d400f0a02571f92008c48bd8d08b58bb33d36e00f0000d920f58036e0000210358098d48bc00f82b8718703270a01f10208133c18f11f828d8ca2576bd77320629a562257000021035, 0x8901ca0006e66e708906200003579a79902100f73081e2c68e535b86f06225e3fa3057447d58ec8121ca51374582f2ad3d45fb33e72800f00000f81e73003579a7990218098bc3c68d481274485441d8ec28d33d6eb8268187450292ad17358a, 0x2086585b2326e66e70621ca86d3166b31c83214a47e42b230d8a561263005d6aa3328ab64668d32f3103272c664e90132c65d62317c36e0006476603252c600079a79902103502000f8656e76e686d3166b31c87e430d8088068047d038d656, 0x42374c7734978bb5ea4cc00029a8911f821920657040f0000210350206e73df3df00002103582b87187032786531100f02079a7996e686d3166b36461c85ab68f6aa6ac3313df0006ec6eb82674575581281e73079a79900f808806804021035, 0x6e90006f93733730003423cd7506ea0ea44243144004005437337300080d42c6860006ec6eb82674575581281e73082f2ad3d45fb33e7285700007734978bb58356100000f02103582b87187032779a7993df8686927558128e589129a40f813, 0x28d86f8e579a79900f8088068040205e872e8e26b46b51c82f52328662193fb7d069b3116ee41538d2d586d8806565db2b42e63152c06002c00006e56e712c0884556ee00081e7306ec6eb8267558128d415d8b041a72816f3cf6ea00080d71e, 0x512326e66e706286d3166b31ca8aa3214151e80510006e767c2b22bc4aa5d81e81e800086581e05e3bd1f70f46ec6eb82674503502186f8e50203111f85ec56320b1df5646ee5c305130a2bc02e4b505100086505e0f44317558cb0210350d9, 0x41f8368f08f743942d1e80000210355700d928d8136ec6eb82674581875581230581e7308e579a79900f8088068040208655fb15d0278b033e7288f58f03ed0c93898d53a68cb6867f57723fe3730b07273bd41a6e91f73cf6ea35905e2c01d8, 0x36a6ec6eb8267451e81e920b41f7131e800072283520b00075535935734036a6ec6eb82674581885481e7308128d44081e885c8f54138f015d0278b05fb6867727283fe0ea7271cd41a3cf16f1e80007553593573406ec6eb8267458188547f5, 0x80d72138d0004033aa35f3057303fa7447d572c8128e94c874c8f73d68eb8610578cb2c03d42c000080d8fc2c000000f03579a79902175581236e82b8718703273df8686924cc36a1f821920656140874c1e94230511e85e9051000755357340, 0x3582b8718703276920514033aa30586f8e528d3fb7d54234283968e600a5612ba5d80007224aa5610002d33035c34aa0001821ab7d519714c42840227e25126752f4230008e738d7e00c94081280f811089129a5063fb0007a7128128000722, 0x6e66e71ca86d3166b31c84a43217e45db67c2b230d3102c686c68d3278708715ec4a660005100072260060000070183d5ed6000003c67e07448cb72c5ec5ec0007228a58e529b5ec00000f56064678e3328a56aa5db00000f79a7993df868021, 0x1720003ba7013823c03b283d83917274f74b1720003ba7013c083d3b817243f3823b237c84c0093bb03217200080d17b4a600064017b17b0003b83ba17b17b00003502186f8e579a79900f8088068040208650514033aa2c028d0d95d885b232, 0x1a51c832118c6aa6ac7e467c72408230d2bc05d5c347f03818c00072218c18c00086531102118c8718708815d86828748e52ed2ba86f4aa18c00002102067a8e52ed2ba5d85d80002de3ca8145c45d800002118c6828e531929b18c00080d172, 0x2b77240075632d528a13d5cb1555450510000d95615c37242d530d00078b87c7ee31e1ca0000518d44204288e602103525e0d928d40c8e37018654a681e73086f8e500f02079a79985b2325ed6e66e71ca32619f86d8703168716b340b3196f0, 0x5100003502186f8e579a79900f8088068048650518d44a642035625e7018e37558e842817217428d0d94084038e63533aa18c31182b3df8718688668708306b46b56973278316927be5db7c03156352f787e8877ea1ca31369b30d2ba1d62b0, 0x31e32f1aa18c66a67532a1d600008408006e49418c00001d1521550003df0518098d48bc2570a08c48bd8d08d31ad07200000f03579a7990210510726f682b3df0a08718687554cc8708b93278e16928133c01ea7734978bb8cb2c986a2b9604, 0x8306b46b56973278316927be5db7c03156352f787e2db8877ea30f4ce7e71ca7e831364507273081e85441d28d0d93fb3aa81874540302940f2ad8131731f920f58a5633cd3490b067b1557e93a13631d63970f405e6df12508246400f000190, 0x3aa7044c807200003500f79a79902123268205100000f79a7990211dc0206510350000518098bc3c68d400f04b36e85440335f7c63aa7044c800f0000518098128d43c68bc79a79900f80880680402103502086531182b1f13df871868866870, 0xf03586505131167d6e66763386788098d46878121888740218bc8a01f13c66e773081e85441d0726eb8268187450290682ad17358a3cd3490b07e93a12fe38311f35267b5088cb42d0941ea3e889f2831d60008093c68548bc40335f7c6, 0x6e76870216f60a07558121881af2578b98e18133c01ea8bb8ba8cb2b92d228d2b06082bf15533d5c625700080d5502b000080d55328d0000a00511f12578ca8d080e2570000358740518098bc8d41f11d60a02578ca8d080e1d60008c58bb257, 0x5100f0218d48e442035675518219f7e14284033da8e63aa71c3501d125127228d2b000080d53128d0007554033aa4288e671c8e84013b71d128d1d10003893a01ec3b272428d00000f65179a7991d635b03586505131167d6e6676338678874, 0x3c66eb82681836a7307245e98f00270c97723bd0f411f1f745330d0008e33c66eb82681836a8f181e7305993f205e05607f7244b45e98f03e80270c95573bd39d1f70f411f4532b700030505100f0217d518219f42871a40225127228d28d000, 0x20b4032c03aa38d20b0008e33c630581e8650216eb36a82620e8182b75701e820b05630d7e98f08fa20b0003a630d8cb81e1e807f05e3c66eb82681836a8f17300c935277285c0f411f4134530271f73bd30d00080d73935200081e1e807f05e, 0x3586505131167d6e66763386788746e768702130520b4083c028d3c68125fa18874c7e03aa8187457133954030684364384b43d01f820e8f00cd3e83a059539d55928159f3570f411f89f23c1ce05e07f5e94584530912263cc1f757120b000, 0x56f4e32001fe09455930d27f2834b53e83e20b70d45100b700080d53430d0007a71fe1fe00038b38167b16e2b700000f86505131168781218873079a79902140335f2c03aa8e98e78f70c98610f811a06850444b0fe0f800025781e7301d600f, 0x8ba5630d40002570358741d62b028d3c600f86505131167d6e667633867865179a79935b73081e08702120b0ee1f16e78121af0f86eb8268186871883058e659f8fa5fd8f20688f00c95957f511f0b385c3fe63e0b03f62b78cf1cd3db1f820e, 0x1e13e1478138d929134f0016f11e95fa79d14a15c39c7347460b137d42c3fb14a0003a63577037053fb0000b11ce38b3df0008123c68cf0d41ce1cd8133893fe8d56863a636e00005179a7990213db3c31f820e8b033e56f2003898d54318bb, 0x25689f0320008123ac23e4aa3c214b3ac0000c934b0b34aa0003c66eb82674581e7303573a63cc2bd3c24b43e81cf3ac0008123c638b3dc0b003214b3fe3bf3e334b6863ac0427410320000b18123c61ce3df0b03fe6863a614a7fd3f9401000, 0xf65986d3160b70000356e76e600f86505131167d68779a7990216518746763386781d635b25773081e0872b030528d20b3c68120ee1f11881af0f86eb8268180b774523c0b106836e4010d40323ac3fe3463cd72781a3e17508cb1ea3e8283, 0x8317be7c063500f5e68703276518653110350d433087e7da5f88ef6450d40005ab7ba3150d40008026200b700005100f80580479a7995e60210323278702fb8713188290b70d43293306216933140320008927a60d40000356e76e6865051311, 0x2002070684871641905656907731f80000518bb03249703500f0a01d61e78132191f85861e70000518bb0324978e303500f8d18cb86a2b96091e70000518bb0328b91e71f11d60006b46b23140f800005179a799032868021866697318871830, 0x1f15818bb8ca8d080e20b00079a79900f5e60510328680218666973188718708fb32765135b6d46d31a48653116760b768718803567d3380d46d91ca31261331e6df33164632c8058044f38800f874c8e31e73c673081e2c007e06c513570745, 0x1a418832c6ec6eb82674506848713519056569020720681325700079a79900f0215e605103286886669731887187032765133d8fb35b0a020b8b98e181320020756520b0000a079a79900f0215e605103286886669731887187032765133d35b, 0x3188718703276512c22ca5c52b00008e67147d57e08cb28d00020b73086505131100f03567d02179a7995e60328688666973188718703276766d33386510b76870d46d91ca31261331e6df3316468058044f38800f881e06c07e33d8fb35b6d4, 0x8cb2c22ca55425700001d1511510003791511510000c507220b00000f02179a7995e605103286886669731887187032765135b8fb1f833d70020b2573054033aa38d28d2b07487047495f23c64231f800000f02179a7995e6051032868866697, 0x80479a7990328680510218666973188653115e68718703276516760b768703567d6d33380d46d91ca4f38800f86d473074506e0800684872570008098bc0320512571ad3957e01ad00000f02179a7995e6051032868866697318871870327651, 0x8910511f14978bb5ea1d60001f88093c67448bc02103286679a79900f5e60518686973188718703276d46d31a48653116516760b768718803567d3380d46d91ca31261332c8058044f38800f815129a6901901ad72c2577c21d61ad00000f805, 0x69731887187070032765133d1f88098bc1f15e78bb3c67446d46d31a48653116760b768718803567d3380d46d91ca31261331e6df3316468058044f38800f874872c7c281b81873081e30507272408006806c8f0487383135207565257000032, 0xd46d91ca31261331e6df3316468058044f38800f872c7c273081e74508006806c48725700079a79900f5e605103286802186669731887187070032765133d1f88098bc1f15e78bb2572b08cb7e039525700005179a79900f5e6032868021866, 0x1f100f02179a7995e60328688666973188718703276513aa3954038cb1ea2c22ca81360b40f1f10001f88098bc79a79900f5e60510328680218666973188718707001ad1d62571503c67443276d46d31a48653116516760b768718803567d338, 0x8703276511ad8127558094030c535b8fb3aa3052c028d7d533d7002b042800a3960c50001f81ad41d74c1e71ad0001f88093c679a79903286802186669720b6eb8268bc00f5e605131887187032765133d7001ad2571d61f11ad0000518098bc, 0x8718703276516766d30b73380d46d91ca31e4f33126df8806133316680c58d48e44a64207018e37558e88091ab7e142840835b8fb6f625e3da8e633d7002b05f27247891972b42cc2e254300f00000f02179a7995e6051032868866697318871, 0xf7b50510008d48093566f625e7554033aa8e73504208e47e13da1d10ae3a00b41747304288e63608e88e370138737f1ec0273eb41c0320350000eb81a85c0d142f03200079a02186579900f5e680580403505131168767d032868866697318, 0x31668578e64d64628f87e58105d0f30c56c10d12cc8745c51a32d72c45375452762dc3f46a65ba2e90d40006c36c13273297b20d10008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036007719a1134440c5000, 0x1ad1ca00080d4dd1ad00005100f8d48096f625e33d35b1dc7867004d43567554033aa8e73504208e47e13da1d10ae3a00b48e878985c3e281a00a3870080077241747304288e63608e370140832d1a527885b5f286818b25a61585e4a62b66a5, 0x7e13da1d10ae3a00b48e878985c3e24281dc35b33d0d46dc1ab27e1ca1541d61e70d400080d5421e700001d2341d60008d46dc1ab8686e28096f625e7554033aa8e74203568e47e13da3501d10ae3a06e31274280b471d8e37015115f60fe16b, 0x7011641505f21f10006988d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d7303606e26e36ae1278686336dc31685a6aa6ce6cf0821a811e07e1a24501ca00005178632e8d48093566f625e7554033aa8e73504208e4, 0x3da3501d142878632e0d46983271ca32d1a527810c18b25a2340d40000517868d48096f625e7554033aa8e74203568e47e13da3501d10ae3a04287016b46b51071f11f823410c22950e10c00001d22922900080d53b23400080d4d91f80008e3, 0x4033aa8e73501d142826f27852653a77d31477e0a932210c87427219f1f122900080d5401f10008d48096f64203567558e47e13da25e4033aa8e73501d14281ab27e1e710c0000518d48096f625e7004d47554033aa8e78e47e142000a387356, 0x6b16544226123213172b63226e554b2e22b000029028f6892e90008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d6df6dd6c81231a22572b000080d4db25700000f6981606f58d48096f64203567558e47e13da25e, 0x2fb00005100f0d46f53274d44208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d7241eb00a3870080074283a00b471d8e68786982298858816d30d52b031d49d2e967a88b1ab30f2aa17a87d3102975ce, 0x31131d6a46df1a06dd31a2162a912387e62f36e65506c18e10544e4d604f1553ac56950f2101c422b2e56422b00008d48093561746f625e28a5e02e62e55b82e50007221683ac00037916816800078678d88b6b078c31162f29e36e00031b8c1, 0x22b0008d47558e47e13da80935622b1ba4e71ba00005100f0d46f53274d44208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a3870080074283a00b471d73040c2b032e8858816d36d40d52fb65167a, 0x31a2a912387e88788b62f36e6f717d6d36d464265528a16b06c18e1050d51ba04e4fc4e80ec2101c44d02e53ac04e0008d47558e47e18096f681a3bd4203563da25e4033aa8e73501d173036015522b44d52d04e01c25524f5bb04e00001d231, 0x88188b6cd67a5f387b51214400005100f0d46f53274d44208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d3a00b485c3e200a38700800742871d1743537301722b01a51a91448856a46df1a06dd88188a, 0x6f58676531ba3161c400065379979a88478e87e0d44968856f569782086617d1ba00064476f64b32632e6bd17d00079979a3158796546b436d3160d40000d46f532704e86714432e90f86688116b04e0006986dc49616b000871870885311, 0x30f77e6000a92ef3213f46e524d2e251a2b00008d48096f625e7554033aa8e78e47e142000a3873563da3501d10ae3a06cd6d36d467a0d52316746c631b2310008d48096f625e7554033aa8e742000a3560080078e47e13da8e82102a34e6231, 0x5cc2e50462e62e43f45ed24d22547151a2e26e53215b20506ba63133132a6942310002b428a5be2e50004208d48096f63567558e47e13da25e4033aa8e73501d127e1ab8e37014088e87892b64a60ae3a00b485c3e281a00a00800717477d2e9, 0x8818d48e37014087558e47e13da8e87892b64a68096f673036035625e4033aa8e73504201d10ae3a00b485c3e281a3bd02704134d00a0080077241744288e640c53a10320129623186f0d988f0206634a41ab27e2b088089067431428a2d568d, 0x1232164e72e50001606f58d48096f625e7554033aa8e78e47e142000a3874283563503da1d10ae3a00b471d7303608674a61c431188a23152626f88b6a405d0f32b01a80821254462310006e06e279b8a98672b000000f6f58671c488a6b1311, 0x78e5eb0ed87e16504a05d4442e500072216516500037916516500000f8d47554033aa8093560076af6f625e8e742000a0086b12968e47e13da8e82013501d10ae8e370140836078904134d1037241eb88b88e6a46546882dc1a93178c154a2a9, 0x8096f635625e7554033aa8e73504208e47e13da1d10ae3a00b48e878985c3e281a8e370140836004134d00a3870080071747304a62b63167766af6b11032012962e532d1a52786c46c366266f1151ab27e4e552a20824d6693f42e97c82ef507, 0x2e90f978e32d3165076c461a1112e500004e2316f54208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d0073a08812e542231087e88b64262a28a32d88c6c46c362c1150f24fb2e50006f588904e2318d4, 0x4083608e878904134d00787e62a28a88c4fb62c0f23eb00000f68365336d62f6543152e900000f05104e2316f54208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a0080078892e5683685884846653]
private def c_0_5 : List Nat := [0x18778c6a46df1a06dd29e36e88688731a06c18e10566e33366c0660fb44818700000f04e2311606f526f32d52661553a8662e93eb8793106b13ee40f0008d48096f625e7554033aa8e74203568e47e13da3501d10ae3a06c46c311561f8e3701, 0x5036bd33410340f18700069e6976a032d68e69032c40f0007a78023347b764b6b86c23396d067132c6277743103340000512e504e2318d48096f625e7554033aa8e78e47e142000a3874283563503da1d10ae3a00b471d73036040f88578831d, 0x6921dc29700000f05104e4208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a3870080073a07302312e51874a631168368588484665328f0f978e32d31687e6c46c36922aa05d0f33151152974960c5, 0x3501d10ae3a00b485c3e281a3bd0271743163156b46b21dc35b33d2c45d05c12ef3f424d2e52f831e2eb6e35f68a12e50000517868d48096f64203567558e47e13da25e4033aa8e73501d14288e640c32d1a527829751947010c03b2e50006bd, 0x2b08803102eb31e4f36e363a6326238a96306213362eb00088068768502148f8a58282eb00005100f8d48096f67307558e47e136088478e87e05d6858e37014083da8e87892b64a678a29e4033aa3560075e62904204288e67242bc78625e8e7, 0x5100f4a618778a29e8d47554033aa80935600704e5e62904204288e66f67242bc7867308e47e136025e8e73503da1d10ae3a00b48e878985c3e281a3bd02700a3878e370140888478e87e05d0f32e56460c56c332d2ce2eb5d23f400087e, 0x3108d48096f67307558e47e136005d18731185b4a678a29e4033aa35600704e5e62904204288e67242bc25e8e73503da1d10ae3a00b48e878985c3e281a3bd02700a38771d8e37014086605d22ce68d1dc6b81ae42308742f0000f312b447423, 0x5104e1875e678a29e7863f431185b32d2f84a68d48096f625e7554033aa8e78e47e142000a3874283563503da1d10ae3a00b471d7303608e370105d0f342f0c56c268d3331dc35b33d6e36b88a14a05f68686e61ae4230874230000513f4, 0x4cb3f400080d4cb4cb0000518d41873f431185b19778a29e04e8096f625e7554033aa8e78e47e142000a3874283563503da1d10ae3a00b471d73036042387e42f61661c1dc68d11307786c4b54230000fb0661864494b500078a5e629e30f42f, 0x28500005178632d1856246336b43341dc42300005118778a29e04e4208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a3873a04a63f431185b1974238a331687e88942f7ef2d661c32c6c261e1130f2, 0x5104e1875e678a29e3f48863158d48096f625e7554033aa8e74203568e47e13da3501d10ae3a000a3870f34280b471d17a73036005d8e878985c3e281a3bd8e37014080410c56c21154236154604fb86804a2856b45f233d285000640285, 0x1ba65336d3161ba0008803191985125ab2a68206dc86831900087e6473108804cc6c35e668f2f849631968531e4f36e36326235f06306213363190000214d931986882031900031932d6dc4d900032e6e26e331e68768548f0216dc86690f4cc, 0x3566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036005d17a0f31a36940821a84464cc0001a307e3191a30000f317a05d44531900005100f04e1875e678a29e3f48867863152856c364732d3101ba88478e28500087e647310319, 0x29e3f488605d17a0f32854d96c46c361561f1150c58684604fb68d04a28833d5f204e0008868d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036032d8672f862440b7ef2ae1a34cc6941254d90008d4420428809, 0x8e370140836004100a38742871d73005d17a0f30c566568d31185e35b33d4608685f204a1870000518d48093566f625e7554033aa8e73504208e47e13da1d10ae3a00b48e878985c3e28e370140836004100a38742871d73004e18778678a5e6, 0x7e13da25e8e73501d10ae8e37014083608e878904134d0073a085b6c411518787e78e88431185e88661f3eb28a8664fb2f60f218700000f8d48096f625e7554033aa8e74203568e47e13da3501d10ae3a06c411504e64485b0b48e878985c3e2, 0x6237bc32f3f46946d269c31d0201c82b26a73214db0008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d7303603eb11e3f400007e1a244a3eb00062a62c32c28500000f04e6445e64208d47554033aa8096f63568e4, 0x5232da4dd00000f6445e68867a368464287e78e88480389586728586663f4db62233331c62369432832b64c68d3144db00000f80378e8848958d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d1860fb36073006632c, 0x28a0660fb1864db1f40f24dd3f469431c6393326c21152084de4db00000f87e78e8848708718d47558e47e13da8e87898096f672442035625e4033aa8e73501d14288e68e370140877b62a62286727219f7bc31c1a52786a96e16943132d76a6, 0x71d73036011307719a4b54fb00000f88468486c7c86be7cd7ca7cc4dd00000f87e78e88418704e6445e64208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a3870074283a00b471d7308866426847a3, 0x25e8e73501d10ae8e37014083608e878904134d00a0080071f42890f25035030008d48096f625e7554033aa8e74203568e47e13da3501d10ae3a08e81152084de5030008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b4, 0x4dd18600a3870fb3607300663f469450450400000f87e78e8844db31104e6448d48096f625e7554033aa8e78e47e142000a38731c4fb6be6c268d50332c1dc89562369c61623232f3141c86a75040004208d47554033aa8096f63568e47e13da, 0x7554033aa8e78e47e142000a38787e78e8844db3114dd4fb6be6c268d5045031dc77b6226162327bc30f3142b26e762364c33618700000f8d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d87e78e88404e1874db311, 0x68d3108901dc2bc2906b84db6e68681ab27e2e23345d75a669765002324f1a547b10c52403b1870008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036008712b1ae4474db00000f18704e6445e68d48096f625e, 0x8a66666836852901fa0f94f38032081114e218700000f04e6445e68708718d48096f67307558e47e136035625e4033aa8e73504203da1d10ae3a00b48e878985c3e281a3bd02700a38700772442871d8e68e370140840c18705d17a0f30c5665, 0x7e13da25e8e73501d10ae8e37014083608e878904134d00a00800768368588428f1fa0f94f378e8038922081114e22e200000f04e6444208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d0075e61876bf, 0x4208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a0080071032012964e550e00000f64c5073286d26233f47bc62250800064c6453295070007ca7cc50400000f04e4208d47554033aa8096f63568e4, 0x7554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d3a00b485c3e200a38772442871d7308e640c2e28a63100660fb1864fb87e6be6c07cd78e5032cc2081115047c850850e6b335b33d2c45c504d1674b5508000, 0x7e13da25e8e73501d10ae8e37014083608e878904134d00a00800728f1fa0f94e253100000f6666848d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d7303604c76c087e05d17a0f30c551000000f18704e6444208d4, 0x4e5086666846447554033aa3568e47e13da25e8e73501d10ae8e37014083608e878904134d3a00b485c3e200a38771d73040c20811150e6b335b33d2c45c504d1675316857c878e87e05d17a0f34445340004208d47554033aa8096f63568e4, 0x3da25e4033aa8e73501d18e37014086b364f1dc32c3287ef64e5406d16996216e627219f2d733032f8298a71a52782dc5235420008687ef64e23286631153b5400008026296419093283176a053b00000f7ca8d48096f67244204288e61872cc, 0x2e05d15420008802a663b7b255300064e5401c85500008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036032c54507e1a211e31954b0006996d232954500000f6856668708716448d48096f64203567558e47e1, 0x7558e47e13da8e88096f625e4033aa8e742000a38704e5102083503561d10ae8e370140836078904134d1115316855347244288e61872cc6666440073a00b471d73005d17a0f30c57cd5047c878e54254b7ef5501dc3ca5530206516302bc290, 0x53400000f8d48096f625e7554033aa8e78e47e142000a38704e5085106666841873563da3501d10ae8e37014083608e878904134d20811153453168554287e78e7c87cc7cd54b62232c32a5451870003313336a66e133054b00000f5086848d4, 0x8d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a00800785e1c832b4bb6a96d12102a912321611c4e82a900001d54b54b0002a22a46cf54b00000f68453485e86c33231186754200086823286669731d, 0xf04e8708716448d47554033aa8093560076f67244208e47e13da25e8e73501d14288e65086846661878926be7a878e8847c87ca5426946a632a2a679f64e68867831154b0d98671a52782a986886610c69b8a14a02da2d55c9187000694420, 0x6f625e7554033aa8e73508e47e13da1d10ae3a00b471d7303608926be6bf78e11307719a8844fb5087e47e31bb05d17a0f30c554b0008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036006c18e10544c508000, 0x8e78e47e142000a3874283563503da1d10ae3a00b471d73036011307719a5087ec0c52f77eb2e24fb5500008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d73036005d17a0f30c50c500000f6448d4420428809356, 0x4694f81d83ca0235c56b82cc0bb0007220d70d700064000c00c0006400590590006f94b14b10008d48096f64203567558e47e13da25e4033aa8e73501d118b25a3168672851a527827219f53756300000f18704e6448d48096f625e7554033aa, 0xfb3eb3eb0008024a14a10006f94a14a100000f8d48096f625e7554033aa8e74203568e47e13da3501d10ae3a000a38704e6650fb36073006618754b8e37014088e878904134d6c01116440b485c3e281a3bd7244288e605900c4670fe0d70bb, 0xb471d8e640c32c3eb1936236d25467bc32f0202d50386e06c544548131d53411606246c46c0007a711611600000f8d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d11e3eb3eb00073081e07e1a23191bb7e3066186, 0x1966236e154a32803b2da6d16c544627219f2d70a347a59d01c1b45cc64228a17200000f8d48096f625e7554033aa8e74203568e47e13da3501d10ae3a000a38704e5506650fb3607300666c089518754b6448e37014088e87890417241eb428, 0x8d48096f67308e425e7554033aa8e77e142000a38704e18754b3503563da1d10ae8e37014083608e878904134d5506c01114283a00b471d6654b56447e487e50389520887087185c3e281a3bd0277241eb0078e640c1724a11d246c6957bc31c, 0x150006400ef0ef0006400b60b600000f8d48093566f625e7554033aa8e73504208e47e13da1d10ae3a00b48e878985c3e242871d73000a38704e18754b8e370140836004134d5506c01116654b516787e2081743530bb4a117212e0bb00000f, 0x8e73508e47e13da1d10ae3a00b471d04e55066518600a3870fb3607300666c018754b87e5038e37014088e878904134d11120864485c3e281a3bd7241eb1743534b54b10bb0b60ef4670590154a14e51f012e1f364c6b232819218b5464d00c3, 0x25e7554033aa8e78e47e142000a38754b87e5036658955633563503da1d10ae3a00b48e878985c3e27247300150bb04a0150008d44204288e68096f625e0f86b46b21dc35b33d2c46165c52cc0bb00000f8d44204288093566f625e7554033aa, 0x31128586663f63d32501500023267e6803250bb00000f04e5506651878d48096f625e7554033aa8e78e47e142000a3874283563503da1d10ae3a00b471d7303600660fb18601506c18e10544801500000f04e6448708711875506c08d48096f6, 0x6e65214db2dc6b80c332933069301500028b6d70c300000f8d48096f625e7554033aa8e78e47e142000a38704e18754b3503563da1d10ae8e37014083608e878904134d5506c01112086656441bb87e50378b8950156847e35317e48947f10bb, 0x7554033aa8e78e47e142000a38704e18754b8708716443563da3501d10ae8e37014083608e878904134d4283a00b471d7305506656c020811101505d17a0f33103158908a37e464e53132c3eb67364f6d286750e0201a52786b286818b25a2c5, 0x8a96ad6966b36306218681dc3366e717400087e63886779b17200031732563216700001d29912e00005100f88478e87e8466856834f304e8fb6c332d1c42eb1ba31504e0006bf80329c04e00000f04e0158a66662e201500000f8d48096f625e, 0x25e4033aa8e73504203da1d10ae3a00b48e878985c3e281a3bd00a38700800742871d73036070168388484678e87e05d17a0f304e6666476608fb15112e3156c366c65364664d40b32d2f829801717412744451410901700087e3156e3167172, 0x71d7303607867e532d7e32f81bb05d17a0f33154d931104e3eb6941251091870008d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d7303601a80824461090007ef67732604e00005100f0158d47558e47e18096f6356, 0x4033aa8e78e47e142000a3874283563503da1d10ae3a00b471d73036068464766066c18723132d87b87e05d17a0f387d1a04db6b131d3322c66b88af1d200005100f6848d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b4, 0x86561586831530c7ca32e2c52dc32f6e36e131d1f000061d6903172dc0006a86a631d2c500031131066b2990001f088456055b31568e1f30006c37e62db61b7b58844d43117c885b7761f000000f0510158d48090178a68fb6c37e66f625e755, 0x36e32d6f51796b090f31468f2c500078e1f388456055b3156b46b23141f300078e1f089031030f2b17c864766068866c3153117ca8657b530c32e32d1858676a86e36ae7ef2d631a1dc33a6811f30006c36c11f01f38903102992b17c864766b, 0x80d53d22c00001d22c1d200000f0510158d48096f625e7554033aa8e78e47e142000a3874283563503da1d10ae3a00b471d7303600178a68fb6c31d23100660fb18687e61c42f2312c532d88e06c18e10544801700078e1f01f37e62db7b5884, 0x8d48096f625e7554033aa8e78e47e142000a38735600800788484678e87e0c56656468fb1d21513156c229c2e232d1c42e54232e500061287e3158d48096f64203567558e47e13da25e4033aa8e73501d142861a3168996bd1ab27e22c2e2000, 0x5187e42f85b6423114810000510151518d48096f625e7554033aa8e74203568e47e13da3501d10ae3a001711587e8e37014083608e878904134d32d23142f6424a64cb0f28955da23100005178687b46c00080d4d346700005100f017015, 0x3608e878904134d00a0080073a06c229c1156be15146746c2314816f516088126f52653a4cb30f4d331466965e68d31118f6154cf1ab0ff4d118f0006c479979a6f564488969231131461a87e53b3106544d300000f87e78e64287a3116694cb, 0x77650862f6af4670000170158d48096f625e7554033aa8e78e47e142000a3873560074283503da1d10ae3a00b471d4fb3100fb18618f29d8fb6be18f00000f87e0170154208d47554033aa8096f63568e47e13da25e8e73501d10ae8e3701408, 0x4033aa8e78e47e142000a3873563da3501d10ae3a07303601130770c51bb7e34675e64817e488650831186c46700000f2e518f6848d48096f625e7554033aa8e78e47e142000a3870170c587e78e7c87303600773563da3501d10ae3a0113654, 0x18f6840174208d47554033aa8096f63568e47e13da25e8e73501d10ae8e37014083608e878904134d00a38787e61242368d68a3226634d91987861a032686731d42242200000f87931542342300000f0151512e518f6840178d48096f625e755, 0x3501d10ae3a07303604284224a623168d68a46c7c878e87e61205d0f33226b84db6e61ab27e22c2310000512e58a388a23178623100000f6c22e518f68401742278e7c846c4232312c719888786733331d6df42200068a7ca46c00000f0512e5, 0x2e21dc6f58810206d36d432c1d200068d64a6922e231630f61f2e20008d48096f64203567558e47e13da25e4033aa8e73501d14286bd1ab27e22c42200000f6c20151514201d22e518f6848d48096f625e7554033aa8e78e47e100a3873563da, 0x25e7554033aa8e78e47e142000a3873560080071d26445105e629c8926be7a854b78e30f5427c86167ca2a66a60080000158d48096f625e7554033aa8e742000a3560080074676c21d229c1d200000f0151514201d22e518f6840176c2231422, 0x4033aa8e73504208e47e13da1d10ae3a00b48e800a00778938785c3e281a3bd0150172e518f68400829d8fb8926be7a854b64478e0c55427c82f76947ca7eb32a2986a67ec2a679f2a968886631162a00800000f2e518f6840170158d48096f6, 0x25e4033aa8e73501d127e1ab0350c500a8717868851a087001531d33266b01700031036d65388531531632d68e0150000088d48096f64203567558e47e13da25e4033aa8e73501d18e37014081a52782d852400a00000f8d48093566f625e755, 0x6f56e386832f2dc2980000518711987868858708671d22992310008d41ab0088096f64203567558e47e13da25e4033aa8e73501d18e37014081972c926718f1d200086a27e52218f0000518d48e370140800886a4208096f63567558e47e13da, 0x66686888469778e8669002eb68e3152310002318d48096f625e7554033aa8e74203568e47e13da3501d10ae3a00350f34280b471d17a73036005d1d26c36c11f032e78e6e26e31ba0d11272986cd6981092994966d76c8339231000867172638, 0x5100f88478e8466c30d132e16b2e200000f6330088d44204288e68096f625e8706448a666687188478e2eb3153166b41d735b33d2c26dc2a82a90007222a62a800001d2a62a60002d93072a85c72a60000350c501723101700000f2316448a6, 0x2e53108908a329931164768804e1876f52aa6b12c64a468085632202069d0d507e1a231904e00000f2a90088d48096f64203567558e47e13da25e4033aa8e73501d18e37014088841c478e1ba3152e21972c926740b69718b25a2c151f2e5000, 0x6c31f06152998fb7002ca78e8460d12a932e69835b33d2c25c52e500079979a0156543156b16532aa32d3ee2992a900005132d3321a01870000358d44204288093566f625e7554033aa8e73508e47e13da1d10ae3a00b471d7303606332a97e6, 0x7014080350c501704e2e58708712d84208096f63567558e47e13da25e4033aa8e73501d12781a58a630787427219f2d25234220000217b06836853073070008c687332a5756664f33070000510350c501704e0088d44204288e68096f625e187, 0x8e47e13da25e4033aa8e73501d14288e66c36b97ae3292d30206216e731a62333a6d127219f52342300000f0088d48e37014080350c501704e2e58708712d88a64204288e68096f625e4224963ca8442de6988a14a05ca42200000f0088d48e3, 0x1a54208096f63567558e47e13da25e00843c8e73501d12784228e37014082d84233328a66443b23a00f37140b471d17a73036005d8e66e63074db2d30d986f0c34a08a15c901700000f8a688478e6856836664f36bf0088d48096f6420356755, 0x2d81a527852142200078379779579678478518331f6112e500000f0350178637ef3106f56666c089532c8966d07e43eb0c500000f0c52e54226bf6668a66836857c731278e8030170205757b232801700000f0350c501704e2e58d4870871, 0x350178d48094207148e66f625e0080202de3ca8446f51dc8638900c542331568d2ca7008fb5c842300000f0207ef6f51dc1988d48096f64203567558e47e13da25e00843c8e73501d18e37014080357e46b43eb2e52c125a18b6ce422853423, 0x80d4674a60001972c926732d18f53d6dc32e46700000f7ef8906f50351a97e46b43eb2e56d08731a90000c56f51980350178d48096f64203567558e47e13da25e00843c8e73501d171431568d6b332e1c86aa1ca27e1ab1a92781e71a9000, 0x86a27e1ab2e500a6972b06e34cc1274cc00000f4238d48094207148e60086f625e6f51a92c233d19835b2a86347ef3100350173567558e47e13da43c8e73501d18e37014086477e43eb6d06ce87332c27e1ab2e56c26c04a689e0f832961a4cb, 0x3b28096f625e43c8e73a00f37143563500b471d8e417a7307557e136005d8e67ef1a933d35b2c22a84cb3154cc85e6e66dc4db32d6b87ae1a900000f8d44200083b28096f625e43c8e73a03500352ae6f51983567558e47e13da1d18e3701408, 0x27e1ab32486600a6974cb00000f4230350178d44200083b28096f625e43c8e73a00f37143563500b471d8e417a7307557e136005d3da1d18e37014081986f51a965f6714db6e686a27e1ab2e533900a6971a90006f51984230350178d4420008, 0x350178ab2318676973118a32e54cc6772b065431732c3336234d10006f56b18673164cc0000511a94230350178d44200083b28096f625e43c8e73a00f37143563500b471d8e417a7307557e136005d3da1d18e370140884665f6464db6e686a, 0x4cb3100350171a98ab8d48096f64203567558e47e13da25e00843c8e73501d18e370140886a27e1ab8664d100a8717861a087d87031d3271d26886774d36c332c6794cb0006b179979a88b88e8c189065431a31787c4d300000f1a98664cb310, 0x4230350178094207143566f625e00843c8e73503b23a00b471d8e417a7307557e136005d0f34cb6e64db6b83278708711a53da1d12788e37014082d86e712d86f0d98e62d34cd0e15c95978a126d1e726d0007a726d26d0007220e10e1000051, 0x7148e64234cb6e66e78e37014081a90350173566f625e43c8e73503b23a00b471d8e417a7307557e136005d0f34db6b832764486e8708712d32d81a526d18919c55526d0007a719c19c00037919c19c0007a71891890003791891890008d41a9, 0x1a90350178662316d46d332c6c26c090f2310000350178d44200083b28096f625e43c8e73a00f37143563500b471d8e417a7307557e136005d8e64231a92d30d986f4cb6e64db6b832787087126d6dc2d94a08a15c91a90000088d4809420, 0x3b25c95844cb17d86a27e8665985140a317d0008d48098a16f625e4a04207148e68e37014080086e66e78745f917d1d886e5d917d0007220df4cb0008d48094207148e66f625e0082de3ca84426d4a08a15ca42300086728b16b6cd88a8a426d, 0x8096f64203567558e47e13da25e00843c8e73501d13b23a07016e66e76dc87412d4a08a117d2722a01d85165840a359717d0008d48e37014080085f95ca86a1d80008d48098a16f625e4a04203567558e47e13da00843c8e73501d18e3701408, 0x2d25232310000088d48e37014081d82d88094207148e66f625e2de3ca8442294a08a15ca2290008d41d81a51a969862528b4962298902290001a98d48094207148e600823117d2d96dc26d1d80008d48e370140800842387417d2d217d0008d4, 0x1d800066b66d32c42300031131d6242290001a98d48096f64203567558e47e13da25e00843c8e73501d18e37014081d82d82781a522923187486a27e1ab00a1d80008d48096f64203567558e47e13da25e00843c8e73501d18e370140819f272, 0x8e73a00f37143563500b471d8e417a7307557e136005d3da1d18e37014086886502e52c125a18b67e4224db33a2f804e6da6b733304e00005100f1a91d88717868461a087d30c8708903106b18a478e6546d46d351231787c31a22949d4231d2, 0x1d81988d48096f64203567558e47e13da25e00843c8e73501d18e370140804e3116244d186a27e1ab00a04e00004e3116241d86f51981a987485e1dc32d0c54d100000f3108901a96d36d41d86f51980350178d44200083b28096f625e43c, 0x8096f625e43c8e73a00f37143563500b471d8e417a7307557e136005d65f6718634db3391dc6e601700000f1d81a98d44200083b28096f625e43c8e73a00350f37143563500b471d8e417a7307557e136005d6d46d312004e67107e1a244504e, 0xc51dc33d35b2c28732a886a27e1ab6c800a6e36e21271090170000511d88d44200083b28096f625e43c8e73a08e40177ef7557e13607300357143563500b471d04e1a90d51a36d06f51980c51a60c500000f04e1d86f50350178d44200083b2, 0x1c530f12d67f0c500080d04e04e00087e78e8937e62db8847b578646761b85b31104e0008d48094207143566f625e00843c8e73503b23a00b471d7558e47e13da1d17308e63608e370140803505d17a0f31a91d81986f504e0177ef0d51a36d0, 0x1d187327e7146f58e37014081ab04e32c19886a00a2e587e3b23a08e603533d35b2c22a86346e36e20f81270c56941055111d615410c0c500000f63401787e78e8848d48094207143566f625e00843c8e73503b23a00b471d8e431c1a86841ad, 0x78e8848d48096f64203567558e47e13da25e00843c8e73501d18e370140871403587386a27e1ab2e500a04e32c0c56ae0d56c05104fb04e0000516f51987bf42f32e0d500000f01777b6d08d48096f64203567558e47e13da25e00843c8e7350, 0x4e00005100f01787e78e88403529e68465e78a3288a66c04fb10c00019804e0c56f51dc6d001787e0351ca6e36e210910900000f6848b331e1090008d48096f625e8443ca0084207148e62de2d94a08a15ca0c500000f6d001777b6f519887e, 0x78e8848d48094207143566f625e00843c8e73503b23a00b471d7307558e47e13600351860660fb3f41090006f519801787e8d48096f64203567558e47e13da25e00843c8e73501d17148e66d06ce04e2de1dc0c569833710910c86227e1ab00a, 0x6c232e2ca7008fb1a31ca33d35b2c25c504e00000f6f519801787e78e8848d48e370140800832d85e86a00a1a30008d48096f64203567558e47e13da25e00843c8e73501d127e1ab00a00a00000f78e8848a64c732c10c00000f04e01777b87e, 0x8e47e13da25e00843c8e73501d18e370140886769777631125a10910900085b8891972c926718b2c151f10900000f01787e1096842d604e04e00000f6f503501787e78e88477b04e3eb7e47e51988d48094207148e66f625e00810c7e632a32c, 0x6ad2d92781a52311a900078379779579678478564966218331f61118300000f04e01787e78e88488110962a1a37761a600000f05101787e78e8848d48e370140800878632d85e86a00a1a300000f04e01787e78e8848818d48096f6420356755, 0x43c8e73501d18e37014081a68708711a931186762a2d82781a52311a600000f01787e78e8847c81a68a66224c733387087164464e04e8d48096f64203567558e47e13da25e00843c8e73501d17148e66771832328c74dd79e30f5e10201c8634, 0x220000460105e51d60007a78023357b57b97866a387065279f3276631ca0008d48094207143566f625e00843c8e73503b23a00b471d7307558e47e136007e1a244d1a900000f01787e78e8847c804e8d48096f64203567558e47e13da25e008, 0x1ca2166c81d886a1d21f088c32c2ca7008fb1c533a67f3ca8445c810900001764287e8d48094207148e67558e47e13da6f625e6fc40c7018e300887463d2de3ca84433a1d602263f04f1f41d800080204f04f0006f94a804f00004f0225ca03b, 0x2030e67f68164f3251a900000f01787e78e8847c804e8d48094207143566f625e00843c8e73503b23a00b471d7308e67558e47e13da3608e37014086fc0351201c38811091a316077665488662f2c76af53a22906c10518e52626f6dd6df1a9, 0x6f64203567558e47e13da25e00843c8e73501d18e37014082d82781a52311c300000f0172f77eb6447ec87087187e4c778e8848a61a610904e8d48096f64203567558e47e13da25e00843c8e73501d18e37014088868672d82781a52316d4285, 0x7c877662f6b06af06c10518e4481a600000f04e01787e78e8841a61091a98816d402032788f66330f10900000f1a61090172f77eb04e87e78e8848706448a64c78717ec1a93111832328c77bb4dd5e16501c36a82f86363331a900004e8d4809, 0x5047cb1d888686723169b2c125a18b4221a90007a73353296632310003113166501d800004e02001787e32788f66330f1a900000f8d44200083b28096f625e43c8e73a003501787e78e8841090fb7558e47e13607300667143563500b471d186, 0x7c85047cb1d83161c36a833500005100f1a678604e01787e78e8848671a31c38a64c71a962a32c6d41a900000f10901787e78e8847c804e8d48096f64203567558e47e13da25e00843c8e73501d18e37014080351a98706448a68714fb6be7cd, 0x7861a933540c1a31c38a61d84fb46c7cd10900005100f1a604e01787e78e8841a93112327868d48094207148e66f625e0088292d94a08a117d3eb40c0007223eb3eb0002d330386f5c93eb00005100f04e1a601787e78e8841a93112327bb786, 0x8e37014082c125a18b4221a600000f8d44200083b28096f625e43c8e73a003501787e78e8841096840fb7558e47e13607300667143563500b471d18665031122964262a0f83f469406c10518e4481a300005100f01787e78e8840357c81091a6, 0x29e78c78d04e02026d0c50c500000f05110929e78c78d01787e78e8841c31a31a664432d00a66261531100a00005110929e78c78d8d48e370140800886a00a00a00005110929e78c78d8d48096f64203567558e47e13da25e00843c8e73501d1, 0x830500a00000f03501787e78e88404e10968400a8673110088662321d867464465262e1d21f06c46694fb32868d6d431488f00800005100a10929e78c78d04e8d48094207148e66f625e0080c56dc2d94a08a117d3eb00800005100a109, 0x723c66eb1ea8263838180ce0b18fa03500000830581e8e60170358098bc0723c68cb33f2bd3570170000083058e60177e981e71423c28d7d53aa8cb4038df2bd5953570350000088e630581e4093fa2c023c7d55708cb1ce3f28df2bd363017, 0x86f8a10d94a05c917d0006746c631b10900000804e74830581e7308e68ea75582a3c68cb3907450c53d04b43893803a52150294a04578a10c500080d7540c50000172d904e04e00000803504e2c01ea57004e0004a08a13eb04e000008305809, 0x6ea2191a91f73595dd05e8916de6ee5f389032130f63017d0001ee0d037f1a90007550ce0c93c68f22d50d91a38bc3833992fe1ec16e0b32748213bc1a688024b2b42e658c1a30002bc2ef2535911a60004a00d986f8a15c91a30000080722c0, 0x5fa7073e80b21c30001e34571a300000f0088668676972e531665331164490f02066310904b04e72488f30581e7306af6b12d517d7558f282a8123c64b48183e80ce5570c939d0f41a341d57082f23786f8a11ec4067284970ea0273db3bd405, 0x3c317323b41a4070282c31e23596cb1a187f2735201d20000082197553c681204b3051d14132ad3c389117323b56a41a49728c6075e02e41d100000821975581281e7300278b06ea3bd4313cf3591f749705e57c4a92e61d10003aa4031e9854, 0x8f282a8123c64b48183e80ce5573410c939d03b0f41a381338b5592198cf1c37110b263e3fe1cd25b1d11d202715d8b06ea3bd41a3cf3591e11f72f505e5ba6ee0a63216d512c0884631a30000086af6b130525b1cd7558cf3c681281e4132ad]
private def c_0_6 : List Nat := [0x8802b42e624b58c1a300000f0084a00d98678666972e531665331104b0c517d04e64490f02066386f8a11a34033aa8e780a7045f71a300000f00886f0d98678666972e531665331104b7242da6e02b81092d564488f02030581e7306af6b1755, 0xea4056ea3bd3591f705e6ee4544a73210c60886d503b00000f0088678666972e531665331104b04e7240c564490f0206631092d588f30581e7300d91a38098bc0723c67048f28184b40290ce3e83973835577070b21ec39916e8212743bc1a6, 0x1a30006e26e33338ab3316946aa32a31487687e17d00000f0080208678666972e531665331104b30581e7306af6b104e7487240c517d2da1a33fa2c05135707d581b8181ec1e38124b482f2370ce3e84067283410c95570273db03b39d2190f4, 0x8267558128d46f51796526af88969769b88a32d31d62a8871ca6a36df1aa6d431a1a465519061018c34c82280e12311c0b04d63fd09627d2775370960007e61f32db7b578e1f01a36f51796a26970204ce1a300078678a32d29e6ae30f32e5e6, 0x8d41a41aa6ec6eb82631188a04b6b174519018c1c30007b57e57868687e318531e3116801a300078e7e61f32db8847b56131bb1f00f81a33140967e578678a1dc7e332d29e69730f3265e67ef2d632e33a6e26e368131e09600078e8846ec6eb, 0x6a488488a1e100079876f65268431064161c3141d20007558d48121aa78e2db8847b51bb6ec6eb8261a433a1a36f57b81c328686732d78d88b78c31d29e7f76dd62f31a1ca65519061018c34c82280e0b03fc3fd25d27d2775371d1000755812, 0x28226b4c51e339d10346844e08f08f0007558d48121aa6ec6eb82674508449485481e25b3cd4781e24c42652508e68f359f0381e33463e82d91ea55a8f422900024d2820b34bd34005e1e30003c600180c3b93ba1aa08427d4781e200078676f, 0x6eb8267450840668188548888121aa4940712293fe08f47809525824546844e4c147b0f705e1ae0c935734b0b30710006ec6eb8267558d431104b81885481e81208f59f3570b127425005e0c953018634b12c0f411445d08f0006ec6eb826755, 0x3bd4051ee1f74150cd39d0f412c4550f700036a2196ec6eb82681885481e7307558bc4087131e98d54387240cd8f039d0c97f55590f412c59f35723c1ce05e3cc4553c21f709500037919108f0007558d478e88431104b81e0877b531c1e16ec, 0x85c04233e3524054154240b11e109500080d8341e100075536a0f71e93a63f209581e0562196ec6eb8268188547308f54138f00270c97723bd0f412c1f745519100009581e05636a2196ec6eb8268188547307558128d47248f00c95e915d027, 0x6b11d23133251901c806e68d6aa6146e532808765e07119c08f1a135905e07809548a1860f78f07243b13951910710007222dd1910000c934b12c0f411445d0f700009536a6ec6eb82674581885481e7307558128d40560f71e93f24d23a6191, 0x7e61f32db78e1f06f51796d43270204ce66386730f19168431e1d100068567931119100009678e7e61f32db8847b56131f06ec6eb8267558128d41d17ef88162a6d36d131131632702004b6778884ce81e85481874531c06630f29e78a6af, 0x8267458128d472985c5950384390380008cb0382da55a0380006ec6eb8268188547558f00b17248e62d91ea2d355a8f41d200037919419400032533a6b14bb78a29e1a300009678e7e61f32db8846131bb1f00711d17e51a37e332531e64f071, 0x8f0006ec6eb82674581885481e32d7558128d46d41910201886e508708f4860780743573591a70ff19c4871d20380380001e10a445144e0ff0ff00047847b2581e10006ec85475519408f4871d203859f27427a53f08f0007550c93ed6ec6eb, 0x67468d61406632f65e0381a40804871866035ff34b24b27a08f3573a60413a30ff3527244b43e84382b42da2c32d455659c27503800080d3b30ff0007550c96ec6eb8267456220808128d41a48547295950b385c8cb4393fe2b42da27380f59e, 0x31d0380006e30714cc78642f32e0710003256da6328683136f56af86731607100009678e7e61f32db8847b56131f06ec6eb8267558128d407188762232d6396e06e231131632e04b81e8547451a342f6f51796b17766af19006e7c8314313684, 0x6eb82674585481e75559f3573a625c0950414782bd4b43e73e827b08f0001ae17a4830710007e678e1f01f32db7b588409603836e32d2c578a18542f29e31132e30f6e26e388803800009678e7e61f32db8847b56131f003807132d78688b6df, 0x5ff34b0c90f412c46312508f68d0f70783577295950b385c3fe43925b0b01e209608f00000b3aa40381881e85c75043b3e81ea6ef38b7780960006ec8542742537550c96eb8267458128d408f72959525c85c8cb4392d52c42bc5a108f0006ec, 0xa500008408047a18500007c0807300f700087e1ba3158806ec6eb8267558128d47996f52aa6538a46b179a86731031719029931166068804b6773252f881e85481874563205d06e0841aa1c36d419132702031a4a46e5621338087694071603, 0x8128d41a41aa17c17678b18c8947f118500087e31586869733964d8667ef6d06ce0f70847558128d41a46941aa8806ec6eb82605d08747f07117c17678b18c6b57f189431a6386a831104b85481860325c0c934b0f412c46246309f1855380a5, 0x87e3156ec6eb8266e76e586869733969405a81d34c74582280e05d0870820b03fc3fd28127b24c4c105a0007558128d487e31586869733964d8667ef6d01a46ce1aa8800840f70a581e04b31163831a18547f05f05a78b4948941907f105a000, 0x74582280e0a504b0b08bd17c17a3fc3fd78b28327d7ed8948a831a0f963863062131133657521732e6c35e63266976d48685414aa11d8f18131ea20f0ff7a404006573b1fb07d4581d20006ec6eb82634c8220b03fc3fd27d24c28352a0a5000, 0x3e801607e67731164607811445d1290a847b27d3fe4aa0b23a63800410277123c223c0160004bf4b927d3fe0b227b3800272360165760160008128d417c05f4831e100087e1ba3153256b308f7f17558128d41af1aa1028806ec6eb82681d34c, 0x72e6331b56dc49e31151232e0416466c32872ce7730bf29a8aa5c51b50006336dc31631b5f33201b500075587e8d48121aa0841e16306213365756d420f3156ec6eb82681e85481805d1ce2740b14834a90c917a1301b534b3db0f43f21f74b4, 0x82832e6c332669786849e31569c6386b32002150161b53f28b98bd8c401600087e1ba3157558d404b31164664d21732e6c332b6971b58b98bd8c41b50007551ea8cb7911b51b50006ec0343fd3fc7556eb8267138d404b87e1ba3158808682c1, 0x1e21e30001cd4b33dc75a1ce3a71ea1ec7241e20002067558d41b51e98e08ca29a7737751b50002067558d47c28b977329a7751b50006600381ba08f05a1d20897558128d41af1aa08487e1e18803257f178b89431a6306213365751027ed8a8, 0x63062133657569c82832e6c332669786849e0168132061b581e85481805d0b14830c938317a23c34b0f41309086466b83113386770160007550c93ed6ec85481e8136eb8268128d41301f73898d53a66867293fe3731e33bd3c3027130000722, 0x18c34c74582280e0b03fc3fd27527d25f53705a00066003887e1ba3152b008f0166e31728a96306211676ad6968683366e701600066003808f10287e1ba3158806ec6eb8267558128d41aa05a1af3257f11d20840891e178b7ed8948a831a638, 0x81e05d0820870715ff60313000003808f87e1ba3156600161dc8966b332516761455351263062105a3375756986d432e3266c30160007558d487e1ba3152b08121aa08f1dc6b31906ec6eb82651263062133732869869d6c132e68d32b6d31a4, 0x2361b58131ea8b98bd8c421700075581281e05d48317a5ff6032360001dc71968d6d469d32b22900087e1721ba3158a96216307558d42b081208f2eb6601741aa3361301dc05a8966142170002b07558128d46e76e586869733969464d31104b, 0x8291dc85a6982450007558d487e1ba3152b081208f2eb6601741aa1d23251af0840897f16b31e11dc78b8287ed67257533a1d20007558d487e1ba3152b081208f2eb6601741aa8e61728a951232e6c32172291301d21af0840891e1575326697, 0x8290216726601d28807b22456e53386d01a41742b01aa13063831a1852500f747f05f0f70002171d261478b1ba08f87e3152eb66017425055305a2500007558d487e3152b08121741aa2eb88013082886563867231a1a48947f119018c250000, 0x4022824a61d200000805d0874033aa8128104c80c91aa07181312834b1f721d0f445513000005d0870710710006946aa6d731433887e8760f700003887e1ba31508f2b02eb6600168e61748f20840f70160007558128d487e1ba31508f2eb217, 0x65331104b30581e73064490f6af6b102088f66303b6e36e217d0166ba6c34033aa0f731c0826842c630f6e587e1d27488ea7493c671a1ab19740040228226722c03b0000082c04033aa8e780a07235f30581e7301307011ab70a40871471a400, 0x80a0723c671471a7011ab1974024082672c918f18f0000082c04033aa8e780a35f3057487247048ea7493c071a4020ae3a03a10f70f700080d0f70f70003a71ec8503ad1d03da3877891eb0cf0b23e33e237a0f700000f0088678666972e5316, 0x31488022c00000830581e7306446af6b140335f2c03aa8e70f718f7d58128e94c87e00c91a414987f19786138b7f56861d20403fe43925b2732c32d45202170007227701d200000b37d4033aa3a63ae0cb3dd7481970000080f72c04033aa8e7, 0x6926a87920c787e71931569d68d32b25800000f0088678666973162e56536b16af7ca64431190f04b73003b6d36d467a6cd88c10921722c25061c08f89078e7c803b00088c32c6c261e32a31369488077925000088c01632c6c232a69469d779, 0x6ad25e00000f6f57ff7aa7ab7ac7ad7af7b36976161dc6ae6b56b469290025e89031589662822988d26500000f6f57ff7aa7ab7ac7ad7af7b387e6426283112f665731325e00005100f80403b6f52e569778a7bf29e1dc8086ae6b480732e31b, 0x66668e2eb31529900000f7a82657ae6253306e06f57ff7aa7ab7ac7ad7af7b369790025e62887e1722678a326d00000f6979008a68c66f587e8801722eb89e31186c6c089533332c31769626700000f8a67a82657ae6253306e089068425e7bc, 0x7ad7af7b38c67a82e569778e6288848906842f68a631163931c7bc6e16ad3136a833069288c1dc6d033432a25e00000f03b6f52e57ff2587aa7ab7ac7ad7af7b32657ae62526d29978e62888425e25800000f6f51838c687e17231166567132a, 0x7af7b311b87e26517279b8a36e026726500000f87e3108808a66e36e231a3336386c03118a386c26500000f7a86f57ff7aa7ab7ac7ad7af7b311b8c62e518325e8802996e36e231a31e63866631166567132a25e00000f6f51837ff7aa7ab7ac, 0x73081e30535f8e706c07706629970a71471a3b24003a03a12b80fd71d89b29900025426a25d4c32b80000080a035f8128e91a419018814948786126d29900081e73007e0806d026d0003143136b526700000f6979007a86f57ff7aa7ab7ac7ad, 0x39b11c0fd1074d02c500000829901e13e7553c629134f8121881901a42c52db81d2dd06c0770663fc3fd2b82b800001e13e7553c629134f82234c80e0b02dd00007c06e4870682db00081e74506c06626d4872c50000084030a00722c00f73aa, 0x7a86f57ff7aa7ab7ac7ad7af7b311b1888c68a632c6d090c3fe7d625d2542750b20b152d34b1a229900000831c32b6d029901e75513e8123c61a419018829134f2b87308238250532c51131050b20fb4cf3fc3fe19a19627a27353e19600039d, 0x3fd9032752c500000819b18819006e0680794862b800000f0086f57ff7aa7ab7ac7ad7af7b36282f66848a67a811b7300a005301e75513e8123c619018819b29182534f8237c905b0752993fc8be25d2540b252c39d09a0f245e29900000f008, 0xf0087a83306f57ff7aa7ab7ac7ad7af7b36286849008a611b8c61966c03342992c52db3c64283fa8097558e64a08448a13ca0f72de2d95ca1960000083057d58122b882233b2db00000f00832c6d06840a07558123c62b881d2dd07e3fc, 0xf25803b6f52e56977ff7a87aa7ab7ac7ad7af7b311b25e9002656280f88906842f62676576a831163931e31c6ad1966e119600000f6f57ff7aa7ab7ac7ad7af7b362868490031c8a67a833019669429932b1dc33419600069468d32b299, 0x86eb82625e8121901a43fc8be0b239d1231201074d612300000825e8121aa1901a418c81d82206c2650a080e2dd8f18f23fd2c57a427725f07d47732000080d7352c500000830533b2650000087557d50a085425e0000083c67550a018f18f, 0x5100f00803b6f519678a29e2582e569778e42f30f2d688432e7ef6e36e26ae1dc3146a831a68132567f31031c6136d732c3397f36ce6946c87f23297f068b78b18f25e8121aa3208257300a00536eb8268237c905b07c12327424b4c0320000, 0x536f52eb6721a478b78a29e40b31117263824531a0817f04947f206a7f38953282c668a68132b69433f47a2742730a13503fe4500657d60f63563600006f946b35600080d49c35000027b27d3fe33f0005757b287e6e363279b336630335000, 0xa02dd6eb82603625e81219003b32087e3175756f53152eb6721a42b07b219678a29e2e56971aa18c82582336088c32e24529831168567131a3396a86306e532129800029861a29800005100800f87e2b025e8121aa7b25750a02dd07c6eb826, 0x6f52eb67257578b7b219678a29e2582e56970360a02981722452c56a86386303113216716e533929800005100f25e8be2c53fd78a29e31a1237f08237f20167f332c2c500000f03b6f52eb6721962e569732e17288c31140b17200005100800f, 0x3173155752eb6722983c618f8e370180975518388c8fb0a02c01727006ae35b33d5f217200000f00803b32087e3173356f53152eb6722b057525e8121a41901aa29873030518c33b82229800005100800f32087e3152b025e81203b3173351aa, 0x3fa8097558e688c70033d8fb35b0f72ca2c25c532000005100f03b6f519678a29e2e56ab6b22580f829887e6b41dc1ba6976d067332a33933465f32e89e6e363831a2c500000f87e7ef89d68579b31a6e329800000f00819603b6f52e532087e, 0x6bc63033633500000800f87e73081e05d6e33601aa47f17c78b6147f033631a63037a0000840826e136000000825e3054032c00f735f3aa0178e98e74c87e02c218d1490c919768686138b7773fe34627325b4395202d43350000083c642818f, 0x3c607c08147f05f82533f47a2752773fe3dd00000f87e6f52e56b41dc6b269763863089e3216716e53393ad00005100f00803b2586f52e51720f87b287e6b41dc1961ba6b26ab78a29e32c7f37f232025e8121a43356eb82674526d37a32e79b, 0x6c83eb07c08135047f06505f82582333f47a2770a13fe4503567d60f63500000080a07558121a43c68222dd3fc3fd27b24c2775273eb0000080a075581217c1aa1a43c63396d73dd2dd3fc3fd27b27524c5273dd0000080a075581217c1aa1a4, 0xf0a075581217c31a6851aa01e13e3c629134f1a405307c06a08149447f18d05f8257c58230580a147a2d127d2533fe3a82550f600000f01e13e7553c629134f2740a18be4503560f60a100000800f0a075581217c1aa01e13e3c629134f1a4, 0xf05103b6f519678a29e2582e56971726b46ab6b20f81ba1dc87e7b22982c533532c7f37f23ad79b0f66e30f600000f0080a07558121aa1a43c603631a6857f066131078b33a17c67f3dd3500f68222dd3fc3fd24c27727d5270f6000008, 0x1a401e13e3c629134f0536b51dc7f178a29e69731a6856487f031033378b0161ba66017c3dd8257c582331533a7c969468107c08133f35047f47a0580a107c00000f7b26f52e56976386303113366716e533929800000f6727ef5aa31e685172, 0x3fe7d60b239d0f911146903600024c4123fc08100005100f6f52e56b51dc6ad78a29e07c30f3140d56a86e231a64868133333a1f361307c00000f0080366f52e56b51dc87e29879b07c07c00005100f0080a07558126f52e56ad6e21aa7b287e, 0xf00803b6f52e50f66ad1726b51dc19678a29e2586970360a001e75513e8123c629134f07c6d05756732d64bb2c53394f387e6e06386303156e517c1aa31140b64669032a0166c36c166082582332e1af7c96d706408507533f08152a2830aa, 0x1a12732d451d1f30008222650d500005100f00803673003b6f52e50f66ad1726b51dc19678a29e2586976d02d64bb2c533987e6e031507c0160722c00f735b33d0172c20a16b86c332b07c0002ca8fb7005c50a100033332a68c07c000051, 0x1ec17381338b4338830b003d23b15d4753923350f50f337817a47108d62c6291a127351d2cf00073087e81e05d8804664471e52df17c4556321f731a06186751246512133500003d03c6e503d00025218451e2c50008022982980006f94a5298, 0xe93e10d00528ce38b15b0003b93ba0520d03a63b60b31ec4390cf34504037236b35438015b15d33542502605200041042123933500073087e81e05d1cd7440018802c51842524038613aa72c3550cb0e50c82cf3b93b60cc2de7f585c439431, 0x7a72ab2ac6e72ab00088018425273081e87e05d38e0cc7770b02c52de0c803d4474710f30f508d39102848515b7b25751a12732d451d15b00015b86615b0001cd0012cf6eb75a8263b98183cd0b00b338123b15d3df3a73583a914b3803be, 0x1d31f705018952d2481b06a15882f405000001373081e07e87e05d44588018425223b0cb85c4390cd3923a615b09d4470502de03d05000054c8913395025d727f0506e55c41dc0476510500000ab0c811909d2ab5d747401309d00001d2ab2ab, 0x4033aa38f00235537d0cb71738e3a67f585c4313b64391ec42c8503b917389823b4331707de38b0cd15d39287e6f58802521847b21f32a57306d081e07e5750f517c05d4450e03127c68134088612373ed76c4c051d4742211df2d52986d4, 0x47f05018509d0007304033aa38f00235517037d0cb3a63b638e7f585c4391ec42c8507173b94311734338802521847b21f36d081e87e6f52a507e7de38b89823b0cd15d3925750f517c05d81340876c4452ae3910280500a21c24822981f7050, 0x6a83147b263037a33632e6bc03600000f05100807c03b6f52e50f66ad1721966b503632025e8121a40d526d30581e73078a29e2580164030722c00f735f3aa35b33d0172c28e74c87e02a80a11976866e236042f5e63461aa87e1ba43905d2bc, 0x8120846a61aa07c09d2c409d00025c2532745a109d0000538e68f27558128d41af08923607c0006e684f6d02a533832a6b803b00000805100f03b6f52e525819678a29e0f66ad6b57f11dc17203607c32025e0d581226d1a409d32c64831a6e0, 0x6a63217926da0c733387e2eb61489664e0ab0000515e678a29e6333166972972493260a200005100878a29e5e62f83057300366331dc6e66e76bd6dc60f7bf31b42f87e62133603b3266978744ec31604e0c53337240f76c22d52bc7558f2779, 0x68488032164c5073368ed5480e000033332f6e00c800005103663378a29e09d32e8296e36e26dc1723331dc2456ae6ce7b231632a2d61c56aa64633a31c31167e09d00005178a0365e609d0a268d0ab09d00029e2f83316b36946aa32a31b6d6, 0x4bf19600000881e7300361850d53c63fa8e37018094a08448a13ca5f918500005d0369010891728128e37018092378a13ca4a08445f918500000817c65d17200065a64e31632c86c6236be33332f6e01190000c83117bd3166b30e00f600000f, 0x2b068867e3331746da6e311964e33a31b6cb6d63216a654507e1851961b03c60d506290117211900000817c19b1af3058e37557d574c4030f73aa3b28e73a13a011512d0f54ca1b000000881e7300823058127d542871a40240071d27624d27b, 0x6ae86d63167e6e47bc7bd32131b6a818500009d0366336c06be0c86da6e33306d60f63166b56a83210f600000f03663309d6c06be6650c86da6e33306d60f66b31190f600000f09d6be7cd50403666585e6333116c081e7307c878e87e2eb05d, 0x1df6e03313331966946aa6bb71932a32b6d31df00000f6e76da63355378e1968846e231133068066431a1df00000f6333166ae6b431587e78e88431177a1856da1966e02f83306641b000000f7bc3336844c719600000f63387e78e8843116b5, 0x6c733624800000f33089266478e7b48843111b000000f09d0366330f61b06b31df2362483316d86e25aa2b033a33032a87e6d066464d7bb3110f600000f6946aa32a3308c689266478e7bb8843112480006d66e03213316a62360001b06da6e7, 0x69611900087e3158928708716e76336dc3163306b26ab6306213213293367dd6ad6d231e64764e33332a6c024900000f6e06d663378e1968844ec31185e2486be7cd2496c07c86847bd31c3166a90e00e00005043167cb6a824900033132b6c5, 0x9d0366330f61dc6e76dc1b06d66e00e087e24962133611923669633380325880975535b2c00f733d0172c22a80e00000086e76e67308123c61aa1af0d50620841e12580000360f61dc6e763309d6dc1b06d60e06213362498806e06c0119333, 0x88055386423631611900000f0e05e609d0366337bc3331966848036676c487e89231a6d66210f686489611931664e33778f0f60006e66e76bd86d3166b368d3217796a61190000080361dc6dc25880975535b2c00f733d0172c22a80f6000008, 0x6e36da5e66c06c43311b025887e8805f060f4ec2481b000000f6c06da63378e4c788431167c7bd31669432b32a6cb6d133625800000f6c46678036c06da5e66331dc69111978e4c731388489064c31118567c3163362996cb1b00001dc633, 0x2ab0000080722c00f735b33d0172c22a825800063368d3168a318518500003609d0e00f61b06e36da5e681e73063387e89205d5f06d66213286966233213176b23162eb23664e68d1dc6e603b6b83380876d204e0c50f77558f281290117203b, 0x5e681e7306e66166b830f0876847bd06631c3166a968d32164c6a63286232587558123c61af19b0d590148a18617f2ac17f00000f0083c678e88430581e6eb60360c82634b24b27a8182ab05e3593571784aa52a3fe27f2ac00000f5b04be098, 0x3162996cb10932810900000f78e88485e6333116da5e61dc61630f2b23146647bd64c3163286946cb32b2ac00000f03663303b78e8843110f66da0e05e609d1851dc61617f2b217f00000f00809d6be03663303b78e8843110e00f61b06e36da, 0x64405e0f431145e85b11410900000f63368331167c85e6648806da6e76800c81dc80369131364c65733731678f0f600000f0e05e609d0366330f66da6e31b003b78e88431185e17f3312ac10931b6d64ec24803b00000f6e36da63366467c7bd, 0x6d21af19b0d504e0c59017242da2b42d548a18660c24b27a27459c03b00000f00832a73081e07706631130533a6d06d202004e0c57240f782a8f27558180624b48123c68f03e81af0c955739d1093574900b31883fe66790628319b47917f000, 0x6966232481196bd0e00006e26e02f83305e60c800000f6837c778e8296dc16b7b285309d00000f00803663373081e30509d0e05e603b6d86e26e05aa2f88806836846640660f633a17f6c01850c81dc2586366166b875564c0873388123c66d0, 0x1198257c58230810aa52a47105e3403570a60a600027d0a63fe0b339d12d0f54cd0a60002830aa3fe0b239d1270f54cd0aa0000088121aa0620841e11190000080a07558121af1aa80e0a50a50006d66333212366a83160f60006d66213366cb, 0xc86650aa3306d66210f63293366966a13331dc8030a60aa00000800f63304b3116837c778e8920c866587e6855e65f06d60e03338030f60a66911dc0aa00000f0080a075581204b3116837c778e87e17c1aa01e13e3c629134f6e61af0a5085, 0x1190000bf1cf2940f60007558477910e03f20e000080d3480e00006a86a63160c800000800f63304b31109d6837c778e87e6856658920c80aa6da6e733331a1dc7198036bb6211df89686469f31678f0aa00000800f63304b3116837c778e892, 0x2831af47b1850000080a001e13e7553c629134f8128258237c91b58131193fc3fe83c3cd8ca8c416b8d18bd17f0006ec81c7558cb7505fa79116b0000088130a07553c601e13e29134f8258237c97c50537d68bd1ea8cb0e03950410340f6365, 0xf0080aa17f6336e70a60a07558121aa3336e61af04b3116837c778e87e01e13e3c629134f0851b508481349e1853fe24c26a7d68bd1ea8cb0e02c90412b659b34403e0a60000080848121aa27d1851850003c600180c3b93ba6e76e6089, 0x29a8c472e7735658bd0a503b0007551ea1d98cb5c52c10a500000f0080a072a7558121aa1dc6e76e61af63304b3116837c778e87e01e13e3c629134f0a681d80e2dd8f28f18220a58bd3fc4d27a428327d17a20f06b07d5414aa11d10445b07d, 0x31578e2eb07d00005100f00803663303b0a004b05301e75531113e8123c66837c729178e34f87e09d0aa32e78a5e60a22f85f02eb64d6463316d66210c832a0ab67264e1dc1c86bd6a940b69787472a07d3fd2dd1b58131ce3db14d1488aa8ca, 0x3168a92eb6666476602e232e17417f0167bf1dc22989605a61e0a200000f63369707d0a26836857c709d40b78e0a507d00087e3156ab1ba6476b46b231e1dc6da24989c5e65f00a500000f8a63118812590a200000f85e2e268e6837c7893666, 0x80a50170352d92de1ea8a13ca5704a08445ca0a60000080722c00f78a13ca4a08440172d92de5ca0a500000800f03b03663304b3116836857c709d78e0a26970a52eb40b6662e20a200000800f03663304b3116837c778e87e09d0a003b, 0xa67244b48f03e80c955739d0aa3fe0b20b355921521a0ab8bc2fe0aa0000080a575559f35701e13e3c629134f3050a67248180d57304b43e855739d8f00c981e3ca23c8db0562378445280ab0000080841aa27d0aa0aa00019006e25f4780aa, 0x5103b8a632e0aa1ba68f42f1dc7bf0aa00000f03b8a603663307d3160a27300aa7bf1c80166b32580aa00000800f05103b8a678a29e32e5e62f803663307d3160a230581e7301dc6b30a501e75501613e8123c661c2910d531034f660818167, 0x8a13ca4a08440172d92de5ca01600000f03b03663307d3166837c778e2eb64766609d0a27307bf1c80166b325801600000f05103663303b07d3168a631178a29e0aa8296e36e26dc7ef1dc2456aa7b231c78e6607c85797ca31a6930aa00000f, 0x206cd6d36d467a0a522c25008f61c78e8902b101600000f03663303b07d3160aa6837c701678e2e22eb66601600000f00803663303b07d3160a27306837c709d78e87e2eb8a96666476606d662132e1740161dc22989633661405a0722c00f7, 0x78d87086788188a31178c14488e6a46b16af88b49d04b29e02088f6546886772b031773081e3052fb4d308287c17d6794231c36602c618f4032c00f735f6e525e3aa1308e70160000080366330166446f51c488a88190f3116b16af04b4a4730, 0x2702d45561ae09d08f00024c17a47109d00001605100800f84631d04b81830581e8718701988897864c406003b0a446407d0f108f0006f946d07d00080d83a05a0006f94c903b00087187019869868d32703600005100f008016871198786846, 0x31065425e8121901a031d87187019888178d78c29e51216731a6796771a404b7300d506e08081e05d6883258af6e53380873052aa25325c4c447706003b4942791a73fe35933c27c0b13a60c970b0416eb70c05a8267244b43e908f2c33e8629, 0x2838ff78b89436918089f30d51e02e0f10006ec6eb8267551ea8136867723fe0b00aa0f312b4470c800080d0aa0aa00000140d3b64390ce6ed8151ea38b0aa0001dc55351263062132d3376c369832e0a200005100f00801678684687e8796b1, 0x6607558121ae05381e0876471026ec8d48e68f259f6eb8268188548fa8f00c97295950f14470f40b68658a832d1946c36c15442cc0f10006ec7556eb8260538188548fa8f00c959f0b33fe60c8121ae8d48e68f27298f30ca12c1c86e74b77f1, 0x60c17a81e05d8f32834718ff24778b8947ed31a3691808a889f30d32d02e04785b5775ad6a631d0f10006600536ec7558d48e68f281259f6eb8268188548fa8f00c972985c59560c17a81e05d0870711ae0c83e80f139d3cd0cd3e907100060c, 0x1351ff55407100072216a11d0007221041040008718701028a872334a8807d77cf7d87d17d256e5e62cc2fc8fb5c51040003153256b37556ec6eb8260538188548fa8f00c959f5fd0b38d48e68f281272985c59563e3f633d7f10891af1023fe, 0x3ae7f529b74c0e53cd3730b33f60f10000a26ec6eb8260538188547558fa8f00c959f5fd0b33fe0b08d48e68f281272985c59563e3f688087e6476603150716e532507c6b333d0f13e81ea2c281338338b35b14310432d15411d1946c35672ca, 0x8114034194433aa0e70cc3a11430008e500110470140d83d4034083aa6e80cc0267328544b31300000f11ed1470010cc82d29b3aa8134031e93a68c81d03dc3d27783d481a0263643660551040001ed1473b93ba0013ed37d02681e85423c3a7, 0x29b1301433ba3b974c8b48138383aa4031e93a68f98ce3ed37d7f51441481738b63d485485c7787271300008cc3833ed3a63b63ba40443915716f14476d74585c3611480003b93ba74c3d64417780ea38939d74014400074400170184240d83d, 0x8548fa8f00c972985c59560c17a81e05d0871ae0c80c80006ec6eb8260538188548fa8f08e61ea38387e3100a21027550c959f5fd0b33fe8f28808128d46e567d1308a868532d31e31a1880683696c363032e27f6d989f1300001470018a58e5, 0x6e66ba86821912c2ca7008fb15644708803c3591e88915dc0275fb6ea03c0007551431441895c85682bf20613755415600037913713700072216c14400001d1431430007a71431430003791561430000536ec7558d48e68f281259f6eb826818, 0x6d96ca15628389f0710006e56143383286d21560008805128a831a2797ee4c278b8ff1300000a26ec6eb8260538188547558fa8f00c959f5fd0b33fe0b08d48e68f281272985c59563e3f687e60c17a81e05d1ea0aa81338338b0f31cd1300c8, 0x7c063568767631a0b787c3120b700087e0d132d5125f057d1300000a21026ec7556eb8260538188548fa8f00c959f5fd0b33fe8d48e68f281272985c87e81e05d88007131003c3e813032d85b31868531e31a1884f30683696216c332e6c1329, 0x8806e66606d98681303101a84460f48658a868532d4f368e2dc9098666233287b21300001027da6c132d1988a82328ef1300001300b76c36c132e3305120b700010288087e32d1985128a83265f06f786567a0b73110b70001988718308317be, 0x16706e25b2a951203b2790710005fd7556ec6eb8260538188548fa8f00c960c87e81e05d8121020a20710b71306db07c16a0710006ec6eb8267558126e11261a81570d132d8a84648650f416a0006cc6ca33a1570000b76e11260a210287e17a, 0x32532f61407c00081e8e687e8128d47992aa0152a979a65466087d5128856a46b108303931d19016725b3596882791a75f05212342c40150006ec7556eb8260538188548fa8f00c959f5fd0b33fe8e68f287e0717992aa79a0156546603156b1, 0x3ba3b917c31779a79902103e2c373005f0423e824e4b78688666976b46506d43188718707d27d37d41222952a22d55cf16a0007f14bb7ed32878b6484f313000088087e64766031507c4bb32864868c31a6e16db0823321570d1082000317167, 0x72d6263bb40300115c8438417343ba3b974617c3cd0b023b34c3817781cd3db7523ed39937d23c3a73ae2bc0b336116a02629081c5fa85c37340773005d4153e83f684b2a124e2ed4314065d54b786902786b5c45ee2d016c00001d001841843]
private def c_0_7 : List Nat := [0xeb0e93bd2ed03701c1534450c40df60600500001d71773c4080376065cf1683030df2c44d76b418b0370000c42d70374454e61a21de6d10370000e90eb4410e900001d68579a79988034a7cf7237d77d87d17ee78b68748f02164f67587e3aa, 0x3f503700001d82a74874973f83974b87e64f7ee78b31779a7998807237d77d886502185523a73a2903a773081e7240052bc1ec05d7176fa23b2963531593ba3b817b37c73c7e14083da3871eb78920185c0d00413a034d0b40f31033e23ab055, 0x74b71703742773c3ba3b987272017344003700001d23b82a7c674874973f83974b7170373530df15937c03700001d23b81f7243531ec1593a73ba5fc73c23f4260df00001d7c637073f0258610371ec85f3e08480543b50370003a740984d054, 0x3b68521ec0b038b0e90003cd3a63577050d00287714050df00001d3ba3b974c37d3aa40303723939b8183a60d071003700073c2393ae1cc23a3830e80b13f503700068568767516c00500500000534e03700b00500001d34e82a74874973f839, 0x74c2ed17c31779a79988034a7cf7237d77d87d148f02183b7503e83b643124e2bc1734b743386886616a6b46d43832f420030320f1f958015300001d0073aa40384337d3b93ba3ed4043bc44041917303715c7347463cd1cd3d50df0b37f6158, 0x87e73005d7248183aa4038433ba3b974c2ed17c37d31779a79988048f0210378547453cd0b01537294383e770c3570df6f27127273f728e2a11cd77824e3db3894b72191f986886b5646b43002f22955e803700001d87e05d3aa4038433ba3b9, 0x87e3ba17c37d3ed31779a7998807237d77d848f02174c2ed0e905473081e81872405d0377164083c042415d02741e8ad0e72f516f39d34c3530d033e25b43841f3e22c33ae24e23a2534b75fa58f8688662bc69e3b307e2751c103700001d81e, 0x6f94350df00001d0073aa4037160df23a3f30093c400900001d0073aa4038433b93ba42415d71637d3ed79a79988034a7cf7237d77d87d148f87e15c7347463cd83c0ea8db0b35fa3b641541003f2bc74516a0df00001d0073aa4038433b9, 0x7cf7237d77d87d148f8650218433ba3b937d17c0370093fb23915c7347463cd0f40b381c3e70df83b75005d4393e83b685203f2bc24e7454b78688666976506d469e3181222ec07e8718707d27d37d42d50e91681525c300900044546f09f0e9, 0x1d3aa40300183974d74a75185875374e75675783b85242a8b681a73043f43d0e705734c0df00001d7100df0378493f03a603700038581d03737134c3d74364380cd8180df00000b37d38c03700001d3ed0073aa40387e31779a79988034a, 0x6fe73e70681d81e70503e76e7093a142b0e70df00001d3aa40300183974d74a75185875374e7567576fe73e7063ed03781e8b670903700001d3aa40300183974d74a75185875374e7567573ed0370df39d39b8b60cd85c42b42a0e781a43d037, 0x3ed00900176374d76574a73375176885876975376a74e76b7567427570370df05481872f3a73f38131ec3c436373c3ef00900001d76e03f0543a740923a05400001d3aa40300183974d74a75185875374e75675776376573376876976a76b742, 0x40d3b93ba8133e639b39c81837e8f603784d3a678778978203700081839c39b8133aa40340d79a79986515c70f73474625b2531cd3dc8d72bc03f36803e8477500cf3a67271d017371b3d64332ed50c6b42f33165ad03700001d0073aa403839, 0x84e3c100174d72b74a0e803740443d43e75985881a75805475674e00500001d75305400001d7510370000050073aa40387e64f6857ee78b31779a7998807237d77d868767500974f40d7360377803583ae8da1cb4290090000077363aa40374f, 0x6fd6ff0090003aa4036fe40a40d1e93a675a3b63f243c3b93ba37d3408cd39b39c81837e3933771498363dc0cf8521d04393583683fc81c03e25b25372702871b1734173d64332ef50c6b42f33165ad0070008390050073aa40300900b14775a, 0x39b39c81837e0090b33fc15825b1cd0cf36c43972735836800471b17325303e4173d64332ef50c6b42f33165ad0090006f90b300937437236b4080ae0ea3426fd3e11cb6ff83f03775c8510090006f937936b36f8331cc3cb03700036b0ae239, 0x87e3ba17c31779a7998807237d77d848f8651e93f23b63a62ba0070098cc3ed3838e51488b673081e85474505d0b036138b85c3737781cd3bc3c315d02741a8ad2f53e23d424e2ed4b78686b42c235b5c10070003aa40340d3a675a3b63b93ba, 0x2831af36752b14903700040d35775a8131ea3b68652b679a7990216b469e06b2002d72764af4565182b90941685910370003aa4036fe40a40d75a8131ea3b63a743c0e87438547451ce7fc36383a36170c00900043c3aa4036fe40a75a40d3b9, 0x43c8133aa4036fe40a75a1ea3a71ce8541f940d88048f3ed06503715a3de0370003ed3aa4036fe40a75a8131ea40d3b643c3a71ce85408b3fd3fc3b93ba79a7998807237d77d887e75004139d37874010382305d4ac0378686e76e64b7321, 0x40d75a8131ea3b63a71f943c3b987e3ba17c31779a7998807237d77d848f2ed0094043bc1ce8543fd24e08b0370fa8fd75004139d35e74010306582305d05436706a4b74568682026b400900020114945606b6b48686e76e63212831af52b054, 0x4b78688666b46d469e20020f4564f40650c435a8970420003de8fd81d40e0280370003aa4036fe40a40d75a8131ea3b643c3b93ba00974c43084a39d3cd7408548237a04043a20e74344410550564320423677781493db0090003aa4036fe40a, 0x56857ee78b79a7998807237d77d868748f86502164f6753aa6fe40340a40d75a3ba3b943c0078131ea1f93a73b68b100937d3823470b10fa8543fc3fd03704160284a82338804237b10300700087e24e81317c3178807502b681d06a05f, 0x8266eb00185770176c3b93ba81c05277837b14b3810e53a315d3d535c1734060540008266eb3f16f36f400185770176c0093ba8133d98601ce1490373583ae86138a39f3610520520000e63e50cc0ce4364370400370003fc3fd6f81cf3db009, 0x39e0b40520008266eb3f16f36f40018577018133ba76c0090b005406b82508b3d90521ce14981d81e3a738a85d1ec3ea0090008577013b93ba37b14b0e50cb74c3a60e60b337808b00076c3ba8131cf3d91ce1493a73ae38a0cc0b339f06b000, 0x38b7307708838e505f2c315d3920f506b8686b435b5c12f406b0007306e76e612d32108946606b0000013558266eb8138577013ba00937e1701490528b41ec3d540416f0540000018577013553ba8266eb1701490098133a73b61ce0cb3fd38a, 0x3d84b36f808b0000540013558266eb37e8423ba76c17006b1493b68611ee35d06b0000013550cc7173ed2ba37e0548266eb87e31779a7998807237d77d848f3ba3b976c17037d74c1490cb2ed8613a61d036181c35c4394311ec03f1737c6, 0xdf0006f97610c400037976008b00006b7633b475d76408b06b00037975e08b0006f975b06b0008260016eb3f135505406b6f36f408b0c40cc3ed73237d0cb3a671f1d00b081c15835c43903f35f7de1ec38b0540000013558266eb8378320c4, 0x3a139a0020b40b08e571483d3ff3a74194080062ba0e72ed41e4d56b486818b25a2c16e76e612d2af08b58f51b2f21825ef00700025109050b08b0000cc0af06b3e53a781706b0007637643b406b75f08b0c40df0cc0af0e83e506b0006f9762, 0x670139a3820cc0af6f13e538f0e600200200043c38e8247013826f138f00235579a7990212907143a70062ba2ed4d56982d330386f5c300600000587e64f6857ee78b31779a79988068748f00705482438e7013824243936f106b38f00b3a0, 0x20008808a50021ed2901470f11043b63a723c8543fc3fd0260068260cb6eb76c1ef1ee0520093860060003b63b93ba79a7998807237d77d848f8650213aa4037811e91f979081d84a3de0b20d082339c3880fa37b04210300600043c82438e, 0x5128a87d77d87d97da7db7dc08231013000532f32887c0024f300200087e3108807f37f27ed78b4f331700266169533a00500088067564f6876857ee78b0050078a50020017441ed29000670140d83d8114033aa3760cc29b3a03a14424430eb, 0x536ec8548fa8d48e68f281259f6eb8268188f00c97295fd0b33fe0710150a20b781e36000232d0d10056ca85b3186c16d985c88087e3106853694f318806831a03c6213e815628389f0060006d96db1570050000b70a26d910288087e723198, 0xc97295fd0b33fe0710150a20b73606d900232d85b0d13186ca7b50066473150073386e56d732531d6583690091a300200088063062100900900081e3600050616ca6d98128d433627f6d289f3381846d735908300900064d6c831d007000755, 0x8767905d03608f00221700662900600000818f25e8121901a47300d506e0803054032c00f735f8103aa8e98e74c81a71490c949438b12811007453345d3890f414b34b00600088087e6ec6eb8267558128d48e659f8f205381e8548188fa8f0, 0x226c807e49544517703c00000825e8121aa1901a403818c0a00d50150000080a005300700005100f00801678d78c29e87187084619888178687e5123108791a06546606b131d32516731749d04b66b6886778af6e561431a73081e18718f2fb, 0x6a432387187019888178d78c29e7c877662a8876df6421d133a6e56dd31a65562f1ca1f08e68f300773081e03801506c4030722c00f735f3c618f3b23aa3ca8442de8e370163f8e71d683e3a13a03da1271201491f421633c0f24ea21013f04f, 0x88788b36e77631d64262a6dd6df1d131a65503c04225e0158127308251a41901aa0a06eb82682312304f3fe27d25f2775370060000088237300a01197d68d58bd8dc8d304f0003c642804200001600f05100884600678e30c36e61378688b31d, 0x7300d518c01500000825e8121aa1901a40a06eb8260153fc3fd12325d82318c82227d2775370150000080a06eb82625e8121aa1901a42dd18c82504f3fe27d25f27753701500005101600f00878d78c29e87187084619888178600678e30c7c8, 0x2ca73081e71a86a3aa7003b206c4004028e727e1d02553a13a03da1271201071491f421633c0f24ea20d21013f4eb69b03c5c83ca67f30d06613418104f4d613603c0006f94ad04f00072203c03c0007a70e203c00000825e8121a41901aa015, 0xd573031787c1aa18c04f00005100801600f00678d78c29e87187084619888178678e87b30c7c888788b36e77631d62f62a6a46dd6df1ca33331a6d466166e65533a63d0153c618f0428e37018097551ab61d8e60073c04088fb4032c00f735f, 0x3106548796b11a031d04b73049d8718701988816884d367967742318f0d506e78d78c29e2fb1870363052aa25325c4c405200001600f05100878684603c87e8796b13106541a031d49d8718701988816884d367967742318f25e8121901a404b, 0x73049d8718701988816884d367967742318f0d506e25e8121a400632c1878ab5821904940600528e608335734078d78c29e2fb03630531787c2aa5126eb8fa5fd8262c40b38183fe8f027925b7f552103903900001600805100f78684603c87e, 0x1988816776545128794d300667932c6611a304f6d96b149d42318f25e8121901a404b7300d506e1878ab5826c281e4940600528e60390722c00f78fb3ca7008442ca2de5c803900000f01600805103c87e1a084631d04b81e7863106548796b1, 0x3830140471511658443ca5ea05300001600805100f03c51278684687e3106548796b131787c0391a71a031d49d8718701988816884d367967742318f25e04b35f8e905200000f01605100878d78c29e78684603c87e3101a031d6882fb871870, 0x1a031d04b5127863106548796b131787c0391a733c78d78c29e6882fb8718701988816774d300667932c6611a304f6d949d42318f25e8121901a42aa3216127300d506e1878ab5820366c23058e68f360c8fa17e2c42bc2cc1ec8f048754d570, 0x5284603c87e1a031d04b5127863106548796b131787c0391a733c78d78c29e6882fb8718701988816774d300667932c6611a304f6d94231876c230549d0530b11ce8135703832192067008448fb3ca56805300000f01605100805284603c87e, 0x6546b131787c0391a735908333c78d78c29e2fb00632c6611a304f6d97300d506e1870366c205d3058892aa25325c0b103b0c92790a43fe46407d27c0f01033a639d5590d00bc21a05a7244b45a27122bc3ca3a584429303b00000f016051008, 0x1900391a733c05205303b8e68f359f60c8fa5fd16e2bc2cc17a17e2c48f054d48048754e0c91512d40b35d33fe01434900600000805101600f78684603c87e1a031d49d8718703101988818796884d367967742318f0526eb82604b81e25e512, 0x8443ca21a29303900000601621403600005100f01600887119878684678d87088178c29e00603c87e5123102aa8791a06546b131d31749d04b68867787c73081e3052fb4d305d67942332c18718f6616c28ab03625e0d532181258206e6121a4, 0x1a244d05200000f0061dc03c16053a26f52603c00005100601632e4d432d03b6981dc49603c6f531d6b06af88188967a5e104f0000510064d41dc3226f516088226f0a952677e77d03c00000f0160206f518331d7c778e7b255333763003b000, 0x18305205385e7ef3112e56b431587e64261b2d626732c05403900002164b18361d31105400000f6857c731a78e63062133705300000f0200526857c731a78e63069333705200000f0086f573085e7ef2e526d68b6b56b432906e1901056ce11e, 0x17a05d46e06b00001600632d0526f58810206d36d488c06000000f2e585e05200000801605100600f32d75559f5fd01e13e3c629134f8183058fa8f00c90b35957f585c63e3f63fe3490b060c0d58124d432e03955904f6e103c6986aa0206f5, 0x7196e103b02200001600800681e73087e05d7553c60d507981219b59f5fd01e13e29134f8183058fa8f00c90b35957f585c63e3f68443fe3493ca0b02b71cd8cf3db21460c8f38e66986f70a65286303e82192e026c61502206b4a91b4022000, 0x3b64390ce09607d0004124c046e2610720006d36d488c0710006bd6c38663347ef32a88c6d003b00005100f42f31430f65203900001600632d0390221dc4966f58810206d36d488c02200001600600f32d0396c46c36920606837c778e022053, 0x6f51986511dc35b2f42c267f2a633819e6cc6e515b31a27f63008b0000e63ed57502167330e7b26f51980475914d52d569808231b4656381210820000610636cc0820003a400173081e33b3e282f81708e14c0216733aa8183cd4030b0309750, 0x3b64394134330b008c2bb39205016913d2981f70827c60130008173515ac0e61cd38b0b008e14c37d02168467325233b57530e7b26f50825e608b7ae3298fb61a4f91100820008173515ac0e61cd38b08e14c37d1e233b57502167368430e6d0, 0x81e87e05d19e19d63c1282714665a62de03d0820006f50216732a573081e6d007e05d4c05753126843fe2522d133b30e7b20013e23e83a481a05782f3e181708e8b017c14c07d8263517210e66eb1e21cd5ac8833d51971701ee38b23b221013, 0x81e87e05d00b3b937d1a45756d031207e1a23785ff8191ce2748133836d423c71411f4624538260cb1f66eb3a63b63891700b37f57de8508617770821f708200000b37d0cb85c4390b48802520b03b63a63b908215b26e27163c08200085c730, 0x3517210e68b017c14c6eb1e21cd5ac8833d51ee38b23b4394134330b02bb39205000b0f50010007b26f502173081e87e05d00b37d0827ef2a56711a127317035933c01e3d709f13e2913fe34f46207f6d32743a73ae1ea42c00b0007b21c2730, 0x6a001362c3172d56b25c62c40130006296503110130000160060087303c60d532d6c36c407981219b3056f58957ef48117c05f26d88c07200100b0003463fe33b57502167331268430e81e7300013e23e83a401381a05782f3e181707d08e826, 0x1300001600600f00832d07100b0d986f7303c60d56c36c407981219b3fe30581e01316026f52653a2c431487e88031005d17a8792bc6546b106e1903ee25b19147636926851b47d18400b00001600600f05132d07135b33d1834812e542f311, 0x800f2e533d35b6d12d530589a86f0d95c60502c426868b05000000f0083c60d573081235b33d2e55c66a069e2c28fe3e80500006532aa3152e969e3160130000160067bf66303932d6bd6c403b00b88c6d101332800b00087e61a310311677, 0x30526d57500107200100000f86633467132a05700000f6856638802bc87e6bd6c40508666f56717b22a53393286e561233605000000f00868581e73087e05d8803c60d56c36c407981219b3050716d12d501305027332847d1a118451d050000, 0x3690500570716c419b7300d507988c00186f81e05d0b02b71cd8cf3db21416e26c06b24e62c6230f41b431a4444a962106147318435947d07210807d4fd41322007d00032d6bd2194978914b207d0004084310288ad07200000881e73005d0d5, 0x4fd12c31265f5d407e64d31564719a07711344408b00044545308208b00037913c08200000f00801600630501e13e7553c629134f81859f5fd8fa8f00c90b33fe34932d0226c36bd8e660c5957f585c63e3f600b7bf66303981287e17a880685, 0xc90b33fe0b02b71cd16e8cf3db5957f585c63e3f634960c8e681e03987e88005d17a2bc00b68536905088c05707100186f07d5fb3e83e20964133c32d38ad0f329002844456147e10a2ef08b3ce0010008912190270f317a05d1f728c08b4e1, 0x1e13e29134f81859f5fd8fa8f00c90b33fe0b07f560c81e05d17a0d46536b168d3103ee25b6540f406e19044447611326c09600b00001600600f0087307553c60d532d6c36c407981219b0226bd6637bf59f5fd01e13e29134f8183058fa8f0, 0x4b51136b868d32400100000f00800601681e73087e78e88468406616026f52653a30526c47325665525b31305028507d18d6a548b67432805000078b7ee62c19107d00080d53605000000600f00816026f52653a7307553c60d507981219b305, 0x15d41a05000001600600f32d1836f517932767a00b00001600600800f0227bf32d30501e13e7553c629134f81859f5fd8fa8f00c90b33fe0b07f560c0d581e7308126c36636c46bd19b0790016922e56f586600b87e78e30f884684186050096, 0x3233240f808f00028a2b42e65bd09000001600889131d6d712c0fc81e08e1fd3594e416f29241a08f0001fd0670fc31d6d708812c45908e0000083db81e7303cf3ce0508ad1fd8912924e408b00080d72205005000037940841316d0273ba173, 0xb02b71cd8cf3db21416e8e60d581e73081278e30f0388847c800b31d3110fc6d761512c21908b08f4130273bd08e5fb6ea35900b00000f00601678e88431d6d712c0fc3db81e7303628914e908f3bd0272923803c350609011310e2cc57846c, 0x3cf6ea3bd41a35908e6853692bb2ee5902682dc6906b46b225b57708b00000f0062aa2e93108793ee6b103800005100600800f01675559f5fd01e13e3c629134f8183058fa8f00c90b35957f585c63e3f60017003fe3498fb32e4d40227bf32d, 0x160068912194974b208f00005100800601600f32d61500b87e0382e51838e68fa00161a2cc7553c659f5fd01e13e29134f8183058f00c90b33fe0b02b71cd8cf3db2195957f585c63e3f670032e4d402216e0d581e7308124134150500275fb, 0x259f5fd01e13e3c629134f8183058fa8f00c90b35957f585c63e3f60017003fe3498fb32d0b02b71cd16e8cf3db8e661561a2cc0382e508b08f4310721734070902dc6906b46b22c335b33d5c508b0000083c60d573081219b07947e090000, 0x6856463691842bb3153160af0af00001600600832d6b20af69040f19b07944411365f0b46e76e606265d0af00000f8663396710b400000825b18d2c351b0af00081e73007719a1134440a400000601600f00875581260c00b87e17a81e73005d, 0x5590f312b4470bc0005991e80b400001600605100f00881217a81e73005d4d432d3c60d54084311738b08ad40738028c0a40af3103118a31836f56546b18a43273176776d458232c1a44fa31910a0af00000f00881e73005d3c63fe0d5305812, 0x22230d4e02bc12651e6d70ca0af0000160060087558120226e76e61af08b32d6623117303c60d506201e13e29134f8183058fa8f00c95fd0f460c00b87e17a81e05d00259f0b33fe0b05590bc0a465f0bc0006ec6eb8267558136867723fe0b0, 0x13e3c629134f8183058fa8f00c95fd08b0f481260c00b87e17a81e73005d00259f0b33fe3490018fb32e4d402232d0b02b71cd8cf3db21416e7f585c5958e60d53590af0b436208f6e76626e60623111af6854473691840bc1ea3e84b72831b4, 0x73081281e0af07208b0f460c00b87e17a05d00132e4d402232d8cf3db21463e0d508f0286e76626e60623bd8ad3111af1f73e24066850bc4b76ea3696e124e48431a6214a90093363275750090000831264540bc00005100600f00801675501e, 0xea0f412c4244550271f73bd0c400000881287e17a81e73005d3c60d53053692bb2ee31a6304a90846d90871ae4470ca0a80e359208400005100600f00801675559f3c601e13e29134f8183058fa8f07f585c5fd0c90b33fe0b02b71cd16e595, 0x6eb8268188548f00b17248e61e92d302e5d602e00081e73005d36a2194977558bc8120c417a47c1431ae56a6d98a10c400036a2196ec6eb82681885481e7307550c48f00b172459f6011e93f21d03b14393dc42d8f70c40008bc0c95ff34b23c, 0x26f52653a81e8bc68465430f77d31577e6536b10a931719006e3ee3213116e563267733332c2f86796d460e21431a86f0c462108808707b3403573596d91848a148656a01402302e7f585c02d8f51a98cb5d62d50230007558bc01486f36a6ec, 0x8d481219b6f586679979a16026f52653a64436a02331065368368549236d3154f331669e40f69732c32160e2146236e533302e0c402300081e8d408806935949318d02e0007306ec6eb8267450797558d481219b36a2196f586649779979a160, 0x8fa8f00c90b33fe0b02b71cd8cf3db21416e5957f585c63e60c81e73081232d0227bf0014d432e00b87e00205d08b0f40af0720094134150500273cf3bd41a1f70bc6e16d708468531031168818366266d0230010007306ec6eb826745079755, 0x68017a31067e65d08900b00072200900900001d0f481e05e6447303aa4038418433b93ba00231168885b68931018625689390145e10909b6c047319b00900081e73006606768800200005100801600f0067553c659f5fd01e13e29134f818305, 0x8183058fa8f00c90b33fe0b02b71cd16e5957f585c63e41302741a8cf8120503cf5fb0b44154086443f660c8e60093111091836c06be3750de19b90c0bd4be23200b68467c0661864732566802df27f30a5960090000082bc2ef59024025287e, 0xb02b71cd8cf8120503cf5fb40860e3db2143f660c8808906846646420662e62ab8ff8032f62858ba86620e63d63f57b00b02200b00064012f02200080208961861965d07900b00000800f0017553c60d581e7308a690159f5fd01e13e29134f, 0x6150de11409b6c06be4be19b0bd8ff02363f02e63c30f2400024c60230002df30a27f59602e00064264306b8ff02300001600600f0080017553c60d581e7308a69015fd01e13e29134f8183058fa8f00c959f5957f585c63e4130273bd0b33fe, 0x8f00c90b33fe0b02b71cd16e5957f585c63e41302741a8cf8120503cf5fb0b441540864460c0097fe00b0237b680006702e8922ab8ff80389590986600900000f4c726c4be4c624002e00000800f3c60d581e7308a69013058f00c90b33fe812, 0x8f07f585c5954135fb0b44086445fd0c90b363e3f63fe3490b060c81200945e5b00f40660020677fe00b88680017a0f37b655967e22a2831af08947165d8ff80300900000800f0017553c60d581e7308a690159f5fd01e13e29134f8183058fa, 0x60e6443db21460c8e68864c75e619b26c4c624025209168946a24f58d02385e0522194970f857c8fe0226b55441dc2c808e0230000de11458b6be2cc02300064002a00b00000f0080017553c60d581e7308a690159f01e13e29134f8183058fa, 0x9846a4b50fc5598007b663d22a89f28302a00000600f0080167553c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd8cf5957f585c63e81e8127300503cf00905d87e3f60b405e6422e600b0580010d58a69014130273bd5fb408, 0x63f2831af08947900900026c2cb2fd58b02e00000f00875581260c0236841860016640b481e00905e7fe05873005d3c60d58a690159f01e13e29134f8183058fa8f07f585c5954135fb4086445fd0c90b363e3f63fe3490b06c066719a2564c6, 0x2fd59002300000f0087553c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd16e5957f585c63e73081e41302741a8cf8120503cf0d55fb0b44150013f68a690100905d00b05e87e6422e602366402a19b26c02e8ff2f628586663d, 0x87e0010d581e7306852b71cd16e5954157f585c4135fb8cf63e8120503cf02741a3692bb2ee8920238034f366690105d8ff4be09845e0f355960c17a6656443f634989686464e2e532a4b767102a02a0003ca84428b21a21552802a0009062cb, 0x3db21402a0691540b660c17a0b403a47008303a00000635b33d2000697b11546e147051903a03a00072206906900001d0690690002002f429556706900000800f00601e13e7553c629134f8183058fa8f059f5fd0c90b33fe0b00096837c778e, 0x1630501e13e7553c629134f81859f5fd8fa8f00c90b33fe3495957f585c63e3f60b00096837c778e87e0010d581e7306852b71cd16e4154135fb8cf8120503cf02741a3692bb2ee8920238034f366690105d8ff4be09845e0f355964440860e, 0x1cd8cf3db21416e5957f585c63e3f660c0d581e73081240841341505060e0275fb3cf41a0096836857c73692bb2ee78e87e89205d17a0238034f38ff6669014be09845e0f40f355902a1dc33d2004b72e503a2642665892dc00900000f008006, 0x81e73086468368406618625647208400000f0083fe0d53057309064be0798a66bf68368519936918452c06b0003ca84421a56a03a00001600636202a00000600800f0160016447553c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b7, 0x75559f3c601e13e29134f8183058fa8f07f585c8e61ea3e80093620016445fd0c90b33fe0b02b71cd8cf3db21416e59563e3f634960c0d581e73081206903a4b708f2e50726b56b435925f06e19006b80366708406b00000800f6b56b419025f, 0x5fd01e13e29134f8183058fa8f00c90b33fe0d573008b9064be0798938a666668531209b00000f0015fd60c7553c60d581e73001e13e29134f8126c06670844c74f387e6660f30a408b00000f6836848a60669011135b008400001600600800f, 0x1e13e29134f8183058fa8f07f585c8e61ea3e80015fd0c90b33fe0b02b71cd16e8cf5950d581e73081206b60e4310721738b035938009b8039064be0798a66666bf6836851882561990af40706b0000332bb51c0af00000800f0017553c659f, 0x34f8126c080308408b4c717a87e08b00000800f0017553c659f5fd01e13e29134f8183058fa8f00c90b33fe7f585c60c8e60d581e7308121ea3e806b17a87e89378e9018844be26c8036674c71666842ab06606b00000601600f00875559f3c6, 0x68108765d0ce00000f8a61135b00cc00000f0f30ca8a66666853120ca0000083c60d530581e7308129010a44be3750ca0000083c60d581e73081217a87e8931789013594be02826c8ad3e20c400000f0015fd60c7553c60d581e73001e13e291, 0x6b55960c00108b0c409b3e28ad0281734073e86448cf3db59563e3f68e60d587e89378e30e2b390119b8844be3751be2681130cc0a47a84b50110f40ed2c747e64288631d26629f4e21fd3ce2e60ce4a02d958d09b00000881e73028b6d767f, 0x34f8183058fa8f059f5fd0c90b33fe0b006b55908b0090012b71cd16e7f585c60c0d581e7300c40ca89309b9016644be26809b00000800f01600681e0097558127303c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd16e7f585c, 0x6818826836978e4be0c40ca08f0cc6234dc32f3026306216d402079c6e789f27f0ca00000601608f64488d6215530ee8733026d10cc0000083c60d581e7308124310721733594071990af0ca0007b25753280c400000800f01e13e7553c6291, 0x2f74b50cc8668c77eb31d7ec6940ef18e06c44c06b00086632b85e0cc00000f00601600809b01e13e7553c629134f8183058fa8f059f5fd0c90b33fe0b006b55908b0090012b71cd16e8cf3db3497f585c5950d57308128a66666bf6836857c7, 0x65a18e10544c09b0008026176be78e3325607c86a67ca08400000800f01600164430501e13e7553c629134f81859f5fd8fa8f00c90b33fe0b060c0d581e73081206b55908b09b0ca90119b4be3752680841137a889245e78e0f40f3884285886, 0x9b08f2324310fc8b046a38011309b00000800f0160016647a86be81e73005d89375581219b87e78e8840583c60d590164430501e13e29134f81859f5fd8fa8f00c90b33fe0b07f560c85e11446a0fc0918c77bb4c688608426c3160590964b5, 0x21416e85c59521908f8914311738ad40700c2cb56b5171318958662322853110ca00000800f81e73005d87e78e8840580017553c60d589390100964459f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd8cf3db7f585c5958126be7a8, 0x85c63e3f68f33110fc64246a0460bd58b0df0db0aa3cf0dc0e200080259a0df00001600600f0087553c659f5fd01e13e29134f8183058fa8f00c90b33fe06b09b26800181e73005d89381219b87e78e8847f500b0093626440b02b71cd8cf3db, 0x1610f0dc4e058b02215e3ce02200000f81e73005d87e78e8846422c70464b558b0dc0e500000800f7553c659f5fd01e13e29134f8183058fa8f00c90b33fe06b09b26881e73005d87e78e8840580010d58939017f500b0b02b71cd8cf595, 0x78e8840ca85e0587553c60d589390159f5fd01e13e29134f8183058fa8f00c90b33fe09b2684c681219b7f500b0093620b02b71cd8cf3db21416e59585c63e3f660c8f34310721738b08ad35940738000c2cb5170e50f402246a4b509168400c, 0x964459f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd8cf3db7f509b2684c60ca85e0e200c5c08c626d32c2d66730226842563560960fb00c0006f585b6d011f6506d47ae74702200001600600800f0e200164481e73006b05d87e, 0x63e3f634960c0d581e73081206b05d87e89378e90188400c6c04c76840225590963800278b06ea43135960e16208f10906903a63d86d6e700c00019a81e7304b511302200000801600600f06b81e73005d87e78e8840580017553c60d5893901, 0x800c00130501e13e7553c629134f81859f5fd8fa8f00c90b33fe0b07f581e73080324a8ff87e09605d08b06b00000f0080160060093620016447553c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd8cf3db2145957f585c, 0x1734072cb2683e86448cf3db21459563e3f63498e67fe09010f45402f80180031d08b1dc33d2c209735b2a80970007553c60d581e7306d73600c86d90970008966b408b0000160063622140b31ff8aa4e71060975b533d1646b347651f02f02f, 0x16448cf3db2140d59010a44446650dc0973112221834e010f09700000800f01600600166575581260c17a81e73005d0093c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd16e7f585c3e28ad02835906b1990d590144400c1b3, 0x20e8a010b4e30110000083692bb18451c0c800000f0010978a666668531209700000600800f0167553c659f5fd01e13e29134f8183058fa8f00c90b33fe00c0b02b71b381e0098127301cd16e7f585c3e28ad02835906b1990f360c17a05d362]
private def c_0_8 : List Nat := [0xca00000800f0017553c60d581e7306858a690106b8920c400902835919959f5fd01e13e29134f8183058fa8f00c90b33fe26888081260c17a05d0b02b71cd8cf3db5957f585c63e3f68f34c602d01151c5900471616893ce3110fc132909090, 0xc86857f08a63107f19010a44440dc0112240ca1830bb10f65a02f01100000f00830501e13e7553c629134f8188800910018a606b8920c481260c17a81e73005d00959f5fd8fa8f00c90b33fe0b02b71cd8cf3db3111b890909020e8a010b4e3, 0x10f1ff8aa1064e709000000800f0165fd0f375581260c17a81e73005d0093c659f01e13e29134f8183058fa8f00c90b33fe0b02b71cd16e7f585c3e28ad0283591734078cf0d55fb3c306b0016443db59563e3f68808922682cb19909778b0c4, 0x2806b00160c0d505d17a0f301178e8848a689090119b0a47c84446be7cd09001100000800601675581260c17a81e73005d06b0093620016443c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd8cf3db2145048a33157cb0906b2, 0x2d7ec7f151c0bb09731131d8862850ce8660a61c809000064017509700000800f0d581e7308a690130531006687e4c624009000000f00881e0097558127303c659f5fd01e13e29134f8183058fa8f00c90b33fe0b02b71cd16e7f585c3e28ad, 0x220fb4b54c60dc0973112281b828586620e8a085e4e310b02200000601600f36221418310f02f4e08011b48007fe09700000800f0160062cb3c63fe30526889387e24a78e88489578b81219b0d581e7309012f76442400900c84c67eb7f0058, 0x800f00101189306b30500c7553c659f5fd01e13e29134f8188fa8f00c90b33fe87e24a78e88489581219b0d581e7309010b02b78cf1cd5fb3c321f08a00916e7f585c3e28ad0283591734073e86443db59563e3f660c2682cb090684066, 0x6b75581200189319b3c60d581e73090100c01e13e29134f81830508a59f5fd8fa8f00c90b33fe01190660c45e4b50586844c624002200000806b00c0015fd01e13e7553c629134f8180d530581e73001187e89308a9010226be09b11345e011, 0xd581e73090178b9060096440b02b71cd16e8cf3db5957f585c63e3f62406842567f07f18fe0901832325c068010f67c4313211730dc6b240702f02f00000f87e78e8848953112281b86422850f820e8a01ff8aa56f09000000800f87e78e884, 0x89378e90119b8848950221136be0bd02f4c606602d6847eb51c7ec8fe7f17f01843590720671835c002200000f00601600802201e13e7553c629134f8188fa0018935fd1136be0bd06b59f3058f00c90b33fe00c0118ff87e78e88489581219b, 0x6b21ff8aa0521064e707209000001610f07200000f8a602f00000f88402d00000800f0160067553c659f5fd01e13e29134f8183058fa8f00c90b33fe00c0118ff78b06b0019060096440b02b71cd16e8cf3db7f585c5950d581e7308122f787e, 0xa400000f66609b00009078e8920f364411309731009b54085e0a490967731109000007202a03620e8a010b4e80a400002a03632c10a4dc4fd22290986620e85e4e807209b00000f66509700002a64403602d02f8901137c86be7cd5043157cb, 0x746230740000081880e200000f6830ce0005fd0220f381e73005d7553c659f01e13e29134f81800a8fa8f00c90b33fe00c0118ff06b0019060090b02b71cd16e8cf3db3490d545e90c09002f09b0a42420680c80ca00000f4c60c800000f685, 0x6595ba33d0e60000060161620f000001600660e0eb0000081730e90000160a70a70000161260e800000813a0e700002a0362190e589186668e53b1b422256b0e600000f2e50e50000c411407490961586607400002a1b42224e010d6214a9328, 0x7902f09b6bf0ce0a402d0972420e278e0310c40740e60783590e70af4070e90f13cf00c00000816f0f10000081990e700002d78e0a40ce02a0360b37558126c301b0e66151b42224de4e00e70e80a70af51c4072bc0e94310eb0f068e315247, 0x5593800114310eb0f008f06903a6b56b41c80090000088b001100006b00c0090016447553c659f5fd01e13e29134f81800a8fa8f00c90b33fe0b02b71cd8cf3db03616e5957f585c63e3f63498f38e60d581e7308120119068ff02205d0f30ca, 0xfc02b2c70ff1860e600000f46a0ca0000081af07400000819b06b0008038c657532c02200000874c00c00001e13e7553c629134f81800a81e73081259f8fa5fd8f00c95957f50b385c3fe63e0b03493f62b78cf1cd3db03600164400902a00c, 0x2df30a0742bc4985c83ca1050000ce89010400064487e89378e26a02d6be2690985e645e8860ed1020ca06610300000f6841020006438f034180305d01004687e89328578e02206b26a22d86602d6be63f63d0582cb2fd09807408948a0ca5bd, 0x3cc3c21cf3bc3a60d03570b28128036440e610310502f6bf02d09726909878e1bd6c345e90940b3150ef68f4f12000e60001046438f034180364402206b26a22d6be0972cb2fd2690983105e645e30f2ef0ed9090ca86606701463f63c67e5c2, 0x10510331064e3151c88a70847f131a10a10d00000f7f010a00001608408400001633210500000f6641030006d46d332c0ef00024c24b87e0e600075581200c8f00c90b33578039063f90e60f405e45e0990986be0990001ce23c7558f00c90b3, 0x4e0c510e6d57242bc0093232d52742536b25e25a12c410f00000625810e0000060c50c500000604e04e00000804b04b0000160066a510d00080332c02278b6446d16d332888d02079c10378e02d85e10d2853111d87b40840840006be64485e, 0x6e662b7550c58128f206b0740e207906248a10f00078e02d6447c87bb6937ca7cb1106be7cd1100003310cc6c511000008480332c02264432888d6be10378e02d10d85e0cc04b7bb8c710569400a30f3168a362b62202079c1966e763486d248, 0x2d10d0202411102328c76340c807206345406300000f1831100000228030ef86605e4be24c87e10f24b62d10f00010f08480332c02278b64487e62278e19602d10d63204b73081e11010267c64c06631c3216e17f16a910a3166b51dc31410e, 0x6430d581e73090100a25e0228036440e586628562c05d32c4be69e6d131532888d6be10378e24b02d7c88e60097ca40311e0f735f81068b3aa8e742e1b18134a120a1220000082c011e0006440f405e1f745e4be24c0e687e89378e02210f, 0x3418128036440990636430e64be05d87e89328578e02206b12220e02d61563f63d0581230c82812540921b71262c70ca2cb12710b12f0c34f04580c558206300080224b2b459a12f00001631d1270006be1031140910ca126000074089479123, 0x6bf0990ce0a42682cb2522bb0c312f00000f5a40c300009280389309b31209900000f6670920000097553c67667a974682a8187248f073074881b4b43e855739d0b25591ce0c90b33573a60d071223c81e3cc3c21cf3db0368db81a4060ea438, 0x15d06300082a7553c67667a974681872473074881b4b43e855739d8f00c934100981e8030b30b23573a65590d01ce71243823c3bc8db81a0ea40606390103389302f09b6bf12f1040a40973f92bb2ee0780496c326901b0c35c222603300002f, 0x47613c0000ce0a402d3692ee78e5ad87e31513a0003c60d573081202f09b0ce0a40680e23694721360000060164b213400000819013200075501e13e3c629134f81800a0090b17f585c5958cb0d55fb3e83c303523c131000008728130000008, 0x2d2ee36978e5ae8922fd13600008f6440f075535900a01e13e3c629134f3cd8180090b10c90d581e7308126b506e25f1321c83ca21a1348e213690113a13c6c080310908b64287e26713d09213400081e7308641020660e248813d00090606b, 0x7831513c87e02d78e1340006447f902a75501e13e3c629134f81800a0090b10c981e6c069011407813c30740b0ee87457420f0ee00010928613a0670fc0ca13c00000f7f813a0003c60d500a81e73081290613602f90106b4791360000ce0a4, 0x5672830748e22f50d81364e76c08036900ee07220a8ff07845a50d05922f4be0d80006440f07f908f0eb75535900a01e13e3c629134f3cd03602a8180090b10c90d581e7308121341dc35b2001c86e70626e65672830748e21366c06900ee114, 0xf4c713600081e73005d0f345e0ee00075501e13e3c629134f81800a0090b10c93cd0b381e7f53413730b059585c43964403602a0d57308125590963800270630110293bd41a6ea4313cf3590eb0f008f1346b46b21dc35b2006e70626e6, 0xa0090b15957f585c4390bd8cb81e24a4be00b0df5170351ea13d23c13f3593bc05e0db64258b2e614800000857013f00000817813d0000293993c382113c00081e7306c009990113c11309900081e7300ee87e78e13602d1020660fb0ca13c, 0x14c4be04604600081e75501e13e3c629134f81800a0090b17f500b59585c4390bd8cb3410d57300df0351ea23c13f3bc3c30db0275fb58b6ea04635964305e04600002a24b08a6433111b42221104e007214c00087e01e13e7553c629134f818, 0x8a00075581200a00923c3c30631318ff3c60d581e73090101e13e29134f3cd0d80998180b00b10c904609005d90c09000000a0d801e13e7553c629134f3cd1133750976be0d509981206b81e7309018180090b17f53410c937364403687e148, 0x4310f07f93413731310276ea3590d809990690108a4be05d87e04678e05e02d28605813a0ca0fc04600013100a8ff7553c60d581e7309010d801e13e29134f8180090b17f53410c93733cd85c23c3c30276ea3590900ee87e24b08a64345e05e, 0xf008f04689302f09b6bf05d0f30ce0a40970682fd2ee2520c803107859061568e2bc1f731513408a65913f35b33d5f50460000160bc08a00064401e13e7553c629134f81800a0090b15957f585c73081281e0d50b00c93cd0b313c23c3c3011, 0x814d0bc0007553a681e7303c68120630116e94151303db04609000013101e13e7553c629134f81800a0090b15957f585c4398cb64403602a0c93410d581e7308123cd0b03730b30d809990613c23c3bc3c30270630113bd6ea41a4313590eb, 0x1cd01b0000084011340005e634101b0eb04d02a02d78e81e7558123c30bc3d138b0d83630780280db13431631568e01b00065935b33d2000695f55652051340000c49096158660db00003602a0eb0f008f0d80d800006903a6b56b41c80d8000, 0xf33c30bc3d11f60783630f008f14c1dc6e76e628313a0190006516b56b40201c814c00003102d78e05d0780db1346591dc67d13c89149708812c5c84551e60780006b96e728313a13c00000889f13a00031631568e13400000975523c01b134, 0x75581e82a3c67667a974681872473074881b4b43e855739d0333e77508cb8033fe9068f03410c937300981264490189302f09b6bf12f1040a402d0970682520e278e0310c30c42bc5e60902ad4130e982f40743304d01b8210193833971ce, 0x8183c67667a97467248f00c973074881b4b43e855739d0333fe80390601901b81206b04d1220f40228660ef81e3e77508cb87e89205d45e0bd0c32bc67f23103162163232f0780006e76e603104d00028312303100002f09b0a40682520c801b, 0x8037558123c67667a974673074881b0333fe4b43e890601901b06b02264404d2321223110a40782520780007553c67667a974673074881b0333fe8034b43e890601901b81206b04d1220226442323110a410d78e0c807806807800075582a, 0x5551570000160061a515a0000062d91590008e38eb72e8d13aa86d40333d13f1570000060a60a600014c8f21ea81314d1528a01531560000160063021530000088ca1520000088e114d0000080a014c00001600800612f12f0003628a182c12f, 0x38d8e78a01554087e00cb25e15a4283a13a022b3b71f115e16100001600627815e00086f0d92d35c615d00000801620b15c0000068a115b0001477147023ae1470001568660a66e76e61571641594083c02d286e1e940311e3aa7e015a19f, 0x68612190106202a38b3fe34650f0b04310fe0e901144f7a51158213920a30000160061211210000081491490003ac4033aa4cb11e38d8e70f770125e15a4284081622571654020a35232720a30000060a30a30000160062d816500000871a162, 0x42e0c97f50d506b07414968612185c07906238b3fe50f4310b00fe0e901144f7a51158213920a30004033aa6440f711e00a15c28d2c233d35b5c64cb15d10e1dc38d8e735f81e7306e76e68740a38123c67e08e942e0c906b0740d53a6408149, 0x8183fc3aa4030090b10b03cd3460d581c25e3e85fb0170353521ea23c75081338b4243a68cf1cd0460fe0004033aa11e38d8e700a15c28d35f0f781e7306441dc10e35b33d2c215d0ef8666e76e61610a32d20c23e440870102a1478128e9, 0x1560357011470d58660a66e66e715b81e73064423716186d8aa1674033aa71c0d70c912111a50f11a0001ea8130361e920e1ff4085748a016700073000a0a301e7550098f21ea13e8123c67e907981306b2911e934f3a66863fe0fe031906161, 0x4cb0c950f1210ba00015915603515b15733d16486d72e1674033aa71c0d71685d92d20c240850f7011210c90d70008a01554087e02d215a5551680000062a81570000064a01470006441578a011a11a00070111a8eb8d13aa81340315311a000, 0x15a19f5550ba00015915603515b8e30eb8eb8ba8d13aa5c98134031dd03656915700011a8661560a66e66e703515b6440ba0eb8ba58e5f486d35b0ba00070181211a8661560a66e66e703515b64400c14716186d8aa1670d75f44033aa71c0ba, 0xa66e76e611a0ba0d78e30eb8eb8ba8d13aa81340320e13f03616158786d1ff0ba0008a08661560a66e66e71594083c086e1e940311e3aa0d71681500d70008661560a66e66e715903515b6440ba1574083c02d286e1e95d940311e1503aa7e0, 0x6236a12293333213156a716800000f5731670000060a50a50000626e647907416100011a1578bd8a08c41538131530000088b91570000087c211a0000ef8661560ba6980d70a31ea13f0d70000ef15664428b6986e76e61610d7000156866644, 0x90100a80325e81206b63f03163d6e405d16890c16800063f6156430d581e73090100a80325e81206b64427f16128b0200a50a600972482a3cd12363d05d4be24c1683e78cb7501680001d765180364424b16724487e8925532bc6210c33282cc, 0xc38c72bc16c0003aa4030098033fc0fe9060d573025e81216987e8800c42423692530a468831190986663c63f27f1611d702065116a00080390664478e24b24002d6431022f616731125602023267c6800626e627f4790741690000d581e730, 0x3110c38c72bc16a00000882c16d0008030220d782a0ef15300a8187553c67247308f24b43e855739d8f00c907981206b00981e86681338355938b23c8d50b28cf3a63fe1cd9060463c31680b40630f405e41545e4be1131676be0972cb16a311, 0x44f4990a802b0007558120228030ef0d71530b45e906382a00a8183c67247308f24b43e855739d8f00c907906b00981e86664441f5950b34153fe9061680f405e45e4be16716a1141090be1100a42432bb0c31670003fe7248036be0972cb16a, 0x45e05d0e60008030220d70ef15372416c1ec00a00975581216d23c3bc0b45e906382a8188f00c93c67308f24b43e855739d1678db0ea41e0f181e3cc36a3a61a94115fa34107906b86610f64361563f0e64be05d02b63d0df0740891230c02cb, 0x1975581e82a3c67667a974681872473074881b4b43e855739d0333e77503a68cb8033fe9068f00c900981264401b0220781d728b02012f0ef65102b8668a02532bc1680c80c30f40e605885e4be45e07222210b4fc02b00002d09778e0be87e, 0x64481c7304be05d87e78e02d85e0580c81263460d581225668027f07281a82f0113e139775000b4390aa0500df2cb4330d836305e63d07408947907800025e8183fc3aa4030090b10c934134673081c8124061300270633db41a158373072000, 0x7a974681282a74880364473081e72481b0094b48188f03e80c955739d0333fe3e790675001902b8800ce1021032f602f06606b0c81694be00b0df0bd2cb0ca0900fc0fb2ad23267c0e90780190003fc8183aa4030090b10b025e55967b3cd0c9, 0x31d33268264931f02b00001914c0f701900080375582a3c67667a97460198bd6c92dd39b39c3e80b23fe90602b02d03378e0758920190000ce0a43690640c803300001911a1578bd8c481308f04b80302f89531115308462c02b0007553c6766, 0xc90793a614989302f09b6bf7f568638b1040a40e20e785c3fe0c33694392680af0af0000087770c300001914c0178036446bf6be7a88921030a30d778e02004e02d63430f02b6e16d76aa3336d96ac32302b00001602b02b0007a702b02b000, 0x198030a402f8950d72d303207d32c3286d10d800015e3c615a19f27252303200033c0421624003c670100a81e73071d0d80031ec37f3b002703241c0030000083960d800001914c0174033aa71c00a73035f11e80325e0d58127e08e942e, 0x3b23a13a03da14900370140816516240281e7308030d810f0ce8902f602f0a30d70772d30322853111d867468d3290af00014c35f20814933c11e4033aa38d1fa10f10f0001110f97010e610b41e29c28f4e210f0000087fd10b0000083980e6, 0x203311051686d96ac02d78e87e3156b307c1c86210e532969207c00053410585e1680006e16d76aa0d83336316ac3231670006e16aa3333156ac0d800014c81e7300af6bf6be0770af00014c35f4033aa01901711e38d0af71c0423c683e, 0x8c786d16987e30f10206631c6ac6221c832c6b364f31628503225e0d581216a06b0740e248a07c0000870896e516a00014c11e4033aa38d3c604216270140240803216503200010431016964e6ac32c3336231690006e66e786d1c85e16b3169, 0xa401b3c60423b283e3a13a03da14910f00301b00007c89310402b0af01914c0174033aa71c00a73035f11e80325e0d57e042e3a66863fe26801b01b00002b0af01914c01781e7308036440220a30d702004e2d363416707c0975341276e66e7, 0x1b01e13e7553c629134f81201980373081e00a0098187450170b13521ea0350c985c03481323c4393a677268663e3fe0fe3690b038b8cf1cd0463bc3c30500900722bb2ee02302300001980340314c11e35f3aa01771c38d02b07c89302f104, 0x7c39d8c00b207c00001b7550508cb0190230e00348be02f0a48931040646bf80307501e13e3c629134f1110f90ca07c0000236bf02f01b7553c60198038f21ea07581314d1e915202b3fc3fe0332680500000088d202b00002f0a48931046bf, 0x65281690000062150f600000701e13e7553c629134f6440ca4be0650125e64e22300120000080f60bf0007558cb00701e13e3c629134f5f149b0c10903db0af0000080bf09000001901b7550508cb1e902301e13e3c629134f0e00343fc3fd, 0x270630113a28984254323ec0264170120760300496c35e626b16916e0e41fe57f4ed33d72e0da6b50120005834ee3080e40e40001110c46166ba2e458b2b69098666e763c12916c4ee16e00021e21b3db16c00028b3ca84421a0f6169169000, 0x490007558cb0172dd0340e002300001b01e13e7553c629134f81201980364489302f09b6bf1040a402d09778e0c40230070508cb4d23951e907c81d80e2dd82234c3fc3fd7401110f911924c7a405d0af0400410bf73b3573673801492081fa, 0x29134f80381d84a7c50790e00d00ca38207d0640681020e400001901b01e13e7553c629134f3950500120226440a407c0da07d08407d0000160da0da0007228ac0da00001621107c0000060161d50500007558cb01e13e3c629134f39d8c00b2, 0x81206342501143a04001e13e3c629134f39504b8e60120228033112552f10580666434be45e24c22387e2850b58ba2d260559132c2335cd02c0000ce10206616f0001194064143c705502623e41716e00001901b7558cb1e901701201e13e3c6, 0x68167f07408932544f65b10035b2004e50b500001b7558cb0190170e00348e63c63fc01e13e29134f3951e93fd0bf04135707b0128030403a57433e016e03e0270290264170790ca16f06402c0a40b500001901701b7558cb1e911916f02c027, 0x1740007227df1730007558cb3c62dd8223670af0411700008031110e401901b7558cb1e94d20178e681201206b02201e13e3c629134f78b6440750e00ca0340413fc3fd07b1190b504016f26a3a506406509710a07d5e60667f116d1c0230169, 0x11901e13e29134f1493a27a23a880320811104b81201206b02264402706342516961617478e30f05c02d1024be2be25503001851c4e214f17400004b01202201b7553c680387e88005d0654be0770976b83119098666e66e763c08712921b459, 0x29134f1493a27a23a817343a04004107b74316e02781206342516961604b8031741fb1f21b98800ce89005c3112be4be2850300778666b86e60872814ab5a31e417400001b7558cb0190173c68e64d21e98cf3db1ce3fc3fd28717343a04107b, 0x64401202216980311139504b06b61617424c24d2442858868668ba2d20ce1026e66e71272be2f10660745910ca2760306944981752bf5a017400064024617500064401b0120220197554d20178cb1e93c68e68cf3db1ce3fc1193fd28701e13e, 0x1e98cf3db1ce3fc3fd28717343a04107b11980311101e13e29134f1740760ca0650ce10206617400001901701b7558cb1e93c68e64d28cf3db1ce3fc1193fd2871493a817343a04004107b01e13e29134f3a27a274316e027812063425026417, 0x1740b500080311101901b7558cb1e94d20178e601e13e3c629134f8126448cf3db1ce1731493fc3fd43a3a23a81192870400417a207b74316e0270634250264171745e60760ca02c02d78e87e24c05d4be17400001b7558cb0190173c68e64d2, 0x29134f3951708cf8227403800273db8120637a53ec3fd7a44250264171493a24d28e61730af04135780301226c0b511164416f0f90650a45e602c07606500080311101901b7558cb1e901e13e3c629134f3950170120e40b52dd8221703fd26c, 0xc80760300775e66166b851c0973111fc0e48801028900e214f28510a8668ba2d27f11c85915c30f823372e2c160d0650000fa30f88634b90924c17a86651763f6e663c1d308721b4ab0e400001901701b7558cb1e93c62dd3fc11981d01e13e, 0x8030751110c816f02c0f90a402c0000b501901b7558cb1e901e13e3c629134f39501704b4d280381201206b02278b64481d2dd8221703fc3fd26c0af7407a48cf1197500413803db8b83883570270630111490b90d609437f4254323a2169065, 0x9402c26a0973111fc45e0e40ec8902858668ba2d285e59126202c0009090db8ba2d22625910e400001901701b7558cb1e93c60650e00343fc1193fd8e601e13e29134f3950bf04135704007b3a574316e0270290264173e003e0b504b340094, 0x1e13e3c629134f39501704b8e60120228036440b50650e00343fc3fd02c28709007d0f90ce89031107c2850da02c00001901701b7558cb1e93c60650e00343fc1193fd8030750b511101e13e29134f39504b01202264404134007b3570b90d6, 0x6be01b7558cb1e94d28e601202201e13e3c629134f81278b64410a07d7f116d8dc0903fc3fd3db28711926a0c106506f0777a23a807b1692551fc6810c84be06624c67f1bb3250947e407d00000f7e309400000882e06500001901b7558cb1e9, 0xb928524c05d4be0d60007558cb1e901e13e3c629134f39501704b8e681286685e0da16d8dc0903c73db06323d0c106506f89849b3a807b3ec2be2ce25502651c4170b52ff5900b90000081630b500002c89210301901704b78e10d64330f02d, 0x39501704b8e680381201206b02264402c6be89278e02d10d07d26a0d60b928762c09008405002c00001b01e13e7553c629134f0d63fc3fe7180d600007d01901704b02c89278e10d02d6be01b7558cb1e980381201206b0223c664411926a077, 0x1e98f20120227553c680304b15614d15202b08f3fe08426c62c31110d03378e0758920d60001e900a8be14d07d0b90000088d307d00001b7553c60190178cb1e90233fc3fd0498be02c02c00001b7553c60190233fd3fc8cb1e901e13e29134f, 0x3fe0fe0b400001901b02c1ea8130b97551e93a60120228030d70208f281206b01e13e3c629134f6447370d67300098180790b10c97f568677285c3fe0b026c0aa38b04d8cf1cd2321220463110f40b409705e11345e0aa00001901b02c1ea813, 0x1e90b90aa8250790b404b00715614d07d15202b39b84508f0f03fe1588520d66e70846e60620d986d6a062c0744522c233d1c83115e20335942630120000088f90d60000aa01901b02c1ea8130b97551e93a601e13e3c629134f0098180b1686, 0x87e88031008b2531dc67f6e70621720aa00005b05d87e0840000120ce0a40974f330e09b87e11305f0f345e02c0000087c10220000088e001b00000f2fa01900064480301901b01e75513e8123c629134f01202206b02c8f21ea0d78130202d3, 0x8bd8dc1e915202b0aa0000070428253fd14c8f101e13e29134f75504b0126443fe81c1585fa3cd0190408cb01b02243907d08f0f003f39c07b02c02f0670840aa1130ca45e0ed08400002f0070428253fd14c7558120126446c03754be0c824a, 0x81c15883b43903f8f102c03345e3661bc0b900e1f622f4de00e0002682696c40b900081314c01e13e00704229134f7d68bd0aa0b90aa00014c8138f101e13e00704229134f3fd0840aa39c8450b48d515202b08400000877f0b400014c8138f1, 0x4410044176440f00120ce0a400e16630e8640750308d604887e33d6900b93176b25e22c459300e00014c01e13e00704229134f8130840aa5fa01b07d39c3fc3fe3cd0ce0120a430e87e0f30974f309b11316671875584537e3a68f83813dc8cb, 0x64401b02208f85e8d602f07d39c0128ff4be09a45e02c02c00014c01e13e00704229134f04b0ed0670ca02c0008130070420840aa5fa14c8f101e13e29134f3fc3fe3cd81c15883b0227558cb43903f07b05681201b07d84537e3a68f87270e9, 0x8f0f003f84537e8f807b3dc00e31106785e1fd02c8d605b00b87e88063c03308b1dc6e76e628308507451a1e54b84b02531bf0c800e00000817c03300014c7558130070420840aa5fa8cb01e13e29134f3fc3fe3cd81c15883b43903f07b8f1, 0x4800000e14c0223f20070421ea0233fc1193fd01224c05f4be03f00014c8be0070420e00af82202c00014c1578bd8c402200014c01e13e00704229134f75581204b0126448138f10840aa3fc3fe81c1585fa3cd8ff83b8cb3a601b02243907d, 0x1031660da09a88662a68106232c32a0e464f0ec69413d0fa1755350da0000081770fa00000f0ec0ec00078e31388462c3110ec00000865d0e400000623509a00009213606810208400014c00e0221ea3f20070420233fd3fc0498be6c06be111, 0x3db38025523e4be14906308c3a242589845e8c93ec0c00de4175902f10da00014c75500e0221ea8cb01e13e00704229134f39505064407c04b31112702f3f20233fd3fc0491198be81201203f87e63d05b0f24be45e2410c804808406b1117a8, 0x37f0c84be4171b216f0812f187e0f213645e0dd0485902ce1db4a30650003403570b30de00004b31114c00e0221ea3f20070420233fd3fc0491198be01e13e29134f7558cb39581201264407c0da81d8221707c92bd7a40af8cf3403571fc2be, 0x14c0238be01e13e00704229134f7558cb39507c47e09006f3db0c100004b31114c00e0221ea3f20070420233fd3fc0491198be01e13e29134f7558cb3958120120da16d0903c73db28706323d0c106506f89849b3a807b0de3ec2be2551fc026, 0x420233fd3fc0498be01202f06526a04801e13e29134f45e0f264404b1276c06be87e0da62188075581206b2f08227913111198cb3953a83570412870dd09011b05009a6e76e606217209a00000860a0dd00032f6e15f03305e60da00004b311, 0x4b12704911901e13e29134f8cb3950eb8be01264445e0f287e03324c0f50c10da09a0dd0b60bf0403db3803a50637433e05a98980d304800075539584a3448de0b63e30fa0d30b60000060163840fa0000162660dd00014c00e0221ea3f2007, 0xf67305c00014c01e13e00704229134f75505b05c81d8227a405b00002f00e14c0223f20070421ea0233fc1193fd0120652f082204805b05f87e04800002f14c75581200704200e0221ea0233fc3fd06526a6c006b3f22f08227910486be, 0x8be01e13e29134f7558cb39581264481d8221707c90772f00af7a48cf6c06be2be0410400763db38006b3575e61f417314906301125530f3a241643210203051c0e205c1696b806563d0872814ab5a31e405b00086a2825a306500005c8b305c, 0x7910190792be84a2873448de6c00921360de0d00bc0901cf26a1661020c907c0302540e273801a04c51c5901392f13bd3ce3d123e23d1f50e92e341855d8b728a05b00001200e14c0223f21ea0070420233fd87e04b31164205b04802f3fc119, 0x9a5c25902253c50b62270e93e30c10000081240b600024c2f13bd3d123d0e92e340658b2b509a0006be89207713681d07905c00004804b31102f00e14c0223f20070421ea0233fc1198be3fd01e13e29134f7558cb39581201264487e64205b, 0x1cf13001a04c0920e909a3e34075c259022701a00005b04802f00e14c0223f20070421ea0233fc1198be3fd01e13e29134f7558cb39581204b01206b6c009207719a16681d84a2873448de9050ff0300de0d00bc0901cf9022be0c901a04c738, 0x3ca84421a0d806501a0000062120650006b80656e76e604c04c00028307452504c00014c00e0221ea3f20070420233fd3fc04905b24c0c17558120120335172b573b04b8cb2be04802f1198be01e13e29134f39564404106f81d28707c0790bc, 0x3443a20190bf1703db14901a00014c00e0221ea3f20070420233fd3fc0498be0cd04b7558cb2be0c105b24c81201203304812702f11901e13e29134f3950305172b573b01a34007b3571400762550190770bf7a28227c96c038006341604c1d7, 0xb61304164f72cd41890502604800000e14c0223f21ea02301e13e00704229134f7558cb39502c3fc1193fd02f04801a2f026a8226c007901a00000e14c0223f20070421ea0233fc11902f04805b10405c8be3fd01e13e29134f7558cb39501a, 0x11964403f01905f06484a2873448de0d00bc0901cf0c90507380480e904a3e33bf4343d104c81f05b1711d755384421a3bc5a790589665b6300ad1fb0864590190006402e705b0000084b704c00014c7558cb3448de01e13e00704229134f812, 0x1214c00704200e0223f21ea0233fc3fd11901a0ce0a40974f330e09b87e26a24c01981d07705d4be00e00000704200e02214c1ea0233fc3fd01a0ce0120a430e87e24c7558120330974f309b26a3f20498be0f901e13e29134f8cb39502c, 0x196440a30d716802004e16702f00000e0d53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a00030e601233c10b41e2891f40f20196c06be11529c2084de02c0000083fa01e00080d70801a00001289302f09b0a4312019, 0xf20198c603f32a6d01202a32104df04a00000f67003f00002c78e02d00e0d53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a00030e601233c10b41e2891f40f201911502f7a820829c4de02f00000e3c67550f70428e6, 0x2d30321d84fe0760000428e671c3c68e370140816515a1164cb0c209e52359719c14705f28b1ad05f0000060e105f00002f13602c00e0d53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a00030e601233c10b41e2891f4, 0x2a36d26d40cc07c00064487e78e02d02c04a16800e0d53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a00030e601233c10b41e2891f40f20f70194df2100760cc32a6d462204e1966e107c0000428e63c67557016d2694]
private def c_0_9 : List Nat := [0x81e16f16633c10b41e06341c81a3bd15e15a80986f15522b48d1f101c10e6c569133002f00064400e0d501e3c67550f726504240201a15e87e04a05f02c78e02d7018e335f8e64003c01d00ae71c3a18611493a000333c10b41e0e680907c2a4, 0x2d02c04a16805f07c02f4df0760cc32a6d102f0003c67557016940761e00324fe1d807600087e01202f13607c64c31364478e02d02c04a16800e0d53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a00030921020e2730, 0x8f301e0194e20dc11356234b04719a67d67f0871ae47c07c0003103120a407600000f4b104a00000e0d53c67018e375535f26504240201a8e64003c01d00ae71c3a18611493a000333c10b41e3e30e615e0f701e01901264487e78e0f21f4289, 0x54931a07c29d5e66c45f01056e107c0006441040120a430e00e0d53c615a7550f78e370140816535f26504240201a8e64003c01d00ae71c3a18611493a000303333c10b3e30cd73081e05d4a11d45495531fa04a41e0e628f0f909707606341c, 0x16515e15a0196c420938711344419a3af0414602b624d51909a00000e0d53c675586135f26504240201a8e68e34007013c01d00ae71c3a11493a00030a410401216610f30e09773081e05d03333c10b3e30cd0e60f740816515a8096444a11d4, 0x15a01910513b09b4445496211131d42041084ef4534e301c09e00010431a5f06e109b00007c00e0d53c675586135f26504240201a8e68e34007013c01d00ae71c3a11493a00030a410401216610f0970f573081e05d03333c10b3e30cd0f7408, 0xa409716607c09a13b09e4445e611320938707c00007c10400e0d53c67018e375535f26504240201a8e64003c01d00ae71c3a18611493a000333c10b41e0e60a428f1fa0f901230e1660970f573081e05d03306341c81a3bd3e30cd0f7408165, 0x303301913b44411511309238716620909e00000e0d526504240215e3c615a75501264405285e08b27e1ab1dc10e1e709a00000e0d526504240201a0ae8e671c3a10123a00f573081e05d3c675535f8e34007013c01d0861149003033019644, 0x81a3bd3e30cd0e60f74081658f315a80901964409e13b5e64442901150921361660f91fa09b5496211d42041084534e301f01c2a36d201c00000e0d526504240201a0ae8e671c3a10123a00f573081e05d3c675535f8e34007013c01d0861149, 0x3a18611493a000301203333c10b3e30cd0f740816515a6441f41d48925490da3300926e131a01f00007c09a10500e0d526504240201a0ae8e671c3a10123a00f573081e05d1043c675535f8e34007013c01d086114900303333c10b41e06341c, 0xd53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a000301203333c10b3e30cd0f740816515a64410501c4a11f41d401f8925495e60da09b09201c00010400e0d53c675535f26504240201a8e68e34007013c01d00ae71c, 0x6c00d526504240215e3c67550f78e615a0126440a30d708b04e25a18b23401f00000e0d53c675535f26504240201a8e68e34007013c01d00ae71c3a18611493a000301981e73001203305d0f501c6c006b11544401c00007c09a00e73081e05d, 0x6c041e32a28f6d01202a32104e302f00000f7ac02c00000f7aa01f00001900e81e7302650d53c60428e37017558e64004023c035f86101a1d00ae14971c3a03a100302f10401c05c0776c002c10f01f7b211b01c00001900e81e73002f01c077, 0x3136b510e4d809a0000170d525e6eb0091ea8267e93cd8180990b055907c00000818405c0007a86447ff01f7ab02c7ad7af7b311b8c601900e3c60421628e37017558e64004023c035f01a1d00ae71c3da3a03a11fa14900333c0e610f0f910b, 0x89150909a1b804a4e41381da1e51465430930004033aa0921020e20ce8036c073064485e10520a04a1fd67c09a1018aa50509e0a56e70626e607412d44b0ad0008808033130ce8906e14d81966b36916986ac6313237ae0206d709e000880657, 0x9300002a1218911285000ad0000928031660d581c7309013fc34625e8126448800ce10224a0664be0c82563e83e281a0e982f0113e100b07c40335f8103aa8e967b1cd7a58e780a7e013d81319738b8212270c94084390b00933920ad1280e5, 0x24a08c87e05d03344408c00080d3510c10000d581c7309013fc34625e81264480309313687e05d0334be8ff3e83e20e982f01107c40335f3aa67b1cd7a58e780a7e038b8212210c94080b008c12102a3925015530ad6e70626e607412d447, 0x11005210d68b6422670c200025e81209306b0d581c7309013fc3467448260c172c4c86eb8e91cd1e30178eb81371c1585fa0c919738b4394310b00c30e90117a582139211508c4be05d00b87e78e13d02d5170582cb0c86be1031b61db04a04a, 0x9167c1020fb55967b0dc0783e80171ea07800025e8120e90443e21302563cf6802fd30a27f5a70dc0000fe25e8183fc3aa4030090b10c90b03cd0d367b1480723a681a0d03e10d30003fc25e81338b5fa1cd3a61480d300087e78e02d644126, 0xb3a602e04641500b0004be81c73005d87e78e02d0580c80fe25e8183fc3aa4030090b10c93cd6440d30ca0fc09107823210203f25611b03f0003fc3cd81825e3aa4030090b10c964481c7304be05d87e78e02d85e0580c81260b03460d50fc, 0x3fe34636900b0c34393752bb02e32a6d002e0000081f302e0003fc04a0fe00b8ff00b00004a0fe25e8183fc3aa4030090b10c93cd81209306b0d581c7309013464be05d87e78e02d0580c80c203f0e90444067271300631cd3db3cf1585fa8f5, 0x7ab02c7ad7af7b38c601c26d01901232c0990962730814c004400025e0c901c00e00a0b00cd3e90c303f00002f25e7a86447ff01f7ab02c7ad7af7b311b8c601c01900e00a01240315c11e0f735f3aa28d8e971c7e04c805c1490c93a668638b, 0x24c9074be26102e00010402f25e00e02e00900a6eb8268180b10c98c60190127f559585c8cb43903f39d0b33fe00b0443756d032a03f00010402f25e00e02e00900a6eb8268180b10c95958cb7f585c43903f39d0b33fe73081e05d6447ff01f, 0xe73081e7a86447ff01f7ab02c7ad7af7b311b01202e87e30e16f10278e02d8c601c26d0199014b43e73e89032542610c802f00000e8c601c26d73001981e90100a10405d02f25e02e0096eb8268180b10c903f3573a604170c05a4b43e73e8, 0x940335f8103aa8e971c4c81495ff68638b14b3fe00b3893750fd04432a6d004600000855104400003f25e00e00a7f502f01771c3aa8184030b100902f00025e81200e00a81e73035759f3a604102f01703523c3cc40505600c3957e003f000, 0x10225e8120e273081e16f8c601c0198260c171c8eb4c86eb8e90c981368641b1493fe00b43138b0b037501139232a0fd0446d004a00000e01703f7a86447ff01f7ab02c7ad7af7b311b01202e87e30e10225e8120e273081e16f8c601c01900a, 0x98185570b139d0c90b33fe00b25626004a02f00000f2d104a00003f25e7a801900e00a01201704604a3aa8184030b11ea13f6863fe00b07c26804600000e00a01703504623c02f85c03f7a86447ff01f7ab02c7ad7af7b311b01202e87e30e, 0x421628e37017558e64028503c035f01a0ae1d071c3da3a03a11490030fd0e20446d032a6c006b11544901f00000e73081e7a86447ff01f7ab02c7ad7af7b311b01202e87e30e16f1028c601c26d01900a74425e03f02f85c0464370f772c3e8, 0x87e78e0f228902d3116424fe26786f69b6d42a302f0003c68e370140825a18b2c102e02e00000601642202e0003c68e37014087552d203202c00000e73001981e01c9010126447ff7a88c601f7ab02c7ad7af7b311b02e87e30e10216f02f3c6, 0x5f3da3a03a114900302c02e02f08b05d0f50332c235b33d15d6d36d458203244501a0000081a403200001f00e3c67550f702c64416204240202e6507018e335f01a8e68503c01d00ae71c3a13da1493a000333c10b41e0e601e15e05f809012, 0x68603f00001a25e00e0c939e02f03700000a81e7300b100902f03703f02f0006f970d03f00084070e03700072203702f0001200f544501e00001f01c00e81e7300126443c604216201e8e37018097558e64028503c00f735f01a15e0ae1d071c, 0x82672c4c80cb1496eb0178133a63da10e71c1d06c83893fe00b10514b0b95ff01e00001a01c00e00a7300b002f3fe03f6eb8260344b47243e855704400003f01a25e01c00e00a0171ea3520346863a603400001a25e00e00a0f735f01742e197, 0x3fe00b0980463aa0ee4035591ea03700001a00e03702f0343fe25e00a0c14c81cd38b04600001a25e74400e00a81834333c72c4c814901738b71c03700001a25e81201203300e73081e05d01932a03201c58274400a64401e03704481834333c, 0x2d10d1021276420e26c86940f810e06c6eb48782618e13260334b6900c90fc1140ca01e00001a25e81203201c00e58273001981e90101205d03301e0374b43e80814be46f26101e00000e03702f39f01a25e73001981e01c90100a012017034, 0x1c90164432c08003210c6c009208410250732a0e26c46bc69433a06c63148719618e1326e169110e04e60372c0c934b0fc1140ca04600065001a25e81200e73001981e01c9010126440ef6d36d46a26c009258203232a16601e87e78e30e084, 0x4861961866e10c504e7242b40580f704600000e72478e02d01a25e73001981e01c90100a0096eb24b82681802f0c934b0fc0ca0980bd0df05800087e0196c76941966313233256e504a00087e78e02d12701f02001a25e81274400e73001981e, 0x970a36eb82681802f0440c903739d4b43e80fc0814be3750983fe0ca0de06704a00001f01e02065001a25e81200e73001981e01c90101287e78e02d10d12764262a2670f869b0466a006e13204a32a6c06be06b3292316b888633810216f631, 0x2693fe0930780000160830670006306213213296bc05f00000e73081e05d01a01f01901c9010120a36eb82681802f00b0344b43e808126a4be05a00001a01900e0123fe0fe00b26c00b00000e73081e05d01a25e01f01901c90100a0126c06be, 0x73081e05d01f01e02074401901c90100a6a031764e6b232a05f31a6c73311056c43293306296db6d932116a07448447c19519a1e10673570788260c172c4c86eb1388138104a11f705f00001209216601a25e01900e00a3aa81840302f0094aa, 0x1c9010814be04c26a3fe04600001f01901264465001e02004610408b04a05a09213616605f0785e66c46bc10509b63062133601e0003296216d131a3306e16db33133a6d907800001204608b65004a05a09216610413601a25e81203307600e, 0x5d0921666c064401e0e501f01901c90100a02079c6e706207447c04604a0170372d304481834333c8264c871c1491381926eb8131976863da4a15fa7f51f71d354705a00001a01c00e7304b43e804a00001a25e81201203300e73081e05d019, 0x1963236ac05f0006c001e01f01964410413605a6296d131632a64d69416805a00001a25e81201203300e73081e05d09216664401e0e501f01901c90100a05a6d36d487458203228b0a604a0814be46f26005a00001a25e81201203300e73081e, 0x81e0122b32b44388cb75008300000e01708011e13f1ea08000000e01703501f6442c235b33d15d08000031e31c6c70780006446c001f05a87e78e02d16813601209216601e0e501964c6746d131331132a64263d6946c531469133028b6e16d7, 0x1361020e200e73001c08481e90148a19a01f01216605f23101e31664264478e02d0520e574400a3140807240f772c04a00972a6038185572740c934b1060991140835590581ce49006d45a4ae1391b93db0c85301bf05800000e0f772401a25e, 0x16801932a69431663d64205f01a25e8120921361020e200e73001c08401216681e90100a8746e706287332907407848a1930586913131c86ac0c504e7240f72d52b400927424b0916a70580002da27a59c0910006c001901a25e81209205a87e, 0xe201e64478e02d0526c001f16800e73001c08474401981e90100a32a69405828b0200a612f0a56d458272472c04a03281855702f39d0c90991145590ca0f60fc48e06d4871641501355670eb14700c05800005a64401e0e56c001f87e78e02d, 0x9431c05f00000615405f00012f14756905a00001e01f01900e00a0126446c009216605a87e78e02d16805f0586226d362a1960203293166e16166a90c504e3137240f76a62d52b40092da27a27424b59c05800001a25e81209205a87e136102, 0x72c81802f00a72404a55700b39d0b255920f01c0de81e0c90b33a604171286f00923c8db05600c0d91ce7304b481a1303db03605a01e6441ff0e50206e66e707406201245758705f16433d1670e80671f81e11061bb87e6b378e1c802d7e46ac, 0x23c8db05600c0d91ce7304b481a1303db03605a63440634164401e0e56e66e707406206b9010120672ea1271e15ed8c787e01430f48a10214f0140000ce0a430e09300035b33d56609100000611d07800001a25e81201f0190580ef00e0f7744, 0x1ce20f71286f23c8db81a05613000c3db0d90361ff05a05f0780911670671e187e09301402a8aa57401400005f07801f0190580ef02001a25e81200e0f774472c81802f00a72404a55700b39d0b255920f01c0de81e0c90b33a604171286f009, 0x1c00e73064401e0e501f0190580ef0200626e66e701a25e81281e90101205d17205a00001a25e81264401e0e501f0190580ef0206e66e707401c00e73006274400a81e0124b47240f772c04a00981800b55702f39d0c90b30de0b23a6559041, 0x16701e00001f01900e01264401e0e50580ef02001404e08063416705a87e09312705f8c730f01400064400e01f0190580ef01404e0200801671686be12701a25e81201e0e56e66e707401c73006206b81e90110216f67448a3280e267905f000, 0x6665a65c0bb05800001230e64401f01486609385e01a25e74400e73001981e01c90100a30f5e668912701e7240f772c04a00981800b55724b02f39d0c90b30de0fc0833a60020ca1140c06be0df26900200001401f01900e0170d70ba020080, 0x1c848a64f0e201e00001209378e01401f01900e30e7c800264210d0580170d70ba02063405800001f0148668c701a25e74400e73001981e01c90100a6447240f772c04a00981800b55725302f39d0c90de0f410905e45e6be7cd0985040c8316, 0xc80b30de0b20982683a65590ca3e90411ce0ed2cb2b371245e23c05e8db3bc64281a0560430104063f922d2fd5bd01000064004304300001901a25e81206b01f01486600e73081e01c9010170d70ba01e02008031c6e76e60626226ac07432c, 0xf772c04a00981800b55708102f39d4be0c90b30de0b226a3a65596be04126971261628b21a0f601e00b0000060ab01e00001209301a25e74400e73001981e01c90100a05810210316f01e4b47240f772c04a00981800b55702f25439d3410c9, 0x86601209385e0026c01050cc69413678e01a25e81201910d31667c09a6571ea31309e13f6b512f15914735b33d2c25c700b00001401f01900e01010400200b0170d70ba02063400200000e73081e05d01a25e74401f01901c90100a012644724, 0x64485e6c01050cc69416673001c08401981e90100a0a604e6e70626d207487348a19a01040311e35f81010e3aa8e78e942e13869f86d0c934b81306c10611420345a03400000e01701a00a1ea60313f03407c3fe01000000e01703564401f014, 0x2006e76e606207449005e6423144ae1b90c813a26a27f3fe03400064401f01486601209385e0026c01050cc69413689001900b63d03428b6c86e16d70801963236ac00b00001209300213689001f01486600b63d00e01701a25e8120921020e2, 0x81e7301393db38020a02902723c3c204300064401f01486601209385e0026c01050cc69400e81e73001901c90101a74400b72c25e81802f0c900a72404a55739d1140840ca0ed45e0591360fc67c8c70f70090995591ce8120921020e28901dc, 0x840ca0ed45e0591360fc67c8c70995590f70098120921020e26e76e606207486d48a10604345a1fe4b045c1b90a813a03400000e00b0f700900a01a74472c81802f72404a55725e01c00239d0995591ce6c064401f01486601209385e812019, 0x1ce8120921020e228b6e16d709e6e76e60621963236570746ac10648a72a45a1393db38020a02902723c3c204300003464401f01486601209385e0026c01050cc69400e81e73001901c90101a74400b72c25e81802f0c900a72404a55739d114, 0x2e03ca01e56a41f5951440b855201e00000841d0590000eb14700c05800064401f01486601209385e0026c01050cc69400e81e73001901c90101a74400b72c25e81802f0c900a72404a55739d1140840ca0ed45e0591360fc67c0f7009099559, 0x4a81855702f39d09955903401e16902939700200001a25e81204305800e00b0f774472c81802f00a72404a55701c00239d09955903421a0f612f01f0148661360c901209373001981e9010846c064485e1140ca0fc67c4b40921020e23a5059, 0x87e03307600e73081e05d89274401f01901c90100a6441d755328b0208966210a612f0a505864e72472c04a0095828185570817e939d4be0982600ee46f5590823ac1550f656900b00001a25e74401f01c00e00a81e73064400200b7240f772c, 0x81201200287e03300e73081e05d89201f01486601901c90100a00b6e76e60620740e447c6c019a04604a01703701004435f81081833c1384c871c7e04a18130c903f1f701e3463a363c4391d32df54c00b0000081d201e00001a25e812012002, 0x200900900001600632d00900001200e73081e00a01901c90101f01a25e81201400287e89205d00b11e00c05982f5130090eb8ba2ad81823c0635fb02702f0443940810c90370ea4be8db0b33fe0b937510532b2620dd5bb00200001a25e, 0x6b2fd01903314e0db0c41f702056b0ef15b8816984960190000090020126c43bc87e46e8ff2200db0f41f744456d4e156b0bd2e00e30145c801900000612e01400000201003c6980203297b201200000632e01000000833e00e00014c11e00b, 0x6e16aa6988a305301c0000020090361ea72400a00123c1ce73081e0273c221a3ca87e05d8800196c161a0f41f708a4a213720747d6c414e56b15b0d81dc01a2aa01a00000f1dc32261278e31487a01a00000900223c3bc3ca87e0b90126c36c4, 0x251381200c3c673081e00a00105913f81882f23c1ce02f2ad0c95fb02700e3c23a51301ea3db72455703639d0ea8db4416ea0b33593fe01a01c01a00000901c0126c36c407901c00000900287e05d8806c161a0770790f41f76c208a01003c, 0x90503f65364604304803f0000160a204300001663703f0003c60378131190223fc1ea0230370005138237c53c682581201f8d58be84539b7d68cb01b8c337e3fe0341cd83b3d67270e90370006ec8471581ea8130340008bd14d1e907d01f000, 0x2b0343fe81c50a8f882f72701a00001a03751381200c81303f0221ea8cb0e043084a3a504003f0000090020c934001a04b51381200c3c687e81338202282d8c407d0507038b50230e061581c3fd31134428703e7384340e94320b64f7418026, 0x28802bb2ee6e76e66bd2830106e131a63030a2df59204400000900200b0360273c287e05d00c88002a08f6626156bd0f43111f70100a408a6e131a56c14e22004c03f00081200c3c651301a03703f01f8be39c84539b8d50b48c337e8cb3a6, 0x160b705a0000020093fe72400100a88087e1f70483103118a31106886af6b12532bc2c325b04a04800000f5a204a0000f481e73087e05d03608a3fe0ea00a8800a43692ee0444972196ee04667d5b309b27f63004800081e088095046000009, 0xb35953593fe03f41504803861561a1102190b905a05f0a42ee2bb06c36900e0000096150380e50666c42dc6902cc6b25e22c35a006c0002fd2cb59006600001608e05f00000200961a87e0383c681201005a6c406b0790db03308146e05a000, 0x3f00000b03700751381200c15714d8133821ea8cb0230e043009084a8b83a502f00000200900b01a51381200c3c688087e73081e00a00105913f81805d82f23c1ce02f2ad3bc0c90635fb02700e3c23a51301ea3db72455739d0ea4418db6ea, 0x88087e3fc3fd8be0aa24c07d1ea1650500e06156e76e60622b63110740a406403f84a3442874300de03e0bc1cf0c97384340e94320b67263c541823e28c0263a85bf90505c2e804517a09d0403ce4ff1c91fb4b601a00080d4910400003a5040, 0x3fc3fd0bf8233808b801143200c00000b5133c681200e03701a8bd84702239c39b0cf70f3e882f3d413000e00000e02f00b51381200c3c68b501a8bf0231ea81314a01f02b0d63fe01a00000900b8b500e02f02a03704b01a51381200c0eb3c6, 0x58d14e01a02f03a0f61c66e10370000090026e76e66bd0742830104716d708702f00001627c01a00001600600e00e00072200e00e00001d00e00e0002a73062d85bf00e0003c681200c00b51300e8f28f134c81d0d58228e68cb80e2dd0af740, 0x961a87e0388136c36c469206b26c0db20820035b03357246e01801800000200904b14c87e8443ca21a0652936c36c403a03861561a0db1dc0e508b03a0000eb2b63112e849658d0d801a03a0000090eb05d24c16502a0506152b62e800e, 0x41703703a0186156e76e66bd2b63112e80108fb7002070a458d01a02f6e16d714e31a0875bd5df63003016c4ba0180000eb16549786a0182b62e85fe01800000200981387e03861a0e50188fb20703f08b61d0db01800000981320035b57203f, 0x1624f03000014c6eb8263fc3fe5fa3cd81316b0221ea02f0000020093c614c6eb82600704b00c81288087e81d82280e2dd8f28f134c7408bd7433fc3fd8cb8138231653e024c7a439505d49b0cd0eb1700410bf3573db3800633f8416026, 0x24c0eb00781203a2e80626e76e66bd58d07401070020703001a6e16d731a28163013a1290370401e42e145973b04500d0b605517130b1404aa5a74f509c00d0008983c90e900e40600d14e47100d00000813304500080d55c040000008180037, 0x3e0e001f81200d00e4070e903a3db2873be0413f807b41702600d00000714c0bc0901cf23e3c503a00006302542441723e00e00000200988014c3c66eb8267d601f8bd0aa1ea04904b6153110a40f90180640e02b611902300c7433e016587e, 0x81200d4160630250b600e4143bc0550e905b1713e358d9054aa03001a03721a49603a1fb09b63008612a45900d0006515b403a0000090026e76e66bd07428301013a6e16d70372e104003700001814c3c66eb8267d68bd0aa1ea02300c7433e0, 0x300000060250250007221ac0250006530d401a0008d40a00c93c63573a61e98131ea00e0d004184a00e0003850e000e00000988014c3c66eb8267d601f8bd0aa1ea04904b6153110a40f90180640e02b602300c7433e003e11916587e24c0eb, 0x3700072203703700001d48903700000802102100002164b81e81d77b6cf7ef6836851840640f92a511c1a155e44a02100000200904b31149614c0aa21a8800a406487e6306213376980100f66c36c469256a06b07931614348a6460862cd905, 0x1a86d8aa72e2c15c702500000900214c3c66eb8267d68bd0aa1ea02301f0070180e000d35704128709002a1cf8120bc88004b6153110a43a805c0491190eb00c87e84449601a04355302503064664d13032a0e90213d1037171021000008037, 0xd3a835700e05c04184a2870d00900210626e76e66bd07444b1296b611202503003731665333d03e00d00002a1658aa2c15c703e00000200914c6bd2076e76901c81006b24f206a20003703700000f4680370000750e748a03000002a1650eb, 0x16d0903db2873c706f05d3f807b02641700e03861a0e590202103308b47e13715103f00d00000961a61d0db0210000eb2b62e85fe00e00000914c3c66eb8267d601f8bd0aa1ea0490180e01190230eb00704b00c81288087e6153110a40640f9, 0x49604f6986e105302600000908f6bd49601a6920f002500014c15701b1ea81301b00015240800e0000183c614c6eb82602f7d600d8bd39500d0000090020183c614c6eb82600700c81287e7d60aa8bd74301f1ea0231651190e000d49786a050, 0x1f739c50a7270360f302a0eb00c2c233d03e06708a4543770c605c5c713a35b36614b02453202400000207403714c81303687e0f38806e16d731a12b63008544745515f1fe21c55f5673c828803e0000067bf03700001a86d0f0030000002010, 0x8c381308f61531187e0250260246f515632787402400000200987e14c01800d00e8cb01b07d8458c381304b08f6153118800250266e76e60308120743c66eb8267d63fe2830100a40643698be73739b03485207b05e71837e3a68f83810633dc, 0x7188f850a8526153dc38172707b3111f706305e0a43690640250100266e76e628307403002403f6f57b233d03e06708a45437712505c4750856b663032931a00500d00000214c15332787403f00000900288004b14c01800d00e8cb01b07d845, 0x748131e90364bc01b1e402455801b00000619402400080d49f01b00014c6eb8268bd8473e839c39b0cf00e0000020090183c614c6eb82604b00c81288087e00d8cb3a600e0eb01b02a07d8be39c84539b8c337e7d67370f38133fe03403608f, 0x2b81c6eb82639b0348520043fe39c50a3e277141737e3a68f83dc1f707b82587e05d0eb0f303600c8128806e76e66bd0620740102ca01b0676e16d731a12b63062144745533620c03315f57b5753041568740040000020096bd0108126e76e6, 0x6c44f60ef6c821300d0000096626153111f749602608a6926aa31600d0000093c688087e14c04b01800d3fd00e0231ea81314d15208f61531100402502600400000900204b14c3c600d3fd01800e0231ea81314d15208f6153110a401f8451e9, 0x81281e03523c6eb8268183a66863fe0b038b8cf1cd3c30114310eb0c977263e1310276ea3593c207287e5590f38f503605d8808442de01c0a63ca00d08f21956a0190146c161a6121f704628008a4a25bc6e11d90a72795c84eb621700117337, 0x630d535285c73081e01143108f41521900d0c977263e1310276ea3593c20723bc87e5590f38f505d8806c36c466326c0792532bc2ef06661a6121f76ee4a22df27f1d95a300e0000020090040171ea8131e93c60d500a00c0017e935285c730, 0x1cd3c313173081e0276ea3598120114313c287e5590f305d08f00e0100140380210e508b33d2c235b0a100e00003681e1f704608a6d701400000900281200400a01703500123c1ea00c7e93c66eb8268188131e93a66863fe0b038b8cf1cd3c3, 0x1310630270110726ea3c235900d00e6626156e76e66bd0623111f70740100a408a3696d76e104412b31a41544702a14e56c00d00000200d0040173c60d500a00c0017e935285c1ea8131e90c96eb8268183a677263e03523c6863fe0b038b8cf, 0x740107002ca0a41ad36905c2bb02454f51c2df6b64662681bc0f50d257a00e00000900200401703573087e81e05d3c60d500a00c8128806eb0011ea8267e923c8138180c93520361e985c3a68f577268663e3fe0b055938b0f38cf1cd3bc3c3, 0x26e4710180000081aa0190000161c701800000200900400a00d35f4033aa4c801771c8e914938b3c61976863fe0b073081281e00c7e08eb7f585c4310110e93bf8213924390d50c901e12181381087e05d8806626156e76e66bd0623111f712d, 0x8101f70170358fb00c70001071c0c900e1287e08eb4088918e914938b3c61976863fe0b073081281e7f585c4310110e93bf82139212102a87e05d0d50f308d0d239134b28c17a5de1441ad07855f0181421416e16306215e40193016d95a816a, 0x8eb7f585c4310e93bf82181a4080180ad28c4178138101f70358fb2ca70089138b3fe0b043973087e81e05d46645544721d1e503315f6d75c801b57e01c62120c30157b01b0000081a701c00001621801b00000200400d35f00a4033aa4c8813, 0xd35f00a4033aa4c88138101f701001771c0c900e1288e914938b3c61976863fe0b012173087e81e05d0d51ad01b16a6d936046545414101b00000200401700d4033aa71c0100c900e1281211ad07835f00a4c81976863c68e914981200c7e0, 0x180380210e508b33d2c235b0a10180000020040170358fb2ca00c70000d4033aa71c0c900e1287e08eb40889100a35f4c88e914938b3c61976863fe0b00d501e7f581381073087e81e05d1f701801b1445c803d466455146018000002018004, 0x7222f901f00000900400d35f00a4033aa4c801771c8e914938b6c33c61976863fe0b073081281e00c7e08eb7f585c4310110e93bf8213926c41150d507906b87e05d61a02126803308c46e01c00080d4da01b00000200e00401703500c87e, 0x85c4310110e93bf82139281a4390d50c901e40803587e05d88003700e8911280186c36c466306b0791152bc01b14401c01f17a34b0f30ad45d28c28403d4175c42ef00e00000202a4440f308d0d239146e28c22e5de5e301f01f00000601f01f, 0x3bf82139287e17a34b0f303300e0a605d0d501e6c111507945f01e0000090020120c46c30206980ef49688101e0000027002ca8fb5c801800000200900400a00d35f4033aa4c801771c8e914938b3c61976863fe0b073081281e00c7e08eb7f5, 0x4c88eb71c7e01494080c91977f538b68685c3fe4310b00e90113bf82139200e8442de3ca0186c36c401c06b07911501e01f00d00000900400a00d35f4033aa4c801771c8e914938b3c61976863fe0b073081281e00c7e08eb7f585c4310110e9, 0x72400a3c688055328b1dc62101c01c0008027b764a6982532bc2d52745a501c0003c674472c8cb3903d038055902916901700000f6720110000090386151dc0e569200e00000900473087e81e05d3c60d500a00c81201703500d40335f3aa8e9, 0x81855739d0f70017e90c981e88023c01e81355938b0368d50b28cf56a63e3fe2191cd6626153bc3c33110630270a449641a3692ee03a6f72bc6305af01e00084421a06501e0000090026c301c6f50206980ef49688101c00000200400d0f7001, 0x6306213370ef69f11f2b801101701c2bc3ca2a05af3833990295152ef1ec0b23bc82101700000200c84400400a00d0f70017e981201c12f05801e38321a0f656a01c00000200971981205812f00c8443c674400d72c0040d57304b43e872400a, 0x200987e00e01003c04f0120d86c100e00000200987e00e01749631106064900e00000900287e00e6c300c8443c674400d72c0040d57304b43e872400a81855739d0f70017e90c981e81288003a69225331606065364d68d6b30a455332a, 0x16126c3fe24c26a4c165f27b6ca32c3386d201f0000090021106626f58663270ef01e0000020090100047303c687e6983270d16f57b20d81103291270a486301201732a6ac0113152db6b301c0000160170170003313326c101700000f671012, 0x74472c0d57304b43e872481855739d0e861a0f461287e81e05d81288064601732a6d92a501116a3360680e26e76e548a0e51ae12c18968b46325c0670de36952e02500000200907981206b01005d3c63270ef8666e76e606207449a0674630a8, 0xf70017e90c93c674472c0d57304b43e872481855739d61a0f461207981206b01c01000e87e81e05d7b202531502b64e32c26d57546208109f4c002500007657532c3366956db31e02b0000020090127b20a400400a00c00d0f70017e90c93c6, 0x3360680e23156e748a64612c14314414545d1135592930293970250006c86ca33802b00000900200400a00c00d0f70017e90c93c674472c0d57304b43e872481855739d0e861a0f461200e81e87e01f6f50250250000090020a400400a00c00d, 0x33101f00563032f01f00003308146e02900000900201e3c60040d573007981206b01000e74400d72c4b43e872400a81855739d00c0f70017e90c987e81e05d88061a6120f43110a40256d76e133331a6d962116a02b3276f50123382a5011695]
private def c_0_10 : List Nat := [0x4b43e887e81e05d00a81206b07901e02526902902101f31101e00000200400a00c00d0f70017e90c93c674472c0d57304b43e872481855739d01000e02587e81281e05d06b0792690290c43270ef8666e66e712304d3fe2816d70e80210f465f, 0xa8126150210e507603308168e66031553b16a64d8663397b20116e526d0740254c047163026e02b0000511a302500000200987e0161100d16c131012731185e0526476d76c833953b01f0000060162a901600000200400d0f70013c60d5730, 0x72c0d57304b43e872481855739d0f40a40d16c181e05d8120300680760e20c48666d36d45820324742752773fe0340006600116d36d433a03000086611f01146226d01100000900200e01001e01f6c187e01600d3c60040d57304b43e881e05d, 0x4b43e872481855739d0f40a46c12690d181e05d8128806e56d767d0e82530346e687407411f0353590de05c0e73fe52f28303400007f06746103500000900200400d0f700100a88000e01001e01f67d2536e587e02b13464d00c7e90c93c6744, 0x15120071256535b03700073081e3c60d53608126e76e60740622830376e127d01947b03700011f6e73c60d581e7308120e80354613590700e716103700000900200e01001e01f87e02b13464d00400a00c00d0f70017e90c93c674472c0d5730, 0x64d64603403733912c6d36d45823383280326606d96210680e23600da0e84630880de3fe3692774740160000090023c674472c0d57304b43e872400a81855739d0c90f781e8126e76e68740743386ca0373fe0b30de0b22813a653c559750137, 0x1ce3cc3c21cf8db81a0563d321903681287e31105f03802112f0580e506908b01c00000200900e3c674400d72c0040d57304b43e872400a81855739d00c0f70017e90c987e81e05d81288001070001c01e0166c10d133d26901f0a402b0f4134, 0x3e872481855739d00c7e90c981e0b30de0b23a65597501ce71223c3bc8db2ef05601c1106776f52750d95b101e00000200900400d0f700e0166bd3c60d57304b43e800a00100c7e974472c72481855739d0de81e0c90b33a675071223c0b2559, 0x6d102b0000093c60040d57300166c307981206b00d4b43e887e81e05d00a31001e3fe26c0290213118a31106af6b101f25b13206e47601e00000f65401f00000200987e3100166c30ef00400d0f700100a88000e6632533c674472c0d57304b4, 0x72c4b43e872481855739d00c7e90c987e81e05d81202b0313fe3e90b30de0b22bb3a65597501ce71223c3bc8db2ef0563f906626a0986b812c08845d03400007906b26c0296233336d90316e53380136950e56a013206e25f47603100032c328, 0xa81855739d00c0f70017e90c987e81e05d3fe0b30de0b23a65597501ce71223c3bc3cc8db3c281a0561cf2ad3d33f90362191f70140f102a89147d56b14e0140000090020a400400d0f700100a88000e0166632533c60d57306c30796bd744, 0x7e90c987e81e05d81203461201426c03132c0136d10e533669268b69e6e56db25c31512c3336466d916a45d0373e70d00be8cb2c42bc5a001300024c2814bd03700000200961a3c60040d57300166c307981206b00e6bd74400d72c4b43e8724, 0x34181e0d03738cb2bc0142d50310d959104747305c0b535903402702841303100041741a23b03400000f5a50310002d53042741a601400000200900400d0f700100a88000e0166632533c60d57306c30796bd74472c4b43e872481855739d00c, 0x40d57300166c307981206b00e66300d4b43e874472c72400a81855700c0f70017e987e81e05d88026c0317f570c3e735755924c7121ce46e23c17a3bc0ff0140140000020f700100a2742533c674472c0d57304b43e872481855739d7e90c9, 0x5296b890719c12c01b0130000020090166c30ef00e6636bd3c674400d72c0040d57304b43e872400a81855739d00c0f70017e90c981e8128800a401312f05831b6210143fe0b30de0b23a65597500f67124576f50e50696920130000020093c6, 0xa46f57b26e52a53283366120130000020093c60040d57300166c307981206b00e6bd74400d72c4b43e872400a81855739d00c0f70017e90c987e81e05d0ef01e0a40130f403861a0216290e507603308102927401453b0983fe64e0b326a07e, 0xd0f700187e01364d3155e26c301b0ef0120d90a43c674472c0d57304b43e872481855739d7e90c981e2740143fe0b30de3a65b97500ea7128db23c03100000640f01e0000096bd03b86601201b00000900e0166bd6c387e01303b866339057, 0xa400e01601b3c60040d57306c307981206b6636bd74400d72c4b43e872400a81855739d00c0f70017e90c981e05d8800e569e6b201e88c03162162931a5f00f46db62332103302961244409803100000200900c01600e6bd0e569233d00400a, 0x6746300e00000626f03100000f87901e00000900200e01601301b00400d0f700100a8806632533c60d57306c307981206b4b43e872487e0a464d3150312aa03801a01f25c3160680e201e47326c3e92c32bb04a01a00000200987e01364d315, 0x200987e01a3100166c300e01301b0ef6bd3c674400d72c0040d57304b43e872400a81855739d00c0f70017e90c981e05d8801602aa03801e01f0310f43116946b15266770e831777d88c62377e67931a0a96213210146e53fe12c0de088, 0x81855739d0f70017e90c981e87e11005231161a0212dc26908b6b25e233d0138cb3903d07505953805b70270ea4050140002cc2c459301300000900d3c60040d57304b43e887e81e05d8120166c306b07901a00e11031101c0213fe02926c00e, 0x5953805b70270ea40501a00000901400e88087e1602aa03865349231631569001f32107661401600000e88087e3100141602aa01e01f0316b152631777d61477e3210a901400000200900c00e6c47003c674400d72c0040d57304b43e872400a, 0x260a470001087e81e05d63061231a2696e16230e801a3160e564d6468736953310d169887433d25c11f0130358cb35759501a00000200900a0f70012697003c674472c0d57304b43e872481855739d7e90c981e5e26b433d0138cb3903d0750, 0x64d6466b36e606233d25c07401b0172690130170000096c132a64e69501731e6e10170003c68128cb7503e70ff17a09d4470a801b00000200900400a00c00d0f70017e90c93c674472c0d57304b43e872481855739d0210f401688000e6c4014, 0x1e0242570170000081a101e00032a64e69501a3316e101c00031a31e6a701a00000200900400a00c00d0f70017e90c93c674472c0d57304b43e872481855739d0210f400e6140168806c40140260a470001087e81e05d81201a3216903160e5, 0x900200400a00c00d0f70017e90c93c674472c0d57304b43e872481855739d0210f400e6140168806c40140260a401087e81e05d8120176b23160e564d6466e606207401c0d164787401a11f6e16230050e887336046103569a07035949a, 0x6e101c33101e00000900200a0017e90c96d311f73001081e3c60d56ca3606c12697003418126e16230e846103507007a3593570de46305c5953fe3698cb2cc01c0686782bc04759001c00000913c4c50ac01c0000023277b257532933661201a, 0xf400e6148806c40260a401081e05d8126ca6d336001c31e31a0190116606306a60620740e833f46347b0a801c0006e16a631a02400000900233d6c47000773316a625c2c457751b0470b501f26a26453901f0004c55b627f01f0000020106ca, 0xf46148800260a481e05d66003016a0253380278746306a667d11f0e82534610350610730de4c53fe27f0250001c88736960270000090020d101487e01731564664d00400a00c00d0f70017e90c93c674472c0d57304b43e872481855739d021, 0x9f02700000200964d6c40260a40103c68123600056d931a3253386a669067d0670e52530de13c3fe0050000090023c60040d50d101c58200a00e6c400d0f70016c126901487e01731564664d00c7e90c974472c7304b43e872481855739d021, 0xc93c674472c0d57304b43e872481855739d88000e6c40100140a487e0173150240e864d0210f461401602681e05d8120d101c5820250680e200502746106211f0e56d469003213206e48700500046146311811f67d6d48742530320e547469b, 0x17e90c93c674472c0d57304b43e872481855739d0210f48800260a470034181e05d8126ca6d336001e31e31a0196780116302536e60621c807448301b17a1762bc01f6c100501301100025c26901301300000200900400a00c00d0f70017e9, 0xd72c0040d57304b43e872400a81855739d0f700187e81e05d81261401731564d64601a69833d01158232a6c10050138cb7503e70ff24c27517a1a246f00500000200900c01600e6c401061401a69833d01487e01731564664d00400a00d0f7, 0x7304b43e872400a81855739d0f781e3d07505595857122072008fb35b5650170000090023c600d0040d57304b43e887e00508107600e6c40100f700181e05d00a69889632764e7b226d4c027401100000200901601400c00e6c47000103c6744, 0x25c0178cb3a663e0132c40b361a6123fe36904c0e569031732164e6e501a35905c01b51b2bc67f33867601232701200000818d01b0000026e512c0f400173081e05d00a0460880284473bd1456ee1f71f68133db1ce01a0000023c674472c0d5, 0x5570c939d00e6c470001402601600503308101133d0120173a60b33fe04c0e56906b23170040000090023c600d0040d57304b43e887e00508181203307601688000e6c40140260a400c70074472c72400a81855739d0f70017e90c981e05d33d, 0x2104e600300000900201000475514c25e1624284020f787e2aa02e68b0056983273297b200c00000225e4288e675500b14c0f780933d35b2c20a100500000200988087e8123c674400c00473081e00a0d505d00d4b47240f772c3e80018187e9, 0x40215e0f715a01000303c0056f532702c87427e1ab1e700300000200c0100047018e375514c35f4033aa25e4288e63c01624028501d00f73b271c3a13a03da14900333c10b41e0e680987e6983276f57b202e2a46b408b6b557520110729611c, 0x402d00c00000378e00400000900475525e15a42814c0f716240215e00300c6f502e29769227e1ab10e1dc1e70030000090036c46c300425e75514c16242840215e0f715a02c0ef04e0206bd27e1ab1e700c00000200425e75514c162428, 0x7558e60073ca0f700b2de01884400b00000400900c00200300d6f500e29e2d67ef32c1c533a11010d0520546903136b22dc63168b12788c0106e17c80c73363297946986c879300532a3c67cd01550401100005178a00e0000040090021f000d, 0x69b5260520311600140000068820130000514d401200000b00c00288101100000400c00200300900d6f57ef00e11005285e29e10d1277c82d632c88c1c505469001033a3136e168b6b22dc6310116ce69369b32a3397cd6d75040153c6042809, 0x52f3c723800600000601a00600072201a01a00001d87701a00000c00d01100300200900b0146c407188f02066303930f6741271673c60427550070f704e01800000f65500f00000f65201700005142f01600000300b00201100900c01201377c, 0x1100300900b00200c00d0180146c407188f02066303930f67412716704e14c6eb8260078906d188c0160176363336316bd6920ec6b13246e525e81207405812f00f1020e206b6b810d8131ea8cb02316539586a3fc3fd0064975ca25426a090, 0x1100b00901874400672c3aa4030140710206bd11a15702208f81300600000c00d01100300200900b0146c407188f02066303930f67412716701825e81205812f6bd04e14c0060368f11e90080060000082198e08918ca56a497008000004, 0x900c88f32702066330f8906c432c02b62a66931101400000b00200c00901100300d6d10146c488c07102088f6bd66301630f0391028900176746920ec63600f6b13333246316e56b801825e81206b0e207400673081e0d516f16a07748a006, 0x88f2742d50d92b424b2e658c00600001100400b00600200c00d0030090140710ef6d30120100137c81c587869877c33a33630f03c5266d967f03131c1606c86e100e05200532a0c769068b6b23c67cd79450479301500500000300b00200d011, 0xd01100b00300200c0f700104273082a7454b43e875581272400a81e81336a1ce3db36339013002881a0e982f3bd1cf3fe0340060716d40ef6d35820120100322771c587869833a30f03c6d967f31c3606e101927d47a00600000200600b003, 0x16f8901026c407906b01616712731c6696316ac02b16a6790e22b848c48a6b106d18a48600e00000d01100b00300200c0090716d40ef6d30120100130321c587869877c33a30f03c5266d967f03131c1606e10520196906b218c13200a000009, 0xe20146bd63621933301063148a16a00100014314456a01000000b00200301100d00900c32788f01602066330f0178906c400f01031302b28566931100f0000030116790ec01000000300200b00c01100d00981200a32788f02066303969230f, 0x7408948a00400000400900114c04b00711a1578bd02282a10d0420eb02a8d839c8136153d003600800100000b00200c00900300d73081e0f700175582a04281274500603600a32702088f6c466301606b07930f10289001716f00e12f05800f, 0x1e900800600000200900d00301100100b6d43276c488f01602066330f0176363330396921026bd00f0046e53246b12b80ec6ac04b04e00400000c00301100200b00900d6d43276c407900f88f02066330f1020688900160176363336310e206b, 0x72dd0ec0423fc3fd6b182225432426c6b847307700600073014c0072dd8f10423fc11900600000900301100b00200c00d0016d432788f0206630396bd6c400473014c04b00775512704216712f0580068131191ea02f8cb00400000114c036, 0x500300300001100200900d00300100b6d432702088f00f6c46bd66306b30f1020e200400604e0d52653c604240215a1ab15e27e1e700300000900b00200301100c00d81d6d488f32702066330f00616f0396920160171026bd6c414c04b, 0x700415e00400000700400227e00900000a0090026bd00200000500200b32700200000500b02000a0000050116d400500000700840200700000300442800800000400616200700000614c00600000375500600000325e004000003812003, 0x900400100a0050080021e70010000030021ab00200000315a00500000600500b00104e001]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7 ++ c_0_8 ++ c_0_9 ++ c_0_10
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 666115 104096 autsM_0 autsA_0 autsB_0 specs_0 [] 12 12 4095 63 4261 99 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 104096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
