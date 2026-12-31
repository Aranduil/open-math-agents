import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (136, false), (141, true), (148, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x5e04b0003e04b01d7c72301d5e723, 0x6e14b0005e14b0003e14b0006e04b, 0x3e34b0007a24b0006e24b0005e24b, 0x3e44b0007a34b0006e34b0005e34b, 0x7006300051063000310630007a44b, 0x1c01728b1c05918b1002d18b1002718b, 0x1802d38b1805338b1802738b1c06928b, 0x2d47101806938b1805938b1803538b, 0x496710004167100051471000494710, 0x498710004187100035871000516710, 0x51a7100049a710003da71000518710, 0x4a07100051c7100049c7100041c710, 0x526710005e4710005a471000520710, 0x554810005148100049481000568710, 0x516810004d6810005d481000594810, 0x498810005d68100059681000556810, 0x5988100055881000518810004d8810, 0x51a810004da8100049a810005d8810, 0x49c810005da8100059a8100055a810, 0x59c8100055c8100051c810004dc810, 0x56081000520810004e0810005dc810, 0x5e4810005a4810005e0810005a0810, 0x5aa81000568810005e681000526810, 0x5549100051491000494910002d4910, 0x4d691000496910005d491000594910, 0x5d6910005969100055691000516910, 0x55891000518910004d891000498910, 0x49a910003da910005d891000598910, 0x59a9100055a9100051a910004da910, 0x51c910004dc9100049c910005da910, 0x49e910005dc9100059c9100055c910, 0x5e4910005a4910005e0910004a0910, 0x5aa91000568910005e691000526910, 0x596a1000556a1000516a1000496a10, 0x5a4a100051ea100049ea10005d6a10, 0x4a0b10005aaa1000568a10005e4a10, 0x5e0b10005a0b1000560b1000520b10, 0x5e6b1000526b10005e4b10005a4b10, 0x4dac100049ac10005aab1000568b10, 0x5dac100059ac100055ac100051ac10, 0x560c1000520c10004e0c10004a0c10, 0x5e4c10005a4c10005e0c10005a0c10, 0x5aac1000568c10005e6c1000526c10, 0x5e4d10005a4d10005ded100051ed10, 0x5aad1000568d10005e6d1000526d10, 0x5a0e1000520e10004e0e10004a0e10, 0x526e10005e4e10005a4e10005e0e10, 0x5a4f10005aae1000568e10005e6e10, 0x5e5010005a501000526f10005e4f10, 0x5ed21000569010005e701000527010, 0x554618004946180045461800569310, 0x45a618004586180045661800594618, 0x59c6180055c618004dc6180045c618, 0x460618005de6180045e618005dc618, 0x56661800526618005e4618005a4618, 0x5ec618005aa61800568618005e6618, 0x456818005548180051481800454818, 0x49c8180045c8180045a81800458818, 0x5dc8180055c8180051c818004dc818, 0x5a481800460818005de8180045e818, 0x5e68180056681800526818005e4818, 0x454918005ec818005aa81800568818, 0x594918005549180051491800494918, 0x45c9180045a9180045891800456918, 0x55c9180051c918004dc9180049c918, 0x4de9180045e918005dc9180059c918, 0x526918005e4918005a491800460918, 0x5aa91800568918005e691800566918, 0x516a1800496a1800456a18005ec918, 0x5dea180045ea1800596a1800556a18, 0x5eca18005aaa1800568a18005a4a18, 0x5ecb18005aab1800568b1800460b18, 0x566c1800526c1800460c180045ac18, 0x5ecc18005aac1800568c18005e6c18, 0x566d18005ded18004ded180045ed18, 0x4dee180045ee18005aad18005e6d18, 0x560e1800520e18004e0e1800460e18, 0x566e1800526e18005e4e18005a4e18, 0x526f18005aae1800568e18005e6e18, 0x454520003d452000569318005ed218, 0x456520005945200055452000494520, 0x49c5200045c5200045a52000458520, 0x59c5200055c5200051c520004dc520, 0x5a452000460520005de520005dc520, 0x5e65200056652000526520005e4520, 0x51472000494720005aa52000568520, 0x496720005d47200059472000554720, 0x5967200055672000516720004d6720, 0x518720004d872000498720005d6720, 0x49a720005d87200059872000558720, 0x59a7200055a7200051a720004da720, 0x49c7200041c720003dc720005da720, 0x59c7200055c7200051c720004dc720, 0x560720004e0720004a0720005dc720, 0x526720005e4720005a4720005e0720, 0x454920005aa72000568720005e6720, 0x594920005549200051492000494920, 0x45c9200045a9200045892000456920, 0x55c9200051c920004dc9200049c920, 0x4609200045e920005dc9200059c920, 0x5ec920005e692000566920005e4920, 0x556a2000516a2000496a2000456a20, 0x51ea200049ea200045ea2000596a20, 0x5eca20005aaa2000568a20005a4a20, 0x568b20005e6b20005e4b2000460b20, 0x5a4c2000460c200045ac20005ecb20, 0x5e6c2000566c2000526c20005e4c20, 0x45ed20005ecc20005aac2000568c20, 0x566d2000526d20005e4d20005a4d20, 0x5ecd20005aad2000568d20005e6d20, 0x4a0e2000460e200049ee200045ee20, 0x5e4e20005a4e2000520e20004e0e20, 0x568e20005e6e2000566e2000526e20, 0x45462800526f20005e4f20005ece20, 0x594628005546280051462800494628, 0x3dc6280045a6280045862800456628, 0x51c628004dc6280049c6280045c628, 0x45e628005dc6280059c6280055c628, 0x5e4628005a462800460628004de628, 0x568628005e66280056662800526628, 0x55482800454828005ec628005aa628, 0x45a828004588280045682800594828, 0x59c8280055c828004dc8280045c828, 0x5de828004de8280045e828005dc828, 0x526828005e4828005a482800460828, 0x5aa82800568828005e682800566828, 0x516a2800496a2800456a28005ec828, 0x49ea280045ea2800596a2800556a28, 0x568a28005a4a28005dea280051ea28, 0x45ac28005ecb2800460b28005aaa28, 0x45ed28005e6c2800566c2800460c28, 0x5aad2800566d28005e4d28005a4d28, 0x4dee280049ee280045ee28005ecd28, 0x520e28004e0e28004a0e2800460e28, 0x526e28005e4e28005a4e28005e0e28, 0x5e4f28005aae2800568e28005e6e28, 0x5147300049473000569328005ed228, 0x496730005d47300059473000554730, 0x5967300055673000516730004d6730, 0x518730004d873000498730005d6730, 0x49a730005d87300059873000558730, 0x59a7300055a7300051a730004da730, 0x4dc7300049c7300041c730005da730, 0x5dc7300059c7300055c7300051c730, 0x5a073000560730004e0730004a0730, 0x526730005e4730005a4730005e0730, 0x456a30005aa73000568730005e6730, 0x596a3000556a3000516a3000496a30, 0x59ea300055ea300049ea300045ea30, 0x5eca30005aaa3000568a30005a4a30, 0x5e4b30005a4b3000560b3000460b30, 0x5aab3000568b3000566b3000526b30, 0x5a0c3000460c300045ac30005ecb30, 0x5e6c3000566c3000526c30005e4c30, 0x45ed30005ecc30005aac3000568c30, 0x566d3000526d30005e4d30005a4d30, 0x5ecd30005aad3000568d30005e6d30, 0x5dee300059ee30004dee300045ee30, 0x5a4e30005e0e30004e0e3000460e30, 0x568e30005e6e3000526e30005e4e30, 0x526f30005e4f30005ece30005aae30, 0x5e7030005e5030005a5030005e6f30, 0x496a3800569330005ab03000569030, 0x5d6a3800596a3800556a3800516a38, 0x5e4a38005a4a380059ea380051ea38, 0x4e0b38004a0b38005aaa3800568a38, 0x5e4b38005a4b38005e0b3800520b38, 0x5aab3800568b38005e6b3800526b38, 0x55ac380051ac38004dac380049ac38, 0x4e0c38004a0c38005dac380059ac38, 0x5a4c38005a0c3800560c3800520c38, 0x568c38005e6c3800526c38005e4c38, 0x59ed380051ed380049ed38005aac38, 0x5e6d3800526d38005e4d38005a4d38, 0x4a0e380049ee38005aad3800568d38, 0x5e0e3800560e3800520e38004e0e38, 0x5e6e3800526e38005e4e38005a4e38, 0x526f38005e4f38005aae3800568e38, 0x5e703800527038005e5038005a5038, 0x516a4000456a4000569338005ed238, 0x49ea400045ea4000596a4000556a40, 0x568a40005e4a40005a4a400059ea40, 0x5e4b4000460b40005eca40005aaa40, 0x45ac40005ecb40005e6b4000526b40, 0x526c40005e4c40005a4c4000460c40, 0x5ecc4000568c40005e6c4000566c40, 0x5e6d4000566d40005e4d400045ed40, 0x45ee40005ecd40005aad4000568d40, 0x560e40004e0e40004a0e4000460e40, 0x5e4e40005a4e40005e0e40005a0e40, 0x5aae4000568e40005e6e4000526e40, 0x569040005ecf40005e6f4000526f40, 0x456a4800569340005ed240005ab040, 0x596a4800556a4800516a4800496a48, 0x5a4a480051ea480049ea480045ea48, 0x5a4b4800460b48005aaa4800568a48, 0x568b48005e6b4800526b48005e4b48, 0x5a4c4800460c480045ac48005ecb48, 0x5aac48005e6c4800566c48005e4c48, 0x566d48005e4d48005a4d480045ed48, 0x51ee480045ee48005ecd48005e6d48, 0x520e48004e0e48004a0e4800460e48, 0x566e4800526e48005e4e48005a4e48, 0x5e4f48005a4f4800568e48005e6e48, 0x568b50005e4b50005a4b50005e6f48, 0x5e4f50005a4f50005ecb50005aab50, 0x5ed250005ecf50005aaf5000568f50, 0x56705800527058005e5058005a5058, 0x5ed258005ab05800569058005e7058, 0x526d60005e4d60005a4d6000569358, 0x5aad6000568d60005e6d6000566d60, 0x527060005e5060005a5060005ecd60, 0x5ed060005ab060005e706000567060, 0x5e4f68005a4f6800569360005ed260, 0x5aaf6800568f68005e6f6800526f68, 0x5a4f7000569368005ed268005ecf68, 0x5e6f7000566f7000526f70005e4f70, 0x5a5070005ecf70005aaf7000568f70, 0x5e70700056707000527070005e5070, 0x5ed270005ed070005ab07000569070, 0x5ed28000569378005ed27800569370, 0xb1062010a9062010990620100569380, 0xb1462010a946201099462010b906201, 0xb1882010a988201099882010b946201, 0xaca22010a4a220109ca22010b988201, 0xbd622010bd222010b5222010b4e2201, 0xb5083010ac883010a48830109c88301, 0xb1ca3010a9ca301099ca3010bd08301, 0x9a0c4010920c4010a48a3010b9ca301, 0xba0c4010b20c4010aa0c4010a20c401, 0xa49040109c904010bd0c4010a48c401, 0xbd104010b5104010b4d04010ac90401, 0xb24e5010aa4e50109a4e5010bd50401, 0xac925010a49250109c925010ba4e501, 0x9a50601092506010bd125010b512501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac906010a49060109c90601, 0x9c926010bd506010bd106010b510601, 0xb5126010b4d26010ac926010a492601, 0xaa5070109a507010bd526010bd12601, 0xb5227010b4e27010ba507010b250701, 0xb4d28010a4928010bd627010bd22701, 0x728831106a88311062883110bd12801, 0x72c831106ac8311062c831108288311, 0x628a311083483110734831107308311, 0x62ca3110828a3110728a31106a8a311, 0x730a31107aca311072ca31106aca311, 0x7314311083ca3110834a3110734a311, 0x73543110bb143110b31431109b14311, 0x9b943110ab5431109b5431108354311, 0x9b96311073563110731631109c14311, 0x728c41106a8c4110628c4110abd8311, 0x72cc41106acc411062cc4110828c411, 0x83cc4110834c4110734c4110730c411, 0xb3144110ab1441109b1441107314411, 0xbb5441109b54411073544110bb14411, 0xbb944110b3944110ab9441109b94411, 0x7b16411073164110bc1441109c14411, 0x9b564110bb164110b31641109b16411, 0xb3964110ab9641109b964110ab56411, 0xabd84110bb984110b3984110ab98411, 0xbb9a4110b39a4110ab9a4110b3d8411, 0x9b14511073145110bc1a4110ac1a411, 0x73545110bb145110b3145110ab14511, 0xb3545110ab5451109b5451108354511, 0x9c145110bb9451109b945110bb54511, 0x9b1651107b16511073165110bc14511, 0x73565110bb165110b3165110ab16511, 0xab965110bb565110b35651109b56511, 0xbb985110b3985110b3d65110b396511, 0xb39a5110ab9a5110bbd85110b3d8511, 0x73146110b41e5110bc1a5110bb9a511, 0xbb146110b3146110ab1461109b14611, 0xab5461109b546110835461107354611, 0xb3946110ab9461109b946110bb54611, 0x73166110bc1461109c146110bb94611, 0x73566110b3166110ab1661107b16611, 0x9b966110b3566110ab5661109b56611, 0xab986110bbd66110b3d66110ab96611, 0xab9a6110abd86110bb986110b398611, 0xbc1a6110ac1a6110bb9a6110b39a611, 0x9b1441909314419073144190ac1e611, 0xbb144190b3144190ab144190a314419, 0x9b54419093544190835441907354419, 0xbc144190941441909b944190bb54419, 0xa3164190931641907b1641907316419, 0x9356419073564190b3164190ab16419, 0x93964190bb564190ab564190a356419, 0xab984190a398419093d64190ab96419, 0xb39a4190a39a4190939a4190b398419, 0x6a8e5190628e5190b41e4190a41a419, 0x62ce51909a8e5190828e5190728e519, 0x730e51907ace519072ce51906ace519, 0x73145190834e5190734e51907b0e519, 0x9354519083545190735451909314519, 0x931651907b165190731651909414519, 0xa35651909356519073565190a316519, 0x939a5190a3985190939851909396519, 0xa49c5190a41a5190941a5190a39a519, 0xbb147190ab1471909b1471907314719, 0xab5471909b547190835471907354719, 0xb3947190ab9471909b947190bb54719, 0x73167190b4147190ac1471909c14719, 0x9b56719073567190bb1671907b16719, 0xab9671909b967190b3567190ab56719, 0xb3987190ab9871909bd67190b396719, 0xb39a7190ab9a7190abd87190bb98719, 0x6a90621062906210bc1e7190bb9a719, 0x6ad0621062d06210829062107290621, 0x7b106210731062107ad0621072d0621, 0x83d06210a3906210835062107350621, 0x8354621073546210931462107314621, 0x931662107b166210731662109414621, 0xa41a6210ab56621073566210a316621, 0xab1482109b148210931482107314821, 0x9b54821093548210835482107354821, 0x73168210ac1482109c1482109b94821, 0xab168210a31682109b1682107b16821, 0x9356821073568210bb168210b316821, 0xab968210b3568210ab568210a356821, 0xb3988210ab988210b3d68210b396821, 0xb39a8210ab9a8210939a8210bd18821, 0xac9a8210a41a8210941a8210bb9a821, 0xbd5e8210b41e82109c1e8210b51c821, 0x82927290729272906a9272906292729, 0x7ad2729072d272906ad2729062d2729, 0x83d2729083527290735272907312729, 0x73547290bb1472909b1472907314729, 0x9b947290bb5472909b5472908354729, 0x9c147290bb947290b3947290ab94729, 0xab1672907b16729073167290bc14729, 0xab9672909b967290ab5672907356729, 0xabd87290b3987290ab987290b396729, 0x73149290b41a7290b39a7290ab9a729, 0xab149290a31492909b1492909314929, 0x8354929073549290bb149290b314929, 0x9c149290bb549290a35492909b54929, 0x7b16929073169290bc149290b414929, 0x73569290bb169290b3169290a316929, 0xb3569290ab569290a35692909b56929, 0xa398929093989290b3969290bb56929, 0xab9a9290a39a9290b3989290ab98929, 0x62928310bc1a9290a41a9290b39a929, 0x62d2831082928310729283106a92831, 0x731283107ad2831072d283106ad2831, 0x83d2831083528310735283107b12831, 0x8354831073548310931483107314831, 0xa39483109b948310939483109354831, 0x73168310bc1483109c1483109414831, 0x73568310a3168310931683107b16831, 0x93988310a3968310939683109356831, 0x9314931073149310939a8310a398831, 0x73549310bb149310ab1493109b14931, 0xab949310bb5493109b5493108354931, 0xbc149310b41493109c1493109414931, 0xa3169310931693107b1693107316931, 0xb3569310a356931073569310bb16931, 0x93989310b3969310ab9693109396931, 0xb39a9310bb989310b3989310ab98931, 0xa41e9310bc1a9310a41a9310941a931, 0x6a92839062928390bd209310b41e931, 0x6ad2839062d28390829283907292839, 0x73528390731283907ad2839072d2839, 0xab1483909b148390731483908352839, 0x8354839073548390bb148390b314839, 0xbb548390b3548390ab5483909b54839, 0xbb948390b3948390ab9483909b94839, 0xbc148390b4148390ac1483909c14839, 0x73568390ab1683907b1683907316839, 0xab9683909b968390b3568390ab56839, 0xbb988390b3988390ab988390b396839, 0xbb9a8390b39a8390ab9a8390abd8839, 0xab1493909b14939073149390bc1a839, 0x9b5493908354939073549390bb14939, 0xab9493909b949390bb549390ab54939, 0xac1493909c149390bb949390b394939, 0x73569390bb16939073169390bc14939, 0xb3969390ab9693909b969390b356939, 0xb3989390ab989390abd69390bb96939, 0xab9a9390b3d89390abd89390bb98939, 0x9c1e9390bc1a9390bb9a9390b39a939, 0x835494107354941073149410b41e939, 0xa3169410931694107b1694107316941, 0xa41a9410941a9410939a94107356941, 0x5a102000521020004a10200042102, 0x541020004c1020006a10200062102, 0x6d10200065102000649020005c102, 0x5a182000521820004a18200042182, 0x4b182000431820006a18200062182, 0x6b182000631820005b18200053182, 0x649820005c182000541820004c182, 0x6ba020005ba020004ba0200065182, 0x64a020005c202000542020004c202, 0x6bb020004bb020006da0200065202, 0x64b020005c302000543020004c302, 0x543820004c3820006db0200065302, 0x4210a0006db820006d38200064b82, 0x6a10a0006210a0005a10a0005210a, 0x5a90a0005290a0004a90a0004290a, 0x5410a0004c10a0006a90a0006290a, 0x6d10a0006510a0006490a0005c10a, 0x5a18a0005218a0004218a0006d90a, 0x5418a0004c18a0006a18a0006218a, 0x6d18a0006518a0006498a0005c18a, 0x5c20a0005420a0004c20a0006d98a, 0x6da0a0006d20a0006520a00064a0a, 0x64a8a0005c28a0005428a0004c28a, 0x542120006da8a0006d28a0006528a, 0x6da120006d212000652120005c212, 0x6529200064a920005c29200054292, 0x5c21a0005421a0006da920006d292, 0x5431a0006da1a0006d21a0006521a, 0x6db1a0006d31a0006531a0005c31a, 0x64ba20005c3a2000543a20004c3a2, 0x4bb2a0006dba20006d3a2000653a2, 0x4c32a0006bb2a00063b2a0005bb2a, 0x6532a00064b2a0005c32a0005432a, 0x543aa0004c3aa0006db2a0006d32a, 0x6d3aa000653aa00064baa0005c3aa, 0x5c3b2000543b20004c3b20006dbaa, 0x6dbb20006d3b2000653b200064bb2, 0x34000000240000000c00000004, 0x9b4000009a40000067c00000674, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xac400000abc00000ab400000a6c, 0x101400000ffc00000aec00000adc, 0x105c00001054000010440000102c, 0x10ac000010940000108400001074, 0x10e4000010d4000010bc000010b4, 0x11540000113c000011240000110c, 0x1184000011740000116c00001164, 0x11ac000011a4000011940000118c, 0x125c0000124c000012340000121c, 0x12840000127c0000127400001264, 0x13440000133c000013340000128c, 0x136c0000135c000013540000134c, 0x144c000014440000143c00001434, 0x146c000014640000145c00001454, 0x1494000014840000147c00001474, 0x156c0000155c0000154c00001544, 0xee0000015d0000158c0000157c, 0x4a50000046d000004460000031e, 0x4dd]
private def sub_c_0_0 : List Nat := [0x6eba3c00699dd9bb504208001a6b74699d3200374ee7d35a68006eac3d878006f3c67bd8006eac63bd4006eac5fbd0006eac5f8c59e6f30019e73d6f1de400378370dddbc400678ceadc378000ddd9d777800cef9d9b8eee, 0x6e5bdda963e67cd07296f86c1be77d6fb0018932ab36df400375624c480037560ec0581b0934adf2001b6369ca5be0006eac05bdc0068bd18dcb44000d11a1f43800d13a1db9e87001a4f4a375d340034768fd2000347e90, 0xcafae8006eac4f89c006e1c618c0006b9d75ae4006ecd77ae8006bad73ae4006ecd73ae4006eddd7aeb5d000ddbbaf5e67e001a434d374d24dd743e88cfb9f9b9efb6d8dab7e63a682cff2be7d000da9b63526a198f7e000, 0x6d2da9a0e576820037a6bbdf7bcf14627dfbbf9b66ffe03c08006f7e00d2380800dd583b80000dbd9337f800df7b6b6e6fe00184b03347dfa0036d6bcdf6003206dbd780036b6e1d7600323369c0dbe5a934f6d58fda0b3f, 0xdefc037ce556a58fb22b6769397328e8fc50001b235ae01a3c0036cdf984b03658c75909b1b4dcbf939ad628001bcf14627d1edd3496ba682cff7c6fdc0d8fda9341001bcf13e28d1edd3496bade9aef7df026a18d37be3f, 0xd50e0c00383dcfa9dc2000dd3ba353383001ba1c1383708325c1000d0fa21b9e7dd1b9f4003646c38873e800dd588710800dd585314000d21a69ba692cfbaf73f6b9de7bd37ae30decd075db32db0cf99a33fc50d0400628, 0xe0f49695d3fa5400695dcfa674f695000e1347e95d3ba5400699dcfa574e695001ba77469bd2a0034ce92d31a48006e7d1fa4b4be92001b9f47e96d24001c1e99d54e0c00383d1fa6754b83001b9f4ae8f000e1373b83, 0xd3e001c1057d3c001c10c8d3a001c303470e0037438270ce1c64386001ba5e269c001ba5e1e9b001a5f4c69a001ba1c2e98001a59c1032d2e001c1695d47a5800695d1ee1351695001a5749383d43a5400695dd1ba750695, 0xd4da9c006962f7a980069f703a8924bb1d46003746e9d2ce09c3388192e14193c4786e074fa496fc5f123ace6f3a802bbc1108f01d1bba0b6e8350bb41c0785c86a20007d47a37ad42000190570fef0750000dd2f15e32ce, 0x748f07556ba001a634be9bd3ba7b53e9f6edaa47a1f96fbaa8006e9d2ce0b74386066e2064b8559af101ab7e6ec925243b60b6f01db883108371d23bc71e78754800d3fa9f54381d4c5f5cdea7001a5923ea8001a7dc9ea3, 0xe17c30003820ffc2c00698e1400383709e1200384248e120034de97d31c2000706e0fc180069ad39c1c00704e0bc18006e978bc14006fce05c0f8200070c32781800dd0e2381000d2ce0819efc001a6b5d6f8001a6f4e387, 0xe2a00348341d22dd34a37edf1c278670ee21c4789bb550ca29dd714001c3789713000e182df12001c378505ce2200383bc0e2000383f07001c1f88707001c3787f10000e181af0f001c3785084e1c0038169dd31c340070a, 0xe2dc638d71be39c338ef11e20ecf8fa8a512ef144800e1bc7b8f80070c20f8f000d34f078e800e2baa38e000e2fa8b8d800e2bc678d000df8e07516a8757c6400717703c600069dd31c5c00715e105f78b000d3fa6f4be98, 0xd2c91b94000df9a7f4df24d3ae4dd9f26496e0393800d2c5eb9300070dba06485a711c94006e978dc900069659bc8c00696705c8791000066161e1721000a2b8a720000e0840714001c0b81a8a001a41a0e916e9a5349f14, 0xe55cb0006e9d2dcab95acde52f15e324ae5400374b82d2cf0de22ce068f19bf03348e5f5c0f2b001ba545f29786f112472a000e0b4b6e959a0c9233c578ce001a97f6ffca4006fcd3fa6f9269de4fca1c07262fee7793800, 0x6ee07c7a81f001ba374b86705a59c1e99192e2019bc5068f0c643c6496e00bd38a2feddd253bf102209d6f2177ae95e139373ae6cee3922a4e386e3b403e3d9be01f001a5752ea4000e0b4b695d49a5400386e53cb400386, 0x1ccf93734001a6f4fefce05c0f99800e62e0399000d3bc0b81f31000a2b97f30001bf34ff22e5ce4f97800d37c8f82f24e1fc0b4be9874af0b91725e4eefc0fbb4e5c001c30817680034c72ce51cb5debad700770bfea4, 0xd2ba95d438921e549c973b001c3f9c97f6fe92925bb5e7400374696705ba5c403378cf146438073e92cbf37fe720034de97d30ee5d6f2ee6dcdddff38001c8f4bf05e49a6387882e05cdc003860b3cd800720e61ccb9a735, 0xe781684073d001a7f4df05e49c3dbfbb72fe77dc037872238040000705a5819880e42f09d885a0b4001c1080104ee040000e47c179270fe05a5f4c725785c539b73a3eadec7b0f36f0df39317f3e4dfd253ad72bcef9e000, 0x76dd040073f77fd000069fdf9c0b81f3f001ce34fefce47c678169c2fbc0d6737ed75a612408475af038973e001a6f91f05e49c3f81738e58eaf91737744eff9ef38001c8f82f24e1fc0b4be98e4af0b8a73675af1f9624a, 0xa28608c1000e08608c1000a2348e8e6e8a20007466ffd1c00703e8c003a2745e8a0039997fe8a003a2744001c1392744001cffa1743001a6f91f05e49c3f81697d31c97a0bc2e5892b9bf1476ee89d5f3ce8400392f36, 0xe81d0f99745e8ea2349e946eb8a348e27d1dae73f6bdd0fa233e67f182d69aca856e58619c67dc959b9b6b62cdfbdf10b49e90da31b624df4cd52d749e94968007318b5d280028ae93d240069d131a63a4800c09841a4f48, 0xea200399f4fea00034be98e47a7f9c3b477fc95d1724e5092dd5f4ee79d3c00723e0bc9387f02d2fa63968800b5d380028ae45d340028ae97d30003820b1d2c0028ae4fd280068f7080640c800e0dd1125288001cd79f3b4, 0x603ae73f6bdd0fa233e67f6b4d670c338cfb92b3736d6c59bf10aeb6d1747a9f54486003a2754ea800399abaea800308e4966dd4c00704ba37440074448690c00744e0dd4ba9000e67ceba9000e95d33a6ba1e41d17a8732, 0x5142a92d000d21cd52d243e7d745da287e81d0d21800e66dd6e880070cdd5ba800705a5b74ee859a0c9e2bc670a0d42d3886ea0039af3ee65d17a3a88769d039b395e69cc12d3bb033d47a9725d27a5121b75c51a4713e8e, 0xcffa1db9694d278a33e35ad10d670c338cfb9b9b6b62def9bda4e366878f73237351290c60a5a50fd4347264ba3c822ff55508a1792bbde80ed121800e08f0baa800e8d17e2f800e89a3b47000e6692f47000e67ca143800, 0xc49d5964a87ea1c83aaf4de4bd29d97586016f580000e7f6f6de800dd56f6de800e67d5fac000e47c9382ad95b1cebab800e89d5bab000e66a5bab000e66a2564800d2cb2544800dc3b5d32000d20d0748b74c4fae73f6bd, 0x1b8e39c49df1b4e47ad800d37a5f91f24e0bc3dbfa4b701c99bbf02d30169c98dce97c89c73a1e6fcf1dff5a001d19bbf59000d0714690d22dd34a693c4fae73f6bdcff9f1ad687d10d670c338cfb9b9b6b62defd2310b68, 0x74407dda75e001a6f4be98e47c98ca75d785c97af000d37c8f82f24e1fc09dfb9be6fc8bae800d37c8f82f24e1fa5f4c37f6ee92dc0726eb5d6dca725e6ce879d0f31ece25be6a41b4885c8f5c001a6f4bf23e4892dc0726, 0x700eef930dd3bdcedc48da27aeadbe1f2ec20039d17e2fee55c03784943d8703b7ec00034df23e0bc9387f02d2fa61c0378e503802d393723c88eff37745d7c0069be47c179270fe05a5f4c194ebce95e17222a9c9793bab, 0x688a0d2e45a8b40039ff63ec8001dff42eb9d7bb13bbeb7d8c0069be47c179270febe5fdbbb7fe05a5f4c05a7263739138ee6fc50ca1dfec2e47b1000e05bf382f24d3fa6f4ee9877fcdb9d725745d81bfa4a496eb5cabb6, 0x6b5a1f0c338cfb92b44359cdcd8b10b68df5d277be94d26db737b49cc896860e36685b61323726878f5b9b00e65cd7a2f34e7dd67a3bb4ec9d039b74372b168e3f65ecc6bd80000e8d053b3000e7fd6bb2800e6316a2d000, 0xc519f1ad687d10d670c338cfb9b9b6b62def9bda4e36685b61326216d1893327486e6b2460a5aeacc0396288ba3d1d427458bfcc934750e87c83a074d77dd28c975873d6f580b00001a41a0e916e989f5ce7ed7b9ff1467c, 0x6d18934a6936dbbdfa4300df4c0737b49c6cd0b6c264487cb384b7e89dc592b71ae37c31d9f1de23d60006ea89d1380070ae1a23f7d000e1bc285a45a001c2861b01000e08618c3001a41a0e916e9a5349e27d739fb5ee7f, 0xc42da312694d26db77bf48601be980a43e19d9f8eef8e23c5b88718e3fda38e3bc89cecd2bf69001c5784249ed000385766ece0034b382d41d9800341c4fae73f6bdcf9a1f44690d22dd33fe286b4d670c338cfb9b9b1621, 0xcdcdb5b16f7cded2732372c6cd0f1eb55d8792b10b68ea7b11803018b5d63b4f3ee35c7f8b7106fdc4789f6876bda939a6d774c00007178c9da80075868389f5ce7ed7b9f343e88d21a45ba67fc50d69ace186719f737362, 0xc42da3a9c5a603bdda4e36684c0326243e7dc6b8ff16e20dfb88f13ed0ed7b52734daeeb60800e11c5557ebf001c5563ac7001a5963ac700090da0e27d739fb5ee87d21a45ba67fc519f1ad618671aff60e94d27a21ace7d, 0xc6cd0f1eb55684c0320373d83c33b3f1ddf1b0f88ec472abf5725cdd8200383dcdb9a003836c4d880038417cd880038bf08d4fb0c00341c4fae73f6bdcf9a1f486916e99ff1435ac30ce33ee94d27a21ace6e6db9bf25362, 0xd83cb384b7e89dc5b8c71ae37d612c70c726eef8ef11e20061d0ae85fd73521800d1ee100c018001c238bea3eb0001a0e27d739fb5ee7cd0fa23486916e99ff1435a6b38619c67dcdcd8b7be94d26db737b49cc9afd63b72, 0xd36ed054f4f77ee039b7262fedfdbba4aec6e54e39aa82871c003861522a400243d20d0748b74c4fae73f6bdcffa1db9694d278a33e35ad10d670c338cfb9b9b6b62def9bda4e366878f710b68c49993a4373602b1f5fefa, 0x90da0e27d739fb5ee87d119f3486916e9a5349e7fc50d69ace186719f73736d6c5bdf37b49cc8dcb1b343c7ad55a1300c80304e3f3550f7474725a6e69994245f602001451c738e001ab373e7dbf34ef05e49a7f4c70f, 0x48682580000d33bb104a09001a41a0e28d2389dba6b9d27a533f6bdd0fa233e67f6e4dcdad359c30ce33ee6e6dad8b37ef76938db323426878f5aab00c8090c60a5a38fcd790287d1dd56e8f25e80ed180bbd50a9a22fa43, 0xdcfa4868e7c001a67491d1c4e0034cb83dd879cf3800d1fa6776145b9a001a0c5f8be001ba14482917c00383dd9a67479e728b34e0a000d1fa67759442880034ce92dd6735ba000d32e0f759e66820034ce92dd873980800, 0x709b9c7f0cf19c3f6b00ce000c062fa08cffa435eca2d82000f3b01d23a4f4a560d7a00373b83dd63934a000dcfa4b758ced2600373b84dd63f748800dcee13768ffd20001c26ecddac5b3f8004869e53c800d249e53c800, 0x496eebb6800e7fdafb6000debbd34df23d2fc1792698e1fda781727e44b5b9bf3a77fcdbb5800de78cf7a6d5deab616cf3aed200180c5f410338724a2eb000373eecdda48472000dd9badc1ee71ca390670ce001bb3496eb, 0xde1dd00068f708623b9800e67dc7b9000d2ca4fb8800de78cb7b6f5de9dbf90181e61dc00073fedddbc0069be47c179270fd2fa63b737f49492dc0184778ed0c13bf72bcdbb7000e47c934b97f306e03b6f6e001c8f92728, 0xd3cf04423c0e24e55d6ea96ece8f537661e67d750f766fa7cfbb800d2ba95d338b218555c9776001ba1c16e9d2ce18193c3788b3b4f8c8711dd7952477025ecc605b75ae54c598c000f01ce98c318001d5b93313dd40067a, 0xef6ed1caf40606c0c00384d1e620c5e76cf4dc3bd800e67debbd000704e1b4b032eebca923380778637bd000d35de3bc800d37a71c3e98d3fbf0c66a2eefa78beb9e782637bc000e05c0f4c697d39a6f5169f2fadf9242ce, 0x3139df3b000709a3cc4189ced9d5b89890019eb3db71ee8003b9ef0ceb9e3ba67bef2c0fa6f20ef5cfbbe74065ddef9b77d72aeb944303001ccf9e77d001cfdd177c001ccf9bf7a001dcf3c6f0cf79d7ba779e95dd7bd72c, 0x788f0d673c1108f002d988cf5dd33c18d73e5f0c5b7e772920c68005159dbbc800df9c179270fd3ba634ff74ceccb4c73bfe4bcd9d017e6fe929d698bef79e73b000df9a7f4de9dd31c89e172577e629cdf26701ca1d5f75, 0x3160d0006e8d2ce0b74b85064321e1bc4702b39e32496fcee0c528b001a3dc26e8d2ce0b74b86192e2019bc5069dd79088277e165e30580b4621b818ecf2e80bf18b6feee545834001a3dc2696dd2e19c16e870a321c4032, 0xe47a7387834e59aa1c097d31dae9de884316f01caf1231a00374382d2ce17ba834d400d00068f709ba1c1775310e142b98d6e19e01a28b3800d00068f709ba1c1696dd2623ba3700699e5c2a8b06470de1bc46fc921dcb99, 0x3f2789cf3be325dfc007316f1df800706e885fbbc800e08e9790800e8cc9592800281bcf19b776f650992800d1fa64a014000090d81b03000e1192b03001dcd81f74dddde778a8bcf2a2c0070831aa2c0069fdf9c0b81e98, 0xf0c00104300d83500a0ea4284c062fd4c517734f3ebdab9288727838ebe10cc196ac153e52a5025d926a8329f0a00121adbf08001c1eeb5b6b6c00690f05e0c00780f0359fc1000dcee0f768e6f0200373e92dda343c0000, 0x150001c16960500a0003820d21a400301829e200020860189f3e6c160317ea6303a80507521425169e6e69e7f01e07c1d85f08bc6b0cf4d26940cc196a9f29497649aa0ca7c3800486bc578800706bc578800dcee13760fe, 0x73c3d4c9785f0de1e51693d29e20cc196a9f5dbc4bd10ee1db806f9ca86d1af85190fe2bc5c87001c1ba22c5f160039fdb9f14003755b9b72001450510a2001c10760ec00145789f120038a6fc0d20a0545d5f12001c10a8, 0x5c0b8003860f01e00028a0f61ec003860d61ac0073febde14007316f953c00770410c0313e7cd82c062fd4c60750192a8bdebbd3b976cdedbcd3cdcd3cfcd790287d1dc87aaf4de61d1f92f4ae69de7a077eefe5087b752, 0xf01e0472783b0b6923af8433265eb0d50db093c9778cc9a4b80073356be300069656aad4003b4e81c9545ef5de9dcb5df6cde78cae6e93d2833b5ef8832fb637d86b7a21ec3c6f9ca6134175bcf0e003825bcb78001c1696, 0x5e2a2efbf8f001a3dc26eb30be380024390fe3400384dd6c3e43800debbd3b96bbee1db379e32ded89f3e6c14f2c062fb00b9a822a628b60750192c87e7dd41da732e81d179a143e6dd1f9854fea4a207b395ea3e17c3ca2, 0x4104b8c0794a814fd8192e001e47ca794000503c9793f28001809e7b9b33fc9800d33a48e4792001a65c19e3f2200347b8430060000627cf9b07b677025de4097000d22c062fdcd411e3e51790001e37c7691f02392fc475, 0xe8dcc7cd79a001c0b7e69fd37c93cc97f700de066f9a000dfdbb8ccf3200313e7cd82c062fdcd411e53caf96f2f5324d28b1c919bcc000dcee107c797000e1375b04f2c00313e7cd82c0104540a7ec0fca800c4f9f360b00, 0x1dfe78006e77063bc77800675a2f45373f3a0007278ed224a4dcc76f38003479b937200373eed2524a4006f4dabbcf1988ee05bf34f85f0bdce3cd8007041782f00070c17c2f80070c238470004866ecdd800d1e6ecdd800, 0xd77b55996d8c7acd158e3cf44003cdef5de9dca46bd6f41e84006f4d77bcf1902e05e0479af3e60db6329fa0001a3ba397347e0b808011f3e0440028a17be7c0073347e8fc007442e65cc0070605e0bc0038605e0bc00243, 0xf4de9c00744e0de9bd3000e67e9bd3000de9bd779e33f45e776afa46698f15264df4aa87d3000c698e744339d1ad61b0e12f4a0037a6bbdf6ac151e4c542ad720e4ff47e90006f5de78cd9afa3001a5950aa1001a1d9bf9d, 0x1840039fb8ef5c002e8f2c50feb3d5f32e6bde8ee745e69cfbbe740777d679b78572bd44799f5e77eb40073fe5deb000743e80ed3bd3bdf5600383172f540038323df5200121ae1f50001c1eec5c2b84006f5de9dca56d1a, 0x90def9221b11d9fc1a1f6400347eeb342684006e7d243606c000dcfbb09112200028850e29f6200375629c52001c10a11420014503ff6000145098f5e0014509612c001c109612c00180c5f410f6dec92a7b6001c30c2, 0xb9a820f3b0150a77e6c7aeef8ed3bd73eeabcd4f868e3c4f7c950ed7bda1c6c372f671961fb4368600398c3f87e003a34658ca003d964ff66001a3357c7bec8006e77063b476800486826e6bdff64475ef800dcfbac8e91d, 0x4b2001c10630c6001c309712e003830257b6001c302504a003d69dfef81ab5eb013cf73542cd8ef5d54f83b4e7dcd7d70c26e696854e35c88d8b80359138f6c4b7aff619037de4cd77ec5a18064c358271f8e68600121a09, 0x128001450c4188001c10c4188001c3091122001da73ee6ba3ba3f79ef5cc1809e7b9b360613738bec01043df7f1194769082784a8bc68771b2468e151565a9251908001a59592b2001d10bc17800090d2cc3f001a4b75a59, 0x50b363bd7553e0ed39f7ae1badcd2d78ef1a18e71c3f21028848e15ce63104a629c71ac895687cb64f19a178decf7e32894001baf55eac8ca00376eecd5af7c006eddd9ab8bc000d5fac35893c000d85b265225400145094, 0x6863b84a000e096c9a18005147c142800df9a7f4def5de9dc7798a80512c0f8000e01bdfd4faaf56e544a7362102500028a18842000696705ba0198c8d3ee95c2bbf1043100035a6b2d0ded897f5a77fbe06ad7ac04f3dcd, 0x7b42537ce06c2496895b5af678a3d6a767f014bda7b5f4c2500073fb5fed4006eab5f6bc0073fb6bed0006eab6b6d400704723ecc00691f1d7363b6f5de9a1d9be8adede7746e88ee5db379b616c9bdc54a5a12998014285, 0xd5daaf566ad0260035781402800180208f1ba404a796a80503c9791f26250005cd3cfe37c70121289e67af83f08250006911c9e3ae6c7660317c091bbf1a9e7c1fa8cf989f43ef6debe77468c1de8cdf45772ed9bcfc0be0, 0xd2ce0b74b85064f0f4f8c86edaa49c9ed6fa7c400384dd7bb747eecd25b9cc28fd3b469a3ace219e7680068f709baf76e92dce6147ec7b9cc340ed000d33a48ed14f001a3f4c94f2560034cb833e2050006eddd9bac0a013, 0xdd66166a9da3e3ab000696705ba1c31f1192e2019e9fd56e39d1139104e45e11ed3e2001c36e8d2ce0864b88067a7cf521d77ee94416ab001ba1c16e9d2ce14190c8787a7cf897d6f2e075113948e925d8b7a3d47c4006e8, 0x705ba756b85064f0f4f8c86f4dd90e97d6fae046aeae001ba1c169670c325c4033d3fab5c721d3a6e45d285a1aa20b953bfe4a165db6ad001ba34b38270c325c4033d3e4e4693910b475d0ef2a744204413bdd5a00347b84, 0xdce6147ec7b1a039a6d6ae000e1375eecd1fa4b76b83dce6147eeacd5bab8d347b1a039a6a6ac001a3dc26ebd25bb1c1ee730a3f63a8cf1cb34f57000dd2e0b4b6e8d5ae14190c8787a7f571391a4de5bf17dd5a00374696, 0x492ec68700070dba34b382dd2e2064b85064f0f4fb7e4929d9c0d0e2dadb30c50e000e0f76ae9f72003496ed4d9ee0006e7707bb072fb7001b9f496ec19fed80068fdda6c0d8000d1fbb3769a6d5e00347b84dd7a4b76b83, 0x2fae81c0ea20b691dd5bc07661fc41a574acef287000d1ee1375ee7dd9bb774e9630a3f4d3475242be86237da1d44a48a93446a31e1e9fd465edc9af81e32014980070dba1c16e9d2ce2064b85064f0f4fd0e2fae0751247, 0x4f06516cd100b200374382d2ca4ceba1d3daec287033191a7dc2ba2104a4c006ead2ce0b746f3c638bd49d0e0663206269f74ae14f5082744a4c006eadd1ba74b38270dbcf19e2fdab8c5c40c970a0c9e1bc4d3eb3b5497c, 0xdd1ba5c36960663202c3c578da7dc2835787c94623bf3ae204413bde54929c9bb32f4b616cf390b000375382dd1ba74b386de78cf18d0e066321e2bc6d3ef09c2bc3104e89df9d30b216b95246e52e55db380776ed52997e, 0x7781fc00386dd0e0b74e96dd4e2064b85064f0f4fef310291d249d76fcdf6a197dd463d17637ac2885cbd000dd5ba34b382dd2e19c40c970a0c9e1bc459da7f79e33c62e04beb7e490ef441bc077c16c2e25776a20400382, 0x710325c2832787a7f6a87f70264cbdb7621cdf50ce182db44a48a23518e4cf9aead4b28c3f800dd1ba74b382dd4e19c40c970a0c9e1bc459da7d23a493aedf9be97d21da89bd3ab42e1ff0a3c12d2172893c076689041a57, 0xfea31c0ea2d50925d5f0b782eec2e25776616000698d2fa6f4fe9cdabb5bc7691d4c5f5bf1d3326919512aea2524511a4751b3936d6db5180034b28c48e0034b2234460037553a48c00375541326001c36e8705ba74b695, 0xac8a4c00383dd9bb57028c0016142cce2afe1fcbd000d1ee13761860fe003496ecdda9882c800a7fbcf19ef4dabbd6a078ed2276b576af3611d7db7b7f0c39271fb8b0b59fdca93bec1642c702e07a634be9bd3eb12d597a, 0xca194006ea8450880069656cad800702e07a634be9bd38b3b4fef3c67bd36aef5d50925bf17dd44eaf85bc10b8f01d9f1e4ae959de51000139ab3eaf360a33dca939b91d86b4e4001b9f490d61ac003496ec709b9c678fe, 0x3e6ee5e0f1e328f01d1b9e1e7dda9d000e05c0f4c697d39a6f4fd107025f5bf248d4dbd36aef3c6623b6b78ed2288e8916d570ada734220b3e027107fac9447dbaa604cf8dec0cb8f9b603283c75a32c003860780f000386, 0xde9b5796728e5a8d1d6b8046eb639317fa19430006964688d00050e19632c00702e07a634be9bd3f4ff569f1d59bce883812fadd89cb7d4328770c0cb1034e865800e07a634be9cd37a7cbeb7e490ddb532ce726e67b369e, 0xdb00202c000de9b577e705de78cf92295f1da774c0bd7e9a7d0eba276820a86722a180034c703e05bf39269fa19a6e86000f1da442cce20ffabeb2511519edefbd0c726eacb1063c6886f524a0a180034b1622c400379e33, 0x42e877928ccbed8a1c8bb6f0c1fd758da9171df26aa11960029fef3c67bd36aed6deb503c7691d58160f8ead2f53902cce20ff591465f7197bf34ef05e49a7f4c69b17afd14ad12a18311d2f36077c503473a5acb49e3865, 0xb4e4dd5bb2e4dc512524e700de1d2bc26fe3352821943a7b4bf17ac317d86daeff0c1fe3c64f916a8c65800dd523cbd000519c0f816fcd3fa6f6af05e48a574ef8ed23cb39472d49aeb5cab8049eed0bf726744efdbb9ea, 0xa7fbcf19ef4dabb5b7ad40f1da4781f02df9c179269f52ba6e89727ed37e2afa8cf0232f9b0c477e8644161878412cf6bd9bec1903fcf40780ff6c007010cd465800519c0f81727df9a7f4ded5e0bc914ae9df1da479d0cb, 0x7038a35317d6d885dbb61889f0887a16d6fbabb56d7ff0c1fe6ba8ca154190d8b5d491023e02645124272000d2c8a1140007042d45a80070dcae4780070423046000d3eb137a55fa1d441c0ea62fae4dcda235f5694bd000, 0xad063e72000d1ee10c798f0001674c697d37a7c4669df1da4672393757a9b85b79748f047b8f43f2de9bb217c505a7576adaffe183fcd79baa30cecfb5a51e97404483f390007800b3a634be9bd3fa77c769191faa11a235, 0xd31a5f4de9fd39bd37a88cd3bbcea0691a20e075317d726dd9cdf2c49a3d1bea1943b8615c2b6c51088c9e4bc8c0b10de4cd4928d8933ff016792680070c0b016000d31a774be9bd4ebeb4fac4a7f502c2fb89c96b3dccdc, 0xb3e01d0379703c4b54249780ecdd0b937562100c3a4776c48701e16d885dc7e186f44f93a239272e32666ae33a75b57cdd0b00037558a6240002c0cbd31a774be9b2f5a7e9fef3debbd27251049ae06896a6446e4d26800, 0x6fc921673c1108f03893b572aeb754b76747a9962766f1da446e1de3c3dd9c81f36fa3d0889391e2e7aa1eae9006c0dc3705f1372e7fb91960002c53fde7bd77a540197a634be9dd37a738169f59cb1126d0ed53614be17d, 0xb000379ef4e05a8b81e98d2fa7b4dbc1d3e5f5bf249eeee78ca0cb10232c00702e07a634be9e7822134de9fd445f5bf249eeee78ca3bed23617c07b8b18db314235a2524465a4719600381703d31a7b4be9cd37a8b4f97d, 0x5ad7e1467b9bede1926cdcad063e400001ac7624fa4d001a67491d83b00029fef5de9503c76910b032f7e69de45c179269fd3020b4d8bd744efcf5217e6d8a39d2d6bf0a33dc847bede183fc75d5b35c2cbf63613723b0d6, 0xc3c04bba058a7fbcf7aef4d23203816a2eefc0ce194dd30df9bb37dd2fa786e939d37a71e0b9ed3eb38421c5328b133c881b18efaa1b71b0adb06e780c50ae1384cb9000037e69de45c179269fd3020b4dba277e7ab9b73a, 0x293e01bcb7a1e84e5d09c20319ddddb703c4382a1a7447333286000e05c0f4c697d39a6dc0bbd386921bf506001c0b81e98d2fa6f4e2ced4fa7f85884756f01d1f2cd51c49db381d42535bece400004e43d400288249594f, 0x589a9f4e6f3d50926883936fd6175317c293e01bcb7a21c3d09cbbb624e807036c1e4e330c14c4e88e66653a001c0b81e98d2fa6f4e2cec3ddd2723c10b8f038f3a4d3eb1353ef3027500a7d06d5092688393756dfac2ea6, 0xa7e1624050cdf9a7793f05e49a7f4c69bed37e1467b9a74937c35f6d56e88413a57847b42c0009b95a0c7d3a00187bba013a8053f81703d31a5f4de9fd4f4329d381386535bb6a96fa3d286000e05c0f4c6979c8e934de9f, 0x20d28b571ead5f35d29000e0bc934fe9bd31cdb9d725e1e35b6aed6f1da45cc3a02fcdfdbbba149492c798f63eaeb5c037ce4dcecf9221756e45290da20dab9e81b00cb20b6c08200187bba01202721ea014f2568240a691, 0xe1fc5196ba277fc979b73a10494b9624a0b4dfcbfb78900419c89df76e7d47b37b104000727b7f6da46516ae3d474f57cd79000034c69f65aeff9b725745a6f82f24e1e393dbfb6d22ed9ca97e6fe92dc01947769fcefb91, 0x4a928b573d06fe7b75796b2d019031cd7c9a9d99ae5c1040034b1682d000387f743beef5253be6599ddb86794fd209fb4e60560b1276d8c9943000382d2c0ac158006ffabcb5bf58c009a41000d3ba605eefcd3fa6f82f24, 0x6fa7d9231935442080069102721ea020902493472786f6fed8a7fb8b0a16379e33c3ddd37a6d5dadbd495814f1dbf34ef05e49a7f4c70f52ba6c5ed12a239d84172274af0b93f2577eed00f85a756e4e8672671ce008124b, 0x51bb6b5e2ae690d5b266476e39dee53700b9c4ae7bb54db430006997067b8f70000b187bba012de804e43d4029e4ad04814d23ee126d85f0c20b8150ea21c0dc0881d30cb4c7697197a6f4fea7d4c5f5c9b764463d289511, 0x6f2e0524d10776788705434729d2894cc2ae355f850c001a58ab957001c0b81e98d2fa6f4fea8a18e05be97d6edaa47a50c001dd381703d31a5f4de9f589a7167780dabb5b9648fd50e04beea95f47d92319346b44a48a47, 0x3f2061d0d41001c0b81e98d2fa6f4fef4dabbcf1988eacfe0353381a208e689491b5a55df8bf0046355e8541001cb3543bda1c00381703d31a5f4dea7c3ddd34fac4de9b5779e3311dbb9b8780a18eadc9f0b6541db533a4, 0x1c0b81e98d2fa6f4fe1eee9bb9b867902404e43d400284aca7882a747b904e911db27fc37b7f7359c2c78e19743195b2da1ce4ea0bab19600381703d31a5f4de9fd4ce0524b7e6f3a71676f3e161d9d23c10b8f02a0d43, 0xd8a2080001390f500a792b029bd37ae1e025dd02c082a75ee6fc0cbdf9a7782f24d3fa634df69e4fc896b32de74eff9b05800187bba6ee6e19e42c702e07a634be9bd39a7d670cb069cb35438131d41b8f18b780e57890cb, 0x77fcdb92e9be49c144005ae59ca1cab807765f8ca3a11000034c32dd3eeff9b725745c9382f8ed222012539576c5f8efba1722948836ae8ebabc400007042ec5d800ddbb2364d06001bb375ec75ac003766ebd8c32c006ed, 0x77fc979b73a1007d5bd8f61e6de1be7262fedfd253ad72aedb9da213e4e45d59064fbab9e81dad5e1a286475abfedbdbf8690094aa0bf5b033e855080001baac0d81000e0f75acfa82003496eb4994300069dd30cb77e69f, 0x46b4d85a09fc2192302b354a4002a0df8abebae866487e80f64000093d288723a7001cb381703d31a5f4df1e108eb5d23c177876f4f3a674fa9cfa252001bbbba32a65a04e43f8ed23bf34ee76177c179269fd31c3f4dba2, 0xd45ddf4f17d790e78ca080001c0b81e98d2fa6f4e2ce587a7d9532d6e2dc3c7691e5923f54381d4c5f4c7376d52949e03a30b9c49e0bb575ae54ca07873cbe87a0f33eadf7bb1933b686dd38d29014066a867a190c2c2c2a, 0x1c0f4c697d37a716769fd3af0785884780e8f89252eee7d5d5b7a74dcb35421b76cdf47a3c8001a5de0e9bd3fa7753ea22fa651cf252001dd377370cf216009c87a8053c95a09028cb595080e05c0f4c697d37a7d293ab, 0x57841ec92c9d00034be9cd365f34fb70c28ae15b969ce73a1b4f80ce0f6415ce8001a5ed65f1f02129ece140004fb81e98d2fa734d97cf1da4433636c90d25af92c36891b0ac7d0d821a0e58a001baa0e41c000e1843086, 0xbe38c4006e7d2432b17800e07a634be9bd38b382e3c0109a7f4eba4d545f5c0a49777a7b543b33c2e3dbc8e07265f353ac3a7edc5b8540d223d09f3a1740e317c9507248710c193b15852742b856f9cf0ab6c6d2c4b38256, 0x14fdb8540f1da4781e98d2fa774de9cd3eb0d673c80b9a79e06a7108e935517d6f2e0754249756e4c85ce86f47a90b949c50c4a8662fd59506fc5a5519e0513df6f0c1fe3ace91aa55e6be290b2da50b4e6c31270b4b5e]
private def sub_c_0_1 : List Nat := [0x42f8a05db70ec2525dda7f1ba77b9da16c53b2b51d1256b84724d9c4e184324335d460036af02df9c9382a95042562016a3001a59c10210420038169dd31cdb92efcd3fa6f927056eedecbf17f3eae55c0378494381dbe95, 0xe75a57b037f49492dd6b9576ce03936a3328445d0b7c3ea3cf9da163e58a5d5eca4fa88e892b50568d230a23001dc51182189888c00702df9a7f4de9de49c174c3bfe4bcda9fba243ae474af606fe92dc0726494ed9cabad, 0xc598c4006eac598b0003860440880069bd3fbf36502b76d7754a02184b13000696528a500069bd38e1f4c69fdf8cf04642576c0029fb716e020865ad6a0d50318f02df9a745df14e0bc934fe98d36e89dfa1d42fc979b391, 0x292e07516a8d4eeacf570b782171e0192743132f8e140cd8db245006980fb1b9ea001a6f4fefce05a7167387d30f042e3c0e3d8a1b82b856f50a266296d386318dddb4ab6a26000d37a7d24e9c70fa6011227abf1396d0c3, 0x29e4ad048141014fd11f37d37a734fb8759dbf34c7023d4de8873796fba98bea1b6fc9235d70b108651e03a30b9c492939f75a3cfbb080001cdf4de9fdf9c0b4e387d30b3961d3f6e2dc2a078ed228750ba1c6fa439bb17d, 0x5ad4190be2ac26ad815d9f46a8d21158904423b17cb742e003652b6a86b5d4a5a542e0034fe28c53b28f52b8a86b5d4a5a53d40037e512b58a50108465d5094f500070411823000ee9bb9b86790b020865ad6a0c04e43d40, 0x747c2d61b7110432d6b506a81a98beb7e6edaa52424976ae55d6bbe656430ef0dc3c34ffbb390436859be8f42724f753b8b5f0554f536c6d485e895acbe1e0424c917b208012c22948d7c86000d3e9277e70259ce1c410cb, 0xc0088d11800f02a334de9fdf9c0b4e78ed238541128d84106e3e89ed5f40d1180070c2cc598008410c010217001a65c181c0380034de9c70fa634fefce16431c0ea2d50eac86000d37a7f7e702d38b39c3e98108f038905c, 0x1bab0ccb7001a6f4e387d31a7f7e7020b8e596738f72a37924e9ed4eb0db8f8ea254b69aa171682cd11e116d58a2265435d97e2d6d410720c66ac4ea1888c003860620c4002275b557e26000d37a7f7e702d38b39e071e, 0x2020034de9fdf9c0b4e61996eadd5161ac0e2381441bc320034de9fdf9c0b4e02b5430830388e55d8230c800dd581f03800df9c0bc729444f616aff80a836268049c0cc0ae185dd001b9dc18e1b120034fab856d2df65503, 0xe05a71c3e9859cb0db8b7010432d6b506d22431d23c1d741734f17c2faf0353b79703c78c96a872ce85cebab1e87e57d0f76f4ea90e01c4454fdd3b9571e6283b1011aa379c615044740ea1ddda3b4970ced5d9423815c20, 0x840ee000082196b5a83503d3fbf381387d30b39b8691e16211e03a3e24431c0bbe2fadf9241de75a64d1aab7b0b59ecfe2ff02db1b4e29dabb2815bd97aa19c3288ec9f8df086046986280069fd50925dc10c001a6f4fefc, 0xd493a0c5000d3740f4fefce05a71c3e9859cb0db885cd3cf0353f1e109439d26ba7567e4be17d754df6a1b811e8925bd21c03888a9fb950ecee113d856248d9b636ace6ee00069bd3fbf38169c59d47692e19dabb284702b, 0xf1da45bd1931e84e5d03a174ebe50c58ac280d03b3d077000080e9bd3fbf38169c70fa616737110432d6b506314e91e0eba0b9a79dc17c2faf0353bb0740de78f6a8492e4ddd9e21c0ea8fa37a3263c89c969719ab8a8034, 0xecdc2cbe17d748f05ddb790b8788703c0767c78f0baa71eee10e01ca7ee9e96d35740ec81a0761aa3b10b8de4462d059b8cc23132a1ce8c50dab0a82244906df809e33f8100e000368bb2fc4fba833a0006980b9c2db8b70, 0xd4cec1b8b70a81a45d5f773e6be1cf37d2724f5d3b8b42c88ed65f03d49c1b659db3eba8f5000f1da44c5878d5cf43578678eb924721b799688c00512203a6f4fefce05a71c3e9859cb0db8b70a81e3b48ea8492431bf3ac, 0x2b44967370519e0648ccb272349bea1b0374d90bea715ebea404d59e88a357c7c450001c10af15e0034cb8303606c006e7d240540a800a249c2c2d67c5fe0424bd5922f6410223001a7f7e702108ef86e3c00b9c2dc097d, 0x314071c0bb0d4c5f5bf376d749238588477af01d1bbe0b9c48ef0dc76ae54c9ba63c2e40f5223be18432418b0f08a2fc567b120e3c03d59964e5bea1ba6d06c4fe05c6ecd40e000721a734da48d3fbf38171270fa602e3b5, 0x8067a800723e0bc9387e9770092dbff02c21920aca9652aa3a01ed500b2441d781bf0628006ea00a014006eeee99d8e053f71a8746db8e202001c30bc178001b8b7010432d6b506f1da474de9cd3eb0dc3acedf9a6381101, 0x4500028918a3140034bb803147a911df8abebb91361131400391f05e49c3f810220420e80200552c88c006ea00801000723e49a5dc024be0bc3cf544b44889b6a8033d40037500300600391f05e49c3f4bb80496dfcaca96, 0xe0bc9387f02e45a5dd2f27d30f0b92e9f77eed00fb93e4ce0125b7f77c649cf23856b59f656135deda6cfc4c00181708a3854b61688e2ff0d22ddc000e47c934bb80497c17879ea04408511d5f44d8455d23856b1830d02c, 0xe4fa61e1725d3eefdda01f727c99c024b6fe5f9bc05a178dc4410cb5ad41bc769177aef93f19273c3dc8098a450ee2266499005ae0b82bd9584db4cb7165862cfada66de02afc7fc5e5475249c3140030864866b20000723, 0xb4a89880800b120ddeaa28000e181b837001a65c181e03c0034b1702e00034c0bc6e1aba0b90226e0ae9feca4368665bea47242c90c67343200009c87a800510492b29e163ba6ee6e19e44001ce47c9382f0fd2fc0b913a5, 0x10007391e9fd2fa6382f24e1fc09d2f22e4ef0b92bbf76807c2d18a3bee39c9f266f0e00701e2496dfcbf3abf0420865ad6a0da455caba2d784724a19cec5c0e0101a7ee35d6a1b3da4fb5237b03cea6a13109460ad1455f, 0xe47c179270fe04e9791727785c974fbbf76807c2d18a4fee4f933804962f1b8882196b5a83101c208651c2b5b0b59e306cac2612c16369c318692c29577040400611c932010c80002721ea00144124aca7858ee9bb9b8679, 0x923449143b8898a5947605c238d9a601c001b5791f24497c1787f020060111355f8960ea26000e47c9125f05e1ea541160489689b02e11698ee000610c90a3914000ee804e43d400288249594f0b1bb9b86791000734be98, 0x17e2b398a5a600080fb8a74628003835a6404006eac1d80b1c64a6942000001390f5000a14ff0416095a09d23dd377370cf2dc44001ce47a5f82f24d3ee95e1698e1fc945e70277fc89da72703e169c9f267006293f901, 0x521a7f4de97d31c9382e89c78d819c28e540a7f45609c7b93dad346c2786b2633e044a5deadf3b5a11f9bbbf9d00034b29752e00317d89abf1fc003656cda2e26000d19a35b2ad3000b4fdcd3a4a3ee2c2a51001a4928a51, 0xd14d6569b5a67144a48a90e0bc934fe9b9d0d276a6d3a6d62b0b36d6dd9ca7400052ca570ed8a000d5a9b29652b86b0460b68d4d800356a4b86f0b5356dad455029fce78a71eb3e68d9029b000d9fb469a800dd5b3a92800, 0x14e29c0038617d83800705e49a7d4aac5d3786e952ba69385f04b365598f701000d2cab156000d49272f9800521c179269fe1fa6f815360578694aa8dc379315d29bc9f77400696536a6c003d97aa2269b000899a25b068b, 0xbba00381e98c782684c887c7b93f04b46c28001c309913200309e1a6d17cd0b602df9c8f8169cc1c08a0de1484180800703d3186b0a61b01e27f1eb44c999359a614001c0f4c3491698f30bb36c7b93c53b34c1385000382, 0xf007dd581c001c8f82f24e1fc0b4be988550ac3b078440e4462736d2bce9e393b3e4df110000dd549292000d2cb0560800a2322fc36020017770102b7b2f569b702e07a634be9c045855b6e14692d5b0b60811f87705b46, 0x2721f48d400288249594f0b1e080e6f7e019e33ab70cf59ef7c8804a2b4e266896c0ce345e8a8fed69acce8bbb8095169be47a5d60f05e49a63878c2e054d815826c277cd0b53fa48e9d10068112e95e17228367db93876, 0xe1ee0440e98d4c5f5bf6ba490211e005ce24949daf774aae4c408004121600a14facf3a000487f1cf1d6dcd4a18966c2bc700121fc75f8acf5052ccd478e00347e99dda51910000d32e0f769e84120034ce92dda73c2c000, 0x4aa0034df23e0bc9387e97d31c979b3c2e6ee892af3ce9c92a883956ee5f92a80049e3331b648c04a9288000e47c179270fe05a5f4c725785c5393bab3ebcb5bda4f1998db24602548954006f5de9a7f7e723e054434e703, 0xbba0034fa4948561f142b8bba0034fefce05c0f4c6a7d45a78bea526fc92521587c50ae288000de78cf7aef44b361440e9bed7c8f4bf71b49c1792698e1fc092a8c477fcddda722e4e07dc9f26700de1280cdc938df012a5, 0xd2c90520800d3fbf288777e05c0f4c7236e0dfa4797d756e0785b2a48af0689d84c30b48ebab8c938de23b4d13f07f0a000dd511e23800d3fbf02c510eefc0b81e98e47775bf48f2faeadc0f0b48ae91e0d46c30b4908e49, 0x77bc7995ba377d440ef5dd001a7f7e702e06cb59510c7025f4c737e6ed399210d2a211ece98e493d510006eaa8944000514d3fbf02c209acf7e1b8220411443bbdddc2892521381c51a995c393c311252097905742920800, 0x1a7f91e9cdf89075497c2fba89d06a75f37580069fdf8be17d6a74820034fefce05c0d627230b0826b3a209a88228a241bad512eeb7e91e5f41a379703399228d5a8d1eceb8e493c0d00069fe47a737e702e1e92124a42, 0x6ed3993d0d2a211ece98e493c430005d6d3eb102c209acf7e1104d44116b6d62f8a88be00069f589bf1b8209c28926eebb0b58be17d6a75f00034fefce05c0f4c7236fd23cbeb81d44915d5d46c31c2dd23c1422b4b24e14, 0xd31c8d10058413351b8208218638beb81d45aa3babab9cdc2d3dba478351b0c2115a592486000d3fbf381703d31c8f4e70f6fdae924249108ef6c3bc0571c4b143954f462e7318e001a7f7e702e06cb59510c7025f4c737e, 0x13f07c1a000d3fbf381703d31c8f4e70facedfb5d2494f5c2c42381c50f00ca2b80b8e7b0c449eeeda415dffa88002c269fdf9c0b81bb02fadf924a7ab0f8a15c3b0000de5c08d54f7518ebd3893de19d8000d3fbf381703, 0xc3c0d37701c00004c0e058412881e3ef3c678837a6d5c3dbd643ce8411e3b48b70cf2dc52acd45b77e2b3f6bd3e2077e723e05c0c47698068be086584761510beb81d45aa13db93757860abf0b7dee91e0ad2c938dd08b4d, 0xe0423b91e9c102e07516a84f6e4dd5e18302c155c2b67df8a01636ac98c19686004aa0034fefce05c0fc76919b31ed0617d6fcdd869211000de5c08d54180001a2081c84a64f90c001a6776a0c0680000981c0b0825103c7, 0x175ab369f5896b37e702e07a63cb6f4dabbcf1988ee47a73878816e3b5b7ac87f1da452ccd45b6954beb7e6edaeaa22484929e869084610ef7143c077cc195c2b75a23736c65000d3114f255001e5b7a6d5de78cf4fefc, 0x2fae07516a8492e4dd5981e16c16703ef7826f0de82b0581733844ec9814d9a395b908a92a80070c14c29800d3fbf381703d31e5b7a6d5de78cc47723d39c3c40ed66fdae924084781c49d6b9560c60b6c3ef0560b3262f8, 0x76000391f05e49c3f81697d309fd3e85a4fa003cb6f4d3e206eb6fc588844c6dac4aabe26817d703a8b543937566052a800d3fbf381703d31e5b7a6d5de78cc47723d39c3d625d6102dc643f8eb58956b3adb9a93ed7c17c, 0x9a037466b8d91a4ddd8000d37c8f82f24e1fc0b4be98e589282d37f2fee01bc0e0722e34ef8db71d3a00069be47c179270fd2fa61cc39ae4a929dfb7fe6e649df3b1001c8f82f24e1fc0b4be984fae61cd725e97cb13f3b1, 0xe6c311dfb94e6eed0efbc2e44e38f6f277363740ff2671aee5c037826e178c0bd69a0335cd800d37c8f82f24e1fc0b4be98ee2704e1bb0accec674395e6c311dff37768f0b911ede4e07c2d39977277f93170302e39c0378, 0xd31c8f92705ebbc97a0bc2e5892b9bb9376ee8b9e544000ec34df23e0bc9387e97d309f6b339b381d7cbfb7f6ee92fb175b729c95e1737328eedcd800d37c8f92705eb85fa7439b7360034df23e0bc9387f02d2fa605e395, 0x60e60d3f3a9c91341cdce63bad7d2738e8fa36cc1800dd53c1cd800d37c8f82f24e1fc0b4be98ddcdc33ce76760e6ea2726380e01bc398e51c97a585a757d68623bf73cc30bf1f97683ddcd3a971a7746db8e7300034de97, 0x32460c0069be47c179270fd2fa62a2726700de125983e4bcd9e13b7e75cdc7b3a26f67d4c1800d37c8f92705e1fa5ea272670092dbf97ed31c0b9405af2ddadb8ef3c67bd36aef5f1da44623bf73dcddda3c277cef4fcb0e, 0x70c2c458800acfa6f91f05e49c3f81697d31e5b7aef4ee3daf798c477fcddda3c2e44bdb93e1803e2c85805a7578a2dab056d40b325d9ec989752e8007042c058000d37c8f82f24e1fa5f4c183e84eff9bbb477a929bfbbe, 0xdb1930c1800039e5b0f6eede7881b8679de9b576b012dea04e43f8ed2288086255d37daf91e97ee3c1792698e1e2f3813983069f6734d97ec966b3a5de4bcd979bc2c51c50590b1c316e1b482bb3bcb1d6b06db193086000, 0x769c8b9381f0b4e4dd585e3033b5ff25d9cc9f53f3bd4ba00243a594ba9740069be47c179270fe05a5f4c796debbd3b8f6bdabb5b79c87f1dc979b7427849f78a4e69b2fd92cd675e78a0590b1c316e1b482bb3bcb1d6b06, 0x88afc0f6e762e14681582c2d79332433403e002463d50560b0b5e4cc90cd1cc0004fa9f9deaf60006c357f8ed2239094c765e60034df23e0bc9387f02f2d87b776f3c40dc33ce97d302f3b5ef5de9e3809b98306311dff37, 0xe1fe5b79e33de9b558333475b9212516b6fee600079602497579e9be47c179270fe0587b776f3c40dc33ce97d302f37aef4ee3dadb8e33daa311dff37768f0b9172703e169c9babe4cc142f181700de125b7f5ece6066d6b, 0xc72a8324e37558d36d91e783747d0ebb7001a172d36115c000568aed0a2b40038615a2b400796de9b57c705d81022845e5a114001c308b116001c108a114001c309d13a003cb6f4dabb59cc6d8760e600002b059931d8000, 0xe0bc9387f02d2fa605e6f5ee2dc779e91731246dc0b2c50da84508a001c8f82f24e1fc0b4be981642c325e286d8f0bcb6f5de9dc5b86f3c67b576b78edb59335e09d1142b60406815cce5dbb61cbfa19a008a001c8f9265b, 0x4300e796c3dbbb79e206e19e719ef4daa04b4df6be47a5f4c0bc4ba6c17981fe4bcdba13c24fbcddd173d0bec18453d515a07c00697d31cdb92f23e0bc9387c45840875c8e95ec0331bf8ad001e5b7a6d5dadb6357f23, 0xd3fbf38108eb9babdea2551c89540069fdf9c0b81e98f2dbd36aef3c6623b91e9ce1e205bb17d703aa124babe16e91e085c780ecf8f307c6c229ab0abf6c9a456bbc1f6785c7a5d001ba9f08ad001baa208ab000e185588a, 0x588dc37a8f46f2df75317d3ece4f5d72ce16211843c07479271bf121e6e71d6982eec86d10b901f89543682911427ef5c200f0e60003860520a400796de9b5779e33d3fbf38108e102955f73caf6c95400796de9b5779e33, 0x1c8e600069fdf9c0b81e98e47a7387b71f2dbcf19ef4eee975cc6a92f85f5bcb8174037754712726eade03b3743c2cc0b07324e931b3bb1147852ab8f1f6e6000371d3fbf3bba5de05c0f4c796de9b5779e3311dc8f4e70f, 0xc90d31db800d3fbf381703d31e5b7a6d5de78cc47723d39c3d623716e1bd5cc6a7d45d9b4f6a62faf052939e6fcddb5488461061124249780e8f24e3777aefb891de1b8ed5caf763c206dc837d1f84e52a82911427e63bd5, 0x292e9d80dcd7dc9540069fdf9c0b81e98f2dbd36aef3c6623b918816e1b5b7af8ed22f858448066af075d6360b9a78be89e703aa124b9375711cc0bef2d2bccda5ac7b26341f50081000324e3776e29d9a6d8c80f8400636, 0x6119271bbb7669b636d6bc03e0034fefce05c0f4c796de9b5779e3311dc8f4e70fbac205b8f8ed22e91e0eba0b9a78bebc0d4ede5c0f1e60faa124b93756eccc0a551f6e3cf0bbc776780c93a11e87e5bd3aa65b59906481, 0x1a7f7e702e07a63cb6f4dabbcf1988e102dc76b6f5e16c2324e3776ecd36c7192fadf924c4469ad570c6396d8d519be5dd06d8886000039e5b0f6eede7881b86796e38cf7a6d5dac04b7a81321807f4fdd6588e6204255, 0x13cf85ec83eb900976d6bc7300034fefce05c0f4c796de9b5779e3311dc8f4e70f58975840f800b2dc5b878ed22431e0eba0b9a78bebc0703c6583ea84938db24393156605a4beec51abdb66184736b0c68767e11ed06255, 0x4aae6385884611c65e03a3c938ddf097d0b9c49db89f1581b414b7e7aaf66f5a484923f01e98d76ae42809e1328efa04000d3fbf381703d31c8f4e70f0b1e03cb6f3c67bd36aed6d22f075d05c2faf038cb0760b8db2408a, 0xde78cf6aed661cc3184649c6eedd9a6d8edae00bf9846feddfaf75ae5dcddd13bfe4bcdba173d7409f7ae05f382fc0663d5918ec0c20000b1e01b8b70f2dbcf19ef4dabb5b7af8ed23a7eeb6fce46b138169ce07c3c47698, 0x7ab231d80cc0006134de97d302f391f05e49c3fcb6f5de9dc779e33dabb5b96728e5bcb9c03bce6e5fc2fb0677eeedbbed8e6dd0badb954fa704c13f0198f56463b08820034de97d302f391f05e49c3fcb6f5de9dc5b8b70, 0x3bee39c9f26700de07024b6fe5fb93ce871aec89f01e6f72040069bd2fa6391f05e49c3f814410b46105e796debbd3b8ef3c67b576b737e28e89dfbabe6dd0b9ef3c4fa77c2fb0661aeb9c8ed8495a55caf61382609f80cc, 0x752ded1101e71ceb46db8d380545f86a419b28deac8c05607c0069be47c179270fd2fc0b91393e4ce0125b7f6f1a61e172577eed1d299277c789d4c81386545f86a419b28deac8c0573c00069bd2fa6391f05e49c3f8105a, 0x380545f86a419b28deac8c0566100001cf2d87b776f3c40dc33cef5de9a440ff800b10234df23d2fdc782f24d31c3c5e7023091042d0cc74af0b91725e4eeadc9bbf60a17b93181768e01bc2f6496dfcbf4f073c7e47b0f7, 0x5c039a7a47b34d104001f93c4e85dd992810003cb6f5de9a474d98488233391e97ee2dd5d2bc2e0bc934c725e1e2f1dff02769c897b727756e4d8285ee4c605c03789e092dcf37f3f23d87b97e752ded1101e71ceb46db8d, 0xdaa239625d6102dc37ae9136e3d07bb7a4387d1114a275ae3d061361bc3edf838c7aa1d8a851a9460acdb800f02a33c7691792e84fa1926f4eec9c8f21c11063db8cd5e6de74e495a46dc00384dd6e0f73eeddd9a3cc28fd, 0x1680ae661b70003d07bb7a4387d1114a2a34eb5c79361bc3edc63d52a00ae51c41001e0504984d3fbf381723d39c3f81e98782171e071e749ae8beb81493021d5796de9c674f6a8726605d9b71de78cd83e4860ade75397c, 0x36e003c0a09309a7f7e702e07a63cb6f4dabbcf1988ee47a7387ac46e2dc348ba4783ae82e69e2f85f5e06a76f2e078cf1e60faa124b05c90ecdc9c087546dcc6c41792e84fa1926f4eec9c9e11c1289c79481f7a9251bd5, 0x73e923bb8f33eaeb5d5f763b6e407e3d513e433db3017a8e5c007814126134fefce05c0f4c796de9b5779e3311dc8f4e70f6e1bd4dbf0b108c238cbc07479271b97d0b9c49bf248492ed5df1e17203f1ea89f219ed980bd4, 0x13d926f8bb073f105ec03e04b7205a000603735f7441001a7f7e17d70292781703f6de19f70abb5658dcf800d3fbf381703d31e5b7a6d5de78cc47723d39c3f7af0b108c238cbc07479271bea62fa6502e7126fcdd9cbb9e, 0xd39c0f8788ed306ddcbba4783ae82e69e2faf0353b81e32c1f5424960aca9d9b938106045a3d576c3edc7b9f3c2e85dd99203800391bc1df9c0b81aec5df11ef8a3973e00324636d3fbf381703d31c8de085cd75a73878b4, 0xecdc2d82bc1d74170bebc0702c1f54249c6d921c9873302f3e003ef0b2161cc239157245ab025db5af0db800d1ee137698703e0034881cf2dbd37aef3c3db5710633ddcdc33cb7103ea33c0a09309a7c40dd6df9c8d62702, 0xdea07f4869f10375b7e723589c0b4e703e1e23b4c1b7e325f5bf6ba49092442308780e8f2485ce241d1cabad76a609e5bef1f8161c83973c2ef9cb800d3fbf381703d31e5b7a6d5de78cc47723d39c3c40ed603fa43c7691, 0xf2dbd77a771ed7bcf19ed5daddb82ef38768c18393bfdb193392bb01616e27800070c1c839000f2dbcf19ef503fa43c769179ee7c2e85d001c8f82f24e1fa5c0fe90796fbfcc97f700de066b9f000dc5b8796de78cf7a6d5, 0xc67bb9b86796e2e5f4df6b309c8f4bf710b082782f24d31c3c5e7029e1c5182bc2e5dc8b92b75726eff93181768e026805d5ec92c38071b6b92dd80646699222caba4a19242e8007041c038000d37c8f82f24e1fc0b4be98, 0x4331811c289001bbbba370cf2dc791e9fd2fa6382f24e1fc0b8a3c2e4aefc38071c512ddb636adadb2a832d619620b7aef3ed787fb8e18bc212eda82cce0a27392bac90cd36c3b03080000e01fd21e5b7a6f5de787b6ae20, 0xb4d57c118d829ef7ace800ee9c179270fe05a7fc76919e19da3dbf6204161c752043b51000513b4a7b678000ddddd1b86796e3a5f4c723e0bc9387f0217bc99c02895759260bb35cec5c31b5d2548e5c00723e4892f82f0f, 0x923232c4e2fab8b86d355f046360a7bdeb6400391f24e0aa5748f8e039a400fbcfee9bbb4be98d3ef0b92bbf769cb9bab70cf2bdb87f0217bc89c9f266f0e0393ba50bb9fc09c8772fd5ea21707ec1642c491918336ae2e1, 0x1c8f4fe97d30f0b92bbfd23e380e69003ef3c32774ddced3973756e19e57b371e0bc9387f0217bc89c9f2670092c2ee7f026a56ceef5c0b845dbb34b64fda306762e0d32e92325591732063f15367400487d221642c238, 0x9e08755258971d2c49b93971b67400691f1c0734801f79fdd377697d31c8f4fbc2e4aefdda72e6eadc33caf6e0bc9387f0217bc89c9f2670092dbf97e74a1773f813b64ae9fb6763805c289cf043b625c74b126e4e5c6ddd, 0xbfe00391f24e0abf17df3abba00391f24e0bc3f4be9fe05c5397722727c99c024b6fe5fb4c3c2e4aefdda37574a1740e01fd219fc09c87f1da47ba6ee17adc33cb715ec611e7863b3b87f086047717760be763805c289dd2, 0x690cdb1db59cb9965b052f001497806f7e47c934be9fe5dc1787f02e44e4f93380497a61e172577fc9dbaba5cff7fd9035f6934d5df1dfb054f3005c7a5e7ae97800e47c9382825c9ea8300000603052c150cb0400369349, 0xcbb9a9b2b6500190321b46c3a00391f2466ca83165356a3b4b0a0006ddc8f92348c76d95ace596c1a0f2e3515418f2ff800e47c174be98785c979270fe04dc04003fd3eb0791727bbb71c12ef9e01bde97e166dadbb39617, 0x6ccd8335689cb59658e8c25083d5f3e2f22f109f6fb65080037391722e00391f24e0bc3f4be9fe5dc0b91393e4ce0125b7f2fda61e172577eed1ba81fcffce9d6cfd5fe9994228cacaa1000384ddac758e800c138e5b0338, 0xe0a0979270fe040fc44864e5dc89c9f2670092dbf97ec2cdbaffe4c8fb8530ea846aca10006166db931af6736dca11a962c67982714b4f5080034be98c9987454f23e49a7f97705e1fc0b91393e4ce0125f27d20d95a363d, 0x785c95dff000e2f3db808007e19160f22e4f776e38250c7be77bf2e727c99c024b6fe5f9da37574b9fe97a84640d7da4bbeb059323e9e23bf4f18f3a971c0786dbad50800292e91f1da400ff23d3fa5f4c3c2e4aefc38bcf, 0xe29cbb91393e4ce0125b7f6f1a61e172577fc9c2e81c03fa43c7691b3bc033c61ecea1c5b82c179f9eb3def91000feeea8452b6e56c589e754d87b2096f73ecc494ba2662400691f1da400ff23d3fa5f4c705e49c3f81714, 0xb13ce9cf5369623d56c20926b4927d94a5080037438670a324a53776f652ca5000d1fa65b8947ceb9e09d14a276e29bc1bf2940034ce8f274dc4a51477259e33aa1a276df0a50006eedeca9ad8001c8f82f24e1fa5f4ff02, 0xe0bc3f4be9fe05c5397722727c99c024b6fe5f9bc698785c95dff270ba0700fe90f1da477bf00cf19d438b70582f3f3d67bdf220031864bbaa101fdc704bb6b5e3566919323ee15dbcd436e629c82da30028ec58ad6dcad9, 0x9636254b00026e4e5c6cfd001a5dc04177ed6c9f6800ee9c179270fe05a7c0fe90f1cd95eac20b138bd0eb8e7ce7b6af36500007f4878ed239d88147b7ce0002c20988b352863650001c038cb75fe000c4ed5de9b5f91f24, 0x17a6276aef474a1740e3651120154b00407e00142774ddda5f4c723d3fc179270fe05c51e172577eed3973756e19e57b0bd313b577a722727c99c024b6fe5f9d285d03807f4867f026a59cbbedcec700b851343ae3a7ed44, 0xe0a07f48610c08d2d5ce08db7b6812cc0922161fb1c02e13f65fb65001c8f4fe97d31c179270fe05c51e172577e0703186407e1c038e4b07e00391f05e49c3f817147840fd42774ddda5f4c69fe4aefdda72e6eadc33caf6, 0x77e6276aaff79e0fc32063509dd3773b4e5cdd5b86795ecdc45ef22727c99c024b6fe5f809c87c512ddb636a6caa5b02e1168d8231ce3f6ac2a5b0c5cc7c98d33268b44d9400692dd898d31800c50dab0ab71dabb5f4ff24, 0x4b0e3ac43e707e0036ae08c7ed59debbd001c8f92697d3fcbb82f0fe05c89c9f2670092f4c3c2e4aefdda375c738fdb08a9c7d1713426677aef4003616c9965cb800d23e380e69003fa5f4c723d3fc179270fe05c51e1725, 0xca0a1000678cea201b8189001c8f82f24e1fc0b4be98d3e1740e01fd21e3b48f1474af0b97722e4add5c9bbfe4ced1c024b313b5542774ddc2f5b86796e2bd97fbcf0c61901fb6572f8f9deb55c0b8dd4b480008c81df1df, 0x72ae01dd97e033d70e0b65c80995aac5d52c001ab1aa822d9400723e0bc9387f02d2fa605500800ea834ff42e6dc94efa68723a546ef606fe92e2eb55c80d5b02335c22d3728348c973015aa96000e0b4b02404800039075, 0xe70ed1dff36e9ee00bfb7f494e55bbf26e75d09d164cca09b9af375757800ef0dce794039deab3e50f137000e47a5f4c69f768eff92bc2e85cd9d1705e49c3f81774ddc2f5b827d72f9e71f65e6e2d8b1d0aa52c16b96728, 0xe1fc085ef257841a032f4f7005fdbff8ed22fda0b0590b08de48a6e6bf8a1b636a15cd6ddee5fcb6d8537000d2fa6391f05e49c3f810bd2fedffc72a04578df564e282885cb351177a0002c697d31c8f82f24e1fc085ee9f, 0xd2fa639c3b4e9ee03937242ffc1787b7f6efd8ddff36494e5792bc2e85c082e81c03fa433fe910ca1a0c4f74ddc2f5b827dcf2dc5421c17ed0582c2379220914b26e0769b800371e47a7f4be98e70ed1dff424fadc382f24, 0xe75d09d167f508064ef9de1b8e479d90652d24415bb068897324bab575cf0f900d86a11f55d070320002c2094113669c6ab52c001c0698e4aed34885a7769718a81976193324ba19227d47b0f3e76df106819001c8f4f83f, 0xe1e5fdbfe9f5748df08e4966b87f0250c692a926fa842b4ef4006eaba6a1000723e48034072ba01a00391f24d2fd3dc017ff1da6382f0fe042f607b7f7e88af4881fd211ef4ff38768eff92bc279e1d439736494e55bbf26, 0xf1da400fa6e79e1d43974f701c98bfb7f6efd8f9b24a72bd09d105dcffdd3770bd6e09f73cb7138303e3dbf445606406c910b08254b4d920c3a5c89df2a8169d09dc3ebcec06800056035dee10669b570d00d001c8f82f24, 0x77fcd925395e75c95d1702f1da4793ba1ebc551ddb913bc3739d9f26f84f49dc7c8f6cfbbde7317adb54a958c2d1bd5d11cc2ea58006eabb62f4002f75f9c9c0c800039c8f82f24e1fc0b4be98d3e0ff9c3b477fc95e1691, 0x6e0b044167acf7be465ad6a0c066e802bd9584db4296e787d47b0f3757cedbe1dc434e446d47c67c97339b6dce8ae91be179a95067795a34144e8498b01a0030d613e47a7f4be98e70ed3a7b80e4dc90bff05e1edfdbbf63, 0x411a444a18bf2804b13e7c9442500003fc4f9f1eb18b001ccc0683f0001740e01fd21e3b48f23d2fc179269fd31c3f8103fe70ed1d13bfe4bcdba13c2e75d3dc07262fedfdbba4a72a9b9e78720ea03780678c3d9d4c4847, 0xdede7746a0860317d45d4cee5aefb66f3c6479fd3296e7dcd79030c60a7311ff30ab25c3c6646574001da306e81b60ee7254dcd0d4b0005142a13700051462cee000d0fa231a7a56c39337cb596c592f2b89831600180c5f, 0x25de6379ef4debbdb1976cd77dcbc9f9a8cca2cddd4cd23e37c84a2f37e73c1bcad0fe77c279e66fa35e6e8af43e9fd00947b45b95d51b04609e5edc252dcfb90755e60158771c68e82500028a0ac158006f5de9a1d9be8a, 0x70fa616737ed7492042395781c49de800f1ba4580c5f41189f3e279945617c02fc00071b8771d5747957b800d34e915d000e0e5b8e3000780e8cf216e001c284612e001c20408ee00189f3e758d829e580c5f601735041e7, 0x1a6afacc0001a6af7c74001c343606c001c2b868ac7da003850550aa00386be77ce00381e98d2fa6f4e2ced3ef0785884e32f01d1ea62fbc49bf37677a92124bad76a785df3ba4a476c799f5eecf9c0069bd3fbf38169c, 0x602806f4a0e0038bcefa000036af02e07a634be9bd38b3b4fcef2fadfb5d3bd490210c13c075bc4a77800e05c0f4c697d37a7dc0ea2e33aa0c0b939de003c6be7e2215755710e2dc3983f1ac78c29f686c8e930013c74]
private def sub_c_0_2 : List Nat := [0xf07a1f4479d66fa3563c74575c3387308e7d4931eb06616fb76c53ca891d000707bdd5100052f0519029e000e0c0a6978000ffe5b7a6bbf378c37ad07e7dc6b8fb06e2dc436c6fbdf1c4435be77954247e524001a69c8509, 0x4e1b2650d7001c1e654ca00090cd09a1001c5dbcda2001a47c7475b3a00383b8fb100038569eb0400284aba1f951000301b9be637a894de84b8773eed77bcf196f6c4f9f3ac6c14f317d0428b377531f8e91f1abf25179c, 0x7cfaab8b711e2160b8c71c727c6bb470e1f7621d99e1776061d0da2d87bd0973ee4f328a3af80f06686707847e21546ba756146c2d0cd85aa15400384646c28006924ea9d40070ed0fe759bb0ad1ba2ad0ac75fc35e605fa, 0xb11da38e393766785dd818b3b5302ae93d29af7c40690d95da426d81ae1e59a5162b908013055001c1ee195c001c343c879001a58ae0d700082180c5fc4f9f360dcdeb11d2ced4c606253cc6f5dec79c774cf5efe5633544, 0x8e80036af02e07a634be9bd3fa70ac15777a5f5c0ea2d50e4d91800e105716a800f24204ae00012989f3e758d82c062fdcd41079fcc6f3de9bd77b6321ddaec974cf7dcbde3a7958cd511f3f11b05aab88716e1c3ef8c71a, 0x726ecccb0deaece54349f47a2ea83c8766339530333448153b7dcb195aa8ea7000e0ca8d51800e2a90120000e1b6cad9000e07a634be9bd38b3b4fe9d0b8f00426ba2fade5c0da14936c8000f71c0e85dd992b420038bb23, 0xf194f23e5605c45a58cad5461540070a0f41e80069a77b70c007077477080028b3ceb5683b01281bd77b2f7ab9bd23a6bbde78ca2fdcd411c755d6f8e2360ad9205287c5b62710d87621c6718e35c7c9f11aed1c71bd408, 0x1a3f4c947a9c0034cb833d2250003018bf735041e7c4f9f13cec1eb02502ad07f2a5016aef3de9bd77b6325f9aee3a2f7a9957145b03b0b57fc07845e328a7a693a9dc338773ee3570b8b205b87424cbed8df61ade887a, 0xe7dc6b887166fd70efa997c51b637d86b7ea13c3d078c8f959afc80bfe0038684f09e00384242bea0002addb3cec073fec11cf7bab25ef001b9dc2100bdc00373b831ce39c00094a9d74eed8003cf74ee98006037366bdd3, 0xa805016aef3de9bd77b632d771d17bd5cabf69afc43ff0338a51694bffc755d6f8e2360ad9205287c5b62710b10e338c71ae38e4dd99961bd5d9ca8697ea1e43b04eca994d9a04e000e182704e000c06e6c3f9c574f8670e, 0xd27a5271631e6bc8143f55e9bcc392996e815dbc4bf50ee1477ce31001cfba83b4e65d03a2f34e6dd1f98288f0ee5718800e7f8030a000f23daf00000301dc2ff800410c062f855bb7b06e6f58b3b53181dd35e2c00f3d07, 0xf2d506fc6760010fdba78df1da47c1ca24408266d47b3778c400055bb7d6360b018bec02e6a08b3b5318184ebff50318940dea1380004e410c062f855bb7b06e6f58b3b53181dd35e2c00f3d4028185379ef4bf1dcbc0ca2, 0x1a4b76384ddae0f4c9ce4c551d8b566a987a3448000ab76d80c5f411b042728ba99a4651780d13a2e8384e0014fec22d5d16001043018be156edec109ca2ea6691945e07c7780accbc718f88ced7ffb6790d12003c278d, 0xdd8c5d8b000d23a4f459ce39e0034ce92ddae13761ce62d64aa61cf39c00376692d33636a39ce39c003496eb707a64e69e6ac5a2c00689cff531040583d1a24006ec709bb5c1e99a8ec5ab354c3d07a000689a8f590f3e89, 0x2e1e06be78979c18c324a3ca5bf4e1ea50003807bbbe73c0607b8003ce13af705560239eb2316cff76d80208a0fa32a070e280b578eabadeb5a4f2ea3000c5e9fad5abde44e36f6d180002c209accc5c0024362cc5800384, 0xbb7a973fe90d5d28afb0e7d4a0000fe90ee77ba3deae00176fc6f8ed22c062fb00b9a820f3f35d1dc8398734efdd5792f47e803dfbcf4de94a1f7aef4ee5dc3b66f3a80c94a08f6d49d49cf0f571be4073deeba6a4ed2df7, 0x78ec363000dd512b62800d25b9c689eccf59ed4038f77878468800d25b9c688d3cf67b0006e9d2ce09c36e8707a6419b88192e1566bc406a7a73de783d8211e03a33d67ac003a47827b0f6000f1da4580c5f41079fb876c, 0x4f888673390a18416bfd38603b1c0069103fa43c747b10432d6b506d37bdf802a2d38adf7ce9fdf9c09c3e9859ce078cc18d5092785870748f076561a0b8f01d9f1e0e63470d88ed8b43317a274acfd27360275a18c2cc14, 0xd53ae87a70b108df5e03a33ec173890eb75ae71daf76388885c5b901b23ac0069bd3fbf3539ebe01c0b4e387d30b380fe90cffe3b48c7bd8da98beb936fcddb54ebae588d47a70b108df5e03a33ec173890eb75ae71daf76, 0xba9b1c006ea84d0980069bd3e7af7bf00545bf38160edf3a71c3e9859da433fe91d8e6329c30141128875ea62e0e078cdd2d51c2d13ba47835fc2e3c0767c7868ec7001a6f4fefcd4fc0b4e387d30b39c9f2cd50e04beb76, 0xd4eeac7a1f51e69f1bef769b2884e23907160576400010432d6b506d37bdf802a2d38adf4fefce05839c3e9859d9fcf5ec7d45ddf4f17d4a4e51e0a484928d4423be780e8cef71284ced540c620561d36561a01e08847349, 0xdf9c0b4e387d30b382e712783c2c42719747a98beb7e6edaa52424946aeb5cabb5d91ddd293be3bc37140f769b27cce237d7163c764800d37a7f7e702e25a71c3e980b8f0785f192fadf9243b572aeb754b76d4cb38423a3, 0xd38adf4fefce05838406f970fa616701fd219ffc7691d92f038f084748f075d69e2fae078cea8492e4dd9ece8f7060688700e73676561ac36164476c5a198bd13ce2c05737648003185c2e95ab521edcf3c90d9c0034de9f, 0x56fc09c3e9859cf0785884756f039648fd51c4975a3576a9f23102b0e803f91800d37a715be9fdf9c09c3e9859da8bbbe9e2fa949ca3c14909251a88477cf03893b55031881587409203f6880010432d6b506d37bdf802a2, 0xc6ed3367000c0b845a66c9001e3b48e48432198253cfd8e00006e9bd3fbf38169c70fa616705d0399ff48e7acf7dd37c880c1dbdf80678c3d9d5516c7d93b479185c7802135d17d703b1b546ce727b180069bd3fbf353e9c, 0xd38adda5e28e57901b62a1c317b19b355c89cb8004b7d95cac002ce70fa634fefce04171e001fd219ffc76915188276387379e19b1b6c9d9c22368bd556f8bec4c47ab816791800e041704403e84b7219b025ca1b4400649, 0x71e31c006ea7d2fa400696538a700038618e31c0069bd38e1f4c69fdf9c096705c780211d26ba2fae0524c08e33759b8b70589e3b48bcf0c619b1b648d93b381f4fbb9063412f2eda39402c22d9a9b44006ced93a6f4fac4, 0x70fa634fefce04b382e3c0108e935d17d70292604379b43c64be71ebacdc5b82c403fa433ff8ed2220865ad6a0dc8f688700581cf65613c3586f2436911ccd339e747619423eb6a18ea7188b4498aea89c9336f4fa51111a, 0x60279d0456494434989000de1bb9b86796e3a6f4fefce05a71c3e9859c07f4867f02721c2e3c0109ae8beb8149231f7a6f3c3e2076ae18dacdb314311c6d921a4b20b02c49318c7001e3b48866668f3dd86d86220034de9c, 0xd219ffc7691d93b3833bcf0e40ac3a0498f80399925b46bbd108cd431b5069c5f63ce96c0069bd3fbf38169c03f8131b47ddabb58cf08e668ff9d86d8da200348619a554750b8720572930d3348fa0002c209422fa400538, 0x108f03896a6747759b8b7058807f4867ff1da4753babe5923cfabad738ed4798f4eecdf50d9db720055c59556246343c47b206349f4dd3da296f086484331f43a6d58402392d800e59a7f7e702e24eb785f19d4d759b801f, 0xd219ffc7691858f3c1e8650cf72724e370491f30eb46c0ed59575eb8580034c01fd21e3b488720561d23e72bc239250cb4412acd72860468a279a4c2c858001c109512a0034de9fd38e1f4c3c1e17c64beea96edbf3812ce, 0xd4dbf3812ce108f038917d6fc921cabad746ddbbb01fd21e3b48c2cc6d922626ce0cef3c3902b8f984f0d34452e85b2851451b0b0006f410432d6b506d37a7f7e702d38b39c3e98782211e0712e17c64beb7e490eb75301f, 0x70fa6385f192fbaa77e6a659dc08423a36fc925df1de781c492439575add86e7763e6df478ac403fa433ff8ed22b5f0c53e6d91f5db02b0e91f324b32da200302e2c6a91f4002945af6956b800d37a7f4e387d30f0785f19, 0x625bf354ea659dc08423a3493ddd293be3bcf038924872aeb46e7763e6df49c8f176adc16201ff1d0b16bed1c314f82c36c8fa23391bcf89219d2be49c6f8430234c5ae0000fe90f1da44158748f992599723001a6f4fe9c, 0x4c194204cc453a96c005cd3cec074de9fd38e1f4c3c1e17c64beb7e493bf3810844a4ef9673c0e24921d6ea6f1da4432867c938dddb83db930501225e8f93db0eaae82800348e7fd21a6f4e387d3fa61e0f0be325f5bb37e, 0x3807f4867f02721fc7691d8dbc3772c46e19e5b8dd618ef0785884e32f01d1ea62fbc49bb6a94b6dfbbba48492949d6b9576aef8ef0dceec7cdbe8f12731ecc6ad760279ee6dab828f3c3902b0e809a3e64901cfc9a22a2, 0x89e30c0069bd38e1f4c69fdf9a8bbbe9ed4c5f5293c1e47aa6a36a43e6b5c0069bd3fbf38169c70fa61673c1e162103a3ab7819cb966a8e2430ddac4f50ca180001fd20c4439e484c000006e9bd3fbf38169c70fa616705d, 0xdebbcf0f88111830de7a86d745f5c0a4947311c61800d31a7f3fc87e1619f8ce49c6e5f5a6b226fc926c65834c6a180069bd38e1f4c08cdabb5b4fefce04b3a4382cce0981e005c782a183a6a2eeeb5f3917d72853c61a49, 0xb9a78bebc0703c64336a849218f1b6487270236703eb900976d6bc114d5855859602fbe0f9574674452d80001ba6f4e387d31a7f7e05d03807f4878ed2204d2dab856d40f8062896f41bba6ee6d8b59b80cbcf2209b8b6a, 0xb07110ca0ac053406f598d5ae0034fe98e17c64beb7e492dc348f8ed2007de7867c6f9277e702cff125af34d50cc8b265836d8da531e2888cd7c496711240037a6d5dada6f4e387d31bd446081de7a7f7e70259ce91e0eba, 0xd23e3b4801f79fbf38169c70fa616767f027bd37aef3c3e2076a88cdac96c420677819271bbb707acd36c6dad782482cad76aad371ce1866edb1aa65dd06d892d800d3ee1f4c70be325f5bf249df9c0967084780171b8637, 0x2fadf9243ad07b7596267fc8181d57356bd7810c687810f1edf4cfb84024b56bd5518166b4d89124003656b268d8e5abe5d6c5a2b586b16440028662f5aef56460206220002c2099a8b5c00774ddda6db8679bacdc74fac4, 0x8caf7cbc082196b5a83387d31a47c769003ef3c33b70c938df4fefce04dc5db899644249a36136d386143092001195ef97810432d6b50670fa6348f8ed2007de78676e19271be9fdf9c09b8bb7132c8967084781c4b85f19, 0x6e2dc324e3776ea1843ac4bad72588e9c70e5f5bb37e645625eabcb410fa4adbd431b2c7dba93625ab5890006e1a6f4fb222b76eed29a031b405910007de166ae3ee518b84d3cee64400347eec34e69c00610c09b3943000, 0xbacdc5b869f589a47c769003ef3f7e702d38e1f4c2cecffc2c42067e32f0324e372fa173893b76fc0f44ca48b92eb412311124a1843b1215829f20029bd66343c3e99f6ff9eaa8c2b7626d1892001a6f4fefce05a47c73cf, 0xb85f5e0379703c678f0664938db24408d93b381f088b90c4589322728f542c2087d311e9c320692525230920016263fdf65c2e50002591b053d6bbde92e08d91000bade3b4898d6541da3dbe97550809ca1c6f4c480069b, 0x703a8b5439362400243e91922a42463111de051ef497046c4400589b4d1fc118d829ef79888007042e85d000d23e380e69003ef3c6180dd37a7f7e702d38e1f4c2ce0bb9fc09c87ee9bb962370cf2dc6eb25b124e91e0eba, 0xb125c80069bd38e1f4c0bad3fbf3812ce0480954822dc04e05572af2fb901bf6ba05092117f0b109179e03a30b9c4a0a39576ae40b90d49625c80040976a9f0f0bba828001c372a500eea04800d37a7f7e69c2e45c1de97d, 0xd74ef5e5cee108089e06c807bddcdf47d37c003754f18fa003c76913886fb0ab5f9cf3046e1be001a6f4fefce05a71c3e9859d5ae6815b703a8b8cea8d91c2dd9bc0749c7868c2c00082104e9bd3eb5e7db12b88a40b95b3, 0xd4c5f5c9ebaecda7833bb9b6e1970e972001a8a09bb20500f3203b2001a595e2bc001a6f4fefc85856d13b819ce0034b23b476002a0ef9e01a47c73cfd37a7f7e702d38e1f4c2ceb66a425fc2ca198bd13b812fa56dbf376, 0x6fc195243ad54e00012025c81af0df6dac53aed1d000d2ca9cdf00010432d6b506df3a6f4e387d302eb7be91f1cf3f4fefc0b0825041725b7504df3128f73b5fb23d47739e88db455cabd5e2a84758a66d6ca678cccd3bb2, 0x6d0bc8df2ca0618b3044467eecd8478862ed82720643726d2431a5c15986e9cc6487083907000d2c5d8bb000705a5818030001a59652ca001a6f4fefce05a71c3e9859db299e333c58bd5e0f0b10819f8cbc0b8c5f78961d, 0xc722184cb608379071e8ac4740010469bd3fa4431ecde334e76617dd74415c84c241a834002090b04aca7cda54e0034de9f41144557e9c55c8242c082196b5a83387d302eb7e70290fe396d8145af4512cd0c5508e953e29, 0x196b5a834657be5e34de9c70fa605d691f1cf3e43d1155c83953d14475b5599eb2d76bcb1cb385a7ac358a0e0000a36dc1bdb421979000d39a6d57208a70e1f4c0bad3fbf3816915508eb14b685786fb164bfc10cd906e40, 0x709b9c708f8aba72000384dd7b9f76eecd1fa4b4cef330a3f5260ca3908e8681218ea514d34989cca04e8e7b194001c26edd1fa4b766e7dd6e0f4cef3390329261851fb1eca31a69191d5480cf1cb246699e647400104082, 0x77416dda9e1720414650ff8f669a3a8cf1ca3faae2cf1c33d0909eb0ae00376e8fdd7a663d946945268fd121001a49c26e7dd6e0f4ceeddd9a3f7cef36086147e8d01cc3fc909c8abb1d5679e328a69a4c4fb3d63fc00383, 0xdf9c096778ed22c4a3dbf647a8ec2bb7e2f85f5caea2e33c4b85bc0766e938f0d10ae003746e9d2ce09c36edd1fa4b76384dd6e0f73ef9de6c10401851fa0c9e1bc459da7c64388490925c097b727a802bbb978220de03a3, 0xe32f00bef126fceb5240ac001a6f4faafd38e1f4c6fc783aeb4f17d2c663209883001a6f4fefce05a71c3e9859d8232005b13219f20bc16921701f5c50b60005d640c722184cb608379071e8ac0b60034de9c70fa605d69f, 0x62216104a082e47ae9c20e520a502bcbfa54abc2d863689c650697d050dfb5d24945e21082c5e780e8dc805ce250502b800d39a6d57387d302e82dedb15816c0069bd3fbf38169c70fa616702883608b6beda0ca20f85884, 0x766fd068892001a7f7e70270fa616778ee162103a7197805f78937e81c9201286775b93c3905b00030c06e9bd3fbf38169c70fa616705d03807f4867ff1da4409bcf125bdf80678c3d9d4c4ef017420b3d67bdf232d6b506, 0xe619831870c9a2b00069bd38e1f4c690d221d0339059842b000080df3a6f4fe7f52024a888920002034de9f53ca734e6f755dbf38160e70fa616701fd21e3b48c7b0b6e91e0eba1061734f17d050f01c0e40e3daa116825, 0xa18320006f9d37a7d4a69103fa43c747bdf9c0b4e387d30b3a43ba4783ae82e69e2faf01c0f19e3c1cc826a849289c3838f76786f099e11a2da1fa6c54b223ec58c8001a6f4fefce05a71c3e9859c2b1e0eba0b85f5e0719, 0x492ed5df1e11940034de9fdf9c0b4e387d30b3b483c1d74170bebc0e321cc82070983b2b6661bc11b359a6401940034881fd21e3bbc47bd37a7f7e702c1dbe74e387d30b386470b1084178cbc0746e40ad85ce25051fa4df, 0xc5f626ae0ac00020865ad6a0dbdf4de9fdf9c0b07080d3807f4867ff1da469c7788f624a488ac0b032288aae1942b00069bd3fbf38169c70fa6167690d222b215028195c2c4207420bc65e03a3984e40be85ce24c55bf248, 0xb60037be9bd3fa733fda5becc49462e10b76d35d2a85785f714f19d941c02d800ef02484900060279d0449152123317d89ab8320000571860374de9f0ba0734867fd2204f3d67bee9be44061ecea2b1809e74112454848c, 0xeeee41290d4b36328005c49f6c484900010432d6b506d37a7cf5ef7df9c0b07080df3a71c3e9859c07f4867ff1ca794851112416ec4d41918b5d04d0c45b3edc0b122fb2c5bf6ba4908bc4257f780e8c2e71243eed5c80d4, 0x19016e488584122496dd411951ee76cd99cf446da5b3550af11de29d94cf0380afb6eeaf4f05b00124504858d37a7f7e702d38e1f4c2ce625de25fdb3bed0b3dba27920e055797d6fdae92422f108f01d185ce25b210fbb5, 0x59dbf34c70218615c2de78cf3dd3772c46e37582ebc11081d1e0219b9e1240680003fa402e3c00e773b6385d00015c6180dd37a71c3e98d3e1740e01fd219ffc7691027bc73d67bee9be4400acdef87b3a9eb10432d6b506, 0x81e2b0006fcd3fa6f82f24e1fa774c205406def5205be4c5fdbfa4a496ef1da10f744eedc53921b8549c4892001bf34fe9bd3ae01bc74f1edc5393f220b60030f774de2dc73c85700187bba6f10380000e00dd37a734fb87, 0xd37a451001f5e75665216c3663287f8001c23fbc07819b23f80070f9483f8653b05730587f000162d7e0b0fe00016104cd91c20034ff05d2288179ca43665a8650d1001baa598ca001a7f8287f354591420c3001e3832b14, 0x1fe514830e48ea2b0006fcd3fa6f9338adebbd3b8f051fe517c0781d20fdad23b01fe0037e69fd37bd77a771de7c179270fd3be3b48c7c28a16104bf60562c2dc145001a6f4c4a428a329d82b5878514000b16bf0eca2800, 0xe4a7d7a724b3bceec49000d3adf37a6bbdf9a7f4def5ee3b5782f24e1fa605df8ed22dec2d8f6237c98bff276ffd2f910f049492dd0f37e28ef1d13bf777d8d8690fe84370e19547149f5c8952159b636d6bc1863447f6ab, 0xd3ba639b6fce49c1787e9fd37c95e1714e9ee00bfb7f494e57937424fbbd35def5ee22ef48ed81a23fb55945f01e07483f6307691d80d1001e3832b3481e2b0006f4dabbd77e69fc01a6f4ee98e4824856204752ed1d13bf, 0x77fc95b8f8ed22cd72480807697b561da2063fe7378028b1f15ab5eb703fc00692dd9bb5c1a6c4c4b8174d7528a0034da2003ebccb61b8ab032b2835f1fe001bfe986e3e3b48c0f7e8f419aa4f2070d755cd1abddb87f000, 0xe1fa774c0bb768eff92f36e84f093ef14e9ee01ddf262fe77dbfb77722928ef0dcec6e55d41c1406df07b11b27ae84566d8db43475e0fe0d03ff1b2b06ac498a3092001baa57146001c179270fd3fa6cbfb776fe373933b4, 0xb65fdbfa4a496ef1da3a277eeecfa725e8477dcabc272254b8a7611240037e69fd37a774c092745cddda3a5784ea4fc892001bf34fe9b125ce1d4f3de28311e11f9124001b8892de9aef7e69fd37bd7b8ed5de780382f24, 0xee3c17878fe1ffedbdb927b5f170548ff001bd35ded8db5af34fe9bdebdc7798ff9603fc006a46aa9ae5063fb9a2a5fa8ff00092f87a325600a62e0fe000ac1ab2e7b5e344006f4dabbf34fe9be0bc9387e9dd302490237b, 0x496dfcbfb781c1bd77a771de7a6158927961281359e7b9b6bdfa8aa1540034fe9be49c1787a4b6fe5fdbc6f5237a639b3bfde9aefb8f8ed23b636d6bc1a38d99ae378203fc320ff001bd35ded8db5af07069fd37c9125ef5, 0x512c054000de9bd599371c6da934eefcd3fa6f92705e1e92dbf97f6f046c627286ebd3f8a3bf324ef8efb8ed30ed17b6d5177e3b48e396c2cdc556686c4ce733e5f35649130ca09c4c0455000d49a777e69fd37c9382f0f, 0x2363fd9a636c90347670aa150ac493b55960248006fcd3fa6f9217fdebbd3b8e9d15049bdbdaf2c40a2090a8001bf34fe9be485ff7aef4ee3bcf4e9f0824594d4cb024c0037e69fd37c90bfef5de9dc779e9d356492090a8, 0x18800398f041fe2a0002431242480028a124248006fcd3fa6f7aef4ee3b5779e00e0bc9387e9dd302edb8892e74ebf9b728497d3c623bf6eadff8a3b42fef0b912f66f0e7b93b93324ef8f10e03beea5c7204902dece0151, 0xd1dc8398734efdd5792f47e803dfbcf4de95bd77a772ee1db379e32deda977900d03815c0961ec402f192941cee3d84975273c4407abbe71a701fa8a8f12cd324636d9c310550a8000a28550aa001d13830c41880039f8d1, 0xf1da4580c5fb9a8207fe27cf89e651783d21e03c08e4f08bc63af88517430886f3de9bd77b632edfc80c0f3024c002c2df71dddb088000de4034a06f30af87b106771a3d0fd59084fdeb47f800e669f46880060317ee6f35, 0xd1273f3fb16f1da8effd4028185192ef4dea2a3b973eea1695da732e81d179a143e6dd1f9854fea4a23b20f672bd47d557d0d6f3834065caf91ce1f0109c001450680d000180c5f3cfdc3b60a81fe49aae2fccfe2a00078d, 0xf12f3831e462d049c989722f60014504b2e4003825da262003c0a097bd245ecc9704649c0024324c498006e72624980076cdedbd6e69e7603e6a67b2523753fbf1431fe0002addb60317d805cd41079c270e7bdd74eb2293, 0x19411cc6000e7e32865000e665b0b6000ef9d03a19df1bbeccc1800e665d0ba000ea1ccba2f47e69cf9da77c406817523a82fe43fb239271454887800e8cdecbf800ba7e3b48b018bec02e69e7e6bc8143f55e9bcc0b857c, 0x1fe5ec0004e0ab76d80c5f41079ea653ff298507fef3de9bd77b790ee439c935a5ba6a4efb9bbf031b8bdf3e769d039b10fea4630bd800a9fe05043018bf53348b00e7dd41da732e81d14ba7591edd47c2bbbab260cb6127, 0xd23734f38e7ba759149bca319cfb9af2060a1a543f4de615f31c97037546ad71e3f4c4bcf8000dce4bc97800f0c1fe3b1e3001e5b7a6bbde78c98306bdb1becc600009c156edb00b9a8218097b5177b981cddeb1503c9466, 0xc248371a6f4d77bef7f653dffc05b236c6e3a0f2a36ff47927d920e000d61b0e1241a003cb6f4e6bc8182e8eeabcc3a3f25e685c3a077ec683dd429f90017bcbda0860317c2addba99e5b7b6f509ddb3c9f9ade9dcbcdf8e, 0x6025ed45dee9bbd623362fdebbdbcd17b0017bcbd84e0ab76d80c5fb9a820f3d4cd23e5b79ef4debbdb1976cf37aefb9793f347c3ac4a2b3af2bce687f4fe759be8dd147e79f306db14f107296c8cf681717b001bcdac618, 0xc828e80020860317c2addbbdf7342717b1dd37545d4cf1da477aef63cf33d7bd3fde84b9f70e75e328bc079cc63a1fcef8866e7c0f80003e1c7787308e218f568bedc787c0007115a5c431eb077db8f0f800009c156eddcd, 0x47a3ed19d883c2ef1dd9e0324ea9d0c79632c6d34ef7c7fbed25371496c4e5e490cb03b1a0a4c49e00383dc84980038324b4960038429d4960038324a494003842c34940038aa334660038bbfd47a0038671de23c4036069, 0x4c20038506d0da0038673e0ca97b2b25e001c2833a5e0001ffcb79b1ddbdb7a507e18c178ef11e20c1d1d3ee49e93c00301e19c7788f67df1c5b8c71c766aeb88768811e5b7b307e3f68b7a3050ffaefcdef3a0fe3b48bca, 0xe2360b8b710e31c6b8fb07ed1c7182c087669f5f73ca47a1647dd883c2ef2ce3bb3c0649d5479632c6d34e3fcc4c4da6b4cca29840026c0d39053e800114fb73126c001c344508a0001ffc378ed23c312f73e79c1b435e62, 0xff4938676760a93f8eabadf098788f16039c438c71f60fda38e23a810ecde544147a3eec42053c2ef0f03aa6338d1b80ba4fb06ea724f001c5e0227d001c285d0ba0001ff3ff96f363bb7b6f4de741fc76914c3c755d6f8, 0x6008202addbbde5efca04ea7f5018184e0005eef784e0ab76d80c5fb9a823cbf96a98a2ef7466eb01380017bbde1382addb60317ee6a083cfbd77b0ee9bb33d45af7a994fcf856452693cbd800f2de6c776f6debbd379d07, 0xe1175942800ddfcfb8d71fe2dc40f86f8e22f9e84905cf1dd120a61001c2120a41001c57846a93e00012199032000347b8432064000243212424006e770842484800ddfbc83b078e7c5ec00055a0c154002d61962082a800, 0xd7cba400687d11b559e338d1ab4db9b39d1581308360d92b9c0004e411bdf806f03122737cc54840ad5700005142255a8004c3c337c716e30a5b806f053bbe6d222755e0038aa2744e0038416953a00377ef2ee8a154b000, 0xdb7b657a8005142346280070423446800c0ebd4508c5c278a84dafc84028400706044bf00038213626c0038618a31400607c522857a800d739f82aeefde4cf173eca5d2bc97aec25d200121ec05ea00308e0568cbc800243, 0xb9ac054584e2f6fd4f38c55ea27058e0705026ed1e1a5f8c4c000c509c5eee6b01516fd570774d7b17c06eef41079e2a2b55eb81c1426eb4685d8231120cbd40070497cc4400704bc6c10000a94b59131f08612e99304397, 0x8218054062cbd589afc96f44815af5000c52e6a8b410c0084c9b1c919bc030109c5edfab16321ec5e6af562626e5bb1500173545a086004264d8e48cde018084e2f6fd58b1903cf81c145a3142f357ab131372dd8a000, 0x6de00398c6162a003a2314628003a348262800288da33cec4c0004ef285eee6b01516fd66ed0c410c02a0109c5f26fc05d3f0279d8b45f01b582a08e48cc643c24ee55eb83ba6f15d2c5054b15c10bd5e6c20144273142f5, 0x424c837b5f8a55e6b7f14228400604c20df1bf8006938a1a8b6cc5cdf000744e0ca554a800008017ab37b00013b79371ee973580a8b2f6fd504300a80c5b77d12626c501368e6dfcc8b6378001e7d447abd1cdc068b15, 0x88b0c15aae0001a3f7599555e002e6b01516138bdbf5ba682180794a804258b1908be037791e79bb8be8649bac1e03c08e4f09506334ee55eb83ba371de2bd5bc0a1dc3dc810a95700e27a28a1001d1a01389001cc601b80, 0x11222400300410f5e100300620ac1667071c0038302c05800383031062000272085f8a5610389defc004e389001bcbba371de2bd702610d1db27993787120039995a6f0003a344b5ea000273018be8237bf00de06244e6f9, 0xff445c8800d0fa2047339e05a374eb72d31a29c888d13062c00687d11b5447702d762144318bdf7b6b6e6ff6b3c01b236211395dac098c962600038210a214003916b0225b0b64c42e440060de56d85ad08972200325612, 0x508518813a2001cfca3146001cfd42284001626a083731662c0005560317d0418b8600ac4e72b3160012d0a909dbc9b8f7455fe502adcd3ce21a7be44c76ad44b19c6ff4f0c5ba23160030131372279ea09019eae88005cd, 0x42e26f95e1a162c500004e2f773580a8b7ea28557ce2a19e5104300a80424f3b16ab96264df805c1af4724750aae264751271c62dd131404cfd8c580009dbc9b8f74b9ac054597b7ebbbdd102804cc5303b6fd95e318a000, 0xd7a28557a8bb9a424f3b019c5432ae5899363923af80a82138bdbf55c1dd0c5ee16282a52d60cc11ec5b7bd7eaae24c58005140e9c4800ef441bbe740f67d0fd69df6de0037084e2f6c062ff9401a155041e7c0e0a2d3ba2, 0x8ccb800062ff01e07481c831600104300f295018b6bd212a2c273018be036e69e7ba628557ce2a19572a0d899363923a98b4c2a5b866f7e006277c716e308b68b5a754428400708544a880071545a8b400208601e52a0316, 0xe8bba3a5e2cdf9bb0d274a0038ba0c74a00377ef2de19e33db8ee7dc7f88409e23c4ddaa814f8ee9d1000e19d9f8eef8e23c5b88718e3fc718a3b371c0033d67bee8a033c3bc502c50003018bf735047589451d4c5aaf, 0xe4bd0faa9dfef5df1dc800e43ecc84720ef5cdb9f77c2fccb9d93ba3d85f800746d2aec8005d1f5a5f8847366ee0038217e2fc00374b86d3ef0de2bc606bcab94b953d85f9bb97e000e9777ef2ee8345b7fabe429fbd6baf, 0xe00271ecc2056addc0067fd7bb074804e2f7bc980c5f410e95d7f00de06277ce7b6ee5f9dcf400e2f66102b52fc00145f9409dbc980208a80c5b5e8a15c0e95d7ef0cf19edbb97e773d01da77ae7dcc39af341a9df850800, 0xe9bcc3d6bb9757cd3a073576840b477aee8e77fbffab77c775d4bfde561c18f3c46ee0039ae7fd7a07f483018be82038b207b2fd9e22894dec7a488247b7931fe800e66a2544800e6305de200009cc062fa08ee9be4406f7, 0xe39b2b0d588c36ecc471e1d8aef12b0a1001c344708e001c3439c03001c5e0c402001c195bab7001c215bab7001c2281bfd001c54640c8000138bddcd602a2fca17e7eb9ff5eec103fa402aef26efbc378b6f6e3c87d6755, 0xde0347a1fab2109fbd697e00082180c5f09de50068a1a999febf9cea18320007940aa13980c5f5165ec50e7fd2007f60ebd2fd74dbba964c3c0378189e19d9f7ce7b191c755d6f87faadf88f16805c438c070e3e41201f68, 0x62d5006400009cc062ff9401a820f38a1a999ff608c874a5f93f40ebed7e6a08a10019ff5ee9009dbbd80c5f411dd37c880cf7c033c4040321c7a9740e6d0380028a0320640028aa6d010001e76038bec4d5c4fc00377ef2, 0xe4bcd823f55ea505f9002bea1b2af9f32c2686ba2f346d153fac8f6e95d44787858df514d040e001c12e8417000a28590b2001d11632c6001ccd632c60011d6332af82c001802081c848a4dc1400090c91122000c010467f, 0xa804258b27e9363935e84eee99e180c5f01b734f3c1851774e0b1ece8bccbbf0d481c003acf473d87b0005f6bf35060c00009ddd33c67b58dc00406f9143e502aeef60317d80208cffa400febd4fd26e074042122c838f40]
private def sub_c_0_3 : List Nat := [0x3da9f8007941909fa0a6bd14213ae6c1687774e25c0ede07c4f880052c7af7844b001c54f59eb00013a1dba58760002740e2fd0ec0004eddfbcbba67bcf103a16019e95d4ba6f36ef5d0207000e6777616000f288218040e, 0xe4bcdbaaf52e41d4087f32a9fd179a759e8fd907b1c3ea3038006f3c4187b77ef22e1eab98720ef5d43a0732e4bcdba2ba0eb3d1fb21c33e2000273018be79fca00d142320f8a8b83112e076f04fc284006abef9deb90f55, 0x179bd77a772ed9aec2b81cc65bd980c5f41079eae5a38b8ac630e37f46942403328b2a937dd2d7b719000744548a90007468b316400706e88ac230800e88ac558800e66ac5588008778d99a53cdb1170007468b90ec00740, 0xee42f13f17e3e344e073b4ef5cfb90faceabcc39af25e687034777eeca3dfbcc641ff9ffc354ca342a23620b8b8ac5526379002a0006f5de9dcbb604ede78830f6f23cf2b7dacfd417eb905800d1c13850ef3c405fb7961e, 0x8f73d1ff5011a4500ca1af7edbcc40d830b2c4800703d31a5f4de9c59c175e08840e8f010cdcf0921740069a62482c0028bdebbd3b67723e36947f8005162877a6bb09dbcf1061e0ae073196f6debbbf793018bf73504296, 0xed1edff20c280fd840859ab820400691f1cf3f81e98d2fa6f4e2ced3edc5e0f0b10819f8cbc07479271ba862fbc49db8873c8df9bb3bd07a921d6b12f2dbd37aed540a609c83cb1f8c480069f4938deeb78ed237d8c6878, 0x90e1734f3c0b9c210333a4d758d8beeced93c641f1e536f7127db2231b7d970d5f2f5e48bd000d23e3b4801f79f9ff81703d31a5f4de9c59d75961e9f6e2a318905c780210336c7749aeb1b17dd9db278c8883ca6defb18d, 0x59d75961b7190fe3b48e7fd2007c2ebcf1025e9e0b12b9e21033ae1780e8f1ba8676e7901edc49f6c88c6d5fad9e582cef4219b575dbe10860a6f5829000dc781703d31a5f4e69b5877582e881d23e3b4801f79f9fd6769f, 0x2fbc4902bb76fcef5c803d4903f1d6982797abcd84f507a003c1796debc0b81e98de82336aef3d2fa6eeb69c587a7db8e91b6759ed68584ab245ecb98047c2f8c97d6fcef52495889f348bc979001c0b81e98d2fa6cae69c, 0x6e3a44bca8c413ee648bd90480976d6bc07ae91e0eba40a80c2e69e2f85f5c7ba3d4928d2eb797024f87dcfd492e2a58da12aee32663cb36209400796debc0f4c6f4119b574be9bd38b3b4ff8ee1621033f19780e8f24e37, 0x77b7c08624831bed980bad49a60a9d4e934e19c00702e07a634be9b2b9a716769f748f075d2050b9a782517d7477c5bcb81e3263754249727684c0ccc9a28301e800f05e5b7a6bbdebc0b81e98119a5f4d95cd38b3961e9f, 0xc938dc4f867001e5b7a829e05c0f4c697d3775b4e2c36e321c12867ace955cc308c938dc4f82500121c14825f05e5b7a6d5debc0b81e98d2fa6f4e2cebacb0f4fb71d22a33dc83de16211847197819271b97de241244fb7e, 0x2f4001103e92f2003cb6f5e05c0f4c6f4119a5f4d95cd38b3aeb2c3d3edc433ba4783ae90285cd3c5f5d1b81e32c1f546367266048678107a43000703d31a5f4de9c59d6b0c6dce13cfba76eaf218003cb6f5d2fa6d8410c, 0x31a3f1d6cf4305abcd3c6e04a002d618d9f73d35790c001e5b7a6d5053c0b81e98d2fa6eeb69c587a7e43e9104a98c6c14f21849ed65b3b5a634bcaf39da55cac3bd2fae07516a8726094006912f2f64bd179001245ef023, 0xd2fa6f4e2cede1bc73cb71ddc03409f96dea04b0f8252dc211d23c13ca09400796de9b577a829e05c0f4c697d37a71675d6587a7db8f8ed220956dae11de0508678124e0f785884e32f01d197de2412502b7e77b7c1c8248, 0x6f2e078cf1ed50925c9bb3b43020bc9432aee32d293e1bcca9bd3957547d0bd000e05c0f4c697d36430c6df75197da6787f2f2003c76919a283077eaf8f73b7c090c001e3b48ce98ebedc778000b298ec283d001c0b81e98, 0x109c64b717d6fcdd9de97c2b0954c6df75197da6787f2f8002688d21de1ff57d5c9daa312a800bade3b48db3b4aa30c6d5cad3e183f8d28ea5f000702e07a634be9b2b9a716769f748f075d2050b9a78f297c2fae3dd1ea7, 0xbed33c3f82900003781703d31a5f4d95cde1bbb78e79bada7c09c870520941e97c281e44bc97d6fcdd92a98dbeea32fb4cf0fe0940001390fc0b81e98d2fa6cae03dd38b3b786eede39e6eb2c3d3edc77a6f5c3fb54bd70b, 0x34e63674829001c0b81e98d2fa6eeb69c587a7e43829cfe07eae28c5c33b6684eeabe636d2d5e2f2dfa4797d37ae07512394f6e4f0c1bc5298a41480046a9eb14179001c0b81e98d2fa6eeb69f2f25f5bf3764aa636fba8c, 0xb0f2e5182b4ba003cb6f5d31bd046697d36dfb5d2f80b28d43390c4aa003753ff21800381703d31a5f4de9ff1da466890c2fadf9bb0d21dfabe3dcedf023bc00702e07a634be9bbad21c148594c60f6afe7f03eb86705f6, 0xce3f324e37f6c27de5067001e5b7aef4e07a634be91108c1dd2636c9080f676a466528cdb800f2dbd74c6f4119a5f4d95cd38b3961e9f6e3a452a97de33c2d829b774881501b8f7463ed83a5d9a0fbd460b416800352780, 0xf7133e71fb75c29663b0ed20f5a033800dcee1083907001c0b81e98d2fa6f4f9b7702925bf4472d25a400702e07a634be9bd3e5f4b6b7e892924db800f2dbd781e98de82334be9bd38b39b882b36ef01d185c40af05c8308, 0xe07a634be9bd3e5f5bb6a6e59a716705ce24f05da884328e8dcf1f51e6e99c59db1b2e404600004a03781703d31a5f4d95cde1bbb78e79bacdc409c87f1da4414f96de9bd779812c3e2307798d168883579b05e619cb4859, 0xdebc0b81e98d2fa6cae69c59d75961e9f90e07c1e97ae162138cbc0747a98be96d0b9c48a137e77b861242492b0db1d6da5c50cad1ad874a4233bbb9316800381e98d2fa6f4f97dd53a9b4e2ce118f01ce884604f0446000, 0xe05c0f4c697d37a7e43f8ed23616aea591dfe067317d8f683077800e05c0f4c697d37a716769f6fdae9dea48493c2c4219e702f002e71275acac7798e1de00381703d31a5f4de9fd4c948467777263bc00140de93bf6aef3, 0x8f63bcbeb7e6ec3491ad69c50b86afda648409400059e05c0f4c697d37a7dc0a0c4735a70c2e1abf699228ef0002d0a06f49dfaef6aef3e05c0f4c697d365734e2cebacdc4c68efd2084440a6078017024bc14321d040800, 0x29219c0071704a094006f0de39e5b880de05c0f4c697d37a7167025f23bd70f96e108e91e09e504a0001280de05c0f4c697d36573786eede39e6eb69c587a7db881390fe3b48867281bd379e1f9de2d191da531a2042cf80, 0x5a5c75f3f0ce1d4279f71ae217085a1111a5c5b89b7eb87c27b41d376aefac18df1dfaffbb63f3a4572c796e001c211495c001c54778ef001a59568ef001c57530d2001c1ef38b4001c5c40881000de5be94d102001bd376, 0x5ee322fcdab2dd8df24bb7668b476c53cdf7c40bd70e157be384f68e2db11cd16e001c18bd17a001c215717a00013850e1e1503fd45ef2dde82f7aef6b4abde89867de7880409e71916ad80c5f04b7e47757f0afbd3d1b32, 0xddfbc980c5f3cea2c540ff4163bb7d0252dd1d3c9c415ee322fcdaba5e637d1b325a54f38e98ee1c2d054000e0ca34c7000e14f84c680060317c270a1de7880540ff04bbd77b6fa1ddbcb77a0b517bd35d8570398c8f3da5, 0xb96830006f4d77bcf196f6deb4bcc6fa36654f0c71db1c646d265095a4f9c71800e0f310ed800de9aef79e32dedbd6fcdaba5e637d1b325a54f38e98ee1c2d0db800e11c556216e0002877a6bb09dbcf100570398cb7b6f5, 0x31afb44f8a776e8a610b34e22b44528a3db1c771cf0c66fcfafde84648b52fd0e3000e18518a3001c28528a5001c1ee5229001c28538a7001c284f89f001bd35def3c65bd7d1b32c6cfb44520cdf7c456918e4988440069a, 0x4530871cf1114a28d9bf1dd09c31b173ebf7971959b72b8eb051800e2fddcdb80009c2a050e1e52d74dd2b018bfbcf100252ddbd77b6fa1ddbd35d8570398cb79300b9a820f3c749d31057b8c8d7a6dcbdbcc1c68471be49, 0x146fb9e899882829788d82452e75ab0d2157c63b40a3001bdb7aef4e3af9f86509e344648d8d2716294001e709dbcf1061e2dca5ae0b018be096b06f4d77bdb190570398df24bb7669b637ddabdebbeb79300410fb44f8a7, 0xc3c5bb7d0ee52dbd35d8570398c8f3b01c6f925dbb34db1bec51ad1e208a7873ed6adbe055f16ed1c6051800143bd35def6de78c8270570398df24bb7669b637de1e52c79f1016e1916acbd8a8ba6e977aefa1dd73580cf4, 0xe35c6fb471ce18cab61b7ee3aaeb62711b64b4b883b3ac13d2e0f1f8108b4aebaa330845cabbc3e8785bd58821b604923d1454fb521000d3532115000e0c8a90880000e0219a998001c20ae95d0002877aef65ee13b79e20, 0x74bbcf1016edf43b82b81cc65734f3b01b565ec51fa3c6c90b8b6f8b87c3b88711418fb5f73d133d050528a300013850857147e8f1b6f5de8ccb0f2963cfbcf1016edecbdc645ab2f62a2e9ba560317c128ee039bbee6f18, 0x6ec34851ef65ee3235e8e309c2a30f296ba6e9580c5fde78801296edf43b82be32ddfbcae6bee48467877ebf14b8fe0a48d7a31d4e98783322d1cf15c1e763fbb1d24920038bc4448400050ef5decbdc6404e1518794b5d3, 0x9c2a30f296ba6e9779e202dc15c0e6f4ddf734f3fa3900ccb1b2497da2281453ca098e4ca36177c9546e24b3b6924006d5c738fd9bb49cd18a19cb6c6a3a192a800143bd77a332f47c5b7c70ee21c46e170ce7cdfbb45c3, 0xdecbdc643018be13b79e2004b878b76fa1dca5b7a6bb0ae073191e7e2cdfb7c768e1dc4388a49c6f925dbb345a3b629e6fbac09652117a2b83bf1f95c001a6ae4a59001c5b7c70ee21c45bf7686ec28c50ef5decbdc646bd, 0xc062f84e143bcf10025c3c5bb7aef6df43b94b0a8de9aec2b81cc65bbee69e75ee3205195ce31c6bb470c6fdc7788a496698db246ce664b4ab04f44988b4aeb97c7c3bf5fe3f1460036c53cdf62acbd24900028c50ef5, 0x6c599da4e286d8d474315c0018c37b3391c6000540a1de9aec276f3c418782b81cc65bdb7adcd3cec054b0ee2dd74dd28e31473a6d2daeab8320bdbd1a5e637d1b324754f38d716b8665e7a475d2828c007b6f6fe1aae0c8, 0xde9bd70f62015028fb67721785f9fa95cb46974508004bbc97a07b50d4974007556861b92e8005141b837000de9aef79e32dec0a29795c669b629e15c001bcf1061e0ae0737aef4ddfbcb1b648563b399963966ed87340e3, 0x147c979b743eabd4b9077aef9d43990a8e8bcd145f59e8f533b2288292e540cfaab5c28c000a1bfe13b77b018bf734f3ce98cc067ba27e6de738688a8001bbf78678cf60640c800e81ed4350a300013b795cd3cec0450ef3, 0xe8b45ba3a3751e003a223746e00399a8f51a00399a2644c0037a6f5ee49ec0004edde79f7bef0cf0968350a8e81c979b260ea40653d000e0973130000e66b0454000f0d9fc50dfff2613b793018be820f3a5dde7e5fcb50c, 0x1d1114228001ccd1c23800013bba6efe8bcd3acf3055ddebbe2ae00087755f21f664239077ae4bcdba1f5055a34799747ba7cd3b214955c003a270655aab400733e63d81568001429efcb3018be823ab226c20a1b9928d, 0xb9b9ffc30a34f5dd05e6f14f7e5d47a8b8ccdbf90face9bcc3d6bb9757cd3a07350d21a913607700178518004f743050f9609ddd0bf6f1de4dc580c5f411532c928fc23815dbaaee648e28b22851db270228f001d114728e, 0x411bd708e050abe5a863b79c457e8b754f18a279589c5860039968ee8fd40277742fdbc7790bc6e2286ffb018bf7350427b44de5a86611c0ae02713b70bcbf0afd16ea9e3144e1a058b04007442be57c000a1bffe4c276f2, 0xf5deacef8cd001ccbbf0cd50f747a8720e42ee747747eabd03bff301ee13bba6f1de42f050b018be79fca796a19052b02c44b1647d83365a8b6c0073186ab5000704960b100068ee8e13bba17ede3bc85e371142c062fdcd, 0x773d01da77f19bb05bb902de9bd7d730c3beea7d59dd19a00399287ba3d4390721773a3ba3f55e81dffbf7301eeed0277743cf73450dff5173a53f6f217828fc9ac1f6a969618cd5b7bcf7a632f36b11863cc828ea4811ca, 0x39643dd454f393747b29dff0bececd1285c200050b018bfe5a861ce5b600027774147af450dfff27734f3a8b9d29f866f34e60dbd70758debbda3379a19a000277743cf73450dff5173a53f73250fd43475d1e41d1f90f55, 0xe8fc87aaf30773d03da8f7efe9696241412473aa925019a000276f2e69d1798720ef5d1face8eec8a23a073672a70792f7ce7deacf3f742fc28d808cdac9bc45e0a1bffe4f79ef4ded8cbcda7b686c37cd25a7983a4a3414, 0x5c3deba0725e6c983a9019146000276ef1519ec50dffde5734f3f4d4a1d2945c2c9d2b8400704bda940000a31437ffc984eddfbc980c5f3cfdd37897e19b5913f2dbde7bd37aef60249ed70f9ae65df943f50d1d7479030c, 0xdc2a553d000e668b11600014228fb6796b13506ff84edde79f7bef0cf09e92d6f9150066fca605165edc4dd37987b3a2f32efc35066800de19ef3c6f20330b3a974ae6dd37a077a032000276ef3ce28c66ef7de19e12d0a8, 0x51719a6eb6fe43cc3d6bb9e69d016090228cb040004e19bdd0bf6f1de4dc451f6cb138520a0a1f2d50777b018be79eba5d351759344aaee64a1fa868eba3c8034f47e43cc3bcbb929a874b8740f5d704354fd45981e56a86, 0xd82ddeb05a75b737570f32e6bd179a73eeb3d1dda764511d00e0b95e6cb0400774de3bc9b8eefea1a3916720e8f8df24a86e61de5db9c051d3f4a32e100013866f744f49f8bf0a3ed96270a414143e5affb018bf7350454c, 0xe8f8df24f55e61de5db8ec38057d4fb8d9ee3a970800e89c194fa9f00013bba6f2b9a79fa2f34eb3d1f9868ee41debb274038670792f36a0ab840004e19bdd13d27e2fc28fb6589c2905050f96a837ff795cd3cec0560e7f, 0x60317ee6a08147db30a589f2d05066f744f49f960ae1cfe1aaa6740517c96337556de28c002c1152968270cdee89e93f17ede3bc9b88a1147db3cb541bffbbd80c5fb9a820f3d60b4f4326ea8ba99b0570f32ea1a3916720, 0xbff734f3f5275a16ce08162fe9ebd720a583db30a589828b84e0800dd51a170800dd53ad60800e7eec53d000dcfa480b016001cfe741c1000a282d85b001c83bd750e81ccb9b745e69d67a3f64510705ca8cd000286ff84e, 0x3823d4bf81e752c0bcb28f9fa3abd768943a7040004edde28ee6b01de42f3ba17e7ea33798170eaaa2c50dfff29e5fcb4146252b511f93a18a3ec6e7f51e00399a23446001ea3cab9ac48006f4deac3181000e80ed3bf0a1, 0x992b140028a0740e8006fce49c1562e9fd37a774c725e960eadcf27bba0e80028a0c4a3c000a314213b77ef260317ee6f746e22f0bf3f551633790faceabd37987ade4bd29d5f34381d039af7eecaed3477798763dfbfb8d, 0xf29e5fcb0a8828c49478c5f59d57a6f30e4a0e9c4f4a757cd3a02fcf273a79af7e44ca2f47003b57d1c7be7fef3530a597f0b64efa92c51ead2a34b22e038699278c14600383744648c9000733b14c9000704be4c8800704, 0x848e0400720eabcd4276f0cf7be73c0a31437ff77ef218a0e9c4afcf26898e0b22c1182d92380001ccd56324001bdf80b50c2ac8800629c58da0e08001437fc276efde4c062fdcd41079c519c1defc037861ecf00677ce7b, 0x1e119d9e6ca703e31c000009dbbf3c0a8de1be40c989e01bdc50f97f29053cb055bfec062fb0041079f9af20d1dc87aaf30e8fc979a740efee018906a139af6fcc0484350748781145e4fc55ac44c705c0ecaf18e0000731, 0x8297fc275cdde19e00cb80ba7198f6745e65df86a38000013b77e78151bc37c819e01bdc50f97f29053cb0551477fd80c5fb9a82145b80e7dd41da732e81d179a736eb3cc3a928f6240a04e3d5d21e06a65ac29953c7b74a, 0x773a3ba3f45eabd03bfbb4e60139c07742fdbc85e371143e5fca414bff73580dd38cd375faa7e5b6ddc817ae3bfeaddf1dd702061d497f5c282961e0461cb0c00735e41a3baaf30e8fc979a7400b6e780c381000287cbf94, 0x3ce9fab267ff2e82158aa576f8128b5ac51de0658b77001ccd52aa5000a1ee8f50e41c85dce8ee8fd17aaf40efe73a8ba2cc6f9256a3241fceddbbad4000a7c126406ee003a27061fc3f8007331fc3f800287ba3d4390721, 0x586a2d80c5f146287cb6f26e22f378eefea1c83981705a89fab267ff2fe5104377c0b8de40754a2d6b3c0a8d918ddc00750e41cc027380ee9bbd619c0de5a3ba3f79e42c062f8a3143e59b88bcde25f9459705a8877d74fd, 0xc098d99a818000139c0774de2ddf249e72fcb0d45b018be28c50f96de4dc45e6efea1c83981705a89fab2287ba3c85dcf40d1dd1effdcd458e3eba636b2d5040c31a5820600074471ee3c00733540e3c001e709ce03ba17e, 0xe6ac093f0925a8048000a1bfe13b795cd603e53cbc14701dd0bf018e65cd15773019b19a6eb6f5b60600004e701dd0bf6f1de42f1b88a1f2c28f77b018be820f3f50e41cc161a8b2e0b513f564cfeddf08e494320628b2a4, 0x1dcfbb0f16ede9aec2b81cc65bdb7aeef0514bcc6fa3900ccb1b0b4a798e5f6a4b6c29540c00014213b77ef260317ee69e7bfe28c0c6f3debbd80e05702587bcdf6c2b98805e3f9f265f9458cd3e3e6bd674d794ead49c14, 0xc41878b7296de9aec2be32dec79f8eef8e23c5b887180d9da114e36492cd04900060228409507b9be6c773ee09dbcf1061e2dca580e1e7e7dc6b8ff16e21be388818b5683036818000c062f84e025bcf1002514341ee6f9b, 0xba6e95e65447cfc46c16aae21c587df18b11c70f0bb312400180c5f09c04b79e2004a28683dcdf363b9f71e799f878b7296de9aec2b81cc65bdb7a818e19c74495f9b56b4a9798d030001808a102541ee6f9b1dcfb8276f3, 0x46a8d40069a1d63ac007152c258400715538a7000715520ab800092f28287cbc1402541c275cd517199d2dd352c9877870cecf9ef8eabadf1c478b710e304138e5887667845180014204a8384edebbdb0f79b52c0614597b, 0x8cd74dd28eb00028c50892f2de5fca05502541c276efde4c062fdcd410a5a25f00de06273c3a239d5337ce7b174b6f49e9003fb066ea0ba2eab94e22d919c61fe8d2e2c58475b7e1d08d63e2c30563a0007178c4b0c00708, 0xdf1c3b887117cf425bf768e3034b86376701b0dd58f302ae2dc0000df1c3b887116fdda38c0d2b85c339f5c33e0dd8dba5277c370ef7767167cc78b777000038bb7d6ee003852524a400074092f28287cbc1402541c275cd, 0x1d028c50892f2c04980c5f6008228b51bb58baaa8d5b534a6800715534a68007179c8df4007086f2de400067d3fbf1be9396f2de40069fdf85f4a6b766fa4e5be8001d028c50892f2c048273018be82344d4c74bb05c8000, 0xe0f32dcd000e11c555c2b8000c5b3f812df1c3b887117cf424275c3de4e00e267b72020488b7d6fdda38c14dde3bc377a0be19cf8f8092f2815450b00410a69fe82bab6db1b4e29dc2ba42fb985340038bc257300018b67f, 0xa1213ae1ef27007133db90102445df0dc3e03d1cf13de3053778379de3bbd058d21d028c50892f2fe502ad076008233fb16535b2b95e136d356c96ab88dee6a8ddac3700c1d1e11842184dc000e1418430800e1a125d1800, 0xdf1c3b887117cf42488b7dde3bc377a0be19cf9bf7681d028c49794143e5e0a796a0f734f3b01bf36aea0f935834335fd915b963c143120c217f02a9a5e5b85a76136d200316e2c6d4a68000126ecdfbb46f8e1dc4388be7, 0xa0e8236572bc277ccde781b593b94eb69000049c06f8e1dc4388be7a12dfbb47181a570b8673eb86dd9c80e814613b77ef23cec04e267b102445df0dc3bddd8dc5646d2748dc0000247c1bb04eb87bc9c01c4cf6e40408f4, 0x371c5b8df18e38e4ca46a4b4438284f1ae19c7788bb33c3621d106727ce48ea6c4d863d1d071021a5278fb018be820bd2a2b215356e90d00024aa0f8409dbbdc80eb0246e38b71be31c71c9948de482c740a3143e5fca055, 0x15e2bc0069abe2788000a31d0284497963cf7e5b484ede5bbc090eb4176acdc716b45c6070509720758f171af28155043fd056a8486e070bcba5cc10d00024850812a0e28c747963cf7e6a0f93a1813b796ef1d682ed5b90, 0xbdb29ea870748000518e814224bcb1e7bf3af4090eb371b138b5a2e3038284f1be39c6b8671de22eccf0d88720139d106727ce30eb3a5727bcb77a0bf2f41d80c5f410da486d163c56b0579b1f032c5e5bd90404340070a, 0xa12e40eb6efe37c71c9948d49c6b8671d1d028c50892f2de5fca50760317d041e7d7b7e486e9003ee924e070796f65d883e50c4340070a07c0f8007110c1c41d8800e1a18030000d20048759b8e2dc6850892f2fe502aa08, 0x673999b0e6ad77aff0390d00013b79012744dc4759b8e2d68b8c0e0a12e40eb71ae19c7788eef4163a050d070bcec702610d920e7c9ba44b0bf0023bd001c1edd3a4001c281c83900013b79012744dc4759b8e2d68b8c0e0, 0x44eda7c048c7aa0adb4800e1b839c80000243acdc716b45c6070509e37c738d70ce3bc45d99e1b11c436204ede5bbd05b901d024bca0a1f2f05283dcd3cee89c73710ce4f886bbd6241a4366044538da97c696694f31ded8, 0xe341a78671de23c4036609c0e13b796ef41628449796cf68a71b6f1a5faff04334a799114e34477af040069abd0ef4001e71463a18090dac99fc090eb371c5b8c76814224bcb797f2813b79208720dc762ef0a19be6ba592, 0xc21bc764839f26e912c2fc008da4001e71463a18090dac8048759b8e2dc6b8671de23c40276f2dde82c49794143e5e0a5076241b1b4e044538d9e0ee17c2cd371d3c12400370ee27c2000f38a31d0c0486d640243acdc716, 0xe019e0dfb8c1bce55e09c10060dd7e5ae544aa28d892001c21542a800013b793696e3bc37c8920243acdc716e35c338ef1814341c1ca58f26f04000a10243acdc716e35c338e89276217b88f1809dbcb77a0b1d141f3de04, 0x748dc5406f7ac8c687400012404850bb10c1c778870ce27c69daf16e12df851800024284276efde4c01041e760228c740eb4166e38b6c4e3168b8d71be3838386393a13c7788bb33c362086d64cfec584905e762da5b8ef7, 0xe3bc45d99e760358116a5fb4f7f0bd10d001bdc75ed21d60037bf00da6d276a0eb00004b880a1a0e13ae69e7f273b074296897bdf803a263482ba42dbd7b62145ae02083a000012e202868384eddfbcae69e76033a545a0b, 0x3cec04c4ba2ba75d145a0b45b6a4dc000025cfb866f8e3bc4788092779c25dd992a4be5050f97829e5a8384e60317ee6a0852d12f7bf001d6627a453521b9fd8d54c8d4a2c8246621a0000973ee19be38b718ece249de72c, 0xf27c62d171f44fda38e3bc776eccc93a11d03d1bd20a000287cdf96124048276f20bebf39f70cecfc777c3bcd87c478b72ce13c41d9f18b44eecc93a11e8de8745410720dc869b8ee8dc778e04c21b248680002413b77ef2, 0x41ba35b9e8a6aed8308a0a0018d31cb37d11a29b9e8d414d8505000679b2b09358414000490126fdbe384f0ee21c4789bb521a0005190d14600086a0adc2434000a1f362480950721a00c02061e3bbe388d82073c5b886c3, 0x278df000525d95aef43a0a5b6b81ac68ac74dc99bb57d1b845b0366ca5813086266f8da400687d10dcf46b58255849ac00068bb3d70000df7bf96dadb001bff6ff014bedc702610696b6c00653dc097c006cad0fa231a20a, 0x779c71d9ef23cec077bf00e902fa862271d1506b031a0d382540000e1a2f85f00070dba85f2808942f8006f68caf7cbc6efde4df378189df2ccd73eb2278df0006f68caf7cbc055de5dd1b8ef1c09841432e9d92ccb59369, 0xe19c7788892e31da1ddf10324e847a37ae3eef38e3b314341c276f2501dd1b8ef1c0984364adaf263a113a80000139be0a314204a83ef6f2fe520a312f2c4378b5a2e37b0f8d70ce3bc4449718ed0eef881927423d1bd71f, 0xde2893026070d8fb414560bf28aa8628b74b37474000e90dff80224001bd80910de2d68b8dec3e35c338ef11125c63b43bbe20649d08f46f5c7dde71c76628683f931d089074000e0c89112000dec04886f16b45c6f61f1a, 0xe2d68b8dec3e35c338ef11125c63b43bbe20649d08f4410a2c33e89a98e9760a80000139400e8de1be474000dec139be2800083a2a08a314204a83f97f290518979621bc5b8d70ce3bc47885b2de5734f3b01ee8dc54b16e, 0x244378b5a2e37b0f8d70ce3bc4449718ed0eef881927423d1bd2ba811c7c518a1a0e13b77f7452ca02e9b0174a060bdb2a798ea87da22b1006000794143e5e0a012a0e13ae6c66ba6e958080060317c27012ee80954b10d, 0xed1c6f8e3b3de19ec5f22714387bcb6ef3ce6e180d414176b8508001d02480910de2dc6b8671de23c438fbbce37c638e3b314613b79768031bc33d8be4adb8450d07c3de5fca414625bdcbd028c10f04006f0df2a00000e8, 0x1c195f1e700013b778120319e05d61ef28820518a18970807409221bc5b8d70ce3bc478871f779c6f8c71c767bcbb46f0cf62f92b6e1e000ad5be1a370001e081221bc5b8c04e030a0051892e35c338ef11e21c7dde6f2, 0xeabd37983abe4bcd39af40efda3ba38f75889680c7b508a001450450300010430009dbcb7781212428c86f16e31c6b8df68e39c338ef11e20ecf8fbbc1d00637861e5019efca0be4ac89f708a18966e29052157879f15012, 0xe41d4399734ef5d17acf47ec9d039b752ef83dba8954329ececd128142003dbf86b46248000124f722c2704e001db13def6debbd379845e41deba810fe81ccaa7f25e6dd17a97591edd44ca3bb3065192d041686138007ac, 0x244a4d3f0a1a9e43c661b8a8e0fc508006e8d04a212b3700016ba2025600379e20bffbcb0f0cd179e6de636fdde3a06649b03f530868cc00090c8690d001a6775a0621a0039f8cc1980024dc6e1463a00024325628c007b6, 0xed89ef79e20c3dbdb7aef4ddfbc866c0ee43eb3aaf4de61eb5dcbabe68703daf35efdd97db818d1cb107b8cc0009efb6092f6fe1b79f7ae81c95a18a1142000096f3c417ff7961e19a2f3cdbcc6dfc80bf01cdedbd77a0e4, 0xb323300073ee41d379aa87d1cecf79e32ded53dd4a041ec5fd5f0002b9db13def3c4187b7b6f5de9bbf791f119b038667aceabd379825a0d4eaf92f343808239af7eeca9fb470f7b5cb13db8cc00004945970a328200015c, 0x6938a0513d779a28c66000db1bed6b8002b89efb604e124287d674d756c0baaf25e80ed39af30e69c8747747efeea7dbfb5f5be6efff86f6dbcf1017ec3dbc85e057c65bd8662be408fc1e639e2fe728c97ab3bfeb892102, 0x1cfdf4be9001baa8f3e900004b92f40768eaf9afad4f774a8cb0243aea7d730102deade0800e7f20580800024976d75194fcc000015ced89ef7a6bb0afbcf196f609dedc91092bffe6c50f55e4bed4548cc5aecd31b648, 0x7fe0033f87f62d3741ebc100090c1e83d0000486615ced89ef79e20c3d8cb7b6f5ddfbc9459f119bc87d6755e9bcc392babe68703a0735efdd95da68e237de7bf8f72fee358028cf50f073fb160d57e1813a9408889f4b00, 0xde7880bf76cc3dbc85e27bdedbd4ae0ccf34c01ffdff8494473fb164bbea2fc28c1980037b6f564a46ea7f7e287090003f0f36f06d1a8cf50ffdff8007fe07e6fcee0b30526ebff00090cd3c14001576fc059321376776af, 0x8250480027bde78830f6efde47c4668ff95beb3aaf4de603b3a573438016fb2f52ef23d5c6c2c0000498b07fcfe33379e202fd87b790bc4f7bdb7ae02f340f5fa9f11ff4753f425000a33d415c6000033fb16bf057000012, 0xc405fb0f6f21789ec0e6f6debbd212b258490b1e8bf51c1c83bd75021fdf3a0732a9fc979b743e8bcd1a1f52e8fd907b7512a8653d9bbb2729a0a30e00001ffc37ace9bcc1d5f34e6ae07bf412d1cef87026b58838000731, 0xde42f13d857039bbfc307f1c10b1459f119a3ff90faceabcc13f734380f73b28ecef2e36780ea64bd482d8e0000fd616745e650491942c001ccd19232001d1e08a31858003a2231462003a3411822003b63000ffe18666f3, 0xea09edfac2c82510535c44000a2a20c41001bf379ef4e29cbeea981882003b627bde78830f6efde4a2cf88cde43eb3aaf4de61c967874a757cd0e074064bcd7bf7650b7a3bbc8f7ea4e347ac35000048666f3c405fbb661e, 0xe42ee61a8e0de7880bf76cc3dbc85e27bd7615c0e632dedbd777c4a125104d4c4f188b5d9a1fcc91b39990aa94165b498aa0018daccfa34d78de27800d1dd1f7a6bbde78cb7b165c6d173d1a32c6f128007442ca59400732, 0x70216ddf75273c3d5c6c44d5f12855092b466a5463dc4fd366847804e88e2278aa001c125ac4f000dbf90faceabd37d6f25757d039ab81205a39df7ae3be6a400012de9d4390730283a93a6f4a64a3d5c968e702ef943dd1, 0x8bb110007332cc598007062c85900001286a380666f3c405fb0f6f21789ec2b81ce642aa88c2c8942a800012efdccba868e50f74790721773d1faaf30e803dfa6f4aef30d4700ccde7880bf76cc3dbc85e27b0ae07192c24, 0x2a8219edfb37c14548337430c2a80068f709bb3496ed30e98a7158d30c618006ed709a3e7359230e61c0074681f03c007461582b0007466cad9400745e8ea239a730ef5d039b395d1d0b0b21665af1119a231c6d17400731]
private def sub_c_0_4 : List Nat := [0x28935070000d5e1fe0a5a3519ea2770ac000048666f3c405fbb661ede42f13def4d7615c0e632dedbd470435155d179a759e8fcc347288e41deb9f764ef9d039b75272b17449511509090a1b65a9eb5c7b33415865fa8c0f, 0x1cc98a96c6ca000097a85182a8666f3c405fbb661ede42f13de32de8fd8704ed9dc9f8c842abf021842906309cf931072c984180028a30e988006fcd3e1c058738b70ed392bbf30e003833b03080039998420c001ba341, 0xea1a3b90381eaaef87626b5889ac00012199bcf1017ec3dbc85e3f50b22a9fcf6c4f7bd35d8570398cb7b28c20c07ed2365760cd04364880e5aca27598546a53f5f720c0036c184760001b2e8e513d1cb5b65001d10b596b, 0x4d7047995d1ea1c8390f557723b3a07b5588ed1343a9f56ef93331c5af8d99a0aa001ccf96c11001cc61ba6b0001ffc33d14d7d179a747823cc1441cbe41deb9f77ce81cd874b9528dced339c9ba23a40007ff0cf4799412, 0x81ded79af651d8ed347779efee367ea6b1d5ebba93ad3beaf9df31cc6d0ed9a266db1bec550000249efb60aa158248666f3c405fb0f6f2179bd35d8570398cb7b6f57fefd5e8f9ac0441ad1ce94fc3a4bff5940a72d02745, 0x89574790747859c87aa8ff7729fba077f4d6ac51945c1540005e7348bbcc0668e9000048666f3c405fbb661ede42f13def4d7615c0e632dedbd777892154a2cf88cd1ff74b90faceabd379827e601097d6bb9757cd0e03dc, 0x4fc3fc0028cf513b876000155bcf1061eddfbc866f21f59d57a6f30f5aee5d5f34381d039ab02efdd95da68eef23dfbfb8d752c07d59dd02deb87480002433379e202fd87b790bcde9aec2b81cc65bd8550e9e64a1fa868e, 0x358370a30a1001db2ffeaf8283b37aef6f35e6d3def3c64a1fa868e89574790302e8fc87aaf4de61de7a2bb9e95dfba03b41efdfdd48fff56e558081e2fe16dcf7b53566b21dac4f6c3fc000123ba72bd748b83640bdba93, 0x811da066000cf8e9455000025bd35def3c418782b81cc65bdb7aef24f62f3b617e1982aafff9b1d2fe5f86af829e69e60ec1ffccb9af45e691779f759e8fcc1da30d143d03b248be4bcd8879cb687d4aa7ba81ec727a8dd1, 0x754cd18ce48d9cccb1fa4b499a51a083e7b0418003ee795ed87f80014341f7a6f525c3bb79e20dedbbd4597b7e02a9e65447cfaab88f16e21c638d71fe1c3ef8e32a199621d9baa3c2781de0e9001c755d6f8e23c5b88718, 0xe23c43870cc088ba0f8ae8001c5e0f9f1001c282204400141c975ab0fe41a84abaa896c87fa0c0da418000120ffe1a8392ed76f9f55711e2dc4114f18e35c7f8706ced1c70663ee1fe8f5d98fbb10785de3bb4d27818d2d7, 0xe2aa794f000c0d849a6c08001c342184300028586d095756cb8670e757c439671376ac70007b7de587850a4ade9bd4970ee039bcdf3eaae236cb8b710e31c3bb43bb324e857422a6042a94597b7e0c340069abd8c0800012, 0x5165edf831c001bd77b2f7f6f41f7a12ede78ca84abaa896cb87312e2010f1b7a3668b4608a5983e0037a6bbdebbcf6c6fb1158dbd1e376a829f1cc110019271bc08caccdf2eb62cb8a79b0e3e69b861b6354d06d5000708, 0xde78cb7b2baa89c33870ffe7dc4021e3684be8c3598d86a00383deb84a0020a07fd5e28683ef2c3c92b79e20ddea177a6f525c3b82b81cdededc762f763907df3eaae236cb8b710e31c3b8e3b33c36207db120888a9810aa, 0xc3c92b79e20ddea177a6f525c3b82b81cc65bd88328cf50c721abe7d55c478b710e31c71d9c377dc3fc2ca631f75b2c42f73c2c373fb16ace418002434c698c00711e21c3822637605e8c3663686e00283ef4dea4b8776bb, 0xde9bd4970eede6aeaa270ce34eaf8b71c6ec7c07a3081fec34b3fb6484c34000ff61a59d86800e2a59cb3800e2ef8d86800e1dbd35def3c65bdb7a828a5e6356bfa3665201846361698e5f6a4b6c2955840001d228683ef2, 0x7dacddb0e684aa38d25addcbe931d02de1d2001a2af95ba9316e8007cfaab8b718ed1c4788507638816c40fb1ffabe0a16315616531ce07c6003841632c6000093e7e23c43870ccd55c5b8c7683e28cf5f8ab638000dbd07, 0x1d8c34007166fdda283ef4dea4b8776f36103ff57c142ce9082ca639c0c200028b2f6f3083000de587850a4ade788377a85de9bd4970eed7615c0e632dec6dc7490661af9f55711e2db11f1828a5e6356bfa36652031b639, 0x5756ad0606d6100037961e14292b79e20ddea177a6f525c3b82b81ca0e3a761f1becf60869716e7dc75f3a526fcdd8f85c3e3f513b4710b84ef8ef0dceec06dbb93920cc2186c351ff6ad0606d1d200283eaf0ff052d5c1f, 0x33c3a77961e49588377a85de9bd4970ee0ae07035a8b2f6fc05510623707d063edc6cc37d1b3419104568a590d6003db84361b07c0070798ec34002bae1dc438673ede9aef79e32decc2021e3684be8c3598d0d600284db2, 0xc3c92b106ef50bbd37a92e1dcb460ddab2f704400012cffe183fb167a8fb81ed445a20035ded8e19c6b8b37eed1c3b8812ef6c321212d16ab7071cb544b200379e32dec2855d70ce35c5ae1f0ee21c4e84db26fdc25dab80, 0xaf8dbd1e326689678671ae2d70f875c2e21c4dbf70976ae00aa99e6ec4648db0d1544e49bb7772486e089c6abd34545c35001e44e36f638c0000906bde78cb7b0a1575c338d716b87c3b88713a136c9bf70976ae00cf6f2, 0xa136cb79e20ddea150606bc65bd95d70ce35c5ae1f0ee21c4dbf70976ae00cf0e9de9bd4970ee0af8dbd1b344b30d5890ff38c1fed5a8b20d34455259001bbf79ef4debbd80e61e1423bb106f250a92874aba0d7426d920c, 0xde587925620ddea177a6f525c3bb5d8574b30d56bb34894bdd68c11b574454597b656639f83c8b822a9df6941b876d2c800e1af21e40000256b86418eb83a51a0c90894000d6b567f50d4006ea7f4fe80001cde587850a4a, 0xe22dfb84bb570170c454358ba0000911b66863b1b648d9c458edc90154dd1a0c4aaf0a2c2cd7f8b8000a2411894001ba3419ab044000120d7bcf196f6142aeb8671ae2d70f87710e27426d937ee12ed5c019eed0ddb9f0e9, 0x7f3abe31000024967dba8c0d7bcf196f6142aeb8671ae2d70f87710e27426d937ee12ed5c019e1d3bcb0f24ac41bbd42ef4dea4b8776bb0ae07168bd4a2246e2e6d8df717612b0d5165ec553f08be0038671ae2dc3b88713, 0x142aeb8671ae2d70f87710e27426d937ee12ed5c019e1d3bcb0f24ac41bbd42ef4dea4b8776bb0ae07035a59519edfd445f38cc0231425bef74a1a81f5af3ba2e4141fe1ac006f3c41bbf7961e142a177a6f525ca2cbdced, 0xc41bbf7961e50a3b874abae1c71aaf0aa495697196f6e19c6b8b5c3e21c4e84db26fdc25dab8033c15d9a18e169a441497c97fa4014800e2e5f0be0004860a414800e2e0a414800b87b637dd3c2f4591fd259001bcf196f6, 0xdd8e0f739e639a6147ec7519e396698cf000e1375e9961e81aa0206001a692da5b001c344f09e0000495d70ce35c59bf7685a34e1179673e29090e97c7f4b440041c7f5735fd0006fcfe9f717c45e0038422f2f800050ef3, 0x50fb44f6396c2955258b401a96cdc013052001030e502604c00384dd7a3f49383d32798e69851a14fca39d13d335472800d33badc26ecd1fa4b76b83dce798e69851fa400c40cf34d1ec680e69a83400068f709a6775e92, 0x6698db246ce052a2cbdbf01544188d9163b6f6c72bd00520038315e1ca0037aef403815f7b6f3c65aec5092e575c338d716b87c3b88713a136c9bf70976ae00cf06b4b2cd31b648d9ccca2e8e9de5879250eec41bbc14ad1, 0xc91b39990e6496b75263ad682780ea0fd1cc00383d301fa000973970d6fe4b1962c7e39800028a5efb52a86b001bcb0f0a1495bd37a92e1ddaec2b81cde78cb7b5095756cb8670ee35c438b7136fd70f84bb570067835a59, 0x52f9f55716e31da37a6f525c3bb5da8b2f639b6c249a7816531bf9d5f052700e600028414be7e23c43870cce3fbcf106aae2dc6b77b2a754a2c776f4dea4b8bdbf0b05c638e3b3727b0f7961e494a142b81cc65bd99a636, 0x6698db246ce1420a5f38e9de587925620ddea177a6f525c3b98e2f73fc322d282531d6a74a03e7b051c003e7d55c5b8c711e201fc363ee47a8cc800007cfaab8b718ed1b6124d3c466c711eaf7d5e1fe0a5f61d83f4000a1, 0xc904036733228e0a0af639becd856906b49892c73000142f9f556c4e2dc477961e495bcf106ef50bbd35d857039bdb7a8440514bf1bad7f46cca40636c72cddb0e684aa38d25addcbe931d02de2bc0000901c0afbdb79e32, 0xfec59f703d28e0037b6f3c64cd0508297cfc4474ef2c3c92b106ef50a15ee918e499789a082528e00388f1086e1b2d590000028414be7b05b0f888e9de5879256f3c41bbd42ef4dea4b8776bb0ae073196f61cc3f59a636, 0x242ab8b718ed1c438771fb4492a4a22a438751bd3bc1e89a9d08ab35662000012f6e3217bad2a23704c7185001e183f86c7a257800057dedbcf19334c6c398508297ce3a77961e49588377a85de9bd4970ee038400a3e7f, 0x9fa4d9bd0ad3e8469c938c2a0620000e61420a5f3d82e23aab8b718e38ecf8870e199c7f8d6c3b643a77961e495bcf106ef50bbd37a92e1dc15c0e632deccd31b648d9c51d4597b654fc1d50aa2bc615153ed7f2620a3800, 0xb8831c63800d3431c638000258ddaa6396aa29cf89cd001bd35d947db1bec730a1052f9ec1711d55c5b8c71c766e4fb4710e1dc7ed16c3d896cb7961e495bd4970eede78800e632dedbbdab0abf6c9a5de3ad3c29aac422a, 0x1cc0a5f3f11de788377ef2c3ca15250573108a546636f4651f7a6f525c3b863a8b2f6fc0638000240731be49de9aef6c0a1052f9f88f10e1c33074ef2c3c92b79e20ddea177a92e1ddbdaaf2f739a7c5deb4d04ad04dc013, 0x6a87371caf76ab7dd1e81f8283b0638003a2ef7489e9000620508e6052f9f88ef3c41bbf7961e50a9282ba29f6e31c5530d5198dbd1ef4d7651f6c710e1c332d96f525c0737b46220cbdc8a9cd3a27980069a98a744000a1, 0x7cfc477961e495bcf106ef50bbd35d857038398a3ed8df631c45636453e8c2263718e0037a6bb28fb60730a1052f9f88f10e1c33355716b643a77961e495bcf106ef50bbd497057039bd8c4636453e8d4663718e2a8f31e9, 0x9fa379bd3ad3e81ac006f4d762842bef6de78c80e620ddfbcb0f2854940a5f38e6f478d8452d77dbbd640332b05b0f556c4e2dc441463966ed873406b1c692f2fadd498b7dd006b001c44c6e37a5e228222291cc00050829, 0x27c379bd3ad3e8400000121420a5f3eaad896cb7aef4b05c5b8c71c72631cceb8c2afc45d9f10e1c3338ff1ad863a77961e495bcf106ef50a3bb5d8570398cb7b0e6f46ccb1b23a114fb56b86b201444c2b2a40a8a9d5588, 0xe22ecf8870ee3fb0f7961e495bcf100570398cb7b6ef6698db246ce664c69a4bbbc50785a8b6a6d9620a38de72eeb525add30a00342e8667251c000127cf60b88eaae2dc638e3b3e21c386671fe35b0ee9511654815d5588, 0x71855fb46c3e223a77961e495bcf106ef50a4b8776bb0ae0737b100cfec581e8ab30bb637db56c6c8a7d1b005c98dd7bba05d0070000a11dc1af7a6f525c0a5f3eaae2dc63b40e962d9fc1e8abd896cac171c72631cceb8c, 0xdebbdb0f6201423b8972854943a414be7d55c46c15b2e2db13886c3e31c6b8ff0ee38331c9bb318e55cceb8c0d60718e2f740b696c432a27c379d537a75a7d00e0000d628414be7d55b12d96f5de960b8b718e38e4c6399d, 0xd1a15c00613c34d6f0db3ac4981712b4e5341ac006f48caf7cbc6b40afacc9e05700183743e88cfad85b868ad1ace692e1b6b8d6f2666d5c0b4f1d7480ae00014f20e600a40070cecfbe1c9f16e39c6014800ddfbcb79ef4, 0x2fcdc50e8e9901eb9af90002c4dfd5b01752c42d4e94f095065fdbdea8dab39185001ccddc100001a43c0781acc3a4000124d631c007335362ec0028a1762840060d6e1ad77a4657be5e35a057d664f343e88cfba29b086b, 0xe2f0bd1e800e142544a8001a4a70120d73cc818007178167980071531062000696584620001626e06f814734142c939af20efd8171bc1250fa3b90f55e9acf45da8b2e0702e8f47773de7a03b4efe3dc63b8da9c7b7796f0, 0x50cde9612d111c8716e98500004a1041b13eb74001405abe4668ad100088070ac2001bcb78371536001e89d119c9ac0070ce3b6c9de9e9d23e3bcb063154f3bdb7867e55fe8625b000255a22553cc510f30000248f52a800, 0x2889ac000125bcb780073185cb7800029e69e3831a6b5ba00398c0a4d600309cb7c1a0a77a05730a61400370050588c28ef1a462386206e3bbe066711b65b10f3710c938dd2df1f5161d9953aa4d62aaf76f2de0a6e7ea96, 0xcffe19aa5fd93039ddc000486f1daa000024c3d1028bbdd260670e48f71b557b3d0015397430f0008242c22012989e6cae8001c8390fad773cd747747053cd3aaf40eff8dd6ea6b150258122df5ba003825e95be0016f26b, 0x86a002a3d4ccff0bc00094c4f53a68c2e001a67759fa3f40011005841334205800c29506c4bb88140000930f67aee3cb3c7931ed867786f6efeab03747700024f547f0cfe80067c1cfa2f44bc70000499eb0f41216110538, 0x9a0abcc00c8abb2633fe902254e23da8b8c400009538cfec5afbdf85e317c00140f2502cfd42e86b1700001286aa2ef73a719c44a33437d5fe03c0cd086a00236c66d5f0dc006e7dd6448890000250bf48f9674e39f3e55e, 0x251e617dee904002361268f32040001293126872479001e5c84c69f3d1fe3600048636234800c29172340000246e187c0a8b917fcbf96770cf5e3e947f50280030f4121611045c8bf7b99ec648be00317d898c519000012, 0x288d05ba094a9d89e6acc50012c2624b38f37ba62000f2e44a5f4c400004a59dee74e51086eae96b2f800540a7ec0e5a8000254e29fe7f966003cbf9695d2c00048190521e570006e8d0486c9bd21e03c0d61f2c04e43800, 0x1c8390fad773cd747747053cd3aaf40efeb743b4c8ee8625a20964d6b740028b8151a2f74c47a389fdb3f599000390029e68b75a20bbc94200597748151a26254e98a253138e998eb7c170a8824b74006910c6f6663800, 0xe6ba3b90755e43eb5dcf47efdd007bf7f769de7a6fac5161da64c12990ea5b04cb1830561c94e71a058a7000f5ac07d59dd02deb80b0000250e61c800e630e61c800e630560a800cf59ed69ccb0000a79a28b0ecca6094c9, 0xf5aee79ae8ee8e0a79a755e81dfd9787c8721f0003820f81f0006f4d497ce5191283c00121a1542a0034ca1542a00343ef2ee99ee65e78500625b90c1c7b0e59b20282abf01d20200004a0ac15001cc60f415001a1c14f34, 0xd664f343e8829c80a054689893144a62742a3a60f151426e340b3a90f90e548f8d62d39c3e00002552273800a2947148a91001c1948a910013110ad4e301e5d97c39000cbe4deaf24449a3332f00126e3692665e00390721, 0x1c344c8990019371e3499d00037560a8700000941e83c0038bc3883c0038bc1382600302e3766ca4400185c266fb5acb7c1a0a4b1028de9195ef978e68c939af20e43eb3aaf4defda3bd6bb9e8fd03bcbb4efe3dd6eeb4, 0xb104e89f0de6f4e54fa3aa66130084c8a230fa258afc590003753e87d0003832c8590003842c859000343e88c7181869291174d8209c1ec7ba28dfd4e688cd9acb73719bcbba67b8719310fce8133621a293a27c479f64eb, 0x5abe466042e86b3b0002090b0880a02d5f2334260000ee99e245000d0fa238671de23c438ff6705234b8c71c767be3625b2d863315d5a2c0c2e9b041383da294597037e6f2a71ba896b21c66f2ee99ee65b8edee87c74aa2, 0x67ab20004c467b506c4bb867a002621b867b17fcb33d00004a6245ff2eee19ee947f4f1d9e8009d80a46905512989d0ab0fa9d04c3b0e99e0ff55be6e72199337b4c9e200290c975f848a364ef9e0000093d49de000fd140, 0x190abc891173351da78800d1e668cd0004860527580048653ca7800d3420c41800e15c345f8bf0018e3030291a53b19ed4e8262eba9a919e317c0070cdf1b138edb2198ae877e38c0c6f8149620513ada72c8ea722a764f1, 0xb65b116445fde5dd33db8e915bdc5faa210704e0f17037e6f0a444b43ee3074d882753d96af91abdb17cbafc9621f0000e99ec6e01a31701b3de7b0000259fd8ed489ee0037a4f0be653e75e2fb133c6694f600162717f97, 0x7a33b4bd81fb586140070cdf1b138edb205234b8c768575e462e44bddfbcbc9774cf7229c76f717e87d68883d8b620b81bf1d35797e38cf2e4ea588830000a4b1028de98365be1337c6143e0ef1a5c338c71d575be066768, 0x281e4a2fc0b3f4de4338f4742648da3bb3c362096497998476360af9ed2c68092c000f65e5820a0200248e90a3745bc6cf600090c8e91d001a6a664cc00028ca7ceb9a517c00649c6ed1964000f23170a02d19d22a9467b7, 0xf245007fbeef2e16531d049c007e82000dd561a82000de9e462e6f00cede777b70590a6d79480311c76d95a2de4a85af92c37d8a68192d6bd330960006d8dab39d03001e462e6ef311bc1b871de23c42d9718ed1be15d5a2, 0x1427b77817e536b217941243b20145970381eb8800e9abce349bcb1f2e4b0006f4f231737787c5420a4b10281a5c33b3c4be3168b8eef8d87da38e711e20ecc41ef0536620c28671e8e84c912cc506f68208e5f8e9041800, 0x2c40a37a1fa281e4bc8c5cde420f9a324e6bc8390f55efda3bd6bb9e8fd03bf8f7259dd33da02033e2cfff8a5f83fc8950422f27c4180002527e4f800f6fe1bdb62ff2f626ae504001a64ff9ff001a3ba3f79e69bbf79370, 0xcf74220ab36c7a9adb0366677ebfd865ba3cf6cafe43a61e294aa2688457c004618859a933268f5710800746885108005895b53be7cfb7a600039fdc7a3c0017e03aa100004a019a0a0017975366cd1b1ba020001f150829, 0xf5aee79ae8ee8e0a79a755e81dfd92083542588146f4e01884402dd4042a28295f81510bc55897133be460e4a6000075f00defa397e29582b497a433644d4d71ea6bda0d999dfb088547b21bdb88400054080defa3ba3ef2, 0xa61dd205094c4e856a75399e06fb14d4852b8ad5536bc094c000744554aa8005469195200062f989e5c8958955f44aaf6aea8c0026254598800317d8985d514000e4a6c3a5e8877a720033e0e7bdc3a69b0000f9bf790721, 0x5165c0e04fd1d32c717d892584b0000282c50b29c800d1cbf14ac1544d0e7796f02fca6c5e2f58720037a627a9d0e710b7014304a1c800815e7e9ccc87eb0e6af7b6b133be1c800e41c87d6bb9e8020c3e2a1052588146f4, 0x20c3e2a1052588146f4e68c939af20e43d57bf68ef5aee7a3f40efe3de981ed8724b205627a9d51aa4690a9b44aff92c001e03c08e4a6d366336afa9a000f6e8ee8fde5922a12c40a3796efde1bc4bf29b1788769cfae, 0xc0439283c6db0600276552ab760c0001291780bdb0e424541cd346ea186867355b001bb77668f9bf374d31a60018bec4c64ad639ea90008734c2a8800412161102e8de512d254d97454c00054ede5bbd05c39001c215eabd, 0xc526fac1d8b7faadf3758300162ac4f97a24c4f3fd8b00004a4648b1c9628000129d88802c209aa360cb8d866fd22d1e552b060038423c478000091221c9e19459bba7141fcbc6eb0c003841712e2000094ecb062aa3248b, 0x1cf66a4762ff2e7228a67fa7098593070c26a9c00243028050002a7028050001098d3e7a8a5b49b541ea09a19bf3528659a001a4749e9423a44a59690f01e06b0d99000af15ee29b180037a055ddf88700cec2dc9295ee28, 0xa4243675d4ca2d6d145deea83bc9d2d614954337b98934c8b4be7186fdc59d2800440052d7800025bd290a200b0826a8d9ab0d54a4c48e24d68400521412161106f4b34a9e47464b34000096f49808800a2090b02a9fb0e1, 0x1bd3ba58cb333b2a66271548f1bf171b428802c209b5f192dbdb7001666471228d3e7a0b4da8296dc00012a42e9c86da100004b7a599b424350adaf74ee96f767f85f4e3cb54c00004a8979791839245c98f03e03cb507, 0xa5ef72e0800025bd2e0e909196273ff976264493224a05f6eb7be21a425e8c410dc1020248828db6a72156da7b771c00012de944bcbc8cf01e047249874b6eb790e7cf97bab35c1000928f3e21c54af2dd00005e0bb115b9, 0xb33bdd32768b912454e29e45b161edefbe02c89ab61adbc7077f6fac1372400690f01e06aedb4f2de128b56145b7200001274e3388946686fabfc04dfb8e000096f4b839ff4848cc5f627cb8c86274e2e3ef2c4580ef702e, 0x1a48edc9bba036370ef7764760038c2c3e2c8d5bf5c9001c594ec02b820038bc3d87a000096f4b827e8a02d5f230d7796ef4940bedd20b3139e1d13f09a371ee4f18e2dbe38626185fe37cb5d7b4da43cf4eb92f0d4006f4, 0xed1c71bf7162e3c6e013932d10d40002b2ddc60697166fcdd8f86f8b868f38670e587cfb885c2468eaddd01b1b877bbb5ca001bd02abfd56f83f0d24a05e0af10a0b3110f6e0b7e6ec7c37c5c3ed1c3387718b93cfb885c2, 0x980161105cbc45734c45cb00183f0182ce03736e68000b0882e637eed08f161dcd001c58b8c02b980037a24ae018855ba0bc340adfb5ca15572c000127a4390c5c98b940037a05586aff51df00e565b92502bc440ba1edca, 0xb9b740555ee1ce4998bbf6cffa40ddd38a0fe5e375cd00004ae55869318bec4c62ba0000097019808242c22013b735ee0ce1c961a3daaf8db8bec4c62b9a001048584402aaf70e762f36439171e7dbe3865cd001bd02abfd, 0xb9600317d89f2f5a5467a8b696995131662772c0001286b6264648b1c90d4005219d76d3c0c8cf2f44989e7f86a000095b9de90d510058412052605cbb9a92add621416a9e3249891c4880a00002530104858441bcb07e03, 0x2f403704028b9ba40725167b0a71edefbb9a0037a2d1b972302cf97b9b4480fdcd000049326f49b2fdbc0dcdba14861ad99918434bd491c5f627cbe08538320146fb7b0f6ee680056e0af0d5d00005016acdfb9a002e5c8c, 0x727c5b8dac30000521cd30b73bd02aa4ab75c03109883d773713a155a3485fedd0bacb0ee0f686fd73400080e01bdf7a055745735fedd0bacb0ee0f686fd734006f40aaff6e8235b82dfaeb000025bd168a64b334861a90d, 0x12989d0a988e02b4561d21578af714814000b4707e03e03bc82abfd56e0b31472b57ab0fc0236468e677c5c3e1c5ab883d2e2649a4762fb135c161800e0c5a8b5000d89731cc9687320038323646c00161bf6ed1c70b437e, 0xe07a634be9bd38b3b4f8700e5c64beb7ed74920423ad781c48be80002554504858441bd2a65525798a55448bc04392c35071c31b473ac3000048553a28c9260670e4b0c48636aaf2420037a5b90290e6985cdde583f11603, 0x25bd2c4f97a259fe9c28b7ec1c8bef3ec26af19359ab4d3ae98000025bd2466901c8e9645abc5518a5d2800578aa314b99001bdf7a2200b0826a8daf242b0f7920bb34fd95e613c525f55455bc5e72124000e1a5f4be800, 0x21b3ac06d70a2545a83f97919e03c0db4a835868622d34dc60be7166fd0d4006f486bc01afef7d2007e465cbc5e164be3f6d8a5f44761bae0000096f474b8bec4f97a259fe88d38516e640fd9aa613ac2cdb4ab8a3298000, 0xc2c4d3cf2f492f2d3c0934001c1edb4b400185ada78192e4249a5a686be5c9a000e0f2d21a800b6fbdf7a248b16e66ccd2186a2a9d15a142a920005b7defbd12458b732202984353d70d4006f74914c21c814de953290c35, 0xda1b762b6dc002dbf00dee0537a35f4907e8a02d5f23302766f27459ed05ad17e112c475c7c2d17c9a2bc7338a5a8d30e23c778670ee7c17eb85b0cfe92000707ba96c000707bb35c0002f4968a3298000e0f6c17a000, 0xb7f6fc0072bc36d7f2661a10d7300070ae1a2684d00011d72f8eef8e23c5adf718f3d7224bdcb001c1edf5be0000484744be19c3b9f2610bf0bedb78db9600383de0b6c0015e1e7c278a7392cc6bd9ced8000e2bc21662cc, 0x268d2704dcb6db9ca2d4301353d94e5cc6bcd49a3673c527071eb4f676d9b350140019c9a935e6a400047672ce62bda33528602184d643c7a5e9b366a6776ffd42f4b63c45a9000d356c6d8800b696fd467115e96fc0069a, 0x8bf506c4c8c74ba43c0781f04857c6ba2a2d584d322d2f9c61bf7164900037a2200b0826a8daf2436689a0004916dc406f91d7c037b814de8154fd1405abe46604ec8bfbc9d1678cf682d68bf089623ae3d256dd4d6d8599, 0x29f3ad2450cc5f23348780f03e0ada78da835849a000a433ac86ef4b176677ba4855e6028967fd2007e464918f7624555b45195702c97c9ccdf916f16e30920006f44908802c209aa337c90a48001bdf7a58ba42434a7ceb, 0x5caf2c6014c53c01feab759848739934001c1890921001c2165921001bd2dbef71000509a399b168802c209aa248561ef241756f17d89f2e72189e7f0280037a5992690e505ef2a982aad0a200b082490934001bd09a521, 0xf2f6268955e03e1c0bdbf67ea16565800585bbfc098b1d2b2cbdc13311bc6d9af2072b2c004ef91839165800de825313a1561f53a90d46a904d2a6ac3a0eb0c00248a9cba28948cd20b0c0051391b7b924000de8156c1988, 0xa092c5658009ede5ec4da5a8c001cccb1b59a427b000897bbc148d2e30b2d459701d2d49ccc8c9636cdd2858a835e116e38312de565800b67712a0ba5001e0504c8c73200317f97b13579a9000e19c74148d2584b2e4662f, 0x744e39206f1590808f363e6c2e5d3c6879b0448c5d042313c65fccc7dc57457859b06fbe6c000d5e6c23b5830013bc7ffb6f0dede8399a9b157080cd8000048f8d4c0000a469718de8b0e25acb154e39205465165ede88e4, 0x988449a92afbdd1d6cd000f6dede6bda10000a469718e18332a6227897362c64eff6dede202932f7668006efe3089c89589316d494597b58512a68c139233c557687c7cd86c6000ddfc306654ce3b6cb7c0291a568b8c0aa, 0x2580b8bdaa1052588778bacf0a5a6c58ca4151bcb1b8155a266c000b4b44fc8d8c001c306654c05234b8c2279b163277fb7527360000128364b00007c5420a4b1028de820c960ef596bf2cd0830016684a62761f53ad0cef, 0xb6000377829051cd192735e41c87aae8ef5aee7a3f40eff51a450c7143518006f2de3bf7ba67b0755180033dddfbc8149620504b26c734649cd790721eaa2845e68ef5aee77ec8ae00067a3f405bbdfcaf95f000cf777828, 0x49ec3d80000a17e5461dfc304771d199c45d267b9150785fdb0001bbcc46f0536a59d23a4000a841433ddde57d7e5461dfc304771d199c46d841e311bc378a9b52cbc9d20392be0037782e1754833c2f2412a581cdb3, 0xe66e7dcf800e62ff154800de8503c979181717cfd26492325ded9be5af8a84195f001c19548830000a4b1028de81f1508832be7e8a0792f2317e2e40bb60fb87f859f6c98fcb9123171b248bd892e08df8c463201c01e87c, 0xeabb6f05ad7db3d582bf74cf72294003a7f80025bed85ae15f80f7473e0037a140f25e4605c5f3f41f014962050fb87f859f6de5c8918b8d8f60afaa196f84f0d2b76be0b39a32455386def39f0fa0f5548007041f43e800, 0xc26d3ad80000f89937a7918b9869cfbfc96ed7f77940f2502cfd0292c40a39a324e6bc8390faceab747473b9e8fd03bfdb0a5b6e4540c77f8001eda9f4d79345ddb00012dc3e61a6bf86d54ef4f231737926456ea8d92720, 0xf2317377940f2502cfd0292c40a077f0c19907a456783100954b5b130aa2cc28000250bed8800ddfbc45d41e83c00154ef4f231737787c0512df0d35fc36ff077f0cdf4332d8624de02ea0f3fc001dd378ef2dc2a6979605, 0xb7e00009547a8e000963fc56b51800012854ff00007c052588146f43f4503c97918b902f77aa97f8a84c2f34649cd790721f59d56a35d1d1cee7a3f40eff6df788a8ee94b41026b51a70705b2230a00377c8a18e286db800, 0x5a6b4c0033dde3dd00c880501bbc545bfa41736df80067bbc7ba019100a03778a8b9a512ea28b2f701c962b5b9a0028d4b3d21e5a4b68b1a97500000da5b6c6e597bb9a0000942a836082e58004126e006d462f76b2a3e7f, 0x7be5e39a324e6bc8390faceab747bf68e773d1fa077fb6fbc7ba7005bb6fd50eb5c35ad1afb9fe03acf0de4dc164f19a86bc7a1ac0060dd0fa21b9360d1a1ad9cd25c36b816986b000d7f43e886e4d8346b736b98eb36f48, 0xabbc96bed82f5bdf03f746e3bfb78effb7fcaf09b5fc21be94d60569d734006d85e4b6f7d5bf001bd19ef0c19907b3c5b0ddf228c40291a52df0d0576be818f361b4b7be8bd92c5a60037a18567bbbc3e26405258814465, 0xb103a5c613a97fa474a5a99b000377c8acf0b21791e6df5494022e0404e5f1f2d3000a865be1a56e6140007c052588146f430acf77786b1de34b860cc83d22b3c5b05a7361645cddf479a928045c0809cbe3e0d60013201c, 0xc44929b8e23df401513d6ea83626ea2ae040956ea00049971043f817b126c8edd4001c34438870000a0149621de1f0c286bde8b2ecd70cdf1b138edb2198ae8696f2ddf12ee6ad3de22e9c767bc7181a09a1f55ca2cb81bf, 0xde8b2ecd4d898a25313a1561f53ad0dd4bad5b979202df401165800adcdc2b7000b43c638e6f4c7181a09aae44f6e45d0bfadd88ea0d8949971043f817b126c8ed6e0018e12ab70590bc8445d6001c2844088001c737a621]
private def sub_c_0_5 : List Nat := [0x5741f0c28291a43bc35962051bd1659faf25e4554cc09d9bcb77c4bb9b75969ef1174e3bba67bc0d04c75a1f5165c0dfd881d2d4aaf38c7624ea92cb1a6aab88f4915960038671de22330148d2e301f0c2f671de1acb1028, 0x73fbca5bb5fc3784f068d2df56c378678e039ec5d368383b6d0fc13c5bb66c41bf67f935c608723c4e89f3ec23c00165cb70f9869afe1be19c7435ef4f25e4554cecdf4ec625db0744b46af28b9b0003866f8d89c76d90cc, 0x896479f6099de19e2098ba1320013261a73fbca5bb5f053bd3ba24a6e36c3788579019210325b1325ee03bf955e264006f296f869afe0d053bd14597067ee89c7371b61bc42bc8040c96df60006a53bfdba9367e0013261a, 0x6a4cbe4daaf23a49a3aa060001ac3e0292c40a37a0ef1a5c33b3985e3bc4565e0d96f84f0d35fc373604ccc512989d0ab0fa9cb0ed091e67fbeab7625c498154d34e132002f70767a24780060de19be36271db64ae8148d2, 0x769d35926f48caf7cbc17b993049d4ef1151dd33d94ee008789e2dd2ffacc9db81d68f45df6b51c8c0550a9a1646c9e914e001c1266a9a001c83d65d1e42ee7a06f48151a04a62742b53ad0a069901dc8f6214b6002d08e9, 0x4d65659b0037d8003a21592b2000893528ea351f6000f0c393db922a08d3806df9831504c04e973e000869b8936d38006f2ee82f378c12596000140292c41ac4ca5bddfbcb9a735d1dc83aafacba3c85dcf47efdd007bf7f, 0x55334674ab51a9eddec466224538002cbde19ef3c080501bcbbf6f473efb20918b1d31986a3ec000e7e09797b133a5464edbee07e090009df0dd5a8d480f12a0900001af6349e94ac501c0068ee8fdfb7a2af7d93bd5a83a, 0xeabd03bfa64de9bc7ba70050020282add552cd935faff61479edad7dfdc077facb00070705b22552000140292c41ac4ca5be41eb2e8f21773cd747747e69d57a077fefcc903e6f429cb2d406f01019e282bec3f4503c9791, 0xa37a0292c41f035899649cd790721eaba3ba3f794b7bcb7794e5165c165c8acf18171b9ed2fca6ce021d1d2d4a407ae9fab75524b151b2ff48e94b521ac00636c08cd56e8004b7bbf907acba3c85dcf35d1dd1c14f34, 0x923a43c0d16ced1100044a58571146781ae924749c12000a2cf6bdb7d87b4003b4f5e1952dbec001cfef325b001cc84c94e6e85316f1ed000265fe37429c00398c5313200377f32e8bd1e45605c6e5f94d8a15bb1111887c, 0xe8bd1d18ef48caf7cbc63d67732c9e019def9ef778a8e7ced3a0736510e57acf34ef87b6254441325396f69343487dec73b248538000286481afa807cde3dd00c880dde2a37a3db12d11359aa1d69ad62200058512a09694, 0x990419f03781c92c66480022462e5fcc80000a19206bea01f378f74100a019b461c87ccba2f47462067778a8e7c538bd9ed8a6f6df614e00026749b747b114c007b75267b4000286481afa807cde3dd04028066d18721f32, 0x986dd400733034068003757567786e01ae76068006997060680d000e7f2da5b000dd52da5b0000d7d4399745050c903e6f129c7b3ba080500cda30e43de9195ef978c7acee6593cdde2a39f2b57b6259f66b32f7ad35aaa1, 0xb4001342650b4168006ef050c9035f500f9bc7ba080500cdb1eb60cf6d9b7b8a8e7ced3a0736e65d17a3a8872bd4bacf43e69df37a2318c390ca71ec99226629e936e9410922de96c06bab25ca4b96d7029f6ea5380073f, 0xde3dd37bf3e769d03a1a80100cdb1eb3bcf6d98a766a0b5c01a563cde9195ef9789964f00ceef151cdb99745e8ea21caf52eb3c979a77c13314f49b744563916f01a4b9acf5a6b55432460ba094b8003a222b4560014505a, 0x9964f0a763ccd4d282d25c56bebc4b659d67ad35aaa182fe05048474ca3094fbec5165ece3c442247b1f005a0012fe488d389471c00643cb4308e38c2000827c08ce245411ea9fa281e4bc89278be994000286481afa807c, 0xea5ccba2f59ef9d29d59f51ec309d454f824868f614e38e0000914e29c001ee3dd1385380069645c308000286481afa807cde3dd00c880501c037be7bdde2a399745e8fd679f3b4e81d0f92ef48caf7cbc336c7acedb3360, 0xd296a59728b19ced3a0736e65d17a3a8872bd4bacf7cb89e04e3f7dea3e15dd9de7507caa793b9630dcac1c7001c18ac158001bbc14324ea01f0546f1ee80674a5c4413e079f6f2cf7a46d4b2e2f6a2c67700deeed3a0736, 0xea986d9a64d67cd131eb66c78d47436746ba8b8000286481afa807cde3dd37785a5522033df32e8bd1f7a69322471d50e136d185faa61b669935a2096c7a265b3231c782640073ede40a1927500f9bc73deef151a47ba019, 0xb4aa40cf00dee2a39f3b4e81cdb99745e8ea21caef4c266f92e5c474be12a09585f8a570db494cbabe0a4ee4b8003a33fb4ca003c0a09922434fd4f04b8000143240d7d403e6f1ee9bbc2d2a93822037be7b54384db4617, 0xd7d403e6f1ee9bbc2d2a90339ec5473e769d039b732e8bd1d44395ea5d6792f34ef82651725c7d8a33c0a0997f2449d8d36e8d06a7d740343084c800151bd20bba56bca570bb6e7d800117099050c9035f500f9bc7ba6ef, 0xe4bbd0e3a5cb88e95f6784a825617e295c36d2532eaf8293b8e3800413e0546028649d403e6f1ee80673deef151cf9da740e6dccba2f47510e57a9759e69df25fc9127634dba341a9f5d00d0c24b8000891c738e00014324, 0x7f63dbc2f512b80000953d7f60010fa1a750fb00073f17a2f400541f08d079a7309dd3b4c841451769bcbf9651e3fe8bf922990552e000050c9035f500f9bc7ba6ef0b4aa40cf00def9ec5473e769d039b732e8bd1d44395, 0x1b9dc201702e0039f3b4e81cdba9750e65d17ac8f6277d47c2bbb306dd65b749a08f6209000b522f7cb25c001bc7ba019100a033deef151bcb9f3b4e81cdba9750e65d17acb41f095052e5ff2802f4ae17b65d519f654f, 0xe7686a490d33e4ad44b4159f861157be2c5e7c8003e21c8f2df1000e62f89f1000e6310e0a8007b0ff0f697b3e4003a8732e69d17acf3e769d1fb277ce81cd9443952a5d4b9874aea27cbc2954d48e49ddfb302e779d4017, 0xee8067778a8e7ced0ae25c5173eca21a155e7ca7691d2258524746e7c5e00ae00014653e75cda7c400150828649d403e6f1ee806440280cf7bbc5473e769d039b732e8bd1d44395ea5d679a77c82553c0d0c202e7d7be8f3, 0xc36a54ae78108e7c85e98006626400386dd1a59c16e7709bcc7c0c97100cf92847784f2c31033001bc7ba019100a033deefde5d4399745e8fd679f28b2f6cb9e913b1a753e253eca8cff0a02b57fc7c800028649d403e6f1, 0x1923e000099dde0a19206bea01f02d1c1de3dd00c880e01bdc5473e769d03928b116505d50a2e30984d9f0bbce790da80c90000a19206bea01f378f74dde16954a80e002a39f3b4e81ccb7a09938ea87099be6d185faa16c, 0x2b82f54597b65c7cbc00e4317364f64b638e60ceadd175074819800024f70e3800301e5d47bcbf00391f7ceff24570006f1ee8a03806ef151cf9da740f0211cf90bd3000cc19800050c9035f500f9bc7ba700e7ced3a0047, 0xe7ced07218b1922f4c028f79434c00028649d403e6f1cf7cf9da740e6dccba2f47510e57a9759e69df14597b7a24ec69d4f7ea068610c90000a19206bea01f378f74032a033deef151bcb99734e61d17a3f3e769bd0198c9, 0x71f90c648001f01af7a033192880648001a60a1927500f9bc7ba019100a03778a8e65cd398745e7ced0ae0bd5165ec648cea09684f63e47d6ad464800301e5d47bd51ffe48ae000050c93a807cde3dd1406ef151ccb9a730, 0x1af9f3b4e81cdba8732e8bd1d443956480a37787cde3dd07585a55226464eaf2c80ccc7295c87495c7d350660004c8286481afa807cde3dd37785a5523af9f3b4e81cdb99745e8ea21ca8c92b06397e295a4a9969ac61, 0x6702a3405a67b53b138940d7cf9da740e6dd4399745e8ea21cab24d5e5904c8c9f01e066c899001bd019c0a8d016affb3d42b89c4a54854384cdf514212c0e4db52192001bc158c162640033da9c857138949895359785a, 0xe0f77064800e23c4f8ef0ce35c59bf5c3e12711dab801320038688f11e00381e98d3ac8c4788f001c0f4c697d37a7f4e15b0440100288f11e0037a0338151a19e894c4e856a705a55e265035a1bdd1d749e949aa0cc006f4, 0x513d26aa8ca193ec0fdfd2f6415fae781845f01eb2b774c58ef20645c0000924640c0016133dbdc855031f2001a4f4a4d52b8000a0507e2d70d45b3f11e34f7933da9c3e00028be21ea84cda51920e069800e1a0e01c000, 0x8ea7c806a2ea82308c355ea188b8006f2e7dc7f887117cf4278d716df07c1bb37eb843481417b20afd645678184cac9cb93774ddcef1f374c3080044a280abed095c8ea7c806ef2a0fcfb8ff10e22f9e84f1ae2dbe1bf5c2, 0x1b8704323001bbf7973ee3fc4388be7a13c6b8b6f86ec416456786564e5bba1d436e9932800f01e066ca5c000abcae2c2280cf50aa46607abaa02460005019ea1555e571610e96a51ee4d92648c000a02afa0f12ad095c, 0x8f6f70c3418a18a32af4fba823e0006efde85001986be7dc7f887117cf4278d716df00a0bd9054cb229fe12c750a6cc45207b9048442867b8000094128240034d6198240034d5267b800009716b8656047c1b0514bd91ba8, 0x82ae9e4f2200b08247247b55f1b632443000048671129310540071ae2cdf873eef8969854b3dcdef9e03f97c174fd6090000254e1ee00012912d17000de850157833a0e1af9f71fe340a07c44a584571176af0fe91806a5c, 0x74530c006f42800cc35f3ee3fc40140f845ccf779296de130c4ce7b1f00011714055f41e0941588730dba6af9c51d7db4c300050157c7bf01e047218b1c11124c44b986000094989300007389493d2600001293111000012, 0x74c8180fa2043664e66aa22b7230c9800e2a56cad8000254fa66800ddfbcb78285039e18727b7245061a702599200055140a0ecf60aef274492a6217b75071e46d0475000259bdc371e1a4f4c400004a4f49e0008b99ea96, 0xb167ad100584136cea0d8991780bdb7861c9ede83f96ac12c6fcd0c154a2e6f9eb00004a7651db17539744fc000ff55be739e0003481098d3e7bc14d8001dd377ef2280abe83f3ee3fc4388f1af0c392824c9516cae3dbc8, 0xcf67ac5d2d5f234984cf10e1dbe38b718ed1b144762b6a2dba9851e6bf49800012de9303c8ad52807e85d0559e13f315629c26b45f844b11d71db762b6a3479afd30e23c7786261a3346b3fd260019cf3935ea3c0000951d, 0xa90002a435f69766adcb4c6980021c336c8590d705b900193ab7336b340037561cadc00339d1e6bcd4e1c336c8593d7054800149767d3da7a00315e296814f4006292438a966613269bd02aef7e00aa2784fcde4e8b78678, 0x697adf1aeb8cb6268458cce19c3b8d710e2dc4789b7eb87c25dab8036c6920608b00004a1d1f111622c007178750e80070d1662cc001ff06884a905b9001a6509212000d55a3e62ce6d2ecd000c2181292e266998e325347, 0x8360a1a6000c2781b0c3706bcbcb24b3568996f59eb8d69adf5b1a40018ab14e13de9195ef9780ab49715b6bc09841a8e07a7b8eaa467d6c8dc09e68550cd89b9ef24d93b2cd63e698d130c6b37fad7b5a5b9cdbad9af8b3, 0x7e18bde612626b26debc73d21e03c085432159c2a000e1a1502a00042b53b7a4ec174dc3872ba435a9206507f2ef324e9268180000971fe7dd9f876f8e2dc638e3938190ea09c0c0000a034d11874001c89628180000951d, 0x33cfc317bcc24d7ba4de90f01e06b31a40018a490e2a268b329308b11d84f7a4657be5e342e3e6739ab4368d6a24f3039a4404dc05d7749d8d32a7215c4eba206710e23c4f8ebe7e194278d0d2e2cdfae1f09beaed5c019e, 0x91a39e0980091b192060001295390ae275d11291e89b14908452000e1a290520000250711ea1d47a003842985300037ee38404d300008ede8dc05d7749d8d304a54e42b89d7440ce21c4789f1de19c6b8b37eb87c25dab80, 0x8271907212992b2540070656719000413d27a50893cb280abdea92b826001e794455ef65e5858c5efbe0980002547550d204136cee25417a8000090a4a3aa841452044016104c0c15554a09bd4b0c290002090b0882a90e1, 0x68251317d89f2e4488ba4c28a321d1bf3b062900064811cff415cf0ce7088db21de3b0cf88b41499274007178670cc0035f11dc338771ae21c5b88f136fd70f84bb57006d8cf10c36c000090554408241a3a57fa0ad50e73, 0x348000090542698a566121a4c22f15613de8157039a4698d85b2687d038e99ca98d04dada0636c9196f67095688290fd4c09d87fc12cf7a2cff550e73a5719052000c918d847055148a59ea49593b62dd2828f028f646374, 0x4aa7094c4f12b43e81c7284a3229ca56e8c0066fce8dada2000024484d254e12989e252e85998633982b550dc1b0a1dd0fa05093398c9a0a95b5104799a19a0247a003ba6f16c3a059ce826a38f3332f266b8df24b46, 0x258a490e2a268b329308b11d84f7a0550a8291541a49d93f28ebfd0573c04a54e42b89f39ae88950861123dc70d10db71ddf160b8b718ed1c71c99688042e9a63a36e4ac90a52b53008d16c138abe002a00042884b45214, 0xed0779df23d001c777c711b05c58a9a29d86e857323d001c1e9a21400004847055598486784ec0575397442242b0844a627894ff739ab26c2dc9a264a4286da95f1ddf0a6011d82e2dc63b471c45ae4e2a968f0104c52000, 0xc0e3bdaab479f94761c618564252a762714912b42b39d1a84a95a98c84cd59b65f148000094ec11c485660555513f28e82b9e0ac84a54e5d108852685673a1b46b6b6a28490a23d5cc0011ef0ce1dc6b88716e227d5bf252, 0x7fa0ae78094a9c84b39ae88c90890a23d148000096f49d823890acc26981c77b5568f3f28ec38ce786015894a9c85713a128c8ba22552b842a6011e42900cd8db433198b9800012de93b02a134c52b3090d261178ab09ae6, 0xb16f5485ec42d0469c536b000d302ab3513584457c1344162e114f06d6000090e431722da6000c93971abb44000d557963766ab98000120a98a490e2a268b329308b11d84f7a0559d829343e81673a09b5ae6550d467e51d, 0x25bc9b8f74de2a5890acc0aaaa0d2685672d8b46e866a38f1a02e6cccd119a89ac222bdb59faf23300ffdae5196ce782b28628511e89a0000499ae1115e269b888ea3ad31b5a3d438876e15886ef04f8ff0e441cf9d56f8, 0x149bcbba296de2dc44d6071ded55a3af25cd8df39e18c90cd8599b6e3bbe066582e2dc638e39347ad31a24134405a2c5854001c441f095498a61ed807688003889fa280b57c8cc08bf0cd0a02307c9311e800e2f0f90a000, 0xe2023ed28c9070268006f40d60cc778f81540a38d3a8c4ee8b8b37e3a664fba6efde450157d07e7dc7f88711516cae3abc874dabc3fa1b8f7337c07819b062cadbe291c6f82a08b0004d37a613c52b3090e2aa4c22c47054, 0x3a622f48e93d28338894ef11e2686997b656f475787f9f68194617cac022c000330d7c6b8b37ede80a07c3a8c4ee88e9ef26e2928a04c315541fb473ee3e3bcc988b1342927797cc5f625215a52b622c0001283829000507, 0x1588e722e47a0001428b86e2aaf70c2d5e3a2092c23260034a693d23a43c0781ac23e000768e21c46e11f53bc949df0c9000cf42d30f1340001986be35c5ae1b7ee7dc7c146f4a0eabca00f815530dd4627de4e8925371, 0x20b6c33c1930004488e8f869c33b4a693d230de0aa8ba9c8f5d15b05cc0037a11223a3e1a702811633989694d27a441986be35c5ae1f3ee3e3bcc9a3d15530e1bc1587353ad4ef2745dd06994d5f8082d8255df4ab802193, 0xde822c4d6f2327c7ee171ae2d70f88713e22dfb84bb5700555bb0d358512a463d854221a5baa256fbde521375cc000458330d7cfb8ff10e22f9e84f1ae2dbe0146f4d23a4f4a0ce23a449890f869c64c2f8615cc2a91edee, 0xcf68802c2093719ff782416a87a0f40000247a0f4000ed03bc146efb61bdf786782f82e9a236b001c5e2f3440000cc550289dfbd04589ade41af8d716b87cf97e05f5cc8ba09261f5544d730000d7cf8144ef0bebf0198aa, 0x9dfbd04589a3261af8d716e7dc7f88713e22dfb84bb5701be2e12e630b735b58613d08b92094bcf7bc1bc9e8000b0a254917b0f6d20800155c6b8b1f0e7dc7f881e8824b0a254b3919244bddcb3d000377ef251626659bdc, 0x1c342e85d001bd04589a3260ccc2dcd97ef6d20800e3ebf02f8d31a600074a8b82c973579e8001bd04589adde0cc35f1ae2cdfbb40ef0502a8f40c252dbdf786782f82e9a20c20002a874a8b184973578c20000cc55028, 0xdf439525804c08f39571adc7db6dcbed935a000198c28888b8144efde822c4d6f23261af8d716e7dc7f88713e22dfb84bb570170f7c5c23d10dd4594b8739ef788d330b735b5a4197e185ec0e5371a2de7013d5e175e79e8, 0xd5f19a74fb75cc00276c6df02b98000330d7c6b8b5c3e7ca2c69dac30a904006f411626b790333d0e89b8f740d7c6b8b37e47830a2222e0513bf77993e7dc7f88713e23c25dab80b863be1ba8b1a6990c2dcdb609067b4bf, 0x8bfbcaa078d62c30946418ab8cacbe20635a002fbced2f7abde88c2001bd04589ade464c1986be35c59bf73ee3fc40144ef185111171e87448f3ba371de26b748780f029060b2e6d5e0e070610c08a19ec6c91100e0002e6, 0xb1262e2fc0b35aa2fd50996a52ced2e7b744534409e8a817dfc6b165190601c000df044477828cfe07efb4cd1d84720a5b045ebf0f4000135345d10aade46b73f81f8f73b7c728c8315719597c40c6b40009a9a2e885540b, 0xdf07c1bb5c21a4a2c4cc18a8f9ef7894d102df4888f177c64c6e77635b26d1046f5e480830d4c29a0037a50424428d0b47335a0000954b3260037a08b135bc8c98330d7cfb8ff1ae2cdf864f10e22f9e84dc30500e317f97, 0x1a43bc14038f6de18727b7245411a700d29a7a07449bd5e28ca7da19d2e7c553a2a82cae4d56074d430e92169c20e0002205851b4551e8001bd04d5041c8489a700df6fe1b77ef2e7dc7f8d7166fc327887117cf427b45c3, 0xe2cdf8a6a965a2a2cf6b52de49284581fd5e905e5202001bbfb46f7745bc33c17c6882e8a68001160cc35f1ae2cdfbb40ef051bd04d6ef07130d4b6f7de19e0be3441740e0006f411626b77ef20661af9f71fe35c59bf0c9, 0xcc35f1ae2cdd9bf768e7dc7f887117cf4277c6f40713b0140ef29aa5968f743f409545e89102445df0dcb847c350b7d1e2de5a90e9de4dc525791f2422c6956b4051bdcdaa14e0e6901000067bd01c4ec0503bc35f1a, 0x1e0637af208c185e5a16000dfa67ac12f880800033de80e2761fa0503bc35f1ae2cdf8a6f7404aa5bc8f921167c39f71fb85c4168a8b1d2d4b44881d42809465690b25f06c2c134e001218d81b0003579a78dd3806c0d8, 0x30ba400fb5473534139a02001a6ae7b54001abe0a0ec42c0001986be7dc7ee1710e35c58f81a7155bd01c7911173b0140ef6fc5354b2e6ee87e812cc05176c440ea1df0df478ef1f24349016af0ff052fcdf6f0885a77202, 0x3f480a82028224f623618b066614af95f0000ccd38aade80e2761fa0503bc35f1ae2cdf8a6f7404bbc779371494a5a60791f2422f9f71fe21c45f3d09e27c25daf68b87be1bb2e65176c44091177c3710128c42c3fc69a41, 0x3e0dd8693e7a1370b5201527ae4dbb81b02a0037a0280d7cf8198efe35c59bf08b071e4bc8cecde45354b24a34e2a901797a0857cc28330006175787f82885aae0594c7380c2800de570d17afc1a7695e897b30a0037a038, 0x6a422ca68009bd19c6c88b0013b19ec2e0d60038ff10e23c778671a1a405633922f6e393c37166fc326e1b76b858077a6c37573a879f91a83dd84d34e01b7e545cd73d02a8e947907000388713e23c778671ae2cdfb84bb5, 0xf6e85a6f4671b2364004cfd5e1fe0a5f9f093ba697818d31b8c28000d7c7f88711e3bc338d7162bfe5fcb05f45e41b5787f82885afcf849dd34bc0c698dc57c0071fe21c478ef0ce35c58641852be0037a4d1ad2a2fdba16, 0x19069e6f4cf116a3021912c1223920a8b2f73463ab6b288cadd1ba63a422c0001274ee8c006ea802dac005a5bee8080fcc804ca88862410000a297b2331d4f123a9cc0f9135fa020001fd0b55c34e0037a797f2c17c83185, 0x3e034bdba1688919c40b7d1e222c0071fe21c4f88f1de19c6b8b37ee12ed419e072f8349f3d09de81aca68aa7448f04586b001bd035ef2817c7f88713e23c778671ae2cdfb84bb506781cbe0c91a4f9e8497a647804af8d9, 0xe35c59bf0c9ed170cf83761a570b00cea36e949df0dceec7cdbb8f18cfe1872122992d3bcb547ac1644e92dcb1e5340028be19c6b8b1f01a5bd35787f8297dbcb560683e12a3cee102df7c08f18def2c230d9001c338d716, 0x5364cb1415fe90bad9a6481e2003754f22be000094a129a000556f251626744e7bde0de478800de826b7971fe21c478ef0ce35c5ae19f01a4b99458991a79ec458d99d4534f6c448ce204788d9001bd04d71fe21c478ef0c, 0x6781f8ff10e23c778671ae2cdf8be17a647aff7a06b5ab4304d0d91e2364000aade5c7ee1710e23c778671ae2d70f89b7ee12ed5c01556ecf9e84d74d28d07c200d1e2b0a6beaf0ff0512e4ed1d15909110520722b3c14d, 0x1e20001c0d942c3640071f02a0cf03f10e23c778671ae2cdf8be0c9ed170dbb0d2b858077a467f0c393db9220706dd293be1b9dd86cf91a823c44d34e9bc03686560070003c8d41134d3806df951735cf40aa3a51e478800, 0xe35c5ae1e0113234f3dcef29a10f0495f0004cb3ee8a29a00343b726aed8346e116744c80071fe21c4f88f1de19c6b8b37ee12ed464f68b867c1bb0d27cf426e11b703694bbb3be1be40c007a8519a43c00e09b40361fd61, 0x519bd3c889aa83c7f88711e3bc338d71636ee792910302adfbb40d2c031be371098d3368c515f86f3ec5578e28864cb09a520b6a6cd98820a001f3d09e3bc3082a659147a0c4105001a6a989e8001edf7971fe21c478ef0c, 0x1080037a7911355078ff10e23c7786374a18036c05f90bea2cbd9067e02a883000de9e444d541e3e05788711e3bc338d7161a581f00a8cf503c637c6e20a42634ec39b4b94c56092be238a6f74cf7229b58bf2be003d47b7, 0x1a4ae43cd88de7a083000f2226b79541e3fc4388f1de19c6b8b37ee13c4eb0574aefe3bcb00d154e891e06525604e36c9aee8dc5e7ef11080acf4000d3421042000d37a7f7e702d38e1f4c2ce1081d2723c0433a7824dcf, 0xde9e440a8d28df1b88e9223d0dd2860d80b08d2464915f880a77905001c7f88711e3bc338d0d2726c8f7a791a822688328cf50417487801c136806c3fac2414006f4f2226aa0f1f02bc4388f1de19c686932320d58348f8e, 0x1bd01c62fb121ac1c00006781f8ff10e23c778671ae2cdf8be17a647aff7a038d5e1fe0a0d9f235044d15f20be03c08e001b5821fd0c9c00e000033c0fafcbd323e3fc4388f1de19c6b8b37e2f80e35787f828364af905, 0xc7da3482b73d14418003576c192708b3620a002ae5690fe2aa3aa8bb4b3121c8df000367142a26930d6b86901b2001543511b36d8848d9001c1e5d0d9001c4389f11e3bc338d7166fdc25daf686ecf9e848df1e6ef92906b, 0xe3fc4388f1de19c6b8b7136fdc25dab80b8667b04958de850157d0702bda069607c038bc895041bec0021ae5b01b0d2939e207335bb9a020c6bb028ba6e09f1a20df001bd28211255f8042acf18efa1f446cd339b323b118, 0x62c0f4af800de9627cbe2fab97d931a8b1bf3a7c22af9e8418006f4b13e5f17c7fae2c986f8002c658b038d90000cf0397a647aff7a71fe21c4789f1de19c6b8b37eb87c24be3b57000e28399e2b1824358d9b1237c1c000, 0x628e893c6f15379f5bfe3ed1bd4f0868a6b89e0004e28ea2a920800de91b0c5d89f2fc338ef11e200a469718e39d9c6fc7fbee6403e81f7a61c201e1b0fa00314e2b6a27a0000594c75b0ce000de9627cbe2fc0241ab567f, 0xf2f81f00e093d01f61fa784f807efc5f764c1f40028c1d93b4de27c001bd278e87280abf17d89e7dd9c148d2e31c70afa8cf50673cbb00a0844b03e01482a2cdd3527b938d3c54e4f00039f76705234b8c71ce19c7788bb3, 0x8ec6ea71475154b7000033071cfbb3829e19be06c8d2e31c70afa8cde91b0c5d89f2f8bf03e0181717d3c629c26aa24b9685443b276f0037a9f0007a85180a53e01fbf17dd93278001cfbb38291a5c638e15ff50a337a589, 0x9def541348c9228086f800071cf8148d2e31c73866f81b3d9c19e072f4c8f5fe01de98bfcbd892bea33d43003381f53e1409e2b7343e8887ece46fe8d6a4f71b0e2771c1f40050422434ad12af9e3a1f44339d1ad8703118, 0x1b3804afd6a0b3ed8ce56badbe105541693ca2ca454ed48c513e14d04a7fefecf72be000094994f80037a50c87e1f41c73e05234b8c71ce19be06cf67067807dbfa83395b2b8f800b037ca04d2378b9a6e8aa2be001ba693, 0x45b91322b345d60039f0292e0a2dba693ece34b8c71ce19c7788bb3b45b0c55314745278128672916a47a6a45b88b46bcfa5ca000094a05b80037a50c6e9a4c19e072f4c8c4707d071cfbb38291a5c638e70ce3bc45d9ef8, 0x688003c0a091bebac006f4a190fc19e072f4c8c4707d071cf8148d2e31c73866f81b3d9f5fe012bea33c0a09ad5ed86f9409d93a5e52ebf095c6691bc2be0039f0292e0a2e8670ce3bc47880d2e30c8d72d5ef2d7e6d486c, 0xd27cf814aeb68837f48780700a2c74dfd5cae1ea72e5001e37cb53fb0be49c380082d3d0552af1d2fc03b3800013bd10058b5eee006b44f3cf5c13c8e404d720b2c2154d100028b2e16a5ae0009b4640d0d679e99fd45df9, 0x45a6f4c49bd0013be86374d27058551f2584d10068df04da4074d160ec809f8512a0ee00003d5f003a62297b688001ba693e7cb97c32ebb433d05578e55ef32fc8765ca003c328b3db7e45579601b312a72eb0014321fb74, 0x5178077a15f29111055562f1de5895cb337a0035227c2be00019e072f4c8c4707d071cf814f0cdf03675fe01de90fcaff91a82b95467b7f50e01459bd1bfa43c1dfdf1a37c0043f6e834b8c6f4440161dc4da01a6f1ae629, 0x5234b8c71ce19c7788bb35753d3c72af13519b790aa58558aba0760b2fc2bc2574ade05de3d53c212ac4611274dc33db80001c282504a00095d2b3bc4ae003db786f6f34eb078e5ca0037a1bd19c393db9225d6d38de800, 0x134635a5770e0004773ee19be36271db64ae814e01de86f572cef2be541c6380088e1c554d5f1cabdd4380000b944773eece0a469718e39c338ef117676ca3346b15495eb13f00ecea00044490a869c38005ca23b9f767, 0xdd7a3d679959d26540028b290cf62200d154739c3800e7c0a7862ba2a0c8c474ef683c7788f100161b01f28b290cf6a380d07c002a0b41d29cfbb38291a5c638e70ce3bc45d9db282c2a8f900d70eabe3d18607c1d9fa03e, 0xa83a5274995b4341e728aabec0f03b3d032a0037a033c0e5e991838e7c0a7866f81b21f46fb80a82d074a08ee3baff00cef2be0f8223879d26560b5074822a82c9f25853980681f4045a1514b707c0028951640480800383, 0x1be1f41c73eece0a469718e39c338ef11767be06caba06781cbd323c03bd1c06946835041f7b6f0dedeb52574acef0caa8b3db7d855507f2c8084d5903acc519a605c22a6ddb83e000049fd202001c337c6c472bedfc37b6, 0x4f095c1f000708c252b8007da27b02e37900958006f49d87eb008d2e31da19188ef24657ba025de4dc7c8940e3933e74a6351680bc235cbf21b31b334c899014e241001bd3c8f9228134ab89bc404001d1678d8a2e8ca800, 0x2d16b06f8000fa0e39f70ce3bc47880291a5c63b46f81b3d9c19e072f4c8f5fe01de8154470df07c7e8a0792f233b07fef232bdd1b8ef104a905467a808867005e05c6e1b12b4806938a395c476d4db1a894d28fee0d258e, 0x86b2c49d0df000a33d4241c50aa1a8dbe4f000151349968904006f49d9bcbc8f922807eb04f0ce3bc47880291a5c638e768199d9f03e010aa3fccabed0d9dd1b8a4ade2dfc12f484aca4795c47326167c032aad4f2d4601f, 0x43457d3c000d352ed3c00037f8a154351b7de7a75c8e37e001512417326fc0003307d8243e838e7c0a7866f81b3b138edb2e2381cbd323d7f8077a140f233b3790df5f8e913c38eee99ee454e9e006fd45970544d25c60e9, 0x3e51d4f90001be0cc1f6090fa0e39f70ce3bc470397a6478057e1bf0729e1a4e166a38b0e0b53c0a9e000038e7dc338e833c0fc443e83ec1237cbd3235f86fc1c9e8b64aeb00ef4e018a154351c2db25b8368ee89e19e922, 0x6e181b31a276e22fb62bbc50296000033c0e0fb04b49c2cd45517484f037c3e838e7dc338ef11e200a469718ed1be35fe0137eb0f7929b914dc7031c132ab692c3a1776648df800de8cf561ac3000cf44d54ec4eabed095c, 0xde46ff80371ee984378b7fd9db259b644c7cb81cb8953cc2792c4478ab4301c000f00161eaa58001bd01c73e053c337c0d91be7c93c03e06781cbd6bfc03d20dfa58537228df800e7dd9c148d2e31c738671de22ecfb40ba, 0x25981f802a2de0e8940718e3489c14b9902948110058b5e6e0069ce516a9c138542ecf5e34f9e9b43240037edf03278707d0013b19e83e0000cf0397ad7f8077a038e7c0a7860d2df03338c0d9ed01f41f525c1237d3c1f2]
private def sub_c_0_6 : List Nat := [0x17581f802a2de05e9918c95f82380a609a40d251005841385a063513823678ef0c0c2986898c9001c441ca411b200019e01de80e11703e52d9e05d4260fbc5b8c0c9ed0654648000678077a03845c0f94b6781758bdeb50c, 0xe019e140189745bc1510ba1927e8a0792980051f819551682cbe51ab639ffcb57f028003008bac0ebf047014c134b5a4a9cc2d8e46cb516c0ff0e0bed66d8f40a000c1381dab640c102186c8000678077a03845c0f94b678, 0x9c0350006f4f225000a468067805b8774033e4a688385cd1b0c58a881717f03eaf7f33a44e0417bdd03c5027ef4a564bf301925a06a000c0f86f04b49192000f6745e65df86a0380000cf03e01de85e99183845c0fb79296, 0x29bd234033c02dc3ba019151e44a079281717f03cd1070b9bcb98b8d8350bdda552b824649e86922d70b3de5540ae4b8d4001bd3c89400291a019e016e1dd00cf929a20e17318b225e5f038d47fd1ec4e1a17f269c2ca63, 0x81717f03da552b82464b49057859554972131a7cf55f294000a56a426a86aa7935001cc4a514a0011a06fa8b2f66fc6f800f22503c940b3f4fc01c3cc746448df8008d1dd00cf91281e4a059fab63a47cb3a3abc0e06f800, 0x70dba1e1bbf59a0c9e2bc670a0d792841710f09e50620640000a033c0f804510b5c526fc000d45160537a468067805b8774033e47c9140c0e270a5797f2c3fd0b0d830a164a5000029bd234033c02dc3ba019151e44a0792, 0x81717f03835b4aa57049e816af7884c69f3d57c1a800029bd234033c02dc3ba18950006454791281e4a059fac0fe5fcb3cbd5e3fcdfbe523a48a34bd988c2582cd3c30af6c195a9ef5ec3aa835001cfc19032000e0b4b6e9, 0xf59d3798168d955b4310000678040a6f48d1bc9b867b1be3509aa8bee862540019151e44a07928167eb0394a06af93cb912b4af654a896c138e558b496c185b1eb5166c7041a800029bd234033c02dc3ba019151e44a0792, 0xe6dd579077ae7dd4399745e8ea21ca9641ffe5ed28d46500d40073f1a8350006eabbe35000014de91a019e016e1dd140019151e47c9140c0e1546a28b06ba43c07811c862e685acbee18b57f96ef57f41978430a6701a800, 0x19bcc39a7321fcac5a4e05c6f2001a80014220d91e366698ed9ce666c39a92d4404658171badd1fc002308fec6d8171bb351060000a6f48d1bcbc8f922800cf008a86e1dd00c8356474bf80c61645857049c1107d5bc5725, 0x6d9bc4bf3f019bcc390faceabd379a1c0e4aeaf9977eecbd03477797683dfbfaf571a534418fe02c7fd91ab16a2ea702e3728f201b0aa4c722ed885169ee0d400014de91a3797922800cf03e0106b22b3c17e536287a43f0, 0x1904a64f9bf0007fe3448acf0db37936a537e44a07928167e958c616a38171bb2328f201b0aa4c722ec7f691f2d2446412993e528004f7a2c3f800014de91a379791281e4a059fa06781f0085506bc031472b179dd1b8b6a, 0xed85a00086b7a1803800c51c03256516d8d033a008001c1003807001a7f4df2401001d50007001cfcf61ec0001c0397383d80001eda434f33d461e60011a24529bc6c7ffc8940f2502cfd2dd71f81708aa51fda47cb491, 0xe4339f9a7ad773ccba068e4641aa1d8070018a234678915e44a07928167ead21e6010a318b3278316c53f008001cfc04008001baaec0080018602af2bc5102f48f8ef1be586449f2532454fa8e3cc07cf63cf048ad71c8ae, 0x536dfd48a86a4b8045097e06ae3c5decf1b2e5f1f25a0f9a39164590100000a6f48d122b3c6286d9bc9b5055e560cf008a15365f81af91281e4a059fac0e534ff94ac6c6ff1be4954ad7a81e1800f3dc7f28e010a3d2bf30, 0x100000a6f48d12294de7806bbcbc8940f2502cfd033c0e1571472b6d4db003e09c21184f42a4646bf0040aea2de37cb1e600e003c8940f2502e2f9fad212448ed99060b25ef51e3d82b80001406782558ef48d122b03e78, 0xf2c022488aecfe07c6c8594c737e684e0abea2c668fef3d57b98721f59d55ef27e5f5cd0e01bce81ccbb2e29d1c8c85177fb6e3f80002be561c423f401fc000d3cddafea2c6c80007a69e67a8cf517e057000d21e03c0d5d, 0x9a47fc000fe029bd23448a2fd9e379791281e4a059fa0678042ca639bea2c66db1e61eb3a6a7e404d73c21e600007f3fc0b1b21666fa8bb635793f1bf0000537a4689145fb3c6f2f22503c940b8be7e819e07c0215748f8d, 0x19bcc39a1bce658a709a3829b9270894a5ba9e0004d01b0a3267a41001e03c0cd04340007f014de91a24517ecf1bcbc8f922807e819e01cffa400f9bff2e798ffc1499f377d428b19b637987ace9b0fd011bf0011ba34f9e, 0x6ca2c44e02b859b330d28b4f1648436937b0a8000607d9b903263484f00037a791281e4a059fa1fc6fe8b0148d1228bf1e64349e3cb8ae1b2c58f3000029bd23448a5360cf03807e905fb3c6f2f23e48a06013fe9060a4dd, 0x29bd23448a2fd9e379791281e4a059fa0678042a8fe37f458f36af54133e6efb7516336d8f304fc520b435cd49b334a2dcd9a3f8001e6d5fbd3c8940f2502cfd0fe37f458038140678063448a142a6cbf035c0e1542cfb6, 0x9a30b13f09c860091edd3c0c40002cc689145fb3c6f2f24a2c66d84e61e5b9a592e648c91663737e0035781f14302e67cdd518a2c66f30f59cd0b81c0e65d9441b2352a18ad9d1a4fc18800730e69cc83116b47086431000, 0xe6420d91f4df59e47c9140ad4a33d42161d9341011a13790ff14e136d4db0a69a4295ee342ce36726eb3314a000503c979143537c2ccdd82869cfff973cc0023448a537d205097ecf1bcbc8940f2502cfd05503fabc311bf, 0x29bd2346f206781f00c8acf05f94d8a100e3f8311e619bcc390face9bcd3d6bb9757ccba068e294164dfa325ff8171b9a45bad2403800e8d180d20000660537a4689145f94de0114381c03f48de59e07f0623cc33798734, 0x503c9791435050d39fff2e5280028b029bd234033c0201db87745000641af91f245002ca639a1381461900c5cc1478aebed9fc7f000029bd234033c0201db87745019ec1aef2e686f399629ea1c83aad08646c8831000, 0xde91a019e0100edc3ba28006a6255a819e01e44a07928167eb03a1a0c53441c2e6225411ecbd813818800014de91a019e0100edc3ba28006a6255af91f24503038fe29533fd40ec32068431730ef4a3fa055f0830fdf9062, 0x6781f00ef43f4503c97918d1bc81a807150dc33df74032a00c4ab50c407f578c25163f991c61645824e0f56075697aaa8f00e002842fceab695478fe001dd00cf0081734674838519edd7379722462c613d913830800014, 0x381eb792babe65dfbb2f40d1dde47bbb471a0583137421a6e259980f2fe5a3cc879fa3a884cd8267eb9d69df4f4ef86167f03ebfec694a0b2c80d2062001baa3814a00146ac955a46c3080003f5a81880033da9c0d400014, 0x2940000a033c02c8e30b22c12707ab133001bd003835de4a2c0a033c03dd06697ee60d48f695f29030bcb68bd123a8004b37b8c5f3f8c2001bd003835de4a2c0a033c02067ba0bc6e23377897e4fdcc390faceabd379a170, 0x66a5704e07e00d270b2aa6a349475d35da1de8799bad23e34dfa0220e6fc0073fbe88080073f98c6fc000eb0280cd4ad25c134d558c61da096cc738fc866e800720ea1ccba2f47eb3deba00dc1e6eefa8f851e600399a92, 0x6c0ceca5687c739959f51e6b26ff98292e691b08bf7e5404708b800e0933950000e000cf0081415001f03f30e43d579a7ade4bccba078ad1dd1fbf93352b82558b492cb85a213511387052c20244ca480074689080800014, 0x704d745e892380037a00730026819e016e1dd14067bde4050540fe51ec8faac616440eb049c1eac0e800033c02dc00a0a8c0fbd3800ebdf220099afc52b49704f48192db8f4535563185a4e166a2aa8e0b36c878f4c7342, 0x711123cf86f6e6e2fc83f2940001aef25167b461444f2c470a5000de801c1aa8b0280cf008eacf045c5403ab4a0e800033c02dc00a0a851601f7a180f2fe584d6f2cf7dd140189074a4bbd0f32392d8999ba074001b828b, 0x1d59e37867b075506c494a26a2a145f7a1e72d8999ba3d00037a033c020500386206a3ab3c6f0075506c494a1502038028bc0fa47c779607e6e2438132453600f95f291cc3bd06817af3c9989c5f93bcdf80006b9ed4594a, 0xf6e7b60c5f9070602a0ae637e0000cd0567a5280033d0c42507500067a268f9627bffabd2306200001c0a033c03bd1458350c43a81d678de1506c494a37e7a398148d489f3c37b7bf20e8001bf0678040a6f400e0d779062, 0x2666e8f4000de80500394a769deb9f721e6beb5dc9e822f6248b800028a1ee8f50e41c85dcf40eaa0cf00b70df3c001d007c0fbd0df917a82e267789c0d57e5465fdd2007de5cfb55e7a000033c0205054117f1445c00786, 0x9666e03100007401c0a6f429418b3c6f022fa47c779607e6e225013071a400fc7b0260037a01400e52b8003a06781f008a86e1be48bf403d1c97cbf5537e3cd47cefa5e271919ba96c0e074ac27aa45c00033c02050540bd, 0xa5e96820b239ae16518e09016a564602654ac5405800e65d17a387f2cd8171b87c5ba10518d645400007506222e600dd1e80006ead8b74288618dd000440160dc4df39d430dd000966f702c1b8cfe73ac250c22e003cb03f, 0xe40dbc79f500276843e01300119a0b2af2b81f000732d5e5992e3d2c0b1b5bc0130f804c0009c04c32809800de80500383a1d5bc819e07c0204fba0bc6e3bc4bf1e84fcd48f68e958457d0df21211c83a8732e8bd1d5042c, 0x752a9c0000bde80500383a1d5dd13f013c5e44ac498ba0934557aa06dfc850efaeef8408098008eb1ef57aa00000537a0070743abba27e0160cf03e01027c850ea1bf5ddf35227c204338725a1d5f1ee36aaf0260037897b, 0xe81c9561f5565dc81f6750a9fcc89df45eb2b24003b4ef5cf961f30e43d579ab29593cd0efe8ef57d1ceef7f752b24006eaadeb2400733e7ab0c000f3e61c87d6755e9bcd3d6f25757ccbbf183653a389dbb4e8e5ffbfa1e, 0xeabeaf9ab29e68a20eef47753dfd66800029ebb7a033c020e8038eade402c0994acf1bc33dac91505ef92f36587d55977207d9d42a7f32e8bd67a393b5112d9ca9335f8561e62cd0018bc8958931741268aaf540a9fd72c9, 0xcf6b25668f3e61c87d6755e9bcd3d6f25757ccbbf183653a39da747ef3dfc7bba943c5fc9f38d2a3a913e0ce1c848ad0c04937abe0a0b143122409800de80500383a1d404f3c00b067807d72cd211d03d6bb4ef477f9f730, 0xd486d48918ba08a80a21a25b860c006a4de80500383a1d45fbba7009140e019e011502037ca7c19c3909134e592880dac04be6a68159b50011ee36aaf59200005ef402801c1d0eade40cf00813e0052b3c6f0500626252c2, 0xed3bd73e587c879ac7df5ba38d11df702ef8da800e8cb60d100002804f7a0070743a8bf48a0719efba080017bc819e011e7cc390faceabd379a7ade4aeaf9977e306ca7471d6769d1dd48f743c750bffab0b6c05cf151, 0xc7b90fa83604ee63b906876eaa488099ad27a526b013001ebb800a8225624c5d04540511579b5e81c979b2c3eabd4997720812fb3a8395a9fccbbcf34eb3d1c7b764ea268dba8e543c259ec3eb1386d400640a78591e8a1e, 0x138668000121382ca0dc2a11260c0028a112224004438f26e099800de80500383a1d402cbdef206781f008132fd22bba6f91019ec54038e003aca518336b2d899afc52af3292e0955f4d7682b18c2d270b351382de19b732, 0xe8040993fae34477dcdd9f55f0fe7321e001c03ba17ec50a2c0e614a8203621d616df0fe867219bfeb5dcdffe81615939b5001a3a160c72ca8ca1d9830003aa45774df22038014a071129611833350c15a88000004a0dc20, 0x1d20cd0833d90c1fe09c1060019188612d900f60002f68802c3f6139cacda8b036a001450b016000380774c51bca8197e0381579597b5168802c209370fd8f61b543d10ca07928166d400700c50db145b6f353c87d6bb9, 0xf5bbc1dcf40205eb8ef8552fca6f98734e6420f959ecc50db01ffabd1deb3a6bab5fe2c28b61843c9dea353c5240014fbdb4231653b800e682ec120d743c87800731820878007ab511d1fa2f43e81deb9878c0565a1e21ec, 0x63cf104180002802f7a033c0e01c1d0ea2f604c4036fe43eb5dcf40e61cd399755de06a7ace8eefea6cbf6f10aa20f1472b6d8a494d4306bd862102b510600398c3c5340001d6f402801c7500b2f60cf03813101bc5b7f21, 0x3d4a48007333d47a8006f402801c1d0ea07e0cf0380b2f604c406f12fca6f781a9eb2dbf98734e65c87d6bb9e81d574777f30696a97bb42fe40bd722275277fd5face9aeaf008551079131f2776c38e766ecc3d94580faff, 0xf5aee7acf32e81a388177ff5c77fd5983a5ec8cda88390f3614948c3d92df660c9192003a1f40ef5cc3d5a88e8f4e7038c9d9a9e31cb6159b0b0b2e36876cd1183231920038323046000297a5a6479a59a3399d0b34002fc, 0x1d402cbdd1203ebfd44dca21a20c4180092e09def289001cc943dd1ea1c8390bb9eaba3ba3f40efe09944a9aea89e00044354051118000027bd00a0070743a80597b06781f00855266201b7ef0de25f94df30e43d54d4f34, 0x2f722b3c29b6de6a798721eabd679a7ad773cc841f40d1c60fbf8830000ce97b23de81570381407401c7500b0266d64529b1938bcbdf32d1c9e041afc52abd441800028a1ee8f50e41c85dcf40de83263618bf2e04c0383a, 0x282a435323026a480a000e65a3805b2352404dc8e7f62cfd41e81400004a88813000d593343b0160037a033c0381c0a0070743a80597b0263248918ba088c0403702fc20c03800de801c1d013192448c5d044600507500b, 0xde98bfcb912a08053038c98718dedbc800669b88028d6f6c454881400001daab18026a4ad837beaca199b28d622324003b4753ccb4701410631c05b1807404d490140001a454833074a48418000254ec1d0000250e819800, 0x4615810f22c5912dc2ba7800004a8aa3000181d377ace9aeac34f21f5aee7aa807b600cc098c961dedc027b55b460c0001291632400730e69ccbaa807de87abab37b44c88d4333651ac1348f9662232019800768ea799007, 0xb60b34007ace9aeaf987345365fb78ef0c0e9e063b55630a4549033b609e000007de804c64980f6c489faeaf8291b948800c0fcc39a732f59d35d5f21f5aee54d97ede3bc003ef40d260d49013193e5bdb7b7245ed5a7541, 0xf56ef8d139e7685fd113a9de25f94d8144f001f7a05559a1a52d1b5107e5967a92193628911ec69d2dd1805743c15c00730e69ccb473bef5601f7a055b600cd8758ae907b395acf001eb3a6babe61cd063b55630a4549033, 0x5365fb7897b00e0513c05736a02d91a92192a47c3014000ed39968e00fbd05486a646a48098c9f2c489a72301069dcda80002552441800bdcdbcbdf30e69eb3a6babe65a3baaf21f5aee7781a9eb3dfba00f7efe40bd71df, 0xf59d35d5f30de215703a660af0c1fe09cc51cadb632716167c2b800647bd02a886c81b350f063d99458f6057000dbf90fad773d5798734e65a3af76f0353d67a077f7685fc817ae444ea4d139e3beefbd5face9aeafbf0f7, 0x34831d8c083f1be58570140008c041a771060037a055f626904e09be566900029a7bc69177109f3d59cd2000582b85461c836a0037a140f257b8bf1e6d5f3753185903fe460597b7e07e9b7f21f5bbc1dcf40205eb8effab, 0x1cc9491ea4476c1131a6abb7fc418006dfc87d6bb9eabcc39a732d1d7bb781a9eb3d03bfbb42fe40bd7222752689cf1dff57eb3a6babe94a6cbf6f12f601f7a0143f4503c97913cd02e2f81fd5f3742cfb64c615cdaa66, 0x1f1bd0c5cd81c9ccb470074c6998dab4c5249916ba773d46e2439ec00004a481ea001e07c069000fbd0fd792f22692aed6dad9e5964784ac28b0da800025a43c07811c924348e93d29584d200000fbd0418c9281e48d3083, 0x7565ffacf32efdd03473b41efdfc817ae3be689117ab73cea40a033c0e15da62926462a405814001bd0c58e4f03e0348730e69ccb47721f5beb8efbbef57eb3a6babeaa01c41a633d86d4a3292b6060c63b556300cc19800, 0xf25e46346ef2f722bba0a81be065401899a2ad41c3da0ae338418000252502b800de8050199fa281e4bc8c688165fae381400110e0a93328862e822a006600003ef4bdcdbcbdef0de25f94df30e43eb3aaf4d353cd3d6bb9, 0x1503373c0df00004a8c880001bd00a080028000401fa281e4bc8c688176c748f8df2ce8c570832fc0e2450800019fc0fd7f9be1644180067a0ccf417e07122840000de805041b3d0665efba080dee0500001400fbd0fd140, 0x301e5f9a170380823d6bb9757ccbbf133ecbe183ff40d1dde6223b41efdfe7eb8df5c058efba9f569e97086a25831c05afc630c8c0580002547499800028a2c03ef43f4503c97918d102f796efb63e37cb0aecfe82040730, 0x757ccbbf6a44f9d0347069e8ef287bd0858ab2daa8190000653f77402800003ef4028a2c6fb3dde5bbc3100b150dc040774cf7e18a505723802c006f41be05145b3d0c5bbf790079159e0bf29b1423348bf30e43eb3aaf4d, 0x9de9b820260238001c10400800018b67fc5f624570df0001ffc300ba9dbbdb8774501bd0a56f715001fcb819ef4a3fa00329dfc94372600c40003ff8601753b77ef26e19ec9af745002a003f30e43eb3aaf4de68523d6bb9, 0xe8bcd0a6752eb3d1ea78f6e943c23391c5f8ad53218336b4969aed04b6a7d6bed8dfdc077f91c001d11129b5000c5bc367f01753b77b70ee8625400a851601f7a0ae07b506fea8c4c09b9aaaa98a6cd8c18000ffe1803c67, 0xddfbc9b867b26bdd1400a800fcc3d6755e9bcd0a4725757ccbbf6a44f9d0347069e8f3bc7bd0858ab2daa862001bd0310df2380640c800de81886f87ff0c02ea76ef6e1dd0c4a802943ac5428be41deba874017bccb92f36, 0xee852945e7f62c066ff862b137dd04d4029f3ae3f819001e1805d4eddfbc9b867b26bbd3ba14a15001e56862e41deba8740e65c979b745298de3a9759e8f53ce08f6511d29ca958552c8991ae26aa980310000ffe1805d4e, 0x519dd0c4a80de852b80007d5f0510b541b123c656b121b0ad538bcf82e2ec6c0004f61541582cd958694a98ec36613aa0bbc9e2ec00693d28474890f8bfa07c7446e2566848e0004b410528740ef4188006f401753b77b70, 0xa9e445dd9dee77d487b751e95d93a1f25dee18bd428cbc4625400d828869472bd83d8ad4122e29decff205893a46a8ce4de1b00000954a3d8003d47b7519dd0c4a80de8361e71e856a67277d891b0001f73ce56a7a0007b7, 0xea1df3a0732765cdb9a14cea553c7b11127bd286c69423a4487c120bfad38f601f5c51ba33c141b000005d4eddedc1458070322a128720e7ddebbe0f3e81cdba8732e8bd1d44395de59ec9aef4ee852ad5fb758aecb9a14c, 0xf51edef16f2cf64d4c4a80e00361a513df2f626fba1633807cf40ec342360007b75192b5892b57b0d04a25fd79da400fa1679e88c5dc1727a00145ef401753b77b70ee8528038a80336afdba8cde59ec9a98958a9439077a, 0xb5d445467a8cfec5afc13d00001d4580ba9dbbc54370ee9bdc0cef42956ac317b751978b7967b26a6254070023836317b1227aad4593d8682512fee9003ef3c6c000de8a2c05d4eddedc3ba14a00e2a00cdab5184737b862, 0x4460000921e43c003a341d43c0037a58951602ea76ef6e1dd0a50071516afd428cc5e6709eb52f2f9ef9077a1e7cfba877ce81ccb9b745e68531bc752eb3d1ea78f6510757a575172bcefc29d27f7601711ec00004ac4f97, 0xbfa3c5e78711642efa0417e4a3c4006f401753b77b70ee8529458071516ad46797b137dc0f93d31644b17f00def9ed579ece61eb3aaf4d4a1cd392bab4b4d2b997405ffa39e7f4711252caca1e69288d010582b2003a3423, 0x568110030440014580ba9dbbc54370de9dd0a500703378ad5ef70c436157dff026625407b72b33bd5a8f123a3e1a7693d295897e3b4ef5cfb98250e6a520eb6a44f8d5554ade66c7b0007b7519dd3803d879cd0757c14, 0xcf62a14580703378ad5a8cf6e1886c5ff55e56409cef56a3c749e9423a3e2fed6269c07cf6740e4bcdbaaf52e41d439974529808bacf47a9ea387b1d52b53f9a4819000048ad15a001d1a1695a001c1811022001ccc11022, 0xde82a1b8774cf7bdf8014a5006249a819d23e3bc6f9607e434dc540cffa400fdab026a33db8621c12f02c82279ead677e2fb12564f421603200059022044000388bbe8105f9282200002ea76ef6e1dd0c4a80de852b806f7, 0xc4670f40d800002ea76efde4a2c03ef403322b3c27e2fc335a91ede61c87d60c9e685c0e014843bccbb2ea44f9ebbbccfd0452f348e93d295880c800ddf22850a9b2fd9e114100b61d5946a8604400005d4eddfbc945807, 0xa9c0537a019f23e48fd28b00e3c4bf48a07056748f9697832078800bc56a7c36943d456400007de87b6af1eaf2da52d48f100002ea7014de8067c8f92280a2c03e91f1de37cb55e1902b8bf67fee96af7ba80312a33d4216, 0x64609054bea0640007880ba9c0537a019f23e48a01faddfbc945807915dd33def75004d4f479795a7543f9ec0d496ba00324c1c94190007b03fc101ec001694eae7f62c2b8f4000b56a33d42160c4671f73d80407540000b, 0xe80e042d8f777dd49cf2c51ea9a1c6985358a31f95fd34207e37135001abe0a1ff2000007880ba9c0537a0193f5bbf7928b00e0cb786f12fca6c508cd6a5cc390face68700a421de65d97527aeef33f656a2804440303adc, 0xee86279af3e769df39a745eb3d1fb2740e6dd487b7512a9ecc902dee943c392f300712b5400ff8cebf147ae23076ac90000a9c05145d622fddd37bc8a0719ed43f50d1c75ae8829e41d1ea7f34e43d57a6f79296ee7a517f, 0x138f7bd88a26478a47f0b57c80c8006f4032503c97910644487c10000e02ea7014517a4c6c694ac45fa4503895a3c47f9200403c40000ba9c05145832d263634a5622fd22803ef4032503c979123a4487c135e64530fd54f, 0x8d03a81900001753b796ef0325c054730cf03340c8000175380a6f4033e47c9140516360197b6f6f410c281900036005d4e029bd00c940f25e462fc0bddfbc945832d27a508e9121f1588bf48aee99ec1c6f7e00a00788a9, 0x1fdbd0c356255e482a0a869a3e48da8c91fc003999602400000c807de943115e36c91b276728d192503c8cd11fc00348e93d29588788000f9abd2e46d592abcae07c000338721edb42dbf57ac91b0000a0792f2334466800, 0x55e3f80048adde02fa8720e4286f526f4032050bf0cd89401da91ed1e23253e1ea04408800019de9cc06c62f225624c5d046a5345b7aaf54036000029ea1ccba2f59e600677a0d80f83f8d48d8001d17a3807033128789ea, 0xf57d1ceef7f752480006f40320cb778fe1503f800019017bd3790149159e3c597e8943341f8d8e69ccba8720e42877d777c0444083e0fe0003f83e62f0f80007f07c1fc0003e0ce1c968564eaf0f800089589317411504d1, 0xc4f62778200c4000196ef6e1dd0c4a80e01bdf3d814de51296107c26ad48f68e91e30104e0b267f01c44889000a9fd7120e81c9561f5565dc81f6750a9fcc89df45eb24d4003b4ef5cf961f30e43d579ab29e69eb4efe8e, 0x2801c1f9590c58bfcb912b1262e821e8540abc31000de80641903fddedc0058890703f80a00737e18b4a0f886eabc9acf45197f67d81f0c40035787f9f76ad4613500001c7f4ad017bd00c8320280fcacf74def0583fdab, 0x430374003700710deffcad9e8f452d0a913810562bd5211d017e7ad768480357ae074374ea7ab1ba0037a019065bbdb800b1120e07f01400e189a094426ae7e3a91d2243e1a7062001bd00c832ddedc005889071dd37b8fe, 0xf2f1504757c0f6fc07819b1abc54be2c80f5fd893b00004b01120001bd00c8320c45ef77b700162241c774e01bdc7f014de401f49e9419c474890f895b0deffaaf25726c6eeaf9f6f482389c163d0277bb40e2bf2a1615, 0x313c037b8a9138fadef0967b7ec72013b0000677a0bb317411500bb001bd00c832ee8a00c4bd056a25b806f71fc02c0a0077997fc9013bf0c393db922592f91a76af1640fe7a230f602efaac17ef411fa00bb000065e80fe, 0x1e7cfba877ce805525b32ee65cd8d12fc812fb3a926472b53c7b75134a68dba8e5db0b5c037016aca3b266095b6188006ea8e4550000fe03201f7a62ff2f624c5c6ca0917e05cbc276f47579a70b298e7013b001bd00c832, 0xef8408058001fc02f7a019064053778076e1dd37b8623f4503c979119a0e17379722462e824bc5407a0d097b276188006f40320cb77b70ee8625406f7cf63f805814de42241c0622f63745d9a155e4ede62e6713d579077a, 0x58512b7a2d1914a6f779882f7bc803b2b65a40b9f37ae18331d52224380649982242f72d2b03200004a950220000480c819001c1e99019001bd0058190640503148acf05f94dc4a19a1f01f8d8e69ccba8022e41c850efae, 0xe20deb8fa1c754ca80c80001601c9982242f72d2b01907e4e6d13771a5c581487d74c8843109fc938456e81900004831062001a6a99862000dd9bd716e31c6b8df68e39c3361bbb5747d4f0bb307e000058aa5177bb3c296, 0x1e8ca9d03aae27c7f88089000dd9bd03fe2c8750e5c2e35c7d953aa0c400005ef407c0cf3c1fa281e46602965cce8c89032000a2c05ef41557bb796ef2f722b3c188536a5968c4a5840c80ca65053c306971d19968b88939, 0x7aa2205d800017c338ef11e2057ad96f800fbd05d9ae3570e1150a440c0e6825075cc2ec00029017c315d150d4834b8c71ce3b6cbb3ef47a2418670e4593270b41b19982ec00627de5bbc3107d43a870e9f16d88dddd671a, 0x88f4757c1435057c895893163b1502af17600005f0ce3b6cb88807de88a45da201b0375153d135c2ec000ce1c9411648dd00002c03a567daf49150e41b000005807e19c7788a29b65bd05da567db8171ba2a19c392823eb, 0xf22b987f00001601d86bed35cf446c00001601f7a029e19d9c6971d575be361da2e236cb620f4742e807938c2a1a905d9fa281e45731123174125e2a045435d6e0a7350f445d80005202f862ba2a1c76d9007de82efdba2a, 0x7cef21cf5091b18171ba0cf6f07de88dd1fc4083100001601e56cef11e2221bbea1f0408007b7225624c5a16540abc6e800016349c5b77de88b83e627dde01c6c7861c848a821281ba8807f49b35b41c904cd2b636000140, 0xde80641922e0c41f313ef29159e195b2de7c0a7867671a5c777c0ccd8768b88baae20870c937a7423d00c800032a2c05807de88b83e627de5bbcbdc8acf06214d8621122ef9f71a74dc7c6971643674b880150d6e4f889b7, 0x2720038417720c000090ddf236268eb4cb172c510058154de6ad9020016bad9a8c1ba001541bec0e360007155942ec000190c4a2c05ef40f88b8199fa281e4a605c711200005ef40640fb13862000e8b78f740640014580b, 0xf2fe592bc8bf0deded75412037e88080002580a88d8962d6ba3ffa82a800009180281809c8cf1276000090301761578eef8b05c5883718e38e4c9c8ddf23625a658bc0522d105072451b89c8007fa0acb41392720038bc1a, 0x6ec7c2e1f68bea5abb5058468e4ddd1b71b8779cf77634006c8621411043619888000dc02a0d82422ec9a6f40aa5349cf0ce1c4ef8d710e2dc45bf5c3bea407c88dd2b6ff415cf0df59cc8616a2020034d5bb2b600009154, 0x1c3433066001c338ef11e2033190321ce90f5a8870a619344388700004a8cd1acfe370006f20a8360908301764d37a055ee8a59b8b70204ff678673c31cac1610127381308286e19c3b64f3ee35c42e13361a5c5b88b7e, 0x516e8843cdf10e000093a2cf02e86ec4b1b8a2df852a8bfbc33d989e01bdc2cf8092c9866ef0cecec983ff1d575be066711e2dc438c71f209da38e22db10ece2c1e17b6ef1dd9e0324ea843d5ae02d7ea4e91f1c19a3f087, 0x2a9e5c438000241506c1211764d37a055111bdf803a2de19e27867b1747acfd1405abe46600dd8974a94ba981b8a2df8087b8e07f57a619bbc31937b607bc77cbbb1e23c40821016a2d270b087001c1e57901000376258dc, 0x45b3d38c161202003832991b0000094eca3ad32a72155d022245c9b24422000627a9c25317d89f2e44aaf42e722322f72af8ea220000120a80c05d934de8154908d810f3f2763fda3ad3339894a9c854162e87bc48a34c8b, 0x132cd86c71000c6103343000c00009088a3b12c9ec8b203e1bdba8bb564040001211147625b4cc0522e83fb7b5d50480a201c31b45510100004a45fb7f0d80bcb5a7f6d58091507698156c5c9b7fb3c15b8a31b11bb286af, 0x2681505d887c50406607915aa500fd08851601ad2902f2e018000ddb5ca33dbfa895a2aab5a35204dfb8b29de373b9c99bc2040034d48f2040000928bde58a05def40aaa5a25ef03139e14052a1b90bf3da9e1747054bcf0, 0xe23c5b88718e3e413b471c45b621d9b938b0784bb3dbb98199de3bb3c06489cb6da3dc05afd49a60c6881000c2d3cda4fa85e84e4003fd9e0360c25c1b92dfbb4121000376d74f0519ea06c4ed30807def5f8212408006f4, 0xccef1ddd1e3c1c05afd49a60c683300002401b7a1340a82ec43e282025016af918bf300fd088de40c02a98bf2e4486449052e4094b44bdee3add16f03139e2e3e7b53c2e8e0b687e1bea92d3524237130f0cecfc755d6f8]
private def sub_c_0_7 : List Nat := [0x4283306e80002401b7a1340a82ec43e28203303c8ad52807e8440559e03754b44bdee3add16f03139e2955c71b99ed4f0ba382da14ba617e1c33b3efae3aaeb7c525e23c5a9af10e31c7c82768e388b6c43b38b0785eddcc, 0x21201800087c501505d934de8220809fa280b57c8cc000c408330dd52cb46d70aaf6f2b40300002517f796280602ef7a055745bc0c4e785013473d8ba38312db6bf066d4aae3efa52e3630b1216be37327e4c4c22bdaf70c, 0xcc00005889bdc984148d2e31c337c22e033bc7ba189501c00bdef20c4a2c03ef43f4503c979198079a2fbf003ea74032ae5f8150d202292f6e803000024474914900a800044dee033bc7ba189dde02c03ef400d7228dc97, 0x45dbc7ba70000fbd02a58b53b37c2ccdd34e403cb854000226f7019de3dd0c4a80e01bc80580755cbf02a02247725edd054000226f7019de3dd0c4a8001601f7a0e43163e03308700004833066001c543306600124245a90, 0xde821c1162f44f62c64a9d2443a01100000c21c44dee01a02d17019de3dd0c4a80e005ec3128b00fbd1f8054b1222064aae5f80891823bcff45811000f6c48a6e8e8d5e2200045f516226f717b032189f8006016987866f8, 0x2f6064313f000c02f78e7b4c3c338ef11e20412c476705234b8c71c767c7d5d1e1778783ba6ef0fe4001c9c1006c89d883a11000005807de98bd13c871924882a00000c02c44dee4c20a469718e19be00cef1ee8a0380007, 0x2f6064316f1ee8a0005a6105234b8c006044151f810d683c337c71de23c43b42baecfc71d9e7b209620f0bbb3246277b807de921c911098d3e7a6c0c955cbf0444dd0b337c0fd40acfe59d8a8c8d569d8d088000a2c44dee, 0xfbd0112200b137f17a27ab608800006016226f7019de39ed30f0ce3bc4788104b11d9c148d2e31c71d9f1f574785de1e0ee8a00bd86251601f7a0220a8fc044797b1237c098d95f81641d4dfe0207ea1022000a2c44dee, 0xc226f726105234b8c768e18aebb3f1ce3bc45d9819de39ef88104b10785ddda245ddd1406f7ddfbc803ef42664ec90013d0f32e265046341508c4ca1100034b2bb0a80000300b1137b9308291a5c600cef1ee8a003128b, 0xc00044089bdc5ec05a6105234b8c76803218b78f7450089f62afc04541c035a2ecfb0f8671de23be3882bae38ecf3d904b10785dd9927423d1bd71f778783806efde5c0591615382db77d61641ec82a10bb00002c11507, 0x55c474ae68aa2cabdad3c11d089d4edc96d77417e022000226f7019de3dd1406f7cf65ec3100b45c98414f0cece34b8eaba199c6388f68e39c41d9f1f209620f0bbb778781d500604541c44227d8abf05d83a646c6c34c1e, 0xee8625407002f602c03855cffe1811507f2e324332ae23b458743fd53adf9b5f685f9726e8022000c5bc367fde8a2c0c86200c336250871137b806ac2de3dd0c4a80e005ef7780b00f5005194f9d69463fe8799648033360, 0x6e8510c3019001bd3cb79700c02c03b4c192488f6b4e45d51c0c80001601f7a28b03218844deede3dd14018900c336252c201a21c1123055c04e83f9719248ad08e8d5e018006f45160643100619b12843889bdc035616f1, 0x315a1f44361d1a0e83102080e95b024250c00e8003f07e22d43162a0c4001c30b70c40000300bde8bf19cb3fc089581d00000dbd0c350c9a3506fecfb03e088006f401741c4d6efde5e5803007744a00c481955d7891820b, 0x1b7a00ba0e2680ca9600fbc9255ab519e58111a107558ac6d410b23b2c901f04400005d07de9e584d01952c01803ef24956ad46022342b0874e8bf2fedc6491cf51dd378de26e3bbe1fd0c9a3506fe81f9bf1ba80909, 0xc2221c0070a0e81d00000601601c3071de1dc42128430c400003ef4f2e01805d071340654b6f24956afdb8c9ee9bc7cb5e2100dc7458226f20e83071de1dc4212843044003db80b00f6c82222a0c0000036f467f01c1003a, 0x3e4d5e79480e1a924e02200026aa76273e491b5781900001805807de941fcbf96135bc80ca96495dd1b8de2b57bc5467b7238324110aa0c53bc102fc7b0d04a21b890f7f5e74d803e859e7887e3aec41c80300600030874, 0xdde02cc400600f78801bdc45d6afdba8ce1dbc5816f0e3fcf8148cc027bd277afc04008b49e9423a3e08e5fd69cabc0f92b9f6520deea4938d56d82c84abbe99b0040080001480b45c01803ef47b0d04a21b890f7f5e74d8, 0xc806a04400003ea6f786ef01662379711e21c7f9f5b2a13aa9176f40ab04dec3ea8061c0a210d04584d503fd0582d4a4d0310e21c006ea85021c0001f017c438ff3e5f8081ec14479f00c38022c340b01c800e0f73811000, 0xf51edd46711e21c3b78b02537bc2d9509d55c5b8c768027bd2f1004c5e44ac498b6a57dcce0aa03e0e4558877b6090441a155e3b002000f6fc478870e198ddf8ff3e0536ca84eaad89c5ac16c354019c7a3a01e4b91c6478, 0x6e8d06250594175e2d5a8c0080037780bb6542755711e21c38030037b88b803813311bc378a9bb56c09467b7009a47c778d04add1a090d371ab2a0379293a425e03910e291ed8241100100000601600dee22e00fbbcc45ab, 0x10f3ecd0aaf1d90dec488700007f48694a82a8276aaf10e0037a00300cf7005a2e03201c099ed8940351803a07200005db2a13aab8b718e23c438ff3e00c00dee22e00e04f7a6f2dde013ba38e500625a91ed1e289c3357f, 0xfbbd05dabf6fbc1bc889de3c338d0d202a04e7788f0411bde785d056174004bcbc5a4444800de800c033dc0168b80cef200e0e4553a24956ad467b710f7dc44541f1d6749a83900001b7a5fdbef50444000f6ea334801f, 0x102445df6f06f3bc403eef4176ad46713e12ed435f8d04a434dc540d2007c7005d6a42d45bb547349cc2e800e105e45b800486e505a800de800c033dc0168b80c804e3bc3b886f20722673d825371e3486d4003fa43c7691, 0x1339ef78379112f9e84881222df78671a1a5c583ef3eb8770835b76eec86fd428c6fdda0f8013c5f625a919c3a560171ccd55c64ec8b7416a00005ef4006019ee22e0320138ef0ce35c59bf768e1cf9e84839e21bc84ce7b, 0xcf7005a2e033bbf790070260138ef0ce1dc6b880151a40e505899b579ed467b7de1bc5bc8890ba2234801f16b3bc478202391bdec14479e0ac4200400017403806de800dee00b45c067796ef07282ed5fb7009c7787710, 0x45c01803e7b311bc378dabd58189bc884001bc805a2e00c01f7a4185182200f839460175257746e3bc4310aa6f33642cd8daff4301c8005006255705d000a3377ef200c02da0944d173ec5503274482c313710720037a003, 0x1601dd12803123c433089001e5806804108000dc10dcfec5aa000400001805807de800dee01345c067796ef0080e7c680d6e8d04869b8a8007c42371744a022520b1336af8828ce1c3837c059e2d5ff8c2270060037780b, 0xb7e2ec82a27180220007178b630000373dfa2ee92a245c18e85d800672ce8028bb00004a158b700001805807610f9f88f104521b05a800e1423c4780070430047800006c5b7a67f0fe7c8420884135027594f8fe013c3006, 0xe2dbe38706102b6c233861001bd00187f3e421377ef262de1b3f80601601c02088519e0504db1a8028ca7ceb4a31ff43e88240225257746e2d88acef16c3a2b4688f16a0ea77afc040991ec0b7d2674109c51d489f24e03d, 0xc000005b7d116100458000061ffc36f4111e5c05d0715519a2200700c7c8426ef31056778ef01933bd7e0204c8f6349e941f047104861e31c68eb829e186f4a471dd49272d95bf454b4daa889001bd3cb80ba0e1ffc30d2, 0x1921fcf9084dde01805e7b311bc4ac8600742d43603a0001b78ef11089c4302e370d8b7436000e1c1b788605c6e10d6e86d001bd00187f3e59ef78eef01662044797a0e213c367f00c2aa224661122d546060bfbc76a088b, 0x32a00c000030ffe1b3f80601601f7a1f2de4210447971920e9a0944371a2e43dfd1540c9d111d518929b8cbc16b3bde70200740037a088f2e00c3f9f2de5e180300b00e0e9b8ba25006247886607400003803f0dbd044797, 0x981e47c91403f401803db1f1be585767f1062010583a00001805807de815401e7ff0c0e9174c307dbcb7788452c45f80678de0a0283f971759ecdd0c94162642ef10a2f79387374370ff77c0ccb250f78b235ba1c617e227, 0xc41800000bde800e7603acf7bc14b6f1dde62003007b562d42e800017bd001cecddfbc8fd00600ea6db8c8a7440e9170cd6a47b478a0b1327ab8805de1d2b78eabadf16c90f94cd89621c613a07400005ef40073b377ef2, 0xba1b033000017bd001cecdde0eb3d98800e180554ad00c7e812ef052c56778f91f24502d5a160c47b03300000e01805ef40073b0fd03acf609777988de0a58accc0b63bc7c8f92280335a91ed1d23c5bc90095a7b02e86c, 0x1fc20433eef31001e56ef1cfec58575fd51933c2e8ff5f81878c71ae37da38e70cd86dfb8e8f4e236c9d0f10452ecd151924d4eec2e800017bd001cecdde0eb3d98800e180554ad00c7e812ef052c56778f922801983f9ec, 0x161805500700dbd001cec3f40eb3d825dde623782962b3bc7c8f922812b433693d283e08005db56a33d4062bfa6707f81f0407fdf91a10ba0037a003f22503c90661f04034a00b00c7ea604ec0759ec12db10c02ab78296, 0xd0fa209968a6c4018006f4016018019fa281e4bc8cec0759ef7802552c01fdb7b7a086140180000e01805ef40073b0fd03acf609777988de0a58accc0b63e47c91400bbe5c890dfb4b7d81ca8cf50859ec19c040fb803800, 0x7ac830800006ccc30000006b9c2e800006ba41d000007bbf7901c6f8a02328557bfb28bc006ee9bc49e039d640180000701600f6c37c914a6d9a020c6db276733207200005e10c90cd010000007b8405800007aec03800, 0x671a2b46b7300a00343b57264d8308b3cc0f825ab0620018d343e8841483703e8d6acdcf04e8af4ace8028050018d300ecdd961840003a1a01800003a98a174006efde40700303a0badc232f747be624bc0602781841d000, 0x922f541586c001028c0797f2c19b0a4ae42a252a7627895535eac9b05647648866001e5bcb9808b818a40c8290e1980021512953973126a6d26c310004f7195ef9780abb2b70a95d7691cc76b25b78e77d93c0c3a2002862, 0x110000910e4d5f05237084001c554a06600008770a7b52a0142ab7cd95028334680db8bc8958997c8544a62785d57957b03d5d500028000241b63cdeea714ff3f86d0015384a6278948543649bd203a6a03030da0008ecd8, 0x936f543081c42b1e4555ee3da39c448000abb2b65c657be5e35d89b0c3b375913c41422573efbc8e27430800d0fa2105089671a2b46b731120036ae87d10dc9abb37d1b5bb08b73672d9a92f485c18e844800f23bd77b2f7, 0x8cdf410800440825e582b15f6b10c8490b80038684909200381e98d2fa6f4e2ce0e6f002e049b9e1240000300b1d042021244393db3ee112882373cb0c2070ddc6d9ba2a844800006017dbfb68e821267888042fb8910e4, 0xaa1876502b918503c90ff116003dbfb65aa22039d0710933c448005aa2206407300000c917b71c9e18028210cd1d0420891dcb5686055134d3972ecade4a0006d4152c92bba3719d3bc545d470b83a1ea81f0562bed61e2, 0x7b85ec5d80024009d87a482580b45a80011239045bd5116000018211c822c425070e723015eca0aa0704789911600010fb71c9ed84581c1dc23c4c88819133e8388b0004887249b8f28544c800f6e2aaf70e752623c00003, 0x380342a861d94fb815d0c5cb5046692ca8e5ec668004128baa8db319a0001092211222ed7c8e7ae8242c2201c8d3bdbf8619d41c9002716a07006aaf1768b860418a82a2c642c9a182aa730c0001edc674fb5d63000012c, 0x8dc684606f20380342a861d94fb815d0c5cafcaa082319aa2cb7d4774a050668009d2fe4a50bc19a001101221c91b8427b78146efb646d9d239c600000424887208969c22d100c0108f2e370cd11e6ee3688b00000fc37b6, 0x370c281a4e71ba000a0792f2286a68241519e5e679a719a000dc5af44022c10922f6e393c30ce7af23866dff2402d41381c01a2ec0a418516b25613af2fd9e01c0b500000c10922b5f239eb9b841288045fb71c9e1bdb084, 0x20991b987216c266fd6ef97f09d88100051441082000df9a7f4df370eaeff097256c96e380047208000188302058a0297b40560b3381020000c0188b11659cf3805605640481000e096e080800e883ac75800e67e8875800, 0xf3b7e346a62c8cd87090b20964080028a09612c0069dd31bf34f875785c9425db509600001821038302ff892dedbd779a090b0880917b71c9e18675f65857b93cc7bf1c6866d0ddd0fe9875f9d66f2cad268dd14409310c1, 0x4c48815e170a15cc3a60752024600028a0ea1d4003835e045c00003d0e3afceb37c8da3745170209cc0820009636cc7390500000c1081c1817fc4930fdedbd7799b84128807278619c409788e78f7e3aa38dd607a1fd30eb, 0x3735948c646238ccb6c6d92424d014f35e689509a85ba1e410007334884d400003f0dedacc1323924d000012aa64c800744e0c48490800e6648490800db6ab15863dc78ce890800c8d8375dee1d95b602ab34dec47000209, 0xe65d01ed3f2e8a59826f475bdbdf802536653a05a800053cd79a25426a16e8791800000c03a20f6c1606681cc28408dda09f6fe18605ff5177d978cda4f2c3cdc547f1b7e010da619024992ef6debbcc721054c44118e917, 0xf1a39de7da67c808c16c9219a0000380b0066e10485844022c10fb7f0c33bdb0b5c283377aef6038c3c605ff64a248641025166eea3df6f1de35788e7b4d7e26d631208ec015fa604ccd18e9173735948c73eea043dda065, 0x413edfc340a19be1178df65177ba7dbe4f1c377d34b220a0b466800117029100e416af2eff821124489f2f8619c33545dee606f923dda605be3a588ddf4c3340030f116880720b57977fc913e5370087dbf8619d51efb78e, 0xb5e6e05abe57977fc1c76cc2950557c0a91c48006827176052fccfb5160500008b4403905abcbbfe489f2daf043edfc30ce1243340e14091c09c5d814beca2d64ac275e5fb3c03807000045a201c82d5e5dff042248913e5, 0x9d225073ba3108003db8ce517539d1e7c1cea4c66800f6fed9ba34128934c5d8000063901088b0280e3dbfb60abb285a940f24212678b5001231ea82b16a00001f6cc28156463d5d940ac1c000116084917b71c9e1910209, 0xc258609a700c50db09a0000562c09a5a426211fbd740268001451342680034ee98df9a7c1587130eefc23934001edc720cef6c2ec66ca2c4e2526b8bb001edfc35ee1cf7d88200016a070720211160501c7b719c2105d8cd, 0x6825126293bac0f3c508d0c687ec319322640037cfb7f0ded9ba341ac1e34685f65e2136d374005bde89d13b001c12ef13a0004105deaff6e393c30ce19b28a3d894425e3afb4e76144e400021244392594b105a4d4000b0, 0x98a4ec50e463f7a925413b0003901088b0280e0425ff1242d40e122f6fe1bdb4b2f4c4e5ba341ac1e34685a6becbc49e8000060505a81c1c8084458381097fc820bbd5e24b79922f6fe18677b6268f95f2135f4ca849cb74, 0x89e2c8b97b42760009913d1c8084458140702d40e084bfe4137993b290f90a51320002c41662819431879e18eaa12cb95a4294001450c618c00018830ce0520000032643901088b0280e05a81c1097fc82092de64d7d3139, 0xac11ec681b9bec45c9efb84ea380a4730f59d379a162aedcc82db324a940899000e41deb9f7400ca11e2870009a520003746833589e800277de879f40195c94238b22024ec00730f59d57a6f34e4aeaf9977ee81a3ba38f7, 0xbc00005803028224476f66f82681f50745c0641c000042390458140702d40e084bfe41099099028000038030282d40e0e404222c1c084bfe4105deaf19024b7aef3245edfc30cef6cc94993e5277e99d8026272dd1a0944, 0x116003a270611222400733f482240000300e02c0a05e2082ef578c8133e481089218bedc7278619ded89dfa67600989c8866e8d04a25608f6340dcdf622e4f7dc2751c1140a47552e414709084001cfc2f05e00017c2f738, 0xe61de8347403300ec1d800006504b86a494a264001221c833a3dbd23424d5e988b00000c058140bc4106402112448872099177e4b57c14108f4c459357a4f76a708400000c0585e2082ef578e419de989c94479e21443089, 0x11751fc73cf10a2184483b0008807278619ca2c6ec7bf1c22c000030162106030f4400502f104042393c34b1116a2c1dbdc0760000180b815bdb7ab0f3701611005e209edc7278619ca2efb5475e3e3b18bcf25621443099, 0x5166efd33b004cf72fb5470686e4433255e245fc6bda16f69afc4da0541beb28d623124f9f001769d005e84d002003a270600200400733002004006960020040000301621187c0a3708800a05e208084490e4f0c3381dfa6, 0x1a5f89a58d5160aa463d95422141d801000a281d83b00020865ad6a0d195ef978daa237656b2f4a4f01d800440161fb02a00000c0380b02817864021124317db8e4f0c33bdb1041088802c209371029878c0dea0ec8113b, 0x1c129180d00000c0581407031400f6cc280341b855e95d4b656cb042df1402d9ee9bc57903bd9a004000ea06a0840038206c0340000b006050109221c9e18677b618a178490c8003bc80e37c50015686792ee82f36534e, 0x817e6c720ce7e19f25147b2880d80000b00e0068276cdebbdbcd0c8f377fe0581c85de7e1012cf6feda67a7bde626c5802b01b863d6b6c7738a3a019a162ed3daedee7d4bf9aad7029a399a6d9e8f904b2835001b776d814, 0xdebbdbcd76c1917fe0581c19add3c37b66835801c306c8dcf98283800002c00d04debbdbcd76c1917fe0581cf6fe1bdb0cd2e0dd1a0829ac1cf9830380004ce9002606e003dbfb60034137aef6f35db0645ff99fabc0e42e, 0xa4e210000074f7b6037933a402244100000fb601782eca61bc0012c8400d81c0005142801b00000e0068276cdebbdbcd01c1917fe1740bf369efcf92c8400d41b037071b601d83500001d6be4c13a0ec0000b007edc00d04, 0xd5f02c720ce7b2f3ca20990018df24c08124000058030034137b6f5f35db0645ff8160721779bde60d7036120702099a7b7f6d33d3df86266213d6bb9e80ed3bd077e7dcc39a962d1dd1cb2e4160b6c5ba341ac023400704, 0x3413b66f5dede680e0c8bff0ba05f9bde60d7036120702f04108d05c2831a646dfa0d40000b00601c00d04deccd379e12deaccb6c89258d8db2465812c2645866b697b6f300a0001edfdb001a09bd77b79aed8322ffccf, 0xd5f17df8c214f35a5788519ddd5423f7ae802d400001a09bd77b79aed8322ffc0b0390bbcd835defc00cd082de7be450fb7f6d33e0a27bc8d9484b8991640ac06e18f5a235dcbf1e809e7bd569eaa144500005142e446800, 0x2feea50209900000c00d04ed9bd77b79a038322ffc2e817e6f79835defc037c99a104281990b511b8605934a1322584be3ecaad9dad65c06a00000d04debbdbcd76c1917fe05f9b06bbdc0e42ee0066b79ef9f6feda67c14, 0x16a0001a801a09bdb7a873a88816e15881f6280000eec5e264000030034137b6f506a267a0725eabc83a810fe6553fa291beb20d4000030160d400d04ed9bd77b79a190ed3bd73ee61c87aaf35619cd392e8eefdd1c8df7f, 0x11fbd8470ce97d312131b86541e652e36db0cd06580001600c5a8350e7c30660011334137b08e039bd7c37b6c4e85587d7f7e0c0d95079a818d86011c18a0003831f1723000069a76c2e4000350e60068201cf0ca2ea73dc, 0xdedbd7798e4f0c33bdb1f0e2db138c5a2e34e83b471c053c3085f13e3aae9ddf10766e86d91e1b104687db8c0e7604a819f7247d1bd12424b8185a8c597d31065a20370ca8b747b94b2486b87300001c058350e60068201c, 0x18b2f85de2742b31757963afefc23d8136061dbc754046030123e461960000580306a1af8ff3e052006826f5dec4688df0edf1b11c619d1f62d40e08f132390672200b11ee6f9a14f3380628000160d4db801a0807047899, 0xa09bd84701c245edc727b645d89d0ab0fafefc181878a81442beb502472ada40728443340070d1182300000b0060068201c06a23c4cef611dbd47278619ded83591b2343ef8ff0e16bcfb7c0cc053c5b62718719da0ced81, 0xe2f00046000e2aad8398000161cc1a9b70034100e08f133bdb7a8e419c32ec403f1e9689bb8d2e2c330fb02972770f873a6e7dcb046710442554cf713a882d466cbe4401623dcdf3429e67003f00002fc320616a0041a899, 0x1b50ad4ec4f514770cd107502c23160b35fc66800c4f53836d451dcfc04a44a42ac0ea067fd2007e6f85919724748e93d28476b04975197101782d7bc2bc3817de359b78b07adf03340002b0e62338b37e2188d465800, 0x2339272b35e4da4505cb9395806c0d800225bd74a0af0e1cfb8ff10e22f9c8150922c4080069ab8c4080006d19b2f8890eedeba4659b0396a434a7d16b0a0ac39a341962e4b40cc727c338771bb84eeb8b37e46a77a110ea, 0xd2007c65c960b39fc890ee19d2cd45ee1d76f481782e037c638d71b119da38e70c63edf924b93e3aae8666c42296ca9f38c1de543524a6036000896f5dc234b8b37e3e1be2e1f09e1c1eb885c2e23c4df38a576b424aa916, 0x24d4d87406d0001b466cb397ca2ef7691d27a50890ee1d59ff4801f03737df782b0e040a4b71a519c5ab05a76fc5f11e6f70360000901fd219fc8ee94d27a4659a8b0b232eb0496518409e901ba2a4364bc2105a06c00012, 0x21acc8858ea92f46c8490400125a8d5ee2160034d4c2208000660af057a474a11d19b45ad433221be064b8ea92d792f71020003ab7e8efc680b875000e2f09c778002dc3a3806185d83a8007155803a00069abca33400479, 0x4801e45fd9c2480019930519a48c007172d24880001b0dbe5c8c0ee7de46000012057e5f7aef6a88f9f88d82b65aab886c3e2dc387df18e34332c4768e381c1d99e1776649d0902208381d3c91a6c460000af057e0648904, 0xa6c73e4dc9121a4c8001258f2f569b1250010800fee1f2fbd77b0eea88489f3f11b05aab886c3e2dc387df18e34332c4768e382e623bb36bc785dd992742bb091924a5b469ba3411a158492800e1c0bc17653c68cd37ee54, 0x37b848c01fd5e494158af265e5f7aef6a88f9f88d82b65aab886c3e2dc387df18e34332c4768e3848dc9bb33c2eecc93a12044109aba76e8d06b08d019f468b8124c6906c4d8cf0002a873deeacc4d40047915449873dee, 0x1dd5126ebf07cfabc3feaa197c5a48f1ad23a4f4a11da2d5824b870519086e202d0d80000d8cf12953b13c4a0d9e5c774df2040ac910cf00069a6ffb603fabe8b691b3b2469b10200189c4a54e894856a686c9361b000012, 0xa2bc58b1f18defda0b70abdfb4bf3006d001bdb7a8aa8f3511f3f11b05aab88716e3fc387df18e34332c471c766e4cf0bbc3c0ea8810cb2d040800012154e9f48d2da2c9018fe12204003c005942a252a76270d912bcbef5, 0xaae49000707b8a48c005a851934eb007f230000659682080023cc9b24c408000120d9e037a9020daa2e17e919220ad1a0cb7aa5a2a23937cf608368000243bb7a86cf00165f84ddd5e1fc368cba894b648be705e0bb48eaa, 0x3c0ea8600596e8d04a2118f1b46d82f68776649d0ec32463a875000961bd7c010d205511f3d82e23aab8b718e38ecf7b7101f76238ff0e3c2ef0f00cce34d07c68d060e48d391240e146eabd5a3ce48c003aa8402e417b1f, 0x1721b00001b19fe00364b0debbd83690d205511f3f11b05aab88716e3fc387df18e34332c471c766e4cf0bbc3c0ea8820c01d442c0d80021b2c37af80205511f3eaae2dc6b88f10e1c3338fd82e31c71d9ef61f7620f0bbc, 0x1141b6100a7c699045d7a3c92408006bbdf622b7b6f5dfc26c53eff1723a9a3fa3c7a4099d66a14e00379e33deaceb7a337c7396f7efa36cf8df24b4620400320e36dfce436fe53dc03a80009b13b90727fa30da00057b5e, 0x3e2463d18b9c698e720a0d6ad8fd4f65ecbe38c5c800d77bf9a3effdbe2e52f8b37219205c800d77bef24e4f175c071a355c7acdc8c65a246460006fbdfdbff6ff014bed8891800dfad1f0c36c69fa008c000dea1b35defb, 0xac11ec68305aec588402082e391b2901b4962e481000dedbd75defbdc22e72364ce0240bd19cd174dc0778b90019332364d1c6d2c59b5f6738da1064bcb4e414f657cbcd8481000c9b8f1a58e300004b7aebbdf61b08141b, 0x37751e7078e60e9e63f29341e84201f00246be877923001c478870eacd67028123001c282805000002c018350034137ad447cfaab8b718e39c478870e199c6a838a003823f7b08ede7edc7278619ded85dca2d5edd1a0944, 0xdeb511f3f1136ee768381c11e264720ce2048802c1238f737cd0a799c048c0000b06b41cdb801a09bd6a23e7e22e7481220133bd8470587de6e104eaae2ce86d10f46f5c407dd8872c787870cc14007379fb71c9e186728b, 0xc8d5f06b9624603000000b1400fc1a9b70034100e08f133bd8476f5de7edc7278619deda83d447cfc4755710e2c64b8c71a73bc7091a2ec4f53a62cd77e0a4f578768f75f3c716246035caee46ca5bf5969240000d400d04, 0xa813141f9b718049788711e27c778607ae7dc69d5878329cb286d7d2c804d1813231c58780e5765a30000647c1e63899000e1c64b7c12500000fc70a006a006826f5f6fe1bdb0a5e23c41cef1fe1c34b9f0cce303003b71c, 0x380d447899dec23bdb8e419ded91762761f3166beaf8f6301f83d28811d1c8828a5e0996bc9132e92ee1f162c7c6b1f82932c3000000b1c80068201c06a23c6712416b89fdb7b745d35f57c7bf1c8545030f133e1abfb03, 0x1600fc7001a080701a88fdec33a4902e0decd0cbad0272e703c996ca84e400707bd44e40000701628000d040380d447ef611c3906712c7a4f6a978265aecd1ede3c24a27892800e0f3049280000e02c0192416a28000d04, 0xdedbd7cee8d58ecdf451a1606316d7a090b02646408ef6fed9611a65e31d26d013a290feb058e24a4e46c249db0b5cecd3c2f42905200001600c00d04deba1d9be8a343a201aef332eb41258d873942ccb3596b192c6c000, 0xdedbd7db8e4f0c338db83f2482d4604be9888802c20937022e3de87f3be38d0b37d1ba2998ce71489e66d784bf47bd7f37a3e043b8b5a207e0000580300fe1800d04038338504be3703901a88f16a8823df8e9cf31045e87, 0x16a22e5f0bb45d89f57967afefc23d87af1c830378e598a8c04580006a006826f5d87609f3d4416bbd852f1be2ce78cf81c11e264720cef6c8802c47b34c6853cce01160001a83fd8694ac103f00000c50001a080701a88f, 0x757c42e106b0f034b8b72ce267d6beb763e170cb20f4eec04d183772c239523e57ca686c520000160fc50001a080701a88f133bd8476f5de7edc7278619dedb61f1becf60b8b73ee3af9c52b9eb8640e84d4433edde66928, 0x17622cdb83f141bd8476f5de7e1bdb0a4e23c438ff0e0f3cf8528cc0521dabe16246035f2a646f46cd0360a723153052000e2b438528000060d5177b70034100e627526513c708b36e2837af86f6dc75f3f0ce1d5139f71a, 0xe2c2800000701600c00d040380d4478bbd5e2804cef611c393c30cef6d1eca24a2c4e291f83d288141e3a0130514bc132d792265d25dc3e2c58f8d63f0526585000001600c1a8ce0034100e08f1c85125122ef6f89d49f8e, 0xe31c6b8e70ce3aae866711e20ecf8f9e1754ef0f003f0000d4500c5b100068201c61e22c1fef5a8848df3eaa3f0558a9db2e2db138838c6f568b8f8f21e8f245200006a22cdb801a080737a8a0a9c2d481544052f9f5571a, 0x2ae2c14f3eb860fb77ef26f8678473f07201e05d67b3759e3c702552d0441a800017ed8670e40034137b01c06a264478a0440160628a416b1ecd083f1a5c5b7c5c3e1c055c599e34d3813c8010000d4500c5b1022cdb83f, 0xb62dd0a218614000000e913b5279ba08f00000c0580100e34b8b6f8e1c1ac0ab8b053cfae18aa06bbd77b01c25c67af703f7e0f1d835244b21bc4008b0002ab885c207d7b873ef6967578f203f00000c058d2e2dbe38706b, 0x5016266046226e2ec0000b0026e02c2201a5c5b7c70e0d6055c5dc307dbd8cf4df1549e64f4e0d27a50d092b16a0000080be22f9e8494482213c520f886e45b24e37cacedd9a0a5000004a23416e8a8357780f0358452000, 0x71770c1f6f633c0a79f0c5defc01b587805f2cc2b8885440224b0c500001c0580107dbdb7c70e0d770d253710ae9659a1143b72f87288854002062800003bc80e28022462c9bba354051060000e2cdd9100584122d77901c, 0x1c23200000301601c00f166eccf05d8c025dbe387710e22f9e848c51904507c0ce5af91ce3bdd13a3140000b00e4588a6d819c33800653cac2e86700097c3204400819000000ba35405106400001600469716df1c3835815, 0xb8455414f3e7e023c5007a0f02964f0f886f510419161772a4497012dd2582baa3140000094a71760000180b67834b8b6f8e1c1ac0ab8bb86dd85d8c007dbd8cf0c51557b873bc710632041800d23a3145dee1a174dd3a20, 0xe21c45f3829e7d27ad88f886f510418a50f071deeb6b4952582b82618000000f16df1c3ae15c31a41ac0ab8b2aadf85dca9e028f24b0575462940000301600469716df1c383581571770c1f6f633c4b99e08be21c45f3d09]
private def sub_c_0_8 : List Nat := [0x7badadb8e36c902786400000602c008c014034b8b6f8e1c1ac0ab8bb860fb7b19e25c22f887117ce0a79f0a41f10dea208314a1e0e3bdd6d692a4b05704c31400003016004500d2e2dbe38706b02ae2ee183edec6789708b, 0x4458c06e8d04a2083541a43c0781ac220c0000b00200c628c014034b8b6f8e1c1ac0ab8bb860fb7b19e25c22f887117cf4243e829e7cddae17761f10dea208322d2cc529fd3f6321c8636c91953670ba106000009c7, 0xb8422c41ef507c0d419b7c74450bc89fa52d2797311210600001801116cf04181c5000cd4b1fa1fd2788908300002c0088b1a5c5b7c70e0d6055c5dc307dbd8cf0a04f220f48d9d14b05357f809c020c0078eb3b1ef578a5, 0xc2f552c0f8106fbe0b6af1060005522e4ca3a44180001600c008331a5c5b7c70e0d6055c5dc34401617401c6f9300cf08e816fbec48619de0d4000830660cc000b50393001a8331540cc0000300234b8b6f8e1c1ac0ab8b, 0xeec20fcbd893171b06fcd18be2a9d10323a5dd1b8a4a5d2e4d0d9b74a533423059ab869df741f10e1854488ba860c80071554c22c00003b121576508b7df3b4230460016240feaf3913a54608b00002c018016f82380e4ef, 0xdde071be05533c23b656cb065e44fd2d1154e88e92e6ee8e4fcb912316094230df540164d0d5c34efbbd40409a5b36c7c3f064000058036f823869716df1c383581571770ccf01cde5bbc1a83345dc438887d053cf9bb5c2, 0x8ba1c8db0eac9a21c0070ce7c97bc7691d2007de78720e99b4418009be6980f83db08c0c2d000a9acbc230000168b869029e7dc5ae1cec0b4064c104000002c018010668b869716df1c38358157161f414f3eb86ddae1776, 0xfa0a79f6f8e1c1aee1b76b85dd80ac8643781849167664cd518391c9a4c8599b60fa0000180b00fc5b7c0831a5c383581571770ccf12ee21c443e829e7cddae17763e07ccdbb9e4a5334b39af460e471be6248e63899335, 0x7ce8b90adc285c790235447824b9f86f398b425bf709e26ed414f3e3e0166bfcddbdcc0c3c07ad5f50041887d86e4f50b770fa06c65a6dc939b48b0727b3084118931401c80069aa6e2800070a12624c00003017abc69716, 0x42d7dcce01f7dd3406586183ea2419800017c5b7c70ee21c45f38d20d6055c5dc2b860cd1703506589d0a840debbd8cf42e3c811aa205af001c81900001600c19832c4e34b8b6f8e1c1ac0ab8bb860d4206f633dbd788711, 0xe2f1243900000200c803ca99e185463cbbee07c2000000200e77bd50c20d40000b0060caa7716df1c3ae10d20d6055c594bcf7bc1bc81cde2ba42aecab86df0cf22e053cfb790d3872a2f885893171b06fc0b8bf7d9467a8, 0x872a2dbf768067a43c0781b5961c3983300002c008030660caa701ce2dbe3875c21a41ac0ab8b2979ef78ae90abb29bedc36f867917029e7dbc869c39516dfbb41f00b80d7c8900080f282c8617961c89101f5d56b019800, 0x2c01832a9c0738b6f8e1d7086906b02ae2ca5e7bde2ba42aeca45d70c14f3ede434e1ca8b6fdda348780f036b03982b0e410000003e2dbe387710e22f9e84832a9d7086906b02ae2ca5e7b1024440e6f15d21576522e, 0x6be44803ca0f4164c2c1f0869671b334066000008030168b819716b8634814f3ea9dbc869840df1c3835815716df0cf01c067e5ee114bcf7bc42aeca872a2c2e035f22401e506179607d74b7d6fdda0f8072244baad607a, 0x660c945f16df1c39bf4b338d57ad28aa0cd258200430001cd1ae12c31c031436c0800000180100e02c1928b1a5c5b7c70e0d6055c5f10b840a79f5c3a9d0e51714bde4071be67b1a6154cf6f1de1b29bc833f2de5c2005c, 0x370fbc15daccfe202a3a5960c10c0000b0660cb8b6f8e1dc4388be71a40a79f5c36fc10c2f84008000005982081e5ea26f50800002c7805161eb7981c3761024b51a24c07e37040000163c079606b6c4fd07a00000c2c780, 0x1d34685507293dbcc337973f5234218000800cc1928be2cdfbb40d2053cf83d072de7e5bcb8353f56c43e8000e60ac3907200001c05dc33052586e0aa4b2c1ad8e8b0f40000380b1a40a79f716b8660820033064a2d10209, 0x660c9458d2053cf82005f5f823ac66f6080000058400660c945f16df1c39bf768b8610c330720fb9fc0fbdc38d7dad2a8c2b134020000a356b10487d00000f79866b181980000100610019832517c59bf7680861f7480f8, 0xbe0bb2366b238cc8490bfc902ccdb06600002c0183306434b8b6f8e1c1ac0ab8b6fdda2e1840087eab7903ede7bd77b6f9c25bf49719e478d782f82e0df8d33033466517724e3617e1000071789a17c007152ea10c0000b, 0x1847184180001600c00840d9415779e06c241981901c37634b8b6f8e1c1ac0ab8bb87bd8cf0335162a93c8571161c83ec9603e16270081001a43c0dac0e40000180bd941577a92ededbcc197166fdda2e1ef8087eab7ca3c, 0x660c94587d03efbc3a04909200001801d941540e716df1c380a8d210e22e3e057f1cf1c49800e2a5b44380000601c058400cdb282aef525dbcc19832517c5b7c70e6fdda069029e7c17c5d0bfc8c4732c6d85382d18355e, 0xe7d2583d03f0e8000018400cdb282aef525dbcc1983251634814f3ee2d84b0308139e3a44189266424c3e849cfe1642c57f0f41240000b00610365055dedbd7798811062499ab32c9a19869716df1c383581571770ccf12e, 0xd6055c5dc3d941577b19edea4b80e6f30660c945b7eed00a79f0590b01d11af00c50db30c087218ec03d05778e0fd8303f00000f7a92ede622c132420f400001858f00100336ca0abbd49701c0660c945f16df1c3869029, 0x30848840800e10be03d00001600c1f832081b282a81c37634b8b6f8e1c1ac0ab8bb87bd8cf6f5517c4388be7a1338234a791d2126370fc0e800019832517c5b7c70eabc308e304900000c03801016124200661a5c5b7c70e, 0x20cc1928b1a5c5b7c70e0d6055c5dc3081b282aef3debbd89719e0cc0fc3a01f4414682487a0ae0fc006af2448bc1307a00000c0580707e10365055dea4b80e6f30660c9458d2053cfb8b0aa78e1258307adb020424800, 0xe0041f81c1cfbcc1984011c34b8b6f8e1c1ac0ab8bb866781928b6fdda014f3e87e98d3c8744b215c2186f0be1d00000b0e99fec958460c1d00000baff63583074001bc94b1c4de19ec24800007bd9be03e0800000180b, 0x80238cf7106fdda37ce12c0c1ebd5066479bf42f82ecc117427e6109e0000085792c22c3d00001600469716df1c383581571770c1984033c0fc1928be21c45f3d09dea070739bb5e21d2704d244071a59c441f81d00000b, 0x33c2382483e1cfbcc3a059f00160278430af2582fa3504dc031410c6d821f0c01500002c1984011c34b8b6f8e1c1ac0ab8bb86679bf7684848bcb385f00002c19f16b8634b7c70e0d6055c583207e1241f0740b1e03798e7, 0x3c2cd2c4636c90124463dd33e141c626c1e44685684f0000ae2d66bcdadc024800defc0151043000006d8c9ed220fc00001d26dd24f0330000578c768ddea58ca83200002c008d2e2cdfb7c5c3e1c05435b8b0640cc1f840, 0xe3bc478dec3e31da24b0435f413dd03a10beae17c9c288eec01604966992024800e2a8e42f8000160070c04011dc6b8671de23c438df18e38ecf7c6c4b64aeb61f6852cbe9b603e740e87146f55f2648e12a256ea75dde47, 0x303bbc1f6f508023b862bad22c164f634c8d9496424b3fc33c278000160042008e5160578c71ce340a78d857093a43c07811f146a4f37468251070561d5e5a09157904c18de70490000040380b0ae10047015e35c337c6c4, 0x1600f7783edebbdc1f8330802380af1a09f9fc0f8e05181adf7ce00e098f2357fb1ac142780000602f8671de23c438faba052604abcb33ca7f2d18662f41ac00012aa819800015e3561027db1b24dd02780001600401829, 0x5fbd4278590d79fc3fb169a6a3040dad56f9aeabe6d3f81b024800007c6b860cc575c741482d1d01d0409e53037e040800e2f01840800e2f0a43a000007bbc0af1ae18ae814d7fb1a60582e34c8d9496424b3fc06c35800, 0xb0826a3d61cfe0fc0000b0021004703207dbcd789bb5160cc24a200b0824dc4da93c9e7489ce092000058035160fc869446820cc2008e02bc6b8671de23c438f8ccdf1c63b40290925c0b8a40ddfc036283e376bc437850, 0x7c0af1ae19c7788f10e31da15c05f0e711e6a02c8061280604f000a2c1f9b8df384b031710f41240000b0021004728b02bc6b866f80640fb798e7093be7096062e215c4583f3701ea8d6900640000083393c0ff48e94, 0x42bc960861ac000070160578d70cdf1bcf4804903ea2c1f9b8288d041983208023b8ef11e205c64b04fc30db3142b70d6ec20182b669920079c20953f807800007bd779f1ae183315d71d052231cc1812ae796d286b, 0xd4583f370d0419ef5de60c80af1ae19be15d71de31c7014f1b2e05c77ca40d175e982cb3abc79424800006a2c1f9b86820cf7aef30640578d70cdf0aeb8ef18e380a78de9009203c35970481a2ebd305967578f280f, 0x802380af1ae19c7788f10e3fbe15d0293ca80cff6a4102f8e978285ae20d9a1fc6e039b1bb71384111f68669f01fc4380002529841800007696fb9575182bafb3161020000af1ae183315d718ed0c701339857017e23873, 0x802380af1ae19c7788f1057479501d5ed48c1d27b05100f8c142dcc73904ff3377db8f424800016007798320802394583f37003c2487d0ae1cc43e12c0c22c078000060040380b5160c8078490fa15c2183f288d077aef3, 0x49ec14403e30514f31ce4166efb71e87410e8802c40b9c0b4a1f92b0920000584011c1ce48d2031c21c00015e35c306610d3701ce4b8270e81d0003f10e81f56671810fc583a000dd501443800e2a9143e800016004019cf, 0xe879502d5eb10605828fb8178d32a646ca47fc5fac8496a74ff49101e0000580307dbcc2008e02bc68148c2302c172365249606d1005862efbc3807400002c00803f1c73c2008e02bc6b8671de23c415d029092308c0b07, 0x921706ac4482be5e6200f00002c01855d94100470e96a40d46105c3001700001c9807ead8825092000058030641004728b02bc6b8671de23c437c2bae31da01483e377bcf7a80f1554d8933c739e124b8171e01b1437b34, 0x32a19ed10f47403c9c601cee8dc174b798720a6778614b111c192207de55cce8490640034d4b8092000008039de1878d70c1996881ab9825a0c80000b002a2c0af18ed1c6814da20802381900fddfbc80e1952e0dc7ba370, 0x640000580301f5380e6ef02bc63b437c11c657ba3705d3c6b866f8292de42aeca45d0e545f1db6433014d89317694409570e102dcc422570d7a6604900002c0080302bc6b866f8d89c76d971bd8603f8c768a9dbbdbe08e, 0x88efbcda1b14320c80070ce3b6c814f80208f2e661b10b80000580301f5380e03228022377815e31da1be08e32bdd1b82e96f21576522e872a2f8d70ce3b6c81480810207c383ef118411af4cc09200007d4e0380cbcb849, 0xe18a2c07d4e873bbc0e37c0aa23b65195ee8dc0190700562bcf100f00000c0580fa9c07024f970645000af1ae19be36271db65c6f61f18ed1bbdbe08e32a19ed10f47403c9c6711743dd1b82e9de4dc5bc855d950e41485c, 0x137905f6a6c4ac8a9b8ef7d8a58f13d9d93c29033800002f44e3eaf45d89e6c85c001c338ef11e201d83ce540920000180bd651942abdf2f04f343e88414da59cefdd1ad877783e12989ef707c0640000580302bc63b471a, 0xe3bc47880570e8ccb6c637c92cd04fbb738e1e43a00000600405eca0aa072f76f6c8c1d8e3828076cd326e4113c1d00000300203c0af1ae19c76d96f8e31da03802b15e78b08e49678cc81901cf477ba66780f023e02485c, 0xd8bbdb7af0ce3bc47880b380716b3683dc92dc6202dd10e21c0008a13c6364008700000c0380b0397bb7b6f501e0578d70ce3bc4788332db18df24b3409427ddb8790b91002c85c00000c0380b003b282a81cbddbdb7af0c, 0xdebbcf88b3466aec32b64cc92249b8a851661281104a00000c058070cfb282a81cdedbd40af1ae19c7788f18ed0c0c3a22ec4e17323076d8a21f26b3466aec32b6496e21281105c00000c0580702bc681480f7e06078c768, 0xe3bc45d9aba10e166c259c7c69a98108700000c07815e31da38d029afe2acc0b4934c0382f88700000c2e067d9415407815e35c338ef11e21c63b4029d8afc0c084ac9b00c43d8462c166bf87400000c05807c8db282aef6, 0xe3bc4788718ed00a459c038b59b4f1649720b752b0870fec58458ab7dcd24c080eb0817c070000060578d70ce3bc478871be31c71d9aba0521641ed9c3027847fd881f622c0000302bc6b861e2d941577b6f5de7c6f8c71c, 0x665b631be49124cd04fc5a0e8ef4f4e910c639dec44a01c00003e49c6fb6125a9ccab945a6e3e6c8d772e07400000c058070cfb282aef602bc6b8671d0e803b26b34095bef2670101c0000185c0cfb282aef6dea0578d70c, 0xc4e2a81f85737012a01c5aa35924399fe01c0000180b00fb282aef6debbcf8e874c9acd0256fbc99c042500000601c05f1db64ccb6c0923d2cd03a07400000c0380b00217033eca0aa0737b6f5de603c0af1ae19c76d900e, 0x1160002c83db08c0c43800007bd70885515fb28338000060078c71a4802a9c762707dbcf7aef912492bd1b320959377ee34c820b9361c70b800059c5acda128000030020578d70ce3bc47882ba0cfb282aef3dea0702e00e, 0x49753292a053fc27c2c2095d04d41f867001c1e9709f00001f2366bdb3c076de601260000180e2dccf049332117b2b26855f4622c0000301c5b99e092665dd1250150b803f8d0290e1bf71a02e7e060443c400c29b3d1e41, 0x3fc1282e00002412825000e0f4b02500002bc63b400e0b819c2502f495b140700000619d9e01501c17007f1ae19c7788f10198aeb8c768116a037cec53101bc178100f224c3802b15f92736b32e038d329662136d5570345, 0xb8ccb6ce55028d152597a094dd0a241198a6187388f02000000f1be31c738d70ce3bc45d9aba3d412b48e933c365c25000007c01afe6d127bdda4e24198aeb1a652590d197034549798a9297a0b81b0dc21009417000205, 0xdf1c63b41e93a21e47c3d2d8a8814ee27a5a19c0067801e0578d70ce3b6c8dc4c5028744358f80b8000a20aa1cf0440a00000601f7bf00692d7f1233cdf39e007815e35c338ef11e21c63b4240311b143782f1260436f079, 0xe3bc4788718ed08bb138f1d8a1e4338000022aaf75361ceb0878bd97b7244f50430b8000086f7e00d273c00f02b8df24e5568a92ddb85c0ce2aaf75361ce129610f1087244250000b99e38000e01e0578d70ce3bc47885b2, 0xc821280000101e0578c768e3417033c9e93022f13ae80f8f6f62fa37b21247488b00000407815e31da38d49e9312f313ae80f810f62fa39221247488b00003c0af1ae19c7788f101f019c1f86b0f2881e90670000578d70c, 0xdf7b7320e342f40433c00f02bc6b8671db65be38c7680ae8bb1387cd8be8c3b6553d23a47895d5402800000198a0502b89f00000c00810defc01a4e246799e00700f02bc6b862ba094cc96e88b98a7f80a0400aec719a828, 0x6bd9572829e094000038010078919e6f9cf1c037b80f02bc6b860cc575c63b45a26bed240804adb1b6b7de47dff930bd6dcc6827c500aabdc39c9b6c51e2b096e390406b743664902000003801defc01a484adb1b69afeff, 0x1e0578d70cdf1128749ea5405745000001601f8671de23c403c876c2192336334591b631a06c000005206270ae170000070020433c624dee03807815e31da0555ee1ce053628f10b9b637df016ac5eb23e4c3d4e410cadd, 0xe3bc4788718ed0173628ab665201c80791682832902e13e22f7de47e0222c00691d27a50c323d2882d00000302bc633c624679be42e00fe35954360a0d23a4f4a18647a5105580000203c500949300cc4794430c28000001, 0x48189c2006b6686e3240670ce0007c00f02bc605a240c4e0fc359b81400000080b01e0578d70ce3bc4788718ed11d4a249e93189d7407cd8bbd99a6480f23a5ecc917b627c0000300e12808624679be73c00e01e0578d70c, 0xe23c438df18e38ecf7c6c4b64aebb40290f2cb1f83e4776448f0ef5ded620ce91a71810c0000300e0380af1ae19c7788f10df1c63b46f7c499e19e6f9020128458432f458d6b89f14019f628790d9200080000163e00af18, 0xc078b46063e00af1ae18ae814bd27e0f901501f3024488abdddeb6210aa05a801ac0007609391b1a7a35901240000300e02f7b6f5665b631be49668edc3380007c1f11704a00000c0580f1683e00800e02bc6b8671d, 0x575c62d283f4807f849076000f49eea200d8000008f8d29a4c0e2962243fa1b83555e4ac3580002003c2181c52c1f0218000060042180f1683e007015e35c338edb205212b7aef60ce125e93f00d7abccee367a3215f6843, 0xdea1007c694d27c6b866f8d89c76d92ba0526743b38c22846b6c5881168143b0000060a4c088b0932cc458000060a4dc12b07e6582488b0000077aef3e35c338ef11e20f92220760f21243387600000c4471a05255cc0f0c, 0x1172cc7d8f9b10785de1e013e450378b9b521d80038c7245404f80000200c0380b08603c0806bc4e0fc7c01501c0f83607686fbd779840e35c338ef11e20aeb8c2054067fac46a41244687d85c7243f4fe08b00000c05807, 0xdebbcc8e815e35c338ef11e20aeb8c07666419c490790b80fc45b1c21a6e1448730ec0000080b0063e00781501c10c0806bc4e0f83607686fbcc20694d23c6b8671de23c438ff1be31c71d9ef8d896c8662ba0521241f9b8, 0x40795b5224b3f827c8a0f2116a8b1f8ad05022c006ea7cc22c0000300e02f1383edebbcc2071ae19c7788f10b65c61996d80ce2499a0792dc1703a1e9d9c92d4e63cc8ad8f5fe3a0e80000180f01c3e0218100d789c3603e, 0x7e6e0459fe8f2e62598fb1f3620f0bbc776780c909f7424517d06fc0c1e82180000602c0084301e04035e2702bc68070f80d80f83a04907e6e03b6f5de7c337c6c4e3b6c95d71bd860a78c0922dc1717d1e992ce8039af9, 0x4a92afe872a824890d00830209400003de6ba43e6270e8000009445411d7c0781d5e3803580000602c0800e01e0578d70ce3bc478871fe37c638e3b3df1b12d90cc575b0fb40291f010c35e270800fb79ef50d81d83a049, 0x99822c0000100602c0784304aa8035c9e45c0380af1ae19be36271db643315d0297de60557ef503867713ae8719222af4d93caf55cc0e25dee803b00000200c2180f0d72791701001c0578d029d21e03c08e9c4fbc80e48a, 0x45c0380af1ae18aeb8e8297a41d82c85811789d0a87cdebbd846181abd5fcf2e7f62d5003b0000b0f642c80f02bc6b866f8e302326e85f0ff246c695d7b68b4cc08c00000f8d70ce3b6c814eef0380b82aaafd942308235e, 0x2121d80026307b46ea20237cefc755106e2d13b8c76811800001eaf44007c14e2742a1f26eef530357abf9e562d50045800003abc0f80f0d727917015e340a77901c49505ac4f971022040000100603c2182554029435c9e, 0xdf1b138edb25740a713a155d0c0c3e6f5dec125f8445302677c038c7a4f908d01fb115010284900000c0084301e1ae4f22e0200380af1ae18aeb8e82904a1d80fa207b220713a151161f02c887dea48ab318192249e1b88c, 0xb640a42186b93c8b83a04907389d7407cdea19d990922dc7443b0240f2f641282500000c00bf088a65bc02a00ec0000080301e10c35c9e45c1d03b049038154196ca0920000080301603c2186b93c8b83a07601c0578d70c, 0x6bbcf7a8493cae603a4917b62e50abde92e08c2180002bc63b405f57111c3a0000060a668d5e302124004ec6a40d41a800006f67864c704825648bbd2dc24b79b330ab929fe8430000040181001c03c0af1ae19c7788f10, 0x1e03b8d010053c3313aba7e11018e1812ae21c09e7f04a00140774de20400000301e0380802515410c0e2965d20e42aad1585b29a20326a40380000304a2a80800e01e0578d70c198aeb8edeea6c49873814168b09ec843, 0x4a18477015e35c337c6c4e3b6c8662ba052038078320720737b6f51de9f57421f30255cced887184689007391944b4804300000c058200c227b7b6366680e40000300e1876c6fb076228368af064000008032593bc4c815, 0xed1c7014f1b01fbd99a01cdebb659906d13a22a97e6bc7826c38366c7a1103b6c57e05b8c095710e4cebe22e0380005505c0ec003306db0da0000af1ae19c7788f10e3fc6f8c71c767da00737117db15de2810aa0000180b, 0x7a4604ab81fa240940000302bc6b860cc7301d00701001e2aaf753624c39c0a0b406af66488247b62e50abde92e08c0a000006094308ee01c10db801cc8d8d04d81c00002c038030c23b8190390aa039b8015e35c338ef18, 0xce40880070a17010c0001402bc6b860cc7301d00701001e0d71383f92c1ac7c0350000040181402bc6b860cc7301d00701001e0a4250b40d727a4c2150e5085ecc91046091edd21c8d8d0abb477e15305383500000c14bf0, 0xe21c638e029e361e421e93d28572bd6d81aecd12602200000dcc3d9922091ede46c68d1c53d4c08600000b030e803807815e35c338ef11e21c63b471ce37a43c07811f111e2286b0a01e64f57e044855af35f84346c21831, 0xdec0578d70c198e603a6f8d89c76d92ba052f54128ba17e0882806f894cd021e54d22474ae11422635ccb38ca2c06ca867f9508c10ab1c512094000070160380801402bc6b860cc7301d01a82292d3151700f095bdb8ef11, 0xc4e1023cc201742fc128f892c1bd9a114ca8e308995095090041efd0280000086b93c094000010280578d70c198e603a00e02003f8e825d21e007c4450d7278280ba42a3a4114216060b68d82200002c0180f01c0400a04a, 0x44000008397b6f601a8000561c28902200000c1f09a45d4000c81900000c0e0ee07c269175000320700001c01e051102e80542a812bd21f00700000b0060040701001e0578d70cdf1b138edb2198ae814f187301d00a022, 0xe35c338ef11e203338c4964803bc5d0bf0decd010654cb100e2d3325383341f000006f842180000e00c008060323b807ae802989e6280e0380578d70ce3a1415d02917e2ea804740444732366cc6db60cb09e2b8c70f5035, 0xadcd21aac3808000003803db0cd48c044000004f54910e6100000070160500701001e0578d70cdf1b138edb2198ae814f1815589e3c825d223e01f02b7601cc8a05c7183bca80bad492a01f00001600c0862707dbd4200aa, 0x1aecca01c5a19a1100000701600c0782501c0578d70cdf1b138edb25740a415bb0228e30a819dd48fc2540ba0860002180707c0500700f02bc6b860cce3a1405d0bf8941001aed8dc9bef23634ca9b9457adb137b9aa6044, 0xd89c76d92ba052604ab99d32d501c667f0e04500983b6381100000f01c0401f04adea0500af1ae183338c76806623e3c825087258226c51de5b821800007a5007815e35c338ef11e21c638e029e361405d0bf0de572bd020, 0xf015fc205ee02010c0000701600c070100868551700f07c12b7b6f50280578d70ce3bc478c71c053c6f49e9423a5724d8447e02e85fd7adb035d9a02049806c5982fcd6040000030160380800f07c2d18181402bc6b866f8, 0xa1be15d7680522fc5d00fded3150aae8c4e050110460863eec41e1776ef0c9044081e03c0d364b869abf6af0371d6420351ae9a77d81400001b138191dc03d740f8168042f7044000088036270323b807ae8038169e0859, 0x412b085527904a0cf48e949a9584d0e7f9c14023a1960278d18e028020000030191dc03c1f01b1f02d0085ee0200000a0060323b80781c04a1029b01b00000c0080700c06477015e35c338ef11e21c7f8df18e38ecc0701c, 0x286e309f37ae37b0f8c71c766379d69f47548242c500abb9fc07ae837088014e91d27a52a38dd9a9a1f4479d32ccdf46d79d1483963b306b0bf525daa0280000181c0323b80a80f01dc685d029e19c755d05002804110058, 0xc3007000001930a32b4a6310f57f3f870f3d68c93aa10380016a815e3403c440aabdc39c2481b0000056a80f00c6e174014930095610aa02800001ad502bc6b860cce3bc478871f00d3b37aef6574816c46f8d896c84440b, 0xc06c0a2d502bc6b8671de23c438fcecdeaae901ea4dec816c471be31c71d9ef8d896c8666c305203c4406b04b2610ae2785c12680474286c0c0438c5404f86f1966f4eb651adc3e8ea80e56b0b35a7d45f8abf6998f87d, 0x40b6238ef11e21be3625b2e31c7014f1b01c03c4422e42b89e175622b94023a14332ce32bd11a27c2e9b83e87c8f83096060640e59a32c47408ab5a8cad368d198220000578c7680b217ec0c97962d295ee2804400001801, 0xe19c7788f10e3f3b37aef6574816c471be31c71d9ef8d896c8a1b8c1bcef23a500039a534980e11098c1ed5fcffea178da3467819b8282af40c80000300202c030100383e08ee94d27a440d8149d9bd77b2d502bc6b862ba, 0xb0a479e8a790a15e819000006b540af1ae183338ef11e21c7c034ecdebbd95d205b11be3625b2286e309f37ae37b0f8c71c766379d69f47551d28001cd29a4c4428cf51576bcd5fb4cc7c3ee1806a00001806020b540af1a, 0x7791d280303039a534982901c03c4403232c0d54603907b9fc0fda39cc8cd4160606400269d5c0fe0e40055d9a807c1a800006006800066060400e694d27a440dad502bc6b8671de31c738d80e01e0c81ad60aed9fc3f869, 0xc0400e0f823ba534981b0293b37aad502bc6b862ba407a938c088072a33d45f8abf698a787dc30c7c27caa9512595e03500000c030105aa0578d70ce3bc478871f9d9bd77b2ba40b6238df18e38ecf7c6c4b6450dc60de, 0x286e309f0de6f4eb5de1f47540c82c83532c0fab05760fe1a58cbd1c0c141415690640000182200c0400e0f823a06c0a4ecdeab540af1ae18ae901ea4e30221467a8bf157ed314f0fb8618f85fc8d2aa4b2bc07c00001822, 0x6060ca1b8fb15d9fc1aa634f23641900015c07f3fd5ff50bc674d608281667003500000c008066060400e694d27a440dad502bc6b8671de23c438fcecdebbd95d205b11c6f8c71c767be3625b2199b0c1480e01e22280474, 0x819fc3fb166000f66980e000005bd1f40cc100212e415a1000038608410800560b468cc200000030dc7d835320c5a697a85e37d81f0000020180801c1f1a5349e910373b37aef65aa0578d70c574816c471de23c4007888, 0x1e038004ec03203c0000b0060416a8889d80540780edebbdb8d718e37c338e6c3e3aaeb7c711b64817623b3e216238f81403607348e93d283e0110321680fd3c94407d4023a1437184689f0de75aef1416f9c258183d24a, 0x1ce06c0003acf80640000f0200500a80000de680a00001dbd40800001dbd8078000740380780e00001a3400f0000181080e00000c036f38ca03defeefde4ba4bc2e76e04f3ba6b2312ccc0300000c03803000016038476f6, 0x19da05c00001ba005a00001ba385500001b9285000001bbf04f000040e604a00001b4704600001ba684400001baa84300001b9084000001bd603e00001b9a03200001b9a82200001b900210001ac0c81b8940700003a, 0xe61d80c81b0f55e8b844a0f80002f8790f400002da50f20002e9b87ba1d03787600001400cad0e80000300300a0140000e0e41cc000061121c8000077601c000007db01980005fd21e06fc0610000382f85f00001bb605f, 0x525a044e4d1180000588610c003c68610aba44a23416e8f3c0feaf11222845a8c0b334c4580000c22c45800e8d158458000bf7e04500000c5ac448000167f04400001e1f440800016cd03e8000421101f029682dd033070, 0x1b9b0ad00001aa78ab00000c0310f1540000375114e0004c89a0b426c2e09ee7cef84f8a0000019c089f00001bbd09e0000194409b00001bd589a00001ba18990000199289500001a1208f00001aff88e00008823055, 0x18a00003730180000037ad17e0000310817c000076f31740004a8a71660a4108321680f8200430882d7520b815ee487a8b9000019808b80000182d8b500000ca08b400003c0873e1541705585a1ec2b4578b300001ba90af, 0x17e278ef8c018a2d09f6a472433545877bdc339f203619a00000bd119c000030770ee0005d03ac0d8487c0c8196f1c1f9b81101bc663dd06c3340000606c0d80000138e3300003a12989c788cb0000180293a190000037ae, 0x175818280430ddbe4473000fea2ef70ce09a34e7a06f1aa35c0000b32e3540000600b6f06980000c1342680000c34869000e67d386900000de146800000ddf06780000c1b83700001c2e81d606c25be47c08f12a2385f05a, 0x17a2f400006e8a3700000614228400006f3e35c0000f0200e82f8ba1722398007fcfe2577ce0619a1405684315e2781086e16a33c550b31a03484db951ae32de383f198510dc04dab234e7a0d819a000031741b00001d05f, 0x9e83a07500000c5cc7400000c14428800006cc87300000dd407200000c38871000e7fd7c7100000dcc8708000740437b85978e0fcdc08e1b80c8a1855052300230d013ceeeacd9417a99c6f2dd1be000032c61bc00002806, 0x7c03bc0003a01c17c5d0cd1f023c65bc71d4331f204e1dc0987500000c0149d8ee0000040304e09c0001d0100bf9fc3f88e60032de383f28934c2cd921722546b8a11be384278e21c8119411910ab9242191f1cc1472a079]
private def sub_c_0_9 : List Nat := [0xde0bca20fe15ee483e8d51ff948fbb5620440c6680000c5688180000c25c8100000320c7f8000066587f00000c1a83500000c017c50fd00001ba50fb00001ae88f40000183d87b0000385d05f7c83bc7704e04c3c800001, 0xac44180005f074c033f83d07251075569cf989c819040000064f1030000064c0ea0000381d05f01e3e0473000fe23c4a8cd1d4a2ef70f21ae2843def707c100218441803d0ef8500a23ec190b418a33c7ecf416ba909f06a, 0xa9c16481d61110462c9f015da70aac11200001d6b9180000063a9150002e81d6a4756238a20fe1d440c8754ec4e446bd5622244480000123c4480000500de2488800002b70870000167288600000ca1c840000759f2f70e7, 0x20cc003fe7f17223c4a2f11d57e0a27819a63c86f84d1be000830950642d0708b5d484207204615e0844f85515a111d705a73c3d42e392218448890000be0e84a83216a2bc7d9f775627c5a08e6001ff3f91225645669a8b, 0xcfe254500b911c334821062240a4710aa1a037d458a422a094ccae8aa02900001001e17c1d095140334471042243885c8291a02a88367f1be1e6fed6241389eac8251b037c0000e07417c4a8a019a238821121802782d0e2, 0xd222545008f11c337c7a8ba9c3c8818df1c22d4710e408c2bc5a02113fa9021bae1eae484406f1901e4289040000e80805fa9ca2c4a8a0172238191430523006809eab21686c07917a1346f8000036746680001e0401d07f, 0x20254500b911e23b3f87f600293c712b2099f2f70e70f33d2a711c06450c6c029ab23405200002003bc74f49a7a44500e116a388840e42e00842257a1cc18e7c9122341388e00000c8c88d000002f388900001c0e85d05f, 0xa6c39c3ccd5beca32fbd7803e480708b51c53fc840e42e039810d7a0883880000e12a2805c88f1b80c86c055052303248461663404f11cf473f9dda7023c47c9000000c0146511f0000191b91e0000187991c0000382f83a, 0x13e0c85a03e0801185aea41e84882a8af73c5087a9247244900003a0be2b6a7103110460621231d07083cf015f791c920000255549180000a018620c4000019dc9220000eb488253b589c8400007417c0809514023b3e5ee, 0xf1da446c7aaab39b74801f0b63c9e786f0ca3280000600a16c2d8001620b0650f3e61d579a7250b7ed3a90480b6001c30480900001d05fa9c2383cdf61b0a32ace9003e4807012800001ba612500003c4a88e1660a410822, 0x1a43c0781ac2388000a4f1c4ac71108194328000ca5163280000e01e0401d05fd2353881f8e12a2805c88f11c4907d925088278108cf0b5cf8720aa1a42b47089b72a650942f11942f4268f2d21e06fc0ca0000e82fd4e, 0x5197dab02f14c64d5fb82d26c00002da626a0005d05f26816f3585b000018029342680002f80e07441945d4e07e510798795e21849692e37245e6b7b84eb6480fb1d9a97e94613200001bd312e0000165892d000016e90f3, 0xe80700f11c23c520ca26441945d4e07e6e04a8f20de0bc3e93603e37c708e408c0444f855b2c3a06f8000740384709511e4c81782e0b641945d4e07e510dd9360b3636b001151838490136000018088110000e82fcd4, 0x2744ec6f66226c000033242760000313a274003a27062744e8007332744e8002b05598f31efa327400001b37272000030031d63ac0003a518c2bdcdfa26e0001d05fb257db13af104a0fc9a91d21a0b5ef136000016d1932, 0xcc41f40005963bee2c713c00017c9b059ac0a33d45f826c0002f80e074388835615184c89b12d25dee49bdfab2463f13a7507f358a213600017c0781001d585461324123888306f05e0b83e85b26c4df438ebf3a4e71a654, 0x2640bc1728cf5016e6a1353420b5fbbd38d24f80005f01c418710f226c166b07a826a4f03e84e0e81bc1782e05a16df291d0d64ed183db0d600000bd82760000800f01da1c9cf9d1d64b89686f05e0b83ee34ca84ec9d0de, 0x1d9fc6504e0e88c09d86f7b63280003a2061f5094f71940002f83a03f9ff3e5ee78f7dac6d4e5181666c8a40000384789511c290651061c43c86f93603e1ac9f07d63a5027b8e0519ee6fd06b000760f75632800002f874, 0x275a28a087200002c031dc2820001d1b925e43ca00000031d88780000c31c6380018e0a4b1170c6831c00003ea043f991662e831c6380001c17c5d04e26c4eded8237ca3b83813e000004f51360000e8750a41943c86f800, 0x5e0b86385b79e5200000e07417c5d78e683a50478951e44989f07218ef3c9d8ee04c50c0003c0ca2bf9f0b50520c8638000be0e80800e17403c7912627d9f0750662314f03913b1dcf9411c9161eb0863940d0fe749ce8d, 0x381d05f174d074a0ea11e2544778e2937d83c87f2944103912618e4f89dbd91dc09839000683a503782f05c31c2dbd92940001d28bbdc294a48000022945280001c0e82fb41d283a84789511c07c6ff8ed5c1e4a186f, 0xad139d3187f9ae1ac000012985300001249a5300003abdca2c1286f05e0b82dbd97b64da8b07d00484985518004000030020040038374400400800733004008006960040080003ab6353b13904b24164a58009af5903f904, 0xb6e55ec83c07800005a4e29a00000aa02960002f83a26aa2ef70251e4ba065002bf01d03e94cf72c2ab41480000382f83a11e2544706bd28d07c20ea26a184a45f85188243914b5177b8128f2c4e0083a07d29884bdcb0a, 0xbe23a1ff84abe4d5ba6932900f01e0000740f18783378e0f00003a01c17c5d08e6e9a4c75079b635381e12627c54c970ee922f95ec8230780001d374d264bd091502a600000c9f2a0001ba69311c3c8a586f05e0b86a94d, 0xcfe6eefb4daf5050c0003a6e9a4c818a5a9c1c80000e07417c35b74d263a84789511de109a83c2921e4a414a28607efc0725180f00000e0be0e847374d263a8a4879f0823c4aa200b0c3ca1e3105e0b8169260b6f94a4000, 0x1c17c47e936e81c89313e293e387508e27e523d412ebec1fca04f427c0000703a87edd34988f24c4f8a412e25e530a81ee27f4e887c1427e0002f8ba6e9a4c774917caf64119480000e82fb74d263aa1fa200b08258bac2, 0x2921e43967c24c50c9f13f26bea275df60ff3d2a7140d0fe7497139d1a1389b13b048f6c3787041cf9723090150528aa03c0000194d15400000d0194a000018540a8001a92554a312024000382120240000059644fc0003a, 0x13c10c9f056294000030560ac0000300527c4f800704bc24f80003a0be0380800f6e9a4c755ee78e1e4a9e87f3a4b89ce8d09c4d89d8247b646107646c982a071e4966a2400005f07403c070100781adba6931d423c4778e, 0x7a535ca8ad0b43f43b955000018aa154001d13831542a80037a6bbdb1b6b7d954cb58e559edcdfe550006f5de8cdd5964c572acf26e5df465500003a0be2e847135f3cdd3498ea0f35783782f05c5346acdb0b62b5f285a, 0x2963c8656271d50fc4706f05e0b86a85b7caf6448bdb26c1f4a630a4254627387f9ae1641e94d72a2b42d05cb3d682320910000e80705fd26dd081d4e29632b1388e26be789fcebf503a83a07d61484a73d1c0fe5526b8d5, 0x7b64d83e94cf734e80100005e0b81685b7bc5540003a6e9a4c75002294008000ba0be528280431a61eca50000be1687e8772940002f83a6e9a4c47135f51e789f8902063caa7627296528aaae81222440003ad26dd081d4e, 0x29ae545685a13c1dc600932d04a40003aa6c40c94a122a024400005b480f00000e0741ac4789511c0f048802cf97b8930902865200100007417dba6931d50fc818f2a9c855740ca29668401079bee1bc1782e2aa16fcf3d9, 0x286000019fb220001c104c098000037641de0002f83ad21e047c536bee25075033682388358000be0e80708f11c1af49b7487e3a801690f01e069b0082200f081a8bc4e973579151224b8270741de4a4010000de0bc170d5, 0x1742380178d6061ad8b0951402e447b412886e08314b1e44907d9250882781091c19e16b9f0e4154348568e11363701919472a3bddd9283bc13026f3be01be45e91038a1bc17e52cda408a184c000018a19430002c4d9bcf, 0xb6f943cb5ac258604685b0000184688d0000183c879001c03140b60f20001d05fd2823878df60f29e5467a805f7dc0fcfb9b4044900e10220000703a0be2380178d6061ad8b08f0983a86fdf6beea302600001c0e807810, 0x381d08e005e358186b212c58c808f12a1334a0cb20c0fc79144022bc42d91717a37ec958d0b20440003a321e353ca759b958cc78df000c5bc681f63a4f2fd0e05182f40000f0202e879687f3a1f49ce8d0e9a281782e, 0x37622c00060f1a1843e081044118458860c6231e58020221332686b00001baa04c00001bc60110000381d05f11c23c0178d62c4258186b023a4dba5471d5539745f6519ea2fb84c12016ca4002000016da05b0003c86504c, 0x24c490000210883ec1483216a3d4578f50000ac10829119918b809017a254e00a0172480000210861402d02208c0a41904f0aa3dc459701202f4641c0240240000ba8e2480000062e4320000ba1902f40005f9dc2400003a, 0xd8606b00000c0300b0bc178000210861402d05c0520c827e91038183c69440c21f0408887524283582b24044031b921ea254486af2244a01306300003827128001e3430e9103822c3005d370242374a82482400003a, 0xb818c2f08e0f8241d490a110431cf0731344a0900b82866b0a69560940002f9562ac00002806f6a5580005f42c5340000179450c000ba2404800000100a019621200000388510a0000195f10a00000d828900000403587c, 0x2b000000c772ae0000280618630c0070418630c0005e2404603992828c50cd51460000040300528c5180000b60c4800000f39643000006eb22e00001001e2a83180002a0a4108220640f8200430881182504f0a01542d0f7, 0x220518470612b2194380730ec0640d87aaf7ea8250002b5abde7c7c056564000c0238173c6e91288518309590ca56b57bcf8f80aca300022455c940282b40000e08b288460380731861d8ab9242b11bb7f96a2b200003efe, 0x1d4a3104df6b621fea74e92ba0002fdf72b60002fdf62b400008120e7c088359cc7525640003a5e251800015d220703078d288d05ba04ae7c3903185c1c22ac6785a1b80c8568b80aa300578b31364307791c1f6e547873b, 0x1e17c1d00ed26dd07515df1de343967c24d5780a15ebeea32fb07f9d250cdd94009cf34970272be1c800005bae57c0003a0bf9fc0fdf68dca30ddced2bc0002f83ad26dd07515dbef9fc0fd479db538ae80007417f49b74, 0xb242c9715e2be4d89dbdb0de1c22290b0000140325d2be00002dae2bc0001d54e066499ba69321725e488690464ec8580001c0eaa707f2861383492e216574000060d21a400796de86339f72060a1a7986342e01a400010, 0x25c5789b16009c051f8cd22c248108bdb75af6429848b3c14c0006f0e1114b080002003dba69327650ded8140de1c2229600000e80800f01c2e82fa095181cb49b741d50fc3fce9a9c6ec19db1cf9e38a015d02933e2fbf1, 0x2003fc754e06649b3e1bb413a4ca0687f3ba34298310284fca40310000402f80e6e882749c912730fe2fbf192e49c188232761203320e0760c40078d87e48108d9e75a120240000740380800f0bfe3504a8cd26dd07543f, 0xb26eeb4cd2f5014c0001001e17c1d6936e83a9460319d3053578480290ba68833cf80c40003a8dc0ec930480000061b83b0000e80800f21682546072d26dd07543fa9c6ec19db1cf849ab2059063abe374e00280c40003a, 0x2861389343f6e9a4de682727e4b89794c3605426e1ee216000078100740382fe936e83a818e7cacc1658b9260a60503954e3776c6373cdf1dabca01432ba13ab212e04fea02d8720000e82fe936e83aa1fc2e0679f2b5cd1, 0x9da052a71bb0671b8930530000e80781006214c0a0720660eea703100003c0803a01c17c18853029a4dba0eacf84998bd660b21ca76904d5fea0a184e216684ae92e0b6520390000744bca615d000006c194c0000381d6af, 0x280c40003ad26dd07543f0639fc0f8535181c885d4e0679f0935642901641880002003e374e00285200001001e17c1d6936e83a829a8c0e41200a42e9a20cf3e10b0000e82fc143773a4390000be0400783ad26dd075053, 0xa9ca2c2983f1e45103e9b91ac3b487c6e23a14c0003a1ac511a081f299a4478dfd4ebee49e8ed0005106b0ed27a3580003a01c50c271bba9ca2f3e12678e3c5e6f8e04e5009f92e0a60000781007417c18a8bbdc0cc1dc2e, 0x21a510441592b59fc3f95bf023b48912804c09def10b0001944373e0a60a44a8b41eba91c90ed0000382f83a37753945831286138298e707e3c9a09440fa45cdccf59ac358767b84ea5300fd92d2214c0000e07450c271bb, 0xd1ba28b0e4c2c6d6471e71c5192da0030000018b1963001c1ba22b92c60000720e2c2000081392720000800ff3a5800003a25e4bc0000197a5780003aa6c5500005f2bc4fc0000e2a84f40004a28de7bd4015d22070301b8, 0x2d20000317f2ce000078102365980001001e390550e11563708d8b82160000708f11e00348815095ea3cf14621619818030000174dc10d682dd08c07027a1cc9413f0de3300c954ae8f782c8308a808caf12fd0e58344139, 0x100004790b0520841103208010c2304f0a0154b305aefe59c2e16a7521f0b7971cfe5c80005f15c5c40016f28c5b93196dafe5bc0015a2d7ea0b696e2de0002fd5f2dc0001d2792da0002fd5e2d6000079692d400005a04, 0x8325d4000badfa5d0000062e65cc0074457e5cc0005d0e01cc940760361d06606f0ec000946910381802e9730ec064b585e11c50c8007600017c801000004a0aa0081d21d0661732e6000071732e6000037a02e60002f808, 0x2c60002fa1a2c60001d1b925c0000712e0ec0003b060d224a03a0192a806cb585e11c50c800740004a04081c116174a20741980b81782dca98d3230e81bc5ccba02b0239b46b963ca45d4816af2241d0000062ea5d400746, 0x2863106200000c004fc8c400017c62074000183c68302e41d0180000e81981e920121cf83a0000c1e34a23416e85bf3f87f21e0f66983d00017d8010f001a440e060f1a5103a07625c358a610f3c658c4716f0e800080163, 0xa6200000661204839f0900000f7c68602e5a440e05de7c0a4108220f80c820043088118280fb0aa16bbfba92145a8440af73c460c907418848c741c21fbc057de471880002f8fd1fa0004705ed220703005d3719fc3fd1a, 0x1b82e07b0a73283ec78055136e541903d2404604808e0bde3430172d220702e944100363d510ac8fc04b196435ed54ab8800002eb03164000040079632c60000300381c58c00012aac428006910381802e9b8a3420348164, 0x3c5d09813000003003130260000a703822c2e9b821a51094027512fdc923dd0fa4b86b14c1880005d05f1dc29c0005f0780f000060f1a5c81e85e11c3104007f31850c400001881702d050086084720e10c62ac568af, 0xc99918787016b2150af13023e1500000e2743c00000f17450477000d22070440ed1da0003fe7f0a650fc08690781a40007fcfe0702e9b8288d05ba05e07843fc0cd314e165318c422421837bdd281a1cb0139d1ba284c0d8, 0x7bc53234bf71b00002f9321880002f08e0a6f2f578690000c040015d220703005d370434a23416e99fc3fd1a1b01a44703c21fe06698a70b298c621121da1bdee9247bc08ca00540a800343939d1458346e880cc460b08ee, 0x25444065e7c0a47a8b4d48e48828000be3b0760000b2310ad01b1981f58efb81e15947b00007445c7800007417c770ee000014828ee001a440e0a70d222c3005d370434a23416e8a306215a0363324b07d05a4b86b145, 0x2ba440e08b0c0174dc144682dd0538691b03b81e01f9a8f3c7b0ec12a2805c9050cc1bdee8190364284f03e088302bd1700a80005005a0a02b42190115e0848e0b51c847cca2717764280005f1744048080000c01480901, 0x39e34dc10d92e203cf0150a829c3488000017c9a854000174dc10d0602000a8542500a2979181105646c0a7512491eec9605c0bf30030001a43c083c1b00001808002a15348780f023801e6af0bc238a185400015018080, 0xa8168400520a4000030520a4000030051a82000004a0c00c3c6854f50518ad07f07a054406912881c0769122500981e800d220703078d0bc2382517220014c2500011c1784069103822c0a84a0a7e7b57c6e09400018691, 0xae0005382b0599ac2500000215c1e800370437c68600600f748780f025528d8e0d5ebcc250760bc2386a1282860c0000152e43500005f075e3c25000061e34dc10d094153cf03d7bc1484f0431001581e8001744f840000, 0x42168720aa1322ad3f8fc7762a8000badefc037c8ed0f6144218ee0000180094e1da0000781007417c1d81485c0948ee9421015f5787f42d5802ca6329015c0003a0be15d78cd24c69e66e8570000e82fcd19d29e7d44d2, 0x7605205c2e5181c8770aa1e8f743b84d0b43d0000bac2581864036086fe44f04d0b43d00000f0200506b8aa7e02a80000f0202a81f040086110600f40a0eac1927f0b4088358a00b81185c167efe5a5d48aa00003c0809e, 0x8162ab096061ed3a7d419c7dc0d80c3dd7bc34c5302d1f82a80000600a3f07e000e097007e00000c298530005142985300007417e05c2e5e267267bee0300d821bdd13c1342d0f60000180c0180000e8078100be0c42bc14, 0x4c69e46c85b00003c0803a17417c188578280ec0a42e04a4762fc0b1e82ab7bf00df23b8768a19d33b4a507bf501bc178c033824df716813816def02d0b60000309c138000078100742e82f8310af0501d81485c0948ec5f, 0xcac435800829abc240480000e82f81001e0c48403b0290b812e940ae6842d99030c9e41a90b0520841106b0641002184609e1402a91b0b5dfcb385c7525a42d80001e0401d05f07605217025d280c4843030b62b81ae7f, 0xcf97b8930e79a2050241439d2139467a89da07eb30599c5e38d0d8d79a2a8138431f8470570c60280000280618c3180073f18c318006ea9723180000618c2b80005f01c1402d07f2873a427028a5e0603500a0121ac55000, 0xb60002f85b0b6000028ac0b6000dc10d0a813bcf3de0ac001a0b740603888305d07a4a06602e05e128241b821a0701d91d12af78aa84e0a40002905413c10c4005609c0002f08e0d2050240000740400780e17417c1885b, 0xa40001837412a2805c86919e168280ad10010c578212382d4598321a426c86395e7644055654b2a2b05500000c2b056000e888f8560000067245500000cb0c400000b827b9f0401803d4a8ea47241a4001280b644829886, 0x1992582b07b2aa2aa34f9e2dc200000ba0be4d0630000cc1bc3992d15c001a0b741c44182e9b87ba330538260b6001a0b740603888305d370434a203d2503303782e05e2044404a0901482b02d7bc47634f9e2dc16d458aa, 0x220c4180002003c680d0000018908d000001f6c8b3000040730aa000254500b91101a42d050086084678802382b4598d2136e54578b5064390683bb3bdcec8808111c149a0b740603888305d3704371a6460505d1508c6, 0xd05ba03020c3882905b15c2043e85d370434a208007634b1a646ca8398ba49614e35c740480ad9485c155204475e78d60ac0000e14425c358a60d60018d3232a11cc00040b416e80c08305d1542cc880d0d4820c69000, 0xac0b8508d317a4b4400d60a0178470481781681d82c1901703b853aafabc3fcd4278148000061782f0000bac243580002e142200698500b42783b8bd17a0005088005c10c6989e09a1686980017417c698d30002eb7c880, 0xb243c06f87d00017e690ee00098cb6d8d1da003d4146bf239c0003a606364003416e80c07105202a23c6a28b028178b8835cfe98cb68560a40002f8d90ac0002f83a06a0d4003416e80c0711060ba6e0a20520b61f457088, 0x273a349468a7e42601e0006e80c0293161b2d04c81091c43b4738ee02b1b80f87d5195842cd8d20c15f578530bc56c780df1be001a0b740603882919020c15d8b0d91da39c770152131bb578530bc07c625602b416c2c87d, 0xba6e08683d2503305e86f05e5544404a0d2f782d0500861f43f03d0000183f07e000a283f07e00017c5d0fc0fa001a08300a4c586c8e76e83b4849901c4418a20571dc0563701fd5e14c2f07d5180f2b08591bfa1cb0076, 0xba4341e01f96618002144682dd09b93c9a81480003abdc0f40003a96a0f00005d370435a0b74060418710522120f04709511e0f42d8ae17a3487349692e55418000078254500b911e239a08300a4c586c8e7212dd071106, 0xba0c03f10d9663644108823a0f34802f05af786366b1260b0570d7096358160000be12c2580000c0142584b000018588ae0000ea5f0880000168a0820000383f07e0000184107e00001690069000040078eb0c0000181b8, 0x682dd0550b312034083083106000037791a4000018f916200000cef15c0005d00d01a0000280601a03400005a42220000300ba6e086cb30780f748052d0e5803b060273a3434e8a058f74636466c2359ad04b0a40005e9b8, 0x5b0843f08105e0b8473416e8358068d717fbdf801221381685705c13c0579f03e086110600221621f0288fb064118278552cc34bbf8f72ceea51101e18aeb46db8d2a220f1a654af4588740197dc3fd330df0002042905d, 0xde2c75800060174dc0d62c80e06f80000c0e01c0000606e02e86921a2202905e0fc0b81782d1030846f8b0c8c24c550b31ae1b4490e71bd8d85800000d184738001742484900000c2c0580003704342905e0602202e869, 0x2000000325a1f8000078f91f200005b391f2000030f61ec00399aab1ec0008c081c69980551e71d78d8338ed0d78f49c8ee6cfa087a65f67c3ac0000f1e83d00000b28e3d00000f020ce87700000caa87680001c19c33800, 0x16037c96028a5e3ae100a80cf8e5b091810390435939cd03e72fe3717e81c910ab0b427860170039a447b05b0b6000081161ec002979181020a055067c6e1ac7b63c1f23bb32b61cd20d87e100deedb1b1e830ce0005d618, 0x18028840d2000068520bc0c02e9b82590801305b0001482f0300ba6e0868880d22c0964201be0a2979181023ac54067c838e47686b6c3988f38f40b603459700c50db00680000c2c85900021a6e0180880ba1a42905e, 0x144000030a2134000dc10d0a41781800d04d0841385b0ba0b8508d31001a42808417e1685805c13c77f9f0c01342801107c06426cee8b8753dfc4200000a018580b0001cfc580b0001baa940b00000185b0840002e834869, 0x10613c2aa212a23487bba971a0580b00000c0580b0000b60342905e0606e08682804d4be10827109980178bcdee2004d08d1442fc910fd16c518420000be2d85b00000c016de8b60002e8510a2000018028a214400382529, 0xac37f82cfb81e0fbaba94d1e00000377d1f40000301702e0000304708e000032ad1e8000058fa162000033b2144000037b3106000068e60601482f08415c6e02e85b0fc2fc9105a0b827b9f03e086110600220f82c419046, 0xfbdf8034a665b604b097c7d955b3b5acb801c0005b1afc000b0400f62f82900d1cc2403b144682dd0158471e19fc0f93c9a83c00001617c1004f0cf0420c02905e1082b8418a22cc2ac0b8fa01a398480150ec239a0b74, 0xa4178420ae02a6e02e85b0fc2044710d28835c7842111a400038fa0b2479f70fdd5e01c000061fa3f40074681a3f4000e1288dd1f98971f43e8000062d83e80000612e25c007318ae25c0001000e01c0000600e01c00003, 0xbc210571b80ba16c3f08101ad05ba0e61542cc480d020c3880b0830802f84f0210a02b467f3e1c8288588e11e80c82a8ef136e54a90071002f3304a954601c000161062f8280ad080278678a21e8154108e401a39855030, 0x7df3506400d0001182a8c00642044705e1542cc480d00802588d63d1e04e4770a2ccc100000064d63c0000557dc25851096000018b28a20000184b096001d1a29096000f6c0b040080000032df0800000309602c00018052, 0x14234c400690a04942d05c13c1df9f03e180088190460abdfc2000d0b2fb8a6962aec01c0005b00e34c2805a0b9cf8dc05d0601f84080d6e81484205e15c054170a113c2003b8221800c8348460abdfc2008c1ac238a2341, 0x1cfc42084001baa91084000014030690d2000093e90d2000029330b6000070520a4000037700a400003830080010020000be1002000000ac4c200000020146480d0000c02e9b8682dd02905e11c16c3f08415c0540382e, 0x1920002fb9b178000032381420000319a12c0001800701a1402d09e1800c8279662ce1739f02217c1182af7f24a3ec2e85b370434400d62c837c5e02c05c1f1d4a2203c1a5d6b4a1081e51b421cd60ac1600000a01842084, 0xad2210000500b41739f02208c1546909e1800c8278f706001c069662ce4947d8be03ceb45fa2218a36dc68690580542e9b81af0804b628108db050a36056400060c81122f0c91c377c3253f80c00017c070c919200002bff, 0x1800c8279662ce1739f02217c2fc928fb02a1742d9b821ad05ba22203c1a5d680ce002593787e05c0bc288931130844682d2002c1af09acdafb85e14dae80300000647e2f00009c164fb88041429a235f88842da2240005f, 0xc2a44480006001c068150a01684f0c006413cb31670b9cf8110be08c157bf8040f8ea5110690580302e85b370d05ba12c7dc1f817414d5e53440ce0ac05b4484dfca83a0160000fe1a9f702c0000b01800701a1402d09e, 0xefe59c3e3a94440303482c1124604088d03fabe69a8cac3a444801c2e03a32a00c00001c1800d0a01684f0c006413cb31670b9cf8110be08c157bf8040f8ea5110691f85900a944682dd1f7cd413832380628200db046800, 0x3bced108831b4010a269112055c4180000c0680d00000c9b8160001740480900000c0140901200004816012001c128f82c001a65c181d03a0000203000e0342e85b288d05ba05017c1682e09ee7c3001103208c13c2a966, 0x1c83846e0b82cc2ac1905513c33c2d73e15a2bc4db9503426402374d0e5834468d160a0ec701a00002d858b0000d05ba0e0ac207c5480006001c068211c83846e0b82cc2ac1905513c33c2d73e15a2bc4db950342648e017, 0x370d05ba06e034536b06912400708c07ef550832389d0340000383001a084720e11b82e0b30abe7c2786791c02e168568af03a0c82a89b72bced108120581b8a23416e934d4608315206bdc4e3b1c63c0d00006001c06821, 0xbe2e80d01a00001802b430340000203000e0340a85d370d05ba00c0860879f01a258fb83f07f29a482b000c00001c1800d01810c108e41c23705c166157cf84f0cf23805c2d0ad15e07419055136e579da210240102e85b, 0xe0340ac14d5f380468000081482f00c4c61641800701a0542e8e07df381460720381684f04311a320960d60a2070000040a41780605906001c068154c73807028c0e4fbc2e9b80a011c0d700c501346f8386d84000e000, 0x45d89d0006e02e8300fc2040385b05e0b8468040a41780600d288d042812517c168ab0fb17e1704f73e1800883e03208c13c2a966efe59dd481e75a99b3006d16791b2a1741d01467a06d0000102905e01898c2c830, 0x860684f0381f80b02d100dee20db60a9c5011c160000380102905e01898c1800701a0542e85b370d05ba07e05e1b42189e04233c2d73e1c82b4589201c2418710dc0642e02a8ef136e54a909d953c04d984d0f21c9f881c, 0xc00380d02a0102905e018071467a80b6010000040a41780626306001c068150ba6e00e12c84037c160502ac25b806286d8268803f11901c82d9460380002f99c0b60000205e03837c1805d3710809608d0a40302c807, 0x1a42fc928fb1121a80980e0f8535d4a2203c315d68db71a5441603fb625534889094604c0028b07b3747ffa90580000702c01c000028068820b00000502604c00010038070000032320700000506e030000041f055081807, 0xe20780005f0380700000600bed00e0000181402d09e0b9cf8110c00642f823055efe13c1302b01a598b38130d2889d487c08043c098000081402d09e1800c82780d2cc59d467a802a16c0e0180b9cf8110460aa3dc5f77f, 0x180500a001d1a3180a0000240506b012000960180a01684f05ce7c0886003217c1182af7f09ea32100130382585901e0561f1d482c0514bc0480a0d604c0000d0d2599111670580005d02b056000030052620ac00006, 0x600000302c05800398c360580002d05ce7c088237a85180b31401c134d44130300151a4b6bd788a0540500000ca90180000b41739f02208c271a482c16c269a880a8d25b5ebc4502a0b0000271da02a3496d7af1140a82c, 0x128038000500b41739f12c03004c0500d02a0584700e21e0280005f816058000040276bc2c12c0301402d09e0b9cf8110c00642f823055efe0a29791810202405641c79914550601f23b80b034ccb9a416030014000030c1, 0xb41739f7a85181742d8690931004778007a3640c028a5f5000481f7a40984e01c0d60002f8490920002fd6b0d2000068150ba2382010f01a0001d05f85c1740003ac4e0dc0003a61e0d00003a42a0b00003aa9c04c0003a, 0xa01a278620000dc0980ef50a326c81facc0f46cbcc11414806800518028070130580d01b80d0d60543108e0db3640fd40acc3640500015de012c06d04c1b4000059181b40005f074188310000140341b83405804c07050]
private def sub_c_0_10 : List Nat := [0xabdfc27fa8518054479660b6534b3bee2d40601452f7520243e06a0101580a0195160fc040000141ac0a88f0ba1ac000130141402d05ce7c0882309e1800c8278551ee037c001412a008500a14e81883580017418831000, 0x1402d05ce7c0882309e1800c8278551ee0947901907a06cad81f9b22853a0620c40007c15404a0940000f2841c40014d0ac050351540da00000c660d40000228b0a60fcaa0560000102805a13c1739f0221800c85f046, 0x16a460740af0e848c228000be2e8228450000040300508a1140003a78e1f0000040d60282805a0b9cf8110460aa2786028c0101b4470950041c4878a013e1894583fa8e06f48f8e0f45c0741231ce2888c1401021832a008, 0xdec03200002003ccc06200000c428450000183200a000a300506b0101141281411c25447802140188040000081402d05ce7c0882305513c300191251f6a2c1f8190361f078f8d26c3502286d2762384a8717b643c7989f, 0xa01682e73e13ca301280a0301883252f2300244306b8601b0150190140001309c0381ac000ba0c81900000600a19032000e0975432000174444310000081782805a198ff01e81b0f8028430452b7e383101f0c93ec05000, 0x184748d904a000020080bc43c2805a0b9cf8110460aa2786003224a3ed4600a51622dee03fa8e5509201bf1a56c3d0d403e3a2370950e227c5a92315e1d08c08110c0940500000c09412800e8d0d0128000080202f10f, 0x5180f46c88a03ef480f0700380700000a06e04c070080bc43c2805a0b9cf84f7a85181881e8d911407e6cbd20b20780e06b030098320620000122813bd261ac0000406e0d00980e196125ec93b02a0a8310002500985382a, 0x260b01a03704a18843045230070658492b60540f81e9b2164323d224926c4a8b41402d7521df15e438628420e856035eff271c040400000d0ec358000e029c320000bf3b40f000011ea02f00a01c0dc1286210c04c2805a, 0xa8f91c24f01cae58c2480000c1a0248009b2fd42c84600019a9e12808a000670cc0261080006621e1680553c0381040000500ca100e00000c10405000009ea14605024a2f82d0fb17e1704f73e180088190460101780500e, 0xa8e1180000421e0202189e0b42b4108e41c23702a89b72a2e0190ef518460618410840641e81b0924ec788410000f40d8490920000209e0b42b4108e41c23702a89b72a2e0190ef23030cad87a2d607c0a84508c04fd53dc, 0x8dabca68d50923300701306e5723d846000011460080860879f10f082118a68e41c23705c09e0b42640c83d03656cb58f102a4ec328867b751c520ae01a4d8a98b92141d8248000081080c83d03656c7881f27611832813, 0xc4124006931e2a2cae1a11aa15c3100000843c0404313c1682300a039ea14603f5163643608a0a0098808500000183a85000001081813296354a685d0d40542480008243c0404313c168568211c83846e055136e579f28c, 0x80202189e0b5ea14610f0821180501c0514bc048490320f49201b2b65ac7881f02a0a8283e57a6218d0bd90c407000058440f3df9e930c4000138a60fa1400004101010c4f05a15a084720e11b81544db9509214007037, 0x2a42cb30260ba16c0b00c15605c0ef3b442048370362021c04092046151c72bdb517388240ac0100000340f0900001452f0120981b10104c0004705e082118243d508c0004705e02a42c2ec2008c0011001679605420800, 0xf50a30047801f05500510306e0943485e02a034040000743a805000f50a300e05e11c534041430840540c85b8800200000401010c1081c08c238a685e0622782d0ad1c83846e055136e545c03215fcf86791cf50a300502a, 0x74400510f610c0e80009a1dc2d01d000a2c047a85185280f02e05e0b44401c2c80605307d0300006b87b126300b401c00017e2f8170000346bef7e00270090001ac5901b00d0000107c15420604c2e86a02a02800004, 0x7aa048000040bc238a680a062023d428c02a1742d8167dc0480c01907a06e6e9ce1e222fc68907b23b06a07e102481edf3e9222300c0000080202f08e29aa33d405b7dc0480b8160ba0288183f23aa2c0a07e7bc0600e818, 0x5e1bd4615b03fa400e90f17bea1ee03fa8e23c92691f1de34253cf0a821816be503c0000928c03a56c0f8ec03c22c0e800025ea14628b1b20784501f03a0000200e0360741f8180000202f08e29a0280c1430a60480a041, 0x240786c854518228308080305281e81d11e254aa91d292328100000080200c01d0242f54615b0f5a403782f03c0d01b8cb2d6054253d910cf6dea80226d2441084c1cc080550dec6e0780000654a084000040100480c07a, 0x2c8a0250000200c01e295ea0090d90a80b54608a03e1841ea8b21e2f41603406f3641004004a054b743f8d2421ef13c18c1832302000001010034058a33d401203c3644506107a0224d91d292328128000080d0167a8, 0xdefc004e01d00017e6801d0000200fe7f0320f40dd647b81653188e9c01c809000008a33d40080242f40c01d03ca2c1e8d9294184450540de0bc0f82d04040f4a11d9f66846abd318c12b2302504c3f9c500800000c89826, 0xcf93720ece04a3d82a84f1b80940000646209400694d22a2c0fe7fc8c0983048626e3fa7d820000a2de93de2940b40f00000802081e940679ff48d600b20fd4581f0bc2380ebef0ae4dc396872c00609ce8d199a2806b64, 0x640c800005b660c80003a1ba0c40005fab8098000040119fc0a83f2060cc6ce91d295813181d2dc0967582500001004103d280cf3fe91ac098c8e83f1b2a2c0f815188208b703528c0786302017a3301452f01a461b8081, 0x3a0002c209ac2058000040100573f81f0240fc8181d04aa2c6ce9118809904daf02c0c42d882d0e5803b146d1a0c8103d20800b409000441a4f4a11d256f4cd08400000233f8c418c0d8100d66c2080000b20960d80005f, 0x620002f81a03400375572034000044200703200d028a5e02404800010094068fc1122731436c2003200d07d04c0a07583104c000030d10620005d05fae6098006f7e00270128000080cc81e91d280581f8d907853e7596e, 0xd1a03412b64018000020080240541f903066a2f48e9402c0742f08e0ae6860a0729a65180c2630b6332103f001a03012826012401b662808e168ab0b60341704f028a5e3af9f37006208b3111a0120000303106200399af6, 0x7aa0240000188803400008008054090090320f49201b0f83c46108462fe384805e11c165318170e559a703f12ba036229277b21f83b3db26c02400004d0e4e745160d1a0309613b0fc1e4810b225435806800d0e4e745160, 0xae2384780d7ca2180b646c685d03d83e0895e80d000008060a502e05e23c090aa1fc0a4600e40c61ec4b81602e058000ba81005c000065bc058001280514bf300120001381680d0000240681907a06c6105e11c2b815041, 0x12a2805c8182940b81788f0242383781c1279186b8aa02c590490596aa2f00081c000004034530020000f8182940bc1706f2e81ec0e0c00566c80e0000080201fa8b00e1b00c14a05c1bc8191dd28364198092b95d0d0859, 0x5160cc0386c03000439057002000040040340fd458070d8060a502f05c1bc8191dd283641980911c23c06812080f95ef086146f4f57cf40398d0550fe02c0a4600591c818c3d80103a05c0080000c0740e800e630c80e800, 0xf401c0487cf1a350789240de2f41780d094f95ec886024000020070120fc0081211c23c150cc0305285e82f0940040000401040f4a69107e3654583300e0240a03b0ae1780a9a106a0493181200017c1c8120000100403f, 0x360f4ad67f62e1fc3e78df1c3c403bd90280589b4910ec500ae9047ec1640a00009c08c0b0000080041e81b0323c403bd90121f3c68d4f1c491f2bde146f4caee872c04e746e8a130050000080080040c81b07a56b3fb17, 0xf83c7c778d1a80583946ed5e5740be872c01589ce8d0bda28090141300a9fe00100017e74817000010040070120041e87cf1a353c701b0323c4470952b41fc0a06414e0a89dbdb18e4da7a0762800580000401004800819, 0x40400901c01c0213b0540300a8140ba210a808e25e41c0b0a59cf9fc0b80007421c0b0000748480a0000020d0098000020b0090000020dc070000020380480000204c0380000e00400800008020048010320f49201b, 0xae2387891d93629c4a8030161db523921883d43ff3e0841e05e84a00600005a0101600001a000060000400e00e0040201202602749e91d28418ae1a10ae23aba059af03c46c81426f3dc3fd4011e0a82114a17a0bc25018, 0xc00db230d66c205c0000100e0ec2e8150160000400901c01c0be91d27a507895cae8418d085711c06343960d1a00c0a816cfe080620760060000480e00e0100981201005c0c00cd0e5834683016fa2349e91d28418ae1a1, 0x44d80b82109801b1ee4d15401400006032018007335680640078e2894600b800012020090130182380b8050ec4fc6207f62c10aa00bd05e23c2500c00004c4700514e23c0280000b44802800010318b068dd0f9fc62076, 0x248f7a48c970460140000e0120040180507a32c0601814e0542e96b0a400c000040e01d9ed9360300000080407a32c0a12f2a00300000100e0480980400602c4700c18c0500c15029629483cf79ce0158b070a80204433db, 0x7bc3642701e03fabc0b01501810894027018000048d92940340600000204c0480800800c1e80c197a1cb03d9273a340287627e4d9ed824230587266461c6d845400f1240140000f020cd407800002010098120060f465bd9, 0x11c00ca58a57b20349b0760285427b9079ce05d8b13da802044300202208426006c7b9345500100002404005016239ed8240e64fc6206f0fe0342100d00017c5d15f01a000040130240240700501623801e93d2847478d74, 0x6000008070120392e00200001c02008012038090130060140588e01852dec8013432440101511e2100b0880b298c0f8237ee0040000402601c0180c7b200648bdb00a4b42286f084f4b5780200001c0080402404c0280b, 0x800006804002244020000023e00680000c0046c00600002c0080d1c402c0000300e0306680d000004aa00c00002fc200b0000180080b0c202c0000a1b202c000010120387480a0000144700600000c0080a00a000016af, 0x580e00c0080200a006004029290020000180d01801c8a8030000100400927e0100000e01800c2100e0000100712801c0000081501c0000780101203834801000007c0001000007c080f00001802076]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def sub_pt_1 : List Nat := [0x1005318b000490630002906300019063, 0x1805338b0c02d28b1005918b1006518b, 0x498710005167101805938b1802d38b, 0x5e4710005a47100049c71000518710, 0x596810005168100056871000526710, 0x55c810004dc8100049c81000518810, 0x526810005e4810005a4810005dc810, 0x494910005aa81000568810005e6810, 0x51a9100049a9100051891000514910, 0x5a49100055c910004dc9100049c910, 0x568910005e691000526910005e4910, 0x5e6b1000526b1000568a10005aa910, 0x568c10005a4c100051ac100049ac10, 0x5a4e1000526d10005e4d10005aac10, 0x568e10005e6e1000526e10005e4e10, 0x55461800569310005ed210005aae10, 0x5da618004586180045661800594618, 0x526618005e4618005a46180045c618, 0x5ec618005aa6180056861800566618, 0x45c818004588180045681800554818, 0x56681800526818005e4818005a4818, 0x5ec818005aa81800568818005e6818, 0x458918004569180059491800554918, 0x5269180045c918005da918004da918, 0x596a18005ec9180056891800566918, 0x566b1800526b18005aaa1800568a18, 0x568c18005dac180051ac18004dac18, 0x5e6e1800566e18005e6d1800526d18, 0x55452000569318005ece18005aae18, 0x5a45200045c520004da52000456520, 0x5685200056652000526520005e4520, 0x5587200051672000494720005aa520, 0x55c720004dc7200049c7200049a720, 0x5e4720005a4720005dc7200059c720, 0x5aa72000568720005e672000526720, 0x458920004569200051492000494920, 0x5669200045c9200051a9200049a920, 0x460b2000568a20005a4a20005ec920, 0x49ac20005e6b2000566b2000526b20, 0x566c20005a4c2000460c20004dac20, 0x460e2000526d20005e4d2000568c20, 0x566e2000526e20005e4e20005a4e20, 0x494628005ece20005aae20005e6e20, 0x45c628004586280045662800514628, 0x56662800526628005e4628005a4628, 0x5ec628005aa62800568628005e6628, 0x456828005948280055482800494828, 0x45c828005da828004da82800458828, 0x56682800526828005e4828005a4828, 0x5a4a2800516a28005ec82800568828, 0x566c280049ac28005aaa2800568a28, 0x5e4e28005e6d2800526d28005e4d28, 0x498730005167300056932800566e28, 0x4dc7300049c730005d873000518730, 0x5e4730005a4730005dc7300055c730, 0x5aa73000568730005e673000526730, 0x5aaa3000568a30005a4a3000596a30, 0x49ac30005e6b3000526b3000460b30, 0x5ecc30005a4c3000460c30005dac30, 0x460e30005e6d3000526d30005e4d30, 0x566e3000526e30005e4e30005a4e30, 0x5ece30005aae3000568e30005e6e30, 0x49ea3800516a3800569330005ed230, 0x5e6b3800526b3800568a38005a4a38, 0x568c38005a4c380051ac380049ac38, 0x49ee3800526d38005e4d38005aac38, 0x568e38005e6e38005e4e38005a4e38, 0x596a4000569338005ed238005aae38, 0x5aaa4000568a40005a4a400051ea40, 0x5ecb40005e6b4000526b4000460b40, 0x5ecc4000568c4000460c40005dac40, 0x45ee40005e6d4000526d40005e4d40, 0x526e40005e4e40005a4e4000460e40, 0x5aae4000568e40005e6e4000566e40, 0x5a4a4800556a4800516a48005ece40, 0x5e6b4800460b48005aaa4800568a48, 0x5e4d48005a4c4800460c480049ac48, 0x5e4e48005a4e4800460e4800526d48, 0x5a4b50005ece48005aae4800566e48, 0x568f50005a4f50005aab5000568b50, 0x526d60005e4d60005ed250005aaf50, 0x5e6f6800526f68005e4f68005e6d60, 0x5ecf7000566f7000569368005ed268, 0xa9062010990620100569370005ed270, 0xa946201099462010b9062010b106201, 0xa988201099882010b9462010b146201, 0xa4a220109ca22010b9882010b188201, 0xbd222010b5222010b4e22010aca2201, 0xac883010a48830109c883010bd62201, 0xa9ca301099ca3010bd083010b508301, 0x920c4010a48a3010b9ca3010b1ca301, 0xbd0c4010a48c4010b20c4010a20c401, 0xb5104010b4d04010ac9040109c90401, 0xaa4e50109a4e5010bd504010bd10401, 0xac9250109c925010ba4e5010b24e501, 0x9a50601092506010bd125010b512501, 0xac906010a49060109c906010a250601, 0xbd506010bd106010b5106010b4d0601, 0xb4d26010ac926010a49260109c92601, 0x9a507010bd526010bd126010b512601, 0xb4e27010ba507010b2507010aa50701, 0x6a883110bd627010bd227010b522701, 0x734831107308311072c831107288311, 0x9b14311073143110730a3110728a311, 0xab563110735631109b9431107354311, 0x6a8c4110b39a3110ab9a3110b398311, 0xbb1441109b144110734c4110728c411, 0xab564110bb9441109b9441107354411, 0x73145110b39a4110ab9a4110b356411, 0xbb9451109b94511073545110bb14511, 0x9b146110b39a5110ab565110bb16511, 0xbb9461109b94611073546110bb14611, 0xb39a6110ab9a6110ab5661107356611, 0x728e5190a396419093964190bb14419, 0x93965190734e5190730e519062ce519, 0x73547190bb1471909b1471907314719, 0xb3567190ab567190bb9471909b94719, 0x729062106a906210b39a7190ab9a719, 0x83506210735062107310621072d0621, 0x73148210a3986210735662108354621, 0x9b94821083548210735482109b14821, 0x6a927290b39a8210ab9a8210ab56821, 0x73547290735272906ad272907292729, 0xab9a729073567290bb9472909b94729, 0xb39a9290ab569290bb149290b39a729, 0x7312831072d28310729283106a92831, 0x8354831073548310835283107352831, 0x9b14931073149310939683109316831, 0x735693109b949310835493107354931, 0x735283906ad28390729283906a92839, 0x9b94839073548390bb1483909b14839, 0xabd88390ab56839073568390bb94839, 0xbb1493909b149390b39a8390ab9a839, 0xb3569390ab569390bb9493907354939, 0x4b9820006a1020004a1020b39a939, 0x6db8200064b820004c3820006b982, 0x4a90a0004290a0005210a0004210a, 0x5410a0004c10a0006a90a0006290a, 0x6218a0005a18a0006d90a0005c10a, 0x5c28a0006d20a0005420a0004c20a, 0x652120006da8a0006d28a0006528a, 0x6da920006d2920006529200064a92, 0x240000000c000000040006539a, 0x9a40000067c0000067400000034, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0x121400000aec00000adc00000ac4, 0x126c0000124c0000123400001224, 0x14340000128c0000127c00001274, 0x145c000014540000144c0000143c, 0x1494000014840000146c00001464, 0x4460000031e000000ee0000015d, 0x4de000004a50000046d]
private def sub_c_1_0 : List Nat := [0x5823b8f23b002615823b8ec005763a93d5d0015d5823a9395d0023a98a3e8e80098e618fe3a002618e9600015f9855d9355d0015d9864c57c0098e6292d5d0026256d5f5803e570009895b5715d0fd5b, 0x8fc0099e508f80056e3c9223d0023c5815f91e3c0023c8ed5d91a3c0023c98a639163c0015d8ee3c9123c0023c9863a90e3c0015f5823c90a3c0023a9863c9063c0026398a408f0008ea3b8f63b00261, 0x23e99e648721c0014999e398e4009021d525490014299e3e8761d0021f87942508008fa6487e1f0023f87a55900008fa6487a1e0023f99e3e9523f0023f99a6594e3f0023f99a6594a3f0023e99e51, 0x1f4008f15d8ea4a14808558520023d56e3c9263c0015c9883f62d5e90c008f55b03d8b5fd840a01f6498b0023d56c0f9081a62d920b58b0000f0682864a420021e96241001428fa20880008e61c5294a, 0x914008fa67004010021e90659910008f16b9298b002628f55b98e3b9855e03d956510f5856c069920b5786459762d572248a5bd745495a5d4521f563590061f40098a3d56d5e03c7b54c7d155696144c, 0xfd5e654120b9068ad3e4f62c96a455121a91a1b50e210e1c0114d8754d8002408755b9895c8f66387d4990620872399914a8ad3d915448693e8b10e6541058412651061c90b756460024496a5c8a25d, 0x56d49585950483f5781a6482d6441e650dd61d1d618e40ba1b50d4595e21868f4700160f40e84a3f0024087a3f959d50015c98a3d98e1f88241526448e61c9921d9015b508018ee615290e650de04161, 0x8755b9895c8f66352a6557e6143995041610490674e1716c5b0021f882415253e4f62c9194d91c00912398726496a5c8862e9754e5121a918009122e96a2e002418821f98d5c98a408761c7566450a3d, 0x41a3f91c5b85e463ecff1c90b86a2d512481c8007564495e5b97648002408763d0055d9854943906740501ca121c8008f50a85e170023d5726256e4087549474105843f5781a439065352384a1700240, 0x6d43308a488b54e8d0aa92c22002418815c9883f5782e0f4f76a64b001d595e2192400902638f55b9895c8764199239870105843f439950495e069920b5782d1531b99107994375862dd69124de61d1d, 0x5763a8721f9061d87a405095b5710e65410584120fd5e069920b5786441e650dd618b75a4b454c4937987474e40b9064d46062c08558551b8635ccd88fc7291e171685b91a493ecff50e052e5e832df2, 0x56e628f6638721d87a1f52a415240157d608e55c8b13c91a471b90e65410584120fd5e6482d645944185a191d33ecff02c7f8b47042dc6848930621568c24060008821f390aa92c5b0022098a638f639, 0x9055d8ea1d8715c8e4105843f5790e6541290c2e651065b01a909920b5915e01e1f4dd378b45bd8a6198754c89390b74745212569590971f0225ec08558551b9733623f85c5b06072090926600800240, 0x1682d5e0520026298d5c655940fd572255e049926142d6441e3117554c551680098e625723d56c100208856952131610fd0e650de55d5e654120681f1617f645760a09463052002639895b8f61f90220, 0x4c57e2d8ce5a04a594966a044660591903d758457d9ff2ecaf7c8640023a580018ee6187dad1ddcb6d8452edf6190008fa6700c030015c9895b8f66343994040082215a379525843f579950484c14992, 0x630b75a04a59496665a9164f03ddd61120208c916b4640024198e3d572625295b902398721e87620524019861f99a3b8e9420fd5e03c286481f654df65107845436442c5e4fa55c8938c2e8213408c91, 0x904ff402328cd401f4009063998e628f61c5714252a6157d6087e1e880030063b5261d56e400fc5554d1f5780f0a1925e4c61619537c1f645943e9572259741ce30b94386d0b49a111913617c9309d39, 0x4f6478bd0045e0e2e40090620572628f55b8e6638721e87dd58764052a6557664986668ee3a95e235193f89d1f869970fd5e03d95651070ba291f60f45c4e2f2268cd4b8d4356f0d610caf7247f00220, 0x87e1e50a1a498c095e215843f5780f654df65d943e9572295a224e30b87f4fa2c0f5b83296812965258a56bccb0015c98a3d56e3998e648721d7554a8824195e2747e1a65c3f5780f6559441e115387f, 0x8e94956d4287a1f8823c52a3987257885610fd5e03d9537d97650fa55c8a5485554e1a5690738c2e2e4c0498cb8ad3e8b0386e0c832a4a5a1f0128ce5acb900241572628f55b98dd58e95d0066452620, 0x869610fd5e03d9537c286481f6442c5e597650fa55c8a56952225070b8583191f1555319257884b942882039af234961f965019682d8ca1ed7e6e134300d17a1e61d882002419923d98e62571d50055d, 0x41e2b4f93d8b0a542d4d8462e490a50015c98a1e87d49906209121d9015b5093d9693e8b0965843f5782e86d4388438295af294009063998d5c98a647555b87a3d8ee6187e2050a1d900015763a52a1c, 0x65d943e9572295a5488941ce30ba1a209755d894630b71316812965258789296b025531b8a52a06f92e2c7593c42e1b6bd4303a2120800572628f55b98e1c8e61f882415254a479975843f5780f65594, 0x98d4987a1f8f6645715b50a2c4f09686d610fd5e03d9455c8a5682e42cda429bf8843c8d03327dac2e400906208e55c98a639923c5763a8714987e1e50a1d9023d56d610fd5e03d9537c286481f64579, 0x245a8111d61409f88e2951835899ac281763291f2800098e1c8e5490063b9854a9955f58195651078b1d64604583de534c8f7dcca002418815c98a1e87d5b508965843f5782e0cc9f6b09f0024188262, 0x41c2e3c0453d9d68d04427e290d5ac2789d7743500241882638f6628e61e87d5c56d490055d9864050a1d8722c4f0965161b91d445843f5780f0a19207d9165d942295a5499541c2e0f02788a3486423, 0x6fda9538932a2228d2195d89f08c9147d2688dbe51844898ca0d40087a1f8e55c98a3d56e63906200063b985498754200e665821c3e8e35843f5780f654df65d44514b98b13c25a1b91d9455c8a56952, 0x64597650fa55c8a38c645d8942a18c92c9e00241882638f55c98a3950a1f87a640055f5814956e1c9021d258825161b91d445843f5780f0a19207d9537d97650fa55c8a5695241ce30ba2c4f0b928035, 0x511610fd5e03d9537c286481f6457965d943e9572295a5490738c2e25878928350f54d91a499765b279bf8b4452c0f73fd8c2517647e0f138bc73035002418815c98a3d56e630fd5e03d9537c286481f, 0x572638f4100f99665d5e0459421ce05649e000351284a0015c98a3d56e635843f5780f655943e9572243559435002418815c98a3d56e638e54287e1e8f244990018ee1d8714a986655763a2094586e47, 0x14210684fc1adcd008008fa67008020026387d4990620872399914a8ad3d915448693e8b11e65d4d42e2e84524280009895b98e3d571610fc2c5780f6519543d97644880795a5b4de2255727c0056e62, 0x55d5241c1e0ba2b4f93d8b25a91544868a086d4388e214fc38896313b1406f0150d00d0c80220d086be102347e44605008009024487e418814a008015766187a3d8762b4f93d9694388d3f8c54084520, 0x5763a876649995f5815c5843f5780f6559443d97379572242e86db8514c076ce96f200241df768150340098e62529499121c8764087d5b882648e55c50a1e8f641479610fd5e03d956510f65c88568de, 0x9861d0055d8e89e5843f5780f6559443d972215a3795727d810799125028635792e15241ce46482e0f4f76fd4e2a24b2347e814bb7a0760350b8545f7419d110c076c0d00241882628f55b98d4287001, 0x8ee1f0055d8ea2c4f1956510f65d07649792a10b8653617dd6664442347e80a05394f02ed107f99d3003200263872399021d8f5494d195651074293886415002418823956e639895c9921e8f61f8715f, 0x4d03f57a4203d956510f65cde6091e0799141c280b8159183209e1942e2d3fd1683c32002628f55b98e640063b9855e03d956510f65cde55e420a032689bf114320021c8e66357e615261d87a3d99403, 0x6510f65c88568de609792dd68194b86487354c095f9340091e5484b41c1e0b80d8b13c4f83286d435162389e295187d83d16914341b1a003400906638f55b57262872399021d87a1f8814952a2c4f93c, 0x66444236027d4e53c1107f8270015c98a3d56e639021d8703f5780f6559443d97379435147f0c8008e63a5764198e3d9895b5261e8821f50a1c9021d5295c9909e27d8a605610fd5e0a18d3924203d95, 0x6091e0799141c288b13c4f83286c15918278b4ff45a0f09c00906208723998e3d56d5c98a6157d605261d87a6500c018ee1f8b13c0fd5e9080f6559443d973798241c286482e4990b8213617c9309dd6, 0x45d007f607394424ad2f809d411002002610055f5821e8f61f8761c4a50b8205f24d992347e82dd02ec447a1db1d86c002638f55b57262872399021d5261e8821f5094a4d03f57a4203d956510f65cde, 0x5261d2789f605610fd5e62a4203d956510f65c88568de6091e55c28635792e1522dd6812c1e64507391920b8651cd530257e4d0020357609c3d3ddbf5386c86d435143295e2389d3e4f53f8962f470ec, 0x9895c9021d871d5991425263d56d521b9610fd5e03d956510f65d5a3795712d073902e86d43516578861a2a06f92daf7580e0240098e3d56d5c98a395763a991429021c7564187e1e8ee61880039955f, 0x8ec0157e615266456e40880615843f5780f6559443d97221521b896568de41c280b80d86944514b97584517e1980c23244596600d0023998e1c875491b9956510f65d071c10b7580d002418821f8e663, 0x90cb75a1780b5920681f5fd821296d009651e18b30d53154095d809002205726256e638f61e87c96279610fd5e03d956510f65c880a1792dd6812ce40240d2aa4b024009061e87d5c98a638f6398761c, 0x651073fc2383e268a8bc05146331b98c033505408d8140021c8751f401174c20708c005726256c3f579925b85a0a02d1e17c034009895c98e3d56d0e1496965594041610fc082215a379572255257812, 0x5781f6442c2d97e4d082512454f48854994568de55c945d85554d4586e480a22c05649190148b4150023d98d5c98a1c8e61e9114a9955d8ea408755b87e209053c5125d9711f515610fd5e07d9703d95, 0x2215a379575495e6541290d060341a07d7f609910a02c6318d2503520976019445151f319689164886d3d0554d924648b4ff83dd31380600142872399062098d5c8f55b98a408754904161439950483f, 0x54c280b18c6349438c8212976511455a11f31a459221b2d8154f54d5f83d925341922d6fc143fcf083e184552f7e8060024098e628f55b5723b8e61d871428824152a6557661438525a4105843f65008, 0x4a430341a07d7f609910a0820b18d0240098e628f55b57239871428824187640990018ed4a5255d00e6557d0e14969041610fd9402088568de55d525799504a430b9060240d0181a07c6e1117f60991, 0x6543f90c12578082215a37957224525a4068ad3d91544868092dd780b5920681f5fd822096d008a5594020026298e3d52a418821c8e55b570068ad3d91544438525a594040082215a379525843f57995, 0x8de384111b8240d002418826444cfe4314e49e0c024000401b64c080023d56c100180864c060026256c3e578290ad89020009895b0f95e06c1d6080600263572628f54a882418e61c9915b0410e58594, 0x912398725a970155125d8a015002418824452a39902648ae4696a5c44cfe8694e88a6097e5e8a50446e0905400882414f49a1a1c7050008e61c876407562451d4852c0d50e5789c0d002418826444cfe, 0x485e776d0d3e1d2050009021d8f55c98e6256e618ee655261f8784265997049610f90f6508756429578366c59a3843b08dd72342300263906209021d7563d56d4286d4395e21659973f82503a1608c00, 0x98a639915c8ee3a52a1d9956000c01575495099665d0f049610f95e0a5930749e5608b650875515115d7402456565905cc9463c4c598a244c665e8363fa1a2a00d1bc140542f708e52b9ba2fc23261dc, 0x650fe0643983249435038d0320024056d5c98e628721d0099665c12584063bc3e578362a0f50edaa09c0098e418821d9995f9861c5095b87945659973f9cf17069850202359808c0087e41882408f55b, 0x928a2018b559cef44c660d8fe024145114508e459221b4f4270c8351dc84299ed8322d31c500bdcc70842050009021d56d490f9590d9b36a8f80d40090620572639895b9923d65997049610f95e0750f, 0x318b85cd8f250230021f9023c8f66256e638e61d871428823a58264904015755c52a658ee610099665c12551610a4085b09e6115822d0f650870f95115d741597a5655e64c1d641732518f131661e58b, 0x7489a115b170c300ea2f1080098a635715b8f6435843e5781065811651095455965c8b5b570071901302a0ad6a5998a021930c8236117d158c555042002639062087e1e5094d659973f92c4de160c800, 0x8764087e20508018ee615254a5722b4f6455121a9693e8b2435843e578106581165087565515619722d6d071900a82b6384c018ef64d7a08c086118a3f83686d438862742442288325f4c55505719973, 0x8ba2150e5d86d448683b3cdc3110009023d98d5c56e6287620906398726452a43584060f95e041960455865c8b5b41c6402a0ad8e3bc368ad3d91544868420ecf570c42002639895b91241872399923d, 0x48fe0f95e0d85f099c33ce2f0c1a37486e12c005715b98a639061f881498f53e8b13d0f95e041960459465d0d42444128009895c8f55b98e448764050a398726452a5a970ee0419665cdf0483e57836, 0x7410659973f8110d87724dc87b445141f92fdb67b03b0ea1b88945465028244e002625723d56e638e6409124187e20526640055f9854a50a1d8713e8b13d1114d86d4586a5a50e27128ee0419665cdf, 0x8f66356e62571428721d0063b986649995f5803e57810658110759065cfe831e20983b0ea1b74a225151911609780d5241f8148009023d98e418815b98a3a57d608ec0157661571428721d8e6640f95e, 0x1cc681986163c4b0161659820234a26a04e2b44b002418821f9021d8f6635715b98a1c0055d985420f95e0419604567075900d99465c1237d5823159545a810598174fe139ad14850065d21380090620, 0x6a04e2b405002399895c8f663526448721f8823b9854256e1e876409044a4f65a4fa2c0419665cdf049580f95e0459423159075900a57a08d130a8ee5448b3f8361114d86d43516270c97d314b355167, 0x3161a551391998f7484c01400872399895c8f6638815b87e1e8ee61876409044a4f4106599737c125603e578116508c5641d640295e82344c2a3b95122c360812c2357d314b3551671cc6163c05598a2, 0x27887561845448b15d740522b10805050009895c8f55b98e415261d8700157e619921f881420419665cdf049580f95e0459423159075900a57a08c2a544fe4f93d8b04a12c059194d0ca1b8597d5145f, 0x5f162188075ac520023d5726356e620099665c125843e5790f0517f0202b6401c5dc1b550066515822c8c565515d057620b51316a12c009895c98d5b8f54a0099665c12551610183e43d940a40864d6c, 0xad9006c36650fe8ad3e4f62c91544868566c83a0ec178ba0d4243a0015c98e6256e1e87d499062087239991424f6455121a4fa2c4499665c125841b43d943f8a72a4858ba0d488560023c8e9603064a, 0xf83605922710160015c98e6256e1e87e209054950912659970496106d0f650fe4f93d91e2c9190d48a0d158009021d56e6298e1e87e20905498e61c9914a571428f4a3449976588b43c125843e57808, 0x991428f55b524020517f65997049610f95e43c080ad900704b37d6d650e056586550061249e5dd8a149551456222c1b15d760e91261cef0d8fe86d43516578861a3d01683509039c4058009021d56d49, 0x15816164a3198363f8712add13d03b6a85a002408766298e1c8e54987e1e56d5c528a365d9622d0f650e0049610f95e0d8d94362c7113c0ec3991a2d2642f6c059002418821e87d5c98e629021d871d5, 0x8e55c528a35843e578362642f6c061002419022087e398721d8f55c98d5b98a640084b65997049610f95e43c145fc080ad90070df5b40606d873bd541249e650e0619595dd8a149551456222c575d83a, 0x8f55b9895c98e1f879490099665c125843e5790f0517f0202b6401c12cdf5b48b550061249e650e0619595dd8a149551456206c575d83a15a461841661cef0da2c4f22d3d03b71064002408755b98a1c, 0x87e2056d490063b986640099665c125843e578060d90f650fe550145fc1b0202b5dd900704b37c9e380496296d61d596185222cef5546614457589760e85605859168640e5c4114f474414002408721d, 0x572639895b8f40265997049610f90f650165608c545590515e0181b0202b5dd90311882d44c5a81b0015c98e6256e3d0500265997049610f95e0190f278b45b1770202b058009064098e628f55c8761c, 0x12c5143c1690c521a06906d7f169930759056064231515644c1618f5cc941bc005702a1b0009895e1a40056c3e1a00056e40874361940098d941900056c2916800989611480098d971440098d9612c00, 0x1450f1901690c5206d7f168780c87d0023d424780000205a431481b5fc5a5e8065b1831c0481e58b1d800572639895b0099665c125841b5fc2964c3e43d94059582315122c0660d74120585987000002, 0x7a0b0300773407462dd8120e1638ef7081302dd91d48f7a80b0015b5726398a1d901490099665c12584395341b5b10f650165608c0f836288a66cc830014a8ac820021f8813e1fc005262c1f8000084b, 0x21e9055b98a638f6405263b574018821f8761c5295c8ea6557d600099665d0f049610f95e06d7f0a59307416610831c01544d4d8b0396402a56194231595e8235f52c5b014018363f881246052fdbb, 0x5726398a1e87d5b9063a57d605261d880030055d06d7f0099665c125843e5790f0a593075900a81656194231595e8235f52c610140d8fe91d4d0e4831c11302db31dc93290846ede9818bf1d12178c0b, 0x2ac00529c2298008721d3bca50021c8e55c528ee0bce6708a00015c0bc9f00241880fe278009921a268008721d514990021e87d3f260008764051896001d595c8500240875431d4009062044c1300240, 0x148681a40212c5143d7f16993075901b1581908c564061949e1fc828a41527ca0638a5298ab39cad8cd4b8d5052ccb62ddfc25800875192dc005766600d1a2d800992092cc0087ce12b4008ee6500ce5, 0x142850ad0023d40c960021e87d2c1f4001d81690c521a0690084b1450f06d7f16993075901b1581908c5657a08d7d1f47e1fc8202c962ac0b0014286cab0001606d8404c7521623258982649a89e43, 0x8189f0000212c5143c1690c521a06906d7f16993075840548204d901b0061949e2dc9a0349f2818e294a639e2a46d042cc0d0021c8e5442dc001d41b5fc7d0084b1450f1901690c521689e259332b4b6, 0x1cc671e4009021d56e62872395714a1b5610f95e0d82f19da419c009021d288a20021e87d3c2cc0006d7f1f40212c5143c1690c521a0691699307590560642309e6109427d73298008821f4510d4e928, 0x5815f99890240009009c27000900912e4008f640204b80001690c5206d7f168681a40212c5143d93075901b1581908c5657a08d7d1fc8202e492d9841d8091d40d8d0a663c152ccab5b0a21e42762e2d, 0x2b490170bb2ac681a50f64c1d6406c56064231515640622d8e2944c3e0c130e02804c7329df240005815f00493328008ee6600cea31c0087c4130c00509cf3040057e6600d322ec009855f9985c17000, 0x1d40d8d0ab2998f3e10d054b31f46f0188b2796c1e5661207319e2d0eca809cb82e49c8549077cad0304366c15002618ee6610c430015b8f40c030009855f0045f2b40005a431481b5fc5a0084b1449e, 0x328352e0b928a05598671b5e87407330dd802400880741cc00872391b46d0021d2fc6700264830270001690c521a1580085112d0f1908c5646906d7f16993075901b17a08d7d02e492d9841d87f20809, 0x9200d0021f8814104c0005a43148681a40212c5143c1b5fc5a64c1d6406c56064231595e8235f40b924b61d4ab6107604c7d1bd510188b2796c0507f2080903634434a663ca53e0155cd2909e060ecad, 0x54008821f4500d0021c8e4ee02c0090620324090001690d580085112d0f1908c148685641b5fc5a64c690757a640231b0066116c5f47602e492d8098949804c0d2084201405002491d4ab91a4703630, 0x3c0b01760272041054009021d5726298e39906205263d9855f5815b5094a87c030063b8713e8b13d0a4ee0f95e041960459465c1237d5823151564fe0d844535098593617c93095d26a9a6104f017602, 0x99aa670f02c05d809c81042700240876418e63d5726298d5b881499926157d6000c018ee3a8721f0f95e041960459465c1237d582315115d14640ee564fe0d93e8b0154352881a0c4d85f24c266a99c, 0x81a2d4322e0bce6708260026287a1f0055f5814956e648e61c9115c52a2c4f0ee578936cc2509a2186a2d5125d9702f399c20940098e209926157d6000c018ee3a8721f451906510d4a2068313617c93, 0x8b13c094266cc77211e90540098a639062050a1d9023d56c10659973f83e578260ee1b8594303a210980090262906208f6638e6648761c5095b5714a8acee0419665cdf048fe0f95e0da1a5161b06439, 0x211bb720bf114507e4350021c1742f0021e234270015b87820080009021d9061c8e6208f55c98a6356d4a87e1e524018e9600f95e041960459465c1237d5823151161140a41d640ee564fe0d8158ac27, 0x544410a57a075903b8fe0da2c0953c38435109f4160bf2100e78a210654386c19001498ec0157661875c87d045140bf7e4580023b0063a9955f580b01de047788f108008e9605261d8ec01576616cc77, 0x8f6639062056e6250a408721d756640f95e07410659973f8110d9ad7883b86d435151995e29825e020025002418821c8e55c98a6352a1e87d498f55b8764050a2b0f95e041960459465c1237d5823159, 0x565513b8366a0410a57a31914074fe8ac1943528830251dca8720450d4937e4190015c8f6639062056e6250a408721d756640f95e07410659973f8110d8bf6d83b86d435151995e29825e1200350015c, 0x22d845b01459c053140960d741c00b034a2054201f4276a0c36602f064251284e01400906204f42500241882408761c8e63d5726298d5b87d4a9923a8ee610055f5803e578106581165197048df5608c, 0x148681a40212c5143c5a64c1d6406c56064231595e823050053497d1f4062d58f6387b5cc9e6107f0944a1f83227c44024001bc0212c5143c1690c521a06906d7f169930759056064231515657a01865, 0x7a0150001690c521a0690084b1450f06d7f16993075901b1581908c5657a08c14014d25f4062d58f024822987e2cc7d6107b5cc0d6380b19539344260540b001496ec150021c874cf02c0006d7f05a43, 0x64009066256d5c98e1d8721f574018e960991498823d900160099665c125610f6508c5843e5641b5fc2964d5e0757a640230a9845b014018363f87b348b533d735f58f6ed144b8c01dde46cc7420491, 0x3f87724c847b6153252c5f420002419026256d5c98e3a5814987620990030055d054160099665c125610f6508c5843e5641b5fc2964d5e0757a64023610140d8fe6cc77290846eded2fcba1d20c78d21, 0xa984544140d8fe2e8743257d4b2052fdbb2c0c0791d82509d1058f7804c13dc5098009895b572638e80157d60992209061f878160099665c125610f6508c5843e5641b5fc2964d5e0757a640230a814, 0x8c2a6108b018fe5f58b4b0487a16d2fd13814270026256d5c98e3d902209061e875498ec018ea648721f9995d9854206d7f5b0912061a514160099665c125610f6508c5843e5642964d5e0757a64023, 0x5fc2964d5e0757a640230a9845b0143fa1a5161b534390556720c1920491080261c00a5f4274b0cd7a00a0026256d5c98e1f87a1d8824105802659970495843d94231610f95906d7f0a5935781d5e990, 0x5fd0f1485a190651a0065e99323069075596406c08c05348b55f58e63c09208a61f8b302c0a91a2d280020024188262572639921c5095b8f55d8ea1f87a1d900160099665c125610f6508c5843e5641b, 0x8f50e024008f55b0400600002014050015c014050023d98d5b988055843f5780f6519543cdd65d573708a568050015b98a638f4100f99665d5e0441237d94560db2315901400008140581b12c5190d58, 0x43c510455a2294f0516d055910582d5e592634b10641a5c56314c1b0023c9281a0015b068190015c0b0160015c078150023d220140023d370110023d56c0f03c005703f040005701102c0098d9502800, 0x5e01f6482006c510455a2294f05054311645ec7c1818b08c0056c2808000014101a40f0286443c1e644160b58d07800014101a41507d86078001900a02c6955c682241b02c0001402148101a40f02864, 0x5a049620c6155560640000805148101a40f0286443c15604165e01f6482006c510455a2294f0501a08d715cc9563c492d1645ec261f022080009062025c26000020141a148101a40f0286443c1560416, 0x5e9932d41d639901b0280023d56c08020008f48709c008f4db08c005701204800018091480b0782006422000050081b148101a40f0286443c510455a2294f051910582d60579648b1065725c45362c7c, 0x1b02b6382c00002044f912c510790f14864640681a5590ac27230085e9930a1720a457319550a8000080502c0f1a42361586070290015c0701c000020140612c5143c121906808d59231585404959c69, 0xad900716d0486408d59231585404909c1d61d672d56a011620bc2c6189e194f40edaa328a95d80d496060c8008723928c2f002618ec04010009021d3b42c0002a0b02a0000512c510490f149901a069, 0xe436000852cc751f8ab53435000050080612c510490f1906808d59231585404909c690a02b6401d0718759cb55a8045882c5b482926461d4ab184590c89a8b4b79203200002014681a40612c5143c28, 0x9162f4103039c3e0fdc11709b05c0e105761084405c008804d1100050a0d10800991ce1040056e3d0380e0014a6c03f0026484c3e000020b00612c5143c6408c681954d0d8f20e43600149710390015b, 0x880400f800906204b43200241238300015c9042108400008051a0690184b1450f0a02b6401c5b412190235648c56150124270758759cb55a8045882f0b09e194820c8350d8ab1d49989e29268613d14e, 0x110487e44a0021c2f848002615740114044001608e8011dc41000020184b1450f1906808d5909c1223158540045889e0d4362ac752644489e2910461412450d4008746b110008745e10000878ac0fc00]
private def sub_c_1_1 : List Nat := [0x5c210c0326a17c0f83f660400d64991875184ab1644a26a2d2de4805c00008051a0690184b1450f0a02b6401c5b412190235648c56150124270758759cb55a8045882f0b09e194f40edaa104ca721b6, 0x15b0cc330015c906200b82e0021e87ce2128001245463d73254350021c8e5070a00001402208061946812c511a41243c6408d5909c8c56150125672d0281682b6401c0756d605870b0b55a8045882f, 0x4587924752ac1b5688a53c140b9715ccc2134955598f138495902616c18660721404e00239248500021c8746e138009021d4744d0000212875148101a40f0286443c510442e0cceb13033001426f44c, 0xa1902816c5d1785d0023a574013005e001497c45d000530286443c510a10b4985b170005261216c009021d334580021c8751f14c0001402148101a40f064202c569118156041607d920286443c51, 0x3285c6d9eb1805078e0b19c6b83867002413ec6b0015d9940345467002202e86000160004032905c0000214c520406903c0a1910f144115688a0b85c1749a218b717e340f03c0015c0f03c002646b85f, 0x8e95d994bc1b400991b71ac0001402148101a43d03c0a1910f144110558714d810581f6484a924752ae4606c280b90b4986792dad63c504ee0819c00014520406903c0a1910f055810597806c280b841, 0x154533116455826160330f03d19c9a00cb79200300002014520406903c0a1910f0558105978924752ac1b144115688a0a02e8b45f3fc413285c2186b7bdeb1806d141e38380300c005740100d2100c00, 0x1144414dfb104009863b0044511400900e8170008f4d4140008ea3b998af1380056e400c4310000500a491d4ab9181b148101a40f0286443c510455a2294f050190541f6058705978080b15a44613854, 0x9024000050081e118101a40f0286443c15604165e0510458707c4a0b83d105641107167c410022087c66110001a40f0286443c510984117da942c45005ca104008ea3b004b000400104aa6d19e5cc60, 0x104181543c5585800c0001402148101a40f0286443c510455a0508a06c1e064202c569924752ac030c44a0b84c10c4e1405c104156042453c1f648160d44661d715ccc2134955598f1c8180600057239, 0x442e060240383106000509c00c4008f50a090008f4d7060000140206c520406903c0a1910f144115681407819080b15a4462294f07d9205581058355902661c4a0ba491d4ab0cc030c44c10c4e1405c, 0x2294f078190541f0818161d922c4165a403060240f05d16c585586363c555c63f48c030004d14d710f000008520784a0406903c0a1910f144110b83d534f10c424000021481e128101a40f0286443c51, 0x23d9010105c000140200c0b03c690702307852075870b16d024515648c56015208d9164392ac0e1d649038008f61e87cfd058005721c8e437054000140220817148101a40f1900a0a10f1441156814, 0x87e2cc030a40b0245103c235648c078521a41d64c1c6046c630955d80d61c2c5b415058820da49918751862d0ed250e60b1140105c1808024728280023a576662f424002615766613c200014282818, 0xc2902c091440f08d592301e1486907593071811b18c2557603416208ab108994949a0dc000140200c2902c091440f08d592301e1486907593071811b18c2557603416208282ac42265252682800005, 0x630955d8575540d61c2c054162087e2cc0e0a0480dc36926461d4618b54e0ec39114010f01805c96031ec8d1a50802462c0c002391a8240021e87cc8080000580906020091ca06000525a70f00001402, 0x84300c80e6a17c0f8b20fd985a840005f98104805c1800400529f3060008ea3b994ae05c001140172001002414a80e000020140302c0f1a41c5b40912c5143d811b1771e82307959231500a45207593, 0x1a41c0758164d871b18c25576150015881a11cb25a801000050080302c0912c5143c0f1a41c6046c5dc235648c0785207593630955d8c40a40d61c2c1696d54158054162082f0310d4a0375353b91a06, 0x1b01d64d0f190236196d5648c56027069765c8951598c0e849588030000200c0b0240f08c511a55907827230520a550005800ac085e9935c8c615d55004000140200c0b08c1e0245103d592315014827, 0x1906808d592300354003000020142212c5143c6408c1214868564271a41a0a81c0756d6058664c6c1697700c57150c4555625f0071898b00c005823a01c0700002014010884b14412148681a42a07181, 0xc4b144121486843c6408d59231501a42a0718615d550800d075872c89e108161780d001427b81600015268150000e2dc150000c9140e000010940c000071f808000011fc07000020884b1441243c52, 0x125620040000c05008080040c0544b14412148681a50f190235648c5402a0701d61d582c96a0116d09c65151620bc0d536470ee2e29c1603000529b2058000204b1450f190ab034751e2490340001402, 0xc095e40c000010240900006008032c4030000507806000041480500001018040000500c020044b1441243c521906808c6956427231585402a0701d5b5816199361c6c2c96a0100c5d972254566303a, 0x40695a06c00004020441a000180354f034000601906889060000240a068000101b064000246406000058050481f05c000180402c19058000240b02c00030050482d0540003469048000141003400, 0xc09004005703402400008b7148101a40f0286443c510455a2282e098a100c03002646ac030000b00c01590010001b004140040000c020184600c0000c095a4030001505c0c0580d0601b0680b0d40b, 0x41a00831004000180212802000050b8050000304808024030015b0e0090000300806020f101c0000e4900c0000c7500c00004ab00c000100601c080054d924750ce2504d4c8e00100004004190140e, 0x1c0301005]
private def sub_ch_1 : List Nat := sub_c_1_0 ++ sub_c_1_1
private def subTree_s : CTree := (.node 155 (.leaf 11 11 2047 63 4871 87 sub_pt_0 sub_ch_0) (.leaf 10 10 1023 63 474 97 sub_pt_1 sub_ch_1))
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
