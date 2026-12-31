import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 129696) = true := by decide
private def ptags_0 : List Nat := [0x7a04b0007904b0006704b0004f04b, 0x7a34b0006e34b0007934b0006b34b, 0x1c00f18b00063063000470630000f063, 0x5d6710005d4710005147101400f48b, 0x5da7100051a7100051871000418710, 0x564710005e071000520710005dc710, 0x5a671000526710005e4710005a4710, 0x5d881000518810005d481000568710, 0x520810005dc8100051c8100051a810, 0x5a481000564810005e2810005e0810, 0x568810005a681000526810005e4810, 0x5dc910004da910004d8910005d4910, 0x5a491000564910005e2910005e0910, 0x568910005a691000526910005e4910, 0x526a10005dea10005d6a1000516a10, 0x5dac100051ac1000526b1000520b10, 0x5e0e1000520e1000526d1000526c10, 0x5ab2100052701000526f1000526e10, 0x4d461800454618005ab410005a9310, 0x45a618004586180055661800456618, 0x55c618004dc6180045c6180055a618, 0x564618005e2618004606180045e618, 0x5a661800526618005e4618005a4618, 0x454818005aa618005a861800568618, 0x45a818004588180045681800494818, 0x520818004608180051c8180045c818, 0x5e4818005a481800564818005e2818, 0x5a881800568818005a681800526818, 0x4d49180049491800454918005aa818, 0x45a918004d89180045891800456918, 0x564918005e2918004609180045c918, 0x5a691800526918005e4918005a4918, 0x456a18005aa918005a891800568918, 0x526a1800564a18004d6a1800496a18, 0x526b1800564b1800560b1800568a18, 0x564c18004a0c180045ac1800568b18, 0x526d1800564d1800568c1800526c18, 0x520e18004a0e1800460e1800568d18, 0x568e1800526e1800564e1800560e18, 0x569018005270180056501800526f18, 0x454520005ab418005a9318005ab218, 0x458520005965200045652000594520, 0x5a0520004605200045c5200045a520, 0x5e4520005a452000564520005e2520, 0x5a852000568520005a652000526520, 0x49a7200049672000494720005aa520, 0x5a472000564720005e27200049c720, 0x454920005aa720005a6720005e4720, 0x49692000456920004d492000494920, 0x49c9200045a92000458920004d6920, 0x5a492000564920005e292000460920, 0x5aa920005a892000568920005e4920, 0x5a6a20005a4a20005e2a2000496a20, 0x5e2d20005a6c20005a4c200045ac20, 0x4a0e2000460e20005a6d20005a4d20, 0x5a5020005a6e20005a4e20005a0e20, 0x5ab420005a9320005ab220005a7020, 0x558628004586280055462800454628, 0x5e2628004606280055c6280045a628, 0x526628005e4628005a462800564628, 0x454828005aa62800568628005a6628, 0x45a828004588280059682800594828, 0x5a0828004608280059c8280059a828, 0x5e4828005a482800564828005e2828, 0x5a882800568828005a682800526828, 0x45ac28005aab2800456a28005aa828, 0x5aac28005a0c2800460c280059ac28, 0x5aae2800560e2800460e28005aad28, 0x5ab428005a9328005ab228005ab028, 0x558730005d6730005d473000554730, 0x560730005dc730005da7300055a730, 0x526730005e473000564730005e2730, 0x5d6a30005aa73000568730005a6730, 0x460c300045ac30005e2b30005e2a30, 0x5dee30005e2d30004ded30005e2c30, 0x5e2f30005e2e3000560e3000460e30, 0x5ab430005a9330005ab230005e3030, 0x564a38005d6a3800556a3800516a38, 0x564b38005e0b3800568a38005e4a38, 0x55ac380051ac3800568b38005e4b38, 0x5e4c3800564c3800560c3800520c38, 0x568d38005e4d3800564d3800568c38, 0x5e0e3800560e3800520e38004a0e38, 0x568f3800568e38005e4e3800564e38, 0x5a9338005ab23800569038005e5038, 0x5d6a4000596a4000516a40005ab438, 0x5a8a40005e4a40005a4a40005e2a40, 0x45ac40005e4b40005e2b40005a0b40, 0x5a8c40005a4c40005e2c4000460c40, 0x5dee40005a8d40005e2d400051ed40, 0x5e4e40005a4e40005e2e40005a0e40, 0x5a9340005a9040005e3040005a8e40, 0x5e4a48005e2a48005d6a48005ab440, 0x4dac480045ac48005e4b48005e2b48, 0x49ed48005e4c48005e2c4800460c48, 0x5e2e4800460e48005e4d48005e2d48, 0x5ab248005e5048005e3048005e4e48, 0x564b50005e2b50005ab448005a9348, 0x5a6b5000526b50005e4b50005a4b50, 0x5e2f50005aab50005a8b5000568b50, 0x526f50005e4f50005a4f5000564f50, 0x5ab250005a8f5000568f50005a6f50, 0x565058005e3058005ab450005a9350, 0x5a705800527058005e5058005a5058, 0x5ab258005ab058005a905800569058, 0x564d60005e2d60005ab458005a9358, 0x5a6d6000526d60005e4d60005a4d60, 0x5e3060005aad60005a8d6000568d60, 0x527060005e5060005a506000565060, 0x5ab260005ab060005a906000569060, 0x564f68005e2f68005ab460005a9360, 0x568f6800526f68005e4f68005a4f68, 0x5a9368005ab268005aaf68005a8f68, 0x526f70005e4f70005e2f70005ab468, 0x5e3070005aaf70005a8f70005a6f70, 0x527070005e5070005a507000565070, 0x5ab070005a907000569070005a7070, 0x5ab278005ab470005a9370005ab270, 0x5a9380005ab280005ab478005a9378, 0x99062010910620108906201005ab480, 0xb9062010b1062010a9062010a106201, 0xa146201099462010914620108946201, 0x94462010b9462010b1462010a946201, 0xb4462010ac462010a44620109c46201, 0x998820109188201089882010bd86201, 0xb9882010b1882010a9882010a188201, 0x944a2010bd882010bd482010bd08201, 0xbcca2010b44a2010ac4a2010a44a201, 0x944c2010bd8a2010bd4a2010bd0a201, 0xbd0c2010b44c2010ac4c2010a44c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbcc83010acc83010bd662010ace2201, 0x89ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbd0a3010bcca3010a48a3010b9ca301, 0xa48e3010b44e3010bd8a3010bd4a301, 0xa4a230109ca23010bd8e3010bcce301, 0x9a0c4010920c4010bd663010ace2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd4c4010bd0c4010a48c40109c8c401, 0xbd104010a49040109c904010bd8c401, 0x924e5010bd664010bd904010bd50401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd4e5010bd0e5010bcce5010a48e501, 0xbcd25010a49250109c925010bd8e501, 0x9ca25010bd925010bd525010bd12501, 0x92506010bd665010ace25010a4a2501, 0xb2506010aa506010a25060109a50601, 0xbcd06010a49060109c906010ba50601, 0x9c926010bd906010bd506010bd10601, 0xbd126010bcd26010acd26010a492601, 0xa4a260109ca26010bd926010bd52601, 0xa2507010925070108a507010bd66601, 0xacd07010ba507010b2507010aa50701, 0xbd907010bd507010bd107010bcd0701, 0xbcd27010acd27010a49270109c92701, 0x9ca27010bd927010bd527010bd12701, 0x94528010bd667010ace27010a4a2701, 0xacd28010a49280109c928010b452801, 0xbd928010bd528010bd128010bcd2801, 0x9ca29010bd668010a4a280109ca2801, 0x62883110bd669010ace29010a4a2901, 0x834831106ac83110728831106a88311, 0xb3143110834a3110828a31106a8a311, 0xb3163110b4143110b3943110b354311, 0xb3983110b3d63110b3963110b356311, 0xb41e3110b41a3110b39a3110b3d8311, 0xab54411083544110ab144110728c411, 0xab9a4110ab984110ab964110ac14411, 0x73146110941a511073545110ac1a411, 0x9414611093946110b35461109354611, 0x939a611093d66110b35661109356611, 0xbb164190bb54419073544190941a611, 0xbc1a4190bb9a4190bb984190bb56419, 0x828e5190728e51906a8e5190628e519, 0x734e5190730e519072ce51906ace519, 0xbb165190bb545190835451907314519, 0xbc1a5190bb9a5190bb985190bb56519, 0xb3947190b3547190b31471907314719, 0xb3967190b3567190b3167190b414719, 0x6a906210b41a7190b39a7190b398719, 0x735062106ad0621062d062107290621, 0xa354621073546210a31462108350621, 0xab14821073148210a39a6210a398621, 0xab948210ab548210835482107354821, 0xab9a8210ab568210ab168210ac14821, 0x829272907292729062927290ac1a821, 0x735272907312729072d272906ad2729, 0x8354929073549290a31492907354729, 0x73169290a4149290a3949290a354929, 0x62928310a39a9290a39892907356929, 0x62d2831082928310729283106a92831, 0x735283107312831072d283106ad2831, 0x9414831093548310735483108352831, 0xa31493107314931093d683107356831, 0xb3949310b3549310a3549310b314931, 0xa39a9310a398931073569310a414931, 0x729283906a92839062928390b39a931, 0x7312839072d283906ad283908292839, 0x735483909b14839083d283907352839, 0x731493909c1a83909b9a83909b56839, 0xb3949390b354939073549390b314939, 0xb3969390b3569390b3169390b414939, 0x73549410ab14941073149410b39a939, 0x73169410ac149410ab949410ab54941, 0xac1a9410ab9a9410ab9694107356941, 0x521020004a102000421020003a102, 0x439020006a102000621020005a102, 0x54102000639020005b90200053902, 0x6d9020006d1020006c9020005c902, 0x4a182000421820003a1820006e102, 0x6a182000621820005a18200052182, 0x531820004b182000431820003b182, 0x439820006b182000631820005b182, 0x4c182000639820005b98200053982, 0x6d1820006c9820005c98200054182, 0x4ba0200043a020006e1820006d982, 0x4c20200063a020005ba0200053a02, 0x6e2020006da020006d20200054202, 0x4c30200063b020005bb0200053b02, 0x6db020006d3020005cb0200054302, 0x5cb82000543820004c3820006e302, 0x5210a0004a10a0004210a0006dc82, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x4c10a0006390a0004390a0006a90a, 0x6d90a0006d10a0006c90a0005410a, 0x5218a0004a18a0004218a0006e10a, 0x4c18a0006a18a0006218a0005a18a, 0x6d18a0006c98a0005c98a0005418a, 0x53a0a00043a0a0006e18a0006d98a, 0x5420a0004c20a00063a0a0005ba0a, 0x6da0a0006d20a0006ca0a0005ca0a, 0x4c28a00063a8a00043a8a0006e20a, 0x6e28a0006da8a0005ca8a0005428a, 0x6dc8a0005cb8a0005438a0004c38a, 0x6d2120006ca120005ca1200054212, 0x6d292000542920006e2120006da12, 0x5cb92000543920004c3920006e292, 0x5ca1a0005421a0004c21a0006dc92, 0x6e21a0006da1a0006d21a0006ca1a, 0x6d31a0006cb1a0005431a0004c31a, 0x5cb9a0005439a0006e31a0006db1a, 0x5cba2000543a20004c3a20006dc9a, 0x63b2a0005bb2a00053b2a0006dca2, 0x6e32a0006db2a0005432a0004c32a, 0x6dcaa0005cbaa000543aa0004c3aa, 0x6dcb20005cbb2000543b20004c3b2, 0x34000000240000000c00000004, 0x7400000064000000540000003c, 0x12400000114000000940000008c, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x1d4000001cc000001c4000001b4, 0x55400000204000001f4000001dc, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x994000005fc000005ec000005e4, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xab400000a6c00000a5c00000a54, 0xaec00000adc00000ac400000abc, 0xdec00000de400000dd400000bb4, 0xe3c00000e2400000e0c00000df4, 0xffc00000ff400000e6400000e5c, 0x10240000101c0000101400001004, 0x105c00001054000010440000102c, 0x107c000010740000106c00001064, 0x111c000011140000110400001084, 0x122c000012240000121c00001214, 0x126c000012640000124c00001234, 0x129c0000128c0000127c00001274, 0x12d4000012c4000012b4]
private def c_0_0 : List Nat := [0x416830249ff40e3b9020007d67bd129ee418288241f088c001f5c453df118f8444091114003eb88a7bd128a24487b8252070b81652fc46000fae229f014628512445000fae2204841a818249ee40a1762280041683024c44, 0x47840058227160001fe1fc80a7f0003fc408921249fc2267fc241fe40c8347904940a810003fc40911d2fa6026681c241fe40c834790493fa810002047f911d038483fc81876c47000811fe1321dc818ff84888e001fe204, 0x4208851d8be442001fe04841a124febfd7fcffe0020480300a01c043f87f8894061da3c8fa8b31607e902a0749889c1a407476065240000500a51b20700038c7223740a001fe3fd7fcffe0020480300a01c043f82e865267, 0x1a08ac7f0001fc958148fe000ff1febe17fcffe0020480300a01c043f83bc8e8574323bc003fc090834249fd3fcf85241f6166785febfe7ff0010240180500e021fc15c448582273f23f814a0750693d2b2340da3408e857, 0x409006014038087f05791249444cfe9fe466814678ba1948e53d81d3089c9048007f8ff5f0bfe7ff0010240180500e021fc0907f9069120927f5241f615c2ccf09f54423bd30a091fc3c02d9334668548181c49e8611d870, 0x80081200c02807010fe0ef1dc7dd051fd0523fd2b9fd000ff1febfe7ff0010240180500e021fc224928590af2267f4ff2322049410482a0587d0f006d42c0753283307034131a370343293ba5c2407f4003fc7faff9ffc00, 0x49889c19c07474060680007c27f4583fc1fc7fdfebfe7ff0010240180500e021fc224928899fe15e2c902a2745a8dd170271fe3c5282091a08e89121647216cc2a1050e1ec1380045493c68209000ff07f1ff7faf85ff3ff, 0x48c9683d85f43a2c0003fc04e82d060493feff5f0bfe7ff0010240180500e021fc224928899fe4729140e87b42e870518d0000ff1febe17fcffe0020480300a01c043f90187f1ff2247f8fe8b004e7ec680ff0528d813800, 0x7fcffe0020480300a01c043f809d05a0c0927fc890ff1603bc772573ee940800af3be1b10e8580d4824580007f809d05a0c0927fdfebe17fcffe0020480300a01c043f83fc8924a3fc7cc580af3ee78d1b0f12003401c036, 0x2267f8681f73c63c45185f42c9840e81b23a9dc68000160ff1febe17fcffe0020480300a01c043f809d05a0c0927fc8924a3fc2bc591df44e8c82c0ef1dc40867a501a00010482c466814678ca4f6974c20cf000ff1febe1, 0x409006014038087f013a0b418124ff9123fc928898b01a085c0ea164720e01b2871943f83d827000898511e315e2c9028ef1fc00108a33464840368ef000ff013a0b418124ffbfd7c2ff9ffc00409006014038087f08924a, 0x4bc0e02e25c4c24d0ff0004789192391d4ba978799fd000898fd8a23f80010ea194382e9092111667ec000ff7e02c2041de7d8fb5f7bee3e4000584087c87ca228d01fe001f1be21a000013a14160001f0bfc7faff9ffc00, 0x4e09700680d000facef1f24782ea2291d3f08b0f7a250947c0511fc4481b0ff07d3fe811059fe001115f59e53bcfb1f6bee7defc08e81a45898c14a040002003ea874f46181527b3fe001f59ef0947c0f9445478475129fd, 0x4b80cc004463fcfacf29de15b1147622c1fa894f784a3e0289121f8052a054106e0580352f2660b21712626106648d3280d000facef1e588c7f856c451d88b0fc02944a7bc251f0144890f90800faa1d2da0449898cc3271, 0x82103607c0e3fe001f0be27c609df20ec23a15d0c9fe00009df0be27c6f91f2be67cf0620cc144c505e0b033001115f59e53bc894f7c460947f8f80ec15a2891622401a82c199f74bc814ffa110d80340005c4c296c9a036, 0x20c40287442000ffbe17c4f8c13be48110260a20c8150560b40b42905e0641881a1a47ec0e3d68660781a8210450a80045894465214000f85f13e304ef90760573fc7ad0cc088130510640a82b0580d40b82f04606418, 0x2e05c541955000550aaa772a8001f082715a1a4f5a1904c2ea0a415194614c280044e871228a3102879232874ba61479a5e30a00113a1e22645125a2700089d0d91348e20d232874ba6147925c44e00110a5e0b817d30a27, 0x8369050641d2a90793541f2ab0812bc218440d504134266984b880004ef85f13e37c8f95f32157ce7fc568fd4584880010247e44c8a24b204000aa26c2aa9549110549640934a54240408001544d85552aa564d648891000, 0x6609df08ad30a8520d41b8382e881171482098aa0323d48fd3506f14240d102402a6408001544d45552ba564d648c1900009412506a0e8110660d03204c7f928826000488ff0277c2f89f1be47caf99f3a2c4a28505d41a, 0x1768b1f50fd7cefa1f4955000f85f13e304ef90891e9070a194387b1948747f0ec2008b07f00006609c8122c1fa1a4aa9020005550f21340a8bd0885d4c216d0da10164554000a343884502a310be9842e21b4202c4aa800, 0x1fc8f4c2a860707a4f10b519c7dcf18f10bc9351482a0bc0007f3e17c4f8c13be42aa6142b87b50e96cc30f14bc6140022614478c5a9e24240e06528730a00013be17c4f8df23e57cc85cf48180707994387b194875090ec, 0x3ee78e0685981c7ce07c12820178003e17c4f8c13be40bc06d0420e4ec074f10b53ee78c788f3144985130570bc001043e13fc8390700041c7dc788f34c2838000b51647891b81d1749dd0700042e7a40ea0800044d1c836, 0x82af89f18277c905a0bc1881302a05c0c81b03a07c108220610b91282504d0d0f11e67d1308b20ae78d130a241c00089be17c4f8c13be40bc8580da0841c4493a2768110260a21a03b02a0ac1682678a05c1716a2ee06418, 0x16a2c8f123715a2e90ca3f0d20752ba6b20a8380005e226f85f13e304ef920440982882d06c0a82b05a05c1781906206c0e81f04208c1203085c89413434838fb8b516483d1b8ad1949143f98530a00089c08416835f0c14, 0x7c2f89f1be47caf982f1857ce7f9072173d28210b2390701c0fb8b23c01fc7f2862aa8f42f0001e27d1308b226848cf18a2104899330690e09543800030a7f9070f11e69850700030a7f813be17c4f8df23e57ccf9c899f7, 0x7c22b45d23e49606c8a23f1fc00013be17c4f8df23e57ccf9c1305e3ce1c1162514282b60d41b40082e0e83583d08a0fc21840208000277c2f89f1be47caf99f38260bc1a47ea194962e88a2124382d4511e30e000089827, 0x49689a044142290550e0a23c62d5090ca4889143f85e0000982f0277c21c20441482b0590a4178301a47ea264964510e0a23c62d5090ca4889143f8700000982f0277c2f89f1be47caf99f38821fc8b03487044c1c000027, 0x43c2e8512123c27a05987000009df0be27c6f91f2be60bc7fd0abe72441c034a5142906a0da0c83b07a0fc208430881aa012264512585e0008990ea192282e90e2121442d509870000f85f13e304ef901305e0e03b02b9fe, 0x7fd0a9020641c00005e04ef85f13e37c8f95f33e73fc1c0131ea1047f034a2c174904aa23f4d40c88182c3d20c8001fe04ef85f13e37c8f95f33e715a3f51608200009df0be27c6f91f2be67ce178911710d28990ea19, 0x500488001037d6778f2bec7db11456bee478fbc5d3f0206001f0827066f883810215af8c131fe478f920440982815e054153e302e0640d81d03e080821fc2f48f9f32060000d4111fc0013a882104002044114e882c0d882, 0x4ea9d00d8ef000285f59e588a7c22204841a124f706a49898c2c1220340651e2731d80dd30a5d4e020538a5c240480001e43f0168910007d6284f8444090834249ee0d40a0912054268d83606a0000a0fa9f90ba81c14a09, 0x2aa5c4900002e2871228a310284d3fa050de8d0b88002e244c8a24b2e20010f0a32028450da101625c40024710091143a7d30c4053f101000864f5a054223bc5924b43645122a440fe554002058108dc710ef05282cf991f, 0x4c7f9f21ea3c615c761552e20d0000a12064803e3eb3bc795f63ed88a7c0353ee8880d1f78487e0834249ee3fa3b12ea2c4bc1602e8fd4a6a04379704ca99891834000284903e104ef88381027c6098ff3e43d478c2b8ec, 0x4e806c9000004ef860ac1682f061f13e37c815c34a14206000350320d4000811fe0d40000683444888c3510301a0008185d0b6984818004b82043fa87206000f94457d67947611d4781a8000a12060d1f08277c41c0813e3, 0x30a000584088280cc8185e202898f50fd3d68650e21d48e068b808017a911439f330c47d2e25b1e0614002124222ccb80000bc0c90a8263d50220a10344c28a0abe17c4f8c13be44283b10ea1c2023290921116640400275, 0x10482cc29021d87ad0c81a2e2002044143e440c7f8b0092480c29020683b0f5a192e20685e9df2e2000aa9712e2000aaa1e48e28d10a1c42286d080b12aa000aa9e314687089914496554004088287c88185e30a898f50a2, 0xfcdfabf73ce001f59ee448284f8444090125069e10005c4c29e0000f84ef185000fae0406a2e20000686a811050b8c1501a002044091603fcf93e106702a05c0c81b03a07c102e21c0b8800811050f91031fe2c0b8826, 0x40a1609121340e0d42d263458985188194303b878a4206e99815a811fa92c8a10548693c408580008150987e4980a0362363fa00006c453e4facf29de7d8fb5f73ef7e2fc8f38ca4287e0149e87e8fd8fa000502a08369e8, 0x888121068493f20d01aa040560a014a6c056000508587d67c22204841a124fc83406a811112183dc7d42e9f63ca9302d22c4c24cd188e216a8cc37a094cc0ad40a321fa2c92582b000fac509f0888121068493dc7941a1fd, 0xb01f81ba784f20a05a80001a408f93eb3ca778519f08887d1fc02b15a2e8652190b01f83fa8516a001422860f816000034142facf8058888121068493dc7d4fc85d06a7d90202b0380653ba6317e81c158000b0285f59f0, 0x4587e10882906a489260593da00102a31244000068270661c01305e2023f5018690520d50ca630343c40022644a0cc808691dc000069027d6778f2bec7db114f93ee7defc5f91e11462d4f82233db110158ad1743290cbf3, 0x7e8fd9fcbfa3e88cc162650703b52806e4642f91d91222890c0c0004989ec162091e43b5218ed000389fda301da7d00024c502a083702c4a0825328f21da619219ee0000345a8f11dcfacf78483e0289121f23ca778fe0ad, 0x1a2d4788ee7d67bc241f0144890f687e88a7c8f29de7d8fb5f73ef7e2fc80c0ca7e69e00c00001a2d478beb3de3b8241f0144890f687e4c6061260594140693ba173ef114f91e53bcfb1f6bee7defc5f94462448bcf73f3, 0x3f82008026647090ca997042e4480001816a405f59de88c82d0a28450a0d878800834a1142a0b4180d87680001a2d4770f17d6778f2bec7db114f91ef7dc121f79f07e2289f92243da1f80c06b0d8851f9a844f22000c000, 0x302d6221123e07a82f1120000345a8f10303b505a0c888448c28ca0d83b85121140a488f685c4b0448002130b21ad159ed0006141b1122240000686c1dc328890270661787e9ea43a288b821c224000360ee3e47c05106b, 0x4d03c4001713c00340c0ed1943c6220b51dc09c1985e0f63f4f521d1445c10e07b000780b880d0303b4650f116a7b0f31df04e0cc3d8fd42487457112000780b880d0303b4650f116a448f61e63be1ec8021243a2b880000, 0x42e1ec0000d2e27805a8ee0311103d9f0144400f78f142c3b465112498164911f74c683105a301c48cc6782c054941190be2088ec678002a62f9340be0005c50620b03607478a7b0700d9378f10005c50601d41606c1602a, 0x4168580d81d4ec9dc350ba3d84890887e1e2000b88cf030831058b51dc1713093426494d2902a1da000b88188882d4f81ea0bc33c0000d3c05c40c44416a3b8768ca200931319120f67bcf80a20b2489178f142c33c7911e, 0xf62d50ba652286111d9000000343d81816a3b91790042e3c9182611c416cefa110fc3c80000d45e1ec0c0b51dc54c801df3e61f88f2114c216c8000001a5c43d81816a3307123b4241783f1ec200000f017101a1ec0c20c, 0x19e2883d81841882c7886e2401a8f29ec0fc7f0569224221b80017101a062221f70f62d4770be40a38c5a0cd4647a8ef86e0fa940370002e20340c4443ee1ed0620b1e4334f9a330580a9190be20047904a504764105f000, 0xd44060e0fd0d306d0ea1c2e0328348002e2780068b51dc33c511ef3d209c1986a2030707e869836870b80ca168000b89e001a2d4770cf144062220ed3ee1b8f79e20661a8808e48381a508c1b1941b80017101a7805a8ee, 0x7093c919f74a02fc40235508328250002e2034f00b51dc06105a0c0f633c5106e1681a4f29f23d81f83e86b3f8941330ad0b8165092613e64d0918cb42e994b802c42c9380d8364de060001713c00345a8ee19e28813833, 0x2ec572764968e80d91316220c672644760a890a280d200127a2a19c32c5d8ae4b29d9259330362c51426405416400171030780069e588a7c8f0a253df119120ec23a128fd9f00b41f92606c0d69b0aa26a0589aca9a6e, 0x8367ad0c8ca8168460620581a78e0740f8202087f11f0b21280005944c8745121c2e01640002c1468442c8004327cc5ec08416814f19f714228c2f9e643816434a373ec2c41621b0b80e13201b03a9d8160000700d92d038, 0x15c000b89ef106000f03ef0fa000b8c440f6000f03ee0dc000b8bed0d8000b8bec0d6000b89f00d2000b89e50be0002e05f1dc1700004a14417c0004a1461700000d2e27800c04a04e0cc380261a01a9f24098383b02bc0a, 0x41b114f29de7d8fb5f73ef7e0fc5f90ca1742b5f9a190b01f81ba4c4f20a01b8000301682d0002e28345f0000304745a8000303b05a0000b817c359f20d81a43707b0fa121f88837e4fcdfa3f615cfe0158b1000034f00ca, 0x4461205f04916a2d11f8584300700c85a06a808fd1f91660640000d06a0d40026d4dc1682d0000941fc2d00022645125858000128f40370001703487b09020c2fc451687c85aa190561681b82b0000341b837000fae22048, 0x6a0000c833056000140297c80a00001904e0a4000190380a0001e01a00700005c0bf114f90691622d05a87b0902f82482b4460dc140192a8905360580528040c8000b9114f905f0d61b03707d7e2fc83487b056fe0f38ae, 0x3015c3e8000d61b83d86b0007820807b0001b80cc150dc000360370dc0000c86a0d80003582b05103c358000500ac0c8690d60001386a06a0dc2d40a82b0342fc0c0d2000f040b0be000b8c0e0b4000b8c1406e000b8c09, 0x3c63340001916a098658001662f8f98bf0001ac418ba17c0000c11f174000358b50d8208358000321c05a8000d620c588fe1660001401915a2c4000270fa2d0f58ad0001f83fa19106000140291681fc000280321f43f000, 0x20a90d330cc0700012124306c44c00171416448000ed032178820001e42ccf31000002fc668ed15e3c8000ee0fc1fd0d8f1000390768cd1643b8000cb0b87a87680019e38d1b8e40001b8570e30002fc668e219e0006585c, 0xf63f8890821747cc130ae0b278cf50af1c48dc5924b22844c991336ee4d00000d2e84cc0000d2e64c80017183648c0036c6d475891000094030908000941bc900000941b48f0000940e0828002283885785d0b68a8fb038, 0x16486c5e1124964151492015e7988a1130f899466154308ddcc293864a7780000d2f4614003433706e9dd9840010ca1a95334e55000423726d40c39530001c01381c7c81f45a1eb4321aa0e1230660d60505f8190342d40f, 0xbc4151491e2401f13e121472994dd1453bcdfcefb7727021cf09de000170dd09228ab28f08000942484900084661cef8000b81c0131ea0bc78c3503782a2b902827038f905a07d4320cc34c0f0f62085d0ad1fc7cc71237, 0x3ce114f43a5524a581d1e90001284d9e800075ceb3d13ce0002508d3ca001beb3d31a7880005c2681c0131ea04e071f20b43c61a81bc1515c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc, 0x34c795bb93810e488f4b4d3daf0cf734334ed6de61c43e4000dc9ae778d6cd39ee000128f61ed000520e28955967b00005c04e071f20b40fa1c0131e33d41a81bc1515c8641986981e1ec410ba15a3f8f98e246e2c90d912, 0x3c68d83887100028c37a13468814fa0000b8ed4aa3d16facf4380263d409c0e3e416878c3503782a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c2428e5329e2, 0x7c2f89f1be40ae7f8380261d88660441482a0ce04c0a81703206c0e81f040411eb1fc47cf98bd4167d0aa92b2fa598fb1f70000cdf0be27c609df215e24cc04fb0000e2a0d1a82a1768d13b265036339321f40007d108a05, 0x4320cc34c0f0f62085d0ad1fc7cc7123716492c8a0af3cc44889a1b40a2f02f1054524789007c4f84851ca6576a7c8aa3a36ee4e0439883daeb9e19f86b6f30e21f2000034fb9f8000408ff408829054ba9f73ee00081027, 0x1742b47f1f31c48dc5924b2282bcf311222686d028bc0bc4151491e2401f13e121472994d31e527cb38ef000678d349134e67a6b4910007a24899e1de6fa7c8910000b8d359e07004c7a81381c7c82d0f186a06f0545707d, 0x720f08ef3a43bede0fc98b3f4ebdad9f83f2001c8b7d7426bd9f384384725d51fa000170380263d4178d31f27227e1adbcb3867e4001a534cebcf90000b81c0131ea04e071f20b43c61a81bc1515c1f50c8330d303c3d882, 0x34ed6de59c33f6000250883f40002e36b67ad389107004c7a81381c7c82d0f186a06f0545707d4320cc34c0f0f62085d0ad1fc7cc7123716492c8a0af3cc44889a1b40a2f02f1054524789007c4f84851ca65374248a29ad, 0x22844c3e26523c9f090a3903a7d0e71db1c060ca8b192dc095efaa53a22e1b438e314675cd204000034c198300003416a030001284a202000710e2bcd40200025089400000f00c73fa0000697d3f80002509512a000aa3c2, 0x412000069823040000c13126200103bdf7bc771040003b6775ef2070001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e6, 0x4c2d0f5a1983848c1ac0a0bf0320685a81e1ec7f1121042b85d1f30b27a82f1f42dc80c0f182262bfd04b763c63891b8b2436d90e639378679d0503a336755d039f3e48314aa0e0001284620c000e4da818a4140000c125, 0xd41c0130b43d68660e12306b0282fc0c81a16a0787b1fc448410ae1747cc2c9ea0bc7d0b720303c60898aff41278c7123716486d079cc7268281d19b7407c9d6a0c52a840003ce79ed9ceb20f00009c0e3e40661f435070, 0x690220a4151940ce04c0a81703206c0e81f0407f20b10447cf99f41de2c92591440a8445e21b0708a41506f4f80d91ca653d8f34211c4128a45b101e05ac60f600001a6050a0003aa268a6acc424001b1027038f901987d, 0x452480579e622844c3e26523c9f090a393daf350104252280cfa01e596d59a78cc4cc93d022082625b8c12ff6328247337641c759082127865310a1ec5d63e8a60001421c0131ea04e409f0be27c6f90761e30ae7f8f8a19, 0x308590b00086ad289796a300024af1262eac090b00086b09613809850024002016c409c0e3e40fa2d0f586a83848c5707004c0cc1ac0a0bf0320685a81e1ec412191fc2e82c9e33d47cc7123716486c5e05e40a44925905, 0x3d68647f0ba0b27a82f2003c67cc7123716492c8a0af3cc44889a1b0f88145e1054524808f27c2428e53293a49e3ccfa2013dad3dab36279a10901291078531e49d4222f0dc89a37348581d29509c229572c81d22280000d, 0xf62083e9eb4323f85d0593d4178f99e31782bcf32051c48dc5921b22492c82a292404508987c4ca849e13d12987a1662b717285c003c23ce5300007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d, 0x1688645d1eb1fc7cc130ae0b278c5e1123d42bc7123716492c8a113198998a7214630bac7d21a0001aa0e12315c09c0e3e40fa4c8602b3180000f00c0180000380260d5070918ae04e071f20b40660d60505f8190342d40f, 0x3e908e1943530e56499209730c610d18d2da3e8833917606950639a1fe4351030d5f65dc7f800722df4d7a20000060580ff0002c07f8ec25213c73ac41600003507083848c1381c7c80cc1ac0a0bf0320685a81e1ec4107d, 0x148000a607004e071f207d1687ad0c86a83848c1983581417e0640d0b503c3d8fe2242085d1f304c2b82c9e33d42bc7123716492c8a1134285382f20017879902a1b20a8a49007c4ca4793e1214724e8cd21249e3cc66266, 0x7fa0441482a09df0be27c6f901992f2d46018122400006097a2300075ceb3d0442000cd08a0e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f505e4003fc522b3434000f00a4, 0x4362f082a292404793e133184dd91400001a5d9138002e20343541c8365d512a250005c4f000d03009c683e40ae1a8380261d87ad0cc1c8360ce04c0a81703206c0e81f0407f20b1043288f9f30b27a82f1f42bc49912225, 0x4729949d0cc4cc7d0c6b907305b510a2344aeb89e2276365618c2d54508ac00027038f903e8b43d68643541c2460cc1ac0a0bf0320685a81e1ec7f0701042e8f982615c164f19ea15e7982f1121c48dc5924b22844c3e205, 0x2261f1329c312651965a2c0006684514c0e009c0e3e40fa2d0f5a190d50709183306b0282fc0c81a16a0787b1fc448410ba3e6098570593c67a8578e246e2c925914226850a70de3cc86c2f07c40a2f082a292404793e121, 0x4362f089105452480579e622844c3e24f1e69946632461a461168000e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f505e3c6814f98e246e2c90d8bc22492c82a292402bcf3114, 0x1bc7f43c1fc6fae451022c21ad0cbba2d2668a1a92b239c73c4bb6f590ae055897000780558ab00009c0e3e41681c01306a83848c5703306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9e33d47cc7123716492c2f205, 0x424635c8a04000f2116a2e000770eebe045a00038027038f903e8b43d68643541c2460cc1ac0a0bf0320685a81e1ec7f1121042e8f982615c164f19ea15e3891b8b249645089a1429c1785e1e640a86c82a292401f132a12, 0xfa2d0f586a83848c5707004c0cc1ac0a0bf0320685a81e1ec412191fc2e82c9ea0bc80148a032247ccfa01e3c62f07123716492c8a0af3cc44d0d87c40a4151492023c9f090a394ca4e96588a45c8110420e398759e7b90, 0x4ca4e80320445e885c83cf31a849c88060005c4f000d03009c683e40ae1a8380261d87ad0cc1c8360ce04c0a81703206c0e81f0407f20b1043288f9f30b27a82f1f40c81403c20e45e0009796a300c11070006c409c0e3e4, 0xf0885df9cf4104c4b718260a0140008a2981c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc800f19f31c48dc5924b2282bcf311222686c3e2051784151492023c9f090a39, 0x78c4c4b7182562c640b0160005311707004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f893cfa0930a201517864, 0x4ca464a301639ce39a598a33ae680b0000e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2496450579e622444d0d85e0f88145e1054524808f27c2428e4fa208, 0x23c9f090a394ca4e8fa00600ab2d4881e4060580280045c1c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e24f, 0x424228a622b72225d1635600e0bc02a91078014003621141c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc800f19f31c48dc5924b2282bcf311222686c3e20517841514920, 0x6de770030000d5070919fc0f07f50d027038f905a07004c2b81983581417e0640d0b503c3d8820fa7ad0c8fe174164f19ea3e63891b8b249617902a1b17844882a292402bcf31142261f1278e64009948f27c2428e49d19a, 0xfa7ad0c8fe174164f505e4007ccf18bc15e799028e246e2c90d9124964151492022844c3e26523c9f090a39274669091fc114530fe878434015b135702c73d1000631a731c822100a001a1b496ae6c0e780602c001ef3dd, 0x496450899fc0f07f4cd1e64361783e2051784151492023c9f090a394ca4e90008a42e850a7212198998603281bc0147fac35d6d887c10d1f4ba0288000e00983541c2462b81381c7c82d01983581417e0640d0b503c3d882, 0x41e731a880b0150ae14c2a014001b7bdf3b88100019a6c4d5da801639e8800318d398e41b3a2112e00038027038f903e8b43d68643541c2460cc1ac0a0bf0320685a81e1ec7f1121042e8f982615c164f19ea15e3891b8b2, 0x434895cc3ab31a8680019a434d3d15b7a33c675cd21a000658d91b3772e14e59d833ce39d498d722df4d422b000658cd21a3646cd9f3b970a708e59d833ce45d498d434001bd33a33c674c43ac756e64e121a00108e12c27, 0x4285382f20017879902a1b20a8a49007c4ca4793e1214724e909097198998fa0de2da8850d2256deeb8e613c44ec6cac318450ac9708961f2ae1640ab1f2000cd22e39801903a044348ad0d0007a4f4ccb22b00073ce300a, 0x4724e909097198635cc0f96ceca112a2b75c4f0d232c12e00006972456000cd08a31ae61c807004e071f207d1687ad0c86a83848c1983581417e0640d0b503c3d8fe2242085d1f304c2b82c9e33d42bc7123716492c8a113, 0x73c3e400423736d8cc48f90001c01381c7c81f45a1eb4321aa0e1230660d60505f8190342d40f0f63f8890821747cc130ae0b278cf50af1c48dc5924b22844d0a14e3342282f20017879902a1b20a8a49007c4ca4793e121, 0x1fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e26523c9f090a3903aec0d283e418e695110d278b157d878456000f00a62780007cc233aaf41b339d3ace71b298d1f200211bce79e83ceb0f9, 0x1fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e24f4cabc55d9190a6b791900001a5d518800030499180007201c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a19, 0x9c0e3e40fa1a8380261687ad0cc1c2460cc1ac0a0bf0320685a81e1ec7f1121042b85d1f30b27a82f1f42c44a580233000060949290001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a19, 0xa614c0006a83848c1381c7c81f45a1eb4320cc1ac0a0bf0320685a81e1ec7f0701042e8f982615c164f19ea15e798890e246e2c92591422686c2f07c40a2f082a292404793e12149e3cd328cc21a8817d977648c348c236, 0x458f2da1977466d251b0530a60001381c7c81f45a1eb4321aa0e1230660d60505f8190342d40f0f63f8380821747cc130ae0b278cf50af3cc178890e246e2c9259142261f102a1b1784151492023c9f099a036ec3094529d, 0x2bc8c118a321cc14c5218756614c00027038f905a07004c1aa0e12315c0cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b278cf51f31c48dc5924b21a2bcf311222844d0d85e0f88145e1054524808f27c242bed1037d, 0x15c0cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b278cf51f31c48dc5924b21a8b1e591215e45089a1429c1785e1e640a86c82a292401f132a121bc4793e121198999279f42d43e8b58231f2f417da523f81e0fea2b, 0x4c2b82c9e33d42bc7123716492c8a1134285382f20017879902a1b20a8a49007c4ca4793e1214724e8cd2123f8228fe8781989984bb7d72288086b3e686ae8bb94059418d8e16d0a680c00027038f905a07004c1aa0e123, 0x4729949d1fd0f08490b8514060159f34f44025c028003341aa0e1233f822901b4f6ac8b90d1ce4108847cb90336635d839a34a80c0007004e071f207d1687ad0c86a83848c1983581417e0640d0b503c3d8fe2242085d1f3, 0xd2d9d1a9406001c737a3521440019a0d5070919fc1141c0130ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d4179001e33e63891b8b2496450579e622444d0d87c40a2f082a292404793e121, 0x1fc2e82c9ea0bc800f19f31c48dc5924b2282bcf311222686c3e2051784151492023c9f090a394ca4e8cd20f434dbce63c8792549192cd46c000250a046400115b4e722144c434b6746a5158003866bda5b8e67adf4c422b, 0x3e63891b8b2496450579e622444d0d87c40a2f082a292404793e1214729949d33e69e14501a2b4148d9163bf29e8e16623a0001284e2380001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a19, 0x676e69048e63584346d2ba686e355a94030a3145bb2a16e000f00c318a000620c318aeb46180001a6011d800334228380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d4179001e3, 0x81a16a0787b1041f4f5a191fc2e82c9ea0bc800f19f31c48dc5924b2282bcf311222686c3e2051784151492023c9f090a394ca4e8cd0cc4cc93de5b8e77ed2cc51882da75ceb221730ec1beb9977c8ed11a2f316695062fe]
private def c_0_1 : List Nat := [0xb503c3d8820fa7ad0c8fe174164f505e40078cf98e246e2c92591415e798891134361f1028bc20a8a49011e4f84851ca652746685ba2c46d08cc3b987326345b8002981c01306a83848c57027038f905a03306b0282fc0c, 0x22686c3e2051784151492023c9f090a394ca4e8fa20f4745311b23b2d48691636f71cefda59cc3ae758c435777ce849998a05e2ddcc15607c8319b28b1882dc0014c0e00983541c2462b81381c7c82d01983581417e0640d, 0x334228a623c31ae45cc9d744af3d1e800298e41cc22144a8f00034b87a3100019a1141c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc800f19f31c48dc5924b2282bcf3112, 0x660d60505f8190342d40f0f62083e9eb4323f85d0593d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a394ca6689d20000a2de11c3286d0e61d43b1888b11eb3e69e145019a987d0fc02800, 0x16486c5e1124964151492015e7988a1130f89959f34f16e5344d20123c9f090a3949e3cc661fa6f0de6118840961c8efb98726ad49aa14278af9880ea2780019eb4e35e2dc0006a83848cfe8783f81c0130ae04e071f20b4, 0xfa2d10c86a0e10709183306b0282fc0c81a16a0787b1042e8f58fe3e62b9abb6156673ce18b66a48f80007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc71237, 0x2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f505e3c6814f98e246e2c90d8bc22492c82a292402bcf31142261f13294d13493cfa159412bf9970ea0c63dd609065f0af83a90600009c0e3e4, 0xd5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a393e885011a3e3be419cc13520c002194230e00983541c, 0x15e3891b8b2496450898cc4cc8150d85e20a8a5c9b50784adcc39370448fc6432c636bb87b2400007805523f000034bb1870005d4bb3ad75c62cbb00000a1aa0e1233fa1e0fe4238645dc833936a061c8300018080438026, 0x1c4f1491066f0d9d2021447c88c9c9166208a15928905ef34e1b5239e7346e3c878ea84238dc0000608b1160001a83841c24609c0e3e40660d60505f8190342d40f0f62083e8b44322e8f58fe3e6098570593c62f0891ea, 0x4c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f899402b3e69e2dca689a3f8804fe87823c9f090a3903a93c798cc, 0x1c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e26567cd3c5b94d198848391fa650de50a1df72641800070, 0x4066a61f43f20c00002b3e69e2dc3541c2467f03802615c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f89946e106424de0fd0dc, 0xd5070918ae0660d60505f8190342d40f0f6208f5a191fc2e82c9e33d47cc7123716486cfd1120782bcf305e4964508987c40a2f082a292404793e398316ec1cb88b05ead5448d11a200211c3286d0ee1d43927800062051, 0x6aa905c818b342ebc6880069cd54e9241000344c50d1000eb9d698b480001008514063451298a014d5d1f00000a1aa0e1233fa1e0fe33e69e8046e0514064190513c41ede068a25314029ab8dc00009c0e3e41681f438026, 0x41e3703541c2467f43c1fc04e071f207d0e00985a1eb4320cc1ac0a0bf0320685a81e1ec7f1121042b85d1f30b27a82f1f44025311d96a4468f9a19771a28951e18b760699c6962252c0c68800402029abbc8480345a59c3, 0x83848c1983581417e0640d0b503c3d8fe2241c0130ae1042e82c9ea3c67cc7123716492c8a0af3cc44d0d85e0f88145e1054524808f27c2428e40d9f472e4dcaf32148a001a7b563a89080014c478894c5b9747c00002b78, 0xb278cf51f31c48dc5921b6f07e907a4b2282bcf31122261783e2051784151492023c9f090a394ca8f8f68130424e5a5b3a350cf52136e48a919c9b9a398681e3a3e000894cdbc178e7452300004e071f207d1687ad0c86a, 0x23c9f090a390367d0b5223014aad173c702a084e8b224920019eb4e35070d9d36231492000356726e69cb80a340f1d2280079ad89ab027038f905a07d0e00983541c2462b81983581417e0640d0b503c3d8823d68647f0ba, 0x492f09e08213a2f809896e33cab1918171a2001e687004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f8995a5946, 0x6b0282fc0c81a16a0787b1fc4483802615c2085d0593d478cf98e246e2c92591415e79889a1b0bc1f1028bc20a8a49011e4f84851c81b4ca7d107b780787e868b566c4a4417bcd47c9012298a6965191624822c75d2136e, 0xb503c3d8820fa7ad0c8fe174164f19ea3e63891b8b249617902a1b17844882a292402bcf31142261f1278f3198804831c3478c35cc92934ce35240006c4d84e1a450003700286a83848c3c1fc04e071f207d1687ad0c833, 0x22844c3e1f41a308e1913c2ee311229df2b24c904a48734929261a867acbceb962718934d33a01a2001cd38c348934000c46f4cea1fc3e498001a7355484928000c404e071f20b40e00983541c2462b81983581417e0640d, 0xb503c3d8fe224208570ba3e6164f505e3e858894afc4900006e0050d5070919fc0e009857027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e6, 0x46e2c90d8bc22492c82a292402bcf31142261f0fa24535070cef959264825ab39339c8519916a7a07452438538e641c024e87edc21f251000f65ed19449c0001381c7c81f43507004c2d0f5a1983848c1983581417e0640d, 0x4cc994fa4322ee9461eb5239cd59008b72985390a1cf6ae56499209664c347d0e7230bbd28800864755a733d0e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f505e3c6814f98e2, 0x22844c3e1f44285a9992530000146e0d13aacf43541c2467f01381c7c82d03802615c0cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b278cf51f31c48dc5924b0bc8150d8bc2244151492015e7988a1130f893c798cc, 0x2d488d85927230b618e1604aa000eab4e67a9212994c3ceed0d6a540001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e6, 0x29879d5b9872b06b43c865668ed0b12560001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e24f4ca7d0a7214, 0x8190342d40f0f62083e9eb4323f85d0593c67cc6f1fd0f07f12a2556a09592a0000e009c0e3e40fa2d0f5a190d50709183306b0282fc0c81a16a0787b1fc448410ba3e6098570593c67a8578e246e2c925914226178fa393, 0x23c9f090a390363313324f4ca5dd2a0c2566ac9448790a419417adb5c849c8ca5660653831960644758b231352007d2a000606c4cb21640001aa0e1232ee370689d500ad99bc34e67a1c0130ae04e071f20b40660d60505f, 0x3da01d2a80004e071f20b40fa1c01306a83848c5703306b0282fc0c81a16a0787b1047ad0c8fe174164f19ea3e63891b8b2436015bc1fa2240f06e0d13aad99a733d1bc7f43c1fc496450579e62261783e20517841514920, 0x4aca4d2b80009427d2b0000e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2496450579e622444d0d85e0f88145e1054524808f27c2428e532b6252245817a2c, 0xe00ce04c0a81703206c0e81f0404111f3d63f8f98260b278c712373d4179f03c71403695c0a000009c0e3e41681f4380260d5070918ae0660d60505f8190342d40f0f6208f5a191fc2e82c9e33d47cc7123716486c89047, 0xbf0320685a81e1ec411eb4323f85d0593c67a8f98e246e2c90da4b15e7982f1124a2de01e1fa3089512aa01386434a643d6a4738e7b6f79095c503e01562796409e000060b880d3c01283541c836328138d07c815c76219, 0x13c0010087004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f36f398f212b8a07c02ad192c84a2000028dc1a2755a733d0d5070918783f809c0e3e41681f43802615c0cc1ac0a, 0x330ddc6880000a1aa0e1230f07f01381c7c82d03e87004c2b81983581417e0640d0b503c3d8823d68647f0ba0b278cf51f31c48dc5921b4964486e0d13aacf5a709e278de1b31840787e92a255402434a625139c8b8031cc, 0x3d4178fa1313045b97fa5a00009c0e3e40fa1a8380261687ad0cc1c2460cc1ac0a0bf0320685a81e1ec7f1121042b85d1f30b27a82f1f445c73d041313045b97fa580001284e89d0006e4dd3bd4a8000689996f03700019a, 0xbc1f1028bc20a8a49011e4f848527b335fe748971286264b80006a83848c57027038f903e87a192ae12e8003c03246480004e071f207d0d41c0130b43d68660e1230660d60505f8190342d40f0f63f88908215c2e8f9859, 0x16e4192a21438ef69ec99708c2752c3d44b4f212e92e0d00914e024000128340680001aa0e12304e071f207d1687ad0c83306b0282fc0c81a16a0787b1fc1c0410ba3e6098570593c67a8579e62243891b8b249645089a1b, 0x7b41a0000dc332de4efc320d41c20e12304e071f203306b0282fc0c81a16a0787b1041f45a2191747ac7f1f304c2b82c9e3178448f50af1c48dc5924b22844c6626640a86c2f10545257104932490e14c8393730639cd38d, 0x2641c01983581417e0640d0b503c3d8820fa2d10c8ba3d63f8f982615c164f18bc2247a8578e246e2c9259142263313320543617882a292b8f292d12e7a8f4ccbbda7a471cdab3d49a749d01970010adea06825c000ed1d8, 0x81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e3c96666b4b0b2f3b400103b556e4f4cee1c07a4760000dc332de4efb9a31ce2dc299072609c0e3e44121aa0e123, 0x1c48dc5924b22844c6626640a86c2f1054520144f1992b8371bcc238650921313c3be4c9049778529221538532009100b9a31ce2ccb9d84b4974ed1a3732e30d68050001c01306a83848c57027038f905a03306b0282fc0c, 0xb278cf50af3cc178890e246e2c9259142261f102a1b1784151492023c9f09a0730e41d0008010001aa0e1233fa1e0fe07004e071f203306b0282fc0c81a16a0787b1041f45a2191747ac7f1f304c2b82c9e3178448f50af, 0x3d68643541c2460cc1ac0a0bf0320685a81e1ec7f1121042e8f982615c164f19ea15e3891b8b2496450899e62681cc60ab30480001381c7c81f45a1eb4321aa0e1230660d60505f8190342d40f0f63f8380821747cc130ae, 0x1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e26549e4708f27c2428e4662665a8c64698a469e9086e9695d0b60f692d10ed9839800002090603770e400038027038f903e8b4, 0x3cc4487123716492c8a1134361783e2051784151492023c9f090a4f1e6331331f46223ac2b2f7570b20700e11d23e1b8bc77c04e4178731ea079550560001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b, 0x3d4178fa05640edb5f04323be564bbb9a490681cb8737606982b000716e28d58730001aa0e1233f81e0fea5d45c80516b5700a09c0e3e40fa2d0f5a190660d60505f8190342d40f0f63f8380821747cc130ae0b278cf50af, 0x2282bcf311222686c2f07c40a2f082a292404793e121472995e4be01c2ae033b331a221cf68740000143541c2467f1ab93445c80516827038f903e87004c2d0f5a190660d60505f8190342d40f0f63f88908215c2e8f9859, 0x16486c5e1124964151492015e7988a1130f87d1a7a423a2279e8a3b2d4cc84f0003a2751e809e0009751707004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b, 0x3d4178f1a053e63891b8b24362f08924b20a8a4900af3cc4508987c4cacf5a71ad284d04bb96062c2900007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc71237, 0x3fa825b6a5d22cddc3a1115ee399172014ca7d070ab80cec644f0a55c4084521d413252de229a18208d8c067000034180c1000014380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d059, 0x470a68608236302640005604e071f20b40e00983541c2462b81983581417e0640d0b503c3d8820fa7ad0c8fe174164f19ea3e63891b8b249617902a1b17844882a292402bcf31142261f127a2d00a4793e1213f8d5c9a078, 0x1c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca653e8908ea3c472468cc63af760895b294f, 0x78e0bc4cb6667ad38d6b3c13c79de20670001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bc78d029f31c48dc5921b17844925905452480579e622844c3e1f44765a99909e, 0x45ad5c1381c7c815904b6d4baddc3e8b44324589a22e4027ac1983581417e0640d0b503c3d8fe0e02085d1f304c2b82c9e33d42bcf31121c48dc5924b22844d0d85e0f88145e1054524808f27c24293c3a1115ee399bc067, 0x15c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e1214723313324f4ca3987ab784947b4260a40001aa0e1233f81e0fe805, 0x16492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca653e8d5d1722d4024d02b20922cdddb6a5d0ce56d290a45ee3ac7d8ab222f24a40a557421c263780ac0001381c7c80cc748f85b22940007004c1aa0e123, 0x81417e0640d0b503c3d8fe2242085d1f304c2b82c9e33d42bc7123716492c8a11330460d040670000143541c2467f43c1fc0e009857027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea3c67cc71237, 0x82a0cc13be11d4150639601f0cd0bb87618cbe4838a75ccb587411857e1500022a04ef85f13e37c80cd9a9770f031d9a0f75f041c53ae75ae46474ac018e001d739e3123840007004e071f207d1687ad0c86a83848c19835, 0x829054650a10e0098f1a054223b10c9f10670260540b8190360740f8203f90588223e7ccf50bc3e83bc5921b4960e11486f4ca3882a3d06cccd8539366ce759b28893d8699c8054000d999b18f14e0018122a2047fa04414, 0x10447cf99f42bc5d444889000de1b39996cad99a51023fc1c1f0c0882905413be27c6f9019c0981502e0640d81d03e080821d815d0cb1b27a45c2a392402d51ca9d2386d5444800636ce4810277c2f89f1be40ae0d0ff408, 0x4520a837a7c06c9659cbce3aad9cccb77112e6100b92318625c7b7b356e2dc49442f65898e034000d9dbc1996ee384810277c2f89f1be40ae7f8380268103b10c8a13e30520a83381302a05c0c81b03a07c101fc82c1a0ca, 0xe0099cc201724d9dbc034332631b2b9708a1084a29a068001b33780e0408ff40804ef85f13e37c83b02ba19142098f8c1482a0ce04c0a81703206c0e81f0407f20b10447cf983419478d02a113d42f0fa0ef16486d25838, 0x332d95b33e104e0cdf1070204f8c131fe7c902204c140ae3b2054153d686605c0c81b03a07c101043f88fa0b3e60b0210bd3e8844aa8a3138879098ef1782bc591e649686c1c094452a681103002a0d04087c4b20c0000a3, 0x40a2f082a292404793e1213ae441b2af63981e5638360001c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea0bcf11c91cc3440c0cdb4f1c20d0003671a2de1cc201724631cbb93, 0x6ecddccc889000ddc1a1d306cd3440836000d999e9cc35af45e233c3ac2040006a83848c1381c7c81f45a1eb4320cc1ac0a0bf0320685a81e1ec7f0701042e8f982615c164f19ea15e798890e246e2c92591422686c2f07c, 0x1587cc5e11215e3891b8b2496450898cc4cc3f02b13114a608888050f07f0f321b0bc1f1029054524808f27c242ddc43b78666d5430a52098c441b201386d34e989435e42cdb3425e45dc4e00067cdf8449a272a25000189, 0x4964445e11215e450898cc4cc3f02b005002271043df306544ee3196da180508000ac09c0e3e4066270258604b42700006a83848cfe87004c2b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f19ea, 0x15e450898cc4cc3f02b0050bc8150d905452480fa2087bf0acc19513b8f49e9b196a8700acae95863e05380004e071f20b40e00983541c2462b81983581417e0640d0b503c3d8820fa7ad0c8fe174164f19ea3e63891b8b2, 0x3fa1e0fe05e3e83005393130429561959412bfc5380086508e124268530a83541c2467f03c1fd1423003802615c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b278cf50ac3e63891b8b24964445e112, 0x3cc4508987c4ca4793e121472074a401354a384003df6da770638001421c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9e33d42b0f98bc2242bc7123716492c8a1131989987e056, 0x22686c2f07c40a2f082a292404793e121472330e994a6ceb31940791d0000380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d4178f1a053e63891b8b24362f08924b20a8a4900af, 0x40a7cc7123716486c5e1124964151492015e7988a1130f8ccd8c8d102e385a6b541d03840007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf3112, 0xbc1f1029054524808f27c2428e5329f426260852aba5863840f28d05e04de6b4d6a8518e98942166d9a0af22ee2500007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e3, 0x2222b0508a718e4c44a0a5268b0c4a00014e284380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593c67a8561f31c48dc5924b2222f0890af22844c662661f8158029fd0f07f0f321b, 0x81e1ec4107d3d68647f0ba0b278cf9b6056680469b621420002b0050d5070919fd0f07f038027038f901983581417e0640d0b503c3d8820fa2d10c8ba3d63f8f982615c164f18bc2247a8578e246e2c925914226331330fc, 0xbf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e1214723307433c36c505a1b252ee2940007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a, 0x1c48dc5924b22844d0d85e0f88145e1054524808f27c242bdcee1f42dc9951c81d142294688d3666d540f28e542a2417bc53860d0e98dd6caac84b0a50001aa0e1233f81e0fe8056ee0903802615c09c0e3e41680cc1ac0a, 0x4524808f27c242bdd1cb4d678804a09ad06cd08bb9085d40d80005604e071f207d168864f58940d50709180518e608fe0783faddc122ec02e1c01983581417e0640d0b503c3d8822a23f85d1f304c2b82c9e33d42bcf3112, 0x6c74c1a10d386a9de282f06c0004a0560d5070919823f81e0fe8056ee09176027038f903e8b43d68641983581417e0640d0b503c3d8fe0e02085d1f304c2b82c9e33d42bcf31121c48dc5924b22844d0d85e0f88145e105, 0xd5070919fd0f07f01381c7c81f45a1eb4320cc1ac0a0bf0320685a81e1ec7f0701042e8f982615c164f19ea15e798890e246e2c92591422686c2f07c40a2f082a292404793e1216ee31cc10245eebb0ee15102e29443b55, 0x1aa0e12304e071f207d1687ad0c83306b0282fc0c81a16a0787b1fc1c0410ba3e6098570593c67a8579e62243891b8b249645089a1b0bc1f1028bc20a8a49011e4f84840084b0c0969043df3067717b8a50002502b005, 0x4129681b0000d50709197700a1e0fe07004c2b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2496450579e622444d0d85e0f88145e1054524808f27c2428e561b47210505750a7, 0xd5070919fd0f07f01381c7c81f45a1eb4320cc1ac0a0bf0320685a81e1ec7f0701042e8f982615c164f19ea15e798890e246e2c92591422686c2f07c40a2f082a292404793e1213e80da190a5180bdd761dc7be6c053959, 0x83848cfe8783f809c0e3e40fa2d0f5a190660d60505f8190342d40f0f63f8380821747cc130ae0b278cf50af3cc4487123716492c8a1134361783e2051784151492023c9f09089406c774edaf76e20901200012815833805, 0xfa7ad0c8fe174164f505e3c6814f98e246e2c90d8bc22492c82a292402bcf31142261f13291e4f84851c81d3e908e1942484c3d072c294b50a903a087bf0ac701513b8f49e9b196a870012bcd54a0bc1b0000ac19c0286a, 0x174164f19ea3e63891b8b249617902a1b17844882a292402bcf31142261f1278e66ee3313311e3e83d4520034a456c4a0000481583386a83848cfe0783fa0143907004c2b81381c7c82d01983581417e0640d0b503c3d882, 0x4323f85d0593d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a394ca520409d4296f11691cc470d945200004e071f20b40e00983541c2462b81983581417e0640d0b503c3d8820fa7ad0c8fe, 0x3d42bcf31121c48dc5924b22844d0d85e0f88145e1054524808f27c24293cfa3546da8049896e622399bc094632ccc523cd69c0bc4c894000804380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb, 0x6ee19cf307c2404793e12147293d329f41ccde199b551ea00c0f15b4a4130f6a5569a74d9f36716e7310920a0a2264000670d507091827038f903e8b43d68641983581417e0640d0b503c3d8fe0e02085d1f304c2b82c9e3, 0x42e21c5b94f470ca15b8c814a001a7b563a6290000943ba31c3541c2462b83802604e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593c6814f99ea1c48dc5921b1781788924b20a8a4579142263313316f, 0x3ba31dbb8720e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2496450579e622444d0d85e0f88145e1054524808f27c2428e5328cc69a74c5233e6ce73105051, 0x1fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca4f1e63313302406cddc4a1dd18e2652d0f514a80452365678730db393414d0ccd97775ceb4f932561a0f90601209ea5012000, 0x1688645d1eb1fc7cc130ae0b278c5e1123d42bc7123716492c8a1131989982f205436415149203cc1f0ee96f6660d8000560d5070919fc0f07f4028720e009857027038f905a03306b0282fc0c81a16a0787b1041f4f5a19, 0x4323f85d0593d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a394ca521008673e80d9b696e39820599b653a853d1c2d206c0003507083848c1381c7c80cc1ac0a0bf0320685a81e1ec4107d, 0x3e63891b8b24362f08924b20a8a4900af3cc4508987c4ca4e0018cc4cc7f03c1fd0e4159b03506c20d87a8b656619c8f27c242bddb689c06c000380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb, 0x4e071f203306b0282fc0c81a16a0787b1041f45a2196ee4e5b03504020d8ee8c73980d1b29d30680000282404e071f207d1688643507083848c1983581417e0640d0b503c3d8826ee4e4130ae3d63f85d0593d4178f1a05, 0x6c0003541c2462b81381c7c81f45a2190e00cc1ac0a0bf0320685a81e1ec410ba3d63f8f98260b278c712376c0805b12b31a8d19af84b09e001b034735612c00027038f901984b0c09681b0000481580286a83848cfe070, 0x3b8f49e9b542a070100bcd6aa0bcdf93854af6412ae92cac78be34b39e739e20240010c839027038f903e86a0e00985a1eb4330709183306b0282fc0c81a16a0787b1fc448410ae1747cc2c9ea0bc7d0d803609e56504a5a, 0x4e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d4178f1a053e63891b8b24362f08924b20a8a4900af3cc4508987c4ca4793e121472074fa0560ce0901a423865092134298540d903a087bf0ac70151, 0xd5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a39402b4d4d8130680000286a83848cfe8783f81c0130ae, 0x7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f505e46478cf98e246e2c92591415e798891134361f1028bc20a8a49011e4f84851ca652a47d02383469ad80e91d02b2825e83d14765a911afe09e00038026, 0x38f905a07d0e00983541c2462b81983581417e0640d0b503c3d8823d68647f0ba0b278cf51f31c48dc5921b39e111b4b683ac7a14d044000d35b01d23bee4dcc1cf3423112637d7226a02b0000e00983541c2462b81381c, 0x81417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2496450579e622444d0d85e0f88145e1054524808f27c2428e53283625d0adedbd37a8765ed3d22a48c827bdd0ac8041a3565a6648ca8130880d000027, 0x272804e1b4d6a8f252095246434443acd0ac000120050d5070919fd0f07f211c328490989e4298540d027800068d5de51df402e61aa0443870f5ae834000f25cc9a1088000a98720e00983541c2462b81381c7c82d019835, 0x3144f5b00a16c252042acf0c0001bb87004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e121472995abbca, 0x56e37c4a0006dadb919085000345bb87004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e12147299444b9a, 0x1687ad0c86a83848c1983581417e0640d0b503c3d8fe0e02085d1f304c2b82c9e33d42bcf305e2243891b8b24964508987c40a86c5e1054524808f27c4caeb9d69f207c831cd39252a3e417bcd28cb3c9dad310a7304b3c1, 0x4c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e121472995b6b6e10a54969896000d586885604e071f207d, 0x6b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca6528c258cdb9313273040b6529e8e0ebad2138001cc39a34c695d8099000d5868870, 0x6ee091ab0d31a27f1b09f415e7988a1130f89948f27c2428e40ebcd05ea800f2e31f0de03c393734265cc98c34c41c39ac50ea188268a16725dd1984d00006006a24142001ab0d10ac1c01306a83848c57027038f905a033, 0x6aa0bc9caa003c134cdb6d10a5494d825062c641280001a0c41880006609c380260d5070918ae038f905a03581417e0640d0b503c3d8820fa7ad0c8fe174164f505e3c6814f98e246e2c90d8bc22492c82a292407f40284f, 0x9e159bb8783fa1c83802615c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f89948f27c2428e40e9f46ac34469860128271e6b61, 0x2428e40e8cc0ac095009c309ad35b035479a4e52082f1a20c4c132902e54952873398215e1ab7470094001e01b6214003671f21cc00201386d35aa2411a20c4cdb93398885b384d000dbd021dd0620003541c2467f002824, 0x562a94748ab54e1340000509eddc1206a83848cfe0783fa1c83802615c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f89948f27c, 0x4321aa0e1230660d60505f8190342d40f0f63f8890701042e8f982615c164f19ea15e7982f0e246e2c9259142261f102a1b1784151492023c9f0fe3cd05edddb013904a0903c1fd0e499490a3903a330989826525440b952, 0x3f8d809cb5469a0903c1fd0e4098571eb1fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca651989046883109af252e9526521340004f00ad51a6a411a20c41381c7c81f45a1eb, 0x3d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a394ca3312eb292a4f812b2b85902ac42800730e54c507300001427b7704e071f207d1688643507083848c1983581417e0640d0b503c3d882]
private def c_0_2 : List Nat := [0x6b0282fc0c81a16a0787b1042e8f58fe3e6098570593c6448f50af1c48dc5924b22844c660bc78a741df3c142873194221128000380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d059, 0x3d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a3949e9946603110a4c4c13292a205ca509405ea9d588ab232a304c2c021cd9d108940001284c09800009c0e3e40fa2d10c86a0e107091833, 0x660d60505f8190342d40f0f63f88908215c2e8f98593d4178fa3a1760ebceb15e4608c512a3376c294001a13a4740cfba1130000380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d059, 0x4321c01983581417e0640d0b503c3d882272134130ae3d63f85d0593c67a8f98e246e2c92590d128345bc36e3a4685b333d16e6d5a0977130f74d88a5318df9c21ca324edc4c00004e071f207d0d41c0130b43d68660e123, 0x81e1ec7f0701042e8f982615c164f19ea15e7982f1121c48dc5924b22844c3e2054362f082a292404793e0474ac740cfb8f05ea31478ab08e0003541c2467f00284f6ee09500b600e61e0fe872048d35aa027038f903e8b4, 0x1580003507083848c1381c7c80cc1ac0a0bf0320685a81e1ec4107d1688645d1eb1fc7cc130ae0b278c5e1123d42bc7123716492c8a1131989998caec1ea29c00027038f903e8b43d68643541c2460cc1ac0a0bf0320685a, 0x40a7cc7123716486c5e1124964151492015e7988a1130f87d14629f464079998b60000cc1381c7c81f43507004c2d0f5a1983848c1ac0a0bf0320685a81e1ec7f1121042b85d1f30b27a82f1f42dc608f18af14e5440baa7, 0x2404793e1214723313324f1582ac5b017086c647a95a03c94946aa60984396e3396cc5dc9390a1d4aa1862ea0240480007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e3, 0xfa1a8380261687ad0cc1c2460d60505f8190342d40f0f63f88908215c2e8f98593d4178fa16e30413cfe0783fa0143902404a805a6b546eed809c84d3c63891b8b24964344a0d16f034c8a0af3cc44d0d87c40a2f082a29, 0x4183d4219cc672884bb9b0214df92a2f20240001381c7c82d03e87004c1aa0e12315c0cc1ac0a0bf0320685a81e1ec411eb4323f85d0593c67a8f98e246e2c90d912298f04229e852c10c0039472e6780b80006609c0e3e4, 0xfa2d10c8700660d60505f8190342d40f0f62089c84d04c2b8f58fe174164f19ea3e63891b8b24964344a0d16f02bcf311222844d0d85e0f88145e1054524808f27c242331331f43045b82381205ef14a881763229cc603e, 0xe00985703306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9e33d47cc7123716492c2f20169ad81aa04d21a1cc4c047024281f00ab464b20090000d5070919fc00a13dbb825402d80398783fa1c81234d6a809c0e3e4, 0xfa7ad0c8fe174164f505e3c6814f98e246e2c90d8bc22492c82a292402bcf31142261f13291e4f84851c81d3e8f35b0b4e05e4e4eb94f470a81e229a03c85011b1802e0001280509eddc3541c2467f43c1fc04e071f20b4, 0x81a16a0787b1041f4f5a191fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca65290204eb94f470b48218000e00983541c2462b81381c7c82d01983581417e0640d0b503c3d882, 0xb27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e12147293d32a322a4b4ca41196c026403adc05e11d4daad07a0f40001824811c0036d6a81c01306a83848c57027038f905a03306b0282fc0c, 0x4c2b82c9e33d42bcf305e2243891b8b24964508987c40a86c5e1054524808f27c3e8d804c80703c66c17a893e4eb44303e52a01c0007004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba, 0xe47a87123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca653e89041eb6e3045b999807290204eb94f470b480380004e071f207d1687ad0c86a83848c1983581417e0640d0b503c3d8fe0e02085d1f3, 0x3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca6502e10c03b95290258409d729e8e169007000d5868b780c009c0e3e40fa2d10c86a0e10709183306b0282fc0c81a16a0787b1042e8f58fe3e6098570593c6ddc69bca, 0xbc1f1028bc20a8a49011e4f84851ca652906b44b33d398755e2017000d583038e04e071f207d1688643507083848c1983581417e0640d0b503c3d8821747ac7f1f304c2b82c9e36ee34c68bca0e47a87123716492c8a0af, 0xc0e3803b6569acf00bbcd6c2d38179393aa535503c403c8ecb531800a001ab0d17941c01306a83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b, 0xd5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d4178f1a053e63891b8b24362f08924b20a8a4900af3cc4508987c4ca4793e121472074fa1fc0f07f40287204813dbb825024d58688d3, 0x65601c00027038f903e8b43d68643541c2460cc1ac0a0bf0320685a81e1ec7f1120e009857082174164f51e33e63891b8b2496450579e622686c2f07c40a2f082a292404793e12147206cfa18b26ae5d9095e00e00038026, 0xd40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e05e20a8a48f1200f89f090a394ca331a733d3f2ed1be154308de01e1fa3f67144a9ed290d6d4893500a69c2102172601cc39f2, 0x40009c0e3e416878c3503782a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da051784151491e2401f13e1214729949d1e1768df0aa18d308e44fd9ed0240002e1220e0098f5027038f905a1e3, 0xd40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e05e20a8a48f1200f89f090a394ca4880393a400049da9e22a8df1c808a3da7b9a19a76b6f30e20070001709107004c7a82f007, 0x888120f7a0d0927d42e85b40c9848e817000170f3b6c04e071f20b40fa1c0131e33d41a81bc1515c8641986981e1ec410ba15a3f8f98e246e2c90d8af3cc178c408b348dd9bb9e93f40480005c0e0098f5027038f905a1e3, 0x1fc448410ae3d41785d1f33e88c0af23304a00118a2775c0900004a02e05c000a2444860441e44268140bbe104e0cdf105e7c6409f21fe3ff02204c1404d02a0ac0b8190360740f8203f905845078a480b800144fad0f9f0, 0x38f90568b40fa8643503782a0cc34c0f0f63f8890263d478c410ba3e62bc570e246e2c92591422617812025866ef21a1b93f00bc45024000e55c49a905e0002e06a06f054c2827038f903e87004c2b45a2190661a60787b, 0xb81c0131ea0bc78c3503782a2b902827038f905a07d4320cc34c0f0f62085d0ad1fc7cc7123716486c5e1124964151492015e7988a1130f89948f27c2428e40e9f407a5106b3165460801000001a5ec1e8000b8eb838027, 0x1681f4380263c67a83503782a2b90c8330d303c3d8821742b47f1f31c48dc5921b178e4dd19a73ce7a02435b6d8125d29b06b2f2cd2017352e01bb1be322135eb9a309a000c99bd7b01340034f67c6b82480086ad4424000, 0x4c78cf506a06f054572190661a60787b1042e8568fe3e63891b8b24367a089045496450579e62268145e05e20a8a48f1200f89f090a394ca7d00b93a400dd9662922662e40f024040e24dc84d7780900005c2a809c0e3e4, 0x15a3f8f98e246e2c90d9e82241142f20517892c82a292402bcf31142261f1329f40484d1bb93810eb31490b903c081c4849372e55acbbc45869de1820000171e88073ced3d9f0b7440ed4aa012456db01381c7c82d03e870, 0xfa8643503782a0cc34c0f0f63f8380263d478c410ba3e62bcf305e76a550101e234c795bb9e910e0800005c7a201cf3b4f67c2dd103b52a804915b6c04e071f20b40fa1c0131e33d41a81bc1515c8641986981e1ec410ba, 0x1fc1c0131ea3c62085d1f315e7982f3d100e79da7b3e6d82dd1002035e6e8dc3c3048dfcef812712634d31e56ee7a443807000eecf3b4f2a869c093cc712710c6b590480002e0073ced3d9f22016edb1e8827038f90568b4, 0x661a60787b1fc448410ae3d41785d1f33e88580902000003409012000408ff40882905413be17c4f8df2033256598bea0e3ef08c7cb9e6ce7c9d71896eedd8cc8120001701381c7c82b45a07d4321a81bc150661a60787b, 0x490ddbb3582d488d1dc3809ae14e31be49c16c0005c04e071f207d0d41c0130ad1688641bc150661a60787b1fc448410ae3d41785d1f33e8588c2929606134004356940900005c04e071f207d0d41c0130ad1688641bc15, 0x1a0f902b86a0e0098761eb4330720d83381302a05c0c81b03a07c101fc82c410ca23e7cc2c9ea0bc7d0b312b41c1740005c04009c0e3e40fa1a83802615a2d10c83782a0cc34c0f0f63f88908215c7a82f0ba3e67d21a809, 0x650220a21582b058134173d506081a261444047e9592cc8750e1701a43606508b48e2012225b50e3c0c325c0640009292b5a822c003760e41e19c9a7102001c2b7f376938e39be6961e0000050ba1c8001713c00340c027, 0x4ef901910224a4ac760573fc7fcf5a198110260a02681505605c0c81b03a07c101fc82c4111f3e61c45e83200020038a8346a0a85da344ec9940d8ce4c81c4001592cc200aa8800005ccbeafd100001f0be27c609df205e, 0x10009c0e3e40fa1a83802615a2d10c83782a0cc34c0f0f63f88908215c7a82f0ba3e67d0408090490dcb52234770e026b8b692950458000b81c0131ea0bd08e194353f069dc5b494a82000002006420438800066f85f13e3, 0x4566bcc414e780e0194318388368e38de03cd65aa2e870a049179d31f09444c0000b801c1381c7c82d03e87004c78cf506a06f054572190661a60787b1042e8568fe3e63891b8b24362f0eb1e869ecf96622b29c2500005c, 0x1300002e1b80d40de0a8070e0098f505e3c62b902827038f905a07d4320cc34c0f0f62085d0ad1fc7cc7123716486c5e1124964151492015e7988a1130f8995bb93810e4793e1214727859e0947a08ecfa16a68e4d066220, 0x4c7a82f1e30d40de0a8ae40a09c0e3e41681f50c8330d303c3d8821742b47f1f31c48dc5921b17844925905452480579e622844c3e2656ee4e04391e4f84851c9e1678251e8007130d6dab0a400a6ddb6b540ba730f6bc9, 0x38f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca651984f0a9c3d188850a735d6a473de51ce3b6cb5e49481440002e070, 0xbf0320685a81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e121472995e2392476224c638e75ae204d14d44ab49c513f07ac905380000a1c01306a83848c57027, 0x1ea2d9982e02c0180001e01aa2d80033c69ad95bc3770d41c20e12304e071f203306b0282fc0c81a16a0787b1041f45a21979ad85a724a3564d09c8a73aae384498a73429c0007004c1aa0e12315c09c0e3e41680cc1ac0a, 0x4524808f27c2423317b0606c4c9c9c860000d09bb8050d41c20e12304e071f203306b0282fc0c81a16a0787b1041f45a2191747ac7f1f304c2b82c9e3178448f50af1c48dc5924b22844c662660bc8150d90545248069860, 0x4148ecb52230c04d1a41852c44a58186000009c0e3e40fa1a8380261687ad0cc1c2460cc1ac0a0bf0320685a81e1ec7f1121042b85d1f30b27a82f1f46caddd0516a476014f18af3cc3891b8b249645089a1b0f88145e105, 0x69acf0539ad67ad08380260d5070918ae04e071f20b40660d60505f8190342d40f0f62083e9eb4323f85d0593d478cf98e246e2c92591415e798891134361783e2051784151492023c9f090a394ca521b2b773e87548838e, 0x83848c57027038f905a03306b0282fc0c81a16a0787b1041f4f5a191fc2e82c9ea3c67cc7123716492c8a0af3cc44889a1b0bc1f1028bc20a8a49011e4f84851ca65198d95a68a7290181a7bc47248ec44b2d71c53830000, 0x81e1ec4107d3d68647f0ba0b27a8f19f31c48dc5924b2282bcf311222686c2f07c40a2f082a292404793e1214723313324f4ca7d0a41196c0d505b1341483e04f2f51ea2e40001801a8385b00078879c5380000a1c01306a, 0xf62083e9eb4323f85d0593c67a8f98e246e2c92585e40a86c5e11220a8a4900af3cc4508987c49e3cd328cc4468958abb0232905aab6d346731e50bb000d380287004c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a, 0x4e341f20ec0ae1c01306a83906c6503381302a05c0c81b03a07c101047ad0c8fe23e164f19ea3e63891b8b24362bcf305e13426de809b000d3dbc392318f101381c7c82d0380260d5070918ae0660d60505f8190342d40f, 0x3d42bc7123716492c8a1131982f196b7769e34de20600bc8150d905452480f307c4ca4793e121472075331f4010d8520b550264d09cb6d53408d8c0f503cbad5010f152bd05607a590020001e01522a40017101a7800c04a, 0xf88145e1054524808f27c2428e5328cc69ef11c914e318cb5d68bb6cc26c041486a8265ca9d2344db9e519b01000002827038f903e8b44321a83841c2460cc1ac0a0bf0320685a81e1ec410ba3d63f8f982615c164f1912, 0x442754f3b4e29c2e4561d3086d5c9a13964c020003ca12c7305600071c181bc0050e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2496450579e622444d0d85e, 0xf62085d1eb1fc7cc130ae0b278c891ea15e3891b8b2496450898cc178884eba3b69c2e4040ac3a610dab93427262993b9a11210c0038e0c0ddc0286a0e107091827038f901983581417e0640d0b503c3d8820fa2d10c808, 0x3d68643541c2460cc1ac0a0bf0320685a81e1ec7f1121042e8f982615c164f19ea15e3891b8b24964508986014e10da7b92112e3804214010000300a76ee0141381c7c81f45a2190d41c20e1230660d60505f8190342d40f, 0x81417e0640d0b503c3d8fe0e02085d1f304c2b82c9e33d42bcf305e10e8147123716486c5e1124964151492022844c3e2652704793e121472331330a7148884eb96d6a88eca41ec722538c438e08600038027038f903e8b4, 0x496450579e622444d0d85e0f88145e1054524808f27c2428e5329f46ee0206893810ed89a7acb26810db2b4d29004d4881e0c0e38eabc32d48eca7318010000c418a7321800034f04e071f207d1687ad0c86a83848c19835, 0x8190342d40f0f63f88908215c2e8f98593d4178fa34d6c0264398a745e885c91f20868c4218000307d8218000e00983541c2462b81381c7c82d01983581417e0640d0b503c3d8820fa7ad0c8fe174164f51e33e63891b8b2, 0x4e071f20b40fa1c01306a83848c5703306b0282fc0c81a16a0787b1047ad0c8fe174164f19ea3e63891b8b2436178510080868084abcd0100001381c7c828804050066191bb8050fa1a8380261687ad0cc1c2460d60505f, 0x540c600f06400009c0e3e41681f4380260d5070918ae0660d60505f8190342d40f0f6208f5a191fc2e82c9e33d47cc7123716486c579e60bc24de6a0269ad81aa099482290ef8d10c0001a6b606a8265208a43be34421800, 0x4c1aa0e12315c09c0e3e41680cc1ac0a0bf0320685a81e1ec4107d3d68647f0ba0b27a82f1e340a7cc7123716486c5e1124964151492015e7988a1130f89948f27c2428e40e9f46f0d39250d43ae53d1c2d25342e060823, 0x6ac29193a91734e6510b6d170078d19cc0e80d40018a04e071f207d1687ad0c86a83848c1983581417e0640d0b503c3d8fe0e02085d1f304c2b82c9e33d42bcf305e1a221da7a9144275c1d225722eb8f91e552a0e800070, 0x148015aa05d3da0201a83a000ddc1381c7c81f45a2190d41c20e1230660d60505f8190342d40f0f62089c9343d63f8893cd086108300ba3e6098570593c67a8578e246e2c925914226330f305e3e82f0538641a221c1d34f, 0xb278cf51f31c48dc5921b1407404f99f570e3c6d043000170380263d409c0e3e416878c3503782a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c2428e532b5b, 0x15e79889a1b40a2f082a2923c4803e27c2428e5328cc402d65aa22f06274ce6043192ca4a5152630f800f2570b4000b880d3c0060250271a0f90760570e00983541c83632819c0981502e0640d81d03e080823d68647f11f, 0x23c4803e27c2428e5329f46ee4e0439e1678d1c4a3d0130cf82d07242cd65c69ed34ce442e8000b80e83503782a8ec1381c7c81f43802615a2d10c8330d303c3d8fe224208571ea0bc2e8f99f42d44d0f18e246e2c925914, 0xf89f090a394ca7d0f089468ef409a1594125a911a3b5fc190003476926e82f8000b801c380263d409c0e3e416878c3503782a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a29, 0x4320cc34c0f0f62085d0ad1fc7cc7123716486c892217a0114f42920e80002e0070e0098f5027038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e05e20a8a48f120, 0x15a2d10c83782a0cc34c0f0f63f88908215c7a82f0ba3e67d02f95926801cf1a051c48dc5921b17892c82a292402bcf31142261f127a650c8454078742d488d7f23b0c80002e027038f905a07d0e0098f19ea0d40de0a8ae, 0x7c82d0380263c67a83503782a2b83ea190661a60787b1042e8568fe3e63891b8b249617902a1b17844882a292402bcf31142261f1278f31987d03a22169ecf98822b4282600016a476bf83a0000b809c0e3e40fa1a838026, 0x2428e53285d0becf1a69ba124514d69de7221740005c04e071f205f4121f43507004c2b45a21906f0541986981e1ec7f1121042b8f505e1747ccfa15926801cf18af3cc190438984468859f254370d102f8000b801c1381c, 0x4120c9cd09845688c3209b442b402f80003046c32000692e34ef85f000170380263d409c0e3e416878c3503782a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c, 0x27c17c038cc4a8cf1a3894268f411d83a456190a71ed650d642d072074001d93c03581900005c00e09c0e3e40fa1a83802615a2d10c83782a0cc34c0f0f63f88908215c7a82f0ba3e67d0f18bc86a17d2a33c68e4d0ac9df, 0x71a8580905a678d34d59ed79a0e8002210b41680005c6fa698380263d4178f2827038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e1054524789007c4f84851ca65, 0xec1740005c00e1c0131ea04e071f20b43c61a81bc1515c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc0bc4151491e2401f13e121472994fa05d6faef4d31e527c17dbb93810e0e99f349, 0x39cebdd835646257829b360a60002e07004c7a82f027038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e1054524789007c4f84851ca653da8b1e580564c501922ca, 0x67c788c207004c7a81381c7c82d0f186a06f0545707d4320cc34c0f0f62085d0ad1fc7cc7123716492c8a0af3cc44889a1b40a2f02f1054524789007c4f84851ca65274800c6b914587b4039f477e850a705d266dd9a918b, 0xfa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e1054524789007c4f84851ca650744e90018d7227b5163cb00ecf9a4853128885d0a2f0e4868c5b566ded31bb10d39836899bc810a17c0005c, 0x15c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc20a8a48f1200f89f090a394ca7b5163cb00a93c798cc64e5008cb0f1ccba95c8760c80002e07004c7a82f027038f905a1e30d40de0a8ae, 0x4f84851ca650744e90018d7227b5163cb3c401cfa1840be4311034f6ac1904c1336c41c80920f7a0e15d81ce3a26ece39a507c831eabda3921184ea97024001a5b5239c2600005c0e0098f505e04e071f20b43c61a81bc15, 0x244f21e8c46a4850a71cf0be4c8193281fe048003496ea8804c34f0be0002e07004c7a82f027038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e1054524789007c, 0x45862de580234f0c8010000b801c380263d409c0e3e416878c3503782a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c2428e5328cc0744e90018d7227b5163cb, 0xe30c8011a76f21e0010000b81c0131ea0bc8001381c7c82d0f186a06f0545707d4320cc34c0f0f62085d0ad1fc7cc7123716492c8a0af3cc44889a1b40a2f082a2923c4803e27c2428e53293a00e0804581231ae45d81ed, 0x661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c2428e5329f46aed890083a48a70c6c93a400e44c6b907302510b3d044a8be1180a12e0280034b6a473c1d00000e0802d881, 0x3c61a81bc1515c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc0bc4151491e2401f13e1214729944522e790f24a923259a17c0005c00401c380263d409c0e3e416878c3503782a2b83ea19, 0x4e071f20b43c61a81bc1515c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc20a8a48f1200f89f090a394ca4e803b910be635c839812877de821a398dbc320000b81c0131ea04e071f20b4, 0x82a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c2428e5329ed458e41e5b5d696d484a1cf7a08bc3939845c77dab37621a0f1288710001704507004c7a82f200, 0x46e2c92591415e798891134368145e05e20a8a48f1200f89f090a394ca4e90008a0c88b038b4b0747880918d45c0f5ab1af67c3fdbb1840a662d108a50c8000c283d864d001e8000b801c380263d409c0e3e416878c35037, 0x15c1f50c8330d303c3d8821742b47f1f31c48dc5924b69cd5886807436449bc3660787e917a511020004c22e69e804388000b8028010070e0098f5027038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e2, 0xe0098f51e31042e8f98af3cc448570e246e2c92591422686d028bc0bc4151491e2401f13e121198998fa34b07485038b56402434d7bcb67c01440959264279992211f4bec388000b809c0e3e41681c0131e33d41a81bc15, 0xd303c3d8821742b47f1f31c48dc5924b0bc8150d8bc2244151492015e7988a1130f893c798cc4cc7d21a84f2b28249930f6643a47d2f01160002e06467ad380500200e1a81bc1504e071f20ad1681f50c8330d303c3d8fe, 0x16486c5e1124964151492015e7988a1130f8994fa002014191a733d0e26a0a31c3126ce9a7b56428538e7208116de1b335b0787e8b5005522c74109cc45c0080005c69e09c0e3e41681c0131e33d41a81bc1515c1f50c833, 0xd41c0130ad1688641bc150661a60787b1fc448410ae3d41785d1f33e8d399e8043504d0aca09064d119d25835a0100005c00e1c0131ea0bc78c3503782a2b902827038f905a07d4320cc34c0f0f62085d0ad1fc7cc71237, 0x15c8141381c7c82d03ea190661a60787b1042e8568fe3e63891b8b24362f08924b20a8a4900af3cc4508987c49e994fa146170e44d1907792b141b06209c1d5ef8a13a2f40050000b8d3dab098004dde1a80704e071f207d, 0xb88061187004c7a82f1e30d40de0a8ae40a09c0e3e41681f50c8330d303c3d8821742b47f1f31c48dc5921b17844925905452480579e622844c3e265722f349b107084af54888406c0002e4230e0098f505e3c61a81bc15, 0x1d20299380f06c139be9a835ad10050000b90d427c230e0098f505e3c61a81bc1515c8141381c7c82d03ea190661a60787b1042e8568fe3e63891b8b24362f08924b20a8a4900af3cc4508987c4ca4d883abd5da1d427000, 0x6c0d890080a000171bbc3509e01c1381c7c82d0380263c67a83503782a2b83ea190661a60787b1042e8568fe3e63891b8b249617902a1b17844882a292402bcf31142261f1278f31984d0efa09730805a7b56010e6987860, 0xe009c0e3e415a2d03ea190d40de0a8330d303c3d8fe224098f51e31042e8f98af15c3891b8b24964508985e3e80100501207a69db11342b282524004000170380263d4179bbc238650d4050323f069dc5b494a80280000a, 0x386715ae8020000080200f014048050000b8dde1ac320e009c0e3e415a2d03ea190d40de0a8330d303c3d8fe224098f51e31042e8f98af15c3891b8b24964508985e3e80f4d3a016c04d0aca0949003c0005c004dde1ac32, 0x69c00803827038f905a07d0e0098f19ea0d40de0a8ae4320cc34c0f0f62085d0ad1fc7cc7123716486d258b7386434e2b3e87ad35aa3cb44274c9e07245edbc018733984d09c84310a2ac6d2c878e958020000040100534e, 0x82a2b83ea190661a60787b1042e8568fe3e63891b8b2496450579e622444d0da0517817882a2923c4803e27c2428e5328cc69ccf40234f0146b4a433c44203c028726c44d09cb270080021ab5b01e001a6b541480280005c, 0x16486c5e1124964151492022844c3e2652704793e121472028f680703a93cfa16a4468ed1787206ccdd65b623d83e0108b826805548aa403c8fc3a2f31cc10c000720100d80005c00401c380263d409c0e3e416878c35037, 0x821d02a1b178415149200f89949c11e4f84851c80a3da074fa0603d8f35658230842e152023000170078050e0098f505e04e071f20ad1681f50c86a06f0541986981e1ec7f1e31042e8f98af3cc0080208715c81471237, 0x860000234f01e10d10b6586408c191a7100048118000b80080784369e885b293c87a01c1381c7c82d03ea190d41c01bc150661a60787b104f3ca70ad1fc448131ea3c62e8f98af15c3891b8b249645089a147a037c2f1e6, 0x4e071f20ad1681f50c86a06f0541986981e1ec7f07004c7a8f18821747cc579e60bc0080208715c8147123716486c5e1124964151492022844c3e26527001c393d0128cf1a6b6535d0c81934934e138004356b2710e2bcc, 0x6f05403827038f90568b40fa8641986981e1ec7f07004c7a8f18821747cc579e60bc0080208715c8147123716486c5e1124964151492022844c3e26527008c2184e402d344a3d0476d809a0cc67cca11594e0c40002e023, 0x84e04382308613900b6069a251e816a4468ec31031412158020000b809c0e3e40fa1a83802615a2d10c83782a0cc34c0f0f63f88908215c7a82f0ba3e67d09a1595fc1580035469a74db00310b4730398560620002e06a, 0x47299611c352790f4e1b4e7224e90018d720e604a2257a008c0005c00401c380263d4178f186a06f0545720504e071f20b40fa8641986981e1ec410ba15a3f8f98e246e2c90d8bc22492c82a292402bcf31142261f1329f4, 0x67a2ddb33493085a911a3b09a138002003f4de0188000b88040200200e1c0131ea04e071f20b43c61a81bc1515c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc0bc4151491e2401f13e121, 0x15a3f8f98e246e2c925b564a24342d0000b8010010070e0098f5027038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e05e20a8a48f1200f89f090a394ca7d09d139, 0x7c82b45a07d4321a81bc150661a60787b1fc448131ea3c62085d1f315e2b87123716492c8a113434dbce605f6aef208685a2662141e0da69817c0005c04e071f20b40e0098f19ea0d40de0a8ae0fa8641986981e1ec410ba, 0x2661740005c40201c1381c7c81f43507004c2b45a21906f0541986981e1ec7f1121042b8f505e1747ccfa0947a017c24216796731cc1c37901102f8007a008d0080400401d1785f1028b8e636e40e17c0005c4021c01381c, 0xba635c8a2045814ddf81602c0002e023008804380263d41781381c7c82d03e9e30d40de0a8ae4320cc34c0f0f62085d0ad1fc7cc7123716486c1884e0bee40f118400401c890af49645089b4e16ed991623b77e5380b05d, 0x2d488d1d84d0c40002ea2031a17c0037c7206b82e80002d0ca1a83234e201a481216e08c0005c00801c1381c7c82d03e87004c78cf506a06f054572190661a60787b1042e8568fe3e63891b8b2436179008230621382fb90, 0xf89f090a394ca17da186226614dc837c388714f0b91798620029a7740ef50a14e0c8c996513f0a6000250910c80002e027038f903e86a0e0098568b44320de0a8330d303c3d8fe224208571ea0bc2e8f99f4686d24d3824, 0xbc4151491e2401f13e12147299429b4e6cc8b0f687279614c0005c02c010010070e0098f5027038f905a1e30d40de0a8ae0fa8641986981e1ec410ba15a3f8f98e246e2c92591415e798891134368145e05e20a8a48f120, 0x8721361d38587871a1e9c337cd39e624e7b4f640933b08c274ecb8b35819020a9902c0002e01600e1c0131ea04e071f20b43c61a81bc1515c1f50c8330d303c3d8821742b47f1f31c48dc5924b2282bcf311222686d028bc]
private def c_0_3 : List Nat := [0x6ccce4d3b850246ece3b9049cf69ecb5337e08c0005c00800803827038f905a07d0e0098f19ea0d40de0a8ae4320cc34c0f0f62085d0ad1fc7cc7123716486c8905e3e805810023062138298947a05a911a3b0e40261bc38, 0x2263305e00202c049b113901e01499b2700817902a1b20a8a4901e60f89949e1df87a264a308a69c08c0001601e0100100704008e1913c06469e1e88070a6f8091bb49cde40900002cd59a780701e1c9e81d1442f3c10004, 0x266c9c039e640a4151491e2401f13e12147293c79a653e8d39bc3664587b48c89e0e62658795630e11c508020001701381c7c82d03ea190d41c01bc150661a60787b1042e8568fe3e6098f19123d42bc570e246e2c925914, 0x45c8840e3cf3367380300200108c7cb6773ce71b298e0380002e07004c7a82f027038f905a07d3c61a81bc1515c8641986981e1ec410ba15a3f8f98e246e2c90d8040460c4890af496450898cc1780080b0126c44e407805, 0x3b43f85809c0001190424011c000231e24781b80002c0711482300038c66a05038000788041da334820070242fc5a90502c0007707f496048000bf0d63345e0070002cc8900400001c0201669ed58090230042290d099, 0xb8008eb94f470b303d80017e4107186b00832c5a86c0fc7d0360000a63345f8cc0ea000238584ca1c40006209c8e4348000be3c4298192001b8908620000dc238584f817c000532084003e0580003b8270f20082d489853, 0x3101eddf9ed102e0ccb1917ac211ab00f4848b4b78052cc19d9c0670007102ebc572c67c420003746e1d88810001d403a661000003487120001c2e06b2080640113a4008484523a3ae531dfa364581f4000190e21a482007, 0x67ce34ebb9031a695d80850001a43890000e170359040321f40113a40084907b5271c31033b431080261bc3c8750e4338000321c8d3b7f67e628420000d21c4800070b81ac820231001b0158190b011da90022748010938e, 0x706190209cb32ca41dcb840780e41d9be3e4dd94cbda4606282aaaf072000d39aa0130dd264398790e8450000d21c4800070b81ac8206c0560a0370190fa0089d20042483cb52234760803900986ed6e1c43909b0ea1e106, 0x10a0003487120001c2e06b2080644287d0044e9002123aee401c83b114154d508b000ec4dcbba0aa0012a3b40760008006b2081c4038691e20105a8b10b832c1401917c2ccc68023ae1f49d200424d0c4537f67eed0f0bbd, 0xb81ac820530ea01c0c8022748010907d686229a4b3e10a8b0a388b41e1ec99b27388f3039084072e801c80001a5f8458000d21c4800070b81ac8201910a1f40113a40084845b4f67cdb0289a9406629bf88a308eedde1b9, 0x10216cd51ee76219c000190769501037c7186342d8000d21c4800070b81ac820b50080643e8022748010920f0f6d0c450396ec0f045bb40e416c1c8002081c4038691e20105a85c196785de864082a40458001061a438900, 0xe2064012002748483d86779f08e194352783111605b67c8f41907234ecfc3380020001c2e06b0d21c4820194004e8012121888b03d88120cd3d1e9a70b616c0010000e170358190d21c4822002741ec012120fa19c42839, 0x116e389a01e28ec5c4b8003886ac07bbd34e25c0000416a3c42e0cb032009e6a01084809212917928404a0000d80ac1406e032d359e43210a54de696a4468ecd584d77a2440001986a0c83936a10a000349040d617003900, 0x270244f6891000400359040b81a43880712e19c0337710e4e03db3c69a2052a1ed3dc2504c0002001708207100e1a4158190d82c4358830ce0099f1d7678d35b4bcf10e4e0f69e1122019a189412ef30028722cc69c4233f, 0x1227544bc3269e10e11c2484d0a61513c00a5349a0322b2824a9b0e4b0850280346503649c3520680000cc3269e10c24a0106469da38970000648006b2081703487100e19c010971310d49e24c20c6e1a780a3aeda5e7887, 0xd4839891000cf1a69ae0ce0000c9040d6170039000e200833891068ddc439384240d0000190ce008489d569e10d9f43212e0d1b005034e9501a0006c0d1cd38500001b0158160c414c140190ea01c5f8cd0e21ac33802, 0x1e20dc5f1342c461494b2f61856c2625213e000388070ea20c358530320d0011d567cd3c33b544826bda11c33a400dbb939268535942140860192a1b936069df009113e67dbd891000261a689f00079ce834f67cd50d7098, 0xb278c5e2965a0040080000304ac488002001708207100e1d40c8830d614c1a0036ee4e49a00229a7559421469ecf833a126f0d51209c335ed084889f77a6b1e29d06fee3cc519f05e0bc000190561b81405808e1880b06c, 0x5e1250096738ad04d3891108cc520b7f2b6560fc25275c7c9d684c10cc456801025a2801130905e0000c117140000068182e27803507083906c138d07c80ce04c0a81703206c0e81f040410571d88648f9eb1fc7cc130ca, 0xa521938a100006507b77004cf1a09d769ecf821851402210500000d6400388750a61b84005808e1b08203717c3c43101600e1700c8281062d4118340064d1bb9396f0018011d51345350934f67cd9d940430ce850bf805, 0x945c4f000d0301a83841c83609c683e40670260540b8190360740f8202082b8ec43247cf58fe3e6098650593c62f1059ea15e3891b8b2496450898cc4cc8150d85e0708a4fa2012ce4ad070a2000064348710ea01c07a4a, 0x684210c53930140004186b03283c019346ee4e4500a1086804d7005144295a18a00004100c9a7108dfdc71f814b096154278522940000b862eb8521f2858e99d39bd14a0005242b85e2900042e8602900042385602c05800, 0x3aaf3c429536c45a911a3b26856504afe0140000c8023862844ba013ae75442bcf12e001a6b544822840035287a0bc0006b106064388690ea01c37034004ddc019392680bd078a069ad50053593ae53d20b3e6506bc28a3b, 0x1da048798ac00011c67a2a156001a118412e0000c80269e754ebbcf01f0c84283234e1c99f8850000643706c0560a00134f3aa75de79536c45a911a3b26456504afe10a000370190d80ac1403400402a1a93c05e25da79d7, 0x172000158280dc1b0298ac1061d4038191003b414885004d3cea9d779e03c029661221c8d383b692dfc8b1871684dd878b96568a07b2d45da2a4548000302b45c80001a060570b4000560bb0ad15c00180b1a22e2b4000ab, 0x152d889c916172f09c984204261c9ba3e782cad8d2403a2574ac15f78ec20988b90004006585c0d61c4418f12080105a819068928050850628b1bc09728c2a5b111627224c1e291004d3cea9d779ed59041cc45c1091f249, 0xd620c05034004d3c07a4a3ae755e788506225c5cb5277ee38f6884272d885c8001e21c4821000b832c3580416a08c370531060643a8071001b05f0280682144b80a6f00f01880f00ad590400269e754eba4a28c24d16291, 0x83906c6503381302a05c0c81b03a07c101047ad0c8fe23e164f19ea3e63891b8b243692dd838c1184315a2c414c23000019068de0050b9402e40c5bc200c83ddf9cc386f2022355342895d7844000064789040b81a438807, 0x3e63305e0bb174e486fb4c71e62c0d0001765e8bdbbb7746e45d80079e80c0d3854a87199e3b13706a5deb4877e2e8c99c56bc9385d80023e5e0d632b7344680a1475602e80017101a060251e004e341f20ec0ae1c01306a, 0x1d80ce04c0a81703206c0e81f040410573d68647f11f0b27a8f19f31c48dc5924b2282bcf320b22686c2f07c40a2f01c2290de1b53e00c472994461a627c234c6ab4186298582c45ba430553bd5dc5380a81a0340000d11f, 0x3c67a8579e64163891b8b249645089a1b0bc1f1028bc0708a43786d4f80318a1271d2b757d8aa018000069710d50720d97a0768940d01a0005c4251e00300343541c8365e81d8271a0f90979804a8cf1be07618c1c0130ca, 0x3c62f1059ea15e3891b8b2496450898cc4cc8150d85e0708a4fa03b25e6000d0092ee031009672568380600001a060b884a3c01aa0e41b04e341f20571d87ad0c83381302a05c0c81b03a07c101fc1c04111f3e609865059, 0x3aa2690921467cd9c061cc2d488dab84d2c84e48b2541ced49882fa1b270d1423f6b4ac91780c000128f017101a0603541c8365e92a0c60e009c683e40670260540b8190360740f8202082b8ec43247cf58fe3e609865059, 0x1720090080c3ae8e00b87b67cd9c0d1c36a4f189c9d26d8dd0e6006000805e6a41358f20e61b0766068000f1208170039000e214c3602b02c08c4006b1060a03a8ac0c41385f8cd0520645ca0106825c0503100c009e1044, 0xf6cf9b3a92044069a901b272710e2b6c7981c80d0000d620c0cb527964e43936c036000358830d80ac0c83701870ca3b5a2cc69c393227666b00d0000d22d40201b0180000c9041e201c7187e0d620c1a0970140c5bc006, 0x6c6d9c6a9d51bc5ad6fbd06cc18ceb28803edf0c598d75eec0af17524cc042f00003269c3903b088001ad1c338af2c0d8000081c4349041e201c7187e0b832c5a8230d620c0c8060140d1bc03c12e0c45c8023ae53d1c017, 0xcdf0be27c609df212f2d4c18468007c2f89f18277c83b02ba192e47d85695f75aeb8c588c0007cc5c0145521b4003766ee665f0be27c609df20ec0ae7ad0c8333fd02204c0a81703206c0e81f0407f1ff10447cf9b39, 0x4360e11486f4543cc8a0af4863312802a3cc1f13e265472554be9662560c97e82d2e8dd9bb8881846656a05e0da23046b7f34ed0da01aa1ac58cdc352696aa5700a63641009d28811eb34a4acc640194150001bc5ad6f8a6, 0x686d00dc3427786e416b82316635d802a000650cb3db7b86ec1680028e05154814000f85f13e304ef90760574327f8ff8338110260540b8190360740f820208f58fe23e7cc5e82605884451a1e4167d1098ef16492c710bc, 0x1843656a02c0000601502a000f85f13e304ef902b8ec4327f8ff8338110260540b8190360740f820208f58fe23e7cc5e82605884451a1e4167d1098ef16492c8a0af486554be9662560c81515b03cdd9bb9990282b83c1a7, 0x340000c802034019b3bcf3aa018000f10082d415828032188820b11661ac5f0bf19a3902f86e1061b02983412e0185c81b34e244b3005034029bc03c0620082207267cd25bfbb43aa22c52916054050160b400c0017eb07, 0x2b2825883311d43e17d82d0004100c8b900d0d49e02f0047559f1a986508c050340647e0d3b6c6f21e1c2c3e38f0fdc000a00006403435864068191a70e4cfc0d0000500ac3706c00d0d49e02f06854d22a2326456504874, 0xd80ac140190040d05c80686a4f0179c303475d20b3e7bc4180520148af2099159412968030000340b5e781a0000642986e0d80a03a8ac0b011c558120560a43104e17201a1a93c05e70c27834004754051534029150a132, 0xe40038802034ddc43938424068000191e21a48206b0b801c800710040c49d2120340000c806004734ebb3e69f08e19435278028191a76d8950e7b476e816c050002a6804e7b57790f80ef9d073067dbdb973580280006e, 0x1fc82c4111f3e6098650593c67a8578e246e2c925914226604642b601a0000c8710d2410011d7014d9c031cd69edb0e78726e810c9d2000f60bc000191e21a48206b0b801c8007100410c0d831274848168000324103585c, 0x200160238023aecf9a780a05a0684b9a700c735aa9af77a35c4882f38ade002a3829e4d1bbb0e2721ed9404c01a948318770c2cbc068003c0060b880d0e009c683e40ae3b0f5a190d50720d83381302a05c0c81b03a07c10, 0x16220c5986b17c0dc060023aecf9a780639a0280d35535e25dbc02d6ce8e0a782f2cc244391a777adfcd61f801a0c41e0174808494908422c0880a32201a000348712080a0668e402c188358830ea01c1b8be0320ac2f8f1, 0x69e018e680a034d54e2b6e12ede016b6767c8e01883c02e051e09ac7666c1e43e045c95c0b8001e2410020b5032069bc03c062018011cd6aa73d17a2e0b4050000690d80ac140190083c47187e20801c800710b832c5a823, 0x358f05ca04510c6940800a00020c358690e201c3a8190a6008eb80d69e018e680a034d54e28176c04d0a7b77272ca10a07b3861cdaa33e35edb84bb7877a6c04fbe013067dbd8260004105a8041e201c7187e032034011d7, 0xe1b8011d767cd3c051060864f1b3a030a253c0088712e00c42139414ca11d80d0001a4389040d620c3a8070a60105a8f1032008ebb3e69e8e0a780639a0280d3556f070ce280d02ed809a3772721cc3db28428e4d05026, 0x1480ca7a385984e5b600301ca4822bce446304111380a225c0d88409ad85a41af0200021a93c01a0003490403201c2e0710d620c011d767cd3c0520320c8e0a78432780356613827200c018000d21c40c9002081ac41875, 0x40614401bcf0ba19c0337812e62c423b0402671dfb553860400001900a00de7b6c0e42883ea4577e028000192083c4011d769ecf80510600603418810006000118b11962d4020280b84103487100e20c3581900475d9f34f, 0x38a111e10140140000c8030ce018013cf0a280c4080a020210393420aa0ecc41b2366e0ce5996322f61ed1bb0140010185100619c3ea01020efcc52450200000ca030a200de785d0ce028c5010474620393b074a69405000, 0x67e2943c0b422c0b01501a000064370160c41381402900a804a6223476c517d8e902e0000c802014cf8ea8430360401c8c40280000502d020418050000130de1e4388730e80800003200c33806004028ea9cd034d9daa897, 0x4d3ceabcf01ed580334b71c210ceb627346280a0000243b40c8b500800c0100a67cd0cea91079e0500b87234e295da3776ec0f045b4b0340280002b0501ac360531062f85f8cd1c817c0c8620dc410029661221c8d3947, 0x14d3ceabcf01e01521356072de1aab6e07851849a2c5222a5b113922c068b522347673155a2e02a0858e8150000105a86e0a620c0c87500ed89bc00f00a009a79d56ac00c033c2726108c393747ccad2019d0340000c803, 0x674110ceb62734628050000e2064358830ea01c29803004029a79d579e03c02a426acd0c0a0156eed34638a02708b04a07234e51d9fb27266050000040e2410800190b832c3586c0560a0370be1662c4418b5046d0c01802, 0x84600c030020ce4182d9cd6aa6bc0703234ed20070000e24000385c0d64105a86903202842806004034831cd86b0ca118030ce16daa9c5424038a99cf45cf81e425701c0000c80300c0080534f6ac03ceabcf0286c82ab7a, 0x86a2140680e67c19c8305b3f4735aa9c335f0f5a2b5c358018000121da06442c3586400c011d5220f3c0b87206469d9f80e000048768190060080543286a2140733e3aa441e78170e40c8d3b3f0140000c80a01a2161ac32, 0x2c2ccd728c90280001586c0dc1602396230acbc078000d21c45a81d01c000010d11b8d09a09ba014000010d100c000010dc0060000c8f12004100100301401818b77678d3443849140754010000323c40500300c00a11c32, 0x780630170000085f8e419a33c0701603817c02028052188270dc6ee34c68bbd1aea796d02e1cebc80a80017e0640906209c008400ed1c83341585819e11c370dc086015bb8d31a2d55b71c521a6bd7a8f501eef46bae0, 0x576bc8879795ee054000cd17e0641185808e0084006c1620dc5f0f10243b42706e0381880b0281b810c028671a22ddbb8d36f00040a1cd3a4f79aa1ae40259ce29a7662d1c7a95a03c94826015218bc80b9795b4c4494001, 0x27235c0a1cd3a4f79aa16738acc47a81e576a788782e5eebc83d109584af14708e022b240080003208c2986b106160238021003b40906e0c41386e04300a19c688b76ee6e8d790c482d5450b6d40259cd3b472664e5988f5, 0x28cc980880000414c6e0670863445bb7700269d00b606a84cce90140020005f8712004102986b106390668230b011c010800d82c46780e02417c0206209c1b8768191a22dc4d14d0020546e04300a19dbb8d34a8d1dde933, 0xd80ad0a16a65c0540006c0561b8298830d6064400230ea01c2e0cb0d22d4c296200a69c538084285383032e2da0880ab2d53404c098000941980a800004064298830e21ac6e33c6ee345ac8a10a0014d393914e0210a14e, 0x41a43890400e170050d11b8121acb5a360254a43746e66dca92325a604c0006c056188270021003b43701930a5886e33c6ee345790f502204c048246b40421ec3e87ee25c01bc02a79c53b9237c699d5a3104a04400053, 0x700eb4d319238eec1ec19b02c000298830d6850a732602a00082019004345bc0dc6eedfcf38a73f0629c93ad31804c000021da048348710326e0861ba014004688dc0224d0099a70a0021abb610c06c0a436e40e25808800, 0x1da008298830d61c4370190ea2b0558121b8ddcdd01168e4e499b3c218028008d100a04d0a14e02a0588c9462800d99236644226c3b31557e3a809800004370dd33c370028008d16f0ddda72416aa755b69b7724224c6389, 0x7180580010403229cd39f86fe05c001040d21c40385c12a52169016000008820690e201c2e0d11b8d65ad095290b4809800004345bc0dc6ee6e8dc01168e04dacb5a0210f61f43f880e02209bc327109dc3dc8866fc08800, 0x2664e56933c6484fc008000d61c4800022080646e00a00204468b3d3aa268a6b92112de0c63ad02605802a5468ecf00b9f80100d40d000716e30d301700014c3a8070e21ac0c805724059a6817428cb4a300872a69c101a6, 0x252614b12335ac3140d0000040646e0081880400b000002028d388a02031008800208400388020dc0642986b10601c2e069014345bc0dc6ee00408b3d3aa268a6b92112631d681300a0585081a30a69c043c46c21801aa14, 0xdc065188250360003602b17e3340c8cf08e008400282080105a85c1963459e80a2c40046e3771a6de04498c71cde9cfbad114358302e02ae06918099760e5cd304274075d1c0455340680006c0560a00c86e17e3902985f, 0x14e225c92212da88d1d84d01c000010190a61b0588bf19a0106780e1e2170658b51b8044008160c0029bb8d31a2cf40d3923aecf1a6b9a03602612c278530a8059b06ae4ccc500f6f4e81d681e1ac0f94f20c52a0fc07000, 0x501b00385c0e21ac0c8dc01c9519e347002345bc01614e1800d089318de9cf9b83ac7a19e81729e8596900528c0d40b0000040586e3771a2e49cd1d7314d399eb7a3500680000210008c1406e0320040501101c6e040b7a, 0x402288ddbce7b4f64e40130000080c8011a23700725467805809b923ae79d10b3d0e46e00824c01c000010f10e21a48201902c3700725467800468b78112631bd39f75a6e0eb1e867a05ca79f802604c000021e21a43702b, 0x36adb9f019b01c00001019002371bb8d1112829bf1d74422780500000414c6e3770140040722b0ce04c08a016a8d80e9133028004000020a60640080e0a22246e04300a19d159d7014ddd2a3472666280a3a570a748c9b54, 0x9c200768021b810c028011a2de1bba0169a285aa360386434998735ea3d40538e01c754e937e6dc630f91a676066c0dbe06826d0e837b01400029802032371bbb60266d51a68011a2d999ea53298e4de8b7e3a07c80db41, 0x3aa268a6ad101c0003606e0500ac34802208064788cb0b801c020b50e21ac688dc086028d3b4268251449005672598488b6002de0f3b7e112631d69f8760e88d30453d0a616884129aee9a71aa38ae540700003204829862, 0xdc1b0010011a2de06e377086014051a72cc2459c8b601c04444b846fc648ca8133ced340500038ad38e09cb7b4f70dd813000e39bd1aa022000348022084003886b0b801c688dc086028d3b426825144900101cd34e2b4e, 0xdc0640539201c79d1096d0e488d1d80986e1361c00e000008053921b8ddc68b3c69a03804c376b40421c1ad87acf4451d501c000010dc69acf1bb80170864868b7832af640539234e6eda13dc35a72da700e00006415828, 0x80535dd29a69c6a84ab95022000010800460a03701901c22468b78318eb4f3a212da1c911a3b86e1361c013000008070891a2de0c63ad1b8dde1bb590210e21ec3e0366aa203b0711104d344271310cd581000020011828, 0x318eb40800534e598489f86722d9d81a6022e8c070000d21b037028056064010f100e0105a8b10e21ac2e0cb20803868b78318225d68103f0ec0d300534ece4b309116ce89a10dc68251449011014004098453d0a6168841, 0xa0201a8110000080c8dc682345a1433672038053ae8680140401014e8944c9ad6c20d4080000d2008821000e21ac2e0071a2d086e34128a24800b4d7406b5a71d513453568810000008820190560a03706c1a2de007089, 0xd2008388191a2d086e34128a2499c80e014004081de022d34d6b4e6aae64dab6d026894cdbc4794750080003e4e1c098000040646e3411a2d099c80e01429c089ad6b226404225350e18088000040640700a1a2371ad361, 0x13095d74273e50a5c242a32402c523a6858024000020a620c3586e0560a0360190d21c43a80701c0286e3771a22250539a31489c9ea166c0d840294865604400002032038050011b8ddd9c810112829cd38744a04000104, 0x8020b51e214c0c9041a2de06e00a01c04008809036e69c9899318e5dd804240469805a14026d95b30303ae0240006c0560a00c96a446134098000082d47885c196e81cf9d608a7a14d00b0000086e3770230c408001, 0x6ca5b12900b77271cb43a8614038083127b44a8e438f0160000c1300200000c12c01c000010d16f0371bb99232aea0058000042d4020f10b832c048011a2de1c6b85112630e3bb0714ea0d3195716ea43204108c2754c80a, 0xd80a01586e0040640521604000468b781b8ddc05b846fc648ca9d5700f65b334e67a718d43dc010708058000d620c298020dc0ac821000321601b86c17c0a00521600a0810a14e01200468b781b8631d6a3046257912854, 0x7b2f70e3016000008ca814000008c90130001ac38946022000801041260400000900200dbb806016e340718a68ed21b036135a02c000190400380000211202c000020320246e3771a20281000b314d1da43606c26b405000, 0x67aef40b01875a0781009902ee5cd58160000651282000000db2a210340700e81e00017003ad203a000822380380003487129e068000023180600000900c02805b7a71c6a1a433d386005bc0036eee11bf01a026050e5b65, 0xc00c0b34e6b4d5450b6179a0150081e678d95d01ab77a084111b5048db5cc9cc040f28f91d46fc014000193bc0900006b0e250c11000208400480210000641a81e0000640280500002805b7a71c02403378386040089a8, 0x1da048880120001b80c828042084000330ca1483cb020420000c9043f00780002b0d85780b0000dc8c4058000508c0050000120040337801402dc700501ce35c281837ce7dd83a834cea5d01c800a0000500b6f4e3804801, 0xc02801012ed8f3b6569acf1bbb7f67e628033ad01402c0b01e0430ddad43835acf5de9d5024089cf82504c09c1480a0001f871ab60520001482704e000f00a804e000668e41be0980007e0feb18128001e219011000, 0x14048008066f0061c201300601404bb63ced359e1c30206b40a33d02c72dc180a0001c43493e02c0002e00759e050000830d651c098001e283009000006ddc008066f00280c384026051ec80900aed9a735a3966edee00b, 0x2025db1e7006dddbfb3f3140199e9d5740cf1de813044de00c012028058108001961714a0160000105a83e0280005a80408204c000190c002c0000300a00404bb63ced359e3776fecfcc50060166b40533d74075405000, 0x3a86ac113a0794ef4dab6d336eb4f9012028094050001961714a8250002d4020420440000180a00a00404bb63ced350080b6cacf1bbb7f67e628031ad67aef4d582175a088ea0256dc0840001948c0940001913808800005, 0x200e1300900000401c2401200000c3500c00000c3200a00000c23006000018066ee004048056fecfddb18a3cecf1a680a71c755a733d35a0040000300a00404bb63ced359e3776fecfcc50060148040582169cd55e69d5, 0x180300000c06ec7c060000d24d4138000462000115c04c0000119904a0005a82303e07c000f100e088110000b8695062ce0440000ca3c0420003487128a02c001041240280000900c016150090000240300585202400009, 0x180000080c6fc060d2b983bede5b00120180000119a024000018012a6084d28120280880b01f026031a6b60442098138290540b006000032158160000dc8ec1500005088c1480005082413800046200b682600009413027, 0xdc4c809800002034068000026e8d680a016030098163bee61d8024018001b001204ade40b0000060140300c016028d69ba03c69dc2bb0048e54d41be70004c0000300a0180580a35a6e80601e34ee15c69a572a6a0df380, 0x10000090256f20b00000100c08813029054000028060a004812b790520000c83204c0000080d00a0580981f04e77c4cb983866be1eb5d042e34110240440000ca480480002986e07a0880000231c0840002b0d85640f800, 0xdc614178000020181702d04c54c0980c0540bce2808350de9a2015060054000830d64e4180000e21a4a402f0000040302e05c0000c84f05c00003005012030151c5058d1cd3b570106c0d442b85ad105243105a0000c808, 0x38603c0000d00d0f40435d40202000006002014ef81f0260980902501ed140bb8d7346b0e182101e00006b5c87a0840000100a09c0f81305e0900a80000a0040300c0547141682602607c139df73405410b8b05e09006000, 0x34e06c0600f02c715cd02c010e0dd81bc380695d48170000180080904c04c0f8273be055c2bbd71864007a5471a699cc1c5356e5c0c353368681e50127a4f50971d97b603c000194b404800006002054ef82601e05c0439a, 0x1c059ab84b336d7e1582540ef7de99b4380f4816800718e341202d0000040180600a0240600f2a806cd38166ae714d839a02e091bc82541073cd9b7a02e0000102504a0009742b7a8f6cca825000008c782400000c03005, 0x4980bc0c81d0100000c89b0320003588329c0bc000023120b4000190e405c0000300c0140480c01e0b41601b34e059ab80838a6c1cd42b348e0cde1c07b40200000c01e0b00bb4705a0300000301203c1633f77ad212a02d, 0x6014030080180a8e28112a806cd3815734d5c1602d074d10d401100001800808018040131df734e2cd21a57600440002c68e040000010060140300d018020dd1ad0440980f1a7058dfdc6b4d02e0b510b5d386040089a8, 0x1e044020001961714b8110003c44e80f0000105a846008000821e50180000180500c0200d9a702ae640b361402091cd00500000c030050120300401101e0b01481038a06cd3b9a6ae0b4d21b0688e0cd992e41002000001, 0x732e34c802434cd5406b9834603cd5bca77a048dabd425cf48ecbdb002000400232ce03c000470b0cc40680000a0112a00c0000180400101a014080263be54de6b85716e64c81a6018e35cd10635871dc53da7b2050ec804, 0x6f2d21aa9b5346dcc12812026051828100001b01596e02800037182026000141310240001586c2cc04400028122040000050180040438d6c2e641200f0000041600d0000180600105c020028040120980981f04e77de6b85, 0x5a20180000600a0300200101a045c6810760061bc80268ce14079bb02e048d5b530426d0df3736e2f69ec9cf390f3c01000698cecd5812000008cc00200000402b3f0220000600600a0200200101a0241700f020045c6824, 0x140480404a01c00001006008cd80400001000b570020000300100ad180280000c0340280400212c03000008021e68060000080880e00800002808008031c6810718ec1c880a016694013903ae0680e0060040000385c, 0x10024023d30040000180700272000800002009e780100001c048047a401c000040130ac0480001401cee007000020023df0140000380440e02000001004f380180000400c088200040000400102273c0080000e01104008, 0x1004019c0801000008028180040000100c708008000020121a001000]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 746529 129696 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1219 101 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 129696 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
