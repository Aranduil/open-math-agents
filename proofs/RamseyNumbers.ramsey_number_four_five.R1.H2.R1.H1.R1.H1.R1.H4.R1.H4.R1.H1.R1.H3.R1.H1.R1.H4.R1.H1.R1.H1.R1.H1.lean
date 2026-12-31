import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private def cube_s : List (Nat × Bool) := [(43, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x5e2520005e2918005e2910005e2710, 0x5e2828005e2628005e2920005e2720, 0xba0c4010b9882010b906201005e2730, 0x77400000554000000040ba4e501, 0x15d00000dd400000bb400000994, 0xed]
private def sub_c_0_0 : List Nat := [0x7144010e092005518420ac460209a203a87a98625081599c10939e741184055ef051ce0565205610, 0x904b08043]
private def sub_ch_0 : List Nat := sub_c_0_0
private def sub_pt_1 : List Nat := [0x270630000f0630007a24b0007624b, 0x71063000630630003306300047063, 0xc02728b1002d18b1002b18b1002718b, 0x1c00f28b1402728b0c02d28b0c02b28b, 0x4947101401b48b1802d38b1002d38b, 0x5d671000596710005d471000594710, 0x59a7100049a7100059871000498710, 0x5a4710005dc7100059c7100049c710, 0x5aa71000568710005e671000526710, 0x596810005d481000494810005ea710, 0x5dc8100059c81000598810005d6810, 0x568810005e681000526810005a4810, 0x59491000494910005ea810005aa810, 0x49a91000498910005d6910005d4910, 0x526910005a4910005dc9100049c910, 0x5ea910005aa91000568910005e6910, 0x5a0c10004a0c10005a4b10005a4a10, 0x5a4e100059ee10005a4d10005a4c10, 0x5eb31000569310005a5010005a4f10, 0x594618005146180049461800454618, 0x458618005166180049661800456618, 0x3dc6180049a6180045a61800598618, 0x59c6180051c6180049c6180045c618, 0x5a4618005e2618004606180045e618, 0x568618005e66180056661800526618, 0x454818002d4818005ea618005aa618, 0x45681800594818004d481800494818, 0x45a8180045881800516818004d6818, 0x45e8180059c8180045c818004da818, 0x5a0818004608180051e818004de818, 0x5e68180056681800526818005e2818, 0x2d4918005ea818005aa81800568818, 0x594918004d49180049491800454918, 0x516918004d69180049691800456918, 0x55a918004da9180045a91800458918, 0x59c9180055c9180049c9180045c918, 0x5e2918004609180051e9180045e918, 0x5e69180056691800526918005a4918, 0x456a18005ea918005aa91800568918, 0x5a4a180051ea1800516a1800496a18, 0x4a0b1800460b1800566a1800526a18, 0x5aab1800526b18005a4b1800520b18, 0x460c180059ac180055ac180045ac18, 0x526c18005a4c1800560c18004a0c18, 0x45ed18005aac1800568c1800566c18, 0x568d1800566d1800526d18005a4d18, 0x460e180051ee180045ee18005aad18, 0x566e1800526e18005a4e1800520e18, 0x526f18005a4f18005aae1800568e18, 0x5eb31800569318005a501800566f18, 0x5145200049452000454520002d4520, 0x516520004d65200049652000456520, 0x45c5200045a5200045852000596520, 0x5e2520004605200045e5200055c520, 0x5685200056652000526520005a4520, 0x59472000454720005ea520005aa520, 0x45a72000458720004d672000456720, 0x59c720004dc7200049c7200045c720, 0x460720004de7200049e7200045e720, 0x5aa72000526720005a4720005e2720, 0x4d49200049492000454920002d4920, 0x458920004d69200049692000456920, 0x49c9200045c920004da9200045a920, 0x5e2920004609200045e9200059c920, 0x568920005e692000526920005a4920, 0x496a2000456a20005ea920005aa920, 0x460b2000526a20005a4a200049ea20, 0x45ac2000526b20005a4b20004a0b20, 0x526c20005a4c20004a0c2000460c20, 0x5a4d200045ed20005aac2000566c20, 0x45ee20005aad2000566d2000526d20, 0x526e20005a4e2000460e200055ee20, 0x526f20005a4f20005aae2000566e20, 0x494628005eb32000569320005a5020, 0x516628004966280045662800514628, 0x51a6280045a6280059862800458628, 0x45e6280051c6280049c6280045c628, 0x526628005a4628005e262800460628, 0x5ea628005aa62800568628005e6628, 0x4d48280049482800454828002d4828, 0x456828005948280055482800514828, 0x45882800596828004d682800496828, 0x55a8280051a828004da8280045a828, 0x4dc8280049c8280045c8280059a828, 0x45e8280059c8280055c8280051c828, 0x526828005a4828005e282800460828, 0x5aa82800568828005e682800566828, 0x4d6a2800496a2800456a28005ea828, 0x568a2800526a280051ea2800516a28, 0x45ac2800526b2800520b2800460b28, 0x5a0c2800560c2800460c280051ac28, 0x568d2800526d280045ed2800568c28, 0x526e28005a0e2800460e280045ee28, 0x56902800526f28005aae2800568e28, 0x49473000454730005eb32800569328, 0x458730005167300045673000514730, 0x51c7300049c7300045c7300045a730, 0x5a4730005e2730004607300045e730, 0x5aa73000568730005e673000526730, 0x5a4a3000516a3000496a30005ea730, 0x45ac30005a4b30005aaa3000568a30, 0x45ed3000568c30005a4c3000460c30, 0x460e300045ee3000568d30005a4d30, 0x5a5030005a4f3000568e30005a4e30, 0x456a38005eb3300056933000569030, 0x5d6a3800596a38004d6a3800496a38, 0x5e6a3800526a38005e2a38004dea38, 0x5e2b3800460b38005eaa38005aaa38, 0x45ac38005aab38005e6b3800526b38, 0x526c38005e2c3800460c38004dac38, 0x526d38005e2d380045ed38005eac38, 0x45ee38005ead38005aad38005e6d38, 0x5e0e38005a0e3800520e3800460e38, 0x568e38005e6e3800526e38005e2e38, 0x526f38005e2f38005eae38005aae38, 0x5eb33800569338005e3038005e6f38, 0x596a40004d6a4000496a4000456a40, 0x5e2a400059ea400051ea40005d6a40, 0x5eaa40005aaa40005e6a4000526a40, 0x526b40005e2b40005a0b4000460b40, 0x49ac400045ac40005eab40005e6b40, 0x526c40005e2c4000560c4000460c40, 0x526d40005e2d400045ed40005e6c40, 0x5dee400049ee400045ee40005ead40, 0x526e40005e2e40005a0e4000460e40, 0x5e2f40005eae40005aae40005e6e40, 0x569340005e3040005e6f4000526f40, 0x4d6a4800496a4800456a48005eb340, 0x51ea480049ea48005d6a4800516a48, 0x5eaa48005e6a4800526a48005e2a48, 0x45ac48005e6b4800526b48005e2b48, 0x560c4800460c480055ac48004dac48, 0x5e6d48005e2d480045ed48005e2c48, 0x526e48005e2e48005e0e4800460e48, 0x5e6f48005e2f48005eae48005e6e48, 0x5e2b50005eb34800569348005e3048, 0x568b50005e6b5000526b50005a4b50, 0x5a4f50005e2f50005eab50005aab50, 0x568f50005e6f5000566f5000526f50, 0x5eb35000569350005eaf50005aaf50, 0x5e705800527058005a5058005e3058, 0x569358005eb058005ab05800569058, 0x526d60005a4d60005e2d60005eb358, 0x5ead60005aad6000568d6000566d60, 0x5e706000567060005a5060005e3060, 0x569360005eb060005ab06000569060, 0x526f68005a4f68005e2f68005eb360, 0x5eaf68005aaf68005e6f6800566f68, 0x5a4f70005e2f70005eb36800569368, 0x568f70005e6f7000566f7000526f70, 0x5a5070005e3070005eaf70005aaf70, 0x5ab07000569070005e707000527070, 0x569378005eb37000569370005eb070, 0x9906201005eb38000569380005eb378, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620109946201, 0xa188201099882010bd062010b946201, 0x9c4a2010b9882010b1882010a988201, 0xbd0a2010b44a2010ac4a2010a44a201, 0xbd0c2010b44c2010ac4c2010bd8a201, 0xaca22010a4a220109ca22010bd8c201, 0xbc8830109c883010b5222010b4e2201, 0xa1ca301099ca3010bd883010bd08301, 0xbd0a3010bc8a3010b9ca3010a9ca301, 0xb4ce3010ac8e30109c8e3010bd8a301, 0xaa0c40109a0c4010bda83010bd24301, 0xbd0c4010bc8c40109c8c4010ba0c401, 0xbd904010b4d04010ac904010bd8c401, 0xa24e50109a4e5010bda84010bd24401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd8e5010b4ce5010bc8e5010ac8e501, 0xbc925010ac9250109c925010ac52501, 0x9ca25010bd925010bd125010b4d2501, 0xb5225010b4e25010aca25010a4a2501, 0xa25060109a506010bda85010bd24501, 0x9c906010ba506010b2506010aa50601, 0xbd906010b4d06010bc906010ac90601, 0xb4d26010bc926010ac926010b452601, 0x9ca26010bd926010bd126010b512601, 0xb5226010b4e26010aca26010a4a2601, 0x9a50701092507010bda86010bd24601, 0xba507010b2507010aa507010a250701, 0xbc907010ac907010a49070109c90701, 0xbd907010bd107010b5107010b4d0701, 0xb4d27010bc927010ac927010a492701, 0xbda87010bd247010bd927010b512701, 0xb4d28010ac928010a49280109c92801, 0xaca280109ca28010bd928010b512801, 0x9ca29010bda88010b5228010b4e2801, 0xb5229010b4e29010aca29010a4a2901, 0x6a88311062883110bda89010bd24901, 0x72c8311062c83110828831107288311, 0x734831107b083110730831107ac8311, 0x6aca31106a8a3110628a311083c8311, 0x7b163110ac143110ab54311072ca311, 0x728c41106a8c4110628c41107356311, 0x7acc411072cc411062cc4110828c411, 0x73144110734c41107b0c4110730c411, 0x7356411073164110835441107354411, 0x73544190bb144190731441909b9a511, 0xbc144190bb944190bb5441908354419, 0x73564190bb1641907b1641907316419, 0xbb984190bbd64190bb964190bb56419, 0xbc1e4190bc1a4190bb9a4190bbd8419, 0x828e5190728e51906a8e5190628e519, 0x7ace519072ce51906ace519062ce519, 0x7314519083ce5190734e5190730e519, 0xbb5451908354519073545190bb14519, 0xbb16519073165190bc145190bb94519, 0xbb985190bbd65190bb965190bb56519, 0xbc1e5190bc1a5190bb9a5190bbd8519, 0xb3147190ab147190a31471907314719, 0xab547190a3547190835471907354719, 0xb4147190ac147190b3947190ab94719, 0xa3967190735671907b1671907316719, 0xa3987190abd67190b3967190ab96719, 0xac1e7190ab9a7190a39a7190ab98719, 0x82906210729062106a9062106290621, 0x7ad0621072d062106ad0621062d0621, 0x83506210735062107b1062107310621, 0xbb54621073546210bb1462107314621, 0xbb16621073166210bc146210bb94621, 0xbbd66210bb966210bb5662107356621, 0xbc1a6210bb9a6210bbd86210bb98621, 0x73548210ab14821073148210bc1e621, 0xab948210a3948210ab5482108354821, 0xab1682107b16821073168210ac14821, 0xabd68210ab968210ab5682107356821, 0xa39a8210abd88210ab988210a398821, 0x6a92729062927290a41a8210ab9a821, 0x6ad2729062d27290829272907292729, 0x7b127290731272907ad2729072d2729, 0xab14729083d27290835272907352729, 0x73167290ab547290835472907354729, 0x9b967290ab5672909b1672907b16729, 0x73149290ab9a72909b9a7290ab96729, 0xb3949290ab949290ab5492907354929, 0xb3989290735692907b1692907316929, 0x62d28310729283106a9283106292831, 0x731283107ad2831072d283106ad2831, 0x83d2831083528310735283107b12831, 0xab5683109b568310ab1483107314831, 0x8354931073549310ab1493107314931, 0xab9493109b949310b3549310ab54931, 0x7b16931073169310b4149310b394931, 0xb3969310ab9693109b9693107356931, 0xb3989310ab9893109b989310b3d6931, 0x6a92839062928390b39a93109b9a931, 0x6ad2839062d28390829283907292839, 0x7b128390731283907ad2839072d2839, 0x83d283908352839073528390a312839, 0x8354839073548390ab1483907314839, 0x73168390b4148390ab948390ab54839, 0xab56839073568390931683907b16839, 0xac1e8390abd68390ab9683909396839, 0x73549390b3149390ab1493907314939, 0xb3549390ab549390a35493908354939, 0xb4149390ac149390ab949390a394939, 0xab969390ab569390735693907b16939, 0x73149410b41e9390ac1e9390abd6939, 0xab949410ab54941073549410ab14941, 0xa316941073169410ac149410a414941, 0xab969410ab56941073569410ab16941, 0x3a1020ac1e9410a39a9410abd6941, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x649020006c1020004c10200063902, 0x4a1820003a1820006e1020006d102, 0x6a182000621820005a18200052182, 0x531820004b182000431820003b182, 0x4b9820006b182000631820005b182, 0x4c182000639820005b98200053982, 0x6e1820006d182000649820006c182, 0x63a020005ba0200053a020004ba02, 0x53b020004bb020006e2020005c202, 0x6c3020005c30200063b020005bb02, 0x543820004c3820006e30200064b02, 0x6d4020006538200064b820005c382, 0x5a10a0005210a0004a10a0006e502, 0x4a90a0003a90a0006a10a0006210a, 0x6a90a0006290a0005a90a0005290a, 0x6390a0005b90a0005390a0004b90a, 0x6490a0006c10a0005c10a0004c10a, 0x5218a0004a18a0006e10a0006d10a, 0x5b98a0006a18a0006218a0005a18a, 0x4ba0a0006e18a0006d18a0006c18a, 0x5c20a00063a0a0005ba0a00053a0a, 0x6e20a0006d20a00064a0a0006c20a, 0x5c28a0004c28a00063a8a0004ba8a, 0x4c38a0006e28a00064a8a0006c28a, 0x6538a00064b8a0005c38a0005438a, 0x6c2120004c2120006e50a0006d40a, 0x6e2120006d2120006521200064a12, 0x4c29200063a920005ba920004ba92, 0x6d29200064a920006c2920005c292, 0x5c392000543920004c3920006e292, 0x6e5120006d4120006539200064b92, 0x6c21a0005c21a0005421a0004c21a, 0x6e21a0006d21a0006521a00064a1a, 0x6531a00064b1a0006c31a0004c31a, 0x5c39a0004c39a0006e31a0006d31a, 0x6e51a0006d41a0006539a00064b9a, 0x64ba20005c3a2000543a20004c3a2, 0x4bb2a0006e5220006d422000653a2, 0x5c32a00063b2a0005bb2a00053b2a, 0x6d32a0006532a00064b2a0006c32a, 0x64baa0005c3aa0004c3aa0006e32a, 0x4c3b20006e52a0006d42a000653aa, 0x6d43200064bb20005c3b2000543b2, 0x240000000c000000040006e532, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xe4000000cc000000c4000000b4, 0x5940000057400000564000000f4, 0x5d4000005bc000005a40000059c, 0x60c000005fc000005ec000005e4, 0x89c000008940000062c0000061c, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x10740000106c0000105c00001054, 0x10a40000108c000010840000107c, 0x11140000110c00001104000010b4, 0x1154000011440000113c00001124, 0x1184000011740000116c00001164, 0x11ac0000119c000011940000118c, 0x11f4000011e4000011cc000011b4, 0x122c000012240000121c00001214, 0x126c000012640000124c00001234, 0x12940000128c0000127c00001274, 0x12c4000012b4000012ac0000129c, 0x15d000012ec000012dc000012d4, 0x31d000000ee]
private def sub_c_1_0 : List Nat := [0xa6b3593da774fa36141800a6aa0941a84096a080053a3fa0c56ed3b0014d53ca790014e29c84ba740029aa86a720029aa85a700029aa7aa6e0029acf39e60026bcd99b00029a4d69af3626b800a6935a6bcd70014d26b4d6, 0x5f4f8005354f74f53ea8554ea481ea920014d55d2700c0a154304b51cab0c42e7042a8d491791909bd490009af4da6b53c9b336a6dcdc2ac3614cd3d00135e9b5349b261c2f93651d4f0005359ae9ee6ca7d5064d93e800, 0x7a4d8ab000a6b35e9b27b9b2558c393654e4d8005359af4d26b5364f73666d4db9b89c142a86096a0d5faca0f255817a9551cac8768225104055153f5164e06d2972ac0029a00b18ea5d35126a7e0026b5361da0894cad4, 0x1daa39551885c0ba010ab54d49bc8313b2b8af4ab0001363214a0650fcaf55a8009af4d29b4d99b536e9ecdc9ba1e66f28f9be2554900007625480a6b12a0029aa7a568ad4bca830014d5432854f69c03027da78a4a9f03c, 0xa6aa153eaba07a5e551a7d0014d542a860964ecc42753100029ad369aca6476abf50ca1483127310aa86e95c53ebcc17188000af56b18c554001702ac2b84ed5e9880014d66b53650aa1825a842ac4dd41d3ca7aa495fa99, 0x14d69b4d650aa18258d8a793993da839ce4ee742ce4ea61e748dd5b04015015c2aeb046c0009ad4d542a86096b454c9061b03793da7527636000535a6d3594c8ed57ea154304b310ae93e93a0429d56f9062b6af483000, 0x4f49be9e53d5a2afd4c8ed51c26d5298824e9d4c618b5d0360004d7a6d35a9aa8550c12cab0d84de9ea9ed3c5323b5470c857e26e6ccda9b73726ecde20c405359880ca1f95e9880014d54328553ebcc1718800137d43906, 0x1bd3a1472a79d2251560009af4da9a4da9b74f66e28e0f2a1c005354fcb31669a24e00029acd7a6935a9b0d82aca154304b4ea9a832a6b4e04049da7a9b336a6dd3ca7b3714d8791daa38c4000a6b35a9b15650aa18258d8, 0x30e9ed3d2834d8a386e82f2baa89609262aea7d66800a6aa154304b4e0b2968d3c4f69e89dacc0014d66bd36a68ae13d26f9b536c328649b8a583caca0004e89dab55700015c2baa7aad4004d6a6d4d69a0ed50f3993d4e7, 0x2ae571608110014d66bd36a6836142a86096620ab270558b3166a7705ea6c80aa224ca5d35a8412ab466d4dba7aa1e6e53e0441e41e03d52a4d95900b022a2c08800a6aa1141a925240029a536a6aa154304b4e0ab29e05f, 0x510558005354eca154304b4f69e9418dd4ea2546c2c305cbc89b2f326c0029ad3450a0bd408792789c49b00034468d690d800055cae29e12a0029aa8550c12cab0d83109c1562cc59aa6d3b90105ea889329f5240453da7a, 0x4fe9d8809369b536e9e53d9b9375692819bc5595fa9907a3b54702e20a49c830c84de3755d27d2740855eadf2b60440004b4ea9a86c09b5760b96f821316a8d52ad62b20b8004d7a6935a9b4da9b73726ecde9bea1c3c8ed, 0x5ba62c172745d636808a7354c68c6c2d126e41800534128250004d62004040053a54eb629dae6022be57582e5ba56945aa30761f04b04c4e412c005354f00ec0028205a0b8002820220ec08800a6b35e6b53650aa1825811, 0x1360029bd3a048ba0e784b20c0fd0fae40960008301107ebe69c83e20c0017d2e607c0929c9060014de9d0245d008d3c9cf56cab425901128a393604c0764194cae02720c539abd1b462d3a04b00008ce7d3a0494ecad2bd, 0x5e0a627982e0cd3a95f2f15009acad1a29d8add45a7026e3be77a9a4ec001414ee4e00029b4d69d69ac005349e868c005340f21e4005359d0620005369ad39c9c800a6b3989380050408083000a740fd0f840136bdd36101, 0x4ee1994c07f062bb833000a740ec6d2684e61894c07b062bb03d800a6d35876a760014de9d2b6096a355283f136a9d6c2e65f44190f09907cb9d7ba692089d826032076b6cad02e5d812c0026924e4e4c42721901e43f9a3, 0x4a4ec9bace0960029bd3a0969d8330243a00943da6c0be636799a30f29b95e8315e6b74fe0250014e81fae443c87d7d26e0014d02f85f0009d812a770f600025a76a6f4e946aa507e26d7d21e1320f934a6e2081ec26272, 0x4e21301d9792f49e55903e57a0c8188305e69c40004b59eb40d14d804a9b138a761bcb614c15d4e20029aa7e4f0000c6ac50229c8002f45eabd90f18d0014d53f8660013601284b2f25e95aab92764dd6704b0013615a2b7, 0x59e6893c2710f22516c2bf0c6629459792f49e55903e57a0c4182f306000025acf5a06893c2720cd36012a714f44041da6c2f21013cabd0640c4182f34e20016827259e68880a784d81313d000096b3d681a24f019a6c025, 0x5b8bdc4c02043ea997401306257137aa50fc73d4a0ed0014d95ead602604c005359f6628005349f819800030a7a0942597a2793a55b83b1284049da6c5323601e82f57618c001273104e4258009b13cc2582534619968272, 0x2000017d2f90229c4000300c6a382f8940cc634c50110f2bdd4c8982069a0802f8078400000300c6a384a18d022bdc4c05f0cc6283ca992069a01ea1f5009f29c93a1daa95622e0318400005369aca0816a995843b48028e, 0x76add362990980bcaea751baa894e92626ea7d609574f40001853c50ea653c0000604f139000a6c4f27c93c0014da9acfa278000802a75b09c69e8252f44f15b83b276b49658d82740453cae3078a8d5d82105eba140906, 0x4fc5e81dab70980f53aaa31baa886e279042a90822bd4fe575502780005706e2b54fe0029e8252f4add6c15d530af46e8de54441138a7e000a643ca8e4f49ec00030a7a12e748254f44046f2bf5305753d000a7a094bd2b4, 0x50c49c129393113a935cec510a9cbd15d56e0ed4c2f01bc55d3baf105e378002829daa20004d69f0a18004d69eea14005349eca10005359eaa0c0028e4f4a0400030a7817c25a8e9d29f880a7b0000c13c0254f617d4726c, 0x57eb2c1f0994ec1e534a7752c410190655300900053aa7b4f26c0240f6ba143a8e54e73c11a995c02513702e0626356e2c202204d722802060f44c2680460029b4dc2720026bcda24e001390300beafc3ca83314a1033285, 0x1bc250ab80007c6283327b202a046f09b0000c13c27b5023783c89431b3a40884b5f0bde9ea1e2062615ea6807a0f14027ca723b579ae02b67f0122a553e9d47803e0000966c1279b64e69ed3ca7408d46aa507e26d7d2a7, 0x5f00453700030e6214ca6900026d3b18800026c1815730e0029b1872ae0008003e1360013903007ca0cc52840cca154302513655d4726c4fc5e81dab707a13151a751baa886e279042a90822bd2ba5715003e0000f8c5066, 0xa6e9be6c53d2ac1f463a875223654c1d01e0a501880018ea95549051324197d2bc5aaa510f989576a600015d2b8a4549000a714e41e83c5f4a20000302ae9d94ca774eaa601928100061cc42774f6000c6af70229e00018d, 0x5300b93e800504b65558205300001226f54a25d490000609d8aba9d502a643e8dd022a1d440000600941226f2ac25c6caaf50e000182762aea754ca77596a215f21f57a0c8ae2754de0c43f07d0000b8feaef0f20c54b292, 0x9b64e43cd3d0489bd692b55224e14d2bd20aa6d38ac843ea7800099208a254d8003fa1f961a9a000374bcab5510000182762aea7569281532a2d51a8856aaad5b8f0a7a49e6d9390f2a486e2890c225938a1f4faaf4feac3, 0x9b64e43c8244dea054b89724ca88782945ba1f84b80006055d3b29918e25d44abd1b47f54b8970000c1409574eca656929d4faa2012d3d2aca786cab92701f40890555e9f4002c80fa1f4000302ae9d94ca8153aa2012927, 0x2ad36c9c87912ea6d38a1fa7cb50ac2bc2709cc932a21b2415720f01dcaa44b80006055d3b2992f209493cdb2721e69e8244de9f540aa512e4e16893751e181452961e031d4a0970000c0aba76532af4fead42f2a9412927, 0xa7cb51340db2b4a41452b90164dd6880b0014d00580b0001e43e1a35066293426d9e6a10330db278a1412a861b6000181574eca653ba7352e0bd56000060a2012d3d2acae46caa70000c1409574eca653b97904a09137927, 0x4a49e6d9390f209137a814eea886d2ac270b443029518e9a29f02f1b6a7d5e87e0fe0001827d50255d3b2994ee25d53aa224c02c6dabd0647f54f95c4de1fc3f28a0160008221f4e236c000304ec55d4caa754449956277, 0x24e55a6d9390f2a443f89753626938aa643e3c07753e5a94e0fe8db01600154adb1b20b95aaed5d85606d8000609f405ab52f20969e9574eca6493cdb2721e54887f0489bd40abd54a7f43f0f05ba25c000302ae9d94c979, 0x22bb44b80018ea4144a961b81f9492dd1e04f0001fd546a2d3889612e9bd490c81e0b754b07e12e000182a30fe374aeaab56eacc781560223b97109700087d0f2710fe0001827d50255d3b2994ee02d5a97904a09137d3d, 0x1fd440dd20aac44b800060a04aba765329dc05a8b5461fd5e8323fa25d5112653e9fd378c80fca280580006055d3b299016a8c3fabd3fa9dc1928b50225c1e898a709e89e26f1baad555a981b856c7810605ca2571096, 0x4ee9b5458224fa001511264fea7cd18004f626d3480b0454e14093c57a7f577af105c568000304e49d94198a50819942a8604a0ec4b97a544320820944e24f0000302ae9d84baa253a4986e2ac4d0ad5482b90c24dd688c8, 0x2ae9d93bd3e0794e50f29905eb49658d85864e80882e56abacae2b20000c0801574ec9de9e8252f4adc1d93ba7cb481e13a4f2ab400269136620ad0790167414087f57aa94fe9a35103753eab512c37144a980000c0aba76, 0x4e2400aba765329dc26022a7c0bd0f27404a9bd529279b64e43ca8b5a436032297512408178000ca6314b29412ca2c000304e2400aba764ef4f81e29905e088262b25944ed3a2b51b8408bca6a52ea2c312740000c138900, 0x55a400aba765320941226f24f36c9c87943cb2832a9c5a2a294b29126e31d5ca6d4d0038070009ac03807000060400aba7653209493cdb2721e41226f05e9c556ad25963603227352ca41448da13440952aa33a087800030, 0x2b29ae762709e04181fa6a0c8a414607c0263bc4d29401c000181570f60fd6b03f000a0a78a740000c00702fa709c5569002ae9d94ca775704ed4e2b5566370bcab724f36c9c8795221953502307e0c96b21e0000c017a71, 0xc00706320055d3b2995a43614e93a56aae46e8d92ac2542593657cb0e749fd1280fd4826a0c80bc0003020055d3b2994e2ab417d3801c879692cb1b0a749d0114e6ad55c98d58f3c86e8d94e8559508950960ed61cea, 0x53208c129279b64e43c9560489bc070635a4a70328da514a455c80c0180026b00c0180001800e20055d3b27707b4f817800060038319002ae9d94ca7705eae09da9c56a370bcab724f36c9c879522195350230800c96b023, 0x600fd392832b4a1011a8504aa18200004d26204d8664dc9e0c52980f208c0602412c9bd44862204ab01f8000600bc801574eca641182524f36c9c8790489bc070634fa9a006064520a246d00c0000c017a682009f4aba76, 0x2b41e53d01112aac0778001369ec1826930e6200880b0454e0e82810f8414ab2bd54ab886c9fd1dcad55dae91b856c1729c5bc6244a8001369ec058225020941da880f80004da6931002ce82815444115eaa53fa68c32000, 0x2b29a4c400b0449e9408c857a7f4d1a1e0004ec1f8942b20004da6930e9c4072810165694c0643a01e477a7a2744ec001885663755293627400012cd824f36c9cd3c5321e41226f596be84ca8952c41032a7526c00134987, 0x489bc12cd824f36c9ca6a4d74f69e2684e631d4828952aa5a704e1012625382e55624195480d9c4a749b8090013580680d0004e0c4aa44e00029e4d8592b44048090014d0048090014da6f26b0014da6ea6a00061d3d89b, 0x9faa29104258688e945000a4343a39c5e474a28005009fc9d0001873105654ea8a43c08c328244de8780027b1360c1349882b2a894080b24c7401126843c09552a8d18e55806a1e000a354d87f512a589309a01203400538, 0x14a620ab2000ac15945c4be9825fa615600011aa3646f2395900048a91923ca4560002612a146eab4004c28c491d508004bc8d12245a488002684d24cea5c004ca996a314a0004c89966728c0008e920c3b51600290d0e, 0x49e8a22222a0008a916c3788893525ca74540029b1b03600029b1b736e0001180c134a494900006008c1226f20055d3b29904a49e6d9390f203063a960ca03831a9005e18939a891b4a8d641d0134a944d0004c696654ab4, 0x8b10de30a224931c9194694852483ca7a502089032b6190a354da71412ae1030003ce845f1ab80009a44d9885245683ca8157aa94d1a881ba9f55a8dc5122fc508c76aaad80018d022be17b87f43081a032060008aa19449, 0x135a9b0df1be0029b17b2f60013d98713662134a8a9fa88290d0e5168ea1da74a0741282aad48930269a64982ac266a94a454969352756492e2222d8729354ba2a4b92a4db9d0524568ef9b038e79dfa1f597108d1f228, 0x974f476a7c5e6b80ad9fc048a954fa751e00f0000302aeafd61000061438c00e32f637d3b1aa36edc95f8009ad4d8718e30014d8c01800009d8dd8e4302dd15d000a6c604c08009ad4d8720e40014d8dd9bb0014d8d51aa, 0x14d8d203c000b0810900042000182c2078a3a9e8250965ea74ab70769f880a6c0980f53aaa31baa886e279042a90822bd2ba571500210000c02fabf1bc2503318d9d2628088795eebe14ca1f13040d5ea6807a0f140539, 0x23ec94668000604013b15704609137a9904a49e6d9390f203063a960caa74178624e6a25c13f41283a25ecbc240270004d6a6c3944a0006ccee8330810013587c8660013586685f0014d0408540014d04e04c0014d02a04b, 0x2ac0867e83c1be7d4f9cbc9721cc8fb1e098cd59285f1bc000181004ec55c118244dea64129279b64e43c80c18ea5832a9d2ac6a81097b9fa0f06fd21a1d095b904b3284b58f84c0a8cd4a205f10278c4e1f53e72f25c873, 0x1a40026b1101bc0026b0f819a0001802304a49e6d93920055d3b299354084bdcfd07837e90d0e19a8e8f3c346ca12c968de1381b0a23351380029a06c0d8000181004ec55c118244dea64129279b64e43c80c18ea5832a9d, 0x2721e4060c752c1954e9563ea7ce5e4b90e647d940f9000e35fb8941d12f65e1201f0000180212f73f41e50e7367f842b350961bddc8ed0014d03786f0014d042885000158383661ca0029a0700e00029a0560ac0026b0d2, 0x328ca5b31eb138000180212f73f41e3b97c67f87c8000604013b15704609137a9904a49e6d9390f203063a960caa74178624e6a2407063a4343a7e86f3c679d9ec251f01307c8f80000c0802762ae08c1226f53209493cdb, 0xc08015704609137a7653209493cdb2721e4060c752c1956900e0c6a40178624e6a246d538a425ec6f9aa5740867e83ca1c87c812a53a062d559065c20457c2be05cb644e0cd1bc348728ed2885782f8f87c63e442a09, 0x1fa000181574eca64d517b1bf486871e33d63e5ba1941f00029a00a014000181004ec55d4c80e0c608c128244de49cab4db2721e41780c18e1894828952c9cc6d0655a4a744d21f204271528d93a062d57aa80223b97289c, 0x4faa2430ac3522aec4b15b5da0456300a51eb897518d4e2ab0ab5212f637cd52ba9fa0f2870cd1bc348728ed2885782f8f86cc6507c86f3cf0959e84c0a83f5c6bf712839873cb91fa000fb9f397653dd82199782407eb28, 0x762858753cc528656828ea0007bdfab8b1d43a8003f4704250730e797240c004d61a634c002996e8d98f5901000a65b2b723ce400000302ae9d94c89c57a02ce82a52ba9dc112813fa68d4403b24f36c9c8791baad46e29c, 0x5327f4d1a8807617caf1279b64e4a25211baad46e0795129f54e061576258adaed0226346f97b3554387e900328404330d32bab0d48ac6014a3d712ea4e2ab0ab0210789d281d040e078cf5c34876d002a1033ee7ce5d94f, 0xa422714080b3a0a953b2bd2aea64fe9a31baad46e277044a201d9279b64e43ca894faa7030abb12c56d7681131a37cbd9aaa1c3f4801942021995d4fd078510753ba7c87f8750000613f4aba764ee2700582250274152abd, 0x73812c9688566a3f400030138a04059d054a9d95e9575327f4d18dd56a3713b8225100ec93cdb2721e544a7d5381855d8962b7484bd8df354ae810cfd0794397681131a3f48004b3284b4808d30cc3a99ab9c10a3a800030, 0x794387e8e52024bcca336200214668d27363f400030138a04059d054a9d95e9575327f4d18dd56a3713b8225100ec93cdb2721e544a7d5381855d8962b74e07502e5d40457c5212f637cd52ba0433f41e50e1a637833100, 0x1f823994110000e35fb8e81ce410000941cf2f0738009ad4d80780f0000c04e28101674152a7657a55d4c9fd3463755a8dc4ee0894403b24f36c9c8795129f54e061576258add381d40b9750115f1484bd8df354ae810cfd, 0x9b64e4a227d1baad46e07951231cab29c0c2ab0adabb12d4e07502e5d40455300f526be16015da425ec6f9aa5740f2871940ac400668de1a43e07c86f3cf0959e84c0a8410fb9f3976441d83c926616a5eb5b6503a07c000, 0x1e0029a0590b2000390739792f4e317a0003a0738e70000867e83c6b2410390739792f45f95c0014d0390720000867e83ca43439fa3f73c6410000309fa55d3b27713802c112813a0a955ea993fa68d4403b1fa17caf127, 0x2ae6a93b89c016089409d054aaf54c9fd346a201d9279b64e6908f82023788004b9fa3f42f9444fa3755a8dc0f2a24639565381855615b57625a9c0ea05cba808aa601ea4d602d52baa455d15c1cec94bd3670b61682ccba, 0x454e0e8281a425ec6f9aa574a667e83ca1caf5529fd2ba68d440dd4fa0ed5a9271b856e6da9c2721e5448615762587502e5d40457c0fd2885787c1011a63783310009603c2608563ef911d07068003c00030a1c37cbda76, 0x5ab5c100000613f42609c2ae9d94c8794f403d3b80b044741409aa0420f06fd0e04aa34ab29b4e203463a6824ca8882af810aae18f8cd1a43b59e95e0980001850e0961bc1d8f91120029a089076000181574ec9dc4e00b, 0x5444169c27d0fea71382bb3fa36c100ee5aea99538125d436547ac15f0224262c8354084bdcfd07837e90d0e7c63e4ff02d328204809eb1bc19a1a1033ea7ce5e4b933a47de5b2511c39c004d61ea0b40028204008000020, 0x84acd4af05f67a150409940ac4006f0ea1eafdc731c71f12e473800a6c7147c0003ea7ce5e4b923e3d4003287081c8facbc972674883c91d40001800f2ae9d94c879138a04059d04ee0893d0c851aa6c1295601a31d34126, 0x33a239e58120000c0079574eca643c89c50202ce82770449e86428d536094ab00d18e9a0932a220b4e13e87f5389c15d9fd1b6080772d754ca9c092ea1b2a3d60af8112131645212f637cd52ba0433f41e50e1ce78cf3948, 0x5326a81097b9fa0f06fd21a1c1e53d0c804aa34ab29b01a9c463a7d4d04995129c20a9c1642f8576224fe84c1b63b8102a65aeb05538d9024a3d750e741884466c25200c7cca12d0a8cd44085f3c640cfa9f31eb2f25cb25, 0x2f637e874fd4ec55cd5277532a04059d004403c9e0790249e8361df19009546956288a6c06a7118e9a0932a220abe0108ed1a44b48000f0000c14c8794220ec66b442004b41080006003c3f9574ec9dc4e00b0454e0e8281, 0x98134d324c15613354a522a4b49a93ab249711116c3949b0dd1445852e6dcd822a4b92a4e3bf43ea818079a9356fd4eb9ef0241fd5eaa5346a206ea7d56a370ada895aa258090005d8ba4088120002700783e01e0001809c, 0x8888b61ca4d5680480580e0460bc0609a04a0929c0982ac9bc1083e18e3154aa9618c1954e92324ac14090005041241f000504128108004d226cc450e3a0a48ad1e79fa77c3ca8151488290a3a87691145a74a0741282aad, 0x165694c0643a01e53c27a0943bc9d04c00026d34cfd3be6c290a090921280009b4d26ecf5a137c81240009b0609a4c41879fa88290d0ea45496935274e940e8228a474a2e1dd05528a5d224d3980ab5324cd982ac15924b, 0x1ce000108c624ac144e000972224448009772e93108900026d348f83e685df284c00013138a6e094128002720601294195a50808d4282550c1280009b31013007023018268120961309bd44862204ab0260001369a4c3a81, 0x1ea0004da691f07cdfb8ed0012f25ea621d40001809b4d2620c3cfd4406c14552101c08c1780c1340941253813049cab26f07d36c310c7272ab144a9552c77c810c30caa7491a6e41213044a549781261da3152e9784e4d3, 0x3be049101b0a4343a91525a4d49d3a503a08a2938a6e41213024889876ac92a2314963aa5e4bda0a3d6394b84bd3012ba559383e512c328468f87e8008e31711f0f900026d34cfd3be880d828aa43112199bb3d695076889, 0x1faa613c0f50c83bd598dd54a4d8320001369a67e8e72b477c0922036148687522a4b49a93a74a074114520909812444c3b56495118a4b1d52f25ed051eb1ca5c25e98095d2ac9c1f28961942347c3d40009b4d33f47395a, 0x1de0029b1ce0c80029b1cb09400290d0e9fa9d281d045148800904a8768c682a940c93303cccd4c930930a378b891a5249d1ce3e52bc438428a409000490926520e700141661879000620c3a6913639d4080b2b47403ca7a, 0x5428d880800876401239012000012346e94839d1b0f984310d1490100117211a361fb23a37a2449910c800004728e2470fd0004ec1fd051de3d4000304e48750d8ef5065694202350a095430ef00026d3484a0c87ecfc3ec, 0x86f28e16a4245f13e852212ae00128a529704f0000e79364e8001368b891873c9b26c0011b0fd90c4d800110a0b42088000a0f42488000a2d4608180087604a90d0e9fa9d281d045154143cccc99a9926126120095e32487, 0x26d08d12c4485c8ee8d42b26c000ad1362745709b0002b90c8aea3f9705700043247e8fa224a348513e852212ba00112c44477468ae4592b800117a248da9221515c0003f64315a0013189b45c8e24e91fc779711109e0f9, 0x9451f4308df1b51115e0011c6192252ba0022e42344a570001572306658b95a000a0823157000a082404800004a90d0e202a2e324fda45496935275650ee87d11a254513a503a08a2931a5e4af31a66506206440ab95a, 0x1df3304d00b39a7414525b1124da5e53ea7012140ccd4c819290d0e9fb48a92d26a4eac812aa551a55806a9b18e9f534126544a708291f4e0aed641fd3f436dfe0204c2b04ce95a8ee5e8c5000971110ae15d47c57a1697a, 0x1674152abd3fa68d4427d1baad46e29c512184ada9807b4e1632c00220b97698d0011dcbd17a0009ecc389b2b29a4c453e134a053d18a190af4fe9a35103755881112aab8c50004f60fc9d8302b226cc39884d30ec09464, 0x5309e95e9d039a7f552c0e3469843e2881ba400ab27d56aa448f8dc2b6a71448c70c25e8ab91831a5696182e5d4046079065266905ab04200000448be9792f45f9a400047c2415a33a5680013b4f6564c3a6931026d4087f, 0x4de0300709a13031d4b0655a462d4e86255818d482891b44081295650eb85558ee01c0001f93b4f60c13489b30e564c443b51496c449369780f69c04802519077ccc4381fe66a6443a19290d0e9fb48a92d26a4eac94080b, 0x43b486874fda45496935275646283f83d4394e02410004603149025048740ab26f01c18863811558a254aa962042f832ad253aa695f18b23e0b9729065b27ea0fa612f455c8c0b56082600003031061c4da69016a4811824, 0x8b10ac8025b26c5e930a5a9842600025e4af3009b0004502252a0ea978570aea5e2788fa1bcaf9488bd2124689e400002690810ec808983f62600003f4f64ec1809b2b2620c3a6987604a320ef99b3313228a4b64da5e089, 0xa1c79cdbcfd07803dfa1d118a000182692b208c1780c04a0929c1564de0f8918c718aa554b09c1380004da690800fc9d8f83e685df3900001486874fda45496935275650ec09274a07411454641eaa504c24b8ef2e222228, 0x978978ae93c86f2f514458970f9d0cd3e134a0405a7a0f8740ab0c57da1a0e893e7e8384bd17e190035468b86804bca48d36d43140009b4d202ce82bd56c7f4bf000a6c5f8bd0009ad4d8708e10014d03406800026d34840, 0x2b226cc398804474152a8d0fe03482a9b57631c04a7d24c9c14e0090000fc9da7b30e9a44d9882b20c020521a1c261459019fa9d281d04a0aa5291525a4d49d5924b8890ec094775146dd089e72002252a0ea2b891e6122d, 0x52948a92d26a4eac925c4487604a3ba8a36e844f39001129507515c48f30916cbc4bc5749e43798134e5ea288b0a5c4e2810169e83e02238e558629f5012321440dd57a5f93eab5356370ada9c512b54308965762600027b, 0x354814628129fb04066b8220ee299386c20e0026b10720e00007d0e0de0edef90100026c1f93b0809a4dba113cef7c628004d226cf98f842ef844e0000804ec1fa7b0609a44d9872b262290d0e130a2c80cfd4e940e82505, 0x1860f8ab1230c6a406d2a81b249e6da6a4d738270ce2a421bcf19486070481520c770f70990630009a44d93b0800fd029aa3b14868710120e78ca44120cc831c2397194328004d61943280013b1369a41f9882b2102871d8, 0x24018e0810707618c0021e4d261cc41591364ec1804007f438118255142690ca923a00be9c00e0220913780c18ea5832abe05ca24312ac204b48c5ae520cb64fa9d840a6a84e089024316322275289525e92019460071a95, 0x4d204a871d835481462c6444ea292b86399818c000402769a4c39882b226c1fa8a52474017d3801c044118244de03063a960caaf817289134189561025a462d729065b27d50c812a1c760d520518b19113a941382252a4bd, 0x20aa344cac818e9c13e9010004ec1f89b0800c13495943c2600950e3b06a9028c58c889d4a28a1382241182f018094125382ac9bc63a9552c18e5e2540902f88fccc99a8ae1824c96f2e0ab91816ac10650002760fc4d840, 0x530634ad2c305cba808aa620ca4cd20b560841c000304f6564c426913687805822a701f0ab1d0502a95468090fe034829015367f46395a4fab046d82020e0013da6906061cc4159136b484d07c2ac02ce827a5034f86400d, 0x88068c0009b18e741288b6378d8cc500096f2e12595a0000c13d89b4d261cac98843c02c115380f8558e827a502a5044cbc4a81208fccc99a8ae1824c96f2e0ab91820e321440dd57a9f55aa913fa370ada9c51231c30abb, 0x44ea514509c19441d2bccc2b42252a4bd01671d318223a09e940d219fb48a92d26a4e321440dd57a9f55a9fd1b856d4e28917e1855da98432b56032303150dd2f25d9ab350d1a4b8ef1091915c2bb1ad1f24294862800529, 0x202a6cfe9f518efc93ea301b63b8102a65cab055399f2e87147c9cb49668d289bc2deebc4c0008ef0cd129cb00087a51ca435244ccb31638a001410453520013d83f0808784da6930e564c413b13004a871d835481462c64, 0x7e4ed099070009a4201eb1940002013b07e9ec1815931026d34a1e025486874fda4549693527514260ec1aa40a270448c58c889d4a0ca50202c3e1d004455a9c1074c695ce3ccc2469501f4bd2b462952a8d0121fc06905, 0x7ccab1fa0009a4181562ac0001287c0467cc0021e0f81f0004538ab151179ef001220e71eb00122a44a3839c0029089819441cc528a1f068cddbea3960009d83f42e6ec000404d27ccd18001363e07c0001366ecc5000, 0x57c630c600013602c0580007b4e10e0004380f41e8002769ec1e83d00026cc3a7ba7c870002693b4768004328729810b8001366dcdb8002760fd08a110009a4201e7426000fe1fa56aae46ca060008786c8d90007ce9e9fc, 0x91378240008784ba4d0008780480900089ce82924543711ba440000f406aa546e000ac98801a0340009b5028a8001882b2a2513800136740e8000438038c601105c8816c906440000dba117fe8800000b01ca4808ad7, 0x4804021dc733b488e2d4604528ae644ce99e9152a4be440741222924540252697e4e47193a80040ca493626e5aca94bc95b4e2fa430a985769c80009b4fa9c40018830ea71370003f48181e80b4888a86e1260489a063a6c, 0x99133933a542b51f12923295b3452586443b0fc8398a8025680013b07e8750e8001361903200085d27515a770010ca11a3e4ec001230e79429d6908984749d4002063f491873ca118a91d09a1136f0913042c8ae8bd0bc47, 0x43c3b8770002b2a593e000046030120c74f2000fd29280c8a805a4d0129e00003f2761004e09c0014844c1d819441cc53e046c000202693b07600028a8af15917a4684885d300e794917a12a7648a88e3046c4529dd15a36, 0x4c09d61715a4608da2389c1f06eced2782b4000fd21c4f07400580e318b501180c4f20441707f04889d3e2d90c41943f0ee4fab013f013020b953c00007e040080009ac0400800006004c0980030eb493f000136ab13e800, 0xa2f465430001586d9a92850014d8db1b60014d0560ac0000fc1da840014d0548a90005659ea830001009f13e0013f53a2810009d42a00f5000029089819441cc50544eaf802a00007e1502a0000801a13a80048c39e1242c, 0x93692d4f8008bd19129a9c0014844c2965320008398a800a58004578ac8bd470003e67f27ed0ea4226287a805028d91d0ca20e62a88d0385cf828950427d451cc1685062a54239750b3494324250ea240051a856a1c00505]
private def sub_c_1_1 : List Nat := [0xfc2013b0981300003f276825048004d2100ef9df00026cd81b00014861ac2f4b690518c5e55800140cffa02a90002998ad15d2924052d0be59cb547e39e1729f44718114a2b540a84004ce99e92d500008c8a7115a94, 0x55e0022d4604c498d2b2294572fa624cf4a8958004a093d27d242b20006dd08bfd56000150a998ac7be91c2f87e8fc73ca1a04a915652587749a9452955a6dd08bfd55e0011f8e7948a7d1f22336077d04c5a09898a55aad, 0x8d895a4423253e0009e4b847cad237a624c724d5f00044688a36ab40005694ca8e872abd50c4d8ad15cf7a49561441594294848fe19cb847c95911a228e72362dc614b08a662495a4119a88d13a2896c81caea3747e8ed1e, 0x2b4a654743954315a2ba9f112ab62425c560abd5f23f1cf2912b23e44688a3b29f0011121723f55e0028742055a000ad29951d0e550c4d53f0d21da5b53e000ad29951d0e550c568aeabd5f23f1cf0925223e96eab54fa23, 0x4dcb240003f114b2000534114228000400e0b1c000300acb140003f588b10000d31c8199d0ac40001910ebe2584000760ff7c4afc0003f1fe3fc004d61fe3fc004d6a6c3b0760000807c4f88000801c839000080538a7000, 0x59aac1648001cf292302764528ae5c4b7540b34001f3588b25648003f87cd64aca5964bc2f2cc592000c4187700b30000300bc178005340bc1780003025e4bc00159310cbd658002b2d296500040cb1563ac870aee866129, 0x10d212a405920001fa1542a0001f8fb1f60026b0fb1f60001f88d11a0029a08d11a000ad29951d0e626aa153f11d64c3487696d4f8003e6a654727888ea862b4573b4271f0c7329c1c8f8a23732afd612c987e8fc73ca1, 0xc036000159520a400015952aa54004568ae58d680000604c49880059c9ad670000809ad3580059c9a9670000809a93500059c7cd67ace0000c26dacf0007cd66ace0000c093acd0000c0c31860014d8c31860009a4ea9d5, 0x59d15a2b9ef58a4bda8b3a73053898ad04e228513a951981a569069000870f7a2752a9f1482449c02800580e9c31581180c134a486c0110489f4329021b49f8c5ae520cb655406a9c4d9c272d200061c6c0d80006886c2d1, 0x47e39e30229456a80348003f47cd0345644715c65107314f82009da3aa61834bc37987c5fb8cc9172208738d1a6e61681294e29f9371af3269b1e38230c40903480030eb44d780043c43887000a6c6bc660003e6818fe1fa, 0x7a7f1310234545f86417e0007e81e9fc4c4a3a2b457942314ed2203a0a495b22a0123215b0002b226c640c80008a515c9c5a800164c734468fc73c248c08a515cce99ea812a4a85a200164c568ae9492045e4461a61fcb3, 0x5b21943f0111dc9f809ae5026000fd22a0160256c0003187414922a04856152a9b2b0000c4159536a6c0003d04a558e829254a8a88280d012bb43d1580005603d2710f4000ac2b554e5600021e4d2a9d5380043c41482800, 0x43eacd0f80043c36c6d80043c3c0780004d27f4fe8004387e89183e52a9f0618b3606b740021e24648c0050e8ad15e14a2f4310a24f49f490b700021e2268600021c3f4560170245b00304d2924f21883fa183a09f16000e, 0x5a933a67a5497cad8bf02402676862ab25b86a56ea1f170acd650d3026000ac98865cacc001fa4f202ce822a048a94048c720a7f5388f02e8a9953a1f00087012956048418782a55521fc82a9b1b236d0f8f0000add58d3d, 0x7e8f9a8e8ad15cdd88d1f6855648698e688d6893c87f2e237a3e02692473ca3926860bf0b80482a859ab34f839069a1f67404c00159310cb05c0003f4870fe1f38af15968cb847cb2639a232791be1fc3351d18114a2b, 0x8ae1340003009a1340053409a1340014e29e2255b0002b2a3d478002b2a454880043c3746e80043ca214400044ea553e1264fa3600591f0f8a40ab0dc0129e80002349aaf4bf00030e5653d11f0008788f8aa00148617869, 0x74b74ca3737961995b80007e19833000060650ca0006e2f2466add0000fc668cd0004ed3d83a074000c41876eaadc002693b87700028204c0980018c3a0a49151582fc7f53d2884e23755a8dc4dc1856191f52213427850, 0x51e1f06f31e096b78a788929c4c5b694f00053c9936d29e0002006f5bc0001804b0960010e02e3187414922a2b05f86eab52b67f53d2884e237137061576a617691f5221a44484d6ce9d4f78266201207544888e210ee2b7, 0x2b05f8fea7a5109c65e4bd17eb7c0021c05c630e82920f847d151582fc7f53d2884e23755a8dc4dc1855d98d522b0c3028f56c53d902c558edbca780043808c8fa2a2fc7f53d2884e23755a8dc4dc1855d98d5220b961860, 0x4380b8c61d052447d151582fc7f53d2884e23755a8dc4dc1855d98d522b0c3028f2504fdb388a0000d0c8034000871b9866620f2c1a03400041c653c20e00001f8560ac0026c1279b64e42b08a0e0f082b0003187414922a, 0x5da1c04c1ef06915a2ba2f88e2289f8d3292dbc1a000080524a48004386ace82920f85588fb3224e3918b93903698e5b9bc8de88d1147591c438c98426264fc002820841080028203606c0018830edfc9c8002b2d0093800, 0x5109c4bf1fd4f431c6eab51b89b830abb31a47d48ac30c0a4c453322f8051882e0000a080a0140000c0c09810008701718c3a0a483e0690ac8a8ac2884e25f8fea7a18e3755a8dc4dc1855d98d23ea456186052656d4c2d5, 0x4f4a21388dd56a3713706157663548ac30c0a3d5b08926456d4c2ed0d2adca7adf0902402b03425e605701ef5140484c23a20e32a323ea49471d4a254999335274304568a62c14f00026ce39c70008701718c3a0a4915158, 0x43c404808001369ec110220001ece800b0460bc060254df4e063956082a553e0aa214bf45f2b70008788510a000a082084100061c4d87b0f600156869328b15900de63cdb56f2b60008701718c3a0a483e11f454560bf1fd, 0x12a2540021c2ad4f444ab7082081492fd3fa8a805a7a012a206ea7156aa446395b1b8691372930c23b95daa653004575022000a4805822a701043e1561548a96b07f49a4148080d51a31c4ca711b60816099d320c4010000, 0x1329f148a8d2ec02c1200c18e5d8001d05248aa2bc564f8a446e8d9048a9404ab918ea6c3d2715aab40d5b3251a0004c8c23a0090058231320014922a2ad4f4610be048a3d4997e1ba3b95aaa62b60444aaea5302640021e, 0x250cc8bb00051a55a9e8d9572a3cba27134889cc91d05248a86ea3746e0000580e546aa1490d83240447727d4fc408c5ae5324000ab53d4f8a445f8d94e2ae4ba28d0001a497956a7ab14c09ef55a53c448228ad15d17c47, 0x3a08a8f78c70485f86e9fd56aa446e15b4dc1855da985d4045531065262822b4571426480021c59ab3d3526b0d24bcab2c53027bd5b1761d52f25ec4888e1058828d46ead4ba27117e89d4ace09c291005992556a4a711ad, 0x54a024829fd2a03c25e2a62a65400021c55a1a4ca1ef29f4f56695659e9a9359765a49e51500b3a064938a88048a940487f20aa6cfe87a5d436c782c154c36553a8f10413988371082050718cd1a4b41cb9760008713c80b, 0x8ac3783303345edc623929392ec9b119a46e00141033066000fe21c3deab4a7a7945402ce81504e231cc90242fc374a91fd56aa46238dc2b69b830abb530ba808aa620ca4cd22fd08315a2ba2f2a6000fd00b3a08a944158, 0x140dc62b06819a37917bb988e78ce4b866c4668a980008078cf18000801a0340000d01aa2b0680007f0fd1f397b1194824401c0451380b134a553e0d84fa409490230481953f18b5ca1fc3492f55a651629813de089902fd, 0x1bcd4de019a3c6e54bb0005040e41c8003e67f1671fa438ab43499458a604f794f2ec54d13a954f8a41224e0016038c64e10460304d2921b00441227d0ca1f8930da2049f8c5ad55ca5448344697ab65540739c48dc4104e, 0x310c8d1b8004f69a41602c0007ccfe2ce3f48704484897b2f07506925eab4ca2c530289d4aa7c520912700a02e802c0718c9c2a8c11a921b00441c8244fa1943f1262049f8c5ad55ca544831ad550cca711286cedc4a08cd, 0x2c0562cc423565d80027b1360580b000060028050004387f0f7aad29e1a444ac532854c240ea9792f6244472ec9e51521f5109c4c90bf56cc80160de46e9a91d4739588988dc712a60010f11b236000c41876fa9a800159, 0xc2aecc6a984fa56c6391f52202ce800a348b0da8b636740b88d91a5d4045531765fa0e535be72ec0010e0234543755a8dc4dc0ac164bd9584cd1d26a4d60010e0234545f86eab52b67f53d2884e237137061576a616a80b, 0xd25d82598063cd846f1162732511d1760000c0c01800007f01e8ea4543215697619af6dee1162ec0010f11622c0015686963c9a8549b76405d8bb00043808c3e0d31bc39044a845bc12d1517e3fa9e9442711baad46e26e, 0x63cdc425976001082179db4d6334ed8003b638c693974d60018f0a964039069b323b60010e1f30228a8bf00b55a1a4448480723aa5e4bd89111ce31db2ec0b02b3201bcc79c12de2ec0010e0ea016741150dd54c41949aad, 0x66051681db0280010e041320c41468003e634ca4b6f4d6000fe21c3e69e4059d04547bd568692fca206e9fd4e2ad5488c7324370ada6e0c2aed602985d4b5408aed54c4194980a3485d97e84106715a2b9ab3b64a5b98de, 0x1b6b54782c12a0a986caa751e050244bc97a87c0a0000d29ad3c80b3dea362b4575a0050279ab104dcc72066730050001f33dea35680694d62240a08e0ac1c0938140007f0938698ad15d1813f88e49c0021c3e67bd7e841, 0x32e0e4001f34381a4380564d6224242ad60ecc872176038dbc9cbde3c607cda3e74180001fa0c3680013d89b03e07c005363685d8001fa3f8870a9aad29e2253ca2a016740bb02454a0246387f20a4054d9fd0f49c55e2ea, 0x11c000fe2ce3f48714ace09c2a41222274f802c6c27d1b40380889a204a48118240ca9f8c5ae520caa2712d524c6303f1ef55a1a4448480723aa5e4bd89111cfa04135a281061286cedcca08de0ccdc5e104b30078da7392, 0x3f8b38fd1f34381a535a959c13854824444e9f0058d84fa36807011134409490230481953f18b5ca419544e23deab4448ea89111c209ad620bf4c892811c15838307664390bb01c6df2e2393de3c6570ae9b447cf01a704b, 0x980f944d7130587f9f2000870fe1fa59c7cd4824401c0451380b134a553e0d84fa409490230481953f18b5ca4196c8395aa7bd56869112b48470be04515a2b9d9418379c131e5bc23800320322830002c558edbcc8800, 0x97a1cd5388209c281b9c560d0379178816e311cf184b300725c1b6032e0500003f102204001f30e61f8f7869044bf62b03345e766239f239313a1d2a7640b1c5cb8654e001568691bc3918f2de152e0da88b302d0b945aa7, 0x4543755a9331b89b81c8003f8a553e2902669f8d7860072000fe2ce3f4870f7aad29e1a4a981444ea553e2904893800580e3193841180c134a486c0110481fd3e8650fc4986d1024fc62d6aae520cb65544e2072238a8c46, 0x474ad80018830edc95580013661c182ba32e0013da6904e09c000e51c8378333e063c78c25a8477254c0008e64039400040060394470003f49e405a2a31ab04fe809576a2030a710e60013f1af33a1a0004bc97a0e53ca1f, 0x4f202ce822a112120f7aad0d231cc90610480897e8c82fd158fe95b45eaed4c2ea5aa0ccd59db25254c13ab6640b1454aba63c8e8718cd85cff88b153000620c3b7457400034997016741152ad1bc1998f40309646d55c44, 0x2262d3e8da204b94832a82653880a0003f82240a0390d0ab4a78732641695c85a0007f00a0890721a099c464f202ce822a55a53c9919d51e168a9a7151076c9c2a50fa4142d0001361f43e800136a78ed8004380f4fe1f3, 0x2a21f5e105627c4c8ca12f665068bd9d15ba18c0003f3fc744000302f65ec000403a24c8003841bc1a1c12de0fa000ac98863e1a00013b432168001fc59c7e90e0890280e43405a44ea553e2904893800580e9c2269490d8, 0x3a20540a800439000bd8157a20540009820e629404fd8140f0a8b517aab14bd0000605e8a880040c7cc0a0980d204956a3a8c89294a08951495e6625497a5d01c8ca20e629404fd016a8d492790c66882d18b44e9f4812d5, 0x488a490fa2a1b80e4001fa40c7f10e0141301a4092ad47519125294112a292bccc4a92f4ba2710723288398a5013f4a78633a0910e3a9243e31c5f8614545f86e95b3faa455da980b4ba9f5011058a997e9065265e83980a, 0x900e4ec0632e8f800a0001366a8ba0002760fd028630007cc34a4a5282252a4cc99a95d274304531622c8220720000a0980d204956a3a8c89294a28a11295e6625497a0553f26e07202c11a790489f0328150007e9031d0, 0x2a9e51500b3a0080fe8092f237138a6e324184172bb586134c6b1033a53c002954f82800a80007a5f81295644ea553e00d24c3613e80d00002d5e9d001a0340021c55a1a44481429ea28090985008e8c51071951900acbc, 0x1061385106a8af11c471a2344001671fa40c7cd0e22752a9f1224e017c02c0718c9c208c4d2921b0044170242f49f432b3a1b44093f12f29262d6aae520cb65541d99c4204271a200026ce517a0007e9031fc4387bc20848, 0x4387ccf78890900515686952a9f1220be016bf5902920822a62bb1e45e34a23b392f46a80021c40cb38fd00b4f2a56704e144e030118240c49f46d00e022268812924f81953f18b5ca419544e23180b96c9ef0281a44494f, 0x1344094927c0ca9f8c5ae520caa27118c05cb64448be3de1200a0693447284184e1441aa2388e392ce897949102288003205fa8dd63ac806605813be03940004480b4f2a553e0be55a1a4d11aa64038c54b1e344000fd206, 0x5c1fc8087309e675b99ca0007bc4494f044c80d10003e6871031fc4f202ce822a1121201102005c7f4ac1791b837538a6e5221855dac331a17146822000871032ce3f47cc05a7952b38270a2701808c120624fa36807011, 0x4387e8e82924549101215854a02463a9b05c1fc829013fc7f43d27157836d382d558206ccecb77ba6f102800276868ff0004f64ec1a83500026cd61ac000564c43223b00001ea1c4f22851500b4e29a0e828824c56152a6e, 0x3f47f1031f33a0a49152441125e46e0dd4e29b94895313254c0021c3f4818f9c573a0a49152440d2628c0c451132f0242ad0485615280918ea6c1707f20a404ff1fd0f49c46dad558258cce92762e5a102bb036849c00206, 0x576a606ea912b6224241ca2a6c80172c35da17048034068001031fa4387414922a488ab434976314606229ef978050448418ae728ec1ac06a09c9397e04c7dcf1bdf704334938003de5f8a99f704ce10130004d27dcfb800, 0x24ec641a0242b0a94048c75363041707f20a404fe87a4e2af06dad50e6674b181b27f2dcb41bc662e92378b244516c1a00040c7e9221a28ae7414922a2fc0d0fb8340007f1031fa4387414922a2fc7f5221794e237137061, 0x88a605221ca3148be23848632bf5029791b8374bf1534e29b9489fd3ee0b830ac36de1702e00040c7e92244597868a2ba2f06911c1a0004387e9031f388a1a4c5089978605221a28ae728ec1ac6408bce8292454ab4bb048, 0x5040e01a0003f48190e1ef1132f02424406809a2b84129e0897e8260007e90e1d05248a83498a30311517c471132f0242c75901701315854a0250282e0fe404feb17582674130003f4818fe21c0d2b21639d05248a844cbc, 0x90ab4a7c5745f11ce522752a9f1224e017c02c0718c9c208c4d2921b0044170240fe9f43287e1b44093f18b5aab94832d95507667104e32e204471e36080721d3ce9709810ba5c3680d0f644d95d04637a412bc88c1a000, 0x134a493c81105c09113a954f81883287e17c9f53f00d20462d729065b2288c50265670d239ac746076911b868de2dc1a00088a7be5e2ad0d25d81300b01c9e54a9aa1040d01300059c7e90321c0d2628c08e488a7bc44cbc, 0x4d8b61389d04dc7f4ed1635ac1cc6285c0fe404ff19d1709a8258810007cc718cd1a4e5c2e0003f4818f98891541a513a954f8911360d81840313e90b1b40501a0e41a6eb99d0b70700010e4459781a44480b01c6301180c, 0x18b17a49a234909584080040c0913c8c7016b61389d03b458d528c50b823e498b816423c000244c67f81c2a54f274005890000091568894c40e13c881016b61649d03fa7f96b0810007e90e2062b00b8120aa4f231c6080b, 0x8de2c80008f8bc28911a624ad1bd1e88f00117a49a23490958510004928e92b47344623c002694f60c81900040c7e90e089154ab41215805c204482c911e89d4aa7c4889b06c06501c2694927d4fc0440818b5ca4196c9da, 0x87223cfb8db4928e8dba1318a95813a2344523a46c7621c1091f4614521122da589373112a0440007e90e1f30902a88b38a63674822099616d345604400098c59256446888af4648ec96915a4a9893312a0db0009211eab4, 0x3eeabd290ca20e62a37be044423e321277ee77c14c8c912438e909927ec00830a6526110002060167411507f530b59528dd2b6a997501127e0013da690520a40009b36449c0025a4953112a4cd9988a4478003f48701925c, 0x1b2255531a20002050e95e7d6204000404d27ecaf0001367104080040c7f0fd1f3438a7cad1ef8af1594743989a04c4486955b11e240aa090970408232f28a805a6c4e2374bf1d04889b850a913fa31c30abb088b2545a63, 0x168000ac9886487280003f12624c0053412624c0020652402c93a3931432883be045501082aa52f26a8d913f092748efc8a3880001f8402761242480027682cd900040c7e8d100b4888a938aae18e044122a61ba6a8001fa, 0x58eee9028004387e9031f33de2242406905c630ac2440465e5152711b85f9371fd2b61855dac35306356a99d51b15d179ab88e7dc4539825e9ac450003f4a2e008931fed48e50a9168424f61fb000564c432d3d80029a0b4, 0x76213cce92f796024002ce3f48190e1f30281a44482301826949279048740bd22752a9f03100e9c02f832a7d0233853f0da20462d72ad520cb65541d99c413902b3a26034c9799e6e64c0002066c4ce89814b7744c0002c5, 0x31494847a3f45402c40c6f8c8459224c54a933d14ccc38870e009fb1263fc0489f212228048002b26219808a0007f0fd2063e6228f78140d222517c472608a8059d048854cc902454a0253887f202a6cff1fd0f458d5e2c1, 0x4e228463b572600029b1c12120010e00e318044174045b24186d80011f17911c6f4c52f85125c1440007c0894b836c4780040c7e8ad28951d1361c8448ad15cf7ac91f022434aad89111d458aa4b898cbd2af85ca4865107, 0x4a4f80ed0db47e39e120a288e3e084c5e80288d0e8931ff180982294569dd4aa7c99c48c6188a144000fd2062b4a262b00931432883be03b4a3a1ca5289a1122bc3314511c6d909489004980931b600103279016b60e8179, 0x52a9f12226c1b0038c6023134a493e8110200b8121262161f832a7e316b55729065b27686dc5e5a288c9e433970afa378e847ce22499f41d00010f0e81d00007c17a88e36c001fa01256944a8e89b0e4224568ae3288398a, 0x1256944a8e8721122b4571443a0a9a3f5a30907c08f88e23c0003d3f89e4059d04551361c93c970af91f4475683e084c6f926718a5ad826032049c072a60013ca2a3fa1e8bf2bd5aa0914d94b000818fd21c51d15a2ba27, 0x1263a0001fa438a3a1ca404931362b45747eb46124a11f007c6da4111311d490aa4b88a92b4ae23688d1115791d23487042638288000092b4a254743908915a2b88f85f0fc7c23f8bcb4473a234a518259a29456a8047800, 0x226689c8e40cc34de7398252024001fa40c0f4fe22a016741221c6296b60980c812701cc100006054ca9800a6c608a980007a7f2268f81b622556c47524970dba1142690462a2a4ad350ed27a444b622d8c84e470898407, 0x8fe902194394be91e6a8a2000b242243911e0022942548e110002063e656944c578aca382243989a02447a494802889e43387f2e11f0e88e688e37c604528ae674cf4a82265f0942a6424c10235249e4121d04f81940727e, 0x42ada0271296685c9da3b33926680015e584608001fa013139474568af0ea1ca3f592b4473c244a49022d4609488a515a7747d339501234a929a5998220e6293cc0152a9f10e8931fe30c4515a000889118a21d00022f473, 0x5249e4121580fe74113a954f81943102e01d3813f27d0220427098b21636972ad520caa16c8d99c4764c14d5342668f88772aab49b3b34252668000402aa554000400ee1dc005340ee1dc002063e674007011212f895f893, 0x5c688d52a643a24d0aa100e6a3cb1c529aa028ed2456b068427bbb792538973b025c000fe1fa5229f13ca2a1ba364059d05523b952905945290dba117fe6840021c3e67f0fd2ce40d13884953128a3a2b4573de08c0609a, 0xc2aed4c22a2fc56c6428e874b0c172ea022705dda157c4f48f33c532b0a56e23f7230c92f9950000c0ca9950007c5f12157a0f44fb1c10007e90e1fc40c7cd3626e0169111500989d15a2b9fd2fcaf4781580fe41480c08, 0x9aa5e0cab9a66824cca80040c7f0fd21c25c02d2226c4dcb60bca710c2aecc68c7454375489d001313a2b9ef2526543028f52632c7736727e7c4173f332a000fe03d40c870fd00989c60a6aa4525c02d2226c4dcb60bca71, 0x32cc19618ab05cd498513f038710001f325a12cc03313860001812d25a000f980989ca3a1d0bc126e68b59726782b214a3f1570f99f3541a64bcc51393820029a0bc178000fd2068ad15c05a4425cb60bca7114202627182, 0x7f0fd20632a02d2212e5b05e5388c78ad15c50a2a1baa44e828e0130e8e0b342d65e26aa4784a09ce20e7942170e1a6a2d6000fe2063f487005a444d89b96c1794e21855d98d18e8a8bf0321baa451f9164d470d591a9, 0x8af0e89a9789aa99d23a1d383094e223f22d0c9351f449128ccb2c37a40b808aea2f00022d4603cc71914a2b97d3392a1f400098931cbf3cc0022b4571cf0922d46038c8a515cbe99c950e200098f319149c10000c09a935, 0x9272912fa3f864588002068bd13884a8e8ad15e1d4d54ce875189c13888fe191f4490b52408ef381270b13a3676244b100007e24448800a6824448800a6c700e000007e4ec778ef0007cd0321c2fc56d6a95312913947456, 0x4faaed4c18d5aa654b59292f01101396217870524a481ce45651a3f4d42e0cb0ab586d518502e0384fc0e0008b5180e32294572fa5fccf99c950e08008ad15cb12498b5180e32294572fa5fccf99c950b100051d0e8b1245, 0x55b1222382706518124a481cf24d1fa628731e12fa319aa0700022945733e672540640022f47347409c001fa3f88190e00989c424a989451d15a2bc3a2b46691500b4d87412226e25cb60bc8dd2fc9c5488322b628463861, 0x3d84549700007e4ed0d9150000fc7f0fe0013587f0fe0000fc2003b0760003783b7c60ec005363742ac002065248a82227151058cb7ba7088001031fa52402d220a118e2d9aa0440000262728e8ad15e1d08f1d007044869, 0x98d3552a2594bea5241c5b46a4ba3224a96e1107218104c6f08414b2b4b60c7853190f34b12c804c000ac9886525880018830ede8ad00040c7e81e9fc52402d2222a36077d0484996e110bb1bc1560eca5ad8191034488fe, 0x45911a22064ad23212e8728fd1f49b8ec9512529422c00122a619aa4b800249490ad08b00040c7e81e9fc5249b13700b4888a9474474c7120448aa55a1a62b4573de0261d46f8b51e11ea4949039e1cca322c90d30a3b, 0x4c30ba1ca3f038000fd03d3f88194701c1b6a493626e016911150f888f12156869112026274568af0e81902644488c8b24118a8ea6a9da8ecb60bc8c82fc9c4ad861576a616a9638b697ce113080e24c9800025c8fa1c963, 0xa0714898464a090052506426ca5e5e0792600009da162600000481ca1d4854501213072d40a364743288398a11340e294641034112529726c1e65e01c0014154a25c4a81e43c8000130e94744e0383e034aad88e4c22928b, 0xd81b0001fa4387cc0481c260a3a23a63113120550480d315a2bc3a2d60c88b45a04c920739d094602cc61a943008c0627905c0913e099162c081300087514a1726147f0e4b5800a1d48409098396a051b29947441cc5089, 0x2c716d2fc3947e944481a144126c119792ea5c0e82444a88a9362bd63a9c94a4982369b8ad9f72ae62686abba18a6285d08a0d41281aa4162e360c2c710a5881300007e214428004387e8f98aa0901b0e93001322c400040, 0x4c73562bc3a492ac22d4294448fe1c8904bf16c588008510e5228900007e81ea064380240e13089ca3a2b4573df0e84486955b1222384815498c132495166dd08a134823151d2b08b40ca6a9da3fc88911c8e91b1d887042, 0x4761125b9630008191500b4d8b613d17e3a09b8bc95b0889c4de0615aaaed4c044000870fd02301826949279048560e82274f81883282e01c9f53f2d9022040c58ee5ca458000090384c1470263771584e44e4b7148ed278, 0x848a8630013064224098000380261d1308af1594744e04c6ec4e25b8a47693c26316258d1f8b25432922d23e44488e3b0260000240e1308ac0984e44e4b7148ed116162a38dda784c73562bc3a87d0e54b24556929251c6f, 0x1d004e1f43287207058a4949124e51a624be8ee37cd543a6083215e3b4458224b719441cc53eb0120022d4603cc988194be162001454568ae39e1245a8c0988194be0380000482651515e2b28e11e3a22701c8748fd688e7, 0x522374ac2a505c0983f9010e60c4c830e0880010e22a4d8af40697e4dc1fc8095832c0b8398310008793483104c0010e1fa0824294aa7c02a04c0e00043c04c09800504114898af5f604c00009874099454578aca3a2708f, 0x3fa2c8002063f487073a4949128c0e2794d89b8059d0454860d484508242809afb166091499792fc3b9389aa3fa4fc3098d05cb0c2a99061c1540024949039e5184408a000fd1fc4380713ca6c4dc02ce822a4306a42090a, 0x44322c280003f87e90e1ef08242924a481ce116519a94300713ca6c4dc1545028f1b22c8280e861c1ccc683105c254feaec08a0010e1fa4306a42090a320659870e80007f10e2794d89b9151db4e231c309920480b8bf2c3, 0x12a0010e1fa0128d8f784121414131c5a49292073a435a928d234c6352861142949068863f48b12a2247c1bb13868d4e1d5360825f2850000870fd048154c604a800162925240e74871796a49348d34e6325f45135641a31, 0x8650e42811312088c971309aa9152fc220a000118a679a64c00048b910884970008730ca1f12e8bc09d23c279aa240480004c24ba6ac224be4b80043986485d231e61cf2448980046c7bc0485044488c4a85000123647221, 0x15453c4829204002cfea442444c0001fa3f8818f9a1c4f28a889a6c4dcb60bca710c2aecc68dd5227bc2090a09053d7e8220b22654682e586488000300b21640021e24444c0021c4c6799314be090adc4800046c7bc04a30, 0x2f2374bf2711647f43f061026a4d5d8ee27e1f8002064f29b13722a2b05e4bf2713fa185619630008710303d3f89e53626e4541ccc682e2b05e4640dd562b18088730010ca38a262bc0010e1fa40c7bc852633cc98a5f048, 0x2ba57a470fd9168923046c0391a69584404e95e3248736e84509a2820133a232550a0000f7d2396949695526a50110001fa4387bc2090a0381113c80b3a01cc7407e54a1fc8081c0008190e1fa2c60b93ca6c4dc02ce822a, 0x9986080021c3f40251b0458424c2130503de429200c536e84509c772008fc44c478ba120551dc04053d5b97800118234a574431923624047f1dcb78008bd1cd2016b000aca5081c0fc00004a3608a7bc2842184c4c219471, 0x18a6dd08a1320111cee19544ea553e24401a9b06c18c22c9f4ea18f21ee3c5512097a5bc002384f28a80597e3a071cac2d83a852cc7bfa362654002693ea63c0000946c116108503de5e23246e4ae8fe4c13c96b1dd1424a, 0x2b0a489842618a6dd08a132f0ac0ea10082e36c0f88944aade3d4bd05a481c799a0000fc1682d0004c0f78958c91b92ba21937181142385292114e22e88e608002063f40251b0458424c2131ef12a140b7a383048863e46b, 0x3de5bc0e18218a6dd08a132f06688022145402c44c473a0910e39dc44ab595817e1e1228828242b0b615329b05c750c787a286ba9fd05c1f8385c516f000030118240c49f53c9163fa03404a3608b084c79ef02a89c4d05a, 0x3346854e089244120551fd29e0815b96f000a526622834200248a3f2792a4cd0002f08d8629b742284ced1001123a891182000818fd12222c910059220008c11b4473762707c2783b45e0002064387e804a3608b08498426, 0x88f1b24ea264428a2421d400094824c3c3880027ec88917159109c200108a18a3e382002524a30386e8002238b5181159784aa8a61143147c608004cf99c8a0bc0004387e804a3608a1f8281ef2145acb79784c660a3222b, 0x86e8a11a2339933512e1f41126ec7c2963ea0012125c9207d0001ef08a608e11b041277cea23e3e928c0e1d400039e50ca43b67d0001db36e76c0004007e4ed34ab83b6000f7845304708d82093be712109309572e02623f, 0x2307ec002363de94a1bc3c4688cc651073153166abe04b8318ea8894f23b4059273ec000200ed1da0010e1fa24a0842090a52a9f00a8c65fc3180021e24a494000500128d8dd23e8e07bc2296f3048fc0e13c96b2e25549a]
private def sub_c_1_2 : List Nat := [0xacb304f8430000c0ce09f0007e90e041214bf16581513c27c5e0ac61ac3023847000a08218430007e88f11221ae29c69e34200026b11e23c000ea81806c1300c0004f64ec1b0360009ec4d8180300011a23396282c0021e, 0x4431740c4be95694a1ba344673166aa5c0300010e1fa46c7bd140412147da5c4b73f655d05c4b030224240aa632060002363de8a0bc1bb346270ea8184b731421d025486c10484c030000fd21c3e61048521063410c23ac5, 0xfe6c8fec1d338000fd206472f98d909a0169b0e82444dcfecfead85765e430a71338000d82093bef9825000136128238000809a4fc04300014004a363748f8229ef2de60a1087e2f0955321c13a88e6381f593a8a24d484, 0x4e20883087211aaee0f298030001349ed3a80010e1fa3de428240aa04053d5b8200008181e9fc0864542384a3848e4ce1c122cb611500b4d85e46427a3a049d3727181a184d92bb338001349e13820011c99c24e02c4d116, 0x8fd27c9b3a8000f79d43392e11fa4f936670002524950f0ea0004387e9030500128d8dd23e08a7bcb7982842104850184ae994ce2944513352acbe97f2ac10048154948fe9d429f0f08b2d85fa41d1526c2f256d3d26e, 0x2ce3b4001fa40c9b13700b488b615d9790c29c4f68002de14004a363748f8228183a92e09e4b531432883be03ab180f798286e8d0d099c2f08e61093093b324faa5d9a90e06322c4f311c059270923b5049f49151c9109e1, 0x342672304212607509e4b59710dc651073148d1f01d53c28a116c9898b11c0e0ed4f231a6aa5d4671c0768003f481a5c18a1948e51500b3a0910938491da824d9494914886462339609725f1ed3fa52cbf0f038c87cd53ad, 0x2302d57e0460007e93ca2701808c120624fa269491d001c0413e0654fc62d6a9163fa034e09b20fe8e4f7a5237e7121e1b019441e453e0804884eb48c83a43c7f3900200004d9bf37e0011b00908a140b79ef3046e91f018, 0x82bf005a440e67405c846048a3d498ee3444fc171633202d48c00043808d1517e3fa9e9442711baad46e26e0c2aecc687c2ac55cfd99961e2d40021c3f47bc2090a4f2a553e0150212e25b8460200010f04608c00141046, 0xae13859190332c3c8c00040c870fd1fc2ae7ec05a440e6741150d91baa3d5284e0fe4058799909c0010321c3f47f0ab9fb016910399d0454104852fc230a446c8dd51ea942b87f202c3cc8057000818fe1fa43855c851fb, 0x3de1142816f304104851ba47c062301a1472670bc0ed02002d221270e6461294378788d065107314f80ea9c44126ca451ed4427f6462bd4664066a4d5320084929a0622040002063f487005a440e67bc2090a9712dcfd957, 0x3de104851273328d00c4d49aa6c8109253da7f55e90132068188818000870fd041214a553e0153392e25b8463380011f25186e6651a4d49aa318ce0004ba8ce2d9990006c1048181da001249db84c060002064387e804a36, 0x3886e8ce23e4f24600c00001204822c2126004164a390fc7bd5247aa046ec7c2b052c6e8ce23e4f24600c0000128d8f78450a01f8b7982842041200c53aa3b4e119c4f24611f2510310dc0800040c870fd00b4881cc22c21, 0xa0a9245502443231111223763e14b2b08866e91f0180007be452211131ea3d8ed244000910203fa3b4002c90241143f1b041277ced84c3741a51f0498870ed17a3188f13530850000024090450fc7be10818360824ef9db, 0x88e5e024a5587711918a5e45f12c0c0000120482287e0208e40c4712446c1049df3b7094260891d43b40c0000121143f0105491d091503a085bd45c253763e12da9687648800007a0a5bc002390120482287e3de04164818, 0x18c9713ccbc016740e3ab00b47b4fe94b3a663cd88ea7f466400421896978c10000fc1a4139ef8b51809825788f190bc28b4749561dc464bc8be25922000040048123de1143f01825d16a301b041277c981db84a1312b869, 0x8c86e8dfc471f208a5e25734292a21a2f87660877922000870fd0893de104850200902a8fe94f22cbf5150224f4088000891d43b4df800030024f7895020114912380fc1a4138895168e862c3b48ea5e2698245f13119cd3, 0x88a5a1da5b4c3308cd00029e488048450fc7bc0c4712ba60a4045a8c06ec7c257561190cc8001fa8e110c8d3040009100908a1f8f7818020b24cd1bb1f0ac23229c4ae684a78000121143f0183de2540806904e4891c199, 0x4e5accd4b4a60668000272d71f42252ea5866800531a646640000908a1f8f781829e664984218b52469981c33409e404b408888696d2fa614c69914f000024229992612440e14f2441f80c0103763e1584645391ad2d52b, 0x23c728350002b2621939420000f4fe1165b08a95e8c816a000fe94222cb60358003f4870fe1ef0824280aa790e6139488b20d6640ac0b509c0023229c5286851424e99b10d261d600038c66bfd3a80012da61984710001ef, 0x1f0750081ef12a889581d694a2708543587cab25a84e0d0b794206a0d4000fd1f3244060048450fc53c7693091f0862d533332668dd8f856068c4e1ef214040800e3300f0098b990d62d4e994082e9c44282d0d4509c50ac, 0x5286851425799b0862d2294703e61ec4352c5000014f2440242287e0307bc4a8102603b610c5a91e88a999993346ec7c2b08c86e94e25a3890ed4b43d0d48f8350003f40242287e244060a78ed26123e10c5aa66664cd1bb, 0xf330a684d14cc1a8000180200242287e24411152502a0609e821bb1f05bd4b25b876110001220121143f1ef0301a8a01b742284c800272d71c4ae8443051b00e469a5611000122030024f789508a04212c64374a70dd8f8, 0x13072d402814743288398a11340e323e0a089289f132528170e1b982d0a0d6f284152e5d4287997895e66123244e2ca014f3ae544c63f738e024002693e053c0018830ede0a000005a38424922000a512a06a9989943c800, 0x46c4f91d089a06e62325042d092941a945082a5cba850f23aa5e4238b895c084cc4970ce3915c02000290d0e9fb48a92d26a4f4a61b458024a2917a2491b23912a328a51452f0100007e8fe1f30120400c0449fb43a90a8a, 0x9ac3506a0003e67f0a70722d66640015968c5ac001bb1f0a58a780055a8e813c640f251000089494a50224488af1592a4cd9988a43c8003de6841125797811000040288060001f33f8628838ca7c00268728a02472d40281, 0x31441c651df0d8060a214f3327104685952cf08eb92f05a385ce1e10007cca989431441c6519a3a61c8469510acf099b12f3ae000c41876f674c001fc3e6664c51072d63509899a05a385ce12f4d671000159310ca8cd000, 0x3c2000f98103c27c0a214f24441c6508d0b2a5a0d09410a74ceb92a3ec0001812a254000f99f0244628838ca33421428bbd3a6b1497953262ce8fa80006014428800a68144288001283ed4b1f40006c1048493e0000f9810, 0x3a09c56ac0314231d2946f4c524c581b869e2c0001ef25c8e63145c3f0960bc24a4ca6850580097d2fc769f80007be1446751c8e4971f6000784081ef012510a782785119d4718225c7d0000103c27c0a214f3e87d4391f6, 0xa085bc5814f00c1e683110a14840112218f6040004488af159474474c71e11ca228c51e52ca5899e8400003d3f8818048103c27d0fb23a31441c653e084a82e2bc5651c76911c2322cb60f68b51628a80597919056d4c27a, 0xfd25e5151145944e18d144794561825b4610ecf080029e8e6451e10006c1049df09853c001ef37e08a11c5c2b92f25ec5d1fa0705822890c95d2a9781600024ca2d519218580003f44283c800012040f79e15487d0fb503, 0x238c79080009ac4708e000020260f79780122c07c1bb2b84c0f092e29f191582b285007112ca28c47d12c22c8627840046f8b48f0fa0000202600495c2607bd109781603e0dd9e130519242c629151a9582284b007288428, 0x21ae29e19dd206000201dd3ba001349e93d2000fd21c3e6024080981602707c1a33767bc2090a8bb1c80e2b2560752321ba9348a0a7aa425d20a81a39a09170b79304b70ed11c218608f25b9fb2ae1397e0a9168158f6059, 0x482dc8180045c5e12c22c8624340021c3e67e8f08090202605809c1f068cdd9ef082428a7c878c91dd142b0529216882b28501fa88d13a294552d9038773168d9dca382d4fd95709c7a57e2c50acb1d6409f598478890ff, 0x15215963ac80b2fa9a69762060011c98221a000fd21c0120404c0b01383e0dd9ef082428f0a10206a90970fd8c5172339301da9655850393b21cdd5040385be47a5b87732511c304784365c4b742e7ecab84e0aebf01180c, 0x58ab1ca71316de858001e95662a5080003f87cc5c1e11a47a400159690784001ef44d18a2e22e3f05e12c1dc0007e90e1f3020260f7841214024581bb3463e04e1034a66852ba658c5259581ba21a7d25c4b73f655c272fc, 0x1307bc971df4126c2144233b64c0df9ba3e92e25b9fb42c8684a153272b14ca2b34d41c8718cd1a4ef9cd92a436000fe1f38e677d049b07ca5383939d0be4a90caca25e525b521a000b1563ac877a864001f311a3ed59a10, 0x1c834d100230189e4122270c49f48ccb896e7ec8c8003f48191ca2a0169b0e824424e9b9f31b23da7f4a597e1e0624d527d2ce469d5a2000088c4c0098464c218421850754e08c522c6e91e4b123097e1ca1f0007e8f9c73, 0x5d42199b20d000b38fd2064391cd1c84a914260f7be677e49c0580e0460304d2924f20441222752a9f0310659c09f53f4e11b4408c599e5ca419544e231c8804a0fb800f2506a0d000acd6e88d44000018198330000f99fa, 0x6bc880001f33f4870fe20602040e398983de0261a1dc8467e10da398c4960bc26534210c8a84709522910c8c4464c21842137f0a08518125e650cc20d364268f6a2a0167f4bf0f048849d5e8242b0688d507a5360b947967, 0x134a493c91604889d3e0620ca9f53f10221e62ccf2d52722507d91c560751c59ba3d0470001fa40c870fe47347212a4522a0169b1221274dc1cdf31b23da7f43d2bd2fc3c0808242b06894d8c105ca3d59aea0142184a113, 0x818b39670007f147a2500087017224000818fd2444400011c8230182688b0240fe6c8fe8b7836834000102071cc4c1ef0130d0ee4233f086d1cc624b05e1329a10864542384a91488646223261084dfc2841a8801180c, 0x8e1295248aa068868248c1ea87c8c91c152b1d640b441a8a805a2024e1cdf31b23da7f43d2bd2fc3c082901048560d11aa54c6414da2444a59c472ea10cce0a18f61ac1719308e0007cc6b0d60013586b0d60007e87b0f6, 0x3a0b21638101300244728e8502a62b457048b60639fd3b49c502be020613cbb3317dc4648e0003e64648c8000805208c80040cb4081800020260f78090f240e39c343b90a211a1b2607e11ca238611892c1784ca68421915, 0x460304d1160481fcfe9da16f04c5b8000202600488e51d0a054c238ad15e1a4734462c51500b3a08808e2052fc835389fd14231c5b1ed69f2e25ba9836eb54dc4a49468ec8e00040c56d0680040c5e5028004d89b805a20, 0x8e688c58c280460304d2924f24581207f3a089d3e1fd3b41883280e01a3153ea7e02242c8118b5aab948e1e83c729251a1b1f4e189e2514772dc7d0007c104c9e1be43600208b8319a470000108682604728e8acb1d6411c, 0x3fa768a5abd2fc3c06287f0486a8609030b886df718036a6e1e34a494613d9913c292fc50d8003e6524a48002789451dcb72780016f119170784898d41d486c001f31a8350001fc3c2784000090202604728e84715a2bc34, 0x4362d56c1ed40a32106a984e2b54508c743e6d4dc3542786dc5b80094928c9e13c0000404c00911ca3a1434f7fca110f8003f80f4640c80000404c08e8ad1ce1a223012a3a11a628de3e93626e016880e822a16f15c58c28, 0x3e64b49680052402d1022a16e0240809811ca3a11c568af0d239a231630a0122051905f906a713fa284f6a1f5306dd6ac933704f0001fa1543e8000090202604728e84715a2bc348e688c58c284c51bc5b8fa45402ce8220, 0x278740058230182693c9160481fd13a7c3fa7683106501a3153ea7e92642c8118b238b54f40b10002de5f4bf1f40421a098012239474288aca4805a200e64f063a7140a40d52ad80b81fc809da33a3153512d300e909e000, 0x2380010313816e000048101302394742316298e144568ae740bd00b0460304d27922c0903fa274f87f43106501a9f53f10b20462d6a9d9138470750383c704dc3066070000048101302394742385115a2bc7386888c588b7, 0x11ca3a119fe85040c2e26c4dc2dc39a63138314448ea33a3e88e1387dc600bb31503328cdc3da368f81cc1490b8001492d83fa561122db016880a59197486018a81905528c009b82700010e02a054001410190320010e048, 0x5224e0000385248a8588090202604728e8470a22b205206a956c1053fc7f4782a60b876a1da6189aa2d2da1d0c90b8754087345ccb63a47605d8da4010b80001c29240ab60fe958448b6c05a20296a943f90116202408098, 0xe14922a0168802e27118e090bf20d3fa7b54c2d50202600488e51d0a22b4571423210f9768462c4fba6c4dd00dcc13c25e524b626b7286109985b6665c0002062664cc002062e05b0001f325e4bc001f31a64f0001fc, 0xa081b8370008700d01a0007cc4c899000818949290000e14922a0168802e27118e090bf20d3fa7b54c2d50202600488e51d0a22b4571423210f9768462c4fba6c4dc5c1640666a8cc8979492d89adca18426616d99933, 0x84644c999297946d14217e41a7f4f6a985aa5d8719b71ba4e0398b12d90007c01f112674c19635c4a4d120be27ec080d037002008dc16c0008a889a985aa02d100733760e84499d2c68909faea132c080d037004004dc16c, 0x36e3749c0734d89b858c233de44c999297946d0b6371196894051634484fd7500262a0e80fc000040000d037004004dc0020007e8658cb0000404c00911ca3a140385248a805a200b89c46382419115a2b8a143e6013626e, 0x8af159474288462c41c29245402d362204dc171388a118e0906421f3005d8010ea3763e2001b47944a499b991aa008000385248a805a200b89c4638242fc834fe9ed530b5408098012239474288ad15c508c843e5d8c00e3, 0xe812a40d21c8d19e18bc4b48c9b041277dce810034da42e0000041a44a0fb006751580d4a04a904e3e18bc1c8d82093be785ce92d2320400d369070000f992a034000f985f02000290d23a4800c018000120404c08e, 0x96a118950004381046a80051d17a129dc190000010691283ec019d4560351ccd02548ff5420380b817e2f08e142384a88b12844b43633977c1641c0001c2544a00b1000e742613d1420004282d284238001b041277df285f, 0x3f5380b60000041a44a0fb006ac06a399a420244e3e11901c8951163fb0456f1193c24cc0022a016741528dd27088039a6c4dd484f7c3e850601e512925115e1ea250f2355288a02544a80021c04647d150dd5221f0ab4b3, 0x6ac06a399a427bc048230182694927904874113a954f81883280e2d89f53f0112e03688118b5aab94a09068af0f602aa8374482711283e8f248699e8b85cc0021c20c41800206282504002061b4368001fa9c25c0002ce, 0xa534a91500b57a740fe86b54a7b611a0d53044d6a9e62e70fe1223b9474acdc46b8d51691c86b0007bcdd1b88b52448681c8d54acb980007e83c9980000400cc00691f62506a3990124ccb9abd2541ac950000041a44a0fb, 0xa4d4a2948090d608c0609a5249e48b0243a089d4aa7c0c41940716c4fa9f8089701b4408c5ad55ca5048345787b015540791aa6e80a9209c44a1558463b52d610a3c0d6000fd21c08c118005213de00e812a4a4749693528, 0x202268f6a2a0167f482a4d3a0880782d70e652cd12a6354aa4818791aa6e8a199061c6e1b2819054004008000041a47d8940074861a9b62544cc35be17c47c43580000400cc00691283ecea2b01a8e66909efa04a9291d25, 0x11c28404800033178589a3142db44282d0b2cddc513d054000d82093bee740801a6d206400002006ac0ea5025481a44e3e18bc170d82093beb794239d7780680480000400e909ef0d20244a0d41f6e65581d40706003587f, 0xd62704e00000400d581d4003409520690120a81c05f4d4db458ade2322382606c0d6270048003f82704e0002b2d104e0003e6060358003e64c41c0003e65381500000400d581d400340952069732024152de0b817e2f0b1, 0x3b61445c36b19a041cd8a10011790985c6b21b1fa0a1000384a89d30b800001003a04a90349d45600242592d3004a1cc85c672f842f8598bc2384e0a177c54404800007409520690540e02fc5e11c270263be2a24a00006c, 0xd81adcdb373324a01c36d2820004282d3344c4000a1360824ef9db2547a56f2847781440d337254000d82093be76c5082a0709a8718cd2500edacb9b0a2041b592a0007cc6912800012c969806720a81c0a1360824efb59, 0x3be76c718cd2500edcd9e90200681536b2820022f1310b86dd08a133b61b035b9b3324a096b6d25400000802007409520690126ec468a10120005092a8bc84509931282384a899a7781b0508002544c62f2134226dc509db, 0x123e0a992a11a1c8a70c536e84509bc025ae5cb993d020069b58c500000c96d02548505cd8852e60022f2093beef82881a2829a8718cd250e6ca70000964b4c0335282000951b041277ced9411709a82592a0004a8d8209, 0x2322c5cf8e329c000d80cd4222c4628002a2384d845e0b86dd08a131283507db9f7ce4a096bd36d2214359990b8000c0002012000d81b71c62c4010000041a401d02548004048f82a6314d805c0020000106900740952001, 0x2a2384d805c37668c7c14e1a8dac3606b0de52062bc00b80003606b0de12c96980138f9d089480007ccfe06f0de000ac8400de1bc002690de79ca43440de000a89b029c12c9698073e3350889c11cef8a7000360315e0213, 0x2b445d4a0448af15a2425499b331148c500010c2e38b22e0026b1170b80000485c070164a98a1004ce5cfa8400400096802004000010c50b81641c1511c26c0941196d24003606b290008001fc2d6520001bb1f628450800, 0x2f06865e4bd4aa538004488ad15c348895280212a28b9980c804000290171c594e000100f51480001a4449175281122bc5689095266ccc45245c001b00041a4138892a2385420cd4226d062c6411c508ca06c77a78c65098, 0x360008348272a2385b484b328538e888511c7bca215a22e5ac041a10445e25e4bd4aa45c0005c64ce2c3a16b0001003a0740014d03a0740001a5b499429c32883bbd29c00034b6932809c4c15a3de199de9178c853804022, 0x1e43c800521a44610000020d2544709b022e1b0359834742c4a104b22e000348082c456962983000260348272785cc549423060202200800008a5ecbc3de110d09784aa1100005c168c98c18003f85ccb98002b2d14b9800, 0x14844c0ca20e62a8723a0253f5f7a75264fdc70951198679a92c5152da9de8de10a508da800a42260651073141dc49beb33c0004c5210254391d464494a51450ea97895e6624b8e50ccae15d47c3a80003f1e43c8004d6, 0x4e940e820980248ea3224a3962254a2549989943528a4ae93a1822b99a8a62cc5819441cc51b52f4a491511f0f844cab10a1021503e93227c1a0860d2394a0c560d20013588890c0001a16f0ac714728860680013588610c, 0x17c09400521a1d3f53a503a082600923a8c8928e5889528952662650d4a292ba4e8608ac651073143486f83c01e4113a9322f4205f229205a8a88986871a37834000a42260c54fd01e4109910400010082104001486874fd, 0xa94844c0ca3153f5493f82a2331e419e58ad481780002543a908984751914524a3962254a25499895d2746f8608ae66a298b1164c10ca3153f46f83c01e9d4993f80f67400582305e03012a6fa7031cab04152a9f0552fd, 0x136734128009fb43a90a8a0242613a23a31441c655038c941125294396224752549993352ba6549d0c237a2b4531622c9828c43e51f06a0d07dc160250a8add4902f0f84c80c1dd2acf81f810a3a23307639c70a34c0c000, 0x870fd2061132f0242ad0d33f409098a449d14023a49549681a94a4d4112a527999335272658611bc3522b4520e62c45985a0ba9489556e104c118c2b00617ec62488094bcc318702ed38a4517a31c53b646be3300c000, 0x962a4208480500a00021c0500a00003e602c50241c70169e54aa7c186120003517da160c7bd322c7b42d0480008701f03e0006316f9c76a2104001fa2460e40046e8e40b925c2ba520bc001fa4300b8000890312f07d018, 0x245c6f0282b4b14ca16210a1b1de028000314010692a26c0008ca20e510e8828778ef4ca0280006c0009170041a51d1440c7191252943094969352704e3c80c2579982252a02f0727454018a250314049511c21b04e132, 0x1f5f7c1a0f61f16987b0007e87e07c0007e87307b0011622ca280d4000f993e0d0000448448af15a240585289502200099b3311485800010c8a8477401206b36c0a8000f984809000018134090000628020d2544709b0, 0x4e314142135bc78c8cc641381514a044130a00790633a241cc5331030864342634af3312a06a97a1051207b31e4596c00b40a1f03e8810500001ea6d1020010307d0fa000fd280514741221c718e2fdaa87d000818b207c, 0xa1e3c8319d119441cc523a11340e888498c94128906b2649280c514738a512b93c0d53304e2545082a65e841736a1543136980a1d2ecd49aa1ed213858dc778208003f44943d8003e65a0350000026c07095101200844869, 0xb22ec001417365d99b07d0886ecd1bb57800e05500022a11c3e39e0fa000f996e0f8000dd9a31f0f001c05966e1ec0006f8bc09cdba110d26643188d1f6284951530c6001f3bc02a618c000280034854501213072d40281, 0x1761a45e86a154000a20442e611d640b4738d68bb0bd0006ecd18f873a3501c36d176000ef86c0d61bca0a840f61a4a20a91545cc350aa000a10ef86c0d61bca08a91540b45d9442c45cc9e0aa000400dd9a31f05d9e035b, 0x100aa0d30000c0690d20014d8c28d200135a9b0e9198000fe0bd17a000acb4717a000a086f0c61ec349732781a8b139b05a2ec001df0d81ac379411546dd0887b08810c8a8477d02a8000aa3be1b03586f2822709408e, 0x504551b742284ceda0905a18c3d8692881105d8bd1522d1ad0e61982ec00159310cac7300008645423be817a000ef86c0d650437863155190dba110f61a4a20441762a45a3356b42f4940cc1a434db70aa0007cc698d3, 0x19a6d19a9190d43f08239c41223874800156fd5ad0742080014a0441d5094792300b111e2b9bf1f80014a0ea9993362b4450449565e8f20007bc44a5445112075000176504550e9412e6df19191d2000378638c81105e8e9, 0x22e8a8459ed3fa5f95e82423e2321f08b0004ed0411f00045c059d00fe22d52a7140a22c0000c13422c8b80046042a1f09a3da8a8fe97e57a090461110004ed0390a0000ed9a9197c61a8821b4738410000bb1541a474a84, 0x57a3c0ac10554c534918000020d44584e8aca388543e1347b4059fd3b47415ebee41c22c001ef0f26e888c3d96c45c91afc02a1393cb654d813d3704e000870ab9230007e8fd917000818b4911000e719b08b11800088c3c, 0xae001f180184a0d44608b7c848cdd04e2230f65b04f87815c5a88122cb60270000e25306443e1020010316d0e2000a507110215c001ef0f28c08543e1347b405a6c0ae7691026e09ed94278008ad0fc8509a3da8a8fe97e, 0xe27b4fe94b57a6f08f91887c1c40000b1026e8e807f530af552a0d0e2b54641bc87c460388001366f44080006a7bc1180c134a493c8242b0428e822752a9f031065449158070a04fa9f83c8115f6408c58375cb4ac833f6, 0x232f8c82523a4b49a94529a541382ba2a0169b0e82204dc1cc27c5651d0fc8543e3da7f4ed07a2fcaf4783ee04856080a9b3448fd122255d40284135009c002129ba0e30f25aa3044613e37c3d2609d82780001688212881, 0x4d818c0000b4401cce829400315e2b28e0b088c8503e0727b4fe9da57afb88099f0ae18d15a488c01600021c3f47143180031061dbf057000504378633463e1fa04f0000a0208e9176504551ef002a710494f0770959a928, 0x8a95610825000a50f78010169b11026e0b0685144cd0c61c4128611889f4f60eb04a0013880c40a02d6c22039852c388007ead6831a7140a1c4ac39e4481d43180040603910076124ba83a80040c5dc388001881d513916, 0xa0208bb1543a42704f41253c12c2504a00000835528504f783b098cd62f128232f8c128230182694927922c090851d044ea553e1fd0c41962b00e1400353ea7e0f2685142fb20462e668375aa990924903f2081c9cbf, 0x1f85d82706a29213df21b409e000718bb155179048370d23f0bb04e292f90da06a09e160001490f8f91db03f09e0001fa1207e001ce3365901380045e2820dc1d9531289a81b8000be2345083b0000a8393372a625095037, 0x156349f21b476cf5096863000129df8d20940022f4640983f02191508ef982c000050104551411760947185809e1bc0404c0f6239420250002ee320aa0d23f0a204322a11df302d11c020b10a90100002c0bb154824a7869, 0x3c2230000280822a8128850a276c2c07529e1d815072116e745082500054c4a12a116000a783b2a6250953be11a1d8000aa3b6160348fc0c61d40006307e1c4f1949290e70bb0ab7ea18c003e477a6043880009452069b9e, 0x6d212cca16b2b41d8000e3300da43880015476c2c0190d23f01f9e32901287f38b6d838c693f507e000389b40cc0fdb5194330f501f80029e1d81507211628446019778b788c9e10320004628419a7840c9190320002592d, 0x5bc4662f46411c38c668540886ecd18f873e3501c36b04a0001f8854122a83888c14068c7c3f414000038c5e422249fa02a0e4d645084b73eda4940a000054c4a1d31240003494404e1103b08c0001d86f15a2c4b143b000, 0x6ab5b58380b2acc6213c190000fe2ca1880009e12f292da8508000200b4708410cc4f1ce0e4082000168e109848a39a190501050d072128acc208000beef8a98410002347dab3050000140411540940801a07e82450213, 0x70dac888000074386518a1903ac001072886ecd18f87d432000003142ab4640ca20e628f80921d27d46a0fb7422480007211afa87480000628556c734123210c82a0e4310640000068250c9f055a53c640941f617c64000, 0x1251cc911bb3463e072066278fa8b9ac7246000ad16258a48800003314248490000d61b0ef80355a328838eb3ae3a4e209200000d56841142248a79bb3463e07591123e568c0ac56745882c88577c104001f358847c000d4, 0x2484a8271813151ccb992558e48c0000355a104ef86c0d648c168e12484a8271813151ccb992558e1040012425e52492c733327108388d0b2f089500037668c7c39d1a80e1b79250003909e04e2480002086b0d877c01aad, 0x5a8249b336278524b10eb3ae248ccbf7124001568030821440d1512460b504ac75904d2399993ae249fb9360006ecd18f87d44d0001233024bc2712300048cef9f029e4909521a11a3ed9b93907048c001531284e495000, 0x483040021c084108001fa21c438004fd8f7232458228af15911136000a927e8052df40e820eb000095568030821440d151246824168921c862a3996237668c7c0560701659b8250007cc2b056000ab4018410a2068a8923, 0x21c8842145651d122238fa238c009f10a51709531c781de49c0598c4f28913e09913200156a8b2891921d8ef1de0004491c1f4268f68c145402d361fd8f2034e826e5ac1cca59012fe6758993e000268f6a2a3fa034bf0c1, 0x4923cc3f421474845098902011c41399c1e60004d9b91e60007581384a96e1d8ca20e6289a0130003ad45ab20272863424936719c098003f4870098130007e8798ef00009475cfd3dea900088955a0189b503a094188850a, 0x4f289c060230481893e90f3df15886a925386e89f42112057a2e19c4a50dd1a2339a9354630900009e48b1fd01a08c122483d0451c613e000030310c74fa89c8a1140013f4f79c28ac43479c6742284e0c8f30007be2b10d, 0x4b70ec6518a190528004fd3df158e11b124e254630000fe0967e9ef00202c07023018a493c9160220cc7782444ea553e1fd0c41944127d4fc408c5ae55aa04c85456384436451ff443230f00f3120a52412280260008b1e0, 0x4a3ae7e8010fe04ce82925aca954c20d5aa318850a229853612a5b8763288398a26804c000eb9faa2cfb465492534004fd3de4b9470eb29409e12c288ca924a60003de6c49389551c52813c2586912a1424014485c51000, 0xf4561122ea1e0689128823544b8819549107fc8087391664c8726c4dc52cc4c6f7ac2347d956650de5629560000967e89a3da7f51517e1e06a881a8e4d89b805a202966253e9d01c84f08d3a72ac0001c0592a6cccaa000, 0x4b3f4f789a3da7f55ea2a2fc0914d80b4401e8ac2245d4006441ff2021ce459931e06a89710351c689128824d89b8a59893a06ecd18f87e498deb0380b2cccab80013200412cfd3de04c4d1ed3faaf51517e048a6c05a20, 0x167411517e2b08916da20296c4caf01d38d2f8af0005040740e8000020967e9ef1347b4feabd4545f81229b0168803d158448ba8781a244a208808734d89b8050ef6ac0acaf20c1c8578003517deb1caf0004380ac15800]
private def sub_c_1_3 : List Nat := [0x3a0b6d3626e2966253e9572bc1c890b132c8fc8e301d97c074002623cd2f88e16400025090bf2242000008259fa7bc4d1ed3faaf51517e048a6c05a200f4561122ea1e06891288235440caa15e1283519995e000268f69fd, 0x6425580002513204c4d00b3da880a58c61d65580e9da242530a681d0010952dc3b19441cc5134242000008259fa7bc4d1ed3faaf51517e048a6c05a200f4561122ea1e0689128823544b88195491040439c8b3261088728e, 0x4409b95e97e0e652c3d1010485607818918ca6d121a23549f5752251de2080e9b124e3885148e91a254ed04232640caa15662674c1603a0ac55c7213c66407400122708328ab8002a8094758941a83ec8f11f6661c85e056, 0x510d0950e273a3501c1392ae0005598a1c80e9640b46701f04c8a28e70d0950e266eedc469270004ed010e20006ecd18f80accdc2c8a20007ccb88990006056292f66c0e8000251d73f4f780113204c4d1ed45402d361fd, 0x15649cab9bb3463e12dc3b0bce759b8e21745cd9c07c0bc0029a0ba1740005598a1c80e86a0382bc265b7a6b2c8ce0a405e0ee24c2e891788178000300ba174005340ba174001fc2c859000159696590001f32e457800473, 0x2d0244b235a1585a4001f32d45a000141508335ad3350e81744891973cdb86b1480001a83e3a924e0001d15737668c7c25b8762e86a0382bc9acb20bc158d645d00073aea07106a2e62e80018a1c80e812cfd002ab402c5f, 0x40806c001fa1dc3b80022a2a09c4638242fc548b5c7a2a0001349e22d600012cfd0031163c2003827b4b50002824a0b416a670e8c489680001206b0572d4000a0948737024940911fcce02b848290000b9c3b1c4521cdc09, 0x282004b9969482874320f52900d8ffb0801c741102924545a19aba95bca10240d3782fd4a801b448748ac3ed2fc71cfec458f07b50001b000038e829245488012cfd3de005698ee0364fe869ed9347043d0ea25cbaa67c57, 0x144f081c0a20002ac5a35a15600012cfd0bca9281d042de5d8c50e43de0045d0061574188850a24e5ccb4a4143a1907a9482d0388ffb357520396f0d33a0fd54916a84a71c0dba803600012cfd3de5bc0350622142a85d0c, 0x541c99bb431281a8f484e51638802000152504512c858e0e82f08d1f62acc88de170db5098ba0000e0a9b37156001f53c22a61780003a04b3f47218a0bc5d80d8a91560185112a6b21c8468590ac06c002c858e0e8dd9a3, 0x212190c30ec66ef0c4c87767022823804000fadd10d61ac000f99551ac000020b4144b216381b04b3f40082a332cdce03380f8358270e284b0d11d24a00a7c484beb43a24c7f88a00e0005101b04b3f40080400e2a4138ba, 0x24e49c0015969849c0023a0d44ce12bb51c42e8001f326a1780013c0e42342ca6b0e0014ab8070002f12d91e5960140001b074b1d640040e42342f0040000105a2c858e06c1d0259fa2ac0385e1743ec02a6b3228542e0d6, 0x6c001cf3b61983486685700e0000d83a04a3ae7e801008cd89e14900ed6c558f8128424aba6b65041c151993e2fad0e8931fe855a93700bc2ea2f9f60f8928e0127122e78788e206cdce12b0909a9241587e894010001fc, 0x448010000259fa7bd56aa4a07410030eba0c44285136442a3a23c560024290028b8f109531836000138038070001f03507d00e01c0000736e845cd807000504038911fc0d99c2841a4e6c2b8e300e000fe03606c000acb49, 0x5d46884122506c000fe19203600012cfd3de0054aa201040380380004a3ae7e9ef5480040d804112ab403503a094188850a26c439108428aea3a244471f4471800073fe038e82205248a81b1ed1827f43d4792fc804ac2ea, 0xee0d8ea8278e717d2509916849c1b0003f80d81b0002b2d081b00004b3f4008074f28a81b2242b0814bf20d1ba9c4fe9383daa6041aed8ac2100380000e9e4059d04540967e9ef00206d38a05048a956c07f5367f43d0f0, 0xf82f1903280f21f62bc569132211104d0007e88407d000cfd658570f8000f98570ae0026b0d70ae000c092f66413800191194629b7b3225e1340015404a3ac72066278cc962ac70ac4d10a8d6212190c33ef74afdde195e, 0x9fa7bc008ef0f203a2b1d0214769491ed104000128eb0fab1563ac8272629f58931fecd1b805e0bc0027e9ef650c803c87d8af15a44c884441f4001fc0fc1f8001596821f80015403a09475cfd3de0d8c884d09c9ac9ca5b, 0x59019959835000074020251d73f4f78012a8134150723467c43f33306a4242f0e40cc4f1993a658e15df83eb43a24c412fe109158e110d914886460999a93541082100087010821000818b3099000428ed09a3da21000025, 0x9475bf03e21ddf7b522a6b15640564d68546b07e000074020250024f41a85e04e668268c91088dc1a80004a3ae7e9ef00238a12a37516534778cb09a580d92ae0bc0027ec563de70886c8a442aca3401c09a00024be4, 0x27a2120d04d42c76c1a80004b3f4f78011de1e465c56206429570820008747facc0fc0000e8251d60d5638ca2921f5ad8c40cc424af35274424c1a800042074128eb06a1f8849861d8d6df7ac55900a8f8b7078647d0a835, 0x6b6fa963821000094758354b63e0d19bb042074020010fab1563ac8322fa84f98a0fd0ede18827084f44204d0bc5d9fa021000100f285e0000840e80404a3ac008351c8604c507d8e64e61a2c75901784f87e7867c441384, 0x421c8468591781581a8646de605a91090bc3a483821000094758ca292179a918127296cb22cb0ae190000641d8b2c2f0000e42342c85604a3ac5e0e40cc4f1a91090c83a48f8ca2bc5901a80003a0d4dd9a31f008472066, 0x4547b4d51fd0f48155eaea048a6c3d00000e0967e9ef002630ac220046814399634549b13897e1ba9b8309fd2709f4f680a44a0d62bc561e8558af85e912190002062c21780000704b3f4f787925c558e715f06a000128eb, 0x22a98a38490990d08509a3541f80007e2d85c03222400e0967e9ef0033883ece32ad39077ce55a61f40006444801c12cfd3de0054aa254f21f4ab0ef5a63b89f9a20fc0027e9ef2be17a4487d000039699d04403b94913f, 0xfa1f400097544a746e27f56aae5609370fa0010e02604c000038210020967e9ef03a010322240f43bcab0941f63508fc578ac1f48185e919224ff87e20caa0e82925b69b0fea6e3da4a48519781441d641d80bc0011207a, 0x26044e2ec727b0070230595642088543012f2dd29081066000e808113302c408002768504c8000468a8bf0dd56a56cfea7a5109c46e26e0c2aed4c2d50166f05b35112e00090a8b1040010312c0fc000fe07d0fa000c3988, 0x420003d01127e08d4927904889d3e0620ca9f53f102316b941a80004b3f4f785e25c074021ce443230b38070421911207a0027fc1aa2521a3bc198111f625075aa83a0881492db5521cd1526c3fa0983ea6e3da02a0607e, 0x1840100007f45402d3618d3a0881372a50b68146eb134e24e0959a444a16c000892383e84d1ed18202d361fd8f2881372bd0e61f880b1333a0cc0001d00801c12cfd3de084322240bc4b8e722191859d388331dc0d44d1aa, 0x921321a10a8ac3cc482949048a0098004f29f14a8230482a05348a03a000128eb9fa7bd5200103a0101088955a0189b503a094188850a442438214578aca3a244471f447180033214a2e12a638f088a3c85b0469e41227c, 0x85216cb185e32c64d89033000870d485e0007e96e05b00009475cfd3de004e110a242530a6833001232458a70420003f80400e0967e9ef00208c062924f2458122274f87f4310654fa9f88118b5aa0764648b26c78043813, 0x4e24e06382106622556806a0741283110a142991090e084a4e240ee1f44701aa242c664cceb130260001280402602d1007f3a0a9502a7104231d150dd27063475cfd3de004199ce14c884870425271587710a06a209122b2, 0x344894030019fa7bcac2240f43bc039562a870dbb8e325037998b79152138198001d73f4f7aa4112ab403136a0741283110a14884870420a51207d11c33ac4c0300000809475cfd3dea903f81345402cc69d0440a95028dd, 0x4440cc000253d73f4f7a210620c40002500804c4d00b4401ccf69fd57a4051517e1e0689128060033f4f79584481e87780735440cab15421c14819ab285216c18b770620001280402626805a200e67b4feabd2028a8bf0f0, 0xe60967e9ef3da7f55e9010632324583332052cd88044545f8781a244a018009584481e87790554c01cdd9a30acd9ca183609cdcc2700010888c139bb3463e1ce8d4070d9c408009fb232458333deaca340e80c80022bc56, 0x940989a016880399ed3faaf4808310c93f4f7c8c9160ccc814b3628a8bf0f0344894021eb0a45611207a10c018008ef20aa980384e04e70424a193b6211df36705050c1b0280000a8392101884f04200002626805a20, 0x412cfd3de04c4d22a3da7f4bf1584481e87780401688039abd2023c0d122500c7ac4303191652e461b135459c199900c83ac410811fa9b1371894fa415531d000e0a01c0592a6551d6943260396180e4278469d5801, 0x5b62dd12c562f821886b3775a164983cf00e0008b2d800c00001d0200800012aa400200e81001000094f5804026268f6a2a0167f5102bd2fc3c03994b202560d11aa4488943d00610c0c64648b36259c008941a83edce801, 0xfe74009a2752a9f4430da66e0e8390590e015802c73364709d61da181050098001366b809800002018fecfd3de01c069c24f26b005807000004124fd3de7ac3d39d3fe7f4068f04f21cca58c727e02d361cf4e2688d626e, 0x43c380128000021e8088d4128a90020fb23e3ac414fd3dee740982340a8a805a711ba6b1589c210e6c99b83a04e1c82c870144014098000033f4f79eb0f43507d89473a7fd5200423e3ac120063fa01d1500c134a493c862, 0x5272301080a0fc0a206130227086184727b0154230598c4474180274172dc5b1bc6b6094002a40083ac4fcfd3de96d2d178062990181a10600001819b060000c41877020c4002a40087ae7e8f636409c910ca31432014000, 0x1420c04382804c0002484c432f9462072060001030d004c00000a240261e8088d4128a90020fb23e3ac4101623d3f4f79eb0468151500b4d89c43e97e1ba741101ac4dc06c1320d562a98398c78ac7084b10604a43510ad5, 0x4f889c4d10a9fb15dda10b1840d8a486a70aec0f89b48240d8003b120eb20da0c476068c8cc1006c000fd0d90620015200423f3f4f79eb8ac70910c8c2ce9c463a2752a9f11026c04c36032aa35249f53f1023161f96a9e0, 0x3de7ad1207a02204c1282400c7f4131ac4607680580c134a493c8620fe4281aa2752a9f4832aa2d8368812a84fc5c018ce22be4acc5bb35aa0d897221447230139e009821814013000005520041d6208d600b0181893ea79, 0x4549b138a212fc375370c7043230fe9380147b512a931dc0d412b9d66e0e8d90720b209c2b07000a014002a400847cf5cfd0fc094a28a10606c813922194628640250007e8670250000046a0945480107d91f1d6478414fd, 0x60000b147758e2e5c70300009e4a580b3620a0002a40093f46518a1900980000122c2d4f68060168354c1ac5aa318128001366a0098000023504a2a40083ec8f8eb1053f4f79eb026630ac1d04406b011a050e658e2b1c2, 0x162680e90a2c4b1d6441200a000feaa40093f4f79eb91922c7ec770661e41422752a9f0068154d81181180c1b00925727d0602908786d596b1c5cb8e06c0007e9fd4540304d2924f218832a274fa9f88110f3160c16a9e0, 0x51d11c2110e0469e40e8244f8c006103600000405a2035652c5a9ed00c8354c2d502c0027e9ef3d6014449361f488624005000005520041d73f4f79eb1042506a0fb23c0588f80502609cd1a5b04a0981b22121d158d61da, 0x4f8458fe80d1d6208ed2270181893e90b0c9090291f10d43788632870ab1c2900064ab7859b830d4000290de64ae096f0520001398002b0a437992b825bc19000328708b1c290000e4309c404e000224f5cfd3de8862411c, 0x2b074113a7c3fa208310654480380690a3b49f53f035022368859065500c4320520e42342c8bc0ac1f5dd9297685799f92f4d60d8002ce3f47f16907d0007ae7e9ef442a900200521c109474578ac0580e836046090ac279, 0x9fa7bcf5823018269492790c4194ac1d044ea553ea7e4485b06d1023160d4b82d520c7815436b9c463840800454af40687f2021ccc8052000015520041d73f4f79eb442438214578aca380b0230182694927922c0741b024, 0x4e22c96aae26d65f408b8754c2fe108558c51712c0872f0969328273426c8149157b0c4d2c81e7b247ccc37903c0010e01e03c0010317510e0027e83691922c199ef16a14811a794f8090408810000d89b0590e522e46005, 0x4943d40e4a892011a590810520011d24997108d28a60872204002695340a40000100a0d89b0729fa7be4648b0661e42cb6711aa90020eb1043f4f58813fa458f680645402d3607f530635028dd41a9e8e81ac4dc5f0c818e, 0x3df232458330f2165b388d1aaa90020eb1043f681d043d67f48b1ed00c8a805a6c0fea60c6a051ba8353d1d03589b8be19031c9c49c0b25aa625710292fa0447b29370ef5dec0bf1db086180558c49612c97890518d1725a, 0x67eef8af1d500e09c7c0070000e8923730aa0001180c4f20911386221e1182300025e9ac1480006c4d82c8729fa7be4648b0661e402b6703c0a4290230189e4122270c443c2301e0000f5398460000040f00506c4d8394fd, 0xe04e440a5b0e0001520041d6590af05776eb2c330810000da4648b08c9b13722a548010029360e41641481e11a158758bc9fa7bc198791047ac5aabd0a4034bf0f00fe414141583446a95322444a59ca187a1ec1544e853, 0x16b601e9d03fa33d528f09164155308107a0010f0d11020001ea6807a001520041d6cfcaf07c23e1f000036917230230073fa7b405a204d89b8032054e21853e8f7042a90020eb26c208128050e41641488d0ac2f01d124, 0x3c2342b0eb1793f4f7c8c9160cc3c88208c02d3626e00e880fe9ed00c815388614fa3dc3807e77c7549e8271f096c1307c07a01c004fd3de0f440a7139c7483e81b07a00245c8821c204004fd40a090ac2240fa9e463a2a, 0x3fa18a0e0f37ca9f4981f8374720814215aa4f83e0000fc9f9371af4d84ad3ca254f81803000011a1c9520040b2158758bc1f00f4651073143a43800054801075a5b1f0590af05723eb2c1e8005480100283626c1c82c829, 0x67e9ef06d232458330f2a90020eb26c208029eb0e42342c85603c0a40387004e88c099d56d61803e00b4d8881370730a66381d3366e6390038009fb232458331fa4d9520043de08c0609a5249e48b0240fe6c913815, 0x364055060e40cce700f000016880140734d89ba7e9ef06d232458330f2015520043d6dac3f05331c5041d3716e6378298005480107583626c20a45c8c0500941400005278dfbb8d1c81580038a7e838c14800278525c681e, 0x3da9f47b85300000403cfd3de0da4648b0661e5520041d64d84100503c04c1402702a6ec7c05371ac816381e000390330de7d4e28f1853000a900200503c01e7e9ef06d232458330f24d8f58561f054c13b6b0a61804d279, 0x91723002aa40087ac0f04601688014053098124ed8562a61846f2b3322078000b84d412c308003b6124263e542c3909e0de7ee1585c1e307012db6856000fdd9d2c70ac0013626e016881150f60f4890ac2052fc9c4fe861, 0x1c81988d40b0a60000081e06d22ce09164d89b8058b500c834f6a985aa6253e9d04549e86e9b231a1fd520041d64d8411d502688c03cfd3df230198791fa014a9b673205f4593874187187206686102c8d04600001c1b136, 0x4f206d38a0528cb602980000207803cfd3de0da4648b0661e5520041d64d8410fd00a09d118133aa7048b0b53da0191500b4d81fd4c1b240a8353d1d04dcb553898918e0853e8466ba4c210c3008a82c29ab3708b1c23000, 0x640e08298e319a4a1cd8610000d89b04637607803cfd3df232458330f2a90020eb104014f59d5382e10032c7194524f1a056400f5c12710a62b071928042cd42b0004f29b13722a0e614d121452b058d128dd0144e029800, 0x91922c1987900a7ac2b0260c21c162ac73222a49289f0a6b318f10c0a60002305604c07803cfd3de0da4648b0661e49b005548010f5b200a619c1d1731569ac3800003c01e7e9ef06d232458330f2015520043d6e11639e3, 0x1bc47c9a15e58e328f19646b6e085606763c0c00003626c1187c1bb548010130e40cd0281300008c0781b48b918a900205344ea553e26c1b008c061164fa090369c124c098180260000d89b2a40083ac2325b03c01e7e9ef, 0x590c803801507a0001802606c4d8230f837607803cfd3df232458330f2015520041d6b1c65149640d6c1e81510019c4f0771262944406e82a0f40003626ca90020eb08c96c7c1bb03c01e7e9ef91922c1987900a3903313c, 0xa6748ea87a1ec568300153222a4510380cece58f12802a0015200400a0d89b4fd3df232458330f21181803d2ec14c03b200e00540a80070878c8038219a14c0003008c01e7e9ef06d232458330f24d802aa40080f5c2134, 0xcc46e0581e000005520041d60d89b0829172327e9ef3d60780a9a504a0a0f022752a9f11026c1b06304d2924fa890812da57862c0a80006c4d8230f803c01e7e9ef91922c198795480107588200a7ac1303007a604c5176, 0x2c66400522528a2ac2a8060000055200406c4d80a9a304f22ce080640a9c48b00b3a08a93d0b541a7b4d92980fe3ac411d50267c403cfd3df230198d50f23f40287a0360457eaed0571c80f32058e2a5c2b1e21806c000e4, 0x1e0148ac1aa344890b3a250f42181d0ab282dcdb88de008000d182a09276c421e9152028000015480107583626c2080a9a304e04c03cfd3df232458330f2014f59c122c7b40322a4d8634d92051ba9e9372712700840da24, 0x14400c004fd3d67bc022b209a0151090e08515e1485b02c1793c81d5fea553e0af008000022b29fb23245c6806607002800002a90020eb9fa7bcf580506d232459360662083c80702a68c1381300c028d909a3da8a8fe97e, 0x401c5545e0b0400dd8f810a0b4d186f73e0688880700000c0200225033471a093bee6c0c81a00e00001804396008551db10a0b40280600000c022131762800d005000011568030822482881a2a2390c51234120b639962, 0x178054000403dc074003f5198349b601b0007ccb28150000183481300072c0301300c0000380a026000018040042a80514f0982141688e096b79421400f60680500000800c0145e4120642881a06e028000030084a0668e3, 0x454488fe11415c861273d81206984b5bcdb80d800a6828c0a80000800c0801a07e0400000600800c7e20910a23825ade1620200a8080002a80801a07e8244288c0e2a710890017a09e1aaac02a06c0e8741a6fd09388b, 0x120000200300c6c07095129c1b035983012000030030083f004010360384a880918a2c63204b25a2702a008000018098040063f0550580200548204f020000428510ea2a8ed8580c70d5560150361280e8d3076e78e0015, 0x12054551db01200002003026378669b01c25449115a0d8651de01500000c098044740206f20910a0b4910052a20240000400c00c098084268e804a0910a0b4138050885443b1830d60200001300800c0423a426024551db, 0x268e8080000102600480000c0100181301038c6f0091f80410488505a512321222c411ca88a9168d6804000006018098040123f0040de0206c0709512891909115a02a1b00800033010c8abbf02a0000980400602109a3a, 0xa4e0780001e00800e9301e00007801804a4a078000083080780001d0373300e80003602409a4a0360000e81b03c95c0e8000360740401e00c0600e800010a280f0000100046f81d0000400ac640360000401202a00004803, 0x8911392e02700001001c568ae0584d00c046561120354f29f14a9b01c20080bc8d113120530fa17c471800260008700b81700000402003a422611d17b2e837d0488e55612c12800010004ba02100006d4a01b00007809808, 0x2b08901aa794f8a54198af05c178150273603840bc8d5fe2980b8000088244282d91abfc2102a00115a2b8164f29f14a8898903e85f11c6000a000003009158551db0b088c13c253e053c348270000121a43b29e8c54b889, 0x91e84cf44a30600000180410a0b4142098ad15c0b1164f289c4d00c0460903127d204a493e0654fc62d6a9d9216561120353fa0354706409d0fe1f3002622e4df01f6b60ac000fa17c4718002a0000122b45702c26806023, 0x6d66381b0000629f84a0d41f6ed0af92966ef442c8300000104282d05115a2b81622c9e51389a01808c120624fa4094927c0ca9f8c5ad53b27f54a87f51c0a8158941a83ec180721850501500000800d13b376b8068900a0, 0x10a0b504c8d0840a22b45702c269000aa22c9e51380c0460903127d204a493e0654fc62d6a9d952a5b0b81d02b08901a9061b4aa27110b01c044fe80d51c7bc0b82a0600d98006a2620b00f8e3052d656f0110001c82cb67, 0x122bc5651c0cc0b0230182694927922c0903fa274f87f4310654fa9f88118b5aa7641302741221416a0091a108140118480ac4a0d41f605c390c282804400004006cdc0d0a0426b78a13591c605c000040060cc13027, 0x725d0089a18b00b4428164449e646a954f810861b0103e000fe28302e0000180400204690a8a024260e59841be5d0bd83c01e3288398a474226929327c90ba3252603095d255275293312a4334974a61582e11caac25811, 0x2500b86f0179482a51f01f86e9792ec509aa0991932104f234560ad984a55128ae4f21ccca8310489b0d013841ae58b187802e000c41876ec09c001fa22409800001006012908984128ea3224a52872d450df03095e6603e, 0x4c0005844527495c130003de8a14a48590810c2391545a07d4e1bf88e07c0000336e84509be803e0000200100682408d21514260e5a801be5d0bd80f1948e8448688c80612ba4a4c6a50d0ccc2b857615a544a094a5e825, 0x27d26d2bc91044080d1bf903e0000081134c69c0598c018269120350500000200304c6dd08a1300a544010692883c8910bd0b809c138001cc09c2e827000620c3b7c04e0000f9ef8c917a3581c04ca70d0a574cb08631045, 0x1dae341486f2ce0acf200b000fe47713f3540ac004c2898914150000d2510dfc431f2080000030080050488505a0163581c8bd190dd0aa3de4340f8950460304d2924f2458121584149f0fea240ca0d53f10635a62c6dad5, 0x3e00001804016044140aa3b616111c2529e6fc5815d0a005c0000400200c08a0910a0b40b9ef21a8844a8274440a0550053751922f46b03807d1500b3580814e1a31f0758d0a574cb18822c9105452a1ecb59663e48b913, 0x1600002003016044010aa3b61302c0190a20681b84f19a4a1cd811000010018170227bd1090d0161a4dfc452b85740f9b01c25446282628809d0986c778538ca0de2b4044000040067bc868aa3b6124dd0581f26708c279, 0x265191f25260309292b825a4ea52662540230ba1982e4970ae948110000100180101672d450df0254844c23a8c80612bc604c60f0c500f26432883be404a928ba1a12b90ac7382e022000020010160469089807803c24932, 0x484594909a51c02e12c2e1b60ba519148c11692b85a31f1902f818000044f780b4426fc1115c9792f422c608d29540e17892895c0b80094928c1701200000401804a42a28090983966106f97407803d1d0ca20e62844d25, 0x440581200e05c0c0168c0064038000464501201900115e2b01602c000018040300462bc5602c9e51380c0460903127d1b4a48e81281c602d14a2b5a933a324cf2286c1049df1d4ea80c81a030000020118af1580b023, 0x2401c00017024048000118ac0588b4574f289c4d00c0460903127d204a493e0654fc62d6a9d92167f406a9551c01c0588989111c7d0be2380480c4608b40c931c25024000fe9e8490e0c0c0004f8a56524a30bc2bd81012, 0x5249e48b0fa238090ac07f3a089d3e1fd0c48900706501a9f41aa7e20442cc5ad53b2e09c1aa749220e3045a3e40c93188f01600001807426844db8113de02cdf8222b92f25e8458c0954bc0bd5293351400a0000440380a, 0x7c6214168050040000180736e0444486947402a2bc5651c05a2400b88e08c0609a5249e47d1281bc090ac1d044e9f0310c24489f41a90b3920501a3394c62a55980a00000c4480742604405c578aca380b44888e08c0609a, 0x3c06c1081000400417801000004040250020000180500e02400be4002000040010080f00080001204cc500900001c0400426401c0000800203c0380001204c65005000024099070060000180402201cdba11426028010aa, 0x1d00206c01254002000030890040000e815]
private def sub_ch_1 : List Nat := sub_c_1_0 ++ sub_c_1_1 ++ sub_c_1_2 ++ sub_c_1_3
private def sub_pt_2 : List Nat := [0x470630000f0630006e24b0007604b, 0x71063000650630006306300033063, 0x6c163000721630003a16300071163, 0x1803918b1003918b1002d18b1001b18b, 0x1001b38b1c01728b0c01b28b1c02d18b, 0x5d471000514710004947101801738b, 0x498710005d67100051671000496710, 0x51a7100049a710005d871000518710, 0x5dc7100051c7100049c710005da710, 0x526710005a4710005207100051e710, 0x51481000494810005ea710005e6710, 0x498810005d68100051681000496810, 0x4da8100049a81000518810004d8810, 0x5dc8100051c8100049c8100051a810, 0x5aa810005e681000526810005a4810, 0x496910005d491000494910005ea810, 0x59891000498910005d691000596910, 0x49c910005da910004da9100049a910, 0x4a09100049e910005dc9100059c910, 0x5aa910005e691000526910005a4910, 0x5d6a1000516a1000496a10005ea910, 0x5e6a1000526a10005a4a100051ea10, 0x5e6b1000526b10005a4b1000520b10, 0x4a0c10005dac100051ac100049ac10, 0x49ed10005e6c1000526c10005a4c10, 0x4a0e10005e6d1000526d10005a4d10, 0x5e6e1000526e10005a4e1000520e10, 0x5a5010005e6f1000526f10005a4f10, 0x454618005eb3100056931000527010, 0x4566180059461800514618004d4618, 0x4d8618004586180059661800516618, 0x4da6180045a6180059861800518618, 0x51c6180045c6180059a6180051a618, 0x51e618004de6180045e6180059c618, 0x4e0618004606180059e6180055e618, 0x5a4618005e2618005a061800520618, 0x454818005aa6180056861800526618, 0x518818004588180045681800594818, 0x45c8180059a8180051a8180045a818, 0x59e8180045e8180059c8180051c818, 0x526818005a4818005e281800460818, 0x55491800454918005aa81800568818, 0x458918005969180045691800594918, 0x5989180055891800518918004d8918, 0x45c9180059a9180055a9180045a918, 0x45e9180059c9180055c918004dc918, 0x4609180059e9180055e918004de918, 0x56891800526918005a4918005e2918, 0x51ea18004d6a1800456a18005aa918, 0x520b18005aaa1800568a1800526a18, 0x45ac18005aab1800568b1800526b18, 0x520c1800460c180059ac180051ac18, 0x45ed18005aac1800568c1800526c18, 0x5aad1800568d1800526d180051ed18, 0x520e180059ee180051ee180045ee18, 0x526f18005aae1800568e1800526e18, 0x56901800527018005aaf1800568f18, 0x456520004945200045452000569318, 0x518520004985200045852000496520, 0x45c5200051a5200049a5200045a520, 0x49e5200045e5200055c5200049c520, 0x526520005a4520005e252000520520, 0x494720005aa5200056852000566520, 0x51672000496720005d472000514720, 0x4d87200049872000358720005d6720, 0x49c7200051a7200049a72000518720, 0x526720005a4720005dc7200051c720, 0x5ea720005aa72000568720005e6720, 0x456920005549200049492000454920, 0x59692000556920004d692000496920, 0x45a920005589200049892000458920, 0x45c9200055a920004da9200049a920, 0x59c9200055c920004dc9200049c920, 0x5a4920005e29200049e9200045e920, 0x5aa920005689200056692000526920, 0x4d6a2000496a2000456a20005ea920, 0x5e2a200049ea2000556a2000516a20, 0x5aaa2000568a2000566a20005a4a20, 0x5a4b20005e2b2000460b20005eaa20, 0x5eab20005aab2000568b2000566b20, 0x55ac200051ac200049ac200045ac20, 0x568c2000566c20005a4c20005e2c20, 0x55ed200045ed20005eac20005aac20, 0x568d2000566d20005a4d20005e2d20, 0x59ee200045ee20005ead20005aad20, 0x5a4e20005e2e2000520e2000460e20, 0x5e2f20005eae20005aae2000568e20, 0x5eaf2000568f2000566f20005a4f20, 0x56932000569020005a5020005e3020, 0x4566280051462800454628005eb320, 0x498628004586280051662800496628, 0x45c6280051a6280045a62800518628, 0x5e2628004606280045e6280051c628, 0x5aa6280056862800526628005a4628, 0x456828004d48280049482800454828, 0x49882800458828004d682800496828, 0x4da8280045a82800518828004d8828, 0x55c828004dc8280049c8280045c828, 0x5a4828005e2828004608280045e828, 0x456a28005aa8280056882800566828, 0x526a2800516a28004d6a2800496a28, 0x526b2800520b28004a0b2800568a28, 0x4dac280049ac280045ac2800568b28, 0x526c2800520c2800460c280051ac28, 0x526d280049ed280045ed2800568c28, 0x4dee280049ee280045ee2800568d28, 0x526f2800568e2800526e28004a0e28, 0x569328005690280052702800568f28, 0x516730005d47300059473000514730, 0x51873000498730005d673000596730, 0x5da7300059a7300051a73000598730, 0x5dc7300059c7300051c7300049c730, 0x5a4730005207300051e7300049e730, 0x5ea730005aa730005e673000526730, 0x596a3000516a30004d6a3000456a30, 0x5dea300059ea300051ea30005d6a30, 0x460b30005e6a30005a4a30005e2a30, 0x526b30005a4b30005e2b3000520b30, 0x5e2c300051ac300045ac30005e6b30, 0x5a4d30005e2d30005e6c30005a4c30, 0x520e3000460e300059ee30005e6d30, 0x5e6e3000526e30005a4e30005e2e30, 0x5e6f30005a4f30005e2f30005aae30, 0x5eb33000569330005a5030005e3030, 0x5a4a38005d6a3800596a3800516a38, 0x5e0b3800520b38005e6a3800526a38, 0x49ac38005e6b3800526b38005a4b38, 0x5a4c3800520c38005dac380051ac38, 0x5a4d380051ed38005e6c3800526c38, 0x51ee380049ee38005e6d3800526d38, 0x526e38005a4e3800520e380059ee38, 0x5e6f3800526f38005a4f38005e6e38, 0x5eb3380056933800527038005a5038, 0x49ea40004d6a4000496a4000456a40, 0x5eaa40005a4a40005e2a40005dea40, 0x5eab40005a4b40005e2b4000460b40, 0x460c400051ac40004dac400045ac40, 0x45ed40005eac40005a4c40005e2c40, 0x49ee40005ead40005a4d40005e2d40, 0x5a4e40005e2e4000520e4000460e40, 0x5eaf40005a4f40005e2f40005eae40, 0x456a48005eb340005a5040005e3040, 0x596a4800556a48004d6a4800496a48, 0x5e2a480059ea480055ea480049ea48, 0x5eaa48005aaa48005e6a48005a4a48, 0x566b4800526b48005a4b48005e2b48, 0x45ac48005eab48005aab48005e6b48, 0x5e2c48004a0c480055ac480049ac48, 0x5aac48005e6c4800566c48005a4c48, 0x5e2d480049ed480045ed48005eac48, 0x5e6d4800566d4800526d48005a4d48, 0x4dee480049ee48005ead48005aad48, 0x566e48005a4e48005e2e4800560e48, 0x5e2f48005eae48005aae48005e6e48, 0x5eaf48005aaf48005e6f48005a4f48, 0x569348005ab048005a5048005e3048, 0x526b50005a4b50005e2b50005eb348, 0x5aab5000568b50005e6b5000566b50, 0x526f50005a4f50005e2f50005eab50, 0x5aaf5000568f50005e6f5000566f50, 0x5e3058005eb35000569350005eaf50, 0x5e70580056705800527058005a5058, 0x569358005eb058005ab05800569058, 0x526d60005a4d60005e2d60005eb358, 0x5aad6000568d60005e6d6000566d60, 0x527060005a5060005e3060005ead60, 0x5ab06000569060005e706000567060, 0x5e2f68005eb36000569360005eb060, 0x5e6f6800566f6800526f68005a4f68, 0x569368005eaf68005aaf6800568f68, 0x526f70005a4f70005e2f70005eb368, 0x5aaf7000568f70005e6f7000566f70, 0x527070005a5070005e3070005eaf70, 0x5ab07000569070005e707000567070, 0x569378005eb37000569370005eb070, 0x9906201005eb38000569380005eb378, 0xa946201099462010b1062010a906201, 0xa988201099882010b9462010b146201, 0xaca22010a4a220109ca22010b188201, 0xac8830109c883010b5222010b4e2201, 0xa9ca301099ca3010bd883010bc88301, 0xbd8a3010bc8a3010b9ca3010b1ca301, 0x9a0c4010920c4010bda83010bd24301, 0x9c8c4010ba0c4010b20c4010a20c401, 0xa49040109c904010bd0c4010a48c401, 0xbd104010b5104010b4d04010ac90401, 0x9a4e5010bda84010bd244010bd90401, 0xbd125010ba4e5010b24e5010aa4e501, 0x9a50601092506010bda85010bd92501, 0x9c906010ba506010aa506010a250601, 0xb5106010b4d06010ac906010a490601, 0xb4d26010bc926010ac9260109c92601, 0x9a507010bda86010bd246010bd12601, 0xb4e27010b2507010aa507010a250701, 0xbc928010a49280109c928010b522701, 0xbd928010bd128010b5128010b4d2801, 0xbda89010bd249010bda88010bd24801, 0x62c83110728831106a8831106288311, 0x7b0831107308311072c831106ac8311, 0x728a31106a8a3110628a31107348311, 0x72ca31106aca311062ca3110828a311, 0x73143110734a3110730a31107aca311, 0xab5431108354311073543110ab14311, 0xab16311073163110ac143110ab94311, 0xabd63110ab963110ab5631107356311, 0xac1a3110ab9a3110abd83110ab98311, 0x728c41106a8c4110628c4110ac1e311, 0x72cc41106acc411062cc4110828c411, 0xb30c41107b0c4110730c41107acc411, 0xb314411083cc4110834c4110734c411, 0xb316411073164110b3944110b354411, 0xb41a4110b39a4110b3d84110b398411, 0xab54511073545110b3145110ab14511, 0xac145110b3945110ab945110b354511, 0xab565110b3165110ab1651107316511, 0xb3d65110abd65110b3965110ab96511, 0xb3d85110abd85110b3985110ab98511, 0xb41a5110ac1a5110b39a5110ab9a511, 0x9b546110ab1461109b146110ac1e511, 0x9c146110ab9461109b946110ab54611, 0xab1661109b16611073166110ac14611, 0xab9661109b966110ab5661107356611, 0xabd861109bd86110ab986110abd6611, 0xac1e6110ac1a6110ab9a61109b9a611, 0x73544190bb1441909b1441907314419, 0xbb9441909b944190bb5441909b54419, 0xbb1641909b16419073164190bc14419, 0x9b964190bb5641909b5641907356419, 0x9b984190bbd641909bd64190bb96419, 0x9b9a4190bbd841909bd84190bb98419, 0x9c1e4190bc1a41909c1a4190bb9a419, 0x728e51906a8e5190628e5190bc1e419, 0x7ace519072ce51906ace519062ce519, 0xbb14519073145190734e5190730e519, 0xbc145190bb945190bb5451907354519, 0x73565190bb1651907b1651907316519, 0xbb9a5190bb985190bb965190bb56519, 0x9b14719073147190bc1e5190bc1a519, 0xab5471909b54719073547190ab14719, 0xac1471909c147190ab9471909b94719, 0x73567190ab1671909b1671907316719, 0x9bd67190ab9671909b967190ab56719, 0x9bd87190ab9871909b987190abd6719, 0x6a906210ac1e7190ab9a7190abd8719, 0x6ad0621062d06210829062107290621, 0x7b106210731062107ad0621072d0621, 0xa31462109b146210731462107350621, 0xbc146210bb946210a35462107354621, 0xa31662109b1662107b1662107316621, 0xa35662109b56621073566210bb16621, 0xa39862109b986210a39662109b96621, 0xa39a62109b9a62109bd86210bb98621, 0x731482109c1e6210a41a62109c1a621, 0x9b54821073548210bb1482109b14821, 0x9c148210bb9482109b948210bb54821, 0x9b1682107b16821073168210bc14821, 0xa39682109b968210bb5682107356821, 0x9bd88210bb988210a39882109b98821, 0x6a92729062927290bb9a82109b9a821, 0x72d272906ad2729062d272907292729, 0x8354729073527290731272907ad2729, 0xab9472909b947290ab5472909b54729, 0xab567290b3167290b4147290ac14729, 0xabd67290b3967290ab9672909b96729, 0x9b9a7290abd872909b987290b3d6729, 0xb314929073149290ac1e7290ab9a729, 0xb3949290b354929073549290bb14929, 0x73569290b31692907b1692907316929, 0xbbd69290b3d69290b3969290bb56929, 0xb39a9290bbd89290b3d89290b398929, 0x6a92831062928310bc1e9290bc1a929, 0x72d283106ad2831062d283107292831, 0x9b148310735283107b1283107312831, 0xab5483109b54831073548310ab14831, 0xab168310ac148310ab9483109b94831, 0x9b988310ab9683109b968310ab56831, 0x731493109b9a8310abd883109bd8831, 0x9b5493108354931073549310a314931, 0x7b16931073169310a39493109b94931, 0xab5693109b569310735693109b16931, 0x9bd69310ab969310a39693109b96931, 0x9bd89310ab989310a39893109b98931, 0x629283909c1e9310bd1c93109b9a931, 0x62d2839082928390729283906a92839, 0x731283907ad2839072d283906ad2839, 0xabd2839083d28390735283907b12839, 0x73548390ab1483909b1483907314839, 0x9b948390ab5483909b5483908354839, 0x73168390ac148390b3948390ab94839, 0xab56839073568390ab1683907b16839, 0xabd68390ab968390a39683909b96839, 0xab9a8390abd88390ab9883909b98839, 0x9b14939073149390ac1e8390b39a839, 0xab5493909b54939073549390ab14939, 0x731693909c149390ab9493909b94939, 0x9b56939073569390ab1693909b16939, 0xabd69390ab9693909b969390ab56939, 0xabd893909bd89390ab9893909b98939, 0xa314941073149410ab9a93909b9a939, 0xa3949410a354941073549410bb14941, 0x73569410a31694107b1694107316941, 0xa3989410a3969410bb569410a356941, 0x3a1020a41a9410a39a9410a3d8941, 0x5a102000521020004a10200042102, 0x539020004b9020006a10200062102, 0x541020004c102000639020005b902, 0x65102000649020006c1020005c102, 0x421820003a1820006e1020006d102, 0x621820005a182000521820004a182, 0x4b182000431820003b1820006a182, 0x6b182000631820005b18200053182, 0x639820005b982000539820004b982, 0x6c1820005c182000541820004c182, 0x6e1820006d1820006518200064982, 0x63a020005ba0200053a020004ba02, 0x64a020005c202000542020004c202, 0x4bb020006e2020006d20200065202, 0x5c3020004c3020005bb0200053b02, 0x6e3020006d30200064b020006c302, 0x64b820005c382000543820004c382, 0x4210a0006e5020006d40200065382, 0x6210a0005a10a0005210a0004a10a, 0x5290a0004a90a0004290a0006a10a, 0x4b90a0006a90a0006290a0005a90a, 0x4c10a0006390a0005b90a0005390a, 0x6510a0006490a0006c10a0005c10a, 0x4a18a0004218a0006e10a0006d10a, 0x6a18a0006218a0005a18a0005218a, 0x5418a0004c18a0005b98a0004b98a, 0x6518a0006498a0006c18a0005c18a, 0x53a0a0004ba0a0006e18a0006d18a, 0x5420a0004c20a00063a0a0005ba0a, 0x6520a00064a0a0006c20a0005c20a, 0x5ba8a0004ba8a0006e20a0006d20a, 0x6c28a0005c28a0005428a0004c28a, 0x6e28a0006d28a0006528a00064a8a, 0x64b8a0005c38a0005438a0004c38a, 0x4c2120006e50a0006d40a0006538a, 0x64a120006c2120005c21200054212, 0x4ba920006e2120006d21200065212, 0x4c29200063a920005ba9200053a92, 0x6529200064a920006c2920005c292, 0x543920004c3920006e2920006d292, 0x6d4120006539200064b920005c392, 0x5c21a0005421a0004c21a0006e512, 0x6e21a0006d21a0006521a00064a1a, 0x6c31a0005c31a0005431a0004c31a, 0x6e31a0006d31a0006531a00064b1a, 0x64b9a0005c39a0005439a0004c39a, 0x4c3a20006e51a0006d41a0006539a, 0x653a200064ba20005c3a2000543a2, 0x53b2a0004bb2a0006e5220006d422, 0x5c32a0004c32a00063b2a0005bb2a, 0x6e32a0006d32a00064b2a0006c32a, 0x653aa00064baa0005c3aa0004c3aa, 0x543b20004c3b20006e52a0006d42a, 0x6d432000653b200064bb20005c3b2, 0x240000000c000000040006e532, 0x9a40000067c0000067400000034, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xa8400000a7400000a6c00000a5c, 0xadc00000ac400000abc00000ab4, 0x100400000ffc00000ff400000aec, 0x102c000010240000101c00001014, 0x10640000105c0000105400001044, 0x10840000107c000010740000106c, 0x10ac000010a4000010940000108c, 0x1104000010e4000010d4000010bc, 0x11240000111c000011140000110c, 0x116400001154000011440000113c, 0x11840000117c000011740000116c, 0x11ac0000119c000011940000118c, 0x122c000012240000121c00001214, 0x126c000012640000124c00001234, 0x128c000012840000127c00001274, 0x12ac000012a40000129c00001294, 0x12d4000012cc000012c4000012b4, 0x1304000012fc000012ec000012dc, 0x31e000000ee0000015d]
private def sub_c_2_0 : List Nat := [0xbdab2ad5aca000b2af6daa596002f7deeb52b28005ee594b2d660720e4002fbdf80017b966df70017125e5f600175667df50015eabcd785757d00029e53f586f9800a1343d58df20017c25f2bb5754d6f880053ea7a8cdf0, 0xbdb65acfd98000b2d66598b3d66000596bdb662ced980017bef759cb30002cb597b3365c005ed59965ecc5970017b566597b2e00165596b5ab28002ca59965ad62ca00165af759ab2c002f7dedb37658005edb2cb30002cb, 0x165d655965985d0c58f65be3d8002cbbda2f6ce59d00165d655ed11e2897bd9c0001cacc827b36002cc90bb3400039598b4966400598598b2ed1d98001662cbacab4566000598bdd7bed0d98000b2acbd98b4166000598, 0x5aab78002c2592242d5000b321c8e2027593694005990e5662d2d9800168886da90017baf7ace59ac2184828050002d1214b48002d159e05368c0059d1ecb5ad1000bdec26d0800bdec22d0000b3c1cecf800b3a3d96359e, 0x624c340007217c1356118b0017b565596628c40270a2316c356303b144002cc599bde1caf6d97b2d69ad3827610c26d504db50bfc4797458cb58149c658e43086aeab54001773073196a8005980e569ad2daa072b7848175, 0xb321caf70f6b38b197788f052c2013da559cbccba18b09cc516f0005acb1814b040760e9889740017baf6d97b2cb7ad52c259ab38518a2316c4d7fb0d09c23cba2fd5ac71847800bdb65ecb3135fe13847974608b181d83a, 0xb4d69ed430a618b9495aeb5c843563ac06202916d2e4000714e330360424188000b317b839599bdeb7966827612c210988fb4d69d76b0661862d7730731ec34000f65df6a1862375c643086aea61800189b14316bfc005ef, 0x5bcb3413b0861284d7fb0d4e0b90c5aee60e63c482d4618c00ba9785f423c001c538cc0d81175618001380c05b4c4180090126be84800031eb50530c05b463c005981ed7b839599bdebfd86a705bcb3413b096116717788f, 0x74c48480001ed7b839599bdeb3165ded11e2f493ac65a42418402759ab382797460828c1dae911e0007b2ccbdab2ef75990e57bc478bd24eb4975ac65ac0a566827612c40862c7120002cc0f6bdd664395efb4c23d77d9c, 0xb3cb396683b074c4451800bde1caccdee1ecc2013ace59a242ce0bd1465d0273136282f848000bde1caccdee120c2013ace59a2885f31309cc101d83a6242f4005ef0e5666f72cbbda3d98402759cb345e84f2e8c105183b, 0x582248c58001f643c962ed17a002f7872b337bacf59d1ed65ef6b0804eb3439ace120b696288f216b6cba04e17ab21608be01abd4068005cab04528be0003dacedee0e566485827146b8d672cd2e83ec8792a5da2f4005ee, 0x12009d62ada59ab380698c0e613d8203b074c4806800bde1caf759e1ed6658402759a1cd6710b1442f5642c13163956998f426301782f56020e8f82fb5b87107c2e10e600176b062f02957e213001688e39c860663c002c8, 0x11e002cc5a601a034005a20e57beccdeeb3d662d380d052b3413b0911eb557731009ab1ed410c21aba806800b3167af7072b337bed100d052b3413b0911f6987bb0c58e43086aea11e002cc5efb321cacedeeb3c23ed3308, 0xb44241862d7001682d2028b436a48608f5d684c7b90b58ab196aad6000304282c1258b54002ed60c63963000b3a3d96c2c50003d97910b0002407b8f70016647b90b5dc3dc000901ee84c0000db3a3d96b89000167406ad1, 0x5c46385212760cc4c28270582c28960395cc290000f6bdf666cf5eeb3b689662cbbda0356c872052b3413aee09ac250a2d85e4b448692758eb01899c5022395682d41f4b74c70a460cc28960395cc4340000db3ab656c800, 0xbef66ed09c55a8c096b000b447196a000b41686d1ad658eb5c85aee21a0f052000bdc1caccdefb44b644859659967814acd04ec250a2c7580714e30e55a8290092c10a0c181e03d31cc481e0005b2b2d660721cab5026add, 0x17e0016c98b316002d05a40500f4283065b0002cf03d07a002d1add6064316a2c75a8002d1df7b376856b2c7b524317588f5b0b58005a3bef66ed0da44263dc85ac509a0f16aafe218bb5631775bab600007209a134005a3, 0x5c4714005a0148b5886ad42eab68000902ea5d4005a0b476856a1c558f6a4862da5d6b50005a0b476856a1c558f6a4862e811f690142131eeb1426ad85aa62d76b061f28dd61af45f62fc1cb0b5b4000390390720016c8bf, 0x167ad102a054001832ed38d66efbaceb465d1822ec02a05400596120b280a8150003dace9742e8002f72ce59c002d05a1148b696a2d62ea42d7703cb52431741c546ebd0e3000b3d7b839599bdf68814acd04ec24e29c6, 0x5a6b0ed1ade0017b56cacb022044005a0148b51772d62eab6c0059e09e13c00015b480aad03045d966efbace0760e9891c6216b14d82c414cbd84918f02a0016c892124002fb83b146c48c61c6000240c618c0016781d83b, 0x5d40016c8e51ca002d1b0409f682cdace09cb90d80f8588b9452aea000b64528a500168d822dc09e139722f51225d969ae5000b64488910003d9782e4000056d0028148b516dda45ac1357697562642d62811360b7971800, 0xb3ec3d7ab0507662d752ef60cbc00010f22043975aef0016888811000168d755a060849ecdace09cb90c72e55ea594c5aea00063852ac431c001662cb24e49c0008fb476818259bb3413d672eb09cb91752d31cab05620fa, 0x59c0e98204f09cb918a59f11e5945f18b582b20c7ac6182b156118c0e61cc002d90e61cc002d917c2f80000d59eb3c002d918030000015b377dd6759f09e139782e431cb197b18f38e62d6490f5fc0000aae3b377dd6704e, 0xb4b682d090c6020017aad65f3682cddf759d67c272ec6080ed8918c216b14d82c414c3017b2ed31ebe4001652c8bad7f800b4662d60add1ca431602c000166efbd9f5fd6689618b582394602cf5ea1cc5f00014966efbda3, 0x61569586800b342f847b0824ec2800303b36b3afbafe5e2c505118c4e05d1840001ecbc5788005c614181800b41684140a45b4b516dad60a05d56010b2580f180850000bfd8098bb3f7decdda0b436a4862eb6020016eaf9, 0xbef67d852c958569449ac4b30b04bc2ff216b70bb9f06045e0005f7b3eb05625a359c0ec1d1c662242ecc0001f46c1742de5d849c5fb0f622000142db09ac40002f361b680520505a9691858152eabb45f90b5bc6c179800, 0xb4ec1d83800b596b6fc800b46b5afbb0db38291895ad001682cddf7b58002d38a4b56002d3da1b54002d3b03b50002cddf7b4e002fc59cb4c00179839b3800179b10b365e051af30000a1855a5bef67c51afa5d428c0059b, 0x7809c005a75b17fc005f80d57f8000720d41a8003103cd7f4005fc62166efbb10000bcd6b5a0b377dd6730a2f167d642ffbf663085afebf8c11762fd0745d97cdfc0009c138b13bf80017303b074c4afd800b4eb52fd000, 0x614b0ad2afe11e49d840c101ab417fae15e4001702cf5c22457080060766efbd9f582b117f0fa256b916800001ab4006800b58b0168800b5809c14800b3a036cf5ee0e5666f7890b443d814acd04ec2568b0c38abc97710c, 0x2f18180060459d8140059bb4168f02000c04c2b01800b4168f01000b4d6a2d55abbf2c1efd5fdbfc49eff8295a2b1d7f95ac0180400310bf1803000006137bf0000028c77586342bde000390616180016d2f2b36c2400028, 0xc1c002f6acb1582b00060923646c002f3461834002f344d8300060241782c0059941682c00609145828002664ceb6d78b14b369c2fbace2e8288c60a2000bfad05a3c1200301200c10002cca004000030359f59181c00602, 0x1586b028fc34002c4d8ac33628002bc57b6370c800c2d84b0be18001812cc61700184f09615c2c0030a304c2a002d1e140018498404fc26002d3adbc240030830824ebaf088006123df08000c1c94707800bf8c36d05a3, 0xac134548df3be97d6fb4e9c0380f02e07c1182b05affbf783306c742362b307b08c2386093e1b4f587266ab9c3b36b0f00026e319c1e1d001675c1b83000b64630c6000a813d4dcc38002c52abb17631522a2aef5db0d61b, 0x596963118005e68cf11000b3c144288005ad7f2d004d250bf9612eb183661683044e24a0003092504a00060241d8840059941c838005aeb8975aed800bab75aeddd9bb5758002b257360710000a1343d5561f000aee5f29e, 0x1d589c75800ab957713800ab75754f55d000b32cb0ea1d4000480eb1d600311e248ad8980059d1ecebdd7800b2e724e4800b2e758eb000b2d65cb41680017b6cb8780f000184812c4a0016659612004809000b2e77f12000, 0xb3a3d9d43a80017b6cb8740e8002cb5972cc5980059d718e30002cb4708e0002cb48a914002cc5964508a000bdab2c550aa001756d71270f05a0eb1c975f8987591114ee0c88800bdab2c538a7000b3165911222001848eb, 0xc5066a1c413528085b2e292220015d2bbafd8a40059eb4408410800b2c668cd00074b04856628000b64420840016783606c001688e01c000165cf29e500175712623b5c49c88c5e15445122a38719898759660e8ea088800, 0xb2e5acb58000e410c21800598b2c8c919000c24909210016782504a000b2d3126200175711dc4b36c356b2fe4e2c12cc30a58434cbc05159049d75acebee0e8e310bc4a0ed6f92b5ea4a0889e53817d155d7baf81b0b8884, 0x24e4a0bc051590c297592b61d8890759858434f062005d871885af52ec0ed6fdfcc4789088a624ce12afa2ab24297ebe47523210d8d8846845af0ecd35530e03a0a76df1602b8a7000e0dd40e6870001665961cc39800596, 0xc24aee2d000c40f5e2c0017e036e2b0001c83686d0017e18662a000c40eec5800180f02e07c1188453aff6117ed87438c1988a3a8a700183934c380018252a30e001808538a7001756e259b59d7dd86ad65fc9c58203a, 0x169f18631001756d0303b5b88d31240c5e8bd0d4aec600016521a4340016522f45e00165229c5e00165a40480002c529eac17ce66cdc54962c53da6b516aad5df960f7ea2c62ac5649effe2c052b4563947602d0f16e2e, 0x6080ed6f9d1c4d8d8005973a2744002544d31d52a000b17631522a2aef8d4002f33198d00058abe769ad45aab577e583dfa8b18ab18927bff5dc14ad158e51f1958bb18a8b19800b576a09382958ec06fd62bc598b5a1e32, 0xc6e00085d9b0db6816d2ee5a8b581e1eb3aec049e15d6838dc000720b41680060ec129512a0005577d31859b5fcc28bc30d40083afbace144b5afe59f590bfefde0cc44951841274e38d9821e5076b7f18000baa49d38a40, 0xc2384b03e25c7a0031de10c25816fde3c001847096072c98ec00613c258e71d000c28bb31c800c6e0a0bc485c70001072003f366efbd9f59cc29640a35ff7ed0fa2646721642800b327e4fc800b362916a5a05ac5d42d637, 0x9d34030fa7bb15900004fdc7d8fc004fe9fea0b1f000a1ea7b0fe1bb15426f9620ac0a46f9abbbb77770d62ec6767f01e05c0f8217fdfbc6983085e35c618871152aaee9531c066c758f6979a40b6661ae6330018f31a10b, 0x759100064361049d6fe4300185b0903bc86002f9da6b516aad5df960f7ea2c62a24f7ff190295a2b1ca3e4200162ec6635548a8b0d576c8200284abb97ca7a68d0fc3d87f0dcedc67902c5d8cc6aa915161aaed8cc0063f, 0x97d3454f5f3ac18cebde1fc4162b20e40c5d90b01e05c0f82310affbf78331125461184f21e48c92900f29d18b38cc006094cf92400647c798d085e3a2ed92000644c2591b23800c8abe72300061b682d1e4500185b09605, 0xc53482bee4ac9d93c005a7c9b938005a00502916d3035a968d6b06a24e79813e4c58e56180e4d0014027ee4bc98002cd8a45b4b52d02d62eabb88583c6027489a85667992c000720ac158005c4baaa3b25000a1343ef92bb, 0xcb0002c758d55795c00605c0781d7fdfbca99563e65600180902655000bcd156540016783386700180b29e53000bcf296530015d2b8a044551f329000b32811020005e686f28800c047d328000b327d0fa00053f2f95daba, 0xcbe0001ca30050bf9059f4cbb1bb2f0004e09c589b08483974005f759c0a17959f09e1397f30a610c4d615fb027970000c1026b0409800598b2c098130018253365b00182460e5a00180f2ce5900181161659000a9151657, 0xa415f705dfbc94a571a60dc7f4026190bca194547653ae619f2b575cb142c2de5bc758f4d21986b98cc00605c0781d7fdfbca39672d65bcc196c00602cbf9800059bbef67ed1b0ab4b66160b045ff9716e65e1467bcf8302, 0xcccbb7338000a166efbe660016b2d2665000c40bae640016b331663000b5a7ed00cc3988005a3bee15acdda12ea74885aee21a0f2d490c5d64d430e610001c8309dd28cce830800c66a7f27cbeb3f80f02e07576aeb14aff, 0x19825f354062e2215d838d1db018002ccb2c3b476800882f5d31124af79a8005ed59425c4b800bda33066000ccb9a734800cccc1b34800a12aee5f29ea32a32f9df2af73c299e1fc409e26d29c51365734000ccb99f33800, 0xb309712e0016aefd5608b146734df9a128c55dda824e0a563daab4cc1effad12c8b757f95a80c1e5f0be5bfa796fa3e5000b643c8790016aefd5608b1426d4127052b1ed55a660f7e6ffad12c8b757fe6458a42dc60b0, 0x2b599e8cdfacc842cccdc4bab9a684a31be498b0fe20cd49df35ccd356871203f42fe88616cae498fd0002cb498930002ca442884005965945fcbf80097f3494866b00136a03289b2b9a8004d39b4ae203000230452a2118, 0x9bf94d3be589a44b80064fa12aee5f5f3b577e94f560cc7712eadaea3334548da824e0a563daab4cc1efcdff5a251d7fe6421799d46199cd0569f292e230fd2fa5fdbfd8008c000b576aad3307bf37fd68da824e0a563aff, 0x53d682d08a46061416a5a45ac841008155da5d53510b9506c0562de1ca381e6a6a000b64700e00016890821000180a42be50017c719918c0b80f03affbf6a315dabac534269057dc178354fe4a52b42f1fd0098794328a8e, 0x3b8770002cb4a09400050fbe586b0fa9eb14a86c5d8c4d566d7f30a2f0c36fbace584b5acf8620deb217fdfbc6842dfa308182b10d82de1a23819b336000b64688d1000a7893a715d6bb3129a0358d8dfa000b3c1bc37800, 0x5b8b7848b023a2794ee3dacdc00166134268001661572ae0016614528a002e22624a090327df7b37682d6a1a44b9b33680045e98a55e6c000b2912a25001712d192709e9018203b5be796541d1c9e001281dc8a92a000597, 0x97d3454fa9ebe6a4684d0fbe59a2b061e555882c561bc833b697e407cb76f175ddc619c2951180017119b66fce000336e6e6079bc0059bbeeb3985178b3eb217fdfbc6842d6130d5fd71336b08250304a2957268b12cc1b0, 0x588cdcd80d65bccdc002d91ac3580058a9a3397392ae54362f39800bbb38739000a1f4273467100142e82aaecd000280d005058cc004f0a669e30f000a1f87d3d4e9be20028f4d34ee4b8005f1230460006335184630312e, 0x5219d6b0d60a5f8e33b000ce849d545f759c0a2d1d9f09e1983630a2f0b21822ec5d60e8e310bc4a6a8d2365cea00181b08b36bf98530dbeeb39612d6b3e198360c1589661822705c86c19bade1bb9d0002d91ba374002a8, 0x2f0b217fdfb14687ed1ac25fcc2060a4ab319e1823134e19e4000beb377decfafe58430560affb30b99022594551c73c000b145e2cda90ceb586b052f90b62ec62a2cee002fa5dbc9543e84e71c3f62b39aa4cd762d50ce6, 0xc138db1b000c059df3d0004f18cd46277a06a0ecde76a417d2fbace6145e2cfac85ff7ef1a10b61ab5a87e71c3ea0735d8acef5dd50e1ab176314f0620dcaba97e7924e13d75aecc4a680d6363cee000fcd9bbeeb398559f, 0x4625f4d153ea7948d0fac147a6992e519336f8d8ac8387955e42cf79ec004bebe6a7d4f560c0b80f03affbf7833041189a2a44974cd9a747a87d09be95933d61fc3562b20d2ac818871125461190d316363cb9ec00614, 0xcf8002b0561be987ec55095199c548e429a64bab2603c0b81f04673c433373b61a5ff4aafde0cc44951846434c58d8f2e770018fe80a7bcec00301673ce6002cda784ef40d41a8cc6776efa564ced4833750fc3f9df39e73, 0x6084ac1d305cfe00284e7b23143d575f4c3f62f3bcd856d62b38a8c50d47a98d95b28a168d29452f39663a7bcfc002fa61fb159dd4f67151947b3eaa9cf95d950e7700147a83a93cfa002b0e77a3d9f14a677000aa154d77, 0xa009cf410005b232865000a137d30fd8ac1188702e03c0ebfefde0cc44953219e56109888c51ea62a531c52a9ca9ef1f911c6c4440060222244400612611a0340800c299ff40000b405e2cddf7b3eb216730a5fc49d38aeb, 0xc8ab834380010cb597cda011166ec65f7b3e62f4359a11e59567ae0122b80002c259222b430005b222044000bdb65c4308600183b42e85000c24936850016596517c2f8000da0792d4e8742000b5d3f7416830016baa0d44, 0x56965744000ac15854be7e0019ee84d0f55c462fa61fb1562f3be7e53d7ceb0642c0781703e59c118857fdfbc698331110b4a8c2308e81c31913239271ca34c88a8c27c32b41b8c1d646f423af8ea5f342bd6725a1c88800, 0xbeb872804eb4f0ebc0028cce3582b0e42c0781703e59c118857fdfbc698331110b4a8c2308e81c319132392727c394698ca7183ac8de8475f1d4be6857ace4b43b920014255b50fb1587efaaa0c3937275a814ef6125fe7e, 0xc238ef0c2b42a031c728d797ee149be8b000b646b8d7001a22cddf759cc28bc59f590bfefde0cca2c36fe2003e890528c6cd14002d3e88d12002d00a45a8b5b30e880014273dab6a1eab88c28cd079c54ce8872562e9ee1f, 0x5ff7ef066224a8c2308e18c86988a80d73cba3747e3614eebc0029956d3e2b868ed1e0014f5f3ac0a5f470001ca31c9bb85d1a002cad94cfda30004e5ae9582b0d099b0ada87e1f541872bbd70c7f3af3f689d1565303e59, 0x4628f294a3555d42d3b5429ee70e910015f2b361f52962ac5ccb5429ee70e90001656ca2b3d1600284e7b9b0ad888d0f55c462b0d6075f4794a4e5d1762ac5aab4f78ff462b450d5f25fd66ce390b01e05c0f96704621, 0xd2fa60003030a09940ae970016b106a0d00168906a0d0016b0fd69600167f01e05c0e1b31085bd24bfefde34c45a4c85e948709ba3be950018393726e000a331d63d3306a9aee94000bcd1b69300180908e9200166508a11, 0x42a86a653a81d65b0bfb8c7a61e2ce0001205b0b60005948550a800bdab284a0940005e74d63fd360017997ad340004817a2f4002cb2ca2f25e40030920c4180059920c418005a7923244005f808210400666947a64005a7, 0xbbb77aef000bf016b4f0006124f34e8009fb40139e9c000c425759c00151ea31d795c0017f8f9615840965a05db6907c800bf38bed462324f69b1fc910424198ccae199a6ece4910017e2ce59c00166ed02d614967189094, 0xb4cc1efcdff5a2bfefd519a8f51ace69cd3ba7aede9fd4132eabea1d454a6c52a0d46002fc637d440033ea7898134d49ea100169d866a0000292d05a360649c13ac7602b596a2da050c30ee94667cc30005e098f77b4f800, 0x54ea9abbea700199ed5dfacc842ed4127052b1ed55a660f7e6ffad12c8b740a2ffd3f8028d6a5082de35300062075f528006200500a000b2c242cb81402800184958d480016c8c919200287d0955caeed4127052b1ed5daa, 0x5b231462800b587d754000beb7d287d0955da6106abbb5049c14ac7b576aad3307bf37fd688f95bc3957fdfaccb9c751a8cd2c3274cbc71bb5f2fedfed4993aedea6a2d802b0d57d4eaae9dea6000ac55ed0baaea333ed1e, 0x150aa29d7d5a002d11fbd58002fbace09e13989b144c7aac005a7d55aa8000285b61345205002b682d22ed5a8b58ba90b360b785fb0bb46c0c9382758ec056d57aaf81a8f3158d53aa8003d56800b7548000e40b416800, 0x5c4489628b73cc992d22ed0d498357d57bde1128aa60000684a4eb0089038dc01e7da1100059eb440780f000636d083eeb0000b643e87d001ab95853bd5e0015d2bbafd5f555eae0016913226055b4ee522ab42083ec7260, 0x6036a4861221ca2fd742e2626b6124ac04c075d01d0d5266842241b3faf16508d61622ceba044001682d22ed2166c16f0e55dcb16d0ab0a7c6b552c21406f16508d61622ceba2030017b5658b11620016b1752160f0865a9, 0xb362916d5a05a8b58ba90b5dc0f180d74ae2539301e068ab88000720ca980005a9b488146b4a14b84790191e001675cca03000a373ea64b41684142da5a96916b6ac0d4bb4baead3cc42d62aee0f05a0eb1b016e1341e2de, 0x23ca4d56d0d560a96abd3ebdf4549e05a6801100050da0eab556800b37682d22ed148b516b1752176856d2ee0784316e97709a6c16f0bf6276a48f2e27322c5f691e00047311a037da001662cb238470004609426e9cc800, 0xc7c478739307106220202f43cd035682f000b290f21e0016781782f0016747b3ab710000480e71ce002ceb8823c00355d9b148b6ad02d45ac5d485aee078c0426ac516e79b565a40d4a373ea64088bb4d82de2442fd89a49, 0x59c0ec1d1c6216bc4d8127588ba16f8c0088c156410e054002d11c80880028351da6aa373ed7dafdaaecd86ab41684522da5a96916b1753cc42d62aee16e0f180da9218ba0222662492f9832ed4ec6c2614d59e4b7b250c5, 0x15f93b4c29ab3cb252829bf36a0328e98a4394ed95310002cf05c0b80029ad7ea3b41a5f2769853567964a5041126fcda80ca3a6290e53b6549800098b3694d90e000395540d72a0e602200002b690155a0608bb2cddf7, 0x756000728c74884ddd58cd132ee2369fd836002f6aca132264002d919a334003ba70841dd5800a8551539b990014004959fa4537e6e9d618e199bb1ba102ee9c40005b220440800985357254fda0130d0da8e7f737c9b9c8, 0x390eace40007576b9393ab00166efbd9f3166c1625a359d9f67ed004367d1c43993aceae6d406836ad757cf4b0ca1156d95536eac0059f360b10494da56b360331a46ecd70dd19182d06c00090322644000c726f06dd58b1, 0x1624c0003aba0024b3eeafa4b08463a448c0dd81981f08b1b6108000e411422800b321c80f81f0001c8198330006e83fbba8c0002f6d970fe1fc004da80cad67a586508ab6caa9b842002d7272756002cddf7b3e62c93adf, 0xb377decfda35d8c116703a38c42cd82c407649d740f802a3017a98b2605d847d9ab4abf4493051cab7d62d7dafc5d189230a6a17105d06a3aa373e9883913c9d5cfda0086cfa39971075a10c1b18e912303760cc081ddc97, 0x51b9f6bf02f02a9996dd9b2617dd67123b4767cc5ac16083001d2f505e00017d7ea0d4769aa8dcfa0553302ab377dd675a3b3ec117603b07471885af136049d622e81802d97a98b260a4c6b950a1a80d582a554f63898000, 0x51b434981c880ca0a81503d5766c355a0148b696a2db5ac5d4f310bc960f0923017100015858eb0caf0e4000a3b41abf57da6aa373e82f53ca4286ab02613613b1889aaa9553d8e05e0014c288b2b6515993000141a8ed35, 0x151aa3afeb400a0522da5a8b6d71da35ac1242d1274c52b813d7958e79980924278d0092000520a7946e7da1aaed582b19a3639528a202ae22bc2625c766efbaceb3e139722f031cb197b18f38e62d6490f5e00013b29e, 0x9809e265d009cb6bae25d6d61aad059746080ec1d31243e8c33920445521f58800a94a3e685ddd6000017d1da0ca79482f0248289c467d9a33615b298b2b65210af000106d46285a8d0840028d51951e0d80098141d3ab88, 0x254002f6acb1682d00005040166d675f70ccaa03659fb467e4ba3045d80ec1d1c662442d0fa263606916236518061d87c844c482ebd6b20019f758a939a69e265d009cb6bae25d6ce4a3ef04c7bbdac40059bbef68d671f9, 0xb377decfacea0d4773ecbe0d9ac5540669a69e265d00b5d712eb69fd649c138eab5c8c52bc8b4254cdc728c1d66b3d6159ad620005259bbef67c39d9a5feb0964ac8127acc002714e0142cddf7b3eb397ab0f3160ec952e5, 0x4ed680140a45b4b516dae351b68d6b04924e98813d7958e79980958d68a0b5aa93a1aac158aa5b1c124004da80cae6caabe537435589c8d6a00281d02c97ad0002f005f4768367d836a36a3124d62e213aa939a7ac800050, 0x9012000303b377decfda359cbfabe53417d695610c1588b057fad05d6b86cc3045b89c1721b05bc245811e53b2fa8905aea858f897a739e2d282b924000b309d920000b316592014400017d1da0cbc3592bb1452f97f124, 0x1694d13b1240914c0fca461d287f1f27325f3c66a0c527736a912b99b85371238489a268920005b22684d000598534a6800606bfacddf7b46c205f2c2183661822705c967d622a834a976b140f4084ec000901d23a400072, 0x5d628a9a1d97d4482d7542d398f8922735053c49200005e126be262606c205f2feb36b0860ad05d628afbd9f582bfecc2dcb4ab12d1b044e0b90d82de122c08ec9e57d4482d7506a3aa373eabb5d47c17d3135ccb3972ae1, 0x6102f97f59b584305682eb1da470a6af08620007b4315e00005f59bbef67d7f2c2182b057fd985cc80128a268e0b8c00049af80bd313036102fad2d9bbef67d7f2c2182b057fd985b8b12d1b044e0b90d82de122c08f2ad0, 0x5c86c16f0916047c1672e5592e344109a1ac2c5b6c098e28bc10cb696c0026a3035fd66efbda36102f9610c1b30c1138313b3eb057fadc59cb96d2ad05c2b247492f6941b02413b9bf0c5c20821342c5eec3f394e1000303, 0x4c4c0d7f59bbef68d840be584306cc3044e0b91682ebb3eb105a0a29a736a6fab94c32d87691c29b0c61c99635f65130800120658cb0001ed0e61c8009a6aed81b0817d66efbd9f5fcb0860ac15ff6616e5a558968d82270, 0x606c205f59bbef67d7f2c2182b057fd985b9695625a36089c1721b05bc245811f059c3343db1f6d617a5b000bdb65c3d87b00135181afeb377ded1b0817cb0860d986089c189da5b3eb057fad05c239cc8b4a2761209d800, 0x626918fc9e55a0b245a0a2a3b419c23ea0f472930a935506952eb8898aaec9d89aae28111547113400181d9bbeec205f59f5fcb0860ac15feb3acc2e596ce28a08ea71ae9c4d18581226800596594614c2800598504a0800, 0xbbe268005001358f84d00009335260924a8c26ad75c4bad77aeede051e268000499e20bebe26260766efbd9f610bf85f2c2182b12d1d986089c1721b05bc31567057505352d2aea582bfd6e0916047c17d2e6a68492a321f, 0xbce4ee70a900cccdea62bb4c2002f4290bd37a89d80005e126be262606c205f5a5b377decfafe584306cc2ea582bfd6e2c4b46c11382e4360b7848b023e0be9735342495190fb1348c7e660cd4cf0b8f13de01356baeb5de, 0x5bc245811f05f4b990fb1348c7e4f2ad05c2b385a0a2b5d712eadd64c39e2b2a900cd53171cbd090d3e188e92d0fa81780017d696cddf7b3ebf9610c1b30ba960aff5b8b10d82de122c08f82fa59d342ef848bc178571de4, 0xcd2f95d86c66e9840059f50415c62b2d24800282d1c52012400049a68492a309a4e60bf4e63e05e00017d06a3a1269a09ad42aec925464e75f1313036102fad2d9bbef67d7f2c2183661752c15feb71625a36089c1721b0, 0x605ac4f2d47280759f533500141a8e82f0934d2bf57c5762d1316a1606c2260cf19a966d7f0bebeeb39615a3b3e1b060ac4b30c11382e4360b78922615c3a0e805c4bad9c947e9fa289840059f53c18868b355c2002cfa90, 0x3581b9b4ba7000a426c2b6531656ca2b37080028351d05e1274bd9bbee1b16726117cb085bb3566a0028351dcfa0bf41a61b4767ed059b5fc2fad2ac2182b1160d985fec116e2704e3aad722d0af34c0d82eb144b7848ae1, 0x5449e604d8eb1aaae5b00055ca926ac090009868351d05e1274bd9bbeeb3ad1b3561013d313045d95e81d1c6216e1285e6874f3615158eb1aaad9a80036167d5b68b57c1c4d73a75576395e1ac0dcda5d380036167f0cd8d, 0x5ac49cf3027c96b1c916b800130a6aeb6a17ac9512a4cafadc002909b0a614d68bd6c0013082fa3b41b3eb35afb4d65b4d8d629e6616b2534a6345b3500130a6ae4a9bb30d476b200130269a93d620033e849520aa285cd3, 0x6080eacc0c060abb0e310b24e23ecd5a55f25d82898bd060ed6f9d65d6b0922baba013f4fa0494f231d8da909bb1822fbed636001f68b17da00072d0b55a348a43b86360758d8005b234869000d5766c355a0148b5181da3, 0x814001182bb550a88d24da80d95d5ad92548a1345d701c826e3e40a20e26c0022a1375b1da3b535226c000903526a40059d1eced5da800b3a3d9da3b4000b64720e4000a426c2b55313db45a84d720000a850b36b3afbda3, 0xb465d047b045d96681d83a38d662d2ac25d6c496faf92163005b21b3ac62cbb305246bf42431bd7342c4dcdd814fb59a80002a142cddf7b46bb1673040747188588fb356957c976076b7d75abb9b117d5a87fc4936901950, 0x3e9a86cddf7b46b3930d7a9d502905eabb8975a939746097741d83a408c491821b4551f35c800092a4285aa2cae9fa04c0a0009868351d05e12741b355775f69aeb77574027eeb802a1413359b4167d1845f759c49c28a45, 0xd720019ad06a3a0bc24abbd2f9f758d9b5fca0941df7a0540ed1d9fd42e66a3eb9144989840beb4ab0860ac4583661682ff608b7175a70280b90d82de122c08eb1e57d428800335a0d47417849577ac541a82a0540dcce97]
private def sub_c_2_1 : List Nat := [0x8c0e99018772e050ca83da82c39f5d000b2d65cb817000165acb96e2dc002cf0580b00000a850b36b3afbda36080eacc0c060abb0e310b24e23ecd5a55f25d81dadf624bacba4d59e4fec7ee527db8922f8fd000a0941cf2, 0xafa98567174074c491820b66a0be8ed067569fa7fe574f93aa809f4d755d2b8a044551f35d80002a140fa59b59d7ded1b04075660603055d8718859b024e23ecd5a55f25d82898b076b7d75ac9584fb62f9ba3b61fcb7624, 0xb3d6880d81b0014d4938150a166efbda36080ed6f9d648abb16703a38c42cd857d4c25d1892300a282d9a82fa3b4187e858757aee7fd0b53c188d03513293aa809f4d759487e800a6a49c0a850b377ded1b04076b7ceb245, 0x8be6e83f96ec492826aa033e65420b0fd001688f99f300049c0a850b377ded1b04076b7ceb2455d8b381d1c621623ecd5a55f25d82898b5d7662eacdf99f5d2b88d72a081101b1d4bc17a2fca03b65bc0dba66e45c35d000, 0xb46c101d598180c15761c62165da501073747f41045f63a1e866bc12f6002be8150a049c47d9ab4b66efbda35d8b398203a38c42d7c9765fa122cc0c060a6c02898b076b7d75a614174d59a82fa3b419229d61fa5ef5d3ed, 0x5f25d97e8484c25d01db12460b7d80aeb592b0905b3505f476830fdb5d50aa2d2ca433fd0fa733f2fb6809940ae5ec8a8406341eb54970287005f3899c4880c7e8001de50da9b4b0bc50c00072080100000150a166d675f7, 0x4fd95cfb000b447d8bd800d5766c525a0b46c0c9382758ec056a2d63ccb68354c29ab929474ffc4fae2f7cc62860028351d05e9859ad7d814055333080543f47e800afa0542812711f66ad2d9bbef68d762ce6080e8e310b, 0x6083001d2f524400355922b37680522da5b6b516b03c2ea42c91000a0d47417a6166b5f6055350923f755a64b361aad05a1148b52d22d65da5d4f310b5c46c16f0e5286eacbdcffd71404629f6a16a79008d17723f40027c, 0x16b9394c29ab92851000a3b41930b351455f75c82fd623f6cdafebefaac5b5a360966017800b402916dad45ac2dcbaac51fa0019aa61a0d47417849afbae7588fd2440bc0012202a14133123b36c22fbace0a368cc5ac1, 0x8ed00400535afd4768318851aa4e86ab054ea96c73290009d8fb50b4c2000142fe4e29c1725f7b3ec205f2c2182b10d82de59ca78310d165250c002cebee0e8e359858a37c91000a6b5f6bf51da0d9f758a8d4f3ae75b8b6, 0x1231a989d35d73006793ab3a73fe80c5a483168006b9050bf938a705c97decfb0817cb0860ac4360b7abed7e416b3a9a82fa3b4182b8c5286986614d5c94ca60550b4f995e00aa0b1563155c01000bfa6fd74ae29750222a, 0xbdf7bc0057dafc0a105afebef67ed1d351440bc913045d49c138ae4626c205f5a5584b2460885588b04d82ff5bcb996e09113d1a8f82fa8b54027e9f448286e370be0000a17f2704e20bd725f7b3ec205f2c2182b10d82de, 0x2b19335ce3ec97404629f5d749854f0d1402ee45f000afb66d6d57e149682d1b0324e09d63b012b01a96a2d63cd4d45164cc7d92ef78b6a3b41a614d5652a3a052e2d74002cd8a4b4168d8192704eb1d80ad65a8b6b13cc6, 0xb41684522da6061416a17bb476916b1275da5d4f3027216b1cd83015bc56072e4ba0231530a9e1a2805dce4c0002da9a8a2afb5fa830beb361aad05a1148b69818505a968ed22d624ebb4ba9e604e42d62ac736037d80ade, 0x36167d4f062340d475d0000b06c2cfa61328a78311a06a31680064c050c29615a55fd7decfda316d5f6bf02f61030562598582c11752ff4e0b996e2e4360b7848c6a3e0be91845a5f40029a8a2c7dae6bed7ea0d66c356ba, 0x65302b5d9127f686f5e2503b8a3a909d648b1775d8005fd89e62cc64aa80113474d780017f6bb3e86c65462798b3192aa0044d1d35d8008dc86f5da503b8a3a49c419be074bfa936a3aec002fec4f316632004ab24f5d800, 0x4ec7d1cca1b81475922cb0ca4449f6bd18be1de303d1001932fbafa09e0a1855a5b46bb16730407471885af92ecbf57f598180c14d857dafc5d01db1246049d6faf241767e9a8a2c7dae45b02fa3b4182b9948b5aea614d5, 0x30660c004608bc47058b167740835d800bdab284b096000240788f1001932fbafa09e0a1855a5b46bb16730407471885af92ecbf57f598180c16bed7e2e80ed8923024eb7d792c958482e9a8a2c7c2f817d1da0daee79501, 0xb4b68d762ce6080e8e310b5f25d97eafeb3030182d7e2e80ed8923024eb7d64ac24174d45163ed722f817d1da0c9d82c45a815404fa39943675922cb0ca52dc890962f9aec3bc467610c058bd10005bcc1c4688c002cb2ca, 0xa6a28b1f6b916c0be8ed065f449c27974608bb01d83a38cc496faf92168c0bb3d1985356793290ae652056ba88daf1281dc51d484eb2458babe8001f473286ceb245ca589311c5e88c002bee4c5e4f4478df75f413c1430a, 0x802003262cebef4d4515010ae0a1855a5afb5f905afeb47ae45b02fa3b418c6230217005822ec0760eacc1948b4be4606ba985354bb30fd78ca493a5051d0296fd213b875922c5d7a200326028615696bed7e4177ded1ace, 0x48b2dd75af2b4abb0c610b5f25d97e91260ab085f50631136a0304956b6494221dd1658dfec5ad7878de90778c117df891c310002cb9e33c6002794ea757af0002ca43a87400535afb5fa8ed06551028c46bb00137f292a8, 0x7f2620003b02de6762fc2d498f48006b9afb5f8789707f7af22d1e3001aee8ed35145ae726028afb5f905df759cc2acf8b6592be8f4ac85ff7ec51a30c7cf44fa21b802e66d1afe05f1bb2eb040760eacc0c061e49d6f9d6, 0x5f476836b9c7d932fbace05168ecfafe416c2ad2ac95e4be8f4ac85ff7ec51bd13188c0fa39943642e3765d608bb01d83ab30be46017661ebf493a45224bad6fcb73ac258be401d76621498d72a1314f1bb07a460d3b329, 0x624304532260551ed7c000b36c2964da559d7dd7f57dafd971382712559781d2f81467bcf49f08d47a4005f7b46b256757e3c60e98265c4e09c50daf81467bcf49f08d4be80012a6025d2fda1b3c60005f0b6a6a28abed7e, 0x4167d2fbaceb467a4ba3040760eacc3121808c187c6e488f44004d19b0ad67ed009b4a4d56d0d560a96abd3ed394557c6885fc82cfa2004e09c72eb1361124d28b290000542859b6147d1005f759cb0ad19746080ec1d598, 0xb3e62c530e5602b268ed069b13455a930d6ef467b4da50835f4583f0e25410eb8571d20c3b93a386cf4980005984e89d000b3c0fc1f80031141abed7e9b14d4986b251a28b26cfda002d817d1d652f4498000afb5facdafe, 0x5e47d1058bed6f42de8c011363c5d843016226c005351446227ed007335f6bf64db36b3afb82f16cbf9855a55f47a4ba5a36080e81db124616606030f48b2dc4b1275d6bc9059f48dcbb0e310b5f25d97e91258430415305, 0x216301181b061e9165b97c260aa0331a4136a342e35c136000c451da0c4c1484beafd5f69a8a2c9b66efbda305e2da804fd5fcc2ad2afa3d2bb167304074718859a47325d01db124616606030f48b2dcbe09624ebad82ac2, 0x5fe9c138adc5c8b40d82eb5bc480ab891604794eb3ea17c0027ed005212f95de7dd4306e85e6854563ac6a7b16c00017d1dafd5f69a8a216c622804fd733936cdafe6157dd675a5b4767d7d1e92e8c117603b07471acc312, 0xcb8b710d8a33de7c1811c300166efbd9f614b25612ce1ca24d6f2c8146e9d7f90bbf6630c4000b377ded1b0a584bf84d82f17c3058412709e91711b04076b7cf29d6c4917898000b377decfda36156957f09b58966160b04, 0x5bc245811f01479711820b626c233ec1b96d9ca93a044549663b1ef0012fa68a903d2002cddf7b3f68d855a51360be8ed06a013f5cc8b69b13466eab65779f758ea183751e9a2799b84c2bd384a179a0c459858397d822ff, 0x582bfd6e2c45fd68d822704e2b90d82de122c084dd06a3a7a4f41f0146c232e2bbcfa70ee25aebacb2417a0b4607bd254623ac6d6a347243e7bc005473de7bc0059bb30c2afbd9f582bfd6e5a5588bfad1b044e09c5721b0, 0xb4abf817ac4b30b05822ffcb89c138adc610c4d721b05bc245811f01467a0f7d34af9a85250be9a918aa307a36a5a10fafacf19c8da8003e17decface5501986b37e3c25b90eafa0016747b3b143a001855a5b37662fbd9f, 0xb479c90222a7771c458ac1001664841080016b91d840858c90c81f0001658c8190000240c31860017b56509c138000f4a0b460e134fccb40089a421ef00141a8e89b3d2aef3ed9bbee1b0e1dc4b5d75aead9fb46c2964ac2, 0xbef67d852c95846d449ac85fc305841275d73c49b8c69a83956f2ceb4613d8203a38c42cd80c060a28c361c3b896baeb5d55e40be5b986820421a5017582aa0331a46cabe80059bbeeb398559f592b0849ac85ff7ec518e5, 0xbad66d852c958424c51df759d67d642ffbf687cfc9ef9e231a6a57ccfa32d7f0c161013ed28e55bd68d8203a38c42d7c9765fa6c0603050d97541789c30c7c17d19064005d60aa80cc691b29f000141a8e89b3d2aef58d9b, 0xb16a87392a80cc691bf3230feb040059b59d7ded1b0a584bf8da8c161013d8203a38cb24498a3b3eb2060506a3a26cf4abbd639f4361c35e40be5ba3b22faa478c2c2cc5e61e97900141a8e89b3d2aef589b5d4270ee25ae, 0x5825e4001c3b5c724b45463f366efbace61567d64ac236a24d642ffbf628d0fd06a3a26cf4abbcfa32f50afe182c2027da51cab7ad1b0407471885af92ecbf49383b5bfac4365c4bad75417cd45f48ec204a8a1f87d5758a, 0x5779f5469c3b5c9cb50dd5af9304984dc516a115b591b2536142a97521450f7800a0d4744d9e9577a86cdb0a584bf8da8c161049efbda309ec101dadf59d67d64893590bfefd8a3387712d75d6a8c87cfc9efaf87c0f2979, 0xcfa70ee25aebad756a3c1b4e44c26e28b508adac8d929b0a428be9f52e6d400506a3a26cf4abbcfa6d4bcd47a6906dc24b6a179a26c1882f2000dad06a3a26cf4abbcfa5e5469ef7092da85e689b0620bc800a0d4744d9e9, 0x55d62ac5c855f4002cd9781477dd6730ab3eb217fdfb43e7e57f2704e2c2189a465c6b04004bdbc1778f800036a5e698579a0d4744d9e95779f4e1dd5b5c9c8984dc516a115b591b24a14f78002f34c2bcd06a3a26cf4abb, 0x3de7c0764cb5213615b298b2b651428ec00166cbc0a3beeb398559f590bfefda1f3f3712d718c21768d7f20044cb05822ec0760eacc0c061e49d75adf3cabe9281dc8e11051d91730f2a0e49667a709c760ec0005e287e1f, 0x54b92a6d4dc572d28005d5b5c9c8984dc652001532a5b1c8ec002b156070ec71ef000ac152cda80cae6c41c3000a0d41502a069ccda800d63a8541a82a065e40009b05f476831c3b5d712eb1e95779f758979af34c0daea1, 0x2f2aec2482f5627bebe4c1a989cd484ffaca8ee71b8551b9e5a550fc9ee14004ffa3a26cf7d7c56366efbace61567cbc2c85ff7ec51ac25fc0be71cda4088a95cb2969543f27b08183661682ea5d722088385000ac69fd0f, 0x31842ed1ac25e4bf9072a14675b4333bb610305255988e6c1134a70626f480059fb4649c27aeb5d8048ca1a46a8eec005b1b5eec4002bba1aa7949d4cd6ae9c000ec36a7e6cddf759cc2acf978590bfefd8a343f41a8e89b, 0xbab711f54f884364ab6bf9c3f62950d8bb189f1f500051ca5a6e3f9000ae5454dcadb92b0fd8a54362ec627c7d4000dacda572a1e6e64ac3f629e958bb189f1e900036b3694559b59d7dc2b9f961567cbc2c85ff7ec51a1f, 0x590bfefd98c21768d7958ab02acaca87146649c27aeb5d8048ca1ae6b10b00059bbeeb398559f2f0b217fdfb1468cd071f943f68d612fe610305255988e6c1134a706268cc003fb7f387ec5d8c4f8ff4005b6b04fec004ff, 0xb3e5e1642ffbf628d0fda3584bfb0fdb6c94acb27b0818292acc3044e08cd89809cf1086b80090006d67fdd5b896b9d8db4b6a5e55d849694e9de92a87d4a1e7c4217fb0b30fdb67f2a1c0059b59d7dc2b9b52f028d8559f, 0xa2942cf8694000dacffbab66d675f70af3415d978146c2acfac85ff7ecc610bb46026c52a146649c27a40c9ec117650f07665158adfd74794e8d4cc4d882b82b850b3e004800bab712d73b1b696d6681f9b377dd6730a, 0x5ff7ec51a1fa0d4744d979576125612fe05f342774ff50e025d3ab1a7f43d52e4fd6ac22a60c1521661685655d4bad0222a2212200480036b3feeadc4b5cec6da5b5012d29fdab27a5622dba7eb16024005887f7872dcbd2, 0x5fd36a032b99b73f02c4216119e460d62588198d82de18a3599642c00168c9384f4a0c117603b0746516faf9d74794ee1768cb084005ddbbd79af0de47fa001d3eb5562a969fbea0015e4761b53f366efbace61567cbc2c8, 0x59d7dc2b97936b305f52bb2f028d8559f590bfefd98c21768d615a55fd4fe879c34f90b154421ac4c233c8c19b6b12cc28a50a6c1825845bc8cc62d5728670c001b52f2aeecd9781477dd6730ab3eb217fdfb31842d615a5, 0x5de28d6730a5ff7ecc610b5e404a6dc0652635c220f08b4674d1b51846074ce80012068cd1800b365e051df759cc2acfac85ff7ecc610b6aaea42f0766a2dacb6c5a000b643b076000b32cb0f01e0002c5d8c4f90b00059b, 0x5761249dd9b2f028efbace61567d642ffbf663085da3b4abc97f02f0129ce60bea7fb76e80cc60ae70d58aaab150b11992709ebad822ec2560eacc122328c157c99dac4aa0333bb33a0010719d5426740059bbef67cbc2c8, 0xb5c1894f59f0b07475d36b3206e03dba18b4002efde7bc3792118001d86d68351d1365e55d849af26753b28d74eac4f7cc1a989cd484d09ff596d75d57d44c152cdc9b4ae4ce800b1b63950bea0015e4761b5a0d4744d979, 0x630f10668cd00141a8e89b1d85e55d84936ae15d3a8d3f24eecd9781477dd6730ab3eb217fdfb31842ed1ac2b4abfabe4c1a989cd484ffacb76e11e7924e13d75b045d84ac1d83ab30b7d7cb0519716a8128750e000d05c4, 0x141a8e89b1d85e4dab8574e7e6cddf759cc2acf978590bfefd8a343eaec2498c21768d615a55fc0bccea874168c239117494921843045d849c1d598244bad7cc8a1965d97e84019b211e08971a57126299d0004140e9fd, 0x5d849c1d598244bad7cc8a1965d97e84019b211e0897386000cee27a0d4744d8ec2f2aec249b570ae9d46d9b2f028efbace61567d642ffbf663085da305f5e6a41f0012a7aeda73aab404e18575550b11984f5d86535d009, 0x5273695ca9b539654ce8001d86d44dd06a3a5e55d99d01270e60d4c4e6a7a6480900067713d06a3a26c7617936ae15d39f9b377dd6730ab3e5e1642ffbf628d0fabb09263085da35856957f02f4168c23911749492184304, 0x182b10d82de122c08f2ad05d655c8818e36aa1c2baf24670b15561fa7e770a2a7c6d6f680f0321f84ce3dc08430f10005991f83f000554aab865c280059d7dc2bda33fab79760c5286a1c00057329ae8fe800b89314e1800, 0x43f41a8e89b2f2aec2498c216b0ad2afe05e9c13892a626c201d18e48c3056e2c45a06c175ade220245811e58c4764e53c4a1aac6879dc6d60781948631c001855a5b377decf978590bfd6703a5b828efd98c216b097f308, 0x2f028d8559f590bfefd98c2176957c9765e51a4dd1db953194841197d6fac00623c491a604000b46c101d9275be15d5dab1a1e8ed3b4da9beae66e623c491a4333bb7880007659b59d7dc2b9b53f2c2acf978590bfefd8a3, 0x8c4aa0333bb31c002cddf7b46c101dace074bfacc0c061e49d6fb055d85e051b0ab3eb217fdfb31842ed2af92ecbcab8c087d647058a4c71f194749b80f65b5d0c62001675c7b8f00166d675f7b46c101d2feb3030182aec, 0x84776de2000bc189ebe0ec36a7e68351d1365e55d849b365e051df759cc2acfac85ff7ecc610bb46b0ad2af25fc0be64a73bbd3c66a5db0aea1dc298e608bb01d83ab30be46017661e49e10adf3caf1286a8d19787e162a1, 0x15c333bb8c4002be09bb377ded1809a0d4747617936a674c72c16080ed6703a5fd6606030f24eb7cf2b0a58567cbc2c85ff7ec51a2640087c6082a3f229a430cb57612546aec3864ecc610b05f59547c623fb3c539cff, 0x15f28351d1363b0bc9b5012674fcd9bbeeb398559f2f0b217fdfb14687cc610bb46b09792fe05e63900226582c101d83ab30300608a661e0aa431275be795e22a88c536a78ab95149ce7fce3a0575547a403a35c31318e, 0x36b41a8e89b2f2024ce9c33f366efbace61567cbc2c85ff7ec51a1f576124c610bb46b0ad2afe05f5f0c73c40aea1ea420044d1a960b040760eacc0c01822998782a90d08546e1f31c000bc58a859216350009dd3c539bc4, 0x19b211e08970120028351d1363b0bcabb0926d40499d31c7be86a8d3864ec17d798433b939d01bb6ff4f84210006d6cd9781477dd6730ab3eb217fdfb31842ed1ac2b4abf82ba87a90b0635304c3f662108c1611084000ec, 0x2617226e5ca50972c03dcc19a0028351d1363b0bcabb09366cbc0a3beeb398559f590bfefd98c21768d615a55fc0bd0f9f936a024ce9c331c7be86c214168c239117494921843045d849c1d598244bad7cc8a1965d97e840, 0x5e45f8744b78982701b1860f6d01d29084900003903606c001665961d03a00030ab4b66cbc0a3beeb3acfac85ff7ecc610bb46c101d2f92ecbf4d016d8cadd02198e00141a8e89b1d85e55d8490135193b542b8971a5e5c7, 0x5fa6392435a0c417821c6594a76c1237531c002cf5a20480900050605e26e8e8ec2f2aec24809a8ca36cddf70b9456a10be1cab79852c25fc3058404f24f68d8203b5be758f298e59c0e922d9f2f0b217fdfb14c302980a3, 0x8f2f04002704e397589b08926945e0800b377de8351d1363b0bcabb092026a305c51b508bc0a359cc2acfac85ff7ecc610bb46b0ad2afe05e67686d153de8011357c17c39460ade6106c09384f6080ec1d2df5f2758f2976, 0xa8c9d8c7282a057dd6730ab3eb217fdfba0686c2e28da61508c610b05f4368aab1400899e0c21af8a945f248a4a39547adeaca6c0331a46b89200058eb1a9ee10800b377ded1ace3e882d7f2007825d18203b074c4913230, 0x59c08022ca97d6702430002fc3a0c939e2fe5b5e9c850006c2cf866348dd9ae1ba102649cfc7b00166cbc0a3beeb398559f590bfefda1ba6150aa35a305eb79760e5cbc2fabe44c00166cbc0a3a0d4744d8ec2f2aec24809, 0x480d9f5e524986380029353c1253b282a0540cfa59bbee17146978146b398559f590bfefd98c21768d615a55fc6c1620c018231c69b0824e13d75b042900ec1d2df5f2c14eb1765fb1ee42c866ecd70b7c8500166efbda3, 0xa8c1713b28da615089d978146b398559f590bfefd98c21768d64ac2b4abf81798e50540a81a1b3e89214f293a4b79a261b090ab10dca0018030463de56117889384fbbcc12ed83b0753a96faf960a794eb17603adca32c7b, 0x562fae60d033dea09f5800a1a5e2cddf7b3eb3a10abc54b37d40557ab4188ee3747d6000eb59bbee17146abb2f167d67284510ae6c8d929ecace60d4c53c18a86b74562a00ee55a490002cddf7a0d4744d8ec2f2aec24809, 0xa8d5085f0c161049efbda309ec101dadf3ca758602ce074c16d2af91cab786698ea0d474761795761242e27651b4c0bc0a3b3eb217fdfb31842c17e3e491370983eb53ca4ea64df4168c1415033e831e2347b4900031f50d, 0x1363b0bcabb092026a3276a6150acd9781477dd6730ab3eb217fdfb31842c5f0e55bc922eabb16536d1422885736d6c8d92b6cacf105b8aff531f5a7d3fb6f2811fd000faedb5ba7d6002dcdbb7d60004dd9b614b097f009, 0x14686f2f304074bfb2f8c031842e261b03e88c105c6eb78172a15d5b8aec6e45b4b936d6e5beb74e8e22358a96eaacbe58bb189f4d606e6bf130005b6b9b118003a7b6d6e1d3800b9f6ddd380074e7bd2400019a63a8351d, 0x2a654c006b13deaec24c1bd6b435498cd0003b04dd1da0c5e55d849013519468cd31c7f6be2485051327500900166d675f7b460bd8559f2f0b217fdfb0134c28351d1363b0bcabb0935193b28d19a638fed7c490a0a81d02, 0xbef68c27b04076b7ceb0c059c0e982da55f20a872adeb3e5e1642ffbf62982e0a3592a11442b9b2364908a3631ce585008a924de41288a00166cbc0a3beeb398559f590bfefd98c2166c0d606e6f2d7ce119684c638002cc, 0x5fc026a3d451d8a0a750be182c2093aeba6941a8ee7d1be3944dabb0924ed41d03a057decf978590bfd3da80b154369daaa53c348a442172854c454dc26175eecddabb8280450007fb77af00a000166d852c25fc30584127, 0x60b6957c97814767d642ffbf6630858e55bc6c141d0318f41a8e89bcfaaec2485c277408fa534140638984dc32ca78311a06e8d68dc07b322e78cb000576a11442b9b236494bab3a90658005d7bb9766ed18e000c2acdac2, 0x61049c27aeb6080e97c9765fa22a87196a6082d183c18dd4548983e53c34ca438362a7080f08a001295e50ac3840003903e07c0000488aa1d516a3d9b614b097f0ec5053a85f0c161049efbda309ec101dadf3ac3016703a, 0x76376ee45b4141776ef5c9b6b4c2de5e6b96fadd3c46b14aae873c1bc57944500013741a8ee7d5763b141a82a07408fa59b2f028efbace61567d642ffbf686c04d34a8b51cc610bb46b0ad2afe05f3a85f0e518237c63ade, 0xb6d5fcfeaa246000141283a07026c758d4f67f40059bbeeb398559f2f0b217fdfb14682d1840aa4e8111547c32c002cd9781463b141a82a077dd6730ab3eb217fdfba0486c04d34a8a26c17d1da0d9f55d84927622aeadc5, 0x166efbace61567cbc2c85ff7ec51a044551f5948005219a285c2154492000506a3a3b045275092a0d41503a047d2cd9781477dd6730ab3eb217fdfb4360269a545a8e26eeabb1bb76d2eedb532d5e698329140a115b5e8, 0x590bfefd8a39b8a2d422b6b2364908a36652bc959d6442200072adeb365e051df759cc2acfac85ff7ecc610bb4b68d612fe182c2027b04074be4bb1275d6bc8a80d770c4c873be77545bd79000b3a3d9d53aa001675c3386, 0xe00004d34a8b51c7659bbeeb398559f2f0b217fdfb146b084dd1da0ca0d41502a0686cfa08a4ea125184ea17c31d245e8a4e8449857131c65850530114002cdb0a584bf860b0824f7ded184f6080ed6f9d6576b3acf978, 0x4e8efaa3d46b383774ee9ed540e01c00000e29181927b43682d182758e431743015acb516d09b45e026bd57c3cc561a00380016781c00900026e8ed061d8026a3d45a683354188ab8971a5e5c7b904c2e54dcb96a12e6007, 0x55c8355de71beba981c08aa3351ea3179a52a82c558bd440e0005a824e0a563dabb5569983df9bfeb447cade1cb99546696192f1c6ecd297f9f445000b5049c14ac7b576aad3307bf37fd688f95bc3957fdfaccbaa1410c5, 0xce2a314351ed162fa60cd45282f80067ba1343d573af53c46338a8ca3d9f488cd856ca1b45e90adea9eca595d235d28faa0b1562ea85384f78fe70e95b4d996d55f960fa5906e98d324511c0aa0832441c22f17c00287d09, 0x3db1ad18000b2e7b4f6800b2e7a8f50005969b50f8005969a10d800c0b80f03affbf6444981964228440060ec04845088005e79e108800c1c918cb000c047e4980005e687c88800b5cec4760002234273d9189b0ad9d7a9e, 0x46d87d3d63fa01a26faa7848ca829557651e2f800604cea9180058ab16e491b00017d9ee84d0f55c46338a8ca3caa154e7caeca530d51aabd55f53aa1b154ef0fe9cbea0e07661cb68adadadb6422c2309e43c9086d0f9ea, 0x48d9d179665b556aefca0dd3094120392434895d7cac4b496800666954ebc005ac40ae480066602abc800503a0508536800aef5d9f526800145e65a784600033d918a1343d570be460a7af9a91ac147a6992e5199ae66e83, 0x6d8194003103a5214005f80ad1ec0030361166d7f30a2f0c34fa2044877dd675fcb3e965642ffbf79472a46d8d60028a69f89800272d27d43098002ac56961dfe80097eab2c758dcec9a136a5a9b0ad95a5874b4002e24bf, 0xc06bff2cacd5d7860a413e1ca34c6538b9100003786e8432180023051f31e265dba011ac93865c0781f2cacd5febaf0c14827c394698ca716db000645250b34005abbf51ee428290ca194003100ca194005ee0e4b34329e0, 0xbf39a583dfa90a8374c1274a17fd17a2546e87014ad18e8b1e22164370b751180053e8c285d9fc0781703e595ff21afde34ca242e441272944e58465a58985cd82e57eab7819097446381fc31c29688c002cc29652c00607, 0x5a2520a32eb16c0018494628c00269268558db0000be53f4833411825d42f3dcd856cff511cd24460033d8be53f42e906689b0ad9fecdc2304b92d4d384cdb2b9d239c39caedd009873ab4e421a819dac5223b4d6a2d55ab, 0x6d8aa149cd897ead9fea230002f94fd0b2304b85b64ac7f40261a8e9bb379522a28422d8000be53e46269a3025d42f3dd20cd096911b6c16ca8aedd8eb1a9b62666fbe995ebe246ce969ad55abbf2c1efd458c5449effe32, 0x9220005f0b652b4833daa89b0ada6e5f4cdea7d2d294a2fa728d865c0781703e59cab9417fdfbca99463f03b07585e4465a19435d87e1124e4f8a838f914003048c09100030a47e8fc002d406524e194004cb9caa512d000, 0x600c000072b320700e000c1c95d2b800c1292abc800c1c9069c0006118470c12727c540650d771f4c0002f2b4d6a2d55abbf2c1efd69824e942ffa2f44b99014ad1970b15638f9022b7a7e8004f6a8672c9300139693a73, 0xa3724e7ee071e94c3450f4000a56cfe03c0b81f2ce505ff21afde34ca242e982cdcb54e2bc927294b10cc9a55e09312bdaf868d387a0f4000c247a0f40002407a0f4001811a734e0003da1a434000bcc0e0308d96bc00072, 0x90b7f6ff127bff991b78295a242c0a2c72c8b7649800c0781703e5031182d7fe18bf74e12be51c1b1ba45000c1c98d2b800c04620c400017ca7c5b2a84b4a569067b9b0ada6e50bcd0ff549df4a939be61cdd91549e48d3c, 0xd3d6c6dcdfdbfcdd649800bf0982dc800620782d88004226230c4930002f94f8b65509694ad20cf73615b4dca179a1fea934469dc8c0f4927536be294cdf24661d149fba2b03d301e8002455a6b516aad5df9ccec1efd47b, 0xa16a56906684d0ab2bb2b69b95bf37a89af93e249ab39260033d8be53f42c5b295a419a111a77230aa26c2b67fb3707a63f9df38737d7cd1724d44ab39f03d00052056d9a285d70b10a5150d17a7924e498009276aefd6a5, 0xb6b24e7ba2aaf99bdfccdcb6ca76c0c87000acec9296b10aae9e0a345400051dabbf5a974f5fdbfd6c6dcb7514600098211c178f088e0d14628c0060214628c0059bbeeb398559f2f0b217fdfb146811154871460031fa9f, 0xbef66ed090cb52bac478f7426b156ab06216b197423704e135769b0586bd05fb0b072bed6e83d316b5b3e2a929f499301e06760f4000be53e2d94a8f4aeea52af517a17483342685799ed565764469dc8c63f9df754765b4, 0x16c00184942284001848ee1dc000480ee1dc00302e03c0ebfefde51ca14e2eb46dbb200304a5dbac00032dcf0ca002d45cf24f73c005a7b7773c005a00502916a5a35ac09c2b1d258ec041ec93b7600184935926002d25a3, 0xbb400302e03c0ebfefde0bc1b1f2438009969694a67c4b40028bd2a5283d00068317ca7c5b2951e95debb294a2f32eaf4874e745032e03c0b81f2ce555ff7ef2a5d96118470c643c9049c9f0ca1b0771c78ee284875f1968, 0x2f167d642ffbf68011346c44c00304a554aa0014fd0bcd10855651e52a88c98e7caef3633ec8aa9a4c40029fabd81701e075ff7ef28e50cab952ecc87c2386321e47c91534729dc29034aed131704f6c3b131000f8dc5879, 0x26200302e03c0ebfefd86ccb381acfa9fa174794ae68447087286515584c54a68ac119f2bbb08c2386321e479b0954a80e51a66206bab67b7a36ed57c9b80fc3b1e56de4c4006147717680060244cf6c002f3b377dd6730a, 0xa6349a8a131b4d6a2d55abbf2c1d07e89b9e19493dff9b15dc14ad156d9f5638f9a9ab7b458e0446194005ac44688c000e5b4884871abe79e88c002d91c638c005ac41e83c000be53e4605b51e4b4a569067ba6349a8a131, 0xc0b81cc40715fe1b9625fbc6842cd82de1c038d9c988000af2d35a8b556aefcb0741e49eff8295a2b1c7cade1c088ef20002639befa57ccaf7700063fa010849880017ca7c8c0b6a3ca547a25aa419a285e7b842ab15e273, 0x53f9ec8c683a162da8f295a419a07a065c7f710c44d89eeaa33e2a3aec9a2f72ac9b99befa57c45419400296bcea767a5811d96dada5b5bdc002eacd699eac94b284a1379c002b67fb372ee66f5797d2be68b57d792cfe03, 0xdd7ef1a10bc9eb78d8198358d7daf800c0a1b82dd9f518394700c966993c005a6b516aad5df960f7eafedfe24f7ff1f0295a3a9163affc98002fc0b6c7c002cd8a45b56816a2d62ea42d7703c602539301e068a2d8000be, 0xba494000720ba174006046b7970002cc596494928006f01e50e96e1daf65ec800c063c478800c08b24788006123c4785f41e000302e03c0ebfefde0dc177592bc76ca4001542ae5469a1afe4f000a32cfe03c0b81c2daff, 0xc0f9643605bcaabfefde34c1b95085e4faaeaad5358aa7755051e5261184f1d618c7b90f23e484aa6606c1dc6ba3c092dd5c7f94328c8724a002abe05c0781d7fdfbc683c72ce06b3f579ec8853c51a092bee1d65072e31d]
private def sub_c_2_2 : List Nat := [0xbdb65c418830014214651e5515db3e520b3f80f02e06c0f9643605bc9ebfeabdfb542a9b1a654a7642d08e9cc2d8eb0c63dc8791f4a5d5330362be35d3ca3c0c3bd93c40014fa8ca3d9f14a55e52aaa2bb520c9967f01e05, 0xaf8a5e7ee2724a0005f1180caa328f295a40a7d2d67b5519f2bb29424b420f12f2b4d6a332daab577e583dfad2c8374c5b1b7249effe64d320a568ac54782ac20ac71f253c8b2de67ec64729cc166f1e2b0dd1075f055800, 0xc6842c2d86ccb367d4665a58985cd823c5b8b798c891193855999e81ba2d6a6a9761d89e331dccbe00322b02c2a00304a7063200179615478001465a6b51996d55abbf2c1f4b20d24f7fc14ad158e3e56f0e5192f1c6ed4d, 0x50da2ecad94adf9f492d9fc07817036070d816d7fdfbc6842f2fb08c2585b1d618c898f721e47d28954cc0d7a9b5f1aea9452e988f28f030f5d313cb87b288455800c2384b03e78c240030492bcf000092e05c0781d7fdfb, 0x50d5bcf1000c0f80d7fe59cf94aabba737885406bcefd1af100029656d3d2f75aebdc0034e5d5cdefe66e58f56ca16c9590001646c858f57d63c00520cf94aa6c69c56d9be6e1250002f88c0655194794ad20cf62ae6c2b6, 0x193855999e81ba271e2294a549cf2fcc73c4003012c1cbe00302e03abd535e21dc064f5de2000c08d35e2000c0b80f03affbf78d0858650b62f88c28ca3ca569067b0d967c55d3153e96b08e18d28f114a1e2a9b3633eab6, 0xc7b90f239983cad75bc18734c6d32b420413080006024128240059634c69800613054f1000605c0781d7fdfbc6842c3285b17c4614651e52b4833d86ccb367c55d31be8a7d2d1e259b968a515758985cd823c5cab716f091, 0x306f64ec0005e58e6d9000c28c4588800c124a895000c0b80f03affbf7a4f49651ca09ba9c46fb60002d998e98e638005b2b6131c00605c0781d7fdfbca39431a10b0b61b30359f4f76294651e54d9572a5d9d0385b1d3c4, 0x24aa529029fabd6428725a54d7ba6e66fc7e9eec52aab0a78a105ddaec639544d850d656d8643c8e794ec1e2000a33035200d98142dd9f6f180f03affbf78d085e59a3c7603c96a5b80ec1d617254c446c5b26ba87478187, 0x71e2146d8821668e31fe4e90b24efa3dd554551c98b3001675c9b930016aed4127052b1ed55a660f7e6ffad12c8b76d72388ac598d89c981af987823800143e8d61f5297d6952a0c720008c06551947b3d8be52a2aefa531, 0x5a2b1c7c9165bc2cc6486500151ed5665c72a7d4acbea414a906e98576a528bc1bd2da64450b3166002a3daad2d06ed4127052b1ed5da660f7e6ffad11f2b7872affbf599162e6553ea565f520a548374c2942a2f1e65d08, 0x48a87a5b9540016baa10be24a0034e1b517c0030100716600284d20c942ac00118cf62f94f8655194794aa5aa402aefa53124aa52af590a1ca9af74dccdf8fd3dd8a3c4bcad35a8ccb6aad5df960fa5906e9824f7ff4c829, 0xb4609d6390c5d0c04285a460cb596a2da05026c17d1da0c55118a2f0139f750979af55f146d0096c798ac5db9cb9c85b1c50000a16a5a05ac5d57704db42b688583c2196a4e2ae8b48b1580ad560c8dd7a2ed360b785fb13, 0x2a855000007149682d1b0324e09d63b015acb516d0281374768312538b51a5713c0b46d45f1e9bb6aef509e252132f4fb0c24a000525a0b46c0c9382758ec056b2d45b40a272e724c0780a733f3c4000038a460649ed0da0, 0x24e09d63b015acb516d0284c0780a733f3c4000038a460649ed0da0b4609d6390c5d0c04285a460cb596a2da05026e8ed0624b51e9a1544628bc04e7daf4a353ccb63cc5635a52716ca0b3964dbb6494000071480bea3d45, 0xa680015b2b47bb2d800595b28a15ee8000ca4605992572734dc98000cb51aa3df04b49cf4e5d597d6a2d5dfab39a8f4f127c940a69052958eaa149b019b13868369d56cad11c570b28a15c9800b4e7891c000149682d1b03, 0xca00032df0a8e462a34bed382adc9cb69b14d28f4d34f132eede9f9f4a714bd6b51f5e893e03c0f965232cd5febae94ce6c304df250e51a631a8cb822916400030361166d7f30a61ab05612d6608306cc57a000aa154d29, 0x5f4be800546a8f5e893da6b556aefcb07bf56734f62a0537fe2c6a06e6b1d6893d2300008c065a8f51af869c97d76f4f8ab7272da6c534a3d34d3c4cbaf449ec85a6b556aefcb07bf56734f62a0537fe2c6a06e6b1d6893d, 0x630cf83f678001436c82b0a818e400507a1aac6c8000b377dd6730a2f167d642ffbf67e488c847260018491a234002cddf759cc28bc59f590bfefdac2c6842d75e25588299869285fcc213882a4178363a48e4cedcc00602, 0x58829872b0d250bf984271054b598267fbf8dce4711a086aec91393a8f8e60d93e1959e1e334c0340a80030db36b3afbad65fc4a1842716080e97cd9f2f0b21852ffbf78d085aebc4ab1072e7f592b0a0d93e194f18da01a, 0x180919a3300151aa3e9cbb62ac32abb9804965b5074f13e942cf7bbd7826c5345155ae65d7a51e49e6a11848d82166d29c7992b062fa0557d015000c040a815000b377dd6730a2f167d642ffbf783505ac2c6842d75e25, 0x1bae4e94b921acf3815000ccb6a1792064b8ebdc9800b5881903000b4481903000a8f5195dcc024b2da83d9fc078170386b48cbfe94dfb5258d287d19216ab950062b0762d199275f4b36d963d3406a9b0b7300182538afa, 0xb1762b19104000c40dbc8e001664db9b70016b1013af001689012020016b100b730016b082104000196a3d46d3975455abba0f30092a7896d3ea6c285a680a9b9da6b51996d55abbf2c1d06e9824f7fc14ad158e3e56f0e5, 0xb16a874880061258b480006207bb3d800bf19e33c0000e41c33c000b5049c14ac7b576aad3307bf37fd688f95bc39732af2797298568ad00199a534a60016a09382958f6aefd5aa208dcdd7d6099b43eb0e630392395727a, 0x150aa1a8cd2a00032d070553013ba8cb5049c14ac7b576aad3307bf37fd688f95bcc06fd6655e48374c10494c2b5298dda1f9ae694bf55d3614c42656d656ca678cf7a4348e3fa011ee42c9367a410005d5bb78733958a, 0x17ec2ed1b0324e09d63b015b41a8f3158d53adc004da56faaacaeb200136a0351f515a8e86ea69a6add5d2afacbaaab4292a1228b1fcdf842a82c558c4f7aa80059057361f550009b7352036a60017cd4e6a30015074ae95, 0x905aee60cd461878aa4562520714006b13dfad686a93d76000142db09a29028015b4169176ad45ac5d4859b05bc2fd858395b5ade4102437a421a0482001664de9bd0000a16d84d1481400ada0b48bb56a2d62ea42cd82de, 0x48565655c9535e5e8ffc1aa840004d8070a1682d2306148c0c93da1b4609d6390c5d141a8e925d628c4aa2bb3d2124142db09a05576ad45ac5d4859b05bc2fd85b015b40bce2a8d4936baa16ad96f3fc9e05a42ce66809f5, 0x17ec2d6c2dd3160bcbd21842d2de0223a1e454e13bff1d43c8005ddbb670f58abb3d2142d05a460c29181927b4368c13ac7218ba1188285b61340aaed5a8b58ba90b360b785fb0b56343d1da5044b37e6d28e5735b26e285, 0x5f30678cd433ac30fa9e2387326a1555c6f0b079482a91589480f200001c5230324f686d05a304eb1c862e838b87d12a50136142d2306a0d47492eb146255180adaa8c4f15d9e90920a16d84d02abb56a2d62ea42cd82de, 0x5b44f16a2d695caecf48492763c939cffbb65ea64b0c847530f1290aca26c006b1576a78ced4c2f4002be00705026c285a0b48c185230324f686d182758e43174506a3a49758a312a8716a305a602b689e2d45ad2b95d9e9, 0x7471acc10b1804ed879e2000c25dd93b001a22cdafe6145e1869f44017dd675fcb3eb217fdfbca38317c271cbac22362511e400003828136142d05a460c29181927b4368c13ac7218ba28351d24bac51895438b5182d301, 0xacb9f26a27350a788dacf757eafaca1e200147e6a273c7f71142a8aa0faaabf5665776415cd659f365335a90756afaa6d0f9ee78acdda0606142d22022f6901284953c4002fbace05168ecf8660b0bf985178582b218203b, 0x9b55eec7d9457ca26c8585b8735e7bdc2a1f707255703c5702df3ebb6f0b10c59bb40c0ed6a404a086912e6c3c4002fbace05167c330586145e186a0041cb22fe2ffbf78d3066222164ed842514d31d50c000a3ea2a83e29, 0x59d7f2cfac85ff7ef28af84e39758423a4a2b6800560ac28991d0009818a6b2e7c9b53504dd7eacca42a68f2c7eeacf1297b2b5c144a92b2143cf10009a930314d65acca42a68f2c7f754e1dae7636d2dababcd75f84de7c, 0xe4130260001ed0e9ff8001ed0dddd800beeb397fdfbc6967d5e2be24e9c575b045d857cb1d981c43947239c73800085ac5360389620e200168181dadc469153121ec5e8be5a2f80013727ca92d1166d7f30a2f0c34fa5f7, 0x130314d65cf936abd9c39a9ac84dd7eacc789484dca9aa496d0f252f8fecadaebaaa2686d90a1f622acaf8b36bf98517861b7dd672c25ad7f2cf866590bfefde34216e71842514d6305621af35aeedff99a098da0f1000, 0x4a0bad822262b3660890a81bc479dd8005b23786f00061244889000a3f350f1278a0f43714a80acada2c75905035a2612923c400157a7fcd6da0004d49818a6b2e7c9b47895cd686d0a4879509c7e288f1000a9f5a149368, 0xa994165f28f4eae2286a8055f63ac62a75415ce1b8009e740141c040015fb2563f9a947d3c0bea0f4374ad15c52a01579e2a992fac758cd10a0d5059b5fcc28bc30d3e975efbace5ad7f2ec59f590bfefde51d14c2093a71, 0x250c36d05a10502916a5a3b5a09c2b2603a47816c2c7580c049b14e6772dc0030929c538004d19b0ae94d2b4a0f652caa7852f4221d0007775fb2563f86eaea83a78a114da0da8f4f342d56421812af6b8aa051d54a1b800, 0xafd8fe9b27817d41e86e95a2b51b14a8055f7621b98e5257761d51c51f1aeac12796eb6f0859b5fc5e186aebbeeb39388515ac18c2db045d8b201d83a38cb7c859dcc4a682a1542000d69ba168a84002cf0630c600235927, 0x43c895194b2b7c001652324640012821b48a758ee1ea8b96f8005077109e2a2508a6ca3f4468aae366d7f30a2f0c35845f759cb5893a710a292f11aeb608bb16412b0760e8e32f55be42cbb6243ad17c95800c9575e023bb, 0x500abe10d8c5404ac00542ae35cd54d4200150b2563fb8189cc75debc178a8ade551b79a8a2929bb7a2a1000c958fdddc048d750aebd7e86ea3d495088749e05f12ba1ba55402afbb163ac65beb8000093a45436942df2df, 0xc522aebee4e208002d4127052b1ed5daab4cc1efcdff5a23e56f0e5cca0a832d079809dc82509a402ac95baf5253772728eafb311dd8dd1a2f2c82000b58831dd800c958febf3bb8095094762786ea4a1d12bc534713ad0d, 0xb3f426900ab25618d4963fa013766c28e5353114c68bb2b652bedb00d78eb1e9aa340d861b80020981701e075ff7ed5dabac53426900abafaa4b1fd009bb82f06cd8ca19454729ac4fa2d4c55fc118323cc040004115daba, 0xc6e0003186cc0b80f03affbf78d085e06b3eb130b9b05b8b7848e153bc7a1bd5c000181701e075ff7ef1a10bcb367ea165a5886c16f0dd5c35080063ac7a6a8d0361a8400032c049800aa83a7720981701e075ff7ef1a10b, 0x9b93567a2b65352fb5e0000ca412024c005541d3bc37c6f7d68027851943e8d2aea7aa033b58aaaaa829528faec91a6c2b65695b2caa97cba0031bd0fc3eabac558bced8dc0006ccb381acf863a85312e065ac86794ee37a, 0xb60c230963ac898f5316bd3412c1b0985c6e00082605c0781d7fdfbc7f40328c370d8196024c005541d3be34217966cfe37beb7db2e863b81af2a10e59119696f308c898f4d5250d7ad865617fc6e00304a44d7a001473f9, 0xa840031bc370cb0126002aa0e9dd4666b9a52fe6c42656ca627de5da1f9befa57c708e10004d856cabb48e5d0004121b86c0cb0126002aa0e9df02e03c0ebfefde3421767f1fd00ca38df35cbf9d5360312b6531656ca4fb, 0x1975c7e5d00050476a1d2d05f1e9e5d00143eb04cdac2ab940ad24f584000605c0781d7fdfbc19822c558bc438896960f8711d569000788b4a47ad20018f16961814cb480061061049d692d2001675692d200181431542, 0x147e6a278a0f43714a80acada2c7590503afb5f8009b9309496be001712ea86ca0f81701e075ff7ef1a10bcb381acfe4ab815debb0e5cb432b2aade61184740bc4c7b90f239aa24e4f8ee3616f45fccd1becbb0946c691, 0xa8584031e91d80918820000ca412024370d8e12a1637bb7712eacc005541d3be05c0781d7fdfbc6842f2ce06b3f363392b6569a326ccfbc95703378e5cb57d16f6817898f721e47a61a2cd51dcd7ed85bd6553346fa12ec0, 0x5bebe4859e58105dae8000a4b752e8000ba1736e68009834213c4cf00192a5e4cf51d0dc002bbc94621b64d848ca8936ddc80800032cc0386aee84d20156a3a6fcdd552e100002a0ca41202507980a313be8386e1b31bb84, 0x38cb7d7c90b3cb894d037a6c21f8781853545509f684bb8550002f3d5377000282a0371b13e3fa0f43689590c52a013edc8b1d62ee52afb9734ae62a5b9b74ee846b96e49d312dbb36bf986df759c9c56b3045d80ec1d1c6, 0xc9455268cd8a00aed4d43aa0e4953c277a113114c594b2aa5caa00051d89cf112bc958fe1ba82a03312e82784eb42299a8fd11a29002bba4766d7f30a2f0c35845f759c9c428ac2592b58938630d8c11762c8cfebac1d83a, 0x4ea000aa5712a800095e4ac7f0dd47627b8c55261d5e5054074468ab36bf986b08beeb3938ad624e989822ec0760e8e32df5f242cf2976810aee83b884f151285d27b909f547dcaaa548ee5dccba9736e9954000a3b1392b, 0x133e6a28fc6776eeece49aea0d3ca979f53c2902b6b2aad092cf14ef35c0064a4eb406802824ea0032563f2570de67a78d11a2a8fc1bb36bf8bc30d610a3e99df74e21456b1275761b18203b5be794aa2a90cf5cdbf624, 0xba0774003091ff740005991fe3fc002f330c6180009691f23c000781550fa47800a3ea3eedddd507386be66bcd142ea02a250163736b0361166d7f30a2f0c350020ebeeb3961128b3e305645985fe441755fbc1988a47a0e, 0x874899dc4c3158814002759ae9e20dd33c5333e8fa8faed512e25d5bb7777584e45069e670d26a4151d5427741d9d093a504819d6cdda0b42290282d4d2f6916b5ad418815769753ba86912caa21723e558b133261b2ec1f, 0x97e921064dcad8a0d222979b089acaa5053130cee80056cacab4d9252e8300063fd1166f14d76ceb5c502cdc56d5a54bd92564fe65e2050018ff4459b614b0986ad6d14c217f271609660638e5beeb381d1e34007d141a44, 0x2b2ba4f18de1b080f2a0ee284ed1a69850451f107000b321c811022000add45a8ab2a814002753bb4826aa793ba000eee3f4eb35e67e885fcc2acddf759cc356b68a6109c58203a3c67d13c51f51f5da0dd3340a496be277, 0xca395236a0e000aa2bb5201458feb412741d682d0828148b6d6a5a35ad6b4138564c0748f02d858eb018094f926ced0700024f4805163fad15fb14d7bb36bf98517861a7d1025f759c9c428ac25d6b5831b045900ec1d598, 0xbef7f094063482514abb4d0481224b24100077660629afd5a29028da6747102cda5515d90728f982838004c0c5347154576a0b4ce900a2c7f5a079273a5e83981b08b36bf98517861a7d10225dbeeb3afe59f482b217fdfb, 0xbcc1b0360018a68e2a8aed416bda41c7f6baeabb14e56d26e3f9b6aa6adb620afea8d2080098341699d7b4e7a5697a4124e94131245488b7d0f22545f2c5208003b8794eb45b48800260b0361166d7f30a61a7d10225d, 0x4097dd672710a2b0975ad60c6c116413e0760eacc2e93c636065e5471f1f0a1024210d34f180061242084000a0b4cebdb0361166d7f30a2f0c35026794bb7dd675fc2514becf86328a55d6434d5fe0901b048bf71db2a128, 0xb6d882bfaa33e800093e29a38aa294d7651f30682d33af69ce97dbbb36bf98517861a78efbace4e2145612eb5ac6144e0360c6c11762c827c0e8e35985fe42db10e5196681c854d2b278c0012751f306cdafe6145e1869f4, 0x5fcc28bc30d58214575ad6608b22cc2ff2b21106f1f4000ae5452b7b2a78c0020e3bb303149c3a67414f11289b4ae545595512adc4d9280018a682d1caf6aa2bb28f4824a0f1e3fbab9b66e1f4b5cec6dadb42500015929a, 0xa5278e6d2a89a3596f42419835313ae3f694b06eacdc7f2a6ac91280018feede6d846c0f3cac100106d46273a8c9d40028c51b51a0dd7a24e7d2d05a10502916dad4b46b5ad68270b52b96c2c7618b009ea410015e893d9b, 0xa0ea313be71a179a118404c7f402619314f0ab2a04d297f9d95142670b3626ea8f3bba2a4528ea61591070003bb300e1e292519294763f9be63954cd1a397a146a8c141518ee8003bb30314d7b3868389428d836a32a309b, 0x181701e075ff7ef1a10bb3e4101506541d426900ab2578fe804c3ca39414718e9bb77554867482aeabee0bc1b96f2b63ac7b5d4d2658a16a302d9986b8838004dd55341c9728c9bd42d512a4262904006072080a832abb, 0xa179a1182c1b8976f25250898621b61dd8b1361540d669ae4842bce0540033346769a000823840ca9055dd07054a31186684ee83ad5dfaa0198d3c385a819d9608007088388202a0cb426900ab25730f2728eafa9055d241, 0x1712e2a300012fa68a92bb6410c45779cf87b37e4cbe8838005dd9c46200028d5194a4820000ca0a88238441d69ad4665b556aefce6760f7e893dffcc80a56890b58ab1c7c9645bcb7472814482aed06e98a0ea313be71, 0x51f4987f8006123fc7f8001fe3a49e40ea884507f8003115dd47b4d001712fca25b50941795abbf599162da660e49c14ac7b557fd688f95bc046eadae461722e4dcb1d96d2dacc8ba4905fca404352b160800b6d73ae8a41, 0x229010d4ac69a002d4127052b1ed5daab4cc1efcdff5a23e56f301bf576ee25d5b5d16247b4d1ad9747f93fa8e3fc005abbf599085e67332a32d745891f6a09382958ec06d55a660f7e6ffad1b897572ea1d27e66a950ff, 0xac3580a320e0016aed4127052b1d80daab4cc1efcdff5a37e855ddbb880aa68cbe75ea492822541c7a5608ff9984e13c52a69b40aeec7b90a53adcdb16763fc002f2b577eb322c5b4cc1ed4127052b1ed55f9bfeb447cade, 0x28c9e28d14600162ad5da824e0a563b01bf58aa2c14651f8cb1a946001458f82abd454ce0f800a8f51b513b800162ec626a4d4002d3a6a4d400287dabb5049c14ac76037e8154d1ac1336b0a0ebe38aa2c58ac838c9c2000, 0xb17629dc1460016aed4127052b1d80dfabb63fca3503a04e113c5de8f72168d41f84c3fc00310bf109a1300061218613000a2d7820f800a0740a49b8400176c150ff7087a4c450fb893465f5f1503629353b8542a320fce6, 0xcc842f33dd5b883b2da5b51560aa68cbe1fe9dccad474f13c0a33af524942949e9a18a89dc5b67f39bd2021abe90eafedfe362061b70ff00167ad10180300023640b2ff0e80058ab16ee1dc00005534687d193d34a5522a0, 0xccd25645000bab710765b4b6afe66e5b6afea6a3e000b1d6355843aaf736b37ab99b919c006ae560a9ab2e7c8740005582a9a32f8328ffa1b41ec8368b1ca01584f01fe002d5da824e0a563daab4cc1efcdff5a25916edfa, 0x4ba0026d4f6b5d755d8db4b6b6dac558187562ec62bc92c000328ff9816aed4127052b1ed55a660f7e6ffad12c8b76fd665157710154d197d436c85f275ea492846755eaf335c7ccde902fa57b9157f6ff1b1030db9b7000, 0x61a82d025f74e214533ac25d6b59822c827c0eecc2e91b032f2a60d71f1d88fae9001682d0828148b6d6a5a35ad6b41386a3ccb61638b6580c04ad4aa000c0d8459b5fcc28bc20b4089992edf759d67d642ffbf795306c76, 0x1a2ee6e7000b36bf986df759ca1d38ad6216c10e303ab8a0015dab2a576ec004dad2b79d74cf67636d2dadb6b156061d58cb16af26b800d2aa5942516a135195dab2519472fa57b5539f29328fa3497493caab36bf985178, 0x52d30341dbba9c7d5860003eac0ecdb0a2f17dd67287b3e42d646345ff7ecfa80024f714fa9f5001682d0828148b6c282d4b476916b5ad04e7d42d2ed2ea75d6c2c7216b01809b027eb7862dceac3581861f5000396d2201, 0xb7600093d9b5fcc28bc30d4e214575ad6608b22cc1225fe564220510016ba601c39af8fd39d01d392594b4da61947282aa95507d6bb561ac0a3f3e30c00070d4b4c0b7730a84daec7e9ce80e9cc52ae98657d4c2c30001c3, 0x92ca5a6bcda618a3546509a1eaed595f400b5ee962a0a5299802800b76c0d8459b5fcc28bc1f9416929335f759d67d642ffbf644706c724cc0015d9270a3682d08a45b61416a5a3b48b5ad682760c75d6c2c7462b009eeb7, 0x4e8c5602c7d6e4f505800a1f4a558a8ca1ac30002a9541346c52ab85962d3f502a069cd3380057747154aa8cf95d92e92795566d7f30d3f282d38a675acc12515982442a872bc641600002c1ba88014001c3b5d31ed9cc0, 0xbb74f674a7e4cd39d388004ccc0ecdb0a2f17dd67287b3e42d646345ff7ed3300024f2aacdafe61b7dd672874e2b5885b0407471933000a12aee87a0b51899d8626600f682d08a45b6c0c282d4b476916b5ad24ec18ebad8, 0x7f33566e4f65736ec0064ac7e2fb4e1c351d37cc72a91417a2960005720158600098070e4b4da9aea5802de75094255dab2be95ed05df24e2014004c0a12aeebddf4a1f06e8d671a38aa55467caeca3e64d6083f556ef2ab, 0x2069280059920640c0028dc7e9d4e1a8ca8d06d81b08b36bf98517861a7e5255f759cb096b5fcb3f71460ac85896617fb045b97ed381115c86c16f091604770e9b6b086078184703f200179830060002805010af7140028e, 0x44ab6163a424632ad6049542c4f5251b77a601c002f342c8580028c51b06ea352ca52aa2904c0577344e19dd24e94028da0b420a0522db0a0b52d1da45ad6b41397b0b4056572d858e9096049527a9280e1b767d74400309, 0x51aa309e807a8d2bad75d576392ada520a536d5189efd6f7d336cdc7f3882db007000a3146c1ba8d4b294aa8a413015dcd1bd070f1fa7514063add9f924e942e889a00f682d08a45b61416a5a3b48b5ad68272f6055834ae, 0x5acb5014250b5d9284d2404349ca902bb4639b68e4abbe8aa33e04a3cd5d85b0b6001756d73b1b696d7254dc9aafe55cabbb6d47282d81534a8ebf89a000774525a1b40b6ed6ad858168c9382758f690283065acb50e1cc0, 0x4040031f8a4b4168c9382758ec06d0adbb5ab61602d65a80a28e505552aa33e14f3f35d9301e0a00158e9493676780001c34a1680285a42f68080ac954847e4000a4b436816ddad5b0b02d192704eb1d8095a44b69028306, 0x4eb1d80da15b76b56c2c05acb50141c3980774ad00716c80addcd652d37154d1c574aeebe86a3ccb880380098070c5b63f149686d02dbb5ab61605a324e09d63b012b4b596a0283c0ae95dd7d0d479b26e4b3f3406859f6, 0x4845eea4482d6fa690b09b9d82d8d5a6284e01c000eb2fe5ade98b600070e601e0b5d9284d0b64e58a69057bcda268004c9387301301e04058a4f0000b77358c7296bbb77a6e5e0bc4aa6f2cddbcd7a130000149682d1927, 0xf3726d66f48086afa57b957a2f352b766a268005a700e01c000a4b436816ddad5b0b016b2d42ea42ed192704eb1ed20505dac180a8283869426000799226946c1b5184f53acaea8d7829605abbd482edabb462982801f9, 0xce0518004da3c151c599e31fe00055dc4baa0aa68cbe0ca3fe6036e61826a87946c39628f02a85539f0fcd76be49a95089a000aa33e576c347e40028c9b59a944d33b2aa28f0000980c3334df94636a2e24d197ca4928225, 0x15743ec809a0553466030c1feaa4a314600019455d0fb21301864dcbab872c55f213581701e075ff7ef1a10bb3e0aa68cbe5519f0fc946aec18afa57b542976c5d8c0de808a3000c29825fa2020002ac154d197caa33e576, 0xa5f775f2e1aa54b0000605c0781d7fdfbaef5db2ae5466d7d305e0d8ec47058a594e584d6000002a1418559b59d7dd86ad66080e81dd98180c3c93aeb2f167d6452927c329c7a720018392ca590013c30f2788369a800065, 0x580a82c502a9a2a92c5df228c2aeedcbe0cb07e8b1f0bbd77d55aa1af7aff102db001582b0ad25b0000152c0a53464f4ac0000518328aba1f6404d606bb7712ea82a9a32f946277c3d829601e9ac1336b0df1b159070dced, 0x99eb004d5db9a2aaefa4edbbb9eaa352946649d3163659a79721adb000518328aba1f6404d5dbbaa0aa68df2580a915058bb14b60f4adb5a546a67a78c14aae675f49db77550ce64ef51919927c6cb34f2e43580002ead0f, 0xc6b9cdf2d4666a002c52c028c19455d0fb2026b02e03c0ebfefde3421767c154d197d46a67d614f07a4314ce502b6ec5d8cc6aa9037d29aec80b3d655ca8c2305e0d4ae9663b2db00019455d0fb2051a8d27899c0aab09e9, 0x4040001506515743ec81464d426a68cbe548cd50161baec7a5010000deaf6c5605c0781d7fdfbc6842ecfaabc3782f06d8cc6a18901655ca8c212ba598ec808002dbb14b00a306515743ec809ac0d76c154d1a95ac33e52a, 0x220b3488000c0b80f03affbf7966cf8a65d585d0100015775415065a1f640a3202be2a816027799b39cf49460000aa94d193d2b000002a0ca2ae87d9028c9a96009ac0d6296da02b16aae76d4a4f6b4940d034ef51ea33e5, 0x71e5a0be07f132f516d80012e1ed470cccbab480002a97d344a32923d35dabbdc4baa3b2da5b5b6ca5855bf9cdf5eefa68b5316b9185c8b9372e233a7b74b01150a39ef6f115000bab710765b4b6a9eadb3f958000303bc4, 0xcab951155405574f1b7490c151d88e0b14b29cb09a2a00181701e075ff7ef2a655cb394984611d038609393e1943616938f5b64757501a66b1c5b7000c1c1019a8005e60b575000c1c4748e8006124748e8006303aca0b22, 0xc28f19d8800c0b80f03affbf78d085e59b3f71166e5a24e4d0a2ac4c2eb40d82dc5bc2470a9de3a2f712c8000542aca35d5b883b2da5b5b6cfe737d7b13581701e075ff7eefa60dc16b008820297d34549063b5c7a6bbd76, 0xc14129bd3652e28a80009a0542aca35d5b883b2da5b5b6cfe737d7bbe982e5f4d152418f2ce07c0d816cfdae0caa313be6b45496584611c27a070c643c8f92093a4027c394651d13b8b496d81a76237c424596f41286f800, 0x45495ebcc721be0004d60505534433603c0ebfefd9112615eefa60dc172f8a32920c78d085e59157712eadae0cac231d618c7b90f2392734832cee22a8e445d9aad25b68a80060922e45c00605c0781d7fdfbc6842f0359f, 0xaecae1598a39f16f11500028cb0055dd5b883b2da5b5b6cfe737df40555ef2bcd197c1946fd0da0eda06f8000542aca35d5b883b2da5b5b6cfe737d7b13581701e075ff7eefa60dc172fa68a921bf51ea353424b4a498111, 0x4543fe9a2a8cf8932bb6554bb1d97d11c1629c86f800c0b80f03affbf78371a10bcb367cc189944296566e5a4ae49d6219943a2a84b2f09629312600044226584611c3190c9393e1947732ea5900130286e395607bec4577, 0xb89756d730c9b83ff37d345519f2fa57b4995db05e0dc159552ec765f447058a724b2000154be9a25194909ac0b80f03affbf7756d75c4461722e4dcb1d96d2da8ab0cb11adb2c074ea59fcdbacdf7d2bde0bc1a37e6060a, 0x194e35e2000560da2c62db00162ac5c7c5579befa2d20013465f50da0f641b458e560a027827200037c154be9a2519490ab0cb3012cd0db2119d5e58b8f8ac337d7b4b200032cc00552fa6894652426b02e03c0ebfefd8ab, 0xcb367eeacd1c151d88e0b1788b372d15b268b130bbf73606ad1e69b128119e3316030f100061482ef1800607c2384f0b159788489e2000c084889100002a1418559b59d7dd86ad66080e81dd98180c3c93aeb2f167d6413e, 0x78c000154be15651a68a921be96432a724d4b4ac52db788a8ac62abbe99bf104dc788000152590ca2ad3926a97d344a329213581701e075ff7ee94d77aec9df2ae54cd739f37df4c17835e23c400181701e075ff7ef1a10b, 0x28c18d4920222037ec52594e49a9693c478d631e9aa20dd4a6bbd764ef9572a4e7cdf7d305e0d92194984611c758631ee4324e4f8d60ca1b0771b1e5d2fe268002bd579639e980097d345495db5577d276e6fbba9ed50ce8, 0x18f591b192277a0030a3bd6c600274d00c7f93b05e03c0b81f282ffbf7947069460760eb0bc8861faf53146e4b20030a48028c000154d197d426902921be000154d197c196d75d5b882ac4d59fc0781703e595ff7ef1a10b, 0x28ad2c0060237e6fc00605c0781d7fdfbc6842ecfd2f97d3453be6b77a8bcc289c789861622cd360665889577ca0dee80196b2d2c758190001cacc8190320030a41d7ca0032c8e518ed8de2000cb33472b146aed85d540e5, 0xbb8e40da16a1b4d65d21ac1b40030a3c86b20016c8da1b400012607c06bff2ccbe9a29df35ce945e271a58e5cb432b08e8127c425c834b00181f01aff97c18e68a929d34031fe18c2eb356e1272af1ad7bd763bc7a5a14c4, 0x82489484e27032001798da212000481801b40012cd2f97d34549277cd73a68063fc07817038f1ca018d7fdfbca2064df82469636b0c61759a4e4abbfa03200302e03c0ebfefde3421796472e5a194b7b08e81c8e4f884a08]
private def sub_c_2_3 : List Nat := [0x9cf54947a5966d5280c8001354003282a4e49e2a3e3f4eb3a668cbe5254a80ccdc534aca7a0190012fa68a77cd73a68063f032bcad35a8b556aefce6960f7ea42baf4a649d315ff45e8dd0e0295a2b1e249642e0b74df474, 0x16a00380700026aa3d46d3860000500c7e4c55558ab189ec848001be0a84d4e9a001953926a4f0066a39314eeaaac558ccec0640002a1353a68063f9a32f832a724ea9e2a3a7703343f2061fa359071ad3d3d2a915e576, 0x552aa2bb2ceb3e5e1642ffbf795186dfc4080602c03e0a40ae4cc598da0908fb726967340c000a8e4f86538f6960017982b0560003902b056000390520a400301e05c0f9557fdfbca976708e16c304f8ac9221ca329c8259, 0xc159552caffcd77ef1a65421776740e3ac318f721e47c90794ee0186d647cb399e001300e1c966d6d442919c23f051ac02623e002cb19e23e002d11b30a4002d1da0b36c29612fe182c209384f6080ed6faeb8374733e0d8, 0xd038eb0c63dc8791f2469c3ca7700c36b23e59c0c000c0b80f03affbf794728487366000328193873006f82a1353a68063f9a32fb2027b560a4ac550d554c313ad3c9b9a72a3d2acd4aa2bb56f51201ecfe03c0b81b03863, 0xc758f7219983b8d69ba17f399115a5800a018ff2765bcab8f0d9e544080004d500c7e9d40c8df0cb301861c30553a668cbecd4aa154e7caed5be6e33651201ecfe03c0b81b03863c159552caffcd77ef1a6542166ceecd2f, 0x9d33465f292a1f9030faa4b16678001800ca066600df1354031f82a9a32f8cf018a1b6431cdf23dfa7149577aec81297b4bb9f36a032b9b10060001c3b3f80f02e06c0e3c501110ca018f2aaff0b77ef1a651ca842e3fdd9, 0x6da0a56890b028b1cb22dd77a0000c1800ca0666009aa018fc154d197ca3286d15be43c949508a4cd2d795a6b51996d55abbf399d83dfa8f7216e7bafb736c74b253bff991b6b5921605123af56960033349e6b20001509a, 0x5ff7ef28e548ff76584613c3190f241274c4360f2bc83991848a0aa7d2e3c781081dc4760991400070cee606b3edae5403e7900030703e07c0000c89aa018fc154d1b4d6a2d55abbf399d83dfa8f7216e7db9b6249effe64, 0x553465f5262299f0f151f9b5455a5914001a55451ccb2b79da5b4b000ae545d09a40a39a5800512adce2d463980000c02a6974ce97e950ca064e1cc01be26a74d00c7f3465f336524ef701e05c0f96478a0222194031e55, 0xccb6aad5df975fa5929a6245e895accb848e91c0028c77abcad35a8ccb6aad5df9ccec1efd47b90aebedcdb1d2c94effe646dad648581448ebd5e4000c0781703a022219432aaffbf79472a47f77a000cf0180ca064e1cc0, 0x300060cf114d394ce8fa8ca1b642f92afa80a99e45763d291ecfe03c0b81f2caff0b619afde34216fd18465a5886c16f0c91accc80c000c0b80f03affbf78d0858660b767d461275f4b36d963d348661ae3f4000a31795a8, 0xcb367e9b54703141ec82bbbe5502bdd330c69d02d81955f2fc150e5cb4b7b1e998340d6832800c0a16f01e075ff7ef1a10bb3eb10d82de1923459802a0009b6c6e6fcec064000650552fa6889ac7f402748df033300e1909, 0x5637ca82d401be9d04d0005775ed5881955f34a5fcf133aa006f800a3d34d4627da162680051fa1151c0c065528a7d4f5f29a64b941ccd0ca002a38180caa3299e29980a0d4127da074f54006500181701e075ff7ef1a10b, 0x980a0941d03a054db38e683bb501c2a7b1340000c06513467a603884fb42c328000ca26a84536a8e0615dab1be5416bdd404e806557cf15004531fd0230067800602cdc6000027b1e4e148a000a3f4229b547030a504d2bb, 0x53c6795dd7ba6787d3a62099b2ff4628356f368ee8009a64b941ccd33c00032d36a8e06286a8ca678a4364c0506a0a815031346793dd40a7aab84d0000318a660282507436c55553bb3370fd42af867800018a8ea3299e29, 0x51d5ce5bc6bc2790f242554c4794ee4657900000c5473bb4d95dd054e94228f89a52891e6d283a0740abd865565882c7aaaa809b53db5faa8a5ec9d9250ccc0002b95396554dab797e91c00508a3e2694a065a6d51c0c29f, 0xa8f4153a2479b4a0d984dc79140e816050b619701e075ff7ef1a10bcb387d555404da9edafd5451f8234557361184f40e18c8791f242554c434cf2e248cb04e0416d04819f423756600030a4a582600141ccda0740b254c4, 0x66049d8446bd14032b9e27b60a39fccdcb24ad806000c0f80d7facd5d78609f1481ca3286938b660000eed08a3e2694a065a6d51c0c2bba0a9d123cda50740a81b30b149eec5d8c6be19400018a6d47c4d5085287755dd7b, 0xc2001848610c2002add5e0c218400310b59984ee800ccb6a179283134908bd97b00199a4d17b0016b0bd89a000a31c451e5281940051fa114daa3818134a50ee865a3d34c9728c5074cf38d0bcd140a81d404da9ed564bf, 0x82e00332da853eebd284a68280029980ca114db38d0bcd1501e43c8001a6106dabb5049c14ac7b5569983df9bfeb44b22dd6037ea815037089b63dc853ba9ed5606170b2febe2254a052517c743700799d3c8000c42fc061, 0x52b1ed5daab4cc1efcdff5a23e56f0e5ccaebc68bc37860028fd08a8e06032bc825ca094a4c0790000065abbf54229b018a668374c17ba0540ceee2779105287d6053d05d5753d7900013dd8aa15782ef5dbc3f3ad40555, 0xc3f51ea358a859a8a41000b591fe400005aca0d41502a079863f800a8e032d4127052b1ed5daab4cc1efcdff5a23e56f536790aee998c9d2c0613a28caf7422c850da1f5000caaf97f3c5403c32298fe8166f83a002d4127, 0xa987e87058cc3f5e0351e62b0cf0350001cb68efbd9bb436924aa73a8ca30fd0c97927e8000e5b477decdda1b4906ea39fa192f264a80007b43683ab107a002a328c4f13015dd1c07b3695ca8a5136541e8004e920a48000, 0x17ec2c1cafb5ac7489a856a1343e8b661a355841ea9ed4e1a93dd3b51942e82aae07200287d09b4968efbd9bb42432d4aeb11e3dd09ac55aac1885ac65d08dc1384d5da6c161af417ec2c1cafb5ac7489a856aaeab908505, 0x24e0a563dabb5569983df9bfeb447cade1cb99687e1fb1524281d024ea0e53da73b17632a3abd41e3834b0c97920f4005ac0720e400546b4968efbd9bb42432d4aeb11e3dd09ac55aac1885ac65d08dc1384d5da6c161af4, 0xa6d4228f80cb4d6a2d55abbf2c1efd127bfe0a568ac7602f215dd7ba669d20ea9448f36941c8026c0f681503c4f1ee42cb7ae75aeeebf90d576ec94f550c03000310bf01a835000612158350000e41c0f716267a158005a8, 0xbf37fd68da824e0a563b012b57e8ee935a90aed5d57d3a400055e4a48f4aa6d2942c4002d5daab4cc1efcdff5a36a09382958ec04ad5fa5072028150326b5215dabad72560005abbf57f6ff07026a002fc64b0e0002a3818, 0x5e42692166cd368597dbfe9624588b0006123ac81c0b5f6000065d5bb63b055e4abbb6d2952a1b6a7bac55b6be8fe7379fa00169cf71ee000c0e551273dc002f45e93cc0014f80c030560b163fa02748b1000b576aad3307, 0x9cf2deb13921acaa1e2c1d000ac2d5daab4cc1efcdff5a36a09382958ec04ad018a039d89ad3b7914814aa8e9bef20005f4b5094334df944ea7d5da31a9045addb3d56537e6e295790002eacd667a002d426224e0a563df9, 0xbfa5880001853e58a8bdea3cc032872b0a8ea32af5abb5569983df9bfeb46d4127052b1d8095a3f54073b3c826b4ec5018e51d4820eabb3f40000c283a8f6a09382958f6aed55a660f7e6ffad11f2b7864e9651839732d2a, 0xb557fd688f95bc04406018c7f40ae264a5069090d250a5534e77cac527932bb1fa0019a6fca2753f6aed4127052b1ed55a660f7fd689645ba8defd2f2018060b155e4a07eb1fd021562692121a69b9bd5da318d86e2fa450, 0xbf56e6d894e676538003c8be96aed4127052b1d80dfabb62af255ddcdf4aadcdb129d40dc247b90acee0e800b576a09382958ec04066a426b406ede4abbb4ab263c800058b34df944ebcad5dfacc8b16d3307b5049c14ac7, 0x51d47a69d6467aa3141cb752d41685d74933024b1000bab37154cdf50540e6f2a2b1b6393dc990007ead5da824e0a563b0183b40649dfa90b1ede416253f51e9052a29d592bb0f45515890688a92a002d5da824e0a563b01, 0xb156aed4127052b1d80dfad497f6ff2ab3f562d3f4950016aed4127052b1d80dfabe97d7525fdbfca80fd58a4fcaaec5c1d0017e35a1fa0016aed4127052b1d80dfab4cc1ea381853e588fd3c883b4063dc859261864aa95, 0x9349ed50d039a93a1412a99a73695c49e0009ed50cdb934002d5da824e0a563b01bf5342eeddba031ee42c93678cf000162a35426d5da824e0a563b01bf4032a3c26ac0a7b3888aa91a92fedfe678cf0002bb11483445000, 0xb16a793f2ae94b254005a824e0a563dabb5569983df9bfeb457fdface32f81edf4af77f6ff6a43f49d2a3d46b39a774f34094a00287d090312793f2ae5480f68e49e00187ec550903162f3b63107b40a4f52793c002c5d89, 0x24e521c1962001824899130000300c5a8b577e89382958ec04b1509a352569533cd497f6ff64c3f5802bb283ac03346680092b4a8b151aa1351d9e28fc34a7b38d48114cf000162a1f4240601883b87ec549567927950e1a, 0x5496328e35f2c4002c558b556cf00050fc3ea82fa99e00146a84d47030a50b119e99a91d41cda2c40028d29401833702e03c0ebfefde0dc174272cd47030a7b38a8c0cbad705283a0540f28651cb798237308c2234c63913, 0xced76e8d5090189eeeedde54307e954e6d4d8c154531bd028257000030a0c064bd9df34147e30a552a800502a069ee4f000b1543c0c27e57b40a81ccd4f6a7ac66716bf2540050fa12334065472c54a8cf58a678aad5eaae, 0x4f9a2e5f90e95c0029064aafaa3a6fd7331dae66eaa4caf4f15169faeaa3e570005579da4f5f41566025500019b51e84d1a2c57d30fd8a92b62f3b5ae93d2aa5728c46d42d4f162000060b15f4c3f62aa38cd92b62e4f283, 0x1e8a547a00095d43e84d1ace2aed4f533a3958152291a54a3e76640bb7776724d04f4aaec54ae0013593f2b999b369414ec0009f9524dc9ac002a229fa0b45f14abb575aba9057db159294acaeb8d30ee3eb954136b2ba9d, 0xc2e6c16e2de123854e99e53b8f6a2a12fa6d4d8006454a34d8005fc5ad6818559b4a210da6251000c249792f000a7d84613c879212a9e53b91967b8002c491d4a295a553b0004d39b491d23800c32d7e5700053f42e574d3, 0xcb54e0a515758985cd82dc5bc2470a9d33ca771ed0e725e94528800c8a945288005ad682ada518d902cbfa51000c2acd81c400d32ad80061239c738003018ff02e03c0ebfefde34217966cfabbc153dd66e5aa70528abac4, 0xbe89469057d52b34e6d40653aadecac0b000060b129fbd479866e05a8e16d41d8a0186015563fa030869e0a095d5527655e31ca3a955364a2c2321e474c47967b9d84a200302e03c0ebfefd980c7f94728634217966cfacd, 0xcaf32257423cab95329308c2386322643c9049cb18d81c8771cd944296e75f76877dc002ceb9d73a002ceb9b73600269cdaab75ac002b95716554dab797f56c00520156a566d4df80ca7547595988a6e9b000030a0cb100c, 0xc90954cc1d13b9644ec1d800181acf9d88cadbc251d800181701e075ff7ef1a10bc0d67cb89e46badc434d91001a2d4b593b22acec48009a52ff5dd780015ae1bdf5b14a7f02e03c0ebfefde5953b56f45ceb53776d3d0a0, 0xbac528ade1780a88729443377624006023766ec0029f61184f21e484aa77232c23000032c4c37a557d40c29fbd479b02d470b6a302c283b1580f03affbf78d085cebbb69e85065795d55211e55ca994984613c758f721e47, 0xa26606c1718275d80f655cb8e98cd1d800180828851000aed4fe05c0781d7fdfbc6842f2cd9f59b968a515b58985e029b03565fc4bade192e29d68e9714001848e91d2003052bbc0b80f03affbf78354f8f1cb308d66e5a, 0xc2385b0c159290488728d3728e280018e51c9440000c19a58a5529fc0b80f03affbf78d0858f1cb351c0c2831e8a302ddea3cd02f05e0da6d3b128d5ebeb0de9556b54d4edf75783b0aef0558910ae2984613c7586323a55, 0xc4f57a62608d14edf0c0d28160032ce16c3048863bb776e002eda9fa0b40e8118e7f33d5435925676c2fa4f77dc000062b03b140e810cd2c52a94fe07c06bff2cd4703148055cf2575415465eaa7679850251c4f57a6268a, 0x3b140e8100c19a58a5558a53f966a3818560e295de0aab7416c228cbd54ecf30a0bb6fbb13df6abd823452aa9d8c2309e1884302d2a8e51a72b904bcc94e2e104800bdab2c5c0b800185253ca7001851e63cc00140e81650, 0xbed57a62608d14aa984613d0386321e47c9108493a624aa34cf296d0d8e2a85b305599f66916d00181701e075ff7ef1a10bb3ea302de94cfb349c5000c0b80f03affbf78d085e06b3f41609c6551816c1216d6f1a10b6800, 0xa065b54f818a179a210d3c55934a5fe7d798cc0c725124efe66e308b1eadad8592816002ee8a0bd17a5e6290bd6f30005e8798f30005eca0b42de62bb55c7f5f54d3cf8f30005eaa174155627c545349e600053f966e2627, 0xa5537273aa653aa59545849eaa1ac92b3d25a4eb132981600301329652002a38cd2c40325558a3b140a81a092db81701e075ff7ef1a10bb3e1b205a8c0b74794ad2a9b939d5329d52cadb3ed84b252fed8694816002c5502, 0x4a26ce821f02da002eadd795c001552a0a4129c004c29ab0de0580041276281d02018334b14aab1551cb6c0bbaa3b1fcdb4b6d6d4b6800a8e334b100c955628ec502a06824b6e05c0781d7fdfbca39414fc0ba0aa328f295, 0xa3c79850532c178372de53610fd104800bbb42e82c09bd149c5028fa287600016253e33702e03c0ebfefd80ca8e0625558a3b140a81a092db48055c0b9e54d94ad1e5195128bd0ba0aab1369fd94f49e57573bb19572a28f, 0x3148055d3652b8fe80eb941389e6268a6118470b61824e520728d3b134794633041200303e035feae8ac922729624000cdc0b80f03affbf62ae80e3fca39400c00c2c54d941d2052a5b68754053f51d28a8e9bc761465ea, 0xcd1647052bb0313b141d03a0551e954dcb5b7d2fb65b7dcfb800605c0781d7fdfba0740b28e501e2a5a7bc23b1f7d0dfbeec1b7772b3ee000ac555620b5a002a3a8c03147832a95a556440016da1c5894f8cdcb381c06547, 0xd842e219a030ad84b6800c0871a76000b89311f7000b8971904800554abac558bcec5b40000ca8f8e55da8ca394154916200151c6696253e5b6a050e4139a2c8ab17dd0dd5558bb18d7c6680019a031049622db4394fd40, 0x194a3de0d642a0361c7162001809e0bc1000060669627115126064aa038fe1ba92a397a29396da819d94058aa7955450251412fbae3dc8b9572ee65cdba775235cb74c588f09e16c758f32263dc86bca766543cb892cf863, 0xa7828128e2741270df75c7b91ae6e52ba55972e85dccb9b74eea4b7c26bcb0286ba845b40064aa038fe1b8cd01951c0c162a0ee20b6d05a2f42f345408439d9563859a5a27452a2c0f96584611c778f30c52727c98b288e5, 0x2daa4a8bd0b54950210914559ae4b1000a8992866d272dae15472a0b1554b3b3d3a7a5b400018bd058b25501c7e03257571bb09445053279180f02e07caabfcd9dfbca8e14005270317a2a2162c954071f8cda810873b58a, 0x70a00006547030a31c46392da0006680ca8e063255012c4a31c450d561502873d354f62d504ae9bd48aec2512db5d1c2962000e214664ac7ea4af51d23ccfd050308a2ba28b68002c547282a922c4000b164aa038fc66818, 0x70a00066962a405b55dd05a380300c385a7b646fa2aab14b4b3b2d200006006162a40334b6abba39415c2e6bc7351d9e2c0c7f405e465bc0f8471de16c304f8ac9221ca329c85910013593f29ab5b7d2fadf67f363ec92b3, 0x5ff7ef1a65121764566e5ad154e0abac4c2e6c0cc9ab5cab716f091c2a778f2dd16840dc1246eba200302e03c0ebfefde341d646b2e42d66b7440060e23446800607c06bff08e16c304f8ac9221ca329c8591000ac29ebd3, 0xba39be3e5d60017d15dd05a399adc2e3fa039daaadd15e569ad45aab577e583dfa8f721744baf4a649d315ff45e0a568ac72c8c056ec932b453abb049abe8963a02437c1c2e88005774befa505b3f80f02e07cb394305063, 0x9cea58f7655506782c8a4cca4930002d2a80334b15202daaee82d1c0198e6a252aa8e062eb2aba78f22eadc48f8a0d861e000eaa031d766dcdb8000cd2c5480b6abba0b4733580cc7351f1fd0179196ec8bc8000aee82df4, 0x5657d92600019a58a9016da54032a3e395a55000cdd17900640036e5a550066962a405b55dd1c4997d00ce6f54539c0c800bab710765b4b6adb96954019a58a9016d5774168e66b0198e6a252aa8e06155e57b14a8adb576, 0x9d4588000cd01951c0c162a414a8b6819a0f30141d02a0737273a4cb1eb4ac92b3a94a5e8bb6eac8aa28e3c85e56a332baf41ba6129ca603200303db0a60f20004b7c278f179651d27943493296dc0015b29aa0ab4800296, 0x55ca928e0190013015db0ca3878154bc80003340cd092db43f34590a8e06295162507300e1df2576c328e1e04e2aa19b5762c4002950cd033424b6d0fcd146a8150399b37273a48092aed5753d82fa254786cbba832a15db, 0x504032601c370b435e45091569454763fbbb37ef380755298301e05c0f472f452751ebfd5d0a0cab43afdd7dd5d95345d39a786cd448cdb08accb10009f94013f0cd00151c0c0cd0334268796db20588cf58a790a0e4f53d, 0x4f69815ddada393f154c062c40028d018a8e0653a282cef34e93a944c00000c5470329d2a228253e3d14ad05a164b95daba2da5b400520c955015216d51d37e6eeb92da002e34c3b8e9f9504f28585b400018a8e0653a544, 0x5880c5470329d14100c2db42687d1ace26793f29eb150b19e560be8983212bbb5b8c28e68cc7eaa66d406430ade4d5632da003022184300000c5470329d14100c2c45b684d0fa359c4cf29eb150b2b02abc857d053e3f, 0xbdab66cb80e01c00302e03c0ebfefde342161632ce06b3ea08e1a3cb640eb0b9b03292232d35160b90cb591f23e0000c5470329d14100c2c45b6601c370b435e45091569454763f9beaa68e5e8574282be9f6a7b4e555962, 0xc263127100058a9552003151c0ca74504032601c370b8e55db0ca39414f02a8aed5bd4496d66c9c53000050401ecfe03c0b81b03e591e216031e555ff7ef1a10b23f84c9565a074b116e1b05bc03b0a9de3a6dacb6800, 0xa40062a38194e8a093046253e3d3345404c000130162a554800c5470329d14100ca1f46b38a7e528a7a9e92eac18695dd76a3905efa61fb159090c462000a0b00e03c0b81f05608c16bfefde34c1983485c744e383d84417, 0xae89d11dcde1e8000e1cc0572c324b59052d43c0c8000300300ca822c5481304dc1e93031cb0c018002a3819030a08b15204c13723152a1e8a528d0f400058a90018a8e0653a28253e3d3345401e8000974da57318800162, 0x8d5022a61e54177d1e4000c051aa3500094a030cf58a0309821623324eb37246435f57a8f327514133aed98ec71022a41e55575ede4000a0540d3aa60000f21461620013015d9c3018062c850da1f4b32528ea8d37d54d1c, 0x1850e11c200185254ca90018252f25e000066602bb0193707a162a8d4b28799e79147154aa41feee1e4000033370060f42c551a9619eb15466602bb386061301f5859295198ff24f9257d2a959b90f243c8c7f326d75d5, 0xc3037b2c8cbc0f80d759595fe110fe1f5c879271fcc9b5d7571b46a3cb532fa20b3ea00093acdc3039702e03c0ebfefde3421791f21afab657a3404c0c938195d9c3ced76f1b45a310280e04c9952708fe1fc001664fe1fc, 0xf200ccc057670c060181e858aa352ca1e6793f58a77162c7fa3355249f24afabd0b3721e483ea282ed98e810796fa57b5563d0000f42c4032a352ca32061e419eb1543d3f3b8b164c119cc05760647faa94bc2cc93acd, 0xb4fadd0580057603301e05c0e4c17fdfb2227f30fdf4beb5ef05e0d41782a3952b32ca3082308166144fe000be4032c52d8b168cc939f5a381273e5765427f0002cdc3039701aebc0ebfd46104a682cca80d72b2379cc1f5, 0x61e450f4fc3d2602bb3867f2a352651947282d2fa739f0fcaa166d62ebda7a4cc7bb1fe6ba02964fe000576030fe5a6b516aad5df9cd2c1efd6a524f7fd188295a2b1d8093f5b187ec558bd447f0005f4af682d6c000, 0xbf4269ee82fa0c9092823144b992454ab2167ff4da1a35f8fd3327305e002d3c1a4cc0007a3c80333015d9c301806287a7e3f9368f00ff6974a68cbb8b4d6a2d55abbf39a583dfad4a1270f927bfe8c414ad15b0b1c9e9fc, 0x1aa3540059940e81c00614844b6000596b2e5ccb9800bdb65c4588b001a6d9009418a25680a66000b644e89d0000c82f44580ba6c1bb531fe000fe3c80333015d9c30180626d1e01fed2d451e35e56a332daab577e734e67, 0x54a2760297f060b6264d48c16090e02737b43547389d001811ab8d500167f0336bc0b80f03affbf78d085ac4360b7b0bae59806ace1c9622080b2c89d06e8b9334458965fc4b8301165cd6c548aaaed5038d579a274002d9, 0xc238633593e2b2394658de72027400019018f74fe02f00f81701e075ff7ef1a10b030f202c2021e39670359f1e93015d9c3a534d059d1c3c67d49395b28ac232d2c4c2e6c0d29ab5cab716f00ec2a74cee36b03c18c7fd0c, 0xcab952b796dcd635472e18ca55ec9466f993406ec82f000a3302e03c0ebfefde34217966cfade360b132d0cb1bd8449f159720354001fc05e01f03e035ff9647a3c80333015d80c030f744ea8c51347282e7c5515d90896d, 0x13000c82fb214344ed0f790aec06018a0a9d2bc4f1af75307fe6f1e58fc94000993455398ff000abec758db0f0e95bcda13a0007a3c80333015d9c3018060fe02f00f80f02e075ff7ec4ed46a4cd2d4651ca0b4bf3e2a8, 0xbec850f1e8066602bb3877547622eb697d2bddb5454cf2db3ebb6e8a80066f8f88b800605c0781d7fdfbc6842e87abb018062c758d8ce9a311621c7f9d93da74d4d471f5271a4cc209811132c78e399fc001825359e3, 0x98002f6acb1782f000605c0781d7fdfbc6842c2c0f1cb381acfcc057670d5826baf6c2337e5acecb130ba74360b7282ade01c18f0a9d33b8dad9b000c298270239c4d600184611c3049cb195f1c8385cea66000b64708e1, 0x1019585884d60026001905f6428689d1664a07a1fc5788ab1fcdac0b80f03affbf78d0858187901632cd9fa1e032cad8857c99935b363c764b2d53cb0ab11399963606bcd6d01868b79ff8c53222f0263210980030704c, 0x1326001905f64286a6b13a2cc940f43f8af11563f018a159b515a4d304f13bd6ae00142a97a2acd80004c98006417d90a1a9ac7a09d1667f26d128a1ef2006018642a168ad26a7878950b210013004e8b3b0b6519b321, 0xcb367d66e5a4de49d626173606bcd6adc5bcffc073b54acee30abb687274c4716e8ae2380059d1eced9db000c1c8f5dc0005969592b000c08e75da800bef68d672d35d82e42784e738c51ce8001702eec5b9c00182537a6f, 0x1811a426f0018252da5b00181e86ab84cd53508a8fa2a7f00060450e6bc005299a49d04700098006417d90a1a27459928c0e3d1e40189b47f15e22ac7f37c26321b16d5eca26611d61426000c0b80f03affbf78d0858f1, 0x1e8aece180cad9616ca43ab1cf4d52a2a11d5de6963fa399572a1af3f847f09a5b59a846ec945a2aa1c8f800c0b80f03affbf78d32aa8f4de3f8890e7818a1ccda87000240cd99b001811a9287001838891120016887f0fe, 0x321308fd70b10a98260000993000c82fb214344e8b325181701e075ff7ef1a10b1e8aec0601823ea159b53c8756395288e9a54bcd7ab3a9a47c0004c05f64287cc00334344e8b325018f02e03c0ebfefde34216061e4058, 0x4e815f40616c3190f23d0b244360ee0636d66c43b3ba05e000e1a8e5535d2600073dd436bf2a713a01c001c39800615d8197903d017d90a1b43c4e84c5e56a33289a484942453afa0a4a04709ba0daec0c80005f436c80f4, 0xc0781703e59caabfefde5405f4354651cc529772960dc1649d2f611c2d8623b13e24432c260f400e002ceb911e800304923098000e1a8e5535d003e05c0781d7fdfbca99572ce06b3f3015389d54c8eebf3d39a49772960b, 0xa64abec72a794f4965733dbb0a587a1eec035d2abebe1e80019ea96ca182f2db08c278f321e484a006728e0d3b87ab29c68d7c3d0006094d80640000c031300e1819a1348055d2c51d8fd28e95a6551a6fdddbceaa6ba007, 0x49963d9b56db26a1803800c0b80f03affbf78d08585bcb367c3182a1cb9696f63d340661ad123000bcad4665b55a274b557786ebd298aa6b247c0001800e03141a82a069e286a7d50162e83df236b4574ad02a404af5cc0b, 0x29057c728d31c2e588f80053ea7a668f40000300c007506a08dad02a07a56a3278a0f4368adf25009f47a2bbb209b557cd297ea9424d2523f80f02e075ff7ef28923aaea3f45308c2790f246497e9596ba3c1be8796044dc, 0x610fd094000bcb788f7000030030dad46c0a9f403df253f42c2da8350540d40557c0781d7fdfbc6842f2cd9f4f140b5ccd297eaed58a934db4948fe5a96fa296250436196d6f5651921986b33225000303e035ff96708e18, 0x7dd6394fac049979e53d0bb1f3d42da86b24aced857bd281b09400000e6794a9fc0000613ea8350540d4058b0189e0dad46d2b40803df253f42ef55573cc4a157d8e562b0290295541496574debcd76128dde3dca3f45574, 0xc3031d84127c220313c51ec0b80f03affbf7947280079ce5e4a80d799ae192a9137b69b0005f3aae8a800605c0781d7fdfbc6842ecf80c030a0d415034f06d6a3695a0401d4027db164a28f5313f94826e4e72f2a9666cbf, 0x61412830186d681a782514ee4f58b00e8ab02e03c0ebfefde3421767ea3502a3d4c4fe294a4137273d264d99f0bcd16bd12fd4fa4cbcd42ec79ee0b777aedcf550d64959db0acba503626c0019640c28350540e8168a, 0x6141a82a04030da807c4f458f74f7bbd3aaedb5200001eb2d7b51f87e7be276900034aa8350540e814cd7dc932f3d8fb6d6d6da0ec9eaa1ac9297b60dba82308566fd2b2b21000a5154293acb2fc28b08d1596e82287, 0xa4137273d264d8aee81287a16c86f51e6bcd8142de03c0ebfefde3421794728659d2ac2308e16c75861fa649290660728d369048ac4b941e0d4b0460c782edefa024c3e54d9225572c2a84b0b813f2c84f800bdab284f89f, 0x1502a000007030a08061b550740a81a782514ee4f22a4d939e902bb50f49b02e03c0ebfefde34217966cfd46a1616c4fe5a96fa296250436196d6f5651921986b33213e0000c00c36b51803a8250740d3c128a772791558b, 0x36b40d3c53b93d51a82b5fb1d29d605f4af73d559a86b242a000007030a0d410f413f39e90502a0781701e075ff7ef28e500186d6a350f99b2570faaed437d2bde0bc1b82b2dc6ecc0c23088a8226348939487062a000609, 0x1500015dabad72c840009f030030dad4650401ccf4952a60004f8180186d6a328200e7f14ac9515000003818506a087a00ca4139c4f8a8576ab8bca6d97eab04f80000e06141cdc150a74945204996059ed8f5043d04f80c, 0x4a3778f728fd155d1843f4548002f550b2a60004f818504a0c061b5a069e09453b93d81701e075ff7ec038f4a8da56810a8a4b478a9c37c94c8682b5fbd563ac61e6540aa9525e695d4caba5d8cab951289b3bbd530f728f, 0x30a0d410f401940d3c1b5a8d40b01e07cb2bfc9453b93c27c5422ab169b28595333c7f1909e686f496f32a451d89df768a61184709e18c87920a40d3691ae6696493cafd20409f000394ac8de728d200064ad2b2ba6f5d8, 0x1cb995078e079288c00018506a08061b5a069e0540071e955de989fb5049c14ac7b576aad3307bf37fd688f95bd4081c9366037ea42c7ba3ca56904dc9ce930bcd8fab01a9078e0b276491192800140d4049ea762a000007, 0x9cee486b3c54d80000c283504030dad034f02a04fda824e0a563dabb5569983df9bfeb447cade60201c7a546a0555de9928643416a66961925689adf4a6488ec758c5544a0005a824e0a563dabb5569983df9bfeb447cade, 0x316a09382958e4d941a82a0540e3db0190b098038f42a6798061b5a8c3e56f50b193a58308394f0c84ac26c52973eb29530016a09382958f6aed55a660f7e6ffad11f2b7872e65506a0a81d02a4b2def35653dd77aeda51, 0x199a521580016b10815300001c0c2835043d28589fb576aad3307bf37fd68da824e0a56393660340e815fa90b1ec0627836b51a13504a1527ac5953a3c194fe5cfa4022ab2935d481940009fb577ead55a660f7e6ffad1, 0xb37696fbaceb3568ecf8fa316035642f51ca63c4484e180b4e3c3045da6344480011e49ecfda32cab3c72ac41f642cd80fa5d8b742709161eb701d8fa001664e09c10001ed0855d0fa6dd7c9b7001572af9b7400b5ad0210, 0x9cb918a59f584b257307c5a66c16201018224d7b0100017b56caca020040002c958421e2107b0f81faaf07c00021843e86b1621c001b788421ac52e0113682d0ad42ea7ac85aee21b6301e088218b747d80010d629701c1]
private def sub_c_2_4 : List Nat := [0xe60016c8980260007d8a4b377dd675a3b3e0e98204f09cc4d8a2e40201cecd2c259204d631c7590594b22eb0200005259bbef68d6703a60813c272e4628042cd2cf1ca0348792c58c040000a4b36b3afb83a5b968d8204f, 0x76016800596344364005ed1a8350005ed1b22600059ab4168d0990bb480a07bac55aabb4d82c3b155447058b0da575a1888000218445510f8002e24c4b356816b028a229d2a0d44278168ebb3e0b40004b8a4027572afa00, 0x686134005c49797184361f11144146a494e950e2e5453ae3640009810d71d228d40f82200045c2d10b8d30d97601f00059ab41690140f7426b156ab06b892f2e34c450416a62dc744e1f04461f13035122c5c2d10b8d30d9, 0xb47692d490c5aa09d6eae85dac18d8237586bd026d5fabc34413800b340a07b84d0e7682d1a1321769162ad55da6c1618bf616c4d832d65a86dc4bdc403840c6d6620b43463fcff98b98513d011b362aa80e0b187ac3695d, 0x17b56cd9701e03c0005aaa61680058ab8931aaf27bbe73fea92800b40003982711f6a4b2da001b66c72df759cb4ecf98b5babd57c8f8252134859745f863013800b32710268000e6c044be27b3484c7bda0b420a085ac5, 0x5d63647150d6f89e20dd13b8e2206a5470f84f93bb4c9fc1013dd3ca721bc378005e37125e05a13157af9cc598d71a874364f01b4d350da242fc70888b1c365550d90016747b3b21b2000b417c1d0f585f8005996587986d, 0x381ccdbda0b36802fbaceabf57868acf5a640ecd5a55f21bc2784e5c8c3cbb03b5b81bc005c49781684c5a0b377decfda55f262d61344abd7ce62cc659c226e33042e80ecc0b1231842cd8176588bf4078a65ec30578927, 0x9b988f1245fd7c988f2c5e04a0013c2cea8e4f93bb4c9fc9ee53d3cb1a0b4200258e6094002d915c1bc000acb416856a2d62eab15770b0abf579008270000401386fb477dd63d9bb42b5c85aee21a0f00800002009c4be27, 0x2ec6c1620925da3057892709e23d80103b341357e825a1c9e286d121c371ec7281554a826a81c00049efbda309ec101dadf5d6b38ba5c4abd7ce62d9f0b531a5e5c61c5435be27883744ee3dc8b9572ee6025508914eb279, 0x9ec51721b058829759acfb34b09648c1126bd80800015989cdb827b36225005f7abf57ad1d9f0de3457ab055a662c0e1c660813d8a2e417a5d97fadc038002cddf7b3e62d77dc4c4e802af5f398a16a6301c97971885ac5, 0x2b057d5205a0003904b04e0031385a4000940059bbef67ed1ace1716281d30409e13989b145c89a6c58b95a66c1620a5d66b3ecd2c259230449af6038000080acc4e0705259b4017dd6755fabd68ecf83a0de345822d3, 0xb14b941d9c662442d62b9d360b10728a659f66ad2ac95f2b80079765ec3045d2f109ebf41392605b149ec0d31a57cc7510300407820558aaed90d600200042c204bd4f68f665ccc85065020000216aad2fd4ca9b0d4d5040, 0x630c887400d0000405c002b400a0525a3b48b596a175216b157710d176e701e58c6023816aac35da6c001000b377dd675a3b3e07001301b343e80698b1cab757aad31f04a485b0438c008000b804a25c0e1b7b377decface, 0xa0540f4ad464f03d04faf2b4d6a332daab577e734e6760f7ea3dc8524f7ff320295a242d62ac71f2c049b0395bc185282271ca0445412884c52432d147a7a5864a23b1d6310da322a65623acb97921040f1a100403401000, 0x38002d5da824e0a563b01bf4032a359c4e7a7b4ee3fd4176d6000f020002f04cabbc03c005abb5569983df9bfeb4403da824e0a563b012937e94fa9ea1387eb02aebe95ef15458d497f6ff34201a0000380c030a0d411b5, 0x38040005f94656a10d80200e07338e685814814aaa09be070002f2b577eb322c5b4cc1ed4127052b1ed55f9bfeb447cade022394b22dd6039a7328070180613a696193409c23c94e71ee428390c2219282278851d65c9b8, 0xb5569983df9bfeb4403da824e0a563b012925916edfacd2f4c06018b1d6313f21b46454c06810a060713a546b394334f69dd4189c12d0994aab80680044e9423a81e370cf81280000401f38e685814814aaa09be07000010, 0x52739820000b5049c14ac7b576aad3307bf37fd688f95bda5864a2305a002d5da824e0a563b01bf40300c546b39a7b4eea0bc00413f50f0389ceef501bb60940000200f8fe640abc9491e94a93038002815034e6040005ab, 0x8200001007c7f40ae20ab4349032525048f2b14a293aee10400669bf201d13dabb5049c14ac76037e80100cd4ba7b4e810d4189ef02500809cf1fcc8bb62af255df48e8e149d7708000001007a0376c55b4dbbd77d23a38, 0x9a52fcbce295774d82080000e0614f8f4a1e9f8128007a601c0c00d4f809416841a1f9c53f0f401a0000c27c5e56aefd66458b69983da824e0a563daabf37fd688f95bc0473480200ea7d138400834168a2acd153c6bc536, 0xca00006e05c0781d7fdfb220809e980200e0300c27c04a105afdeaa8c2ccf31302220415627ea1e12eed8abcdf92850247be95ee9481c09d82f06c8b04a003011f409c0031fd014e612c000184f80940100701941738aac, 0xb1d6313f06555caa837df554137039a94cf95de8e2934e9430068009b534d5c8730000613f502c0b80f03affbf740f28e500180408820200401d23aae554a50fe5f4af75df05e0d50f2043780000401e84d20156a55504df, 0x9f0a154bd140f80000680200e0300c27e57aab81286f9b41cd4e4d6b2b4714d8650de0000c27e00e0314a67cae95968e2740cb51af8293a52a54fe26794b1aaa406f0009f13a50c0ca0000849ea760940000200e06006825, 0x48ea5287a95aeea4e5f87cced9befa2abaf73515642199021ab829c52f3e04400000ea533e00256ca76b6cf852e2180000c0f80424f53c0f800003d0f53e008060184f96369fa74a0baba69a94cf8a566e4e856ca7610d6d, 0x5637574d352aa5006638a62aae6a42110d5c14e2979f02180007ca1e0080380c03091d4a67c52b7a2bba9397e2230cd8da781055604b080d7eb2ddbcdf80f02e07260282fa2ff03982efde08c1a4470648403800003802, 0xa922258463a11e6a80e000c0b80f03affbf78d0858180af67c011275f4b36d963d328d5847800d4581701e075ff7ef11111c424c0cb4388e622400007005aba69a94cf80331fcefcdeaaebe4b6adaa7142cf811000287807, 0xe0300c00d039426900ab52b8fe6d4d353aa72caab75375fabecbf560aacfb53b9f89cc0680001a0080380c0301be87a9f0f80713e58da7e9d282eae9a6a514ad7752621a8a6a2c078170386c5ff7ef1a10b1109ce6a657, 0x4e946444000038aec0380c030a7e85d544e81bc5987c528a542757710c0000100c9b41cd5bbdd0f8002bd127b577eb52e9e053a8163e9d6021bc0000200e0300c509a402ad4fa9509742e6d4d34e8a769abdd56e07000002, 0x401c0601857621808247096a533e1fcbb69eab2d77bd028287d785273202004e10c0000681c5776280101810c67b0fdf4af62203e092d6b86a83560aec9d20bd1c10c00269cda80cae6b809200001c0c294cf95de8e293, 0x1240340e00c0314704427453f552bd06f24f80f03a5559abaf0963cc31910a8111c1835e5989371e2aa96d114c53dc49000c1c24c4980061245449800b140300804b7dc3b13d5b4a1f6d6db296b0b5c1428920016280681c, 0x5299f2f4092aeea4d52d60a18a7e85a74097322ed8a013000003a9554f43c4900001a07001007019628434d35299f0fe5741242615b4dcae0a16c2ca74f53ac43000b075b54289800001c010869a6a52c51fccf95d2bba93, 0xa76a3d3a5959355c285d1ca5eadf1f99ec84aaeb362e43027c00007030a7d4ed0bb2a9d15ba9b97e2600000d00401c0601c10d8e351089c4e80888130c42c231e111c452304c4d30f8aef24ab0be55f27b88600001c06018, 0xc7d47c578000fc2b04be6c8a2864570000fa1fab087e0014266127614c002d610c14a0014a67cd5d59701e05c0f887040515fec22fdb0e87188b064751480004354601a008038189b534e92a9c13142687df2a2c91c39abb, 0x97c299792424ed43d3f61faa162ac5e2c15d8ac4d22f4c569983dff5a23e56f011ced76d0d46e9606f857c3d1602e03a16691ce78570006205b05c000bf39a51bb7b8a00c058000a0b2f853024a9107e8b10855777aefea2, 0xc4583085a54d282c00005b0b95185780010d45a84d3b00e27d4a67ca8c00806018d5d472b2a74556096bc676be98c2bb8a4b51908938ae052290004bea0a9d8572749042b8005a8bf36aefd66946f99162daa58e2956ed05, 0xa62aae6a27bc7f9f2b2d16a1351b4a80d0040300c02516142f2159fc0781703607221887040580d8bfefde34c4583085a54d038eb1ee43c8e6a8e8b566de640df35d83c0680d00011567f01e05c0f887040af0d8bfefde34, 0x32834cf28f030e2e1b7cb80ba1d08db1e6845ac0d000c08d3c5c00000e27d4a67c10d4ec525315575968b509a8c0340c01a4e942f21603c0b81f10e080d8bfefde34c4583085a546118e8479aa0340004353b00e27d4a0a4, 0x9a9ab93d8b099006800086a7601c4fa94cf9518068020314268b0a4a62aaeb2cd44f78fee201aaf959949cbf4e942e91e42b3f80f02e06c0f96710e080ae1b17fdfbc6988b0610b4a8c2308e12c2d8eb0c644c8623d31150, 0x1beac05800003021aa300d00ea7e85a7413ea500d092aeea4e9067c0054c43a58aa78aa9604eb1480025faabacb3505827b9901d00000713ea533e086a8c03406018a760694fa95a17482bba745260973b4bfcdf7d155d65, 0xa415dd498a4be54c43a27411142e9caab9a89ef47d6d5399fa7c01a001482a300200f3345858a6781d2b2cd4a169ef47d6d5399fa7c07400143c0161f4f53ac5800013e0684952010d51806807030a7e85a741482c052000, 0x8374c17b13e00003a94cf80314e56d56caf9ee88600001c014d35280340d58b3f95dd49d20cf95d00661f160222fb4eb9d1370762b6b6961adaa9ccfd6da7c5b74e76f2dd0740000340100703021aa309f5299f00d092, 0x4989cc504dc9a976e7589fb3f80f02e06c0e3c50111026015c362ffbf78d08890b14922cdfb6f89e7296e03b075918953112cf6c9ab1aa14800303e035fe06302857cb381acf80230a8bc47af76107972d36fc2e74d6e0a4, 0x22383093e804aa9891e4705d704c1d8932a08220148c1742e8002ca4502e800603c0b81d0111026182d7fdfb223836458b900001c014d35280340d58b3f95dd498180e8a7e85a74a0d51a9067cbd0030434b6b0ca16c7cf8, 0xb556aefce6760f7eb52e9e0de49effe64a900a56890bbfb7f9639646f0b740a01400001c014d35299f05256501a06ac59fcaeea4c0c07453f42d3a50c54b41aa3520ae803301e05c0e80888130172bfefa548bf75eb0465f, 0x9a6a500681ab167f2bba93a419f00c074a8d4c45256511427e858f40e8002d5da824e0a563b01bf57f6ff6a4c0145960cc8a021c052000018040200b00e8000038029a6a533e00d0180603a29fa169d2a30a4aca2ead35a8, 0x43a350000180b181701e075ff7ef1a10b1e39670359f004b130b9b05b8b78070c9c2accce98856de3500006c17a2f400605c0781d7fdfbc6842f2cd9f15fa532d2c4360b786e8c96662f40000753e3d0580ba00005003802, 0x3b874dee45526844b1f8d4000fb80c00700534d4a67cbd0c2309cf74ab04e75e08bb7322ef5e63dc3640060e09012000605c0781d7fdfbc6842c78e59c0d67c014d301835072e5a1aeb7b1ee47330d74781717b2de0c187a, 0x9d140b286519022e800074c0b80f03affbf74c4038029a6a533e00d03562cfe520aeea4c0a4bf17542ea30bdacb837058afa4d8d0858f1cb367df75740302c06a0481b2b372d30e24e515626175a06c11e2dc5bcc6407615, 0x5299f0fe5e8ae9482bba93028fb83a0ba02012c585db1d99bc505b4be96d45cdb6b6f595263d210ca167c0140000340d58b0282ea85874c0b80f03affbf64410100700534d4a1fcaeea4e5fd20cf951a988bdacb82f068d4, 0xc141d14a67c3f97a2bba9310d2fc2584ebb73205004e00001d4a577cf947302e03c0ebfefd80c2224c00c08853e9d05985109cc22a4196c17836390860000700100c9b41ce033ddb0caf83a00001a06ac580200e0300c4d3, 0x10c0014a67caca1d00001401a06ac58070180600e2bb09d5ec3a61f020a7e85a741361f14a67caca1380001401a0715d81ab1601c06018af787f37a9fc7e12e85a734e93504da940f81d00001401a0715d81ab1601c06018, 0xa415dd5da93a389d05cd5b7dd2585d63f9913e13d297a1f6212604e000a4df7294cf95d2de287b75406db8ecb6b6d05d0005295de7450250e2e4004da80d6195fabeb2a2600001401a06ac580200f8a6bde1f0e93694e098, 0x416068000070040340d09852962cfe577526138060a40801beb00400000500380d03562c010983f9482ada94aeea4df7496cf95d0270a4be94130fbf9cdf8fe80e891480000a00d03562c0100703013aa3086130a533e1fc, 0x180514a67c0e93525b273adad280d00000534c3e01400001c068140358a443074a8c26c0e07c01a000275abb5049c14ac76037eb34df90280340d58b00401c06018130a533e1fca40aed18d1c0809d2a35f0b381bf4ed48, 0xc7ed2ad756d56d2dab856652a7f149d0f46cab8270000040326d073512f742700000401e84d20afca7d4ad059a6ae82000001a0080380c0315180d509a402ac0e295c7e12e6d2734f8a294ed3f19a0680009ba8c03401007, 0xb3f80f02e07cb21b17fd30bf6b372d579c6849d6210b33269618af008a2e04d8f0136003023661360030704508a0014600752a7f287e7155ca791b08600001e8b51453e1f00000d034a302000200e03027294cf81d26a273, 0x4031a528514163eedab29d61380066a0e61000000d0040694604009d34c39e293c00680000d034a302707cd2a100010070180614a67c0e935291abb10c26ed330713f3715b56d514a5f454f809c002bbe7cae8a302000c, 0x1aa30038020341014a67ca38aec0c5e8018adab6a8a09da543e09b10ca5f03d77b1f3e29824c565a2a87df49d73a15733c4f41380001801aa30038020341014a67ca38aec4fdabbf4031456950f82194bce89f07744d800, 0xbf78d085e59b3e13806a8c00e0080d0405299f28e5740180634a87ca4621abbd709b94c1452970b0b372d5799f049d6268a33269618af008a2905c8e70f800302355172003023491480014600752a7f04350fa6eab84d800, 0x13e1380004e00e0080681a080a514667ca3826eb857701980f02e075ff7ec3e1302234c142d7910c2903e000c1d808520a4000bcd718a400181d460070195dd49d30ac0b354f927a179a020d85b1c8cc43000c0b80f03aff, 0xa8c068010079b501839814b2b4194d81400013aa301a00401c06018a1348055d36038a571fa7c9b501939d3f53a3340e0000340340100709d426902959b59a94e84e0000354601a00401c0c0405299f28e2bb09c26e6e07c, 0x302754603001c0a294cf97a00100d694282ed84b50b63eba01cbe006ad35a8b556aefcb07bf4462ce69e24f7ff138295a2b1d8093f0f97d2a448257627dfc8860016aed4127052b1d80dfabfb7fb523400f80000e04e, 0x61566d675f761ab598203a0776606030f24ebacbc59f590a568c9481a4e300a80010d81701e075ff7ef1a10b09c2cf2cd9f0195180c007028a533e5e8004035a50a0bb612c0e5f06115eb2d548588aec361b05bc4906e89b, 0x397c2fa09b24ebe93101559b6c88be3dc87920ca1e50a152204088c118312ac7011000302e03c0ebfefde3421767d5d86c354d5828000cb381f01807028a502700d01849d7d2cd5d786065815aee5406bb8f02a0000a850, 0x21b02e03c0ebfefd81a1118370584ea8c0308893003001c0a294cf97a00100d694282ed81c02a45e3960a4c53ac4d80010d81701e075ff7ef1a10b09d518061112602cc0c007028a533e5e8004035a50a0bb612c2bd74, 0x18135589b00013aa300c7ba01c0a294cf95d2f801a01a0626dd70ada9cd4a9fcc7f43e8cd8abb6a4e8eab44ce7c08c46ac70042c5a7e1100002754603403406086c07817039305ff7ec88888c178344db08af295e39086, 0x614c35f419a0000600d03413aa3007028a50434db4e64c302e03c0ebfefd911174c2093e48c8784c78df00399f2b688856d416ba002c166fe77c083ea30000605c0781d7fdfbcb396abce171488f25e89bc17836390ba, 0xcf95b4442b6ae95dca80d77de874b7015000070038145299f04356d110adaba04ea8c068062954cf43c6c800c1c4846a00009d5180600d03401c0a29410d36d39930c0b80f03affbf64445d30802a3a48b8c08e5040668c0, 0x1813aa34db4e606806802c0781703e591e24c17fdfb2222eb08e1818182a778d41b35dc0a84410a054000c001813aa3007028a50434db4e60080d01cc153bc6a00d26181701e075ff7ec888ba61005474e59c3032f24611, 0x69a054005abb5049c14ac76037eb52e9ed3a1f00a00000e0300681a09d51af801c028a533e0869b75b44427356d4140ada6b516aad5df960f7e88c59cd3c49effcbd0f80a56893d58e0340001c00e0514a67c10d5b4442b6, 0xac4aa40d00000e036f9d05a996aed4127052b1d8080c031a900a5464e80549accca02a4eed9889cd9300a80000e05549ce2035932bb81500140b1f8ab00e0614ae3183b43c0d000a058ff34df9b5001c06df3abd58513a50, 0x58ec04a88184e97eadcdb110d4063dc85926cec430005180600380dbe77a8f355e005756ed8ec1416d2de531b6b259f5db7b1413950d8caae0b443000b150eac5d8c578138004d99a40340380c536ade665314e607000576, 0x42d09c5b01c0000540380dbe7416a600201806146274038a4eb0ccca6c9ce989efa769eeabd5805a0700001800e036f9d054e8a300ada824e0a56380c034070435779cca5539839038002d5daab4cc1efcdff5a36a093829, 0x2a00055dd500e036f9d5e004a5737cdc7f2a764b02d00001c06df302b522fa018a0b7a8f35abb5049c14ac76037eb34df95e55780601ca8d6729a69ed3a9cc50562bb68e025c9052a89d285209d098917a4222d9b07869b, 0x720000380dbe7578014d3577426900ab51d37c1680000e036f9d5e00553282815039426900ab51d37c0a80000501a69cda00e06039d6bb2a9d14dab7a0c0700000701b7ce82da824e0a40101802b7d00e63f9de0b45703d, 0xb256073c67bd20f4caf62bc58d1c0a8000300541683957627c0380dbe79c41c03d0700000c01505a0e55d89f00e036f98029d621b3883d10c0000c01505a0e55d89f00e036f9d5e004a566e29d52d3d84300000f42690295, 0x3c71dc1e80002a0630285705a0e701e075ff7ef1a10b0040ec1d12a6236c8281940700000380dbe75780c5a6b516aad5df960f7e893dff052b4563b0102a0b41cabb13e21aea8ecb696d41c2957f3372c7db656ca76c557f, 0x40300c49e54caad3a4e89df5193988600005702e03c0ebfefd80701b7ceaf0020180b41ca955773715b29d52d64ac7b3d9eca17496931d96d2dadb6b7162abfd817d6ab9e9abcb7927b10e224d13bd49ab3a9a0e30b26e, 0x1c06df305b5328281c0380000380dbe7578015201560e5474df0720000380dbe75780103da994144301ca402ad474df07a0000380dbe60f682d4cabc0094acdc53aa599ec969ec3b2da5b5b6d62ac0886aaef4c43000, 0xa4c2bd3ae50ca35e021e0bc1b96f2b308aee1442180002b81701e075ff7ef2883907b8d0858f1cb367c0380dbe75780c5f4a913df2d53858985cd82e55b8b78070c9c2a74cee1e58a90f4168ac06e271978430018382182d, 0x2b81701e075ff7ec06802018063050434e951a9a5291669cc98111526144f78656108a8cb08910d58908cdb50aae2c204300181701e075ff7ef05e0d8e42180001507382b1f807038a5702e03c0ebfefd80201812e80d46, 0x4e94c68084815c10c000aeca22b8002f3cbc2b800015c0b80f03affbf78d085d9fcb3969621b05bd85d729100040300c04b260444cb27418a2cddf03716f1c8558000720540380dbe7579844f74c42200063f00e0e40e295, 0x1105fc4b8325b0f70780c57b4e04428ab001852468880000e40c01507a16302e03c0ebfefde342163c72ce06b3e01c06df3abc00b1f8439d622166e5a28a55d626173608f16e2de01d854e99dc3cadbded0241fc2aea328c, 0x2b9672d61100e0e40e295c0b80f03affbf78d0858181e05c42208e16e0000ae05c0781d7fdfb0720f737df4c1b82c0c058c6842c78e59b3e01c06df3abd84d7d12a59b9681d145268b11682dc360b78076153a67719d01e, 0x29036400015c0b80f03affbf60e41e843cdf7d306e0bb5c3c72c80701b7ceaf00c0308f2d903b07585f23488cb4c3e11a554802145b8ba180364c917e2d03a2138b6180002083a3154364006023e43000046e81ba6c5d000, 0x61e90003a55c2391ad9039cdf7d305dd50380602c603c0ebfefde341e2036f9d5e18108c42c1316e0786cc2833436a15094164ea44a000c122c8590002d65fe1d8da00005702e03c0ebfefde342160340381832839a6626f, 0x52a0600a83d0b181701e075ff7ef1a10b1e39670359f00410f37df41568f2d903b07585cd864691196987e11c867444a60a094351b788516e111ab5292086482db5d0860001e84302b96455a3cc2f96b219d1c0a0e81dc88, 0x324398558b262e8745b8b70017b4610b70005b8c18ed7a02c8000b10fe2661e0ab0000e40a86c5760601e858c0f80d7f8f1cb381acf8021ca3770bb2d5b81d40736fc2a7a04a00002a0080c0b35189d2bc04400001c1c81c, 0x9d76b8731664802ac590da43b0b4550aa0000e4220150861b15d81807a16302e03c0ebfefde3421680878e59c0d67c011b05881432d69b61098afa4ebc1a350b32408942dc428b7001756d70070720714a81802a0f42c69b, 0xb8a79447b6f35461c59c4f396110000390300541e858c0b80f03affbf78d085e59b3e008060435761104a2de3606a85bac40a1968ca1926102a8c063f097406a327517a10c0000702a9574d839038a541e80dbe7578015f5, 0x10ab71b780e3a7854218000300e40e00752a036f9843a16107342685517a282abb00595e77d3f02b81701e075ff7ef1a10bcb367c061b058996984616c8791e98531222110220000d880b03605b3e0080627314176e7584b, 0x3421cc100f7cea6039038a541e815c0b80f03affbf6b7b1d094a9b5f149980acd5db1fe55ca9764220000720600a83d0b181f01aff1e396703605b3e01c06df300410e85d050839a15d86cb1d636550445bc39492617, 0xc0b80f03affbf78d085844360b132d00701b7cc21d4cc533041c81c52a03139d4611ca4e9854d17b42c20e688421040054600e036f9843a998a41c81c52a0540c08f11ca305e88e00001c1c81c52a036f9d0b0839a13408f, 0x2b81701e075ff7ef1a10bcb381acf80701b7ceaf0020300f42c0390875331486c0886c16265a611a0721e474aa1071fe6f480746be36f354140df084d363684708f74a0781c800c08d88478000f625e1d88e0000572cd9f, 0x5ff7ef1a10b1e39670359f0040631f83dcb4b130b9b05b8b78070ddc2a490f45020b0745b783d00001c06839a1343d5722a02a1b15d81cac2a4ef9e710040330b038a04e2a6cce216151a9a2b453762a7c2a150b5b41e800, 0x5277cf38e05c0781d7fdfbc6842ecf80c030b10d82de1ba49020ce74c00944904100005703e035ff85d6e039a123c702dfbc6842ecfac4360b7b2c80ec2a7a0362bbc0c0080c0583a6dbc208000734240a86c57781701e07, 0xa774c5d3aab88d55e4a8410000e40a80d00401c064eb09787ea358a92b9d91503d0000600380dbe60e738dea3cd58684815cb20315d86c07a1072d616070e2aa30a009776c1c00000e0341cd09a1eab9150150d8aec0e561, 0x12562a162abc4388afa4ef918282ed98e1128cf09e43c90988f2c080040001cd0f0040601e8419df4085827e6780f40001800e036f9839ce37a8f3561a1f4240ad5eb5d756eda301d8282e45b4a8d6f2e4db5d4ea31f5dcb, 0x222658435f4c3f62844c2caae0413f0100000e00100701b7cea6039ac205703e11c2d860a40e51a56241e80000e036f9d4c0300e738dea3cd4240e56152605702e03c0ebfefd9104055780100c07a9d2a3534a524c0889fc, 0x5b8b780761502151946274a76105150255579d8e993403575550d7729b891ef0020000600380dbe60e738a74a12072b0a93a1e0564aa7e3f939c2080007a0540380dbe60e2a6039a1200b0550fc0b80f03affbf60300c130, 0x16b35600c0016a2d50a524eb1c148070000600380dbe60541cd09ac39c40e2930042ce6927400400003839a1207006d615277cf38815c0b80f03affbf78d0858f1cb367c06018071530015f207ab372d12758985d681b0, 0xb4ebe00e000ae6062ba4b7034002eacdf0300000100c51b6a09382958f6aed55a660f7e6ffad11f2b7872e6540c359e281500169ad58075cf7eac786ab27649430100000093b28d38a9d25fd02a073c949d0db20a961080d, 0xcd2a373ea31a0540e3dda6b5601d73b84bf5214085a824e0a563daa60f7fd688f95bc325792490188dd6ee654c4aca6e01503588c0e62f071a565a1ba07285a298b22e10c00a8005e60e41c8001205f41c800ccd2841c000, 0x9aaa542200000405681d02b556a1795f48160f6bdabb4caeec2084300199ad6041082002d121451a7ed24ca3082002d35ab00eb9f5213507a00281d02b4d6ac03ae702b7d2be135d48054000029a52fce2cf21147a406df9, 0xbd41865f54c4a279b455ddbbc282f31ee11e000014d598428845295553300e1abab774719ea8d52d4355389d11c00269cdf9b4a395be27386a7d4ed5eb2b6514b88a00000ad42f249203146daaccb8a5ddd07a3da674c4c2, 0x4c48bc490941e953345074a3c6ac52d4815423c000242101c0550000051ca0821e073a5452800b2141e86c2155e2500017037d1ca0803943da544900000405422502a071eed5dfa90b69803ae7708c1c514c29aa238958f4, 0xa622ddb7a73140302875db31c9ed4058a2b08fd2b4308ac5b860000620300600001205a460000ccd18c5b800a0740936aaab156313d8b000000821815a0740ad42f249203146dabbf5990858075bb69983e67bf36a82208f, 0xb4c01d73b84b50bc92480c51b99085addccf7e6d526245e250580921e81846004114a6ac528000057a81ec7bb577ea42da85e49240628dcce01d6ee642165ded55a660f7e6ffad15cf995068244115225f070d127987815a, 0x1be003070da1b400179a63cbc36800605c0781d7fdfbc6842c78e59b3f90f0ae5a58985cd82dc5bc0386c800c678fe61d0b5589f610d5254030800002552aea8e28da1aa9d57c211800000108f086056815038f76aefd485, 0xb989eca75cd015752e980a0000085150751aaa68e0c2c669e2a2279c4f8ff028d90d7890eb5421bf57f45308c9188c7345f1d400304a4b1cc00001613c0b80f03affbf628a6163f51ca5495e51c4e36b4557dabeae835d42, 0xb66308eb2458be5bdbd08437ce9875000b5d31c610005741442f800b3c17c2d000004a3904e27256aa451633c7f41d46a78a3951293dc8b9572c610ea5e569ad4665b556aefd0077772163de8975e94d73ca60b543a49eb8, 0x52b8ff03e035ff816fde51ca18d085e5995d376ba5715052de35e54cab37b08e13d038eb0c647c90978a80d718f1b48983e62c1682fb88a386a875521bb016800002c0b47035d74ae395703e035ff7ef1a10b1b381acf9dc, 0x1e6002ce8f67663a8005a824e0a734df946f8fe3ddabbf521744df398617db54440600c0005973b417c005d59ba168000021458cf1f8c0a0e9e4054c2014000010a2c7f8cc602a925602a6ed74ae216a5bda660e028002a9, 0x59765d14a583bf10c2f800004aa405295984a0e6885a1458cf1fda6b516aad5df9cd399d83dfa00f21493dff46f8bd0e6645ce0a56890b58f11c7cade1ba0c313d60a9617d4f1a1c9d112a78972923a8798f0060002ceb95, 0x86000015a85e4924062064b927c7b8009ab30893bdf95189904d22b8e3a800002b576aad3307bf37fd6888f00eb9d468a59aa05447030a3c56821d02bf540e42b84b50bc92480c5ba49c493df0bf4890f1d688017c002ca, 0x6b23a8005a23fc3a8005a71fa17c00002b576aad3307bf37fd6888f00eb9d468a59aa05447030a3c5695d4c208740a81c7bbf5215c200cb5049c14ac71f2b7b322c55ba17c4e11e1523a8df0f79a206861a8e7dc1854fbc3, 0x86000015a85e49240628db576aad3307bf37fd688075cf7eb32b84a0540e42c7b02a23c52cc29aa2381851e2b410c2f8eaae653aba2064b80e00a8000056a179249018a36d35ab00eb9c93dfaccafb5470380c23a94fa53, 0x97c6803135a14a0015d6295775f74588f0000080a8a20be716bed7e4e99382f800005356610a202aa34472820618ce8f2ba97c10d4f85f00147a68cbea1a9c821a806d0a4ac74c250210c004bea3d435392806d1356c7281, 0x136d01752164357703cb53684862eb051622ca0560500014f4be4554795d6295775f4e965b13181f2ce11c7786063937290394693821d4000014be11f656ca69251b76c5169fbba2f682329acda2c5e800c0b67e8388f, 0x562d1529e51a3a94a293aeb9f2bbcd8540a2143588b28a7014603c0f96501110ca1a4ad82ffc238f30c148ca3a4c728d290631c9bb82050002d35a8b556aefcb07bf52163d927bfe0a014ad1926b1d7f828000c4014028]
private def sub_c_2_5 : List Nat := [0xca017146d6014aa7a5f08fa3d9f45ed6f050aa6c55569baa80140000049eeb028d53d2f847d1ecfb366b7828552f4e6eb5f0796315002800000ab029e51b6381e3ab93d3293a42197c96b5751e078002c7131cec9d01e000, 0xc0f80d7fe92ca04410165951a0a01e08fa3d41d4ad6f5519f4a80d709b2fea4e8dd1720ea6a9c05000001644c2d3b08585cc0b67c35e9409a0025f4d15255bd543f407800001595b296c31d644c2d3b085998c79a4f28e3d, 0x6f1a54eb05600000b1d644c2d3b085998c7b86308b08c0f80d7f85c1b280b2ce06b3ea341e08fa3d41c26a959b95bdd5aa8cfa5406bcbfa9ba3745cebafa7943635d6f061ce6c4a07800001595b296c31e693ca386308b08, 0xc0f9642e5b05ff8470b63ac798632263dc8f3b3288e521666014297079a30529481a4a7a5f08f09b9f66c856d162f4639377040a0000d940581acfdf4afa7943635d6f061ce5c4a17a000010d9c0d67ebf57ca101b0f2a73, 0xb83672ce06b3ea344786c6f07a0f2adcbe985f45e5aaf8134528000056a1795aebaaeac514dc0397d345d7b11e8374c0410780031fd000500a000594b2a0a2d45abbf52163d927052b1d80c930d40a000002b2965546e03, 0x4716d35ab00eb9efd63fa012163dc93020acafa57cc9c0400000202a9d2d42f249203146e659b80a1434d85528192e0380780000128d0516baeabab1440f26e59fc0c3642e1d6c4829668aa90cedd81400000581f01aff, 0xb976d920db87d62f53122f0391c90682497c3aa76ce45663dc844f0c7d9f03984353fa38080006206f47b800bbd74ade5e152ea16f98ea1d4002868ea1d4002838eabc0a5e8450e5603a800515bc63a8005f4af8acc5e800, 0x67aa366c4f49e12fad721e0391c8121081553931f67cd5410d4fe8e00c0019edae184010035b4b6a01000006b6c018000020be056d42f249203146df938a9d01e2889b0042d75d5b8976d180ec43d721425b4b9363ec95b5, 0x4e8a08755b61ef8fe7b0f843c072394dc1541cd5ccc1a0e1d003000d2b515428f8001710765b5b683dc005a6b5601d73dfab150b315e2cc5ad1c750000056a8065a85e4926fc85fb1f649598100895ed31007b56b7517892, 0xc5e0725ac7140c084dd044d3012abdb7dbfa018005a824e0a403dab5bb9a6fcdaaccb2d01b231d32eecdf37d0880000133db1e0402f815b50bc92480c51b69ad58075ceb76fd5f9b5564b3c67bd20acc2257b4c48bc49006, 0x56aefd66421799efcdaacca87a394404105a0ac41135a3e8005a6b5601d73dfac578b316b47154000015f90088799e8100bf6a179249018a36d5dfacc8b16d330724e0a563daabfeb447cade02201d6e8065113701e623, 0xd217eb3de78b557e6d42625ba8bc4900467aa08752aab6c1e07bd8e9ec9f15cd075388a83c0000057e50f4400f05a2395a824e0a563dabb5569983dff5a23e56f0e5bf59916290bccf9945558d1f42ed043c97486b43c000, 0xbe8818109ba089a602557b6fb7f4220000040402f815b50bc92480c51a49c14e69bf28dc03dab5bb7ead558f67a0110f006be89891781c1251ca204dc41aa22c9678cf61e27a4ed392dc22482b00c0000158fb4d6ac03ae7, 0x487583c0bb0e1216498fa7c0110002cc2aa3e8005d5b5049c14e69bf28ded5dfac673800c5b15528ae298bb00165cea07800000afca1e5e56aefd66458b69983da824e0a563daabfeb447cade02201d6ee23c5e0725ac71, 0x16e6ac1e000621ab4380001856b801db300600001695b5ca36fa52d5755ee748144e95140a0000040180805fb50bc92480c51b69ad58075ceb7493dfabf36a90f2849b80f0225d595d7d71fdd84c48bcc70928e5102eea0d, 0x720180000208800f4a8100bf6a17924951b6aefd66421799f34df9c478bc1e52d4626ae21cb42dc0e61803900000afc8440078bed4623d2a0180805f5e492546e6700f6ad6edfacc842cbba2f56510e5a03c2dc0e438430, 0xb576aad3307bf37fd688f95bc39403ae7bf599713861cc6a494fbafabf47068aba776f2c08000d2ba0ea21b5018002d40150be0402201400c988030000040182f8150201100a2b29b97e517da85e492406007b56b76d5092, 0x85163f67a069426bea1735a4c8140000080308e01828b1fe338f76aefd485b4c01d73daa60f7e6ffad1271354184c2b5049c14ac71f2b7872e65020a3af3d739ba53b5f206aeb2f86b2ba776f3808000b5049c14ac7, 0xd6aed55a660f7e6ffad100eb9efd5a84c42d0514c29aa23b1f830c664e242c7b0180414101451c1840aa927774701c800b5049c14ac7b576aad3307bf37fd688f95bc39403ae7bf5995f706153cdcc68a927974715d015, 0x24e0a563dabb5569983df9bfeb447cade9853540a0101bb4168e292020000015f900c2380621eb509145163fc671eed5dfa90b69803ae7b54c1effad1271354184c2072a080a28ec478bc30cb45242728e01577605000002, 0xab2a402f8009b13455a04400163ed35ab00eb9efd4bea179a15b2acb2563ac6e7bcf1a405503c00000b41da6b5601d73dfa60e072eacddc7f40084aa990b1ee49d7329d5d40a2a2a1605400290525586b068a028000035a8, 0x2b3715903c67a0e4848b0b883dedb58008817c3c2bdb02af8495920be000490aaa0eadd5c57e57224800289514a2ea38aa000a6d4e29dac224800268520aa2865590e61c14f878000a093ba720e0002d52ba7770260a268, 0x43d6a122a2f07249c14ac7b576aad3307bfeb447cade1cb9957905f55883d5e0e0a382a951576aef8696929f75e94e7a3cd9637104b85f0016a09382958f6aed55a660f7e6ffad11f2b7872e6553cdcc68bcd15400003010, 0xb16ad95fc9ea396045dd800f0a6158d0c3f24b82f800b155fec5abf93d60557a7f0e7301488bb00163ed35ab00eb9efd63fa013d242c7b9261aac9a98154a685b800b577eab0561cc62a80000200c0400acdc5640f2fce83, 0x5bc39732e8c99a38d5f0fa504317543c01f4002d62121f4002d4127052b1ed5daab4cc1efcdff5a23e56f0e5ccaa79b98d15313ed410c5d50ee45d800004cf40201c0f00000800602b3715933d07817c5b8f78f96dac557f, 0x564ad94d5b6b142ec24ce7aed5de162a1176002c55a6b5601d73dfa99b582b0a0e8598aa2c6321760002f81007201ad5665b50bc83c2b21763e94929f75e94e8e2ba7772981c800b5049c14ac7b576aad3307bf37fd688f9, 0xb259ef3c690176a08755b61ef3d87d2b9d4741c5d800004a1145cf61f4002d35ab00eb9dc25030d54085d800b4d6ac03ae7bf52163d86a0d40002f81000c0e66e0bb564ad94d2bf67b4707bcf650539e66a90072000034dc, 0x1fa000015a824e0a563dabb5569983df9bfeb447cade504317540eaa38aa40c4d39b40715be95a89656ca2851f6002d4127052b1ed5daab4cc1efcdff5a23e56f0e5ccaae9dd8dd77c3a8005a6b5601d73dfa56563d9e804, 0xbf37fd688f95bc0402f839a0a3ed410c5d503a808000a179a15626d1f60000105f02001ad33070722ee6e0fba0540c7a0941800313c01cbab3780a527ae32dc1c8009803f4600c000000a69cda56eae946a055174cecac06, 0x1d4fab3e4d87faad875000ce538e722a91d4002d4127052b1ed5daab4cc1efcdff5a23e56f0c5d503a82f80002102efa006af74701c873552aa33e576c980e4004dcd16aa669cda56e0e400006b5049c14ac7b576aad3307, 0x98141d3b8fe0016a87a4cd15adcc7500002102c030395743aa600fb1e80e40003902102efb0ea0be3f875000b556a1792ba776996604d3828a7948cd8088adb460fe00004205806a17417342ba5593ae604d3bb617d2d421, 0x5233709710420640c000395756a9ddda824e0a563dabb4cc1efcdff5a23e56f0dd5e404205a65bed0507528200c032fa8fe15adcc551031ee4126e68c08843086800726aa486000004a115b5b6afe4100050ca0cab081800, 0x8169949382958f6aed55a660f7e6ffad11f2b786ebbb5740e6fb4141d4a0886a9e207360222b6d183a800010bea0e55d5aa7776a09382958f6aed3307bf37fd688f95bc3757940b4cb7da0a0ea5044354f0aa1ee0180610c, 0xbfba90fd2829d23dc752847f337311e2f40d1c40db773692d548560ac380008000b1f6d959d8a7f6aac750000040181c80c02102ed55a85e4ae9dda651d542f340fb50440e6c10c9b8a101e03c000ad9fe903000bcad4010, 0x2071735cdc5524b918a065e49709382946e01ed5addbf56aafa5f5af98befec7189c6d01c800004019795abbf599162da660f6a09382958f6aafcdff5a23e56f01100eb9d6e810be97d6fb0390189150f03ca0b5ee8e5fe, 0x58b69983da824e0a563daabf37fd688f95bc04472e69ccb3735f25c55281897231073a0e9580301831754262c5eef25d0d607200001006a3937154d05d7c0433583902a07141018072000015f943d6a122e6900d47282ebe, 0xb159081c800d1ca7c868001fc1c0e1ab992c40c004c29aaa483e000072040035a6b5601d73dfab5da541e544a560131fe9ed3a9cd594f3afa1f01e0006200f01e000a89504eb83c00000808006a0b473359c55e56aefd664, 0xb5569983df9bfeb4403ae7bf44b95467c29f5d9345b1b729f341a84b1f64b3de78d20d185b8000047173592e1fca441e000004040e2806b577ea82d1ccd60e41e284b1ecf43e103be6a794fa9121b58039c8016e3dedb3fb, 0xba0a2d423cf8802da7a8c81a05c041bad0c20016c8d01a00016c8c8190002d11f821e0028a52351e430002f2b500e532abb41a0400310c9b8ad81e66816f40a81cd297e9205b8000040180803ca17370e2da824e0a563dab, 0xa162dd795a80729955da0d0207149382958f6aed55a660f7e6ffad11f2b7872dfacc842c03ae75bb99f34e6570940a81cd297e9b642c7bcfba855e20f1c018510199a8945e93a4521853aeed71bb73a91781c8e5370879b4, 0xbe95f2f268b1900000106100d9a2858b7072aec082b69b0a093e0c8d629a03c2b25093aed707800163ec907817a1e00000200d42c308b7072ada6c27c504040e2abb1fd9a2aca4c53b63ec94f617b7127e8c800000803668, 0x729955d81038a01b34df9cd0184970fe0f137115a9519156487a930c2001795abbf599162da660f6a09382958f6aafcdff5a23e56f0111a08be5d623ae95c5f510f0017d2be6571a00003c4dc0c201a858b70209f00acd8, 0xc49c14ac7b576aad3307bf37fd68dfa25c3faf994753ca7d4a560ae949f154580dfa5404cdc56ca126c56db1e2ec5e80900000afca1eb50916d35ab00eb9efd66945788c0e4b4be95f004dfdd48d08048000042dd795a8, 0xbf17bc048000040e4081c500d69ad58075ceb76fd669bf36aad42f241aaed328b70c2025c2502a063d2694bf90b1ee60507d42dcc06220a4e2b52294ebbb76e7522f1071ca201b400c0000106116ebcad40394caaec081c5, 0xbf59957957dafd7fafeea407b93804e33a0226862a424c20400e54e4a0ebe450090016b2e701c000a794fd4e020000015a6b5601d73dfa020018514c29ab5f6bf63fbfd7f75203d0138cd47018038aa403000bf0b880e000, 0xf01e0006669301e00000200ceaf1fdf353da26b006f000bcad400648426941e6553eebd29c8a0c2000010065069d9d5e3fa174155627e0bf08680839000008033abc7f6a09382958f6aed55a660f7e6ffad11f2b7803ae7, 0xb5569983df9bfeb447cade1cb994fcd61ac1a9947d761ace49de0bb0000081c8615e56a003242134a0d3b3abc7f69ad58075cf7ea42c7b9261be602baa381e056849aef5d8a70b7001586b00f215a00332da85e497154a06, 0x262af55058ab169ec5b80000569ad58075ce019d5e3f9271eefd485aef5d8a705f000008033abb5049c14ac7b576aad3307bf37fd688f95bcbc93b2831349081c86116f4046285fa381e05da9e0380e4005a824e0a563dab, 0x21f2ec5b8005948d487800005656c9a88509a0c640000040241c8b753d2f95d0067574013ce7da3c17c180bd000008033ab0734005ba79a0f435402af5036385b800004019d5839a018fe602ba9a27a42faa918006286aaf, 0x98134d4fa9598617d544d80883203558fb28a585e80000569ad58075ce019d5e3f0120e6804935e57eb322c560f6a09382958f6aafcdff5a23e56f011cd22dd4f4be5742f669eb10beaa51585a9b0113118c80d563eca21f, 0x7560241c8b71554031faf2b577eb322c5b4cc1ed4127052b1ed55f9bfeb447cade0239a45eaba97d3454fa5352470c2fa255503f686aaf262af51a4b943762ac5a7b17a000010067560241c8b715569ad58075cf8fe80493, 0xa179a156421012000010067578fed35ab00eb9c04839a0124c5b8aa17a9e487abaa0f4794f83098617d544d80883203558fb28a58038000040185ea797560241c8b71554025f4d153ea4a868430bea051de7c21e00001006, 0xd4000010064f201c04cbe4e4a7c1e8000057e4038067574000483045f6a1316695e48355d841a0fa0d4fa2748a87a61cb14a00240000200ceaf1fdf4af80f418000004019d5d0000f8fed55a85e42514fcbe574eed32841, 0xcc8b1732bb90f02a4350000040c0033aba0001ed42f241aaed328419d7ac40a85f07a0000100675740003e3fb50bc93c83d1541a906abb4ca10683e7d0de17e85e6802b084182ac0600000103d00c9e5d5d0000f2f93906f, 0x5507a65c0941fa04400002060019d5d0000f6a09382958f6aed55a660f7e6ffad11f2b7b32af21540f65f4d19d27a437b731a217d54a060d40552e1f351a9241c0150016a09382958f6aed55a660f7e6ffad11f2b7872dfa, 0xceaf34df9b50bc8180150228355da65012106604eb441a0d4fa2745e91661cb14a00240000202a0c0033aba0001f1faf2b577eb322c5b4cc1ed4127052b1ed55f9bfeb447cade0232fa68ce953e94d4926245e70c2fa25, 0xceaf1f8070129d94189a4840e408d1ca0a1e33586118a0540e0ad176018000020136a09382958f6aed55a660f7e6ffad11f2b781c8064ec01c08d05a399ac62861506269792420f01bd4f0bb02a0004fabb02200001007, 0xf4858410000e31a03d00001b2c83900001c0e03000d7ec1c0000380a57f83000001b0382900001b0181c00001b0301500001acf8110000186c80900001b02807000009795a6b516aad5df960e49eff8295a2b1c7cade, 0xde3972d2dec7a650d53560de0030286b57580f03affbf78d085d9f5886c16f0dd2481bc004c29b81cc3500000c01cfcea6c355da71866bbb76e80d00b8a17c308000221041c8060380a49db08cb4b10d82de1ac3159605f, 0xa600610f1402688a25761e0000020c33003c09a57747146a76a1b6427423bc355d83c000a9c2995d51c134000010060c3a9b0d4e3bbb76e8086a4ed47037abba9c1e0006050aea0b01e075ff7ef1a10bcb367d5d06b, 0x401a6007813eaec54aa9a38a353b50db2140eaca7455e2cc548000040a4034c05761e04fd60ac336b53073c35a315b9c597e9d0b150db21496aca6b4cd4cd66d7a24e2a400002a0176dd58a2002aeeeecd1c34aa75309f, 0x99c0055ddddbbd346780a95539f26e28f619456f00010001ce034fc15200001503a02eac4f80000e018014c00f027c548a2a9c2984d501b8a19d5485f9b5a980c0fd56f86a86e8cad4abd5fe7eab36495eaa05094dc3c000, 0x17b5873f2da16e0002080600e2f75d5b217a0030214317a000010d9c0d67ed75d575675a6e2a90cf891bb0bb00000946a8aa662dc000061e22a8000021456b8e1cc0572a124b078000104030029801e04f9afa0176dd58a2, 0x55336833dd5c49300512bb0022decaab738b9acb10bb0b814e99b6d1fe1dcb31e217a2b70d4e316e0000480600401c088151540e5d58789b8aa66d067bab892600a25760045bd0db202ec4e85c38b9ae998531fedb43b966, 0x1613eec865a4cc2f40000200c006605db7562895d87816f3468e28da1b6404e9c54e940abc4d2bbb59406bbd16e000013ab0f1370514c05533685bc06b2aadce2962a1b641358b70000240100600e0440a8aa072eac3c4dc, 0x5bc03887800cb2b372d1275a03e4000070520e4034c0c527a4f050daf73683163f56f5fab3590212ef533525cb5a70155331a2000208060022df1f8ad9806bc5ed1c0939ae6cab717a0000380200c0e414d0d0c49d85302a, 0x4794e303e035ff816fde51ca14795d4be086a788d921000a7c8b9182360030123a23000304a5222e0006ce24cb23e566e5ab6053487d8fb28454f6bf222c0016616122a00302e03c0ebfefde342163c72cd9f58985cd82dc, 0x59abeb02e03c0ebfefde3421646f2863fb5d711d59201223d0ca8c1000c0d86b0a2f166efbd9f590bfd842fe584306cc2dc588b59822705c86c16f0916047589417f16d2b50f0910003da14928001825219260019672d617, 0x3ad8141d603c0ebfefde59d379444ae3f9db40aeaa15c178341611b63e06c7696e67e2540061491246c00002c2649966afa1b2a7c8bdf3ac03074569bc7f6bae23ab42a7589012816c3040000222ea7ecfe59c2796962126, 0x360b7946a79d053714228bb1f6c2c9d920e238d9c12800000946e834f381d66940c3c7a668d9fcb396962605c06bfefde342178fe76d02bab7107627732b6d286518b6aa893fd3d678aaedb5557f383c488ec0000086ce83, 0x5503583312802942e04aa28423b000002c0b80f03affbf78d085d9fcb384f2d2c4360b78932cd254bea5f4d13d2aa06b06618210d46e1e2809e13c8951d84a149561ac1a284a80000581701e075ff7ef1a10bb3f9672d2c4, 0x5c165ea37f13222d9c04600181f01affc0ab951e06708c4a43346daec07c0f800c084a49480059d7dc1a8670675d8948005e60cc19800cb396b0ba3c12a3b0940000049e546e05c0781d7fdfbc6842ecfe59cb4b10d82de, 0x3e5359fe3421767d621b05bcb94878f9c0c119f427705d365ea059512265bfb3811822ec904600000b03e035ff8172ce5ac2eb9487acd29b4e07cdfbca39406ce24c0d67c8b5b0b1e1100faa9242a34a06833acfa19fa89, 0x181f01affcb396b0badc21eb347c8d9552784234d39b4ae95bcbe028060a6916b2b64c8a9ed7e4050002a959a49c9092808d5cebac6b08c000010d955248546e833ad81f01affcb396b0badc3c2b34a0605bf79469c650, 0xc7b8eb0b68161181f01affc0b7ef1a10b1b381acfcd10b4ae8359aac4988c2328d09a171ccb5d48a758bf37887e210df099306e999382111600001648c26c2341a453ad17c230000040526c0441916c2c7d94508a2341814, 0xc0b80f03affbf78d085d9f50caf8389ae24ad9d5d1591bc691c3cde26e484002bac0b80f03affbf79472865907585c72c88cb437863b05c22f10aca0a70e230890bc1431bc50800bdab28508a1001851df88c0000080a647, 0xc46d71bb18324b364e58b287844859000004a368f2b750d36a7a0a124a0000108b552a368f2ba97ca482e0670298f70c63ac2c3670359f3acddb125d567a0614204353da305092124200001659cb584472d009be31d46d1e, 0x242002cf0540a80030a4a220c000016061b275acfb760374795d1102f8ba84b525a5eec4111be68a3b88341c0440000108b0ceaa40a647c7b8eb0b308c0f80d7fe05bf79471a10b1b381acfa8d0b8486d7399a44661fa624, 0x22080b0359fa3cdd95d1591bc06e5f0225251344c984444484df3e91d107081022000ae893e050466f993b1d8c233724c071d64648140e2040008c91ac4e46400002037a0d228e51e39670359f20cf11b1e490ef309b6854, 0x1801009031368008b7c7e2b6606293c15ec5e9e91a35beca82822c08b41b08c27922bf1d648a4085e8003ca98a309020000086ce24165a0ceb0146109144586755386072e1607792323e3dc75a0709e11ca181f01aff, 0xaf04680003800d47024b855539f139d76a5f9572a1b32420000383800c10686862c7f344f4aa9cf95d902655ca97671d63d340459c2d2fd384680000200c1040885c330d688b00017b9aa868d1130f4c5e800981435580d1, 0x35f348a80d771c4680000700c104010090022df1f8ad0c5302868d109cf4c8d2bb5755f72db08c758f4d011670a3fd398f2d2b568eb24525013800648c26c210d9ea8c84a00004100d434008b7c7e2b66011a35e48453094, 0x820180100917a0045be3f15b947284c009ca348d51c092aa73e5764b39572a66bacf766439af61184f245f4d06398eb10223400001006052a355daba11f5f54c65bc238609f0ca234a4154d67234000208060520c072cd8, 0x17a4686a9290542f400041072018150e5cb4b7b1e9a022c0a80050d9818a699d1c1ff9f0792a6a9f56ac81290000e00100900d8a6bda8da6747024a735539f34ad76cab950eb5d961184f0c6481cc394810d5afc35400038, 0xa96474a10f296a3ccbe0ac85e2f40000217a1394580509c0000300717a0045be3f15a18a8682a09c1cc6a8d1130f4c270009818a699d4f1fe3c86a80000c01c008b7c7e2b43102a09c4a42700000c01c008b7c7e2b4314c0, 0x2b2680728de1b02f4d9d33af69cc6590272080ea78e823a3b87940f8daed28501b7702419142e1582f40009034e240000020520240303d1673030c0dec2256584127c919130961315aae824d76732758e1df4a5e40939a03, 0xa7cc2308e181fe49cac8de1b080c79942002002868ad98035468921130300000070700a4208390120c0010060022df1f84e73275a600b35742b431651ca070d468c01fb47024d76cf99572a5d961184709e3ac31920938e6, 0x56c2b7460ad0001ed4c0ad000ad1435060f60000154e14c1126c68c51013800007012008088150700181483998070c008b7c7e2b43104e166e655d1d617b4344a2af842af46005c14cdd0f48b20f75dabbbbdcab951535d9, 0x1ee2dd42288b6d5fc5e80000e0181c8410220047a05753da327c90dadaa643884f611969621b05bc31471b2e16e0000381c00c0a4208575321c40904f000c240901200167ed192709ebad760123286b9ac01200013a68cd8, 0xcb381acfcd150403546a3cb640eb0b9b032991a4465a1aec17089501aa3c8119be6f03540048183033479000cb396b088e5c0f80d7f9591bce606a8009a3360222b6d1830000002002a79488ad4ec3d032df35295d31fdae, 0xca3942f9a945235d027d6dd46436c7d834f762c7a82683320c8d0260016596518a234000208150220c324647c7b845ac0f52e6dc5f89ce296fcc7a80000c8088b00000c4407f80000581f01affc0b7ef1a10ba3817088202, 0x81c006508acb4ad45be84c088e0dc172106a800070018048020037cd4f560d1584f28e505221394a5741809d87a2740de195ccd0c3ac356bbe2404da32b728421b63c13000070018208071fe45b1d1940af8f740b08, 0x1a646a1f97c12c85c2e99b346ea1d70c40ba0016c8c41880001e80659a2e61585d224c89fb0eb0ba0001e8063060cc5c91a00001ac7a9ebe7a5461511a8b1aada57a5416d427d85b6f5a6e1dba1eb6f6df8f500170ae08f5, 0x59b968a912058985c87b3f360b956e3e806a1916f2a57a83104b0876681740060410e21c00002c0d67c2e28d6f2310000720c81900003800e024010060820e4eb2944ed3a3120570b983093afa48a97966a3cb658601d994, 0x53d58306608522a52ba04e15a9d87a2740ca15c59d0c0de1d05e8269b73a35190db1e357460f50ba1c427b08cb4b10d82de18a38d970260000241c8290041041800700c070089d65295d13b4e8c489d02e583ad2175840f9, 0x7e81998465a58985cd82dc5bc7646486410000302e03c0ebfefde3421767f2ce16cb4b10d82de5b9819bb332100190000069b534c00a9ebe629839a47d189d15b8b30ba002c959357c1380003800401c0303908204400df3, 0x37cc134da538a642ecfa9b00602e29eac1820e2d4e1001cc5de3fd15a071d618c7b91ccc0d310e19c56b5cd086705e8000120180a811c4819dbb0ad00001abbd7677a21c000020b8a3703e035ff816fde342163672cd9f, 0x53813a69a9eac0184353abc7fa2843b08c279202e9d6508917462b7a9d9ad5da712053a430800d2b5113985d0000080300153d7cc134d39b4a654e04e0bb3627d0bd56fa31425aec7ee645908010e0980000207201808841, 0x29a4830bb2c5ca264173d417a000148110380180c4dac238f4b1b541883b462000c08d406200000402403560d1417584613c907594224515ba300dab7a9caef2490220d7d2bde0b17a0000101c00e0a42080601336800df3, 0xcf8927e68c3a67355badc15a7141d6175d4167230e489a1d995899188000048151540e40101100c0c0038260c219c0c6249b4006f9a9c09d34d4f0bdc7f38ed73abc34759420f4d642b7461c50b214db68772cc31166e5a, 0x5762685e80000e0181c0020124580a84102336800df35381394c8189a60994f5600c3890338bd13f36e7d61a0af495b68c45081cea24c2cbe444e6a3cb65134d8194308d505e8000120c00100700c4580acdbc354944f857, 0x9403d4000090040e00351c13549eba560c198205154e0de27c25e50ca3a282ed3161184f241d648a356b460dc171e47200001201b1225e8be354002bb134268005f3528a454ca9cada31000026002a7a69cda5322f68e4d8, 0xa381b1424dc756162759e56f0dbc0d9d35b80ec1d6172552232d30f60b84522a622a0080909298e127175531c164205c020001825271290000c0038065b80eb0bc8860a4ab2345f1ea6e89080000e018100451ea08000614, 0xc01c0100902a0468e06c528080eb5ae0bb4b6745c53ca735b78200000e0030070124580a84102347036294a4f83304020b5da542ed2d09797c88dc53cb6ca279b0328335ab0200000540880906001c1c80205207003577, 0x7a018eb5f3528a46ba6249b64342bd7acbe4452284f4bd6ca1fd6932860c198b9172000048023acc2309e4848a3548400000e02403041023890365aed2a1769684baf597ee29e54c49791e5b23606508d35688661c5c000, 0xac16bb4ae83c7e12ebd0e409eadb460b90000081c8060700045e8c452209af9a94a4f5d28e29eac1833044d8ada436c7cf8ad226872020170a1346108cb4c3b4561713f3505ca3ca6226f05e0d8e82e0000070120e001041, 0x6000948be7be6a5293a9eac049ebd51c1354c48d0a21c98fc8d0000120194f2b63d1a31f32b41e0428ab8d422f7d88d000c2e8f18c90f53c45ef9d608cd820b5c1222e002d110a2140005c00117aa44135f352949e8e29e, 0xbeb0dcd52454a0d84424e72fe66a3043e91f17cbe3b01624b000002a0740b03e035ff816fde3421767f2ce5a5886c16f0dd0d6aeb0badc1b219cf0b3724228a614de51ca4b13d5ed144ac000d9c0d67d5d9e80d8df890800, 0x59a49e8f4d34f04ac9652714530a35dddac89446d62799fa289580000436546a8350540d3c5443ad40b2806c57781701e075ff7ef1a10bcb381acf8fb1e9509f74cd3b818ee037a1cb968639e83807956f308c27a071ee47, 0x26a24416000c1c9349a800be967f2ce13cb4b1093605c0781d7fdfbc6842f286511b5036be1955693ec9a0000de4ac052951e93087d92b000aa55d4c0a0e0289600a00000837d03c0f80d7fe05bf740b28abacb396b0ba3c, 0x3ac48048bd42688561e091001808d91340018520a8910000082d0d99b0ada6e624c26b34a686cc0f80d7fe052540e96e1e8b3f9672d2c424cbeafde34216d14781572157d2fb4371a84d31fd029c332ad7195240d4e1502c, 0x281a0e85e683acff5f31c52ae9defa57ca046cc160000b43666c2b69b989309acd29b8149503ac0781d7fdfb0580841a891ca19463f02c00000b02e03c0ebfefde3421767f2ce5a5886c0932cd1b23c71fd029c36b8ca845, 0x5b88f0878f9a3d34c971214f0fa03382ca4f38570e1a058000012bbc260b154246a3c71476277a040b000002c0f80d7fe052540e96e0d93d0aeecfe59c27969622cdbf78d085cd80b4ada6e14dc480b0d298324347810a8d, 0x89824400002c0f80d7fe05bf78d085d9fcb3969621b05bc37435aba0298fc5164a058aa66c04456da3170d0bcd0ff416000004b340a63fbaa5346ce24c9428a81607c06bff02dfbc6842ecfe59cb4b10d82de1ba1ad5d617, 0xdc3819c8910000096692bd060b09002c00000b03e035ff816fde3421767f2ce5a5886c16f0dd0d6aeb0badc1b20b2805d514592b124ce122aa433921058002805dbc0f80d7fe05bf78d085d9f5886c16f6729cb86947ae1, 0x1beaeee0091000008e2e07c06bff02dfbc6842ecfe59cb4b10d82dec2eb71668d9984aecf42b67cc3c085157be97dabe0d4d1638d5f07112245d4c4c0a0f2fd3b89100181f01affc0b7ef1a10bb3eb10d82dea179a32babc, 0x17a2e05c8dd523472f9a94c7fa3c510df0000241c82900401af9a945235d31251c53d580eb10859b968a91202353974563f7560b0488dd00000966e83240364eb659cb585d1e60755254a6c05ac482454ae4ad79400e1cc3, 0x1be08272e8ac758f7238e09eca13464dc5681c4d754e97eaec364eb3cade02a3586de59c10000004eac514dc56c38000002002a785ea9104d4704d0b8172374625f3529580722b69b95c1d590d9ed5b01002000000800826, 0x5761b15b4ebd19370f2ab438a1872d68ac2f396e2adc6de74c5c0000040a41c83051b8470c15027c3946b8cb71c18400002040a3400a910c20980000700c0240101502210400a9eac17cc130bd522a528e0c41702e4eb0dd, 0x2743a1cd08d172fc5d816e11a0016c8dc1720016c88d11a00001006040a3400a9ebe6a64704da522a52938b8a9cad3460fad2ba0c2586f1700000103900c01c1801502202400df35333694a57752208146d271c18fd4f560]
private def sub_c_2_6 : List Nat := [0xa4f5deb690d9f0234e2d4e97e18436057cb5a2b0bce85b87a0e9b6f11a000030020521041c830002a7a6c09a9a6312f9a94ada4367c58fae808146d27ac01bc4f8f4d14175d5e11c7586323e481f4540d50e51ae32f4638e, 0xc10b372d30ed1449ca914058985e6a57a3608f16e6955bc7a0eb1247cc2d44f10a8e826800020002a7a698fd5775384680000408146826a382341300000401c1c8060600240a8111700814680153d582f9cd813534d4a0c4, 0xa4e13d8409ac7e2ddd584f0000240380200c1040a81151b470362bbbe6a52ba624a4e3126c56d0ae4367c09a61184f1d63dc8f920840e6328356d73563973acb836f13c000148110820c00480200e0181c0390d8aed4a60c, 0x9e2683789f1e8eaf1fe8a0ba4201300000c00a7288b1818fc5109a00001801001be608146d1c11aa52ba02653d58027e839ca42345091c7eeac2780001200800a9ea9c08146d1cac0098469c597e2795b68cbe6a52ba624, 0xa001704065bca336443e3ac7b91c33e2415a661ae1cb307120130000053085340a4c336413000004018e2cbea0a9d0404d20400000100104009948cda1fa235459c53c0004000060040981028d002a7ab05f3a382354a574, 0x40ae95b8fd97d4142e0a64ec1cc354fbb2965456a741f07581000000536a6980138a0815de29a9c0994da8955a3444c0200000081c0060121040881522d36a698010418a60304e57628b1fd7da9c7140c08f508a2c13683, 0x536a52a64ce17a3115952d17a00001284188002c7d9313c2d559cef16e2e23e8bd0000e3288b800001b280b70000e3498b500001b4909e00001b2a89a0000e32a08d0000094684f0000093b0260000180480200334e6d018, 0x5589a06f80000c1bc6e00000c01c358bd00008154aa8aed9f000cbea0a298134e79b89d05e8a3188cf67b0f7b6d62a162a11460034a804a8aacafa57b14628c000205520065f50504d3705304fcf8aa2bb08d1347e55ccc0, 0xc7eae87c25ad06e648504d21a0000304d09a000035d92140034a8e31b809825d441f0000049e51d80015d0e4b5c01275ab21c80015b2ba980312f38df1c73da7a29b1b936472000004eac71800188ada738dc9e83dc82409, 0x49149e00000c6cc9d800a179a13f4c2270000010a226c0033e2ba980a52af0bd552aa2bb08d1343926e0e39d63b08691726b42f342ac4d03900004f2344849a800022055bc1210000180105c234000010093ac45c000e3, 0x2144ee8a308c238eb0c53124e4f09e93f1a43e865d6f284a6c744f62743b9d83ad33632c000b4172e6c8e8ee8603b80000623a47400006284508000e5c0f80d7f9481a4e2ca100007232c658000723609f8000826a89e800, 0xc7f3ac8691719613c8d0a626a968b80ee2142dc5c13bc7b4c49d0f232232c000ff22c3c879000022d749d000154018df8ee0000041067c552aa2bb09a11a28d5d4c03f23926110d26d3af1fa94a9f42e8baac4d04e12d69c, 0xaea0b01e075ff7ef1a10bc238eb0c63d29065069050690386a653155650c000e5a774eb0c95f1c2e58708009a7ad55d54c21a0000306c1dc000011c51c800051820cf8aa55457611a268fc8015742f6602941c84da6154f, 0x574ac2a610d000a085990d286a4ca590d0014934a949aeea855353b296000012a9c0b80f03affbf78d0858f1cb367d66e5a24e480a92c4c2eb40d82dc5bc03b0a9d67d051f125d5ae98ff2a5d9292002d11bc28e00059e05, 0x1e39670359fac24368bd0ba0a9f0379c5271637574c09a65e4a1d31afb3bd9806c4f649e60cce61196962617360b716f00e249854429d36de4340058d4d195d54d66a46a84a18000055854127651a9d0534ce1664366050d, 0xa169f14155ecd0aec3658d98134d4aa6852753555df4286c2321a5548a9892214300181701e075ff7ef1a10b1e3966cfacdcb449ca295758985d681b05b8b7807124c2a214ee3ec286000016050aea0b01e075ff7ef1a10b, 0x4e82cc37d4c1a252e6e64a51ca566f86f00000946e95508a214ed8fb2525959d312960000110d50557b4ae05c0781d7fdfba174153e06f28628abf57d3ed95d55c099ab62a91a8eb7d37eba308cab9532914300000a8286f, 0xb6053eb83bd2a200302e03c0ebfefddb0ae19572a5d929e00001308c2790f2425548a758ee45d29c00357d315574ef0c94300000946eafa3d41e98a955574ed402a62979f2bbe8b9b0a4c3d90d00000aaf28221a50d3b28d, 0x9ae3e8aa9589df8653d951000009d58a29b97b8ac00000581701e075ff7ed55e0bc1b864a9e3f75628a6e5ee2aa00302e03c0ebfefd91040594328c812a600001659cb585d1e605c0781d7fdfb9b8eaf1fa7bca236a8d80b, 0x5009e29dd0da3c9ed4ae3f2b050c004be99757886d17a1650ca8a7821a000a8e4a51d3766faa92a2000014be21b42ca1951980ae95deae560d2e6b8a2afb59e6d584550ace91d704085440000297c43685943d2a538a8a8b, 0x28730269a952a38fe75a7bb145569da8da1653966e5a28a48162617360b716f00ec2a758ee15aafcab0989ec2b8f8886800598570ae0002ae795f095a000a9abbd6854a424aa800004a55d58a22b13715b2a69b19f0a8800, 0x3ac91703e035feaa52f4d89bb8922fa8d5114c470e8b50c50c004d3c0b80f03affbf78ff28e95cb396b0ba3c1b54c68d80bafa3ead814fb2aaa55a4d8016000014be99757b4ae05c0781d7fdfbc6842c78e59b3e43684629, 0xc0b67d84611c3190c939481a4758f2943a76385bc6190b742c2d800004a359850b166ab0a180000534e6010dac3ac665e3f4f72fb03d4f016c2308e13c3190f24127290348a1d77acea9a9da8d66142e9d2ac01600001695, 0x9978fd3d90dac32fb4ae05c0781d7fdfbc6842c78e59c0d67e604eb0161b08485b59b9689015758985cd82e55b8b78076153ac795a00afa16ab0e282e0a6f55b789c0eacb4058000ee1d68007500000836695c0f80d7fe06, 0x922e05c0781d7fdfbc1b82d5863421767c0703f036165b4997352e8c07000c0b80f03affbf78d0859106343c0263242f864ccb8868327dc1f8001e381acf84801d1b9b483f2e6dc5c01cf01c0003906801c0000106f, 0xabda5702e03c0ebfefde3f4f794328d8a016ae95de29560716becc2c17abf2da8d1f4c2308e81c2d8eb0c63dc8745e85e8b27c488651d669721a4b58401c6a0260530dad045f81b74602c00596b2e5c829800b2cb28c484c, 0x552aa065d6757645c05df4beb5f2758e31ef370750c401c0001067c146aa5540cbaceaee602941dd34abb0011d84d685e68a2e9a2ad27c54362805dd51c63de6e5b656402c0000bd3802c0000601602c000020de4365f4cb, 0x1688db00e00008154e7c5515d8518cb1c959d5d8ee980a50075aed2a0131fceb5643b005cdc0981642c05bd07a728450e0d002c000068401a00000700d7142d80000c1602c000022055b7859000024011cd09800051820, 0x12628e399b815e09c1380000c09c1380004fa15a1b1cd0e09c0060e04e09c0000703a2bc0000614628c0061478428c0000612624c000292901e800038c441bc00006c421b4000aa0721e82d800070444100000120080700e, 0x21a4400002650d360868000040a13b0e1000009440cb00001b0b8bf0000180383a15e0000303b076000182dc146000048023b216c0000ed2b42f41d442700802d84b4f9566c6d8e0da1bc44e11d03863226470f4508728d2, 0x1b8038000061662640015d01c1e4af13a19b10c4c983646e881080e000104b515e0000271215d0000192f1550000260415100001a4414f0001041480662250c000062544a800006c8c508000264b5361cc8cb220444000e1, 0x1a634c00006c105840000621e57c00038c1a5780000706e0dc001161ff22c9800000c4c0138009d734e60003009a571f80b00209c2791a0b628c1d8af17e444a112a28653e6130f1d8ac9314dc2a25547700e1335174e04b, 0x2a6a4d4d89c2c9348b283728457c7294f1a458d829ff2600008b0ff906594002ca45a590000062a654c004c20483bb4a899a8ae641382099c4c03a09c06e578a15482be584728d32c64c0000062c658c0061479458c00039, 0xd2b8fc058019843b1594dc26141685e83a899a07704b1b89f072559b1b63844b08c27920938d52ca59890930000008211660016782104200001998165000012612b21d934e6000109e4d47702497c4c13a09f99b3ec5b8b8, 0x963913e559b1b6394986d0de22534308c2384f1d618c905749387a1a4354b28932d05a4a60e22d40380059d72e5a80003d02238871000052530a6000060f9cb480022c3fe46168001417418f81f0000074eb9a730001804, 0xc6589800009e392bc2742220000360a1f00000360b1c4000368269b01bc6588900000a68cd811eae9431c50de0034ad05a17a0ea20f85778a425d7d3ec1b400003d2b8fc0580198134c0713022342f41d441f09f813820, 0xcb65c0004c21f0aef4ad4573209c104ce8e44c049b08c2384f0b618298488729682c35808296a7fc25cb600000d624b500000c41482800c2841482800b40c2893e7f5d64148280000c708b400000c48891000052564a6000, 0xa705e40003900d968bb80000cb34ba80061184f241558d25d0001702d8c23241512e60001c0ae2d800000cc257741427cbebe97dabd8e21f05788896c4e827e66970170250b9611c2c1e8690e52d45a800006cc05c800006, 0x13a274004dc5774142789f9f62515bcda2e75303a1730002e05b95d5763e0b9d622e85d4bb9792a45ec5f8332fad141b8248dc5cc000070600197297d00001819833000084198458da0cc000292b65ec000292a454800006, 0x579618985692e603800006b605cc000294cc4c00000677a21800003009308b52b29b85747600157741427cbed2a02cb9a74a8ae64138207bb3395bcda13a1d07c1742602904354804e0000308610c000030a414800286d90, 0x4e2644eab7539654138009b5596bdd4ca0a13e5f27413f3ec5824710ca1a86d902295a55e130b0c5cc13800c7e02c0080401c226612bb97d4142796a56409c721114e9532b289f99b3ec584d250c5e806d0db204526d086, 0x9b85748a1752a44c0abbe611200001120260000763082e89888a0009d7301590cbb253d94e089001530434c09a61d043000af78fc13ab25733d843000acb5328284f97c09c3a50db202751d8e49a49d013800a9941427cda, 0x1123c800030728224004c20032fa8280b10c4448d04fbd00388be3f9a73ac76121048226af56199dac45b8b82a68bc1b037a625089514314057ed90f231c5dcb54e72ba4501b000082650b50009d63b269cc022ea52ba089, 0xc1862400170d15520c40000826c0c300000c3e4c28009843e28291a09e45eb0cce16e250791752ee5c0bc9302f65e85f9802fa2eafa3401d860c000241740dc5d0000826acc0000022b10bd000c2385b0c14c0f4488728d2, 0xb3e170ecb7431a00003832064000030aa304608006023726080017d31a220c1088000104c11820000196c18d000584c488831600003088110000bb8bf2fb4148d5f4a903b0b0989314d00120378e862800006c1e62800038, 0x314388af18bc4f5835d88830404ca211991f10476085bea505f438d0fe04c000aa0722144280000c4648c800061014a200023413cbf813064ea0c7b3ed3639d4a144ae8fdd108130000a4a2144000018c698f0000086ce06, 0xc303970b122d0384e8291a09f89eb01681e46080e88503a0000a8116e82140000703a0740001d03d5800e8000038fc0700b98421a5f5052220d8c18f809e45cc29752ee4c0bd97a17e57cc31802fa28d6f18813e2a53a0c5, 0x2ee55ca915f7e00d80050b5583ec848dc03a0026100e22f8fc0580197d4144311106c3e0c181361184f40e47c90074df0e2ac552147d742a21aabb851026000030510a20030c0e5c2c48b0980103a584b416338634c0e800, 0xd620d80000e22e02c00cc2026aec774d39d63b09ad0b03a0d828a7c9b01695b4dc0d44200980000c2443500099b34b58851000006610135773ac7700e22e3b09a81dcd134e6063f01756610eb199c9a14a574210574c2975, 0x22da4488000826b84400000c01c38871000104d608600001c0306e0dc002758ec22e5d4bb9302ae5e85fb4030c5f4518510a8b79ea8590ea27043075000045968860002a81c8750ea000010540a80000382e0a20025fcd2, 0x22e0047606e04c4d65f0ee0dc0001b0e49a604c0700b003417340ee0ea1baaceb14d0422ba5717d41b800001a174140586e4f93602d2b61221b800001a16af26980bc758f4840861115bf466b11220015f07111024444000, 0x97d4141309100004f1f8010dc24413138a0b42c6e2ac13f084370000dc03b1f80b9b1400458441223115fcf6122002b7e8cd622440000611622c00013c7e0041b06eafd5f47115e0ea54e8006e000009308750013ac0980e, 0x16e2e0b80a9c30315568fa2719a8840a90000189c1380014172ce5a61049f088e5c0f80d7f8ca27ccc07d4c05758a6b3e6a2a035d5438e27000149cda80ca6c27595188314000060702a454800c042a4548005e700454800, 0x1639088a74a99336814d233a09c3c01300002c00e3f01c45c0986e122aef14abaa9d5f4720a99b016a802b52e136a7b308c27863240c42784406ad0bace4e062aad01c00048e29574aeebe95e1c43931f8260eb42c4fcd2, 0x17547b9361c776c505bca76fac53db7b1629c0000614e29c0000700c15c6a8005761ba82cbe22ea4c791852ea5dc9817b2a457df43e64e83b04fd02be85c03a000a981d037000188ae64b027000004071365774165f0e3, 0xac358266e8c0caa506aa74a18abc53cf8cfd5b67e071024c20ba9772704c0bd9522f4cfcc5186300510108e229204800006292524006148485240004134a51000308a515e888524270000031492200002082900c07009012, 0x9812f8375e8d173be988a00ca0014a0130260014e56db2aaf80980001c4dae25ae002aee8284f02609c4e81256f6555c29ca980480000ebaa38ed75c426c09e6e15d002aee8284f0262748d00b97d7a08bcda92c1b87c074, 0x22e4daed80b003586676b15373ec328710a029c000501c8140001362356b88b84f1dc4843a4d3bb637339110d038eb1e93d274640280a514e1400000702e29c000ff830294000060a0140000093801d00000614a1c4004d3, 0x57669917a0b42f341082ea0b0351302a40d93e1691a029cabbe6220000049e814e000070e39b804a69cc0b5c45c9b5d501600409d6114ea6e82d0bcd04227dd870581a93e0130000181602c00013c070e39b804a605ae, 0x202c075aebaa38c9b0129b84408d04f22e3b89a8a70e828c1d8af28450c2809fa040d85b87114a4e8c8050000104b88710000040580eb5d75471936025370884d398045c388991b83012d6b10a0140002740e336143071, 0x1c34869000045ab153000004284be01603ad75d51c64d8094dc22176c27cd39801baf40c04e85748be16316614ba977ac24c0a915fd62fa0a480014054e9895e2880001207426a4e00009fa04282988e22bc54c60000, 0x2400405daebaa4da6e11009f34e600500dd2faf40c02221940995d22e512654ef2bc5245f8a52ee4d4ba0480ca000030480900006a83b15e508951433c81c6d916a2a6294349342c62940001102adc4b180000c2a89a134, 0x9f0282de3ebb6f62a162ab02600007136b5c45c0900101775471cdc2204e0284bebb613e69cc00dd7a0602742225749a84ac2c5f4c29752ee0dc981522be525f4560d621280003b15e2fca797761e5d02504a00003aed8e3, 0x18963c091170023b8822b626aaba6c5922219fb58a686d89f0280001897d07557baf84115b2ae559361368dc094000094d398003ad7117baa3dc9b0e3bb602c00cdc0264402785097c1baf40c02701967e04a1d97d0752b3, 0x1d82c13157f578547104e7cfa04c0003918e0480050213e13c7a00b1280a84c80e000018038620160000080b01d6baeaddb1ee04a604d3026310284bea0a1baf404f1d53be988a0002000071360176b871dd51ee04c250ec, 0x4a000031102200030724f2200000e0061803000060469830000006224294005f4af6acc3280000d92428000a0427cb9d1c09f41e8f67d53c1ba73ab32bb7d08a02a0014084fd1c196312c958f2e792309b0867a13c255b6, 0x66c3908811119a24258112292240000062885240060947c5100003d8664480003d86444400041330440000066523000009f003408b9e18024c2093e1116a2785c0b799aa5ead0a85000968687a1a4e0c5292f8de300885af, 0x67b648b989e16ac2308e13c258eb0c644c9049c9e0120263dc150500ca3b2d69519ce096ab49eab552159d651802403d0d2526e0c8952514a3905f4b0220334888130000c014b482240015989f2e79131d61217013e86894, 0xc758632393527049c3d13d0243484238374039c15000188aca9682500000668d1c506a08278a613f3368100e0276bb4a80417caca975f4a5b3a8b80941e404c0051c00334541a8214d3340750213e2e05b8cb23413c6258f, 0x340d84781872c6de9a03d50fa6e00d97c7420e8000d93807972b4eabbb76cb18000524f89f00000c4b096000004a2ca4800a3d9f4844e712000000a835054084f8b799aad8772bb09ee233ecd204b63c025922e645d84611, 0x4c21228d93ad81701e075ff7ef1a659bb91007817c5d50c83632564836c36000c08d803600000e01a430620000181d03a00000b0283ac2f22182e46c0781d7fdfbc6842cd84bf1b275a81d02ca3940362bbc0d67c7a062, 0x7576e85e684fa1b28bcea418596a506c0014084f8622e78447213ec3032800a78024c209e63a16a2785bab399ea5ebe0ec160988435560d83343e89c22236cc8a077401b0001161ff2486d8005e68b03e80000c1b036000, 0xa9d9f8220c81200009b63f1705dcb98bf1908f15a57eafa0e03e80000c0e06d03800004c00abb1dcada6c28350427e66d0216e2e01500c18963d9ed922e62785ab08c2385b1d61824e2413c14925949c720c01944faeed23, 0x636444000061a8350000061b636c006027a236c000019842789b4f556934aa767d1b40014189e16b435402814ff6386000053c2d45a8000600e4148b516a00308e1826e520728c71a4e085a8000049e44f00000330941cd8, 0x5062786580c18963e7aa9897d42c6d07d568ab714b08c2385b0c57d1b61e86912224e3507986c0000040986c26d30b1fe335062e26c0cb018312c787d61184f0b0901813d46d2b4c5334abe8db2443886a04822204c00002, 0x18800c0639912134a6c822142368ba92d0d80000302925a4b40060925a4b400577aed1ac6d00050627b0b04d14224683a9e142000030a11420015d04d09a0000302204400154090120000030801200009b63f0038cc5c4c2, 0x7dda2984611c3049c509182322b092de70447e68f14c1bc3cc360000024db19e3fac358345616a9d3094189e006031cc8221207e66c92524a0000312524a00003118230000036bd14200000cc25062789b633c7e04c364f4, 0x2ea32000001984a0c4f136c678fec7b3d9e8088640c02ea1f4939e91b432000001ac35833f1f9d143228f611c30ad0a60de158394090f3190000183871e6000149371580009b63f0038cc5c0b7984a0c4f0130d9586b054e, 0xcf8a509b8005043215dab6a0e096c958f16a5cc968004e52f94f0c80000049b4c2c7f8cc5c06c19153abf57d180494bb9720d80000325724a00036001984a0c4f136c678fc098c818800c06399044242bbd761b5868938c0, 0x1ef6d8008e44eea083601397c3227683c2c63aabd9480000054106c0264b6b0d60d14c2309e4826eaed5c85097c522d75d51ee312db163b035ed6d92d0016b6aca7fc4058c004e91d8ac8024f422e4f065c6129000283d1e, 0x57458c6202501813cb18005745215b33d0093d0718f71bf6d8822a9812ab28f58e292a02c0963000019231480001b0098011c89dc96e3fb5d754718f71896dac51485764128f137812aa73e55a9c8a8496800c7f6b8625d5, 0x2e80000097717e8f04a97524e36abbd769953b70d28f1d4322679740005a00263f9d33d0659692ea5dc0a12717e3691e0952e20000309512a000030140280008bb08c279209e1692d2000049022d2000622b2b5d3a4b4000, 0x1ef6d8ba2b9b02a01b42b1b1c4b40006c002a080992d2c65a19e9711ee0125f17430413d351691d57d0ba000a0f479489820001b000a820264b4b196867a5c47b8e300845cc29752ee4c05f95f478254ba2a92ba534973e8, 0x2e238c7bccd01d6d86458a4f05264f53db02f4cb40000d80054112dc676baeadc4bb68c0718f71897226758fb9372d20974994a5e6dcfa51eada684f01d44b4005ddba4a3d4bcdb2e800000a820d804c9696397c5a19e971, 0x7545c4000116b86280001102add8c4000082690c380000e018330660002b5548ad00032d4c5052e80000258fa0427edb58ab71279f5d82b1962ede0652e6a155e169a1d607103885385c40012d13e1b00980197c5a335b3d, 0x9a40a8000c404a030278250004b44f86c026004b428399b408b88c45656b8065f4af73a82780e128094b80f21e400141d0213f63d9e80422e5c47bcf52e964832973c758631e96902413c8d0ad9ceaa0331873106283f992, 0x13e3c95d8ee56c096c7d92cfc0a8b189ea045a2690fb1e85c40980000d508b880000c5a0b4000004aed54246a3d2fd46a482d00015d982a3d9f685e68552db0b18000021b0792bb04b63d5b592cfc4b44f81309e0ab3e963, 0x22e5d4bbe8a2602ff1380f14776cc70a79d4574a69577cc03c0009ea0427c8ba989b00a8ba97796e4c05fd71bba28cae94dbb629df34ea2ae0a8000e4c2385b1d61827c0e86502a0003b95d8fb1e85c41280000204c3612d, 0x354d943580000c19c338000b40e8128000260044f4dc9840308b89f9f73368127804b3492452705542f345170c49b4862bc01ec2309e3ac7b9209e086111361e65db0752b8c75d801e000aee238be0e80050213e04e6e4c2, 0xc7b91f2413c27a095548672901acc2088bab7d6b9575c660744b61a01e001410b52e22580013c1325771186c96a1d04217c12ce8d920861100000101b10c000088156fc1b0000060d61ac00607c06bff02dfbc6842ecf86b, 0x183586b0018253206b0000a49c86a00003c0080c22e04e614dc5774795481d2100b03528299b34b3e82c000006eacddae95c54161a9bd9f40e8000020308b81313d30a6e2bb1dc03d412771320b184613c2585b1d644, 0xd142200017717e8f0160012ea1a871e33c7e2e05ba8301e0300a088a3d41d5495203b3604b0dd9868844c8b54954505f491a2ea5035000060fd45a80000c2644c800c291e84c800060fe04b0001c78cf1f8b857636c35888, 0x1322640061493626400006bb42580006ac2d84d8400105838f19e3f170a0d5de2957436c9157da9c350240e21804466906b000004160e3c678fc5c00f2ea5dc938bf4781a86d088cfaaed5d0db0d61a800001c678feb0d60, 0xa3d41c465612304dd4a09604a1184cd7737403c000061322640061492e2640000908c11800006252258005071c78cf0c0121cac2050e81c278fc5ba83cfa3014f0d29b33484b2b43ff3d04c88c1782300000611823000006, 0x242dc9eb9970645c7393826ae8042025000019c506b0000a70e86a00003c0980199ba303da829b00b00000f09e04c00a831195874607b26f360128000020308b80f05838d41e3fc662dc5c06a61184f40e47c904f05086b, 0xaef14abaafa1ec4600000c0b03d80000428b5ce3fa0196c1600001e04c00825642aed5d06f26d3087254ec66240604d204a00184127c8f8631d61101e13c09801a3d41c12cc29b83b95482ccfa1e86906a13f40a6906b, 0xc6638e7e00f13ea0a784ed9f2acc530000127841280000203c278252ea5dc938bf47828c4609626c2984de3fc662205967d1b403c000061642c800136afd5f71fe3313226c0016c132264000061362640005b1dc29c9a896, 0x22e4c26e4ce04a19ca6b3f10c468530b5a5e7c06daea1482900000666a36c005aec265dcbd1862542bcaf0e216a5f10a8bc1b63c06e8f216a000183fa1e4001848fc1ba000031461b6000033e51780000311b16a00009801, 0x2102d01b8001fef1c8400000440480800b44404808001705defa57b24a5c87e0001b784c0780126d30b1fe33110a0c0a1e91b4374000065f436c0000624c2d40012a15e28f0997501e04c0089fc66a0ad75d5bb638e68cf0, 0x6e0328e50522e4c0c1278a66266fa0ec2aef981b80000236c6d613028a0a6f15d2ea535418881702dc5a8dd2ee5e8c32de2542bc5180f09e4682db8801d4789c0ad0dc266fa562a623b0abcb717c4d5f352806e40464c6e, 0x222444006046bc44400041342420006132ee5e8c315f2542bcba98501e0040651ca0a45c9801f53cfa1f333fa1a1d0431081782f0000413324200000603e07c002b155f0845a00000236c6d613028a0a6f15d2ea5346e80f, 0x9e4682d80e128421f3130d2a2f874838a91a288883d05a0dc0000605a0b40000607b9701e80000c44488800c04444888005e766efbace6145e2cfac85ff7ecc6226b5ed6c888001702dc95613070444240ba0700000303d, 0x27370950af14616c8d1751f855c760b716b5234554c1f060c5d695006d004995d15b178c456207a1140000608a0f400613110374078fc1d82e05b80116a4a8578a32ee5e8ba8db1b405141a829bc534ae8371685ecc00bc, 0x9b8534aebe606e0006ee132ea03c7e1571d82dc008b52542bc519772f42201b84909e4682de7d3001141c3400902e81b800c262d4ba930d2a2f874838070003099772f40dc4400f09213f3e9801ba251498013d2a094180e, 0x45203713639007cd197d9ad3b8701900e01c0001bb84cbb95f2ea614078130020df1fdaebaa38c8b9309b9408a695d5052f84abe84ee1c06403806e000030c10700006ee132ea03c098fc1d855c1bdaebaa38c8b930, 0x825d81b80001e04c00e132545dc5797a1466196f0a416a0dc7209b070a0d414dc99b3482489009e4682d8c901a0d6810350005dcba8b71703f076157034534aebe63104041083508b1b4588350003fde284500001c1a835, 0x15e0ec5f94f61e00541cc250534a6680f09213f3e850b643908800d23424009cdc2840dc1c02108a11c2f0240e8dca349db042000034a90bc002cf04708e0000385e08a0011e0af2856c8c31883140e01c0000825bc1c000, 0xa3c074528e70dc575d41140497d02295e1c42e6370891a80380059d1eceb02280008267c12000002a0d414cd027372610354782bc1d8bf29ec3ed914206e03c724d209224027e7d0a00848bdae0073a8a88ec0420001aa3c, 0x18010e604800009801507370072a9042a0a814cd9840d51e0bf2ef84407894a3ca783d0d222407400021002a0d415021702de668139f7372610354782fc090af07653d879272ef8447280fa3813c070940f434889383, 0x61e49ca10378dd1842383e1081c71410562afd84b8690000040611706a8f05f977c222bc1d94f61f6c8a103701eadc2814c1bd1ba3084707c7918b85e0d21780001102adfc2f00000c0f81f00000c0a489847000104d0045, 0x2856c8c300f026a0d414c29b93ee66d0216e2e01080e55219c0e84f4f0090065052d34cc228f40177d2fa95e1c45742f0690901b04407101c00008b611100001aa3c17e5dc07801019308b4df6a0a02ed904522e2bc1d94f, 0xbe838a6886755245c5783b29ec3c12012c22c16d914206e3940e8211091843604803a000033630420000301d03a0000165918e367419d61cb81f01aff5745646f3877884c8df3e903a0001aa3c17e004090af07653d87977, 0x3a4d05bcf999540856017676504350450bc3319d32b0c005c000720c0180005ed19e178000391541f82280000c05c0b800c2805c0b800b419fecd81759c05c0001300227a6e0354782fcbb80f09e03261169bea5740726a, 0xc0c418800060fa42280000e08c1180017e53c5786706819abb4af07a0d0000060680d00063fa0438c0e80001e03a688354782fc0081215e0eca7b0f24e5df0894202613c4f26a01930a6e1690cf7d2fadf69d25747b8ea, 0x2d204a5f4d102e6086f0e5c22530798ac03a2dc108af29ec14a11beb640dc8b84525f4bc7154f04639c5c047026dd42a32065433418b281a61835f8310000e4670600000d51e0af0762fca7b0f24e0c405c0723046418800, 0x6e030b491708a4be978e20621801106a9bc61c40b9f044000049470d40005783b17e53d879272ef846b40600d280dcf86a1db378300000823bc35000154018dd8690000e4550820c00001aa3c17e5dc0780101803871ce9, 0x22e13001b991561e5988220000c66f5770fe5b834b9f08a0011e0af17e53d82942b6461c409ba73e0c40000f01c38e748354793445f977c22004090e597c05cc114c1bc3cc5604703a2e01a0af29ec14a10b70426f873db2, 0xd080880000f01d2fa688354782fc008122ef844728173045306f0f315808a610f44e405c0003547803c074d117e5df088010243965f0173045306f0f315811c0e8b80682bca7b052842dc109be04639c718222342c822b75, 0x22055bc84500001c2a8340000040b8e401e03a68cbecd69dc1aa3c17e5df088ac0780485783b29ec3c93b0528404e614dc4e4320285f31a7581c19613123ac8c8227512e01a0cd85a4f0b300315a088000413260d000041, 0x18830220000185d8170000d51e0bf2ef8445783b29ec3ed914206e03c0081201d3465f0171c99ac1e0ac4ee088718a11818fe74d61ac15385b8b81d8424b09894e4142364594fe34c8c82d0987398a85406811407000]
private def sub_c_2_7 : List Nat := [0xb3ae2416800b321c80b01600005c008354782fc0709f18c5df088ac5043940794c1bc3cc1100000203b19dd502638e6e15d06a8f05783b17e53d87e23b5c4f08b80f13ea0a5f4d126c3901e2770a005e2f0862341d011017, 0xbe80584245e0d81200080002603c0700113ea0a780354782fcbbe33b5c4da688e39b8aa41151e09e5a6fa68bbaa3dc750e202e57433dc418d844560a615e0eca7b0f24ec14729421e6084ab1b102c0b59d85e282e0c0b000, 0x97ca7e68a929806082789e0181f26e0c42d2a6ac7d920ca03c00001be97d6fb57b9d238c7bbf91d40380000102603c1aa3c0762bc5f94229e5dd8780e13f8cd415aebaa38c9b4d122e4f26e2a90cf88cae81704547827969, 0x1705e40f83406a10c428870a83581b81f000045960370002787e8350000d15467caec2344d46d0680000325b0680000081753e0882798f05a00003063044000049de02e0000e2eb02c000c2e181ca03ca60de1e604c00001, 0xc7f40274cf4170454790552c8154000307f81540000197ca6b0897717e28c0b81649963c025929e81948b930b883b1f094508a0000495a06e00000cbe2ee2fc5182dd0645c0b97a30cb791e29f045345491369ab8fe800b7, 0x4064763681700000471d00c7e2e05b80e97ca7e68a9212813c1ae832d20d0bba3c17e0580000101d2f94fcd152404f088162ee2fc5181705ba0c8b93003e0dcab9450aa70e6e27213c04c00001c225dc5f81697ca6822936, 0x9e83dd17078b6c9cac526a292f1ac0bd301e0000081397ca7e68a921c78fe800b71702947381603ec2308e13d038eb0c64701e49c7294c1bc084119be02e0d42188703061c330317db031a290701e0015467c27f5d84689a, 0xb24a740258f0e73d8375c4bb6acca58271413bc0b0000029319ed07a1b64157a6d50470c3c5bb0260000084fa394154929f9b8a6926149b1e012c90050caa08b489f03a5cc028000033465f29253e0380787c9b8a692633d, 0x6e10c0002929409c0000161007d3101f000024ee0210000054fe27abcfbb45611c301e86991202c0000080549963c09a9fa0b7a8659e6b241940b28213e074b9b084c407f13d5e52e04c000069ee07c00001498a7e828cb, 0xab2b801917bb00842f3082ea4c0a28607c4154000292c018000002b7c178000093d415400001a3941549043000004028139b992b1f843a0e2744a63302600000e4ac7f0dd4a88aa3ca0b19816042a380191703e5d413930, 0xa767b81281aae8c2308e1851e49c1894c1bc8a88f06208e39c1c5af5f619c12800038019a7067000c24998380000192a83100046827866310094518af2556c81c0313240940004f504e22868550c000000aaf5009b6c62a0, 0x762fca7b0f2541315e8190ab1900c8000127402a80000c0640c8000121482900001274c2380002a045b58380000040781326d3544763f5058cc5b8b808613c3029f52b7aa8f1e602c155472510075ce6f5de14045ef30a8, 0x2980641aaa8cf84febb09a77408cdf31768439c7581c01e00008b510380000085850670c1083808e28c5783b17e53d8784c98038f1f826a1a21557966033086c758d4d027e1d01c0320000304105201c0e271038000518af, 0x2140e184611c305a41f1272983780b8170000054f9c30420882c03808e0645189f15e1d8a10230000e4550770320000080f04a38d4189104c1631f82253f47021cc03860841c0470a428c1d8af17e508a194f2ee37982e11, 0xf13d81a80000205e8e5050861f14fcdc026931692729e81e01280009f4728284302e1f26e00501da0cb49852ea114ab81700000427d0553e08821d1c01e38c4f035c7f300e1aa8cf8086bb08d13408c07683a002dc5c019, 0x52a5e4c30a3a3cb782d816186a3ab981a0661140980000c1902280000c0f81f000004a366acc21458ce80cf34e82cc1f4069bf36a7e28e53a70c1f00052b41e868d154eabec703e00000668cbe5241f14f9829b89c9262b9, 0x2622e00ca81386084118380a82148b8040bae654b02505a0a051ab715e0cca11d501e0000a9168960cc002ca4480940011602b1141180050608c0b00000205c078252340d4099369aa2381f63f5040485b8b80c1860bd0bf, 0x2fc3a090c3e16c20cdf09764ce940f0190000054fcc30434031f80fa17a0d561170264c4ba82726005c0cbe22b962ac627b02e000049ec032000183e302e0000314e0260000080f02e04c71891c7e0894fd07a1aabc0b500, 0x7c832c7082d0000068063f01eaea604d39d6a7e6181709e08c12800002a545c0b701eae80ce1647828cbc896069360220cb0fb650118000024681080f17aae81d8af17e5089514329e5ded930f60a1349e8317324e88b93c, 0x17e5089514329e21038db261e4e8188a12785f87401e87c2d99309703c0000301e03c002d186303d2500f00000203c5eaba1c60944f50702f8fe8051e53f30c11d2d22e4d410a95c9079cc297524e09c980da5519f66c044, 0x53ea547dcdc9ce13c4b24c53bac4a40a367a0127b3ee0323dc2501900000407aba1c78fc0f0dc5060984fcc053f42d3f2ac842078000011c78fc078bd5754005b82513d41e8f29f02f30c8d0210474b48b93505a28c1d8af, 0x61184f240130480eaec4ae0240000312b0460000080f1b80640e89f16e0785eaba09e46a8f2959ab3704b24c19628ec7804b240ec578bf22e5cca11430244d49c63a1081c5d013a3240480000103a27c0f00f57423a604d3, 0x762fca7b0f0484a86e09f03ae202e9170329e00f50ba2eab0fec2107476257251bb00cc000060140280000f57404a838dc03207a6ace72585201680000203c6e01903a27c0f2ba53e0487d85da173548baac52a08cfed1e, 0xa0e28c5783b17e53d878242556c89eb052865086e09f03ae202e9170329e05ee4a066088b8a92110fbaf45270745ad28d73023778505e61346f8f7034336064000ff84a0d00001102ade80880000392807aba02541c518af, 0xc958fe8002516422c0ba92a0f30d3c0214a00640780000c0640c80000592309b081b2a34735448ba7580c8000020280f00f5753566e24c56ccf4024d81be5200900003c03d5d0127100b411e480140640500000203d5d012, 0x40780ac940482d4d851d30d4fa9aa0f3007f09e97f3ed4c0120000040780ac954031fa925532fa69d1e25c27a694f22d00480000a1c803c0000101404b2500fc7f4030b014014000008af0762fca7b0f2ee02807aba, 0x9862784806da1604d568120000280080fc958fe80012020a4954cbe986aef1482151d5f401818ae61ec4c917408c23245754a04f04845d0200000080a0259282d4d89a2a38aeabbc5330c0857d53470c3d86f61011b11810, 0x57781f01affc0b7ef1a10b386364ee063c0d67f35a92c3185c878f959ab956e15b28a6340a1af0aefb1b59e53a77d66e3f95732580a000004717419d6240dd0ad02ebe95f201e0d0280000500f0020425f2bb1184da6ad67, 0xb3e170cc3746b4758e597fb5cdae22e3f0560780000238aa7c0ba742472fc0b800004a7e83abb0c636478e59c0d816cf9c5a399ac38057386050ee65a6d6c2309e47c9072f24a506e806c2110220d16ebe1bf02e0014fcc0, 0xcd69feb3d7eafaa4b2bcc250206c0000602805c000020c63672ce06b3ea7e839c557605d394d1386053359dc1cb9696f308c278f723e494a007b419d648add22d81b3804180a00000470f03e035ff816fde3421636501606, 0xaa008c001dc4a11941580000542d46e07c06bfc6ce5959b96b4515bc2f89eaa2dc3b85153d9d97c362c900c2a456d1fcdb5b6c0940000238a05146d1ccd6da2311e004600335a82a0f4353f81b577642c72805613c00d800, 0xb175f85129f386262df13154b59d4928e0b40b40057eafb34a5feb6056000010d938aaf2be629afc79411d0b97d53146a764e940a81cd297e202b282561184f2411fc920aee262741270e8928fb8f720aa5ca9b972d265cc, 0x70a26152d67524a3a9633dae2ba41781e000008e2a9f57941c0a2b003dae4e189854b59e6929251c9d19ed71a42a10178140000080a0a2c7ea7e83ab038a18c6cd0005796d3fb08c758f7239c305a7734181e03c000013d3, 0x2daa240a000004a3541283a06a013c53d05c000011c553e0ad3bcd297fad815800005300b130c3df5dabbcdc408eac15800004051469c553e28b1f81ea000af418fe4feac32d82d6100780000251a7154fabcd73300e1ab0, 0xa0794328e5b15cf0637308c7592313d1503c511281983b89ce344330a60780060e47207800002578a7c0a2af98141d3fa7951b40d40278a7a0500000253eaf0e281451a0781582e9805882030c3deaeeb7d76aef3726951c, 0xc147a42482e50648e81d57a91a2984613c90fd2b128fae90226e288498722c7a9703c000012bc1309fe691c502942c0f6b9058c21fa4d80dea200f00000542d46d57c1781f01affc0b7ef06e34216366c5abbc152f941d02, 0x56ac2abaaf05ca944c27f97e47c162bb97ca0e81503cb60ac0000257942d4682b55e715584d24e89fe5f098576a56b382e000af283d1e52aa96bba9454c8a8158000043655e58b38a2613fcd297e07afa57d9dc795552bb, 0x22e5a4ba81b28a0dc070000040a4a001b00003c050010200494fe6b4ee05c0dd0d26d3555401e5024c40900000c0780f000004af011ab01300793fa9f4540ae5fceea175f48fabb97d5213b68aa060780000257805285a8d, 0xa0130cb8090024c2036d0b0bca889880e00162b5758bb18a88090000020494f9c301c4d80b80e00003c0080aa018fc0929f386042bf57dace5c15409061136a0368309ca5b3550d1a20b40b80001400410abb02e03827e83, 0x1e3944f66a27c3280d8d704606c0003071c08c000292a006c0000a00203a688109b03828063fc52aeebe97061004b4193c22f9204ccc30429422e81700003a6c06f1960480000a01e0040800e97caef149369ab5f6b3e3f, 0x2e405c005079802780a0000140040701053e0f283cc09b02794d4dc0240000500102003a6c4d11c0aef14e3fa01356bed672e0c2308e18025a0c8b93c02ea7d4d01ba1aab40a33c262024070000124a00480000c0500a000, 0xaec0a41589a11a8a89d868be808c00006c9e0ac000060ac0a40000101e048070100b53607063fa0130f5e01404632c1410d0500000080a04204b419170265d4bb8272602fd1e01706f7d2be099046000051771715fabe925, 0x2403a5f00e00003c0500e050042838fe02813c4fcbf03b34a7924801c0000080f05003808023b5d756e20e326c3dcac4dc208af55182925c040000068080a40000a01e0a00900e0218fe804c304613c8d090a3c4deb3d77, 0x16160ac5abc1256040400001e02807001981ae47f01413e076838059a45a1c4278a4e042750ecbd03ba5f82102202e8b90c140944c74dc7f2adac7d922e6c200ca500160000080ebab712ede4a1c0fe6eed92b1edb808000, 0xc3d40880000da000800000d9480580001c02807d077113007f014019ae44fcbf03b34802a782d149c0800bc4e826e3dc8b9572c044dc9f60aa85d174fa43147d52ba9732e6dd301000000a4c011730040009eb6280449e, 0x4000011f30040000500101c03c046295775f4af0e226d8fd909c3b773ca6a80303179cc727455223eeede8ae826846a5d05e280058db0204f0aad0d3998470b618c7a0463b13e244328431f10900480a00000c0fc09000, 0x164f04fe11c307d80db3ca1a0251d8090000280080e01e05013008c52aeebe95e1c44db1fb21386a392880303179eeeaa911e0beba50d1342352ea890484ec058db0205544fe11c2d8631e8118ec4f8910ca10c00824012, 0xc22071d01274a0604784b8090ca008bba40641c088000720440880019c362f99c31997566f811000104b3810000018209af0160000500e010aec015670280989b63f64270ebee29006062f398e22eaa2eed741342352e93b, 0x1c44db1fb2102227e5f8b71701740bc0a0258470c5234e6e168681b1f404400006cac0480000e002028042bb00559c0a05864270c10e29afa578710750440580583808e1485183b15e2fc9114225450ca79770216c987b05, 0x90ca0663ba40641c0100001403813058afa3889b63f13f2fc5b85d02e26605117611a070b63ac8f92054d272784880901609718073d238be4705883d62c0480000700c1075d0120000280700857600ab381404d8a6be95e, 0x82c0440000e5501982f80b00003abbe7c0cc17c0480001c004050085778a590d7d386388af02102816001567012044090750440580583808e1485183b15e2fc9114225450ca79770216c987b05c22071d01274a0604784b8, 0x97f34a7904900b64006d0d4da0780100001c004078090049d021cdc9aa930818100000040500e0042454185804c0880b1c308747010e6b07011c290a30762bc5f94225450c085b20386700480baec26808b9f27e024000ff, 0x1234153a4f20113721b8ec9a424027cbfcfac2309e4803e1410495100771c0680000cd7c0480001e0380500100401448d054e93c80e89f49832ec7d922e61940fe27abca5c040000040054f8050000380500101000804810, 0x57747a6992e09f8ce5f80c4f05948b930a2e49c13b0806fa2810e270120000100a01e03800805a0a24427a7413f2fc0ecd29e59f5498900113721b8b01d80780480d0340414755e010000030250200000080f01c02802802, 0x24070050140089b6b9afd5f6b3cd5c7e0983a89f97e1746280c0000080080a01c01725295c7e0275cd7eafb3680c4061c45794ea8eb2b89c8755e3125865f8759f82dc5c4790120000400a01e01401001c958fd4ac37, 0x220128824c04d370088000020300280f0040280700d0217d87655ec4e5858403124f8f71d681c278448b93c26a044431006804847816597ea086a96a2a6044000060220440061493a0440000c0103b8080000180215d80d, 0x200340780a01c014008020269d25f86b0080000080a00a0380600902003c06811c7b8ead769500800dfca830b009a698369d742f345442d49f0760202a69a02c8cd016130308120060000a91689e0480000901c03000805, 0x228f00a8000100168581400002006005cd00480001201a030040960100000180100409c010000065d401800024030040a7026000088a3024000020bf022000019850160000215f012000019770080000880300800c00008, 0x4030090030100580700d0200100a0137ae2700309f03a1748b93006e0100000600e4900300002cb780b00002c6180b0000085e80b0000225f40a80002400c06157028000050120280380adf4af83413e09f03a26409000, 0x6800080000422e0080000300404402801010018008000610000300000c004c480100000402d5e00200000e2700c0000200326000c0000100a02288004000010008210020000500901604009802028055f634206401002000, 0x2008078150a2004000030260400a002]
private def sub_ch_2 : List Nat := sub_c_2_0 ++ sub_c_2_1 ++ sub_c_2_2 ++ sub_c_2_3 ++ sub_c_2_4 ++ sub_c_2_5 ++ sub_c_2_6 ++ sub_c_2_7
private def subTree_s : CTree := (.node 29 (.leaf 5 5 31 63 13 8 sub_pt_0 sub_ch_0) (.node 99 (.leaf 11 11 2047 63 1930 89 sub_pt_1 sub_ch_1) (.leaf 11 11 2047 63 3570 79 sub_pt_2 sub_ch_2)))
private theorem chk_s : checkSymTree 746529 707360 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 707360 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 707360 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
