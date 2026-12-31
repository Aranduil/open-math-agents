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
private def cube_s : List (Nat × Bool) := [(43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x4b063000470630007624b0007504b, 0x53163000331630002b16300063063, 0xc02b28b1006a18b0003c16300055163, 0x1402d48b1404748b1400f48b1c02d28b, 0x5d471000594710004d471000494710, 0x49a710005d8710004d8710005d6710, 0x59c710004dc7100059a710004da710, 0x5a4710004e07100049e710005dc710, 0x568710005e67100056671000526710, 0x4d481000494810005ea710005aa710, 0x4d681000496810005d481000514810, 0x59881000518810005d681000516810, 0x51a810004da8100049a810005d8810, 0x49c810005da8100059a8100055a810, 0x4a0810005dc8100055c8100051c810, 0x526810005a4810005e081000520810, 0x5aa81000568810005e681000566810, 0x594910004d491000494910005ea810, 0x498910005d6910004d6910005d4910, 0x49a910005d891000598910004d8910, 0x4dc9100049c9100059a910004da910, 0x5a0910004e0910004a0910005dc910, 0x5e69100056691000526910005a4910, 0x4d6a10005ea910005aa91000568910, 0x51ea100049ea1000596a1000516a10, 0x4a0b10005aaa1000566a10005a4a10, 0x566b10005a4b1000520b10004e0b10, 0x51ac100049ac10005aab1000568b10, 0x5a0c1000520c10004a0c100059ac10, 0x51ed10005aac1000566c10005a4c10, 0x5aad1000566d10005a4d100059ed10, 0x4e0e10004a0e100051ee10004dee10, 0x5aae1000566e10005a4e10005a0e10, 0x567010005a5010005aaf10005a4f10, 0x594618005eb31000569310005ab010, 0x5d661800596618004d6618005d4618, 0x5da6180059a61800598618004d8618, 0x59c6180055c618004dc6180049c618, 0x5a4618005a0618004a0618005dc618, 0x568618005e66180056661800526618, 0x5d481800494818005ea618005aa618, 0x59881800498818005d681800496818, 0x5da8180059a818004da8180049a818, 0x4a08180049e818005dc8180049c818, 0x5e68180056681800526818005a4818, 0x494918005ea818005aa81800568818, 0x496918005d491800514918004d4918, 0x4989180059691800516918004d6918, 0x4da9180049a91800518918004d8918, 0x5da9180059a9180055a9180051a918, 0x5dc9180051c918004dc9180049c918, 0x5a4918005a0918004e0918004a0918, 0x568918005e69180056691800526918, 0x4d6a1800496a18005ea918005aa918, 0x49ea1800596a1800556a1800516a18, 0x4a0b18005aaa1800566a18005a4a18, 0x49ac18005aab1800566b18005a4b18, 0x4a0c180055ac180051ac18004dac18, 0x49ed18005aac1800566c18005a4c18, 0x5aad1800566d18005a4d180059ed18, 0x560e18004e0e18004a0e18004dee18, 0x5a4f18005aae18005a4e18005a0e18, 0x569318005ab018005a5018005aaf18, 0x5145200049452000454520005eb318, 0x45a520004585200045652000594520, 0x51e5200051c5200049c5200045c520, 0x5e252000520520004a052000460520, 0x5685200056652000526520005a4520, 0x51472000454720002d4720005aa520, 0x458720005167200045672000594720, 0x45c7200059a7200051a7200045a720, 0x5a4720005e2720004607200059c720, 0x5ea720005aa7200056872000526720, 0x594920005149200049492000454920, 0x45a920004d89200045892000456920, 0x49c9200045c9200051a920004da920, 0x4de9200045e9200051c920004dc920, 0x5e2920005a0920004a092000460920, 0x5ea92000568920005e692000526920, 0x59ea2000516a2000496a2000456a20, 0x460b2000568a2000526a20005a4a20, 0x45ac2000568b2000526b20005a4b20, 0x460c200059ac200051ac20004dac20, 0x568c2000526c20005a4c2000520c20, 0x526d20005a4d200051ed200045ed20, 0x49ee200045ee20005aad2000568d20, 0x5a4e2000520e20004a0e2000460e20, 0x5a4f20005aae2000568e2000526e20, 0x527020005a502000568f2000526f20, 0x454628005eb3200056932000569020, 0x596628004566280059462800514628, 0x45c6280051a6280045a62800458628, 0x45e6280059c6280051c6280049c628, 0x5a4628005e2628004a062800460628, 0x5aa628005686280056662800526628, 0x5548280051482800494828005ea628, 0x516828004d68280049682800456828, 0x45a828005188280049882800458828, 0x49c8280045c8280051a8280049a828, 0x520828004608280051e8280051c828, 0x568828005e682800526828005e2828, 0x5e2a280045ea2800496a2800456a28, 0x5aaa2800568a2800526a28005a4a28, 0x526b28005a4b28004a0b2800460b28, 0x51ac280049ac280045ac2800568b28, 0x5a4c28005e2c28004a0c2800460c28, 0x49ed280045ed28005aac2800526c28, 0x526d28005a4d28005e2d280051ed28, 0x59ee280051ee280045ee2800568d28, 0x5e2e2800520e28004a0e2800460e28, 0x5e2f2800568e2800526e28005a4e28, 0x5a502800568f2800526f28005a4f28, 0x454730005eb3280056932800527028, 0x59473000554730004d473000494730, 0x596730004d67300049673000456730, 0x55a7300045a730004d873000458730, 0x49c7300045c7300041c7300059a730, 0x4a0730004607300045e730004dc730, 0x56673000526730005a4730005e2730, 0x5ea730005aa73000568730005e6730, 0x4dea30005d6a3000596a3000456a30, 0x568a30005e6a3000526a30005e2a30, 0x520b3000460b30005eaa30005aaa30, 0x568b30005e6b3000526b30005e2b30, 0x49ac300045ac30005eab30005aab30, 0x5e2c3000460c300059ac300051ac30, 0x5aac3000568c30005e6c3000526c30, 0x526d30005e2d300045ed30005eac30, 0x5ead30005aad3000568d30005e6d30, 0x526e30005e2e30004e0e3000460e30, 0x5eae30005aae3000568e30005e6e30, 0x527030005e303000526f30005e2f30, 0x496a38005eb33000569330005e7030, 0x526a38005e2a38005dea38004d6a38, 0x5eaa38005aaa3800568a38005e6a38, 0x526b38005e2b38004a0b3800460b38, 0x45ac38005eab38005aab38005e6b38, 0x460c380059ac380051ac380049ac38, 0x5aac38005e6c3800526c38005e2c38, 0x5e6d3800526d38005e2d38005eac38, 0x460e38005ead38005aad3800568d38, 0x5eae38005e6e3800526e38005e2e38, 0x527038005e303800526f38005e2f38, 0x516a4000496a40005eb33800569338, 0x526a40005e2a40005dea400051ea40, 0x5e2b4000520b40005eaa40005e6a40, 0x45ac40005eab40005e6b4000526b40, 0x4a0c40005dac400051ac400049ac40, 0x5eac40005e6c4000526c40005e2c40, 0x526d40005e2d400051ed400049ed40, 0x460e40005dee40005ead40005e6d40, 0x5e2e40005e0e4000520e40004a0e40, 0x5e2f40005eae40005e6e4000526e40, 0x527040005e3040005e6f4000526f40, 0x456a48005eb34000569340005e7040, 0x526a48005e2a48005d6a4800496a48, 0x5e2b4800460b48005eaa48005e6a48, 0x4dac480045ac48005e6b4800526b48, 0x5e2c4800460c480059ac480051ac48, 0x45ed48005eac48005e6c4800526c48, 0x5e6d4800526d48005e2d480049ed48, 0x5a0e48004a0e4800460e48005ead48, 0x5eae48005e6e4800526e48005e2e48, 0x5e3048005e6f4800526f48005e2f48, 0x5eb34800569348005e704800527048, 0x566b5000526b50005a4b50005e2b50, 0x5eab50005aab5000568b50005e6b50, 0x5e6f5000526f50005a4f50005e2f50, 0x569350005eaf50005aaf5000568f50, 0x527058005a5058005e3058005eb350, 0x5ab05800569058005e705800567058, 0x5e2d60005eb35800569358005eb058, 0x5e6d6000566d6000526d60005a4d60, 0x5e3060005ead60005aad6000568d60, 0x5e70600056706000527060005a5060, 0x569360005eb060005ab06000569060, 0x526f68005a4f68005e2f68005eb360, 0x5eaf68005aaf6800568f68005e6f68, 0x5a4f70005e2f70005eb36800569368, 0x568f70005e6f7000566f7000526f70, 0x5a5070005e3070005eaf70005aaf70, 0x569070005e70700056707000527070, 0x5eb37000569370005eb070005ab070, 0x5eb38000569380005eb37800569378, 0xb946201089462010b90620108906201, 0xb4462010ac462010a44620109c46201, 0xb1882010a9882010a18820109988201, 0xbd0a2010bd882010bd082010b988201, 0xac8c2010ac4c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd0c201, 0xbd883010bd083010b5222010b4e2201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xa44e30109c4e3010bd0a3010b9ca301, 0x9ca23010bd8e3010bd0e3010ac4e301, 0xb5223010b4e23010aca23010a4a2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010ac8c40109c8c4010ba0c401, 0xb4d04010ac904010bd8c4010b4cc401, 0x9a4e5010bda84010bd244010bd90401, 0x9c8e5010ba4e5010aa4e5010a24e501, 0xbd8e5010b4ce5010bc8e5010ac8e501, 0xb5125010b4d25010ac925010a492501, 0x9a506010bda85010bd245010bd92501, 0xba506010b2506010aa506010a250601, 0xa49060109c906010b4506010ac50601, 0xbd106010b5106010b4d06010ac90601, 0xb4d26010ac9260109c926010ac52601, 0x9ca26010bd926010bd126010b512601, 0xbd246010b5226010b4e26010aca2601, 0xaa507010a25070109a507010bda8601, 0xac9070109c907010ba507010b250701, 0xbd907010bd107010b5107010b4d0701, 0xb4d27010ac927010a49270109c92701, 0xb5227010b4e27010bd927010b512701, 0xb4528010ac528010bda87010bd24701, 0xbd928010b5128010b4d28010ac92801, 0xb4e28010aca28010a4a280109ca2801, 0x9ca29010bda88010bd248010b522801, 0xb5229010b4e29010aca29010a4a2901, 0x6a88311062883110bda89010bd24901, 0x72c831106ac83110828831107288311, 0x734831107b083110730831107ac8311, 0x6a8a3110628a311083c831108348311, 0x6aca311062ca3110828a3110728a311, 0x7b0a3110730a31107aca311072ca311, 0x8b14311073143110834a3110734a311, 0x8b9431108b543110835431107354311, 0x8b1631107b163110731631108c14311, 0x8b9a31108bd631108b9631107356311, 0x62cc4110728c41106a8c41108c1e311, 0x734c4110730c411072cc41106acc411, 0x8354411073544110bb144110ab14411, 0xbb164110ac1441109c144110bb94411, 0xabd64110bb564110ab5641109b56411, 0xbc1a4110ac1a41109b9a4110abd8411, 0x73545110bb145110ab1451109b14511, 0xbb945110bb5451109b5451108354511, 0xbb16511073165110bc1451109c14511, 0xbb565110ab5651109b5651107356511, 0x9b9a51109b9851109bd65110ab96511, 0xbc1a5110ac1a51109c1a5110bb9a511, 0xa314611073146110bc1e51109c1e511, 0xa39461109b54611073546110ab14611, 0x735661107b1661109c546110a414611, 0xa3986110a3966110ab5661109b56611, 0x9b14419073144190ac1a6110a39a611, 0x8354419073544190bb144190ab14419, 0x9c144190ab9441909b9441909b54419, 0xbb564190bb164190bc144190ac14419, 0xbc1a4190ab9a4190bb984190bbd6419, 0x828e5190728e51906a8e5190bc1e419, 0x734e51907ace519072ce51906ace519, 0x83545190bb145190ab145190834e519, 0xbc145190ac145190bb9451909b54519, 0xabd65190bb565190bb1651909b16519, 0x73147190bc1e5190bc1a5190bbd6519, 0x9b5471908354719073547190a314719, 0xab947190a39471909b947190a354719, 0xa356719073567190a3167190a414719, 0xab987190a3987190a3d67190a396719, 0x82906210729062106a906210abd8719, 0x735062107310621072d0621062d0621, 0xbb166210bc146210bb5462108350621, 0xbc1a6210bb9a6210bb986210bb56621, 0x73548210b3148210ab1482107314821, 0x9b948210ab5482109b5482108354821, 0xac1482109c148210b3948210ab94821, 0xab1682107b16821073168210b414821, 0xabd68210ab968210ab5682107356821, 0xab9a82109b9a8210abd88210ab98821, 0xb41e8210ac1e8210ac1a8210b39a821, 0x82927290729272906a9272906292729, 0x7312729072d272906ad2729062d2729, 0x9b54729083d27290835272907352729, 0xab567290735672909b167290bc14729, 0x9b9a72909b987290bbd67290bb56729, 0xac9c7290bc1a72909c1a7290ab9a729, 0xab1492909b14929073149290aca0729, 0xb3549290ab549290835492907354929, 0x73169290ac149290b3949290ab94929, 0xab56929073569290ab1692907b16929, 0x9b989290abd69290ab9692909b96929, 0xb39a9290ab9a9290abd89290ab98929, 0xac1e9290ac9a9290ac1a92909c1a929, 0x62d28310729283106a9283106292831, 0x7b1283107312831072d283106ad2831, 0xab148310a3148310835283107352831, 0xab948310b3548310ab5483107354831, 0xab168310a3168310ac148310b394831, 0xab968310ab568310a35683107356831, 0xabd88310a3d88310ab988310abd6831, 0xa41a8310b39a8310ab9a8310a39a831, 0x73149310ac1e8310b41a8310ac1a831, 0xab5493108354931073549310ab14931, 0xab16931073169310ab9493109394931, 0xab96931093969310ab5693107356931, 0xab9a9310939a9310abd89310ab98931, 0x6a92839062928390ac1e9310ac1a931, 0x72d283906ad28390829283907292839, 0x8352839073528390731283907ad2839, 0xb3148390ab1483907314839083d2839, 0x73168390b3948390ab9483908354839, 0xab968390ab56839073568390ab16839, 0xac1a8390b39a8390ab9a8390ab98839, 0xab149390a314939073149390b41a839, 0xab549390a3549390835493907354939, 0x73169390ac149390ab949390a394939, 0xab569390a356939073569390a316939, 0xa3989390abd69390ab969390a396939, 0xa39a9390abd89390a3d89390ab98939, 0x73149410ac1e9390ac1a9390ab9a939, 0xa354941073549410b3149410ab14941, 0xb3949410ab949410b3549410ab54941, 0xab56941073569410ab169410ac14941, 0xab989410abd69410ab969410b356941, 0xac1a9410b39a9410ab9a9410abd8941, 0x421020003a1020ac1e9410b41a941, 0x621020005a102000521020004a102, 0x5b902000539020004b9020006a102, 0x5c102000541020004c10200063902, 0x6d10200065102000649020006c102, 0x4a182000421820003a1820006e102, 0x6a182000621820005a18200052182, 0x531820004b182000431820003b182, 0x4b9820006b182000631820005b182, 0x4c182000639820005b98200053982, 0x649820006c1820005c18200054182, 0x53a020004ba020006e18200065182, 0x542020004c20200063a020005ba02, 0x6d2020006520200064a020005c202, 0x5bb0200053b020004bb020006e202, 0x6c3020005c3020004c30200063b02, 0x4c3820006e3020006d30200064b02, 0x6538200064b820005c38200054382, 0x4a10a0004210a0006e5020006d402, 0x6a10a0006210a0005a10a0005210a, 0x5a90a0005290a0004a90a0004290a, 0x5b90a0005390a0006a90a0006290a, 0x5c10a0005410a0004c10a0006390a, 0x6d10a0006510a0006490a0006c10a, 0x5218a0004a18a0004218a0006e10a, 0x6398a0006a18a0006218a0005a18a, 0x6c18a0005c18a0005418a0004c18a, 0x6e18a0006d18a0006518a0006498a, 0x63a0a0005ba0a00053a0a0004ba0a, 0x64a0a0006c20a0005c20a0004c20a, 0x63a8a0005ba8a0004ba8a0006d20a, 0x64a8a0006c28a0005c28a0004c28a, 0x5438a0004c38a0006e28a0006d28a, 0x6d40a0006538a00064b8a0005c38a, 0x4c21200063a120004ba120006e50a, 0x64a120006c2120005c21200054212, 0x4ba920006e2120006d21200065212, 0x5c292000542920004c2920005ba92, 0x6d2920006529200064a920006c292, 0x5c392000543920004c3920006e292, 0x6e5120006d4120006539200064b92, 0x6c21a0005c21a0005421a0004c21a, 0x4c31a0006e21a0006521a00064a1a, 0x64b1a0006c31a0005c31a0005431a, 0x4c39a0006e31a0006d31a0006531a, 0x6539a00064b9a0005c39a0005439a, 0x543a20004c3a20006e51a0006d41a, 0x6d422000653a200064ba20005c3a2, 0x63b2a0005bb2a0004bb2a0006e522, 0x64b2a0006c32a0005c32a0004c32a, 0x4c3aa0006e32a0006d32a0006532a, 0x6d42a000653aa00064baa0005c3aa, 0x5c3b2000543b20004c3b20006e52a, 0x6e5320006d432000653b200064bb2, 0x14c0000013c0000012400000114, 0x1940000017c0000017400000164, 0x1d4000001c4000001ac000001a4, 0xff400000204000001f4000001dc, 0x101c000010140000100400000ffc, 0x1054000010440000102c00001024, 0x10740000106c000010640000105c, 0x10940000108c000010840000107c, 0x10bc000010b4000010ac000010a4, 0x110c00001104000010e4000010d4, 0x11440000113c0000112400001114, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x12240000121c00001214000011ac, 0x12640000124c000012340000122c, 0x12840000127c000012740000126c, 0x12a40000129c000012940000128c, 0x12cc000012c4000012b4000012ac, 0x15e000012ec000012dc000012d4]
private def sub_c_0_0 : List Nat := [0x5c772ae65ca0017270a5cab97728005c9c2972ae5000b9385171ae30017270a2e15c2002e4af35e60030be181f9864006146198600061461785c005c95f0be000614b92b9f0b000c29726e4800a694d70a800a6d4d552535, 0xb92bdf10800c29725736200018770f08ac3e002e4afac3c002e4af9c3a002e55cfc380030b6195e62870d34242586c00619142d0da28a2b9b868005cb3b373180dcd000b8cbbdcc00172ae75cb000b8571dcab9b728002e1, 0x6ba094f00596b4d58ef0d367ac2c4e35600172570ae3116bdd7d10c5e189012822c4ad5c1f844c4cd75b6059c4e00171ae12184e08fb1fc4c0001282269b8940031e690650bdb2dc480014a2936dd88c003676cc0ff11000, 0x616d902d2e6c50b9c45e2563cc171390cc4cbc2e897b5e573ee82e70002845033668a84f140005dabb90993961b89c005c90b622d7d6275c4bb509b56c4acd98f6242fa5f195b560017270a0a261484d7bafa07e11199b48, 0x600c9c106290bcd4cbd000b938502c8d05d18a400213424d1313800116d5996213424bd5ab000c28b86e4dca116bdd7d2e60b6d5b138d15ce0fc223616900941135723f899ad5d13bcbcae7dd06ac0030a2e15c7726e52e5, 0x613881830d01fa2ddb4369c4c2298caeb246da800614b92b95b48006d0da5b52936d00030a30961200135a6a6ce9a800614b92ba315800c3e09715000b93851733565ca3f1852f75f4cb1a321342589cee3455fe270be17a, 0x5de2d99aae8610c247e1da001851843080017270a03f162ba174000c3d875a7b5cc4cc6d77966084c6177800ba2d71ae00069ec6420167630d3c000d565c2d9353646d42d5b3e2c16ec05b50005c6647160001aacb85b35a, 0x2778797705ec4cdadae000b9222c132f96b4095a78005df85f0c0fc5de000ed23e16ccb9878d5248bb1a3b1d6dca51a331c324bbc0032e61ea4c9db5463648d760006b4d67156165f0bad7982024772f0e62b5d8daae81da, 0x1aa3f06a3086d2db1b762d5283597105f5f18b979dcd622109a335e0462d9743016c65df170005c6644bbb112ee0030c8a1140cf7170005c24e31680047abbdb50005df85b0fb4fc54111ac32e61e179ae3555de0014985d, 0xc3e17b11b6b6598831762fc64da44ee265e4c444fdcdc660031062ec5ebff0f85e11616dab36b61f899772edc6044318af05e573319000b92bc979000658d18ede3100187c2f13b63ad54880255ff8c00061460b8bc00619, 0xc740030a30ac720030ce371fa3f31ae20c70d206a85f0badbb1b80069e0931c000c32c21b488b1158d71062e65c28051636c6e001a2b441398d8002e45c58d31a8005c6b848663400187c2f62368cd78bd36a0898cf19800, 0x6a0d3714e3c622774ecb42658d004e3006185e192b0000185185b0c1a2c30002e123f8f00062a6a0d351f63b0018cf10e1fc6ecb9a46392f4d5b15369c758a5ae83f6a0d351f63a00188068b6e6d8d57168d33bcc45795cd, 0xc72c00103530b2d81af63d65f8ff20b59c7e001796403b64e986e41000bc8edb0dc7c48445aeec800031e3113ba7671f3401162731ae171a78fc005c95e38f80061c64b74188dd1c5b8f4005ccb9abc06988b6d2c9400349, 0x6dcc9c9e111636c00005c95ecbd80061fc4188711633c741105ab64c738ed7fe2f328c00103530b2cbdb035ec7b8fd73b282f8d04bc32a64070d738006183457389c682b9c0061fc74111b2621c458805ae3bc5ebfcca633, 0x5ce2297b622086c0197348c54091ac35ac7878188ae7000229b4e37c3e1782eb6e6d8a502fe2dc6abb44fe3e5d2cf2e59d9600bff150246b4c000036e528c018797c654ca1800002f870993b2a000db94a16621ec0180000, 0x1859712ed1ac28979dcbb987658fb58000b9f0b6195f0d63170d5c46d199635e6d78cc1fe265e6da9a636366ac44bb80fb9ac7c6b00f000c270c2124278db1980065cd219461a3bcd69ac8206b00031e1e0622ca00061f, 0x23e002e4e145c2b94450225f4c0c12b5a23e78176e3d00003f0eae7c2d8657c62e1aac2711b46658d79b5821c66ba31363a5e6d8d889770477358f8d6c760030b358c68b906b0fd63f85f1e0d5608db86a63a00185182304, 0x5dabc40063d23f8fc2d88a6ac0898e2f1326bc4002e15c6cb9a421269f8f48fe3f114d58862f15c42d3208005c98f48f88a6acbc45a63f001852e4ae65f4bdc5902569cd981faf1001726e52e15f2bc412dce6b447cf02ed, 0x5c4bb717b5913e7671f63f0017270a08b0bed3d72af95fec142f36e5261749db6b5cd8984eb1b5d244487b2760a002e4a125e222c2fb4f5f2bfc2f17b6dca4d9e17c656c9ce1af1000b8571a125e2bfcbdb1d0babc08617d, 0xbadb9b605fc5a359712f100187c2f0d4140db98785f278359712f10019070f85e5e2c3d82e3fc4059f2105b6d78c1776342798998fe2f24859c003695d2277210002ce5997716700187c2f05d114db9aab695ec4f012820, 0x6a048f1d8d663cc6400194222caf1d800c3228719b3669400173e1601f8771db2e691869941de424b89a532c0b8ca0002f1c2d8e997212141861820a1685872e8305c4cb89768a25c4002e8b5b60a00320e1f0bc59d78e20, 0x324b9c0035568e8fb1e2fec40c259789c68276576b4f5d648d8d9666309a82019265cda58e0d25ce00173e165f186ee5b19c4187b1100f16a03c002e7c2d865940b66ced905ab4a5e6baf0e5d0ba389988b192ee766e6b1f, 0xc3ad5410328000baf0ddcbc2d865739225d800184a3e5ce3406ab2e6762d93509c69ac4091aebc3e0957380047d8f3102e75d82d93534968c1698ce1d24609575ae7000c618d9396320011f2fe68edb9738b665ca51a331c, 0xc3c00007b64c5870887b2b630446ea000c2d8670d80f16f7357c0b66c972f0e5d0ba374ae9dd4c6d89b16301c6ad29812fb5d64417631e1aaca311b500018b984e191aad19af32cc622d858a125dec1987af169808c9daf8, 0x46d357edd463c49091922636768001da47cbbf0f6165d6bcc925cb3b2bb588e195ce3f1b4b19084cb9a30d51a8a51b71240007691f2efc3d85979dcbc32b9d759244d42d5a6b4668e48d8cb1900187f1534969a1793532e, 0x6d2c442132c0b4171b736dc52170001dac3772f0b6195f18b86ab09c46d19af36b5d1899b19776b008ee6afb6518d9738001fa359b4b1f04608c0061bb97872e8616c3203c5b8b6c6ad93165d1603899a80fcc5d8a1b4aeb, 0x5de0030b3695e78f84f2e7000d9db30b13b40030b2f8c37866e5e1cba076973b2e690c1450e1a140848ef6265c4c271034a61acb02e2e85d77357db06c52c58b313947cc5daab4b24048000309c302c45b35d5d60007e8a2, 0x821117c84100185b0caef6323f1841da16acb8508a06878dae68a216a0018ce16c32c27101da080c64002efc2cda5738fd16772f0e5cdba0c4598305c5ac6400616c3235717309c40768203695ce3f4695cbb9adad88e26, 0xc4388859369116089942fd3bc6497aaf25e17317c800690cb9713196500030bb08c7b8db0b213142289a15cd6320005a8416918a9972ef1140931c3695c4d68591e0670be400620114c0197348c660931c11f5de002e4a6a, 0x187c2f62316a0005ae1f0838df1caef5f217980621c442cb0bb6911616f1ab6b660bff17e265dcbb59c30f220bc2e61c35e4d058e00b6798c0ed80b00084cbeb3c5e0ca99c000c54089aa3300002d420aefc3ecb9a42f9, 0x17b102ef0861742235f6a0001b43050b270db5b4b0018770f92067002c2134a00048005a6bc2d8d45a33865cd219461a3bcce00061bb9670d7cb586d78999c0005f385b0f85e5f20030c8d55f2003118b5c2d8646a9c3, 0x114179b5e20c5cd71982ffc5f89976a132facf17832a0b6001b488ac418bb0f85e0b6c3dae36e278bb976b665fe441785ccc58cc5ae0002488f49135463648db30006d222b1062e276d717562f606b891eb5c00185181b03, 0xc6d750000426d22d30ea6bc318645961661ccb42f85d0bc3449daf261f735a2b305fe5f194b27326d7000619c2c09b1530766000005a6b6c78dd77b002fb8e7108425d0da5b28b265400005a6bc6a16c5a17d000da70f85b, 0x169ada431cc3f8dd7785e600bfdaa62138408195af06981097983fc84cbc8797c61e43c005cbc3989ae85d1c4400194b27326d70000426d22d30eb5cba98587e309c6d73579b43142bcc0005f0bcdb82ee205e4352e6e39, 0xc60d2005e3504cd3f1db0147a64d8e63f0001071be30690cb97780b084d3db49de16434596e3b000be71463000002d359c3c2d87da817d6541097985fc58da578e4213ad718fe3e67809b112ff21e5f090b0f63644714000, 0x608da4200425d4b89820001642d1822fb60d8f1820004d6d21971de61cba8200246d38585a619142279a1345b9b91c0034765a77b23000c898db22800610c271c8fcc880031fdcdc3790c0000b1f82d30b63fc8200020e37, 0x1698d5a7e161f8bf98310e47cc73238006089ada432e3bc8f58e19321cc3b0bb086d38d8212e45e0288126165c80005a3015c8c08130fcc2cc380026b65d91d8230e424b8978842c2cda71f0fd1f972d7db06c78c100026b, 0xc9070f2530f2cc4ed74b472f276d8e64800064cbcb022f20009000b670109b4e16c3270d7ce49c940005089e6799240034a016ce0213691699070ddcb4d6be30e5d06978997db4865d91b19ae9c8e4e7240005c8c1135b48, 0x5cc3447e30a5f484f13b455eacf84e2941a64301282660ecac002e15c6bff123482f8cac2290c62243000120114d59ab00024003f1b8b708b8d72580069402d35e165f186d9c619b97870215d06d2d2c5a641c4d90d7de45, 0xc8427d7ab3d000cad963462405e8ee300690ccc001205df92f1ce1f16acb9a4356c54da57b0d16578a5aeb6d07e34da6e3547ad3d958006acbd9b4920c5592f1cb496dcd55740d304877b1ab30656cf44e3336560030a5c9, 0x114da71f09fc9c002e55ce2eebc0ca1c266ebf5a700ec9a001b262201f8b09061fc4d8f19cb1f0bca51af3390004930f23dc3c0019634624187d77b2e61e1798035e6d58c9b489d5d44ecb336e67a17f26000c6ada71030d, 0x19402165300193f28651ca4001358452419440000b01f9400064dc9e00199b2bc999340032c68d92f1c920c3e03f260450898d5b261e6bcbff1785e672bb44f9ddc2eda46808a676d4f1089c040d6b26e4ec9800090640, 0xc10e1af9c618b9b5e55c36ce2e5842c4cda57d8b4cac00020e37c60d231500bca8d51a7a3dcaa00135e35168ca1a432ec2ec20ef63614585812621c5587d09a3d63864d783543258a5aeb3a07e2719be5400194b29e53, 0xc598d72ce5a65f96f2e0006ac5f1b4b291a796c0061fc98d7999844cb40031ab565ec165b46265da84da6b2ccb2001b48d313ec7f1f1d969a0030fe2ac3d895a6a3d3b847c8f800c439632c0005ecbe0456580019432b657, 0xcc7990006441ed98c006586941af31000cc038730800c8838470800cb185f0c619c8385b2ee4ccbd97f300001a234db736dcbf97c00644c5397c00635c7e03f26e51cbc0009065ccba00325e1fc9a1100784523f8bd7fb64, 0x849af1ab48168ca17ea3dcd400005a6b47a8f980b1f6b42d315369c2c1086b328cd200005a6bc6f97b180b4690cbb0bb69c8a109711decd00032864dcad8d59c0b42faca1a4122cce00005a6bccc001a565810599400660, 0xc439b08719262b9bb3910dce600182b26bae16737b49ce19c5b1dd2ba79c8006441639c400644bab9c000644bad9bc00644cdb9b8003176240fc4e337cda0032266bcd80031ae20c42bc0e12fd1a6345b6b6ec539ac0000b, 0x68ed389c82061ad64eeb4e00192f1c920c3f8a42f33bcee003220d0cec0004f8d36599d40000f6c98b31ae4c672d3576e74000d2ae59d963f872e8338c6b9750980b0825f45a304690ca32a6176d38ab348243bcc9735324, 0xb97888bbaed3b2c7f39b0f0881070f32fce992d9b675c98bfd7c88ac2ec9710e6ccec6533be786a6cdc0700e000480078455db87c22364c598d5a708a6d227c69e3e63e7673c00024003c22aedc3e111b262cc42bc177194, 0x801699432d3bccc80032e69077cbb800694ce31a80e2ee11326b630179c45a61701c000073386c8cc93566861f73339977000d299c00e684d0d0930f0881070f00fc9793317affc58ce73a08acd99033c00e000d299c635, 0x168c11a43282ee84f0bb693c0090ef23dce79ab10af26aecc8c990ec3870992312ba19c886b120019104e67300002d35e5ec6e2d318369cd4cc8c935300172f0de68c54781ad35747ad0c0000b0849acc9e545e0cb9a430e, 0xcfe00326b436a79a33d62acf684d8ab5a6939f0ef67d6699f800660ce39f400660ce79f00063c3c009976e7b00193405e5ec6e2d318369cf210b3d00069193405b04c6ac485a1226519e40034a01cce31ae4d61e02cbee68, 0xc8ba1c00684d0ba180034acb0d2f42800ccda10005cbc39a0c00650169a0800650ccb9932b666cc398821338cce5f73408a61e039a4654cd4780bb82266464c87324cd99ff4032633e6e5c0e810019833b680000cb9a467e, 0x28add348000cc02874780042484f43e8e00002d358b4164d211f23d60da3400684691a300068465da2c006506d22d321e87c8395b333025fc64f446893bcd2345000386be725655d120019730f3865998e2e93b7a2000660, 0x2d9c0426d385b2509ec8eba749800cc1961a564d0179173461b67172f0e042ba0da5a58b4c838997db142cd9cd74e332f2cb8e1af9276c7197b663b79c5aab4c041a4800658694c9990059040d5748800cc59973215c, 0xcc470f45e8cd1ba38bde8f3bcba58b139d21a474ae966466e4cfb81d2e001a5658041a5800684d29a540064d01786d9c5cbc3810ae8369d0a2d320e26c86bef43e92628c3d8be7cc95a4f19e7d690ba5979de273a01a9694, 0x6aba59909b933ee074f000386be593e9d001a134469c001a1187e9b001a131be9a0019430b65ed302d34cb69085a6400650c619534c800cbb9334c000d02da74165ec3772f41dd0d0d89b4564832590f43e16ccb9932be61, 0xd09a4b4b800caf987315abb5d99332e816d3a2b4165ec8792343992d2ec7349e8dd37a717c93bd3a44092355d2cc84dc99f703a0400657cc398b32665d03a5db4e8ad33a0b4d643c91a4f43992d17a6f4e2f9277a7488124, 0xc6ace05a6686a65f445328426c11a466aca88f715646244778f01936079b1921395e59bb0e5d0ce46bf51ea4000d2b2c6600cba88ccb7cd46003220ddd44003220eed4200170ae320a414006586940ff50000d08d334f800, 0xc7f90f19e16c3792325693c8aba450dcbc38c11a468d273740ef34b5fd898c917b62da4753317ce2cbf3b352040c8f519afd4e001a5658cc1a843d153d4ba980034acb198032ea2282dc3528006959633000b4d7a843d042, 0x17a9f543691699071fe43c2d86f22e92b97873535d06978997db162cd9cc50ae966acb8bce71386be5a4b1c6ccc9c100105fc44190ea335e0400064d01610b5233865c5f754000cc1961a564d017a843d30fd48da45a641, 0xf4e2754800b5b6ad6e6a8001981a5010ccc03c9064bcbb93022844d4e47db2e2f5ff8b33a339114bbb362f0cf04409080e6319cf53313020001a535301f9372e84408a10f0f3645ff8b0ca2f0d4e00330658695a843d64d, 0xc057cf01df5c0976f03e09bf182d57aa6bf544e99aca5a943ee3abac180030654abf400304d4dbf0002f05f8bf576c005d8bfd766efddebb2002eddd9bb2002e4e14728e500034ad4598c41065d53aa800644d53aa4000ee, 0xbff766f9602be780efae04bb77df03dbdc137e16660b55ea9adf5bfbf54cd66ad4aa971d592baa1faac005bcb7b7e6de8005bab7ae05f90017defcdf7001963306aaa0aac6fdd93a74ada7bd3eb20a929bdd8be17feecdf2, 0x8d476800660695a9ced65ec9b9772604408a92db2e1ec5895f17affce8ce4452ed5dd9b33c64e2427fcf6b0d90c76f56800c88768ed000b7f6f96eeac001963306aaa0aac6fdd93a753e56e60ca155555229aa6f762f7df0, 0xb9787005a6b4a410932dd06d2d2c7ee26c87916466415f6ba7571da000b00b314f2c30db57000580848fca0e919230001dac978dc05a6b3b40033065e581a9ced6ad4d62d31836965cd202166ac8d951991a937c9f5471c2, 0xa22a6b57800cc0d2b2c4f9d501eb31ea1104e5355eaaa0aac6fdd93a7583285555548a6a7ad08a3eacaec5efbe17feecdf2c057cf01df5c0976efbe07b7b7e1662a6b7dab2dfd133b583000660695960ed616c364819c648, 0xd6a002e4e14724e4800579af03875a00055eababceb3000abd53561d64002e25e05a976696eb1001702e0ac3d60002c9ac0b217ee9d29f5bb4228fd44565762f85ffbb37cb015f3c077d7025dbc0f7e153513a66b28ed2d9, 0x69598005a6b580d4d29244c2d86d9c5cbc3810ae83696963f47e626c86bef22eb85d2848f31f98f9ae0002c02cc53ca1422d70002f85f3be5adc00660695961576b3d681adc8eb6001981a5658bb15869ba97d67ad035b92, 0x1698c1b4b2e69010b35646ca8cc8cd6be175afc0053caa7ae75dd94b26ac75e6bdd7c00164acab55af4001c2d76ac6d528336116f5e000385aead4a8336116f5d800592b2ad4eba000b035ceb90007093e9a98b1ae400658, 0xd86000cc9b96fbb0c002a053f702e0accd84000e12db5146ea2ec5d00002d35b4865cc118fe3c3c0bb4210266d2bdb0b0fc13cc3b0c8a1613b036080067f8a5b6b5d5d0cd8212e921c4e58e6c000002d35eb8c9197b1baef, 0x54a9c522ce3d92002a0299d89b1b63ec800002d35d409f29154cd53594965424e1d8e002866c5d894f2a9eb9d77652c9ab1d79af763000aaf4314cec5000d2952d368bb6c6d8582d7350b615380cbb0f62000d4598c416c3, 0x708dd2d5a1eb25419b08d7b44005c7b91b3f68000c89b3f67800b92bdd7d0fa10e701bf6cf001913666cdd9c002d55a90f46bdbe6cd0016aad48eed98000cd199a71b2c002a501748530289d93b280000b6705f72a26b, 0xcc6229c6621105b4c006d2c9bb480064b01f87c220456c98d48fe2c5ff8bf69674cb396997e5bda400325e1f08803c2291fc5ebfdb262cc6a229ab621c98ce44166c5dabbb3c12161a27f0bea2cc6e3369000b93851c638c, 0x6bc77314e2f6d1898218006acda407920c3e111b262c08b8d69b867426cd9961e979c34ee59d963ecd8005c979cf380061fa694de8fad5b5f6b36900b0838df18348da62d31ab30085a8b31af671820b6a000c3f85db4ea2, 0x5beb24b31392c85521d26868ecb4ef3ce000cd8058426649af1ab48168ca17ea3d66c000079203b987c4508b65cbc02262c6c8cd80004366677000120c3e111b200f08b92f1cb565eccd976e22c7c84979636086cb586346, 0xc73858efe3604cc1c510004d6d21972c95bf8d45a617610ca0ef23dc6c28b0b0245e59517edcc5e0648e11b0382cb548a838dc288003044d6d21973ce5c991db48425c4c6572000690cb89cbce4b0d1d969de79c001a432e, 0x61ecd4b336607ec6d7fb65222644c88005c6d8194991322000512f3084da45a26b592b7f0b0d51f8349b5ae7b978997de4961e5989dae92f28010831c3b6d1d342589223480026b65cd21720a2084da5748b442484c4f345, 0x6d38745a2f30bb8630cb3013b8597fe2fc7c17c2f5cd6dccfd49b6bc4cbf1ae17c222c3c2e800144bcc2161d6d29ac6905f5e2179b72930badaf100b21a99084ee39c7ccf2e589cc4c644ef2ff2f8ca5939930ba0017b61d, 0x328cdd9689cceed794a2915073682e800c2972420e311a6b94452fa0898942d9c25fa76d8693a242bb82d8005fec786b05b000084058210009ac5105dc6a2d1b485bc2d8e9ac62e1ad8d31031f0438f18182100028935842, 0x6d227c69e3e63e7642180004248007845c3e11325e1ec5ece576affc6a1773c32c3ba27dad3596d2080456210ba0001092001e1170f844c9787b17b395dabfdb262cc6b8e564adf45e8f3271d963f9d70bb691158857805b, 0xb94b8589b4122173ee831aba24e069000b877116f8a20000849061f086bbd95b46658ccd9730f0bcc01af36ac64da44eaea276599b733d0be10c00021c978e49061f01e114226356c98b021e1e5ff8bd9caed0bad1b3588a, 0x88d258c14101ed93160450cf422134f12fc9180d1df3be0018fe3572c7222490a740201cf9066faed0570cc8f277c0010620b6b0830005c2464ee80025c315ee92e0002c01e0d4078000438fa1a84e0005c9c28e346a000, 0x7ba819089df31095ed181a52666e7b520574898734fa7b04a88194d740201cf9062384be221df000b849792f000b848e11c000b85719032060017092a2540014988073eec083293000ec5d010a526001719883100009061f, 0xc978e69a1dcc9803d95845c6a111b262cc3d8bd9caed5ff9e3271d963e34f0b8dd6d222b10af032816d9b89c6680f09c677693872e85d1ba574eeadd61a575d7712163050596a9161b8811e0b50874216ad0d9b473ceeca5, 0x138348a08431baf771032d25c77cd8e21c39742e8dd2ba7756eb5d70cf4216a8a252666e7b52057439a7d3d825440c8c14d740201cf9062384be2214d000b848c11800187c220350f93c503000a5428a9badfa584830f867, 0x760f04cd9805173da904455745293011c9f50852618000168d6bd9bb60208db3c14220029b920c3f4a96fd2c3b993195844c978797fe2f6739e007845c6ad93162edc9c7658f8d36d2229771216314d178639c2e6502db37, 0x5bf4b0219dcc9848007b2b08b8d70f8446c98b325e1ec5ece576affcf1938ecb1f1a78e69bd34c2e375b488ac40bb890af032816d96b1866e2706914125c77c51067c42cd01e2914799dc9c20629a46a5825a3634216ad0d, 0xbae6c51e11a88d2c12d2112a6d245ab3b61a600db106b316b2a92095b8b5d45a6033ce5e899c848d2a936c42498b927b53d5cea68e4ca016a002ec573aed4dd4b2e7000b555453d5c80029550d57452a7d4214989300052a, 0xa54b7e961dcc98cac2264bc3cbff17b39cf003c22e356c98b176e4e3b2c7c69b69114bb890b185e06502db2d5238871ce1766e2733b8a2a6e19e9a0dd270cd01e043c40348a092e3be818a6d085ab872e85d1ba574eeadd6, 0xbaa484e11940b77598c33765a27148b341a59dca0dd72700f0971df362818a691a9611192d2112a62d42a083036202228d436c41acc5acaa4b5d3019e1c144d2324c5c93da9ed7d336a68d30e8a7cdedfc8760a80009061f, 0xc3d8b17fe2f672bb42a66b114da46989f63f8f8ec85400048007d2a5bf4b0ee64c6561170f844c9787b17b395dabfdb262cc6b8e69b8670874216a8a2a699e11e64ec38766e831fba374869dd3c2eda46e88ac41885772f0, 0x372600001cf45c7760c9d82ec269f621ca274316b94d0006201a3b223400170ae301803000633c40c270c08a0818597c3471421699e0d5c52bad3536766e109710b50014a96fd2c01e48325e1fc727732632b08a1131ab64, 0x3b0844002e12584b0003013be81ad8db07ec3d8ef800016b713128b95e6991a81db5ae307b20600002cc02dc4c4a2cef9cf8f25c0b8dad3be001719702e000005adc4c4a2e579a646a6e6d69df0016bed8a3534c002d8db0, 0x2de760bb09a422fb0e3a1c79677c29176000ba8b74196320017196e2dc00170ae3208ba80050da5428a965080169ace1b486034de9a3233325358232e424ba4b361d3bcb8b60bb2890870ef92c0a50e908a0249800260c92, 0xb636c0ae0f6104dc4e3800a5428805a6b386d219761a3bc2805ae1d6134b30cd371bf4d032938c44285096205c4172e6b16608ba49cb47c58c057f17b21d872e85d1d83422868595d6d4993020646030ccb1423453526319, 0xa40938a52b546b0d6229063be0016b80b386c1135b4865d868ef0a016a849749663b08b8eeda38748c8ec0005ae02ce1b044d6d219761a3bc2805aa125d2599b4ae26138650312c5050ead18f07b83cdedc0234c474ec000, 0x6138805aafe5d2b8ae885cc3a438bd9662c84e580dcd0cad1d8b1384d05d997b555d0bad0d82062ec80a09c75b8b5d3128b3b06212b834b462adb811b25854cefd978d66d9e1c6e0ac46c005085b884974966404f2cf44f6, 0x2ec002d8db03003d84137d218002e4e145f4b99a23455ea22d728fc1a2c299f09c52834c8602504cc1c128000a802f161c3d829ada432e6094a96fd2c0874216a8a2a1b4d29be165f186f0c8df14386b0e622140848ef5d0, 0xb636c0c00f6104df4c00006d387e842d7b46760efc6e18a149be1d800187c3e2036f8f10628808b4ec1e51272e1480ef800a10b5db4e1f25d1b83e203788201d83ca20c265b89d8000d21411ff4af3c23d2319612be3c9d2, 0x6680f0862dc5ae98945976b46600b72ea3106bce943a87165cad11b0014216e2313a43160221a9ed4813c9a456a81e34c1820c7480047a8f32c2579d23a400196a13a6f4d30b8ddc3e19eeb80c332c54f489c6680fda49d8, 0xa802d359c3690cb98262ca54b7e96043a10b545150da694df6091bc3e19f1baefc558e73db016b4c905a0243bc48b0bb695fb885790251ba1089c61c426c9735dd021c648e0dd1ba4cb6e9a91bab75b36dd70186658a89c, 0x169ada410fc2cd63170425e6da45a2fb6045e4872e921e0018e00b4d786f1baef2b4d217fb00384bc9780426d38f84e95a00186f0f80b4d78a9aa05eca8cbb1c34f5e4778ad0000a802d359c369046ee5b57c378a88d800, 0x580b06ca1800014aa86aba3493ea2ba772b40002a00bc5846cad62221e5db0fe2a6a817b2a04204cda5808b423600005a6bc2c5db2a32e085869b4a12c8eba4bb000c2d86405b58c5c354213691699257db015d85d80031c, 0x1aa70f24b0f276dba489558324d88547a50a31ad1bf40343cdf81068305c0b9daf26c0029bd3433270c2a00b4d74a96fd2c0874216a8a2a1a5bd8cc9126d1e942d13b469c8d795a5c93da9ed59534a5a9f2b6a9c600ad000, 0xa802d35e191aa70f24b0fc5cbecaad0db9673e952dfa5810e842d7276db9b5d371be289428c6a26fa9391c820c3cdf43f42144180050db9673e952dfa5810e842d57e0419ed9439ed4815d1f52e0a267d4944ee41800619, 0x1bf8b86adcbc44c271036b6b0109798236d38757db016057372486561e4e0b3110276ba5b71793b684193b476aa9a01034c6a4c841f99965e4308d17846eb716ba62628569d913639f2f8834af512156d7dad7183d811800, 0x26c46c0018a068ec8850000a802d35e2c2379a5a41c304787f1baef0bcbff17b6bc4c5f4212f30beda578e4265227490b3c6365f088b0f0460002a00b4d78b08de6969070e952dfa5810e842d51454369a537c2cbe30de19, 0x16b5411b2a38785b0c8d56d786ee5e266b010b0ed345f14dc32e2e612bcdb48b44d6d8d7432f142c3d7d9665d25e5938df6ccd241031c3b6bf888321332431312d75b8c191b93b6a4841b709cb9ac50511386ca9a0ad3b2, 0x6d78997435865ed25b28425e62844e2686d3875878b40ca081b32fbb9a4e0b313b628ba5b7179420c71939db5fcc19a9110642664862375b8b5d3110a2b446ce7cbe20d2bd44855b5f6b5c60f620c002952dfa5810e84054, 0x2cc59197b103bd8989c8d05fcc19b6b522f64391f02064cc8ccc80c2184298a2d729a8189628287568d010f0832fa04d03f00015005a6b046d8e952dfa5810e842d51454369a537386cab0b2f8c378646fe2e1ab72d84e20, 0x20cd201f842c6a2d30bb086502c51eb655fa100c99925e008c000230a802d359066b6d21973046c74a96fd2c0874216a8a2a1b4d29bb69c3abd85a06507f8d5983654d02c984e205df8cc6ee16c36ba49c0a1c3572ee6e47, 0x784e196a910474342a5089eaae828cb09e27740cb701dd6a55a593b281d47494e6de2680012c504146d4b701861440009fc2eb54e3a095b9235300aeb5f6b5c60820a80012bdaab520c8549536e00fc000540169ac11b63, 0xc98cbb10e35088d9312e2c63d8bf35994672d3976e4e5dc8f0909d9c3844186b1863f7404f9dbba385d96b371baa444e3346279dd9d83c2820fc4d1cf3ff2c2d512c0a224dee88b0014de9a141a542884fe171bacdc4e334, 0x607872e8305ba574eeadd6bae664063151342884e334078a4760a824af3c1655085aa4316e26291a81c4cdafb5ae30410990005b8ffdaab5224c3d37c134002952dfa58cd8118a2a1b4d29b80f24192cee61f0ce22845e39, 0x3c18a9925370cf4d06e823ba574eeadd6bae6644cdaab53b34770990014341188b01610b1a8b4c2ec229bd341ba9ada432e65077b1b61ac2d87e952dfa5819f2a336cd46499685ac42bc8f0193c54c918212242643b36e69, 0x162d31ab30132002952dfa58cd84580b0859a935e353242d30bb08132d8db28b11160004580b4d6d2197042c6a2d1941deca94a96fd2c66d9a8c932d0b4bc8c9e69607872e8305c3585b0fb0860848b0be3642643b10e6d, 0x2db48b4c6abdb0e91b06f421d92d5a125b8f43cb2360012c8aab556a43d1af6f846c0061d6d38670b099082110833641320030eb6901e483259dcc59931970450898d70f0d3c5ec7d9caed3b227f1f106000cb9a41dc, 0x4d6cbb0d0b4c6a3757b61d0ca08e952dfa594376628245c46c9b14da103bca6800a1a08f6622ea6f4d0cc80b116da45a6354d63757b61d0cb4a96f8a29e03386a136a113d472aba56964eca072350deca68005aa43103136, 0x16c105a26bc6acb9a43636b62c41e365164bbf19e16c36ba450e1ab9791c9cb2f3bc3417f3066dad48c917b47c0819332333253766a8245c46c9b5089eaae95a593b281d4749a86f60f000537a686640588b6d2ba723dcb]
private def sub_c_0_1 : List Nat := [0xb97872e830561c4397b6161428fb6017ba6f4d06ee1d0ca08e86b5264c0819194d333b354125745c4da844f5574ad2c9d940ea3a4d437b16200045af6078d91b0ae80780029bd341ba22d7b61d0cada411d2a5bf4b05150d, 0x5d25982cb2f5d0c5ca09de2ec4e5a3a68b97872e830561c8fb6050d50495d174f05954216aa0638e334000cd0ac35066800a54b7e9608b07841805a6b690cbb16369168c04f06363bd8d41361bc445d9822125d24e5a3a68, 0xc6ac05973483c009b1b616c3684850e225d2c58b30b10b2cbd74317282336d55a9d9854c3d370078002950a2116bda9a537c3a1946e8b119a0f16fd2c20c02d35b486d22d31ae2c60209b0de2265c7830b0a162cc131b212, 0xd9ca09170995aa4311bcd8512156d65af7183d811800c894227aaba56964eca0751d26a1bd8990007732608b0014a96fd2c116da44c83c6138e47e03c0014d045af6a6f87432b690474a96fd2c1ba0f08300b6082d135e2c, 0xc7ccf04e35c04d8897f9912f808c0005fc5b8d4beaedcea2c400644a68bda9be1d0cada46e83c38608e9550dc978b86a8fd16602d77b6bc938d70db0f5e772f132fb6cc5989dae96dc5e58e3273b6bf98335522008190999, 0xc2d8d59805e5e617d7fe2f6d6275ae626678bf0be11161e08c0052a5bf4b01e1c311602c118422fb85b0db581ab72db5e260460032252a5bf4b01e1c311602db4e1d0478582f36b6a02c45a0b20825f5955d4c599084eb01, 0x1ba9ad97348c34280ef0b5c3a1949c03c00070d7c826241931af61f66611013000c8802d359c304771a950a2a694ddb5e28c338dc6eaf8c3772f133580858749c06504c002952df0794b0e188b0169ac11e17c318af0c8b4, 0xb8d4a851534a6e03f25e5a65611022b6465ed271ae2cc54c7b17e5b672bb5a688ac42bc0329946bec306e9380be0032261f04771a950a2a694df0bb691ba22b108652701780064404c08ee352a1454d29be165f04830c80b, 0x114c357766b2439e01180065cccc4e000c880f02f61f04c08ee352a1454d29b80b0822d1a4635084cc17b0dd0ca4e011800c8809811dc6a5428a9a537c3e17c058416901785a635084cc17b0dd0ca4e02f800c8987c13023, 0xb501782f800c880f02f000c29726ff2f75f43b83d38b078000118260795015e2b89f409800023a68a99552e707800011ad35af47c13000c880981e61f0bc17c1180fc96270220456c98d71611f63d8bf2ce4c672bb5a689f, 0x19a2014da9c759580290b50015569f2b519a0008a12787e2d4002e12b22cc0045fa233dc93d099ecad4590004ae7fd4147916200339b34ce2d944d6ce91a95c4e800c884304e000a1026410ece1320029bd34d4545010da5, 0x2458848312c505b38218c5808f9d18843000bc9e61278b5258b71060002a41937c1ec003220a915200062bf46f8148195a3b3e3406e800c883e86800004d44e9bd34c2fa89b48238f24b0974181642cc8291c3d22d67b3cc, 0x3bcbc811303c3974182e7bcd464d8fe1fc5585f10b32384c109110e32595012a13cdd9c992537a69a88cc89c512df482b712e017c86b15c8ca44e0aef0467a5e604322849d6e44080c8d021800a6f4d30bea26e2f308a199, 0xc6f8c1a462a65cda411303cf79a8c9b24c3e22b10b32384c102132824477887192ca809509e6e5e5872e8672332df482b71c8ca44e0adf13810e2f8b224eb7284d0804210c006d40838df1800bc7e2d1b488a65cd2021328, 0x64870b3910d62b9cd9a6716ca17e9bd34d446644cad513898b6a28940e2c44e8215b8d2716e4652270577adf04c2d4c40dd8dc3dacfecfb461f1d887f086f28791e97ee10c006441e43c800537a6802f1f8b4c2fa8b6a041, 0x5deb7c13023d8610ce796e8a68d03fcaf97e3142937c086003108dd1ed1bacfa03d9f68c3f8000161071be30690cbb1f8b46d208981e7bcd464d8f842ca8229941de04abcb0e5d060acc8c961760843909e1f2458873762a, 0x2c20e37c60d219763f168da411303cf79a8c9b1f085950453283bc0957961cba0c1599192c2ec1087213c3e48b10e6ec54c90e167221ac5739b34ce2d942fd37a69a88cc8995aa271316d451281c5889d693919489c1, 0x52284f0e66eba0c1716e7221a6658ae736699c5b2b490b217c4cad513898944a075b8274108b10861485a9881ba3da5182500144e9bd34332c0f0bea204673cb74530fe8d2578c525cdf2020b20a44527b0cd536a72b0052, 0xd9854db804300003f0fe4d088d93160455e18808fb56c485e9b48d10820036a61f5be09a9a5370161071baefc60cb9a4304c558fc5a6176d3a882108a0459ab2a328c42c0d99193382438c91de2459ece131f64991812af2, 0x1272901aa933bb14c5944576006c5a8005c66d459000c8821c7d1636e42740047939e5ba584460fe264002e331e1fc0064438e1ec006445b6b70e385f0014de9a6a228222a8a0430bb69ad405e0a4003222ca593ae83debd, 0x4c0a250390c1bb1e66d1cf23600322051218003220540a80032210620c000e3a6040f23483000c880fc6e800c39742e8dd2ba79c337dd708b8d44fe17c587658fe1f0bb420972d50be1ed04a60162264c40f67eb67c4eda3, 0x3bb29612a054b90a23c93226c00289cf956849c0012001f87c22364c581171ae4cc9647f17b395dad357f88acd8bbb3c121630c344fe17a6f4d032852d44504e1af032876d9be73676cd32061cba1744ecb1fa1147c2185d, 0x1665340012001f87c22364c581171ae4cc9647f17b395dad357f88acd8bbb3c121630c344fe17a6f4d03285204da88a0823386bc0ca1db66f9cd9db3465b9030e5d0ba27658f87b5ab4227ad1f0861749390c1ba91a6d1cf, 0x242c344fe17ce8c63201d963ebc0ca1db66f9cc69052a6f4d0a0b3b668cb548ea2c39742e8a3c385887106d45be098118b51ba26883054a113d48d84321849e88cda94a4d9231dd032814ad94d7392901d09a00008e8fc28, 0xa6f4d0a0e21d44cd06ee1cba1746e95d3ce19beeb89a2fcced96a91479b516f82320c1528411b08643288cda94a4d8ee81940a56ca6b9c9480e80c80004b93407845c9787c2211fc5e1059caedc6abb9b262c5ff93336678, 0xbaecd29a09a2fd9d18c052a6e5075123c04c08c6e81939e5b8ffc53b536a88587f2a70940c80004b93407845c9787c2211fc5e1059caedc6abb9b262c5ff93336678242c344fe17ce8c63201d963ebc0ca1db66f9cc69052, 0x7b04300012c504f70628b520c003226cc16a002e45c710e150002e32ea0e800025c9787f2684401e1148faff6c98b317841672bb72666ccf1900ecb1f5e18d57712161a27f0b9943b6cdf398d2c43872e85d1ba574f3866f, 0xba1746e95d3ce19beeb9943b6cdf39e77692cd3101c31326212b8dda26918861cf3bb291ee035152e72cf91c52666e7b2ba44c3995acfa7b1354950dd000f826d44606a0e83f8b2828ec2229c833647201cf673eae87314a, 0x100b54830ddb5f6b1c666303e00325920c3e1100784523f8bd9cb64c598d7262ed69a229772ffcd99e090b18a694dca0b0d13f85f513e00cadc84405703ebc0883e104c1509b260c807658f91b5168256a8805b814811e1c, 0xaa467936c630ae002d1c6c1ea15c0053724003c22e4bc3e1108fe2f672bb71ab64c59931a688a5dcbff36678242c344fe17a69a8832b18282bc0ca1db65b9030e5d0ba27658f910c40f81b90880ae07df08260a81489b11b, 0x8992c0784523f8bd9caffc999e090b186c98b1769d963f8d58689fc2e650edb37ce634b0e5d0ba374ae9e70cdf75c86d37a685073bb49677a8b3a0238a73688583a0fe2c81a81f829114e401b239319b8b9f0ae54ecf8f2, 0x523a891e620da8b7c130231345f80c85da104b96a85f0f6825300b113344cc405739e776523dd06a2a5cb59f0d0e81e206903200170ae32121a4002d5c42201ce1050d2658343b90d0002acd5c5501a4f1bd30d20030fe4d, 0x66fa8b398d22820654492f0f6b5465bde03200012e4bc3f9342200f08a47d7fb64c598bc20b395db93336678c807658faf0c6abb890b0d13f85cca1db66f9cc69621c39742e8dd2ba79c337dd7ce8c6029537a685059a32d, 0xb5f6b3318827180940061f04a03f25e4d0881148fe2fcb99333a1c31140640c80004b92f0fe4d08803c2291fc5ebfdb262cc6bb529a537c41885781940839319ce6c5dabbb3c640243870ecb0d6317418f89f3b77470bb2d, 0xa6db10cd199a701480034aa6f4d351065333b384e6d05b6a2b68857000d2a8980b4d6ce0beb2e69064b236545b898945ec9a6f4d351065333b3b686d103209687ac9aab4294e546082b3ededbe53c14800540a8cb2c20800, 0xb321a044000d761775eda30d02000050aa22b64340006946bd6187ad436f420dabcc66e5c285d00144d52d5753354e9e6b9b2964f5dab1d7b42a88da3b36b642b800a2602d35b382facb9a4192c8d950295570aea9538a99, 0x13e003220e9138001a5057a26a96ca6b9a796014c884a8d545502d2b142004e05dab96547086b33f98cdcb81100001a55aab462216cab5a881b157578132384cfdb637a2144d382138003220f8134002bcd7854e264005a3, 0x563aeaa98e91d2001a51a8670ac55b07c407572d24f77e51616908d4f55123906cd66621de19f1d2001a50751386a289aa5a23af2a9a99a8ca80442b1b2b67d5cdc85bf6e04fdbd0836bb31882372e0c6e80010a268deb84, 0x1e4000528e1d675e675a751e4003220a514a000d019faf23a400057a26a94e10dd1d2a66a9ebbd7aac46e8006941d44e1a8a26a959c5465403a75eda3b32ae4790e9000d2aa32d2108b66db09fb7c106d5e63372e0c79000, 0x65cd2335192c8d9531be2c54a9c522d36d9615f650801bb64f5cd3caf8a66a354d540b4ac30e91e56b820dbe37aa784289aa70a5ebc8e10d6e082b80069402c213382fb95135884cc66e5665be51a990793810940ac364eb, 0x15d6ba2ae100001a5594b266a04e0756f615c0034a0162d1b4842c5abb935b382fad219412201d9ab162f0c2e1482bcf5a6f4d2846a20ca667672b2b2964cd409c0eadec2900069544c05a6b168da4213382fb85f3b35d, 0xa8c41a9e54259e418001c21f0a5abc2ae3409d63210600070b59d793409d6320f8000d2a9bd3404609b5106533343f672c95066c02bab29ea376a05465b8b3e85555a84a6f598f2000709532e755e9d84046452c682bb8dd, 0xd9f715542aaaf35e14b1090016bad5ed320c00005a6b084ce0beb2e6919a8c964638595164a83360ac883109532abd252767673a019833000b269e5425884268545b5b89c686109000a9152d3a9f2b3ee0dc053c42400540, 0xae0cc84d5323743138ec4066001a5057384b7145ad72163354dd76218b4d53025a8c6e967d425809f4d4c69236002e15c5d9e430006c521242c66a98212002854f756a42c006175b8b68832d3a5842552109001a8a95dc4, 0xaaaa60848006954e14b80b084ce0bee544d6cb9a466a325919382a4c59652c9d503501d54caaa75f478142b1d776715cd2d4cea4169ce5a42b687900069402db48425e0ce0bee6ac2f95135b2e69064b230f2d97a8832ece, 0x3bc4897900ec399cee83346979c5b2b490a40ce9c2a44e1b1b5f0f2236b6a9626752049e72828066001a500b4d699d482d3b5d6ae90884cc66e56d37d9ca28c93800c8828c51800a70a9085eca2133ded550556c46c0050a, 0xa2cb256555fa2aa5c6880069402d358426705f597348cd078335193c54c918fb32ca94f2a9eb959496542594b27384d407548a0a1d7852000d2805a6b65c649a46463279a5826cbc40c3068b6960610b60e356718f73462a, 0xcd4cc8e166842643b372f2044c0f0e5d0ce4d2e9b065a70668f0193649b072a646d91b296e20c0661494b8605335e6bc0e11d23cad75ab1086e731b812360014cd46540a25300411636f6df5171a2b0ed20f20017f952a99, 0xa70668f0193649b072a646a4341a912dc1080cc295ab4ae7fd412970c06e7319274949da3a8903dae4829000af35e0708e970249c0034a0179232f0b4c2e9af1be30690cb9b4842c7a7798212201d9cd9a6716ca22b10e2a, 0xa4281d302891622400026741ea4169860a0c240002573fea0a3d060000d288dcf90179232f0b4c2e9af1be30690cb9b4842c7a7798212201d9cd9a6716ca22b10e2acd4cc8e166842643b372f2044c0f0e5d0ce4d2e9b065, 0x7e4308610002066189b4239ba4513dcb48808a08a0005c66949b00056d3f09792f00002d35e176d2108143382faca18234865c7789162a01d9cd9a6716cad253d4589ba4b8978005c661497000b4faf493800121436962da, 0x6ca22b10af247ac0f0e5d06978a8e166842643b37672a2c49d019933c0c7d9207c624bbe86d069ee0084220b2291606127911af556d833d8ea253047300400005e416d21099c17dcd4cc8c926b690cb9941de65a70b1bc58, 0x21d87339d38cdd7419a19ace4d2f3892f6cb65282cf8d720095ada5d91b296e084a78a66a30410baa82df002000d28058b46d21099c17dcd4ccb2a1924d6d21973283bccb69c19ab29ae67ecf8a0b85d8212201d9cd9a671, 0x9c6b70198901634ce86802a2d45e6faca0f82b2d21af8b22ca2d05819ee180100069541805a6b16985db4842050ce0bee546519a03308a608d219766a3bc4891ed16c438a8f021366464cc91c25e4cb40730324e1959231f, 0x1698c1b484208f950290006954d805a6bc9197b346371698c30bb69608d219766a0840a045022c7b8a8f021366464ce1654c42c0f609de244c90870655e403b37538c399cccd5d0668d2f396716cad248dcf90a4a2503a60, 0x248a9de4c4184135dc012000b8cd10c20019106b86d000d2807920c979372ee4ccbc1b75384408a70db2e1ec598bd7fb39cd8bb73c64ec3876507a0dba0c7ee8a9051f2982e800cb1981a500b4d7aff5c6a9c9000b2f637, 0x56364d60590c181eb31ea1104e5355dfba75abf582d2a89621665bf58544d6d6b1befacaa6eb5bebadaa9ab2abea6b5bd370a403c9064bc9b9772605dd4e110229c3722d970f06dc598bd7fea9ce8ce4450475e19b0d0e78, 0xcc0d2b2c66310551aa6ad2d6d621665701c21adc886d0014ea7cad2a8d7056805d54d586b12970ba0029d2a1a274cc342c6595552a9a970ba002ec6b7bea148002c35a362026800b7b6f9660470019633034a9f3aa355505, 0xd5541558e0cb26b002681208f6403d663d42209ca6abbf77dc295370bb510368d70da00157d53a74a90678d7a274cd650681ae003542dad65ac46b800b7d6f067a9e5874ea85d1e548b2a855115b233c0029e58744867800, 0x9eb4f2bd2a41ae4508dab6a221a16d2bdb9004800505562136a205d23600157d4dd6c4500006dbb214aed8d70014b296ad90da0032c660c193e7546aaa0aac6c9ac0b200482386dbc1ac6ecad9a5a0480034acb19827cea8, 0xa5782fb9140017f829052000b708dd42b14536aad3e56c5640029bd665340050a9eead89780059eb36e091b001626c32cf228002deac3b7d6fd668d7001961a56609f3aa35087ad5420b31d3aa0ae5158d93bf7aaf06012, 0x5374f8ba80053ca8aa0d6e562a6e9f97300004ad75af1af3e56e1145634169fd7b52d798addd9a425654daa253d5b88a000bc1784ad15b00056af05e42b4002f1de52b4002d75af1aeb72fdd8e228b0c8dd8a25e566915d9, 0x25f64efdac0b2061429191a44048002dca7ca58a698f53ca8ac419100046eb818f0017dafb9850014169fa962f4002d75af1af798ad978bdf764bc000b5cb72d7d22a425cc8d97556364ea6ac0a7ca6d57d702f00029f980, 0x8ad970f62c4c18bd7fe7467222976aee5e19b088678c9c03890e1c40e76739b18ba0c7d89dd151654f52d0525e5e2ec2744907b63b19e0014ea9baa42f0002a304159f6f6df2c32280027c812b5d6bd6e0d72285e0bd2b1, 0x301636a129e58eabeb7173000b70b9d8d2b2ac6c9ac0a7cabd4d98f2e6000094f91aeb2d6e17a5624bec9dfbb12615618522f0644acac02f4002f78520a40032c34acc13e4091145b9a843d00f24192f26e5dc9997b53844, 0x114bb57766ccf1938909d940ec358f9ef5169da501a20005355156e3220016e593b135f961ac02b2564005055624befd97830a148bd0000253e46bacb082b70bd5e62b65ce8292f2f17beec973001ac166adc2e742a7b92f, 0x1fa3f3136435f7914d2ae9424820f748836a000b31462bb0ccd280001692935e48cbd8dc5a6306d2cb9a4042cd408b23654326c0f60a8a4ed3a8d2000694b7007920c979372ee4ccbda9c22045386d970f62cc5ebff3a339, 0x1913601c7000d2b2c660c2c02d9c0426d23f721e45c3772d35e1cba0d2f130fc5f69896e69361ecb8b32f95d2d98bca08639220ed9c960d2f11b9bd001961a56605b802d35a62494691a9e16c36ce2e5e1c085741b4b4b, 0x3b0d2c7e8fcd1b8684f0a13bc32b21afe9d471d3a1dc0019633034a0cba8b549d8000d2b306586a785805b38084da47ee43c8b86ee5a6bc39741a5e261f8bed25262386cb9a468d13c284ef2fe60c71d0f81d5169da561d2, 0x69694b132fb2cc53caec353c600005a6b084ce0bee546a622997348cd5918113323266a4dd27d5159b2349df000d2b3065853cb70a699152c68805a6b36a98925577348d4f0b61b6706f6e5e1c08470ce95d06d2cb982348, 0xd4e11022a4b6cb87b16260c5ebff3a339114bb736678c9d870ec9ed40f7418fdd15169d23b1590019816e00b4d6988efb693c62d320e33c7f90f246454a4820fcc8a3be0032c34a0169adb4e3e5d22d320dcbc398fee8648, 0xc36ce0dedcbc38108e19d2ba0da597304690761a58b4c83a370d09e142778656435fd3a8e3a741940032c6606945ce7cadc1ae5eb55012597ac1668412b2ac6ca58d53c772a156d300a5a9f5763be03c9064bc9b9772665e, 0xc7f86ee5a6bc39741a5e265f790f22e48c2d8d72509e143a4da468d5d2778b31465fd0cce39314ed3a8ac8006959832c4f95b80486b841597ac1669732f5aa8accf725e602a12afacc6894b00b4d66d53124aaee691a9e16, 0x6cc5e4f731c91076ce9b06978884e9000cc0d2b2c00b6d22d320e3fc3772d35e1cba0d2f132fbc87917242625b8b3ea36b055e9296ea65aab4f95b59419b550acb0f2ccba5071ee9125cc0034acc196005a4a55eda45a641, 0xb7cb0cb9800aab4f95b1803b0000654f95b8048e92b1b0cb0edf04155f5569f2b63a40033034acb002db48b4c838ff0ddcb4d7872e834bc4cbef21e459f29896e594a0b6294f5bd082abd250cdaa856587b2e2cc70d7cae9, 0x2f1762f7852bb287d3a5db9a32b169a9a05a61289d55774b28e90009f20488a2af2e6688b98009f20488a2af5b802d35a622e61099c17dca99a197348cd4780c9b1f5169293b4ea2e6000654f95b8048b99d23b0abc20dbd, 0xd5c45000660cb0d2a7c99e01698935973024450652dcd421e987b2e386be71862e6d79571061b671922e58425e7899b4b66168becb313b5d2db8bcb1c64e76d7f3066aa4411b8206426bf51d055624befd9d219400144d3a, 0x169acb9cf95b9414bd2b125f6f6c9978587762f7dfebff6fb565bfc0580f02607c13529601140858d59c0b46a65f4453286919ab2a23dc8ccc8c99be3539b13ea8e8d45cc0000b4d6da45a641c7f8cf2464a5d299529304, 0x3874e8bc5374309c2621730019832c34ad421e8cf00b4d6328b9ea46d22d320e3fc878cf0b61bc9192b49e455d2286e5e1c608d23469392cd740ef34b5fd898c917b62da4753317ce2cbf3b352040c8f519af1940006519e, 0x8a47d7fe2fce822b36339cf0bb890b0d3b6cb72f2edc9d872e85d13b2c7d44a074c0b013ea2ab205ceff052bb22c6edd135a65cc0034accc48325ea701e111b2e2ccbb9302291f5ff8bf3a08acd8ce73c2ee242c34edb2d, 0x2a65ce7ad3c52e128bd19e3df1d85302b490dcebb9450560033034acb15e75a06b28adcccf000101534f6a488ec5e8002760942f2a6d796e65142500017c2f2bc0bc0019105e0bc000d2b33120c97a9c078446cb8b32ee4c, 0xc08b0f03eacbf15115784a000d2b30658a0aac6c9d3a9f3a843d66601e48325e5dc981172f044d4e70c8fb65c5ebff16260ce8ce4452ed5dd883362f0cf193888121c3881cec80e61ac62e831fce676ee8a89626cd19db2d, 0x4949831661b671922e5e1c085741b4b4b16990580b0246a8b8c94ba442c70e1ec1512a0a579d20017fa8b17a001622c4ad22e600097ab6a22b695f53314c000085055637eec98ca9eb4dd605d8bdf7faff852c0461701dbd, 0x66464b0ba6b690cb9941de608488076736699c5b2e215e48f581e1cba0d2cc9e683c0c7c5182807895cffa823b96bad5882cc6e30f180040e98144c793b80032203c078002ff51624e0f2d25a55920f00065869593405a57, 0x76d1682c058000d29973483c0c7d9423d607872e834b120ce315324c6b85d2b9ff8e4772d75aba433cc83082cc66e5be88da674156cd2c3eaa2272c5f0fe1fc0034a8b2309d7c5609c7d40034a01788320b69084ce0bee6a, 0xd2805e20c82da421338cd09acbeb4865cca0ef2f2cd464cf031fc428f581e1cba0d2d99192c2ec109100ece6cd338b651218a9a49c242643b37672c6a1fe8350d07945903a60513a89652048e71e6d208d3134ce2c8b2, 0x4e01600107f000d2805e20c82da4213384d65f5a462ac2f9a99919265cca0ef30424403b39b34ce2d25b2e215e48f581e1cba0d2cc9e683c0c7ce16350b0a0a8303ca2c49d03a60513a8a3988da0aad93d4fc8b137497058, 0xa7404a7caa425e298b9ac30ff51157841b7d6fd4f87f0013e4085055634e95212f14c5cd61a9702432afd82bc9a02d696aca8dac0c2ad00a5551635112f4b6a899d2cbcd4f1b8b4c60da597348cd41084564666466b2a1e3, 0xc7f90f0de93c8b72f0e30f65d7417cb4b693898101235f65997497964e44486b2111a00330658695934059c365cc11a46790858edb4e16c9190746e33c34285749de65e4e57f6763245ed9335221a0819188d00004282ab1, 0x24751820dbd587ab2df5bf37ca3d4fcf55806a53ec6a22200005a4a4ec7b63b12300196005d93a7576048178a6fb2c19a70d722c6c75dd222002ed5dc1200032680b11a1099c6792fa23400660cb0d2846e4d016da45a641, 0xc9a02ea3041b7ab0f565beb7e9994fcf54a5230fa800cc19cc0801219541558dfb05793405d93a753e4216356702d3343532fa2299436565cd232a66a2ee8f716260c4e78323332648d5da4e6cd82d033b2076d0c9944911, 0x5f6d989d9666dcba544979638c9cedafe60c4411ab2135e7d557a210033d55229725e29aa22d22e7ac0008005a155268ac60969d1ddd74aee67cb9800a0aac6c9d3a9f2b00ec173a88b0d696acd6061550852003ae000800, 0xb96ce03d2afa89531696b05a05ceaa21f02ab1abbbbb33e444002e101a03400660cb0d280801219541558dfb05793405d93a753e43d08d620445b48b4c838d71fe43c2d86f2464514372f0e30f65d740e1af9696d2713020, 0x548a5c3f92f14cd8f388016cad4f0db38b97870215d06d2d2c5a641c4d90d7de45d24c5187e73c95a4f19b1665ed2346ae9cec034ef36d6a4bf983289040648bda35647a44d7911a9b5e75a06b33ee0000800695960d7e1b, 0xa7954d592c00214ea9bd265cf7f8295d9bb661569dbda274cd61acad596fadf868a88a68ed04a0014ea7cd460836f561dbeb7eb154fd13a6eb4c295d9bb6034006606959600801219541558dfb05793405d3a9f3a843d04a, 0xc9a02f5c648cbd8dc5a6306d2cb9a466a0859199919aca89c35c8120017614a80d0000427c8121954ea82ab1b277ec15e4d0160069e5535816400684a549ae32465ec6e2d31836965cd2335042c8ccc8cd6544e1ae400800, 0xb60328002a59ef64c15d3ca84b70256c2afe1fc002dc5b76c4250006959832c2a502599807920c9797726045cbc11353e1e386d9317affc599d19c88a5dabb97866c2219e32700e4308a8ece7363f9dd38b5f9889f415800, 0x5e6ba6461f500193405e5e6a78dc5a6306d2cb9a40421159a811646ca8cc8c99a937d9b13ea8e8d47680000da714dd4c8ca2e600065111a84b00c0593562328002a053fac08880054b3dc3fab1b293e015d3ca84b716dec2, 0x6959989064bd4e03c22365c599772604523ebff17e741159b19ce785dc485869db65a70edeac3d596fd4723a9ae8680000f6c890d08800cb0d2b269da01699b0db38c9172f0e0424a5741b49146962d320b0f65d8997d966, 0x53b80adee03587812df6acb7f81d67df8a7954d58ac458b650c0551abf510fae6601e48325e5dc981172f0440dd879b2211c5ebff1667467222976e6c5e19e3271a1455870ec9e577886ae831f2dc6213c5d14df1c865000, 0xa815190dea10f489aa85784624452604153baa291663105ad918800b7b6f961a4c0014de7ad0853aacaded5f586b16df231000a5d574f5a88761692260015129f2d24360032c34a020004b9d46a801e8655375cf7beff5ff, 0x2e751aa06a10f432918a79222a5d26579d695e020a9d0d7aa291663104e4441000020004b9d46a814deec5efbfd7fd4ee0249980d67e049eb81cc05f85629e400173a8d50118adc59f3dd262a553b4dd18800cc1961a5173, 0x540b7967e04b7e9e6a24f5a1181d622c5bf157d58d94aa27d73300f24192f2ee4c08b9782206ed4f879b2211c5ebff1667467222976e6c5e19e32722a343870eca1a7797418fa784fa622e8a6f9c000400660cb0d2808001, 0x5ff9d19c88a5db9b33c64ec38766e831fba2328b9800bde7e13e25148679537c711940029bdfebdeac2abac19eb4096e2b156d55704d78a94ab841000cb0d280807a0025cea05461054e2ec5efbfd7fd4ee02b7a93301ac3, 0x169aef7ea10f4c3d971c35f38c31736bcab86d9c5cb084bcf133696cc2d17d93b2ccdb974a7c4de5e58e3273b6bf98335522085d1482094ed31908a32fc09cd7b7c462001a500f24192f26e5dc99978220456c987b1662f, 0x696d9465278001981a56582e602d29a6bbfd7bc213691699071fe43c6785b0de48c95a4f22ae914372f0e304691a349cdd03bcd2d7f3063245ece3a17453a453f26f94e90c153631465fa1eb7c1849e00066069596000973, 0x214deec5efbfd7fc06ab0c0555f01e04c0e2093c4f5a04b7158d3ec135e2a52ae10400330658694004b980b4d7a843d2534629e31ab38168d4f3417d6d2ca1823481159a91e9e0244778c9b0363e03979673c38cd2e8671, 0x4620015700b4d69e8213691699071fe33c9192974a65492c10b096628d0d13d00055c02d35e356702d1a997d6d2ca1a46541159a91ee4666464cdf1a0cd8a393ac674f400304e0b4f383b07e11c249e400613bf49e400001, 0x2ac006d57bb2a94085e62b693088d034634f16e0d72174246b800bdf766f315bb7ab0edfeac498036bc0012e602d35aae4f4c3d97231386be71862e4a2daf2ab31671922e58425e699524e266d22d17d9665d2838f7489, 0x114bb97866c2219e007121ce6c618995333c8c400082bb17beff5ff01b80b01e04c0e9e46be0ac1b83f08a31c2435c002a5c274f2a12a0a8cac2abadca14b26d56b059aa7e84a3100020aff5d8bdf7ff01603c0981d3cab1, 0xcc1961a500b4d61af5087a61ecb8e1af9c618b9b5e55c36ce2e58425e7899b4b66168bec9d9665d25e58e3273b6bf9aa910040c84d799f7009ec00658695982bc6a10f403c9064bc9b9772604408ad930f62cc5ebff3a339, 0x6955e75a5784629ec05a6b0d7a843d3691699071fe43c6785b0de48c95a4f22ae914372f0e304691a349cdd02cc779a5afec4c648bdb16d226798be7165f9d9a90206466bccfb8033c001a5658cc15e35087a2a6678cf000, 0x4e09fa6ea88000d2b2c6601040435087a1af4e088d42532a5ebceb4af01ad1880b4d69eccf042c6ace05a353cd05f445328426c11a4654cd48f7151e0c8c488ef1936079b1921395e59bb0e5d0ce46bccfb801ae00330658, 0x966864e70006959832c64d0179a19c0426d22d320e1bb97872e834bc4cbef24616c8a91552a12c95a4c50ae9691a34a11663bd0897f12a38f37538a9300193405a5358390c5a369084ce1a997d65cd232a66a3c1918c9b1f, 0x38647db262f5ff8b33a339114bb57766ccf1938909d93f0c358f9e74e29fa4a8820019832c34a582a972680b48a94d44645cd186d9c5cbc3810ae83696962d320e265f6a4d87b2e2cc70d7cae96cc5e4f331c8f876ce7306, 0x630bc08800ece6c4ca9ea10f57beff052bb235efb0a2b7a9e161a944f0002f05b452800330658694340439636f29e0005c2144288002b057144c6b8006940040808254a35d60a789f94e0e766601e48325e5dc981172f044, 0x28adcd72800695998900446c997807845cbb92c8fe2f672bb57fe4cc599d04566ccf193b0e5d0ba27658fd4ba98a5d25d733da9d23a2e20019633034accc4802265d01e1172591fc5f9d0453395dcd931664c5ff9b33c121, 0x672bb97fb64c58bc08800ece6c4f2666ccf04858c2e25cab9abb57752eb880034accc48022364cbc03c22e5dc9647f17b395dabff2662cce822b36678c9d872e85d13b2c7d241ed4e91d173000cc038572ae5000d2b2c06b, 0x570a9aa02f5000b8494929000d2b3300f240111b262c08b9772591fc5ece576e5e5ff9333a08acd99e3271d963ebb890b0d386bc426d70ae47916f28f94413400568094bc40066069599b2e92008803c22e4b23f8bf3a08a, 0xba1747106a10f48c54b84d5cb506b9d4c0dc684d608f1b2e61b81160c6f3cf224c3ac5d106c4e0c6001719742e80017091622c001b9b80252624d64a85031846150d5eb4191453396aab12e4cb9b8a18d6000bfd436832d3]
private def sub_c_0_2 : List Nat := [0xccc4802265d01e1172591fc5f9d0453395dcbfdb262c5e044007673ceed27261c302020a9d2a4002b0753e6ccf0485869db65a9c10c2edcbd938ecb1f4fd3127e2519bc89d588162307ea4acf7040c898c3132a6cd19de1c, 0xd4ebb890b0d3b6cb5382185db97b271d963e9fa6222a02d3f08c2513f52567baf022003b39e776920819131862654d9a33bc39742e8ea10f537958a275c48c431a9727e13572d41a995ccd086e358e6047816000d2b30658, 0x1159b19ce785dc485869db5e04400767366800560cfc02c28c1383c1af4b426816000d2b3065809a28826800c884e026800cb0d2b3066601e48022364c599772664b08a47d7fe2fce822b36339cf070c08082a74a9000ac1, 0x8803c22e4b23f8bf3a08a672bb97fb64c58bc08800ece6c4f2666ccf04858c52ca5a288449631a018c31800c8818c318001dc1e8a9b790c6001a5658cc00404153a5499989064bd4e03c22364c599772604523ebff17e74, 0x6c98b3262ffcd99e090b185e04400767362654f2f2edc9d872e85d13b2c7c00ea10f4058318d94a27e13e2b81af44e8b5dd56e2427bae6462a5e9e2dc5b620c255b0cc6571bc016001646c72b11b20033065869599b2e920, 0x285374230b86e04e0006441702e00065808c118000eea26ae15fd2c1dc001582b7a2c3b80034acb01e841800cc1a843180010400408278a6e0580b000cb0d2b300101054e9526662401132e80f08b92c8fe2fce82299caee, 0x2e8944d7cdd05028dbe0280019832c34ace45d00005b65cd20ef13f00189b2680b608cb808082a74004318836d22d32f643c2d92347b1611a54c9c13800193405b6916990f43e414899f5b1a51c58cb975e8d425b0574a7c, 0x6d0c142cb6b6d84e73f61bc39740140006959602c859000d232680b608cb808082a7400431883c4c4e02166ac6ace33ce545dacc8c999a3842d1a9e2a0459ec4521321db0594646648c549fa7c4e19f179334c399f6e8365, 0x48005a6b5f0ce02161dc3772f0e5d0696a1a2cc962e04d4002e126a2e0000461706b02300027e35e9684d358002e4e147164fc000a2a594b4518fb380e189c000695960438fb0019807d8a300193405b2e608d21a1828, 0xbba24301603a2ca1565605c0e1187fa5349e9e6392b13a33e16c9359040e8eb89b7e20a00066013626c00250b8e9a0c803d7844d40064d016ce02136916990f0dc7c3ee3fc7f80065f86ee5e269bc7da4b8b826b06c7f8ff, 0x6959b823000020208bc0011dd3de9d64d01618c41828386be71862e6d79571061b67192349dcb084bcd2230fc4cda5b30b45f65989dae96dc5e4f327cd3ac70edafe6aa4434b34c6a4c873e9af65e4e15c0d7a274cf00506, 0x1724d4002e1298530006601ee3dc0064414e29c006962f03ba5a4dd0222e4d60110019600881100026f05e0e1fe00304e0dc1426c0064d017979a9e37cd02d31836965cc11a404242791b2a3282727789104608c0032c660, 0x62c9130b1781dd3dc3188357035e89e00a2d41aeeaca1218470160fc07817038ff5620449a811000208080015714cf26b69c82c3c058b4c87a1da41de5fc64b1053a48820d29a7956229c9acf85b23de161372982ce72bd7, 0x3bda017f17b324c8d931af0224e00880005011b2680b670109b48b4c87a4987e4ad0f905a41de5fc5ef0ddcbc3974342e266299f18be7d65fa0193648d1ba534b1926466bc00e935f78cd749396da9f18322902020a9d142, 0x5637994a54554e00400011a6f4d0080100014d40b011022000008820205e008cfc1b2b0408800020208bc64d01618c4182808d85b0db38c91a52e5e1c085a5ae8369d0a2d320e26c87a1f4931461ec5f3e64acfad2346b2f, 0xb7a93161a9402dab2c6d45b66b3d564f5a88600140004996fd4f8160000069c810bdf764295fe1aeac2fb50ca276f561a94d596cd5fadaa893dd562ad5355e4088000217beec852bfc004410d71457daedde2b7b7ecad2c3, 0x1b20001401100340558d949f34e4085d8b7a93161816d59636a288259f3d68452356460162d5fa8944d4d2ac5a74bed72d41040016f2cfa113d562d1354d6cd56adaa7d5555988200000408d015633e69c810bdf764295f6, 0x322ab89c56e26e002854f758ead6d52b75915189c0005813d69e5ae548a5c3455f56a4dc00594bfd762c6d451b2b0965aa61feb02c52cf9eb4f2d72a452e1a2afab526a0035421b558a6e97cf75a8b72d70ff000b094ed13, 0x272c917967e40fa01e83260fa701e307d000d283706e000d2807920c979372ee4ccbda9c220454b4d970f62c4c092317affce8ce4452edcd99e3271ff3da81e429ac000b02ff5d81b2b0965aa626eb7167ad7a856d553899, 0xc3772f3361cba1a17132fbc87a1f24616c6acb9a468dd27a3f199de5d2bf9831393a28ccd328b505360eb000cb071ce8800ccc02c7d842c6ace0bee54168d4f3406e114cb982348cd4ca1021f2c55918f0332326708df1de, 0xa8ca9a982a700eb52c02dca27ac2ff083a1442d63d6e55f50966daf35802f3307d6d22d320e5ec8786f43dcbc3974342e265f6758e1af9c94c3cb313b5d2db8bca854e8a258e1db60c8dd0fa2e99c1f40000b6d22d320e5e, 0x4af9d19c88a5db9b33c6403fe7b503c853c8001a50443ac0014daa2a884dc000100034e408cf9a02ac6828281044d561d94bb04dea32a6a60a9c3ea9b5455b83e8000233e400d0156365160010bb00a29cd051044d561937, 0xd2805a6b6c6ab9606165f186d9c6193ed72f0e0426cb741b4a496963f47e626b9abef229f75d2278fc9ee9087d8002ae580598a79468607dc006445d07d8005febb199807920c97977260454c67588fb64c5ebff16248, 0x5b8b0eca5febb151b582a6a274c1538075a96bac01e4025421655115595116ead0ada89c038009eeb7326812017421595543ef979a9e371698c1b4b2e6919a821646664708d49a0ca89f53ac6244e00326e483a4948fb1f7, 0x62aa2d79680cf87a503c991740033065869434043b8a44e001a50670ce003300d01fe00291aa4a4a1a168acaa8954d5787d00020808801a02ac682cf90fa01d658ff00e00008cf90fa00680ab1a0a0429c8281044d49bcf7, 0xc95a4f47e33691a35749de29ebf9834353a288d172352629d1414ce462001f114c16708509800cc037c6f800ccc02f5465e6a78df342efcf419c5a63044eda5973046901084566a427918f0654650cc8c990e174c7cef67e, 0x24192f2ee4c08a92ceb11f6c98bd7fe2c4ae9833a339114bb736678c807fcf6a0790a1f4002dca7d3df542a6a603fe89d39c9a02d310bac2d86d9c6481bf72f0e0424a489ee8369d0a2d320e26c878817de8705284ca1b0f, 0x3a437ee5e1c084d8d13dd06d39f7428b4c8389b21e205f7a1c1495061f92b49e8fc66565a432f5d277b4013960cdb519a1f4eca0a67829000540a1bda42629ca8000a7ea9a982d4d5144e9c87d5b93de9f14da9c8c73300f, 0x35802cf2637670109b48b4c87a1f20e1bb97872e8685c4cbece9363cfb92b49e8fc66d2197ae93bda009cb066da8e119a1f5129d9414ce17400157cf9d50a9a980ffa274069cadc34549466d55017999310bac2d86d9c648, 0x6902d10262a3c0da5ad042114778912f201c7b73e48666895f3eb6500e002ff5d835802cf2637c36ce2e5e1c085741b4e85169907136435f7a1c5d30f65c5989d9c35f2ba5b717950a9d18e1db60c87d174cf174002ff5d8, 0x2762d174b6e2f29d144a8263876d8321f45c8d6670290000a008801a02ac682d949f34e4085febdf760318831044d403d51a7ea9a89d305a9aa03eac0a9c0a691aa452f494341e456a6b005a4a17585b53e30cbd9a197304, 0x4e8a254149d0480033302965cd21a180bcad7faec616c36ce32468fc35870210a042477ae83695fda145a68dc86c18e8a1f45c8d53a2895053383e80001795b335febb070d7ce30c5cdaf2ae1b671a4ee58425e6c3db4966, 0xcf19030e1ed3fe766e831fba29d1414750fa002ff5d804848325e4d35879285555548a694d94dd5b539592baa1e0a4005febb002f3302965cd21a187dcbd9a31567b168d69b48243bc8f7352f2327870f6a073ffb06e8685, 0x1795b335febb1979a9e37cd02d31836965cd202108acd4089a1e46ca8ca0c9ec127277b3f2f2d007b4ffb686ba9d14167d6ca9212bc75104002ff5d801e48325e4dcbb930229d6c3cd9317affc589212be7467222976e6c, 0x84da720afe5d39592502e308f45ccccf2a84d4002e15c6408810005c65ac910000fb9984161bb97872e8685bfc02d9c0426d22d321e4ac2c27b47e56c91a3720e876907797f1d15057613a30645c87d242579562e80007d, 0xc3974342dfe016ce02136916990f2561613da3f2b648d1b90743b483bcbf8e8a82bb09d349ae9272648bde9160c8b90fe26d5020f4a314d2cc8cd7c422044d63aa592a16bb329b97804d40000b4c4a2e3b4ce3a85400000b, 0x21633635a9b3734fcb58009569363a415254540000100fb9984161bb97872e8685bfc02d9c0426d22d321e4ac2c27b47e56c91a3720e876907797f1d15057613a62662c4d446e7d6c69212bc7526a0000807dccc20b0ddcb, 0xc9185b2b0119f20069cd0156365282807b900a7545febdf92b49e8f13cd2346b165d27789cafe60c5ecc91d143e8bb48a745042e9b1e7d11ba518a6966466be211222044d4fa15049461267a022d754e9e2b226a0016e28b, 0xcac109b4e412ccba45a643d0e76d7f11060d99ae5e1cba1a14f99504940b8c24cf40154dd2adc46e554858cd8a2a6cdcd3f2a00017199d2d6000085d8050a9a8987d0162099c0426d22d321e87c3772f3361cba1a1713641, 0xd3ac70edafe60cd548821f45da59a934c6426be211222045aca819d5949663aa4a05c611e94cf56553a9e29b5b842c14800d50676d7665372f00ce800639aa11bcce0aa32543b858da6e56adaf33a003220c91920022100b, 0x5856f5262c359eb140b50802c0000382802200680ab1a0b6527cd390217faf7dd80c620d53513b914c014ea80fa02f3365610586d9c648b97870215d06d3a145a641c4d90f4393561ecb8b313b386be574b6e6cc5e53a282, 0xca199b2f6371698c1b4b48cd4089a1993d8279000665cc8e44d100059eb168619d001aa0a82dc5aeb3e87aa42173deafac052f508b5800aa7422d7297ccb9909ad78723988a8000cc1ad09a8000220a6a34f90034e4085fe, 0x3ac1170f1c351634db262f5feda7163391159b33c22046d34909800ca07d09064bc9b977261d608b879b262f5ff8b33a33963e22976e6c3b39e3201f4001941572dcccc9893de563c98599c648c3410924a1234aba4fa000, 0xcbc75b538454ea34db232d68eda71605b114bc02d800ca0ab96e213ccc9893da31cbd8dc5a6306d2d202108acd408b2a3323266e8d066c51719918800cccab96e648c95a4d24a8b9d48c40065055cb709064bc9b9772665e, 0x34e408d0156365014d46aa20a16996b33b6e161adcd50abaaaac7add988d15af3e88c42de664c49ef2b0d3c2cce32461a084925091a55d27d000650ccd979a9e371698c1b4b4808591b2a2751a600328120c979372ee4c, 0x290001a5660cb1aa4fa0006941883100010618c00d3902340558d9405351aa8816a260a16996ba0a01d6e2d733b6e0fa5423004de7b96b000b7008801a02ac682d9402c0a4fa55f19a42ca69f40019400b5135ae01c41863, 0x7c4ce1d83e000b849993300194090338084da45a643d0f86ee5e66c3974342e26c8385aa364ad26279a44ed5d2778958c160cf8d1c9162532b4958005c2510a20005c24f49e8007c8520a8c2f462001709512a200170948, 0x194090648670109b4e41c400b70ddcbccd872e8685c4c2d129656bfd7beec1f54cd6fedca310d44f4a39447461a800650c3772c90666c3974342e26670109b48b4cad5e2a35febdf762ded6d4cc8c49e947288c3dd192b, 0x5d477496148482496111662acba58b6333f22323e0070019804608c00044c7f12587c494002e124a494002e15c63f87f0005c244c89800ca04819c0426d395b33616bb04f4a394461ee8c4f0725d2e74a787200196039072, 0x10618c14016a26b4f5416bb5c68b31578ccb992828623e9652a3007a72042ff5efa786010da9b0dd3df0d920671921692dab978733365608494a97d11ba0da7428b4c8389b21e20d0e0b41f2c30d4932dc2bab721c9f2231, 0x3ca1c80034a1081a800001562ad897d939ff4454babe57f4f6e42d80c400160980580ac6c983e00000431883a720441402902d406a3513562b4eca551d505aed71a2cc55e003a9744d3d5600070019401481100340558d51, 0x1089f137e1b67172c212f35d25e58e1db60c85d14cc31180030a0d61facb9858b64d42100065000e917332a5020034008631075e6bc19ecc49ec211a2c6ace0bee54a4a2d3341e41141a9a43284189c5c89de15c33179473, 0x42e8a53e26f986188006580b8170006440b817000666c2d8c0b3b483bc4f400650119a385b173ccd7bf43e1a3fa7970b6a78f6945b1b65d404ac003406859f05b000ca05cf2b666bdec3d97166386be71862e276daf2ab6e, 0x94e7a128c736c79f446e9462875095800b2964d588720019401f0070217be9e4f554a18aca5802e799b2b2450e4a5c4668e16d72f0e5d0d0b8989593dc6fa3c50338c9192b49e20084d202e3695d277b21e8d272bf9831d1, 0x4529f261cc246a0775412b48890c1517f9fcd8e1ee7d28e6186108d8eeec18a1712560017196d28e0032868e16d72f2e93d14199b0e5d0d0b89b1bb38c40173253483bcc1914afed1f95b240426d3a37219d14f93098b4e3, 0x4c4b709e92bc6fa3c50338c9192b49e20084d214585c6d277b21e8d5fc74495800ca19773313dc6f928503483bcbf8bde93cada399c0425d24e724369d1a64b488b6b97872e8685d1f89b1005cc8674537b0642ec5aff5ef, 0x6aa4410ba37453a5a61352642a242a9afd503249839170ade0309b93ba4b2d792587c5c9cb9690c20032865dd1d9985b5cbc397434292bd0f868ecdccc2da9d8f8ca6c6d975012b001943470b6b979773361cba1a1713656, 0x8165c88b1c982c0b40001053a931502cf9ea1880065007c0400380d0037faf78631061883912b2e62333365661ecb8b31c35f38c31713b6d79571036ec36ce09e27f1ac9bee58425e6d9b2199e5d25e74969d63876d7f306, 0xc36ce32413c4fe35937dcb084d9b2199e5d3a48bce9d63876d7f3066aa4410ba29d2cd49909af05b3d522ca730f0f4929567f60b4002e332a558002e333049400650b969891bcc2512157540c9260e45c2b7805a6e4eedaf, 0xba1a1743e1a3b37330b6a763e329b1b65d4059c0065000e0400683e0c5518b9e56ccc0b743b0f65d90d7ce30276211b702d0019403083e02001c06dfebdf760318835605cf3365661ecb8b31c35f38c31713b6d79571036e, 0x27b8df478a067192325620084d202e36933cba4ef643d1abf9831923a285d14a6f4f85acb6bfb24a6561e82d000b8cd3995000ba8613e422c51a2516d0017beec156244408c243d20661e0a96b001940b9e66d1c2dae5e1c, 0xccda385b5cbc3974342def2ce4f450620c6ece31305cc8792b47e56c90109b4e8d6907797f1d14f89bd8322942e494cac3d0c20032801000e036ff5efbb018c1f0610c551958173ccd95816e8e16d72f0e5d0d0b898b39fb, 0xc4cda4cf2e93bc17346afe60d90cc91d142e8a537a7c0c25b61e8c27f6409f21dd2590f8b6800ca172cb9e66c3974342e26cad7beff2b001b7607f1682acfecb69984a60aa5396d0005b975396330001719682d000328173, 0xb9610979b665d25e74eb1c3b6bf98335522085d14e966426bccc3fb24a6561e96d0017faec156204f90ee92c87c660006500205cf2b666bdf7f95800dbb018c41e8e2ce2d89edcbc398df478a0ba0ce32464ac41a1421348, 0x5876fcfae66ca248325e5dc9875b0f6a76c98bd7fe2cce8ce4452eecd99e090a2a61a868eda7d65a01c002d25473dcca800ca004006dfebde18d58173ccd958b6b0f65c598e1af9c618b89db6bcaadbb0db3827835937a7c, 0x2715b8cc000a795096796d0019403901001b5194e862b7a931602c35bd6fcfae66ca248325e5dc9875b0f6a76c98bd7fe2cce8ce4452eecd99e090a2a61a868eda7d65a0b40065002001c0682d2db5183929d0c4656dea4c, 0x3865b5572979eab7145a0994086800658cee7d40066011e23c0034ac4a69c006601b636c00616b978bc5b62ad1cd5f0f36a33c003300e31c60000382d05200680ab1aa398682d4626b4e43916d55ca5e7aadc59f62961991, 0x5635440b513a8c01c9a828a721c8085febb020d97666ca275b3a2ed6c869c452675ff881772f0cd84433c12101d93986b18cf823ceca0f3b6c4cfab3b668c7d969536922f34b322434b010d86e342ef1d398963251014000, 0xcd18ed96aef690d34f013917d8a81167e1159a9926805e19b1931af11e0f8b6aae52e6827abbc5b89894582c9d4058001c3a8d7610daae5341ba7bbbc5b855b5f37c09023c0034a0901200065038785b2f6a705a0a400d01, 0xa8cac6a899858086c71e16d4e6780b62c050058003626cba8014000c2da64e1816c4d8f1b431f0b24eb3fe663ad9759c8160019430b65ed4e0b400d0156341403829aa236ea313502d4e40806310670c1465d27a79333656, 0xd26a75211954993b54788f001940b9e6605b8df0ddcbc3974342def670109b48b4c8792b4768fcad92346e410c2c08e8a7c4dec0514a174a290e53872000bb0ef0590005cf3363065c59c9e82d001940038010e40b414d01, 0x3ba4b261aba98f43d5908f0017614adfebdf7c2f95f3beb7d94e936a8d0f5148be001910700bc001940085ef02c044b9e6605b8df0ddcb670109b48b40c2c0514a17c3974342e43c95a3b47e56c91a3720b023a29f137ca7, 0x16818580a2942f872e8685c8792b4768fcad92346e416047453e26f94e9174397bd26ba49cb480b264b48e2662c1c9b1e7d11ba534b32335e036ff2b000f76431ac111f5c961dbdadf7815c5b7178ff8348be380fa0bfdc8, 0x1c000328016022040b9defccc0b71be1bb96ce02136916818580a2942f872e8685c8792b4768fcad92346e416047453e26f94e9140380d26a005570e311f3faa72b117c00328016022040b9defccc0b71be1bb96ce021369, 0x9ed4255908f0019805f8bf001940b9defccc0b71be1bb96ce02136916818580a2942f872e8685c8792b4768fcad92346e416047453e26f94e917133160e4d8f3e88d629a5349e879eab7095a625174f8fdcae8ee8d4ea6a8, 0xd51250ea0be001940080160220b747973ccc1c9b1e7d65f8df0ddcbc3974342def670109b48b4c8792b47656c91a37208616047453e26f6028a50b80701a4d40088394e9145f0e058223cec21ba882fd6e6b09cd42168240, 0x9c62fc006502e694f3302dc6ece02136916990f0ddcbc3974342e26d1ec5839363cfa2358a694bdf92b47656c91a37208616047453e26fd0e5ef49ae9272d2180859325a4514a179eb3f96e12b51661a9f1fb9850f51a968, 0xb285d74966d264e406935bfcac2ec0be54a9145fd3c52e3605e94698661c95c3d8c45585f000d0e5eee5e1cba1a17135febb07ecc396b87a3fa209c91c10155aa4e8c909c9612b00172ce79dd83a38000650cccb713128b, 0x62cd23469390b2648bde910e4d8f3e88dd29a59919af11e94c5f2ae1c74f2a72dc5624be7f2a50b2003281734a799816e37c3772f0e5d0d0b7bd9c0426d22d321e4ad1da3f2b648d1b90430b023a29f137e872f6c0514b48, 0x60c8a50be1cba1a149daf96dc9f137aa548b29d29862a854f3582cd222b727b5092161880065002c04408173ccc0b71bb38084da45a643d0f86ee5e1cba1a1713641c9001c06935cac00431883d1c18747e4ad26ba580b02, 0x63876daae96698d4af7b0645285db727c4de01c00a530634f27f2dc4c48dd588a7a4b30a5b502a9c1546482a1b6e1c47800ca0042f78160225cf3302dc6f86ee5b38084da7208b4c87a1f2b05961e59974b2e3865e58e1db, 0xba1a149daf96dc9f13788f94e0a831355d2cd48038015b88dc97d259ef3081f05519340aa71f41b60f8006500c4058088102e79982cb2e386c3c16e37c3772f0e5d0d0b8997cb66cac4ed9c0426d22d321e872ccba720979, 0x5fc4409db55d2cc84d7def60c8a50bb6e4f89bc008631060fa9e5235833dd464c246a076d7664372e141f000ca0058088102e799816e376717bf0ddcb084da7208b4c87a1f2b05961e59974b2e3865e58e1db60c8a50be1c, 0x4f89bc038010c620e9e5234a729c1501d984a302a8c93b07d06d0010008d40edaecc86e5c281d00194031016022040b9e660b2cb816e37670109b48b4c8390f43e5661e59974979d3a70f0ddcbc3974342e265f2d998e1db, 0x1924c1c2b78372776010da1bf4faaacf856c0040065007c1880b0110205cf3305965c0b71bb38084da45a641c87a1f2b30f2ccba4bce9d38786ee5e1cba1a17132f96ccc70edafe2204edaae966426bda95ef60c8a50bb6e, 0x7c00328016022040b9e660b2cb816e37670109b48b4c8390f43e5661e59974979d3a70f0ddcbc3974342e265f2d998e1db5fc4409db55d2cc84d7b52bdec1914a176dc9f137e9200f7f83188307c0056e237984a242aea8, 0xc53091a81dd50004002890abaa2d70c9372e1431000ca1999971c361f86ee5e1cba1a17132f96cd9599c0426d39045a643d0e5997497963876d7f110276d574b32160da75b72dc4c48dcdec889842594485570baa2d79b9, 0x56001c006500217beec06310601c0b0112e60373365626a0b71be1b671922e5e1c085741b4e8516990713643d0e1659730f386be4b313b6dcd9974a6f4f85e74eb1c3b6bf98335522085d14e966a4c84d7801492ab84703e, 0x21512c2a9b29b5daacdf2bfb7d2fe5f530a0f80050c9f204400810560ade7e6ba02d54d52298a514faa22c85a0b1ee08290014227aab402c002f7dfe560044005a4b4b69964810000042f7dfe00201c06829002002a0557, 0x10623c5f0d80017270a38817c003306a211e0032c34a0ca20c0066013818c006586941d4310009f3430008105600475d2b79f85e01483e590b1c2cdc15baa8684adba7ca6ca6d70052001642c758d7042c800b213f30adf1, 0x1b53f2c80e32f1512a455b5457cafeeacbe97f2fa98505200008e15020ac27e5902f0a6ca688311e36c1f2b4b2218c310be1c6001516acae0b096edc11b6002864f9022b046c178a53444342bfa663680058eb2218831e15, 0x25600014aa5a6f85400810be36427d111569aeaa029ca89522adaa2be57f7565f4bf97d4c2911000a967d590a6f8540083ea1ea8d51026b836ed50cfb57571e882b90b35154b29bab6444000010214327c8115617c70a829, 0xb76b52ceaba5506549d000a79509671950000995502ba845ac0059cb70b50b38000d1446dddb85c04e800615052004082a5a6e44403a9ca7d51151aa2b82b7550ad0b636c284859ab6a586d92bb776e155111000b656a59e, 0x382a3948c702d600328120671923336560849a132967d1cba4b31612c90ecb3800ca04819c0426d22d321e87c9099534656cccc3cb32e942083a49967001704008102233f003ab09ee0a56ead0b044eb5d059a13550b396b, 0xb04aeaa10b72ce00328167cbc5af336513ac2df2ee986c847f5399e3878b17fe74672229772f0cd84433c00e4748f33e1f56bea3948cdb16e00328167cbd9371bb53169a67180286d38ed97348c582281166ac8cbc3361be, 0x274002e08010204467e0079ee4ead82db5a1656a26ba0d1446ddaad274002e08010204467e0075613df0a8292755115796755b4b288aa6d74b9eb9d76aa6a596dd38b04a7c15d42274002e0dbb0d0b656a6bab3971ea9ad5, 0xcf08aa08a3a1cc003300ed1da001a507c0f80003186270e59c001119ee0a400810274b0adf6acb7ea8162d0fa10098252db5ad6c05bdc7b90b509d00000204088cfc00f3dee093ab621296854455ebc6a9ebaa22ab5565bb, 0xcc03c08a000ca0b1d66588ccb99000ebaab38545bd0fd854e28488311ea58b3d4e1cd934ed656671920212654a44535732e5d2bce460e600194163e66ca248325e5dd301f0eb19ec3ce25b2674672bfc76e2c115883360e6, 0xcaccb9879c35f38c3171662779548a6206dd86d9c3890e035ae58425e6e1db4ae93303a04897934ef258e1c61220020140346869c006441d03a0006500020411701a602c1b16363cfad257cb2e690778cc0006940680d000, 0x16d72f0e5d0d0a69f2f07c6a79a0f2389050250f68c84e82b1244751220032868e16d72f0e5d0d0b89b26e5658f8599c648229a3f0d0424a4e24503695d21e7100b42cc53c38643844ea58b14034e001a50790f20032864d, 0xbbc241535c81cd5095d50f0574e29008311e2473365124192f2ee983ac679b211fce8ce7162ff114bb97866c2219e007121cf8c618994112832000660cb0d282f8940019427b801d74b1ea22afaa6b6c15d09c9a91448e8e, 0x33cd908fe746738b17f88a5dcbc336110cf003890e7c630c4ca089434e00155ad8aa839800650274004081119f801d584f7c2a0a696511d74b1ea22afaa7564252dbb6160b326655996f6c45b65857ad6a5c0bd379cadddf, 0x29ebfb219d1844c5938a822813861b25629e0032864dcad6099730f386be71862e2cc4ef2ab6ec36ce32413c1ad72c212f34a4d9b21ae93f25e63e31c38c76e03cb323874c8c41e35e0032808f10799b28920c979774c1d6, 0xadaacaa9d0f0574e29008311ea5abb1a7c9a245229afd1c2dae5e1cba1a14a7b53cd0790141ff3e4a093a2574911d4df000ca1a385b5cbc3974342e26c9a9172b61667192325693d1f86821252690281b4ae93bc2d346966, 0xb8b99332accb7b621615c0b6e6f962553ab343f61538a4020c47a9634e59ebb64da9c914ed09135e53c48800ca0004081119f801c6454455a4ea7bad9b90b62d82ccb7ab0adbdc0b11997322dfb8aac2c10e655f85414d42, 0x37c6f8000e1138268428750d6e3cdf00055aab2e41af000b44252c7b33af4a7800190004081119f801e7bd4455eab448db15e2b61565c8122003280010204467e00719151156aaf274ac27be15052b66e42d81ccb7ed8582, 0x45ca093a4ab2220030a890bbd77caddbdad8a7864000c2a0a4008102233de7e2b000e4e8640915a360ed8ad05b07194cd3753d6f6e02c21220016894fc2a040caaf135f56d4b537a701fc159beb196f5611c6000d2b2c660, 0xcaadbb0db3827835ae58425e6d997497963876d8321f45d2ec9d000c9ba385b5cbc3974342911cd0790ff9ed5049d23a911001943470b6b97872e8685c9b95b0b338c9192b47e1a084d20503693bc2d346afe60d90ce8a1f, 0xbce3215313a38d4455f2d8b90750006500c418f0ad3711e20f3365124192f2e88b3ac678e1b6423f9d19cb36c58bfc452eecd84433c00e2439f18c31329c505b79c600194157e4dcac9292c91165cc3ce1af9c618b8b313b, 0xd338c1971e41a6a12741f9000b05605823e8002a0007ad2b067d0d852f4e0ed000020b6cea54000e05960ab754b64688abf57cb62e41d4000b6f0a810532abe9b823a113d40b08311fae960180ab764d4b5eb0c618af48be, 0xc3974342e26c8395888b2e61e70d7c9666ccba4bca10639244ed9cf60d2ed0fa3100086a8782655172113000ca19352c9f9c6ece02136916990f439fb5d3a38f720090e86800650c9b958b31462a90c8fd800ca19352ce16, 0x5d259987e8fc95a4d8b348d1a4e4469ded28bfb4b1922f642991e9133242800650c9b90f43e56107a38bcb2e61fa74e1af9470c71b33493b7a597f32122090400658cc0d2b61a3800198055a3400194326b6916990f43dcb, 0x691a36741de4ecbf8e8a31000099545c7b90b5113000ca193525656c2b4dc47883046abf32e640020415a92bab6a591357754c4eae450f57a0670b61b671922e5e1c0849a2e8369d0a2d320e26c8788343a3106ee251a241, 0xc6f86d9c5cbc3810ae8369d0a2d320e26c87a1d18ae9d1c5e4f724165cc3e43e7d386be4e7b63638d9a5de2c442c0485000ca19371bb38084da45a643d0f9070ddcbc3974342e484959595796628cc3e1968ed1f92b4992c, 0x6719206b2854e889c205cb5e6984cc2e9956820e4c88080000085b1b60768fa29955f3eaaaab0d7560a878cd44d550ea000ca02470a829002040ea5b1b607694caafa6e7d27d4f556069ec164d49442aaa226a1fae92c9f9, 0x5ff9d19ce2c114bb97866c2219e007121cf8c618989d28210000660cb0d284e89d00194157d5500204326a4a08095c14353c2cce08a03744e10000650c9b95aaa8010204459730f386be71862e2cc4edb5e556dc4531061b, 0x5996c0850001220040810a08150003ac156f3e88484000194000829122428ea615020a6557d37aaa7604188fd74add5b4fa9eb43eca58304cb5466dc8b3ab52a957f52d7aef4de71901033365124192f2ee983ad878cf364, 0xad4930002a053f6312100054b444cc2c1580600fa2bbb26af96c5c50c618ae42ad54d56ebb661cc4768cc000b93851c81da000362a153ca701296dec2b606600054000eb055bcfa1b150a9e2a5a70a814fd0ab83700252db, 0xb7e940005bbb12b312800002042b0aaa5a226615824ca854f0252db5ac1a2d8582b8bb095ed38b90ab55355baeca58cc000330a9688e15020b00c01f457764d5f2d8b8b7aee42ad54d56ebb090bd2a5aef5e7a7177d2115b, 0xcc19602b85700194326b38084da7208b4c3772f2b62c490c0488a1f45cbb25d91100194326e16d4f8c01432e4904452b00011e20c08542a78654252dbb6160b326652577215ed1153956d4b54e2ce941612c5b7b43d4f0b7]
private def sub_c_0_3 : List Nat := [0xd0e9719730f386be4b315e692d9974be6d2c5e481e9d6f6670ccb213380032864dc6ece02136916990f43e1bb97872e8685c4d9072465611e20f4768fc95a4d74b16691a349c88d3bda517f6963245ed91e9133215d2e000, 0xc61885f1980000408519804785573aa6a6eac1282c03007d0ce51157cb62e419c0019416dd08020ac2c98620c78569b88f106b9d4e1c6ab79354b6564b35a12b6371ef86d9c111b9787021363ba0da73ee8516990713643, 0x4d400048250bbc56eefa650017270a3934a0001a565810a2140066013426800555a14a70ce0000802470a8290026635d2b756d54eac980b2960d6dd42a9cad6d8296a134df61198001854cc53710623cce4fa582b00c0593, 0x3b2c7d78621cbd8832fe17328bb890b0d3b6cdf398d26301aca28e16ea1ac0065054b9353565648ace3240424c2da53c0b42cd90d74e87d1c820f34804f20032864dcacc3f472e92ba50a14a7800194326e376a695814257, 0xcc54e36129fb615fee05eb134216f4de74ca9e73365124192f2ee980d675b0f19e6c8bff3a339c58229772f0cd84433c00e2439f18c3132c03840034ac9648326844cbb8797f80f6c98b022e2f672bb7266741159b1a7640, 0x54bb0a88d389ecb595ea96b8b722bb2a61c20030a801d74adaac980a855394b537a713e361091001854148010202442010a3306735d2b6aa7564c0591a8553870a96a6e10000650020ac2c1e1554aa828558dd755654b661, 0x6e09fe1d6bad7a1e89680024002d9c042c3a9641b5aa4fe00005a6b25a9ee78259b536a8a992d001aeb5e9534f60009000b670109b4a6bc2c3bc550c49e06600034a0e21c4006601d63ac00664cca59c85000338b6c25615, 0x4d6c10b3616c339c58bb38084da47e2eb2c991f0eaf85bf4227a8215744b4673720ac2a8a4a7bb3c54ed5016b276503a89c6de1580000b4d6f70778aa8742a8001200169ad82166c2d86738b17670109b4e47c3abe0cc12d, 0xb96a6f59a9cabb5e4a9a9ab533da9024e294ad51ac3588a414a500024002d35e16c339c5b1e2c670109b48b4a2355635a9bd6757455953b3f65cdb46e7fc338cc000c88818a48005be0853dd09aa9446aaa9a1de0009000b, 0x4af86ee59ddc397418292c5d4be29bd34d442859c0426d22d2e6e2662d8744f2e96085998b9410f7915a41dec8e4e5a38fc60d880a5036b548081a0cd7973d8f4036001874a9836b5280866bcb9ec7a01b00024002d35e1b, 0x47c71e9bd34d4572f0e5d060b8998b3474d0cbcb367162e5042b61d5aa1ed45a620be439aa820640d8cbd964c40b7c130efa28ba8961dd29295e8999806d486164f746b3608d2b52ff3d81b00024002e8a26bc2d86738b63, 0x3d0e585a800c8b8743d20256a2d6104f6a7a814f624090a2d40011a56a5fe7b0b50002d6d4daa6e01e83d00001695d412332923bc0001924002d35af8c36ce0213691697370b09e5d2c1323939c33915a41de63a2847e306, 0x62d8744f2e960859997e7162e50722b483bd91c9cb474d01596a87b1f8c1812a3506c9882fb636aac751f1c721c593102df04c08c77d1316b3de9f21c537aceaea321e0f72010f316a00322e1d0f48085aab58590967b034, 0x62d4de9a6a213cba58216665f9c58b941c8ad20ef647272d1d340560bed8cb20fcc40b7e8a0b5a230eaaaa57537acc3d55d0682adb80560014500ce16c32be29bd34d442870d920016ce021369169736e5e1cba09ad82e26, 0xc3602d9c0426d22d2e6e454d6d20ef09e5d2c132393968e9a050dcbc3974182e2662c590b3537a69a896fb2fce2c5ca08360ac0845512d19c0d80003603248005b380858757c616c322870db69169736e5e1cba09ad82e26, 0x636c589ddcd6dc3583d000cc024c2f800ca19370ad3710743c0cb38084da45a643d0f9072465600204187e8ed13a4d74b4806da349c9643bda002b3ab5fcd49751922f7a59d946f6466642b000cc031c2b0000324830b619, 0x6be59974dcdc8ab7d0826892224c0034acb19803d87b0019430ad3734f93441d0f032ce02136916990f43e41c379596b08f0020402b166d24ba747179420cb9eb69d2dc17dd907a2022502b000c3772f0b6191ab88db5e26, 0x69413827000ca19359c0426d22d321e1bb97872e8685c4d9072b61511e20c00840b30598a1e925d21ed20b1646824c2f89300048005a6bc2d86450b2e670109b48b4c3772d7c61dc39741a5e261f8bed8793b5f39cd9ae71, 0x1c34dc11ae79f543c4188f34ea59532d6c9b53ae4511cac4280c8b7c2d86d9c6481d6109343876d21c45a64171390f106870ac1cec9cf6b0e0c54f5bbb7e99849b0fd1c7a344e935d2f2c1b1643e67f82743b8f04d01b000, 0xee13c00650d1c2dae5e4dd12d232b3695d22d320e47c6b97b21939c2d923438ebd1fa34ef3875fcc18e881747213d47cd609c001a5660cb009412800ca00a4205570036604899cc2a042a9d59094b6f326652567d2a1195, 0x3384aee4665cc823c41a9cab6a5aa710ab0ea7adddbf4cc158b31436e22ccaf877cce109b484e7442d320b2ecbd8803d64807b9f21e335d401dc002e12ae1dc00650c9ac3c2704267003827e3711482cfe13d7a81580034a, 0xca19372b1f4a84b9d5319c25772332e6411e20ec153d0ef44555d5b52d5388558753d6eedf8562cd99c213695d21385a64165d978e1af95e64ef0db6b2f372f1331c482d98ede7d698d574b04e0019427b64dcad50973aa6, 0x16990723954c6b97b21e20c2d923438ebd1e963469de70ebf8388733a2e25d5a74188512743a605c1c400650c9b958b3667084da5748b4c83a3b2f64365d86f439c35f24eee59796d6c73131db482d99aae7d699a582b000, 0x8155c11e155cea9a9b88f1060d814801b30244ce5a9094b6cd3e64cca4acfa025c9b722a10215881395ed1153956d4b54e0acc3c3884267003827a0b3f87a5e384e00194187e8e16d72f0e5d0d0b93744b4857b959b4ae9, 0x2f85d027000002102cc5a9aae0a44899c06c13838d42a78b115004ab837016603600067160a4c0e200014840aae006cc0913398569b8235ce20c47aa6b3e13a7aac1580600fa59357242ae42f15b0a5a88d5b53813800650, 0xc9a15b2b30fd1da245b348b97872e8685c4c138213695d22d320e4727397b21e46c2da1f46e8f3bcc597f1922f7a451c323d2da503d9410e20002b30fd1c2dae5e1cba1a171364dd12d2041b3801cbb42362acf773192238, 0xc9b8569b88f106c3f4768916cd22e5e1cba01cc5a3690859a99b3383267082362acf65d1920573321dc0030fd1c2dae5e1cba1a171364db261883188f10797b21e16d1e9718b67d62e504a736f0e60032808f1061296d9a7, 0x9ebae960ac03007d2add9352d7ac31862bd22faf38c854d67d5cdc85b1444e364dcac9283b966cce109b4ae91699074765ec86cbb0de48d0e70d7cdcb4b05e50036b63921f131db392238f73668152ed1208e001942c99c6, 0x4ec9f26689400194326a4acacabcb3667084da5748b4c83a3b2f64365d86f24687386be49ddcb4c25e50436b6dcc72442744f876ce49ee99ac1914893001961a50540a800328615d8b4dc4788304755d57d98b5204038d08, 0x3e07c00650c9a92849b0fd1c2dae5e1cba1a144a6376a79a0f26990507b4fea764f89463a09300194049b0fd1c2dae5e1cba1a1726e8969195b0b338c91a4f47e1a084984501de6d2ba4acafe169a349ce4360c7450fa29, 0x194000840b316a6abe150520db62aafa6e08c4719c3b03375d2b69eb3ea87d9404cb92cfdc80a83fd6a581a7ea5840093ccd9449064bcba1f0eb61e33cd917fe746738b0452ee5e0440d880e7899f034b1303e07c00658, 0x242c34e19f84a29f1732e755e7bd3b49c13c0029b81f002102cc5a9aaf85414cfc9f56494e1d85641c68408e0019433365dca2480eb64b33d9d0453395dd8797fb64c58bc08800ecf8c4f4c66ccf04858c664cca571b8836, 0xa6e20c47e66cbb944901d6c9667b3a08a672bbb0f2ff6c98b17811001d9f189e98cd99e090b182820d80fd5711d60c4f08e001943331203acd9328e35cbb92ccf3395db8797fe98c599d04566ccf193b0e5d0ba27658faee, 0x114ce57761e5fed93162f022003b3e313d319b33c12163007c00840b316a6abe150534dc4188f2821ec470a113c2aa7b871a113d5595930c6539ec88e000a729f544546a89685c11540027e59038c28400650002102cc615, 0xb047e13e49511c000e1eba45ea0e640b50019433365dca2480eb64b33d9d0453395dd8797fb64c58bc08800ecf8c4f4c66ccf04858c08311e5043887b06d54d78eba52d446adad835e2ac00650ccd977289203ad92ccf674, 0x1560032801f002102cc5a9aaf85414e66ca248325e5dd318d4eb61ed4e678e1b645ff9d19ce2c114bb976af0cd84433c64e01c4870e1d9cf8c36e831f3eb745af88e54aa64f3a719ef3f055d384302d6a984a5b7b0aa102b, 0x1aa0006380b4d6b25b48b4c838ff19e48c94ba52c304284598aa42719c00005a6b592c3d971c35f38c31736bcab86d9c648b9610979a58c4cda45a2fb2ccba4f32008fc31c002a59f93df0a84a5b61c69c6c2a8473815d82, 0x54aa667bcfc15754e9e6ba1aaaca88d389ecb62958e15e2a58d7d5b1de0032864d0ac13895842b90da55c0b4b281cc70800592a9405a6b48a31c67042c6ace05a3532fa22994348ca99a91ee4666464ccd1b0cd89c141c5b, 0x84ce333e372fac3f4c8d33c89fa730f300194326b692342d34765ec8792343a584007ba4391a00194326b695d22d0fde5e4b19208d000c2a042f5de9bce3215359fb90ae48080052c6bead8f30014fa7ba9c1e000326e15, 0x25638568ad804360adc2b85bd6ec708001e18554e4fca224b470aab5b14f49a00055f6c578ad835e4b400650aaf6a6cc0ef0474df26e150e34227aeba5653ee7b0aaa22b60708f3a7f5a157a4aa8956d6854320364d2991a, 0xaaf6a6cc01f11c3be9b8231e01c479d089ebae959134a8838551aa25437040f800ca18575d55b52d512d4ab2c9b662abcfca22386d8af1a7eb616824a20350ec991a4a61099c667c6e5f587e993c834d3f4e61c20035d64d, 0xbb35110dd461df49895ad15296ed5c0f30017beec852545ab0475f6bc2ae55c0e11de002dda941b378c70800a8b62cc029baab51150ad09ec2380061105210000606a300a4000010200a40fdef01a01c0f8000520070a840, 0x6301d44e14e6ee52400650c9a46821338ccf8dda997d61fa649ee6a65acc8d82831f04d000650c9ada48d0b449397b2411a0016fedf2cfa10b15625a9b54ac480800002042ec5efbff80b01e04c0d4635d01f5b93d687507, 0x24192f2ee98292758cf61e6c99d19caffc582297766c5e19e08812101cc633e1606263cc0034ac9648326844cbb8797f80f6c98b022e2f672bb7266741159b1a76403b2c7d78621cbd8832fe17328bb890b0d3b6cdf398d2, 0x1e755479800002042ec5efbff80b01e04c0d822ae09bc2007d6e0f3a35aea846111e60032801f5b8004085d8bdf7ff01603c0981b0455cc136a683aa5a313d75d2b21e6b04c0546aa0a76de9015986f84d0855e24d333651, 0x2ae00328173ccc0b71bb38084da45a643d0f9070ddcbc3974342e48cad7bc4668ed1218747e935d2d2346b016044e4ef1d142e8a537a7c98654c00526536536b414a000004085d8bdf7ff01603c0981b0455c137840206ba, 0x3746c145e6c5071acbe000ca195b3336916997b21e48d0e960afae9d1c8010417c2be00005a6b4c2b6e4717c000598ae95487057c002a59eaac8a52d42af652a329db7a40566157000ac9529732a6a6abca9ba620855e5c8, 0xa8d5414ea9ab7a4067b09a10a5f09064bc9b9774c1493ac67b28e1e6c99d19caffc582297766c5e19e08812101cc633e16062665000650ccc988af842c6ace3338b4c6ed4cbe88a61eca34c93d050d23351e447acb716332, 0x5d2d2346b01d824e4ef21746aa2d37cc90c20032836916990f43e41cad9999730f38659974979400c72471db12c7558340742e69c005adb5eb30cc000af22654dd315ae086e4195000650b99532f8a6a9e99400194152d94, 0xa343ccab8615b83cc0015754a651590612e75194eacf2db6f6df14dd67408df06100194152e66cac988be19555ca68b6d42a8cb1016dc1b818dd66198c36ce324527b97870212581bf741b4e8516990f439a7d1da2430e93, 0x301540df2f126999b28a6348c48325e5dd318d4eb19ec3cd933a3395ff8b12b88a5db9b33c64e3ca7fd03c7d0c2000abadc328185595782daab830800002042ec5efbff80b01e04c0d43a83e0803f6a6ae09bc13840206ba, 0x2048325e4dcbba632f1d633d94531a46c3cd933a3395ff8b12b88a5db9b33c64e3ca7fd03c7d2ae00328001021762f7dffc0580f02606d75469528f30235194eac5b7d41c23dbdc117e28701f0c356eaaa1b5b93d6d72b2, 0x49390f43e16c6b9072b68ed13a3f49ae9691a34b313928c77a192fe60cba8ee92c3a2654ca8004389be63c3e9505fcca800ca055f3301f00204021338ccf8dda9e68114c3c9e8284187a9792434c11f4ff9940019400f801, 0x3f56eaaa1b5b93d6d72c0301540df2f12af99b2b259328da45a641cbd90f0de87b97872e868532acb9879c35f24ecb336e5d2a313917963876d8321746a69cab8005048ba629a70019433336916997b0ddcbc3974342e48, 0xa32ad95ad940c200079811a8ca76de801021762f7dffc0580f02606c117e283eba58b46823dbe0c3464aba9aaf35e14d9be9f0184006500c2004085d8bdf7ff01603c0981b5d51a54a3cc08d4653ab16df50708f6f7045f8, 0x2cd90d74e87d1c7990448032a002de847598a7edf9940018569bd0853cb3ec5157000ac15bcfc1e60002cd4456cad55bd940b20000f801021762f7dffc0580f02606c103cc08d460c20a4202a5c214684dd59af0ab94ba1b, 0x5416f94f5389f0a5cca554d51654d7920c979372ee98cbc758cf651c3cd933a3395ff8b0452edcd99e32761c3b281ee831fba23c879000ca0b733326248a65421338ccf8dcbeb0fd327905fa7135e00328656cccda53c0b4, 0x3f17418fdd15129f23b9ea001856e0d72b14a5a9bd3853e7a40053ea8886ca7ac6b8271c0001f56c4bea221b29eb1ae09b60000075d06103e0402c8f3a8c3c90dab61e400328061c2a07c00810a8d6516121bb7ab00b6957, 0x3c0944fd8000169831626b3d586f1baefcbd8c05a34865cda7151e0084229ad2f05e47ecf00001405ecef2ff3f600328120c979372ee98cbc758cf6514a9879b2674672bff16260114bb7361eacf1938f6000b97870eca07, 0xc822d33361bb97872e8685c909270b687cada3b44e8fd26ba5a468d2cc4e4a31de866bf98313123874514cd44f881800650c909259c0424c595b332dc37a694e1ae965da3902800ca190cfd8b4050da5a98426707f800650, 0xa6e08e8450f10623d4b29e570b72bcd3fa9d67e90aa844c7b2e405401599b2b2621ff7aef4de71907fb34616c36ce324114b9787021249715741b4e851699071362040a0d10330f2aafa0a20b386282c00650cd0ce021369, 0x1da001719ab356003282b5a7a48325e4dcbba632f1d60f9a9ccf6514a9879b2674672bff1608a5dcbb7362f0cf1938d89bb2427e1dcb0d302488edc834640017198130200328001b526d80f9c756b64aca180ab9aeb0a810, 0x5d2d23469662727797f3063a28a53e15122c4a666951001979f23a82a254400650ccc0075d01f5b965732ac702010b1ab38cce2d31bb53cd05f43e08a61e0399469927a0a1a41a241880d1eaf2c583b5e866c244ff1de1ab, 0xbce56eefdde1208cb3365648a3b5b48b4c8397b21e20c2d86f24114b97870d15d00681e342e262a2c3caa95ed24f90a213e84b0912f0ed001941b48b4cbd86ee5e66c3974342e26c87a1f24616c6b9072b135d1da2747e93, 0x169904a8e26c8788187e87068598aae925d2f90f310227ce06091b82dcfeca88005c66e0dc000ca0004795a936d57030e15af2a5a7c66203e71d5ad3d26ab1ec9594301ae8082dc0db6555c047599996cfd865a97aee45e9, 0x52f5e69ea969f03b6909ec35f65423acc2a3618485ebbbd7a6efde72b63b4006500c38540fa452a2d4f340283f654400650cad99b32e64003572bce6226ab1ed481f38ead408616c36ce324114b97870211a2ba0da43ce85, 0xcc99942b30fd1da2747e935d2d2346b162727797f3063245ece8a29d229c53e4c3470c8f4b115d28dc4ae1150018554b01f00204166a05b0c322f5de7bd2544000011e56a4db01f38ead6c95943015735d061c2a0414fd42, 0x38ead6c95943015735d6151db4e041a9653d5e69fd4e22a480f66d2d503b400650a718540fe6622b90cff0b4d50da42704222a00328656ccd8569c08f1073d800e87cd185b0db38c9172f0e042ba0da7428b4c83898a8d95, 0xbcf90532896d1da2747e935d2d234696628477a14afe26274671a7112c003285cbccd872e8685c4cda7208b4caccb9879c32cc55574be42f2798811166392004b1d52e0fb84b000b837014f1150001847920b0036a4db01f, 0xb7a55d505be1daa7aa1d3852e4c4006500023cad49b603e71d5ad92b28602ae6ba0c3854081e94163b6b8915b814e27c09a10ab314bea8b2b538f61fe5b898b30e62ccd959229afd0f9a2bee16c36ce3245eb22810af4b69, 0xc58229772edcd99e32721824276586b1f3b69c5968b51da00030e1503e0075d0f2b526d8e3ab5300258b6931597487542dca1160150664ccb62876d4352f4e04188f7182580001f0023cad49b638e6004b16d56bae830e15, 0x4a222976e6c3d59e3270f2000ad160d139f8a9479000ca007c4b50a5b94456d0610020435451fb5c4aee42d85bf48361194b70b46a22bda7aa5ea9d3c583519615a91aa48325e4dcbba632f1d6d4e67b28e1e6c99d19caff, 0x436b2d60980b7b64d5f1be134216e42f15b0b32cb0d524192f26e5dd30524eb19eca3879b2674672bff1608a5dd9b17867822048407318cf85818992b001940791ceccd94531920c979774c6353ac67b0f364ce8ce57fe2c, 0xaa8af46aa1b24192f26e5dd3151b2f1d633d94531e1e6c99d19caffc58944452edcd87ab3c64e2560027e51157a55c005c8b8e264988001da07c4b50a5b94456d001ab61869e0f2a8c86c95ac02560032801f5b94f16d001, 0x61e58b491657cafa49f1450f59f19ae7d1610b43d000c882c058000cc03e47c800ca048325e4dcbba632f1d633d94531e1e6c99d19caffc58944452edcd87ab3c64e344003280ed12d4280fd115b418495a97262b629e957, 0xaf24d498ad85bf4f6aa59c57a55c4cd4443751ab89a2ccd959229fed0f9a30b61b6719207cdcbc3810ae8369d0a2d32087ad1da2747e93526ba5a468d49c598a11de84ebf8961d19c29c43d000c3772f0e5d0d0b8994b32e, 0xcd4d95991921fa00005a45c58980f0668c2d86d9c5cbc39888215d06d37447e8fc602bed14a3596486487aec2ed92b60a894f89c66e0fc00002d35b4821e70c87800ca03b40f896a14b7288ada00356c30e150204aea9a97, 0x178c71c3be53b60ec8b12960d2b0d30bc00194334338084da720e66c3772f0e5d0d0b92124e16d0e9172b68ed13a3f49ae9691a34b31463bcbf8e8a714f9375274329c24b0958000169ad298fc6c67db2f32a16985db4e71, 0x22a10400d5b52d5e4478835b80416c5099ecaf4abd44344b46fce66cac7fab453fd0f9a07ee16c36ce3245861f372f0e0424937ac31862ba0da6f4e85169906f3e261904ad9730f386be49d9662c4595b72e97d2a30bc8f4, 0x7476cf3bcd01e0029e5809eaaf95cd8ea016195829ea1749d61a97ab95e55392b000b607a557a80ac2f7cfc57f721602beb223e4002d05a43d07a0005b4b62dd0f40019404b50a03f4456d061c2a1ea9c29e1db6f565db7, 0xb5d44ed12b2a1154ecca97a4e03d5cd3f54f5beae2c301e0014bac0b214014f5bd1fa03ef052bbb203c0034ab916e807920c979372e8861121142264cc3cd9317affc599d19c88a5db8857866c5dcd38329bfc80485e330d, 0x25a8501fa22b6800d5b0c38543d53852c2f2e4068a7eafaa20f401f3d807800270b44a7d112f43e6d8ad2a8cb68255bab8f7216e92b58003d585ef9f803c0013829f4456897a1f36c56d5c7b90264252d2a8d6e96e92b, 0x1e00160ac030151820d93b7a4054f07a0003b40f896a14b7288ada00356c3080f074b60222bd9ed4f54bd53a783c820a42b7c03c0001f0020410dcfca8d6eeb92b054f67c22000a154456d5c8b8e1a153d3fae4af90d83a, 0x5833d46c2dc561556ae2b652d51444800a6f8568fcf50f42180001f0034faa221b5b8a8aa357202ca5aae0440001870a81f0020404b511a1556d6d2dc1da03e9bd089eaa5abc87aa8886e7e0445a3519581a2ad16a733134, 0x143fd5a9ec5977af336563fc9888ade9cd179f0b61b671920a88c822972f0e042492819c55d06d2c3f428b4c82557136207d00d0a20b38620280001f10c2244b5461120000fadc59f554ec58a56c25800537c2a07c00810, 0xd12ba5a41613bcc1914a1c34d026000891e2fa45e0005c2478448005562dc07800ca01870a81f00204007aa5a6e08c4188f0882196e5553b1ae95b0d8a1eb5c44ac753d6f6b7296af3546a753f550add135c80a971ed4ea8, 0xccd958ff262d0f9a30b61b67192075dcbc3810ae8369d0a2d320e2601f7216a0ff178cb9879c35f24ecb336e6ccba53e2892f3a758e1db5fcc19aa9104528df4b4ae6420c4c39996f62f0006506d39045a656cccb355c68e, 0x1060040829e5456f45e16d596b0960ac0300096d4d9356c71b2697ca1eb5d6ad9fb90ae45e000ca007c30aa510cb70055375375e54d14dc2a23c41823002042a3115582362a154e560ae166ab6b5367c12cf6b2eb10f650f, 0x53d6f6c42cb585aa012da91da3c687ad75ab67ee40f21f20016a2b9a7e3c80001f5b80075d17c1e20030ad3710648326ed238d4fc7680001418552d3729aa6c0f8861795cab82cf1780000f86154a2196e00aa6e5370a88f, 0xca3879b2674672bff162514c022976e6c3d59e32711e0014dc080d8a85539582b9b537216200fa1e03c005f1be97c87e80054b4df0a81f002a8c7cd08a3eb2edea9eae16fd62ac4b523e400615a6e23c4181f00204167d70, 0x95cc841c98d332df495800ca19973208f10607f336563fc1382b687cd010987e16c37921b4e8ed13a4c505cb168ba5a468d2727797f3063245ed14a1c46ba4600a381cac8e013890340680065024192f26e5dd31978eb19e, 0xd1da24f82e9690550ef3064528711ac011ca3a2013e81c05100d000ca0478ff668670109b4e41c4186ee5e66c3974342e2616992343e5611e20d9730f386be49d9666dcd9974a7c5125e74eb1c3b6bf9833552208a51ae96, 0x1d0000a61487d0394006500c202952d375365345e0f9c2b5c94f02303eb4edbaa2b1151abca9a5ce23c008102954227a816d756a5594f69f647b336563fc94c0d687cd165f0b61b6703dee5e1c085741b4e851699071312b, 0x19400fa62cad9996e0235a78569b88f106004084f69f6ac0ff5a9d0f9a078e16c36ce32450fb97870212d5ba0da6e46851699056a0ffc4d882cb91444e0d0728e82aa599f42e91668220bc183e63a00030f86ba38aeae9, 0x46b4f0ad3711e20c008104a63a0efd0956543c1f2ba5607fae46685a83ff0b61b67165ee5e1c084452e836944fa145a6410f389b100e50e02ccaa9527521c0000ff7d051059be486b0b8b369214aba4b1e8e62ccd73e0b3, 0xc2a456b92a253d620118105cf6f6b7dfdbf8616fa8fd5716dc07a9a03e0688f0700340001181f5a78569ba9eb1023c418010201c29f8630c4ae45f5c85616a459d0f1e2aca7b070000ae96acf61660032801f4c595b332dc, 0xcc9995c601a00002830e1503e004082a5a6e08c4188f536536bcae75342f07cd4622b5c94f2a2b7b622b7dfdbf8616fa8fd570ac2dbda901e06b5451f04a3b4790f1b9143c5980f0000043080a54b4dd4d94daf22f07cd46, 0xc6ed4f341e4169a67235cc4e2da71d85a5239a57866acd8668e0c5f0e00032866661fa3b2b338c90109342e9284592160b300194288e56ccc07d6e155cce598af0425d2eab4707c65d92179a683cc8424107000185447883, 0x4e70b26683d22c875e28e08a46ac1e8008251c8960ed0001a4c842c1d00033330f03f8df3407cd328331d80e4067c5e80e500162adc2b65534445e000ca007d6e0d5aa6a5d22e665534455ad3d0e0c3f4768916cd2059e5e, 0xcc9ad4ca30fd1da245b348b97872e8685c4c3970b338c91a4f47e1a140450211de405880a83695d2bf82e079069a34a11393245ef21b063a28a538a7c1d03b4b483d8be72539ccd07a00187e8e16d72f0e5d0d0b89a2f8b8, 0x56b4f41ee672cc554af042754dd1b487c2882d320e48c878834903427d09212a5e07a0032800102018679ab0b5203e88ab50154840fadca3faa2d76650354e036ab8b3eb52e4070d85998e70d5aa62f2ae6b3cc4a5d22e56, 0x1f4856e51fd516b80d53800204279ab0b52356a9a970daae2cfad4b900f55ead8a7a0f40065000204030cf35615700501f01f4856e5a9d516b80d538a3e356a9eb3cc4a5c9aa45cad99836ab8b3eb52e4665cc9ad70ad11, 0x194122e56cccaa4386672cc109b4ae9169a3b2f643c91a1d341e642120838000ca09172b66661fa382e338c90109342e9284592160700019433368e16d72f0e5d0d0ba2522e376a67934c8284e29f128cdd0b80003081f, 0xcc81c018db8b10b302e000ca19983cb0f0b8ce02136916990d49a51062d8dc70a706200328245cad99b33966084da5748b4c83a3b2f64365d86f439c35f24eee59796d6c73131db6ccc19aaa19453a5a59b4c06229dc7079, 0x2204870e1d93f003986dd063f9f0f39dbba29c53e3348e229013b8c04e0032c02704e00030cf301e07e90adcb5daa00d06d570004082b0b3eb52e455cb5347e9c6c2014356a9a97d664d73103d0e0172dc2d107a00361665, 0xcf1938882182427640730d630c7f3e1db4e2c4d968b52b954d4beb30d84d4a2b7407a0032801fd5018407d215b96bb32e64a3f3cf0a83d24192f26e5dd31978eb6a733d9470f364ce8ce576affc58944452eecd8bc33c64e, 0x3721c000650ccd85724028cbd8dc23668c59a64cf63069b8ed97348cd40884568ec559ed9966c16cc930e033ba05d02e000cb00cc19800ca199732120c979372ee98cbc75b5399eca3879b2674672bb57fe2c114bbb362f0, 0x386be49de9d2cc4418e3665d276daae966421c0cfb810e0003281926a6ce02136916990f43e1bb9799b0e5d0d0b89b0b662cad6bb32e64035a3b44e93d1e5ed74b48d1ac589c9ded23a434a6966461c0cfb810f2002915ab, 0xd50b728fdae0354e0ca027a8cb0ad4d5c07b99b2b0d5aa6a5f599350b8d4d9c0426d22d320e43d0e1c1812fe327a23449de69009c006506a6ce02136916990f43e1bb9799b0e5d0d0b89b31656b5d9973201a3241e59730f, 0x3e0075d511a14b696e07955c1f155af1b90ab03c80003e00557553d75446850685b4aaee407c000186bc615af2a5a9c53704e03c05001d74356888791cc1e40001f0036744cd2db90b4c3c800ca003c0506103e00408521, 0xc2aa581380f03e4be71cf84c1a41b1e94319a5848b231480000780a0c207f32665148ab83e2dc9ef428488910015e0520a40015e49ae6233ee0452000ca18540f801aa75656e4f725e602a7296a6e915388bf1320000780a, 0xcada2b2468d3a2a2749ae92725ecc96912cd8998b00c33fa518a3171ca414b818c8272a4e28e5000394744a98e68510509781a394006500762b5c08e8001910568ad0005a4e2c3f1ca00348694d2cc8cdc89117800328061, 0x95205076cfc5262a01812e75c6580a000cfad8e7e2930602a09737f150003300a8150001a50300600000fab61d68b288c0a5b4af4988ed0019433136916997b0ddcbc8390f43e66d12d20ef30646b872e8685d1d8d70b68f, 0x32586ee5e66c3974342e26c87a1f0b635c821e72b02701e02830e1503e00747689d27a3cbdae9691a358b1393bc745836915128d44ceb355c38abc296cc54de9c2454e25085fd951482f27c0e5647a591169411b9f5b1a60, 0x46b8831a87901e00497adcb2a0c25484924c0be9e95e8270a8b909105e0000792f0c207c17ab6a22b695e93105e0030ddcb9f80be3e4b239a0bc0018705edfde489205e00330092124000c60e80600032836916997b2468a, 0x37224424800ca195b3301461e59974b6916990f43861015acf0aaaeaf0a5a9bd383cd97b2468a324cb8e1b1cc83a218321948ba7492110276be5aae9664267f316161c4d333eb2fd24031a961bb97872e868504e07db7289, 0x25e602a7296a6e9150ccb602800328014ccd959b48b4c87a1f2f648d1464b4412461e4419713b5f2d574b321c3772c1381fc82c191a9c3639a743c80f0141870a801d66ababc296a6e9150c82f9f0126caadc4c52d817800, 0xd66ab8365d026b5e34297452c67d44d37a71b2458a455b8171441fe9f93f6c704f0c66a1bf8140019403ce56ccc09c07861c2a07c00b691699072f643c3792343dcbd146480a32ed1070c923066388d417d53ab2b71314f7, 0x8a0032202f05e002e5341b9cc8aeb9d9622bb422af4bab75817800ca009c0780a0c38540f8010219983c8140858d59c6672fb9505a63708cd4f3408a61e039a466a6506781468e3c85df3da3d3269805b0996499b30e207, 0xd2c0bc060013b2c7c080274c081d448b1ab96a753b0d3b6cd19680a0c38569bd384e2860f38b508b54eca97ed66ab81ec5e3774f424cfc23d51820aa0b7b6f84d0852c01ac0600025e07d5b5115b4af49884900081d30473]
private def sub_c_0_4 : List Nat := [0x63e0401381f4c081d448b1ab803c05061c2a4bd6e00c52d5e75987c5e20300065003e03c97adc02997726e5124075b2599ece82299caeec3cbfdb262c5e04400767c627a6336678242c632f2edc9d872e85d1ba574cfab49, 0x3b79f2e8b2d626a2458da9ab80301790b5b80f759e6152d4de9c4f84e2863480b5b2a02800553a78ac81e800b256508f02f00194000814c9a480eb364cbd9472ee4b33cce576e1e5ffa633a08ac599b33c64ec39742e89d9, 0xbff81301e02008002ec00300600001dda008016ee5e0bbd77c01800ca007c008100c38540500f04e0509064bc9b9774c65e3ada9ccf651c3cd933a3395ff8b13008a5dcbb7362f0cf193890910c3881cecb0d63003ae831f, 0xc0c00c0200504642c669785301984783d09ab5ee280500194000810c0c00c0265dc9b944901d6c9667b3a08a672bbb0f2ff6c98b17811001d9f189e98cd99e090b1803eb716d508b2b4b0bc06611ea58a0d3f06c014005ef, 0xc9c7658fe200180280097810623c0d10604b4fd4b559af09d50980f0019632f80c001943269203acd932f651cbb92ccf3395db8797fe98ce822b1666ccf193b0e5d0ba27658f80a03e0040826040ea2458d13b535728dad3, 0xa317600a004c218204dd59af0a5c0a000a374e708aa45954680a00001400407d39a30a90078000020430300fbb001007800ca007f54120c97a9f2ee4d3ad944cf674115a61b262cc3cbff36339cf0bb890b0d3b6cb576e5e, 0x3bda1748e26470c5991e96d28570a0b7109200282cf89fa3b86bcf70da09c0001f002043544f3a42b72d701aa0a1b46b80f0000280f8010200175400f029818024f3a42b72d701aa0a1b46b805001760020040000429b539, 0x82b3eded8a53c1580000102002b0300404e0140fd53b2a126c053f580a5a7e55caf0ac1575464361580065011e20f2b66609d99332856084c3db4e8ad1da245a0b65d2d232f643b978732393921d85b24687ba1a3f4697b, 0xac5e04788303eb70360791b0b00ec03e536a8aa283e00007c0081056035e8984d5af7143c80003eb7000810c0c01005178a8d5454da96a7c25aaca9e3221b0000010218180200a03e03c138565b842e7bd0ab5260079d46, 0x1407c00d1bc2b4e408aa4a8d54682a9baaa86d6e1809ea0f80000a0020169cd18028a900280000a0280f801021818020562f00faa9d08b2a53552049b014fd6017552c4dd0dd44ab7704e3ad0a12014000010218180200a, 0x53c014002b05683602b0000020175d00a03e0401f6060085e04188f0ad56eaa86c52cb7152579aa3515515443014f06c0d709b4aee2aa807c000050010218180217803f554222dc10c1b00029b29b546a72b45656a42b000, 0x578aa29e03e0000280f801020016c95941aeac289d5ca378180202301e5e15208311ea5a9587909b5e6e2abc5514f0028001dd4b27bada01e0000501f00204002eba07d46a88d0ac0cb680251301e09c2b546082b16dedbe, 0xa275701f296af20f80061511e20c6c2c0b2018c310be0f200005178c2a004080795603627dac154824422044000a6d4d5791220030a80a2f023c4181f00344eae296af20fa79cfb5a6a9011879000004080d70f2136e35c5, 0xc3c70db2674672bff1608a5dcbb736678c9c8d890a2a3b2c360831f3b633196cd54fa2580001f4375555b0920000faa300a2f18540281fa081104886c436ad836000548a96820440018540517811e20c028010201103cab0, 0xb66264006a8b5c0684b0000d80faa300a2f18540281f0020404929b29a2444b5a9a12b0adea9eae063d62d530d800328546c2a23c418cd29a0f4b6acf5815c14f2a2b7b6202086304a77c9064bc9b9774c65e3ada9ccf651, 0xab6a5abc8a424192f26e5dd31978eb61e33d94531b645ff9d19ce2c114bb736678c9d870eca07ba0c7ee8a891620f800650ccd9593327a65cc3ce1af9cce59b2a8425e6ba7241ee41c926448a40015196e2da5a425820ad3, 0x194031120c979372ee9829275833e1e33d945b22ffce8ce71608a5dcbc33619bcf0ebc90903630e78a00990014635d55b0d80032800501407c00810c2a5e01f5460d8b716909912d44c20dbd53d6fadfac5aa65350dab6, 0x58ce02136916990f0ddcbccd872e8685c4da2b24249c2c9672b063386cbb46e8ed1e74574b16508598a34e88642f4a5be315000328666cbd8dda98b4d338c0fc8286d38ed97348cd40b0c1e2c3c9919993b85083087c02c, 0xd0e2a349b2e61fa217c93bd3a50c881246aaf6b4b10364227c160006959832c09f13e0032800a00a0faf780102001303539a360468081f54951961101b7a26842d07a30b1423adca4c264316ba2941b0df4f5436b02a82f1, 0x2954ce98ad70580032800a0020401f004c0d46c08d465856f402d0103f4e55210110a26a83d1858a11f5d0620c77bd6e4f52954990d86c5806faa82f113399b2b02cc2d86d9c6481bf72f0e042ba0da74568516864b13643, 0x4889a19730f5e6599749e6421208490005b4ab29986c000004082c2b7a0141612f01407f5d2c5a2346adf2da53d4cc342ac5e3acc1f00000a0280f8010200f802606a3741e87539022a9280d46a30ae5612c508e0b049091, 0x124a9ece0920019400f801021998491c365cd234734316d872e8685c4c2642166a670bb5991923c881c142894c02c449000ca1998491c365da39a46566d2ba45a16627397859e4648826400650cad99b4ce3767192349842, 0x8a5a9c194b5c1b04906bb7d6fd4f8140019404289a24192f26e5dd301aceb19eca3879b2674672bff1608a5dd9b17867822048407318cf85818986b0000040800a05805303004af0a5a9c01f00a4bd6e508a58b4c98d33, 0x580140501f0020400a0115613f1608a61b00500001f00a0b097adc014004085465856f40a21b56c29a88d1aab6a7b035beb7e0e8022bd10d4114f814000004082c2b7a07c0282c25eb700503eaa765684014d66abb03578, 0x584bd6e014a276a6ae51b5b581a88804d74ad8db52caa7656844fc5a7acc6bdaecc20e82e3530e0ce34504200a0032866124192f26e5dd30758cf651c3cd933a3395ff8b0452eecd8bc33c1102420398c67cd20c4c1d000, 0xbb17beff29507ca26864f95600f800353c3772f41dd0d0c052d52589df0e49603e000d4f0ddcbd077434368100b42ecca96c2b7beff007512052d52589df0e49602c000a08054ef028003282590140032801f00204005005, 0x9f2ac049000cb014c29800cb00e01c000d40d4f0ddcbd077434369ed02414c602c07c07d44870c2aa5a9bd38489392151260580000f86c0481c00000500204006804a3781836000058d4f0ddcbd0774343681a176654b615, 0xb97a0ee8686c4c961004ef5044b20e8a8000d4f49e5767194db4e82c87a1f4e124d36c734693b5f2d574b69fd40d4b20b06c3772f40e611258554b537a7142d2201f9c88d536bee8ca88449000bb17beff29543efb91ad0c, 0xd1abe749e57d0590f43e9c249a6c9db55d2da7f5032f6a459974b6ec82c1b0ddcbd077434369ed039873138107014c49005a176654b615bb17beff00746afb8e61161516a94100a9de14c000056a6ce329b69d0590f43e1b, 0x6d22d2e6dcb4d6be30ee1cba0d2f132172267120d0a8000d4f49e5767194db4e82c87a1f4e124d36c734693b5f2d574b69fd40d4b20b06c3772f4081f00a1c11ae1552d4de9c2449c89b632c434422480035367194db4b1c, 0xa62b464892a176641f296d7a4730add8bdf7f80a5aa4b080277a772582a059a6f4d946e30050178309c0014001910618bc00196028050000d4f0ddcbcaf2a61fcc22fe892648b32bc2cc0068497c2cc0061b24002d9c042, 0x50402a578700017faf7807b362e82980000a1c01f000ca1a10e882c000d4d9c6536d3a0b21e87c8386ee5e83ba1a18c969ed0395f30e62639a4f46e9bd38be49de9d22059b4b92460cdb9aaae9d2da7da9321d40434cf82c, 0xbb001ecda955613e45d000d0823446800d08d8c59800d020f829a355122cc29800bfd7bf40d9916630c03d9b1742cc006504c030c005fe0e024937a171512a459800ca090c54000b5566e89ad3144a9ee2dc60422480022e, 0x387a2f47b16d3d90743e8c3bcc18298b3d402374ae96629a041f599d7b7faf7e61cc4a2418070b542492c26f42f2fe54a2439e3326148f9ea9dc6089556438a07a0a1ca003424ee1c40032209512a00328245198002ff5ef, 0x36a46755355ea64db513a22b68728006a6ce329b69c83a08e1e8bc87a1f461de60d86ee5e83ba1a1b13616d1ec5b46e9ed020f8298b3d402374ae9664667c5d2351ca14c0035367194db4e82c8786ee5e83ba1a1b13616, 0x1d00032825712a0019c6536d3a0b21e1bb97a0ee8686c4cc5b5003011a67f4ab23d2c0c00069e52d42c0fb38ca6da741643c3772f41dd0d0d8998b661cc5a801808d629a574b4b7428716408952e2fb8180005484bc0281f, 0xce324653029a2818000d3da072b9926a785b0db38b97a0f29dd06d3a1b41641c87a1c0a1c3d17a3346e8e2f7a3cef02c5d2c189ce910a78554b537a713e285a4400207c08235512394180b31863a00a00045ca084acaf, 0x3ca2a02289200194022845001a0461a89d17a385b207c2aa5a9bd389f142d3819a548004028101620cf5d9fbaa73f14c8a614c003280b11620034204608c0000fd0b174a5b0a8ba001963378ee001963380ed00194316053, 0xa7a33348140b5a297eb320280032830e0b400345e8e16da31a1e83ba1a1ae95d31da3b829e69d83a785d014c9191b2f69acd011b3de2ad05a65a6dd7648bf42d09202800345e8e16da0503a8918629aff03e1636644926f, 0x18667b3d853c54c9011699c7622b3632633f9180a661cc58554b537a70a90cd2700b40068b8b1067478fd8cc9f93f44904fb1c18cd437f0660034228812400008595163aec2d000d099f818000061a69a9e300500500a000, 0x8204885ad2c262e878c993cb44d69adab6616800607c1e26c78800c238485d000d080480900054804809000d0999c530003ca2a0228920019234d630d1679340e8ccbda09b4e6a66595c87030d00da144e8e16d9a103828, 0x513a385b66840e30c19dfe1620f80a092a3ca5a91d390b41680003ec91a6b1868bd1997b41369cd4ccb2b90e061a01b41e4050a27470b6cd081c61dfe1636aaf79fe0097634ce3b14c03b3e64654866b5f05a52e48ea8546, 0x4de01e860820b40032469ac61a2f4665ed04da735332cae438186806d1a385b6463c9a6734028029a0461a075120ceff03e16216937d1e52d48e9ca700660032469ac61a2f4665ed04da735332cae438186806d079014681, 0xb4003240330b5762f7dfe00ea544150c0660032469ad338c3459e4d1991b2f6826d39a99965721c0c3403680661680fe1552d4de9c5175483cb5ed53d8bb1c7985a00144a858681e40002d61552d4de9c2700b4002f7dfe, 0x5be264002d35b56cc91800b7d6fd4f9140016f68953aa0aa9c512d3a6181b03e0937d6fadf90153e3f40035367194db4e82c87a2b0b6571f3a2f46e8ed1e0b016000caebe744b6ed364ec7c800bfd7beec00752b4327c811, 0xb8cd71260009bc2d289bfc8d4d3a171fa00008e810b409020dbda8c0faff004066d4d9c6530283f54b4f4a474e552244a4ab488a1beb29ae29e2972464c4936bd19d446aa2d80480029caa4a604c553da013249800099, 0x12ea9472525c0c25c006441c8390005d8b9789a4b1e193b07494935000ce329b69d0590f43e57d39928ef68c2680030350725c0002d681066d4f0ddcbd077434302c5137f99c6536d3a08122824de3f58092624a6e22c824, 0x6d3a0b21e1bb97a0ee8686c4da2860c438964a4c53e482431066508270002e5916393074608004df7614a85a5137f8025efb9789a62a243ba73e6112a4f84d4b843f2ac25c8b12988625c005cb7c9075f19c9182fba7ad7c, 0xc8789b0b68bd1ba4c4ba779848a48c1cd1885c24a1e183926c948970017f9a9e1bb977bd9c6536d39074168a3244d183217d077434302c4de9de612242597614ae43d0f0fcab1681fc4949c16f7f7140620c4000d4d9c653, 0xcc02604c000b961691adfebdf7613b92c9848a48c1cd1885c0280bc700dcc611298c02f0005d8b9789a4a1e183926c948c4000d4f0ddcb67194db4e41d05a28c913460c85f41dd0d0c0b137dd852a1691a83eb54a26ff5ef, 0xd146489a30646a09341dd0d0c0b14483ebdf76321e26caf987312954de85c4baf9d13a774d924276441aae96d3ed4990ea033ecbc5e4c5448774e7cc226a3049527c2e0fba2189825342df1a961813d04b800c8830060000, 0xa236596d2d812e2f0005c7b90a9c4b800a6f4e15251e0023940802707c00019b5367194c0a68107c168125aa12f44e8f2d352c28a91d3954ea91220ceb8d6804c824000052ff00425c0cda9e1bb97a042d338ca6da720e82, 0x1a10bb8fe001941250e5001a10e90c40000930aa96a6f4e05e2a41e5af6a9a97a2e0cda9b38ca69101f0f304e05340841aa16f48a6b837d5f0600000660930aa96a6f4e1222a46a6ce32981400207c0859504fae86712f, 0x1a1010020001961a50200400030b619386be72532f692c3f39820276ce9a8b523b6080006a06a6ce329b69c83a0b45192268c1b0b657cc3a0197b49d1fa587f69b24870f4e910638c851099f817339f70a94da6366f8fe, 0x7da068b8f39f2300620b3d403970ddcb6d39074168a3244d183235059a0ee8686512052caa2e50542f21e87c4d85b2b8f71fc08345e8cd1ba3b49e8f414ba53b31627333846b5262872a4ec7624a6347f0003a05ba28125, 0xd0590f43e1bb97a0ee8686c4d85b2be8bd1ba3b49e8f2f6ba53b31665e4e66708dd01a45a931431272a3a93800039557caf15303110b1c3869d892935001a12751250000cda98bc0498554b537a70a90796bdaa6ce329a44, 0x9f2300620b3d40abf0ddcb6d39074168a3244d183235059a0ee8686512a5c0a59545ca0b10626caf987315541fc4d41c98d88a5b893138386be744e9d2ecd274de96221151de99f26a003500e56a6ce329e8a3244d016369, 0x6e003502af52d42da9b38ca6da741643d0f9071068a32595f30e6288a628d896f95e4e01caf9d3a0809f3bd65f3884c16c4db2741c8000c6189c713e0000cda98bc0498554b537a70a90796bdaa6ce329a4407da068b8f3, 0xd7a3cc51553b2b3e569a975128d44b899180311578b326a71d5ad93a7b50c7f29fb6a6fadf2cb0726e0db98d3672bc1b8a9314f084093e1eafc5ff8891b8f89fc100072003220dc1b8003300f51ea001a508110200328037, 0x5126351a8701b8001520ce1780040febab2d42a88ada5b025c600001e5af45e0000660930aa96a6f4e1222a46a6ce329b69c83a0b45192268c181661bb97a0ee8686c4c05340e57cc39881f0bca1744a8b8f254e09d4122e, 0x6a786ee5b38ca6da720e82d146489a30645da0ee8686058a0aaa18d95e3a01b8b31530308b1c96e6e697508178440000540d8a3cc7f000488a91a9b38ca6da720e82d146489a30605986ee5e83ba1a18670bc00207ed4d96, 0x3244d1b4e41b9785b30e621e750020d505a76f48a09710a2684ca5020042c7b935076635ba40d22c400006500760ec00353c3772d9c6536d39074168a3244d18322ed077434302c5052bc740373142cde10a9102e449a800, 0x18554b001a24a9c512d3a714df30e6212177aef93559656edbde7bdd7a6f6dec280002de91410a26928135000a91ba03122c106de91410a269280310018554b001a24a9c510b2a6f4e1520f2a16d4f0d97020ace329e8a, 0xa7bae085ab5af83de7e1c781a0c44083b280458a1dbd2282144d3752115c5503c5369a774668d444c8c1880053e421e290800172c8b6263923834384159650914a7cae32b94fa4e78b2bc3c12c784304b7943000b8cd9142, 0xd19a355ae9364671d38a229530390b1080000930aa96a6f4e1520336a6ce329e81028372ca801a24a9c5155352e0e54c900d8ab4c4b899b542c87950b20ada720e82d146489a30605988321e1bb97a0ee8686c2d95f30e62, 0x9f951d5a9400000e41261552d4e29b814d0250ca057c280003421ce286001a9e1b2e041522338ca7a28c92cb5416f48a13510a268843c5704204911027344200035367194f4518d6d390741192268c18161b4367a76a1e8b, 0x6d3a0b21e87c8388345192cc3988806c5b546e1698971320c4c6908a8d5c6dba9f366500a1944244409cd0810fcf14188007fafec76144001910760ec000ba8c516f83050c00024c2aa5a9bd38548052ca8011e554d4b940, 0xc2aa5a9bd385480cda9b38ca6da720e82d146489a30605986ee5e83ba1a180a6811b954ecaa990023c87f28946a0c418800d020930aa960280ce9bd381b965400d1254e288592a41e542c1cd53532a5da9e1b2e04159c653, 0x2f6d5bf8ec346e09f7b2103c0780065803c07800005b54d4d9c6536d3a0b21e87c3772f41dd0d0d89b451222043803f2ea2df074630006a786ee5e83ba1a1b13338ca7a28c9369d0585a22c50259a35f20c60fc0001c824, 0xc2c1f8ee9cf1c0f906e0c13d6fba100f70d33dc85ac11cf02abe22945a05d12cfdd18dfd5f69d3546a22a81700075c44c201b800002daa548c1b43dcbc4cba8d896f18310df71291eef927b90b58239ea1c0aaf8a7cd6a2d, 0xc3772db4e41d05a28c913460c8d416683ba1a1944a9702965685831c8785b30e622803180f01725245a218170014de9c2a400a3c85e0c6b5554d4b8a2b2b44a85b5367194db4e41d05a28c913460d90f0ddcbd0774343626, 0xa6f4e1520051e42f2a98fe46a0b341dd0d0ca254bd0b06390f43e26c2d987315aa02e106a81352163187bbee22c7247007e5d45bc60817000016d5024c2aa5a9bd385480cda9b38ca7a06892a71443c85e5531fcb4c4b899, 0x5d45b8932a026bae2be584184078911027320dc37caf77e0ec0b800aa0fe87201e818459b98370df2bddb83b03c0032c06f0de0022298a2172bc7b83b702078000336a786ee5e8167194db4e41d05a28c913460c0930aa96, 0x498554b537a709101c8c0aa76554c80102f45c0a0000620e41261552d4de9c2a4066d4d9c6536d39074168a3244d18302cc3772f41dd0d0d8580a681cc398802d0b1e42f2a9d9552e3f944a3502ea09170f388b51820d50, 0x53b51863000ca032860800b7a450358c00000e44905a1240001cdfe40ea24618b10d81fa8f53952c248002894de2483f000c2b4e14b039000052d5dae0740c40064fcf00900012003c0780064f3ac07800014066d4d9c653, 0x6c84832ee4b33cce70f2ffd3014f296741159b012640d07742e8aed3b2c7c1d5aba4a81d448c316344d69adabed6cc8a2d1194002ec01e6c84832ee4b33cce70f2ffd3014f296741159b012640d07742e8aed3b2c7d4a8c1, 0xba2bb4ecb1f5dc48586a0751230c228b13cf4786e0000283000f3642419772599e6738797fe980a794b3a08acd809320683ba1745769d963f856ff0520b57d8630cab5c81d448c35a62c6898ca0018542d052bfca900a01e, 0x1fc7fd410954ec7be3a8e0000079b2120cbb92ccf339c3cbff4c053ca59d04566c04990341dd0ba2bb4ecb1f5dcbc08800ecf87d46e6c5504256710dc000079b2120cbb92ccf339c3cbff4c053ca59d04566c04990341dd0, 0x22003b3e3135db900ec9f5693a599110dd07742e8b1f386ced9a620c2a5f91f8e040ea24618b1b546c62e12c18a141728c5000079b2120cbb92ccf339c3cbff4c053ca59d04566c04990341dd0ba2bb4ecb1f5dc48586ec5, 0x6720917712161a76d96a7054990341dd0ba2bb4ecb1fa163c85e03a24f54ecadab1b83150885aa3c81d448c316231400120c97a9c0f65dc3cbff4c3640a7948cf6741159b19c8245dc485869db65a9c1520f224e3718c2f0, 0x40ea24618b1b522d6a9a9904e3706280025e0140f80124192f5381ecbb8797fe986c814f2919ece822b36339048bb890b0d3b6cb689da95b42d688d5336cabc6e00002848325ea703d9770f2ffd30d9029e5233d9d04566c, 0x63f7beff052bb216903a891861f858d135a628afb2a7b7aa50358ca0000c40a01e6c84832ee4b33cce70f2ffd3014f296741159b012640d07742e8ea75dc485869db65abb4ecb1f548861380ca52c3140081f00a04303004, 0x194056043001980218310000509064bca59774c01e33d879b2339ce8bfc29aed1159b012640d06766e831fba20c4490c51958569ba960280000f3642419772599e6738797fe980a794b3a08acd809320683ba1745769d9, 0xee2b08f58f18a003279c61580000f3640a794b2ee4b33cce576920c3cbff4c6741159b0126403b2bb97811001d9f0fab49d2cc8b41dd0ba2c7f5392161a76d9a65e50880458c790205e82183231266dbe09200196019032, 0x17c13c0002fca407b2ee4b33cce490674114bbb0f2ff6c814d781100ee2b08f58f19400011ad3c2b4dc41e5dca407b2599e6724833a08a5dd8797fb640a6bc08800ecf8c4f4c66c0484858c08f2820c6ab5aab46ac83402f, 0x18569b883cbb9480f64b33cce490674114bbb0f2ff6c814d7811001d9f189e98cd809090b1811e50418e40d07742e8aed3b2c7d03a8918624862801b52ac8178ca09e47ac98630c4539b784f001854478839f963c27863, 0xcb00fc1f80041e99c44e1cba17445c069c587658f86007f43e840515aeb9eabaaa07e0016baa6aae14400644c39742e883f5061441f800c88314c403f88c8bc1f8008f52c0e78c5001941338920019801e03c00193c1b036, 0x627a6336024242c60a08360f607c188235db900ec9f5693a5991683ba174753b0d3b6cb58f9c3676cd2855110781a16c5c8b420984929041e0fd41cf10a30acc45982fc1801f800cb03d830000ca018028800ca00fc1f800, 0xa881a40065203d9772599e6724833a08a5dd8797fb640a6bc0884f50a38543b86002c1a6ab86900193c4f06900193c50860000b04c00770a20030ad3710623f2ee5203d92ccf3392419d0452eec3cbfdb20535e04400767c, 0x631856844f5a6e20c4794109e07c3dd5607e1a5592c0b5405a7cd4015413c0050803f5581fe15a6e20f2ee5203d92ccf3392419d0452eec3cbfdb20535e04400767c627a6336024242c60479410633d42886911d53d5129a, 0xcbb8797fe986c814f2919ece822b36339048bb890b0d3b6cb57811001d9f189b18387af45e50aa221a04188f2821ed6c5a15068be640690019772901ec966799c920ce82297761e5fed9029af022003b3e313d319b012121, 0x3de23a3b09e00048325ea703d9770f2ffd30d9029e5233d9d04566c6720917712161a76d96a70430a9320683ba1745769d963e07eab069aa769d4bec5af35dcffa8212a9d8f788e8ea1a4006504902380001f24192f5381e, 0x142016b06bd1625e82780003cd909065dc966799ce1e5ffa6029e52ce822b36024c81a0ee85d15da7658fa743da23a3b0a1000079b2053ca59772599e672bb49061e5ffa633a08acd8093201d963ebb890b0d52f5e6bba76, 0xba2a2503ea75dc485869db5e04400767c66997802d60162042d3a844021a42183227e278006503b81a40001e6c84832ee4b33cce70f2ffd3014f296741159b012640d07742e8aed3b2c7f0a84f5481a503a8918627aa9d76, 0xba17458fea761a76d9a20751230c4f0a10075debb2d30b6880f7c7647e6085c42853344c588100bd5604f000cc01782f00020a472218b8000079b20c30a794b2ee4b33cce576920c3cbff4c6741159b0126403b2c7f41dd0, 0x242c60a08360f60fc628169f3502bf8aa1586006500003f432abdaa154ac8288c50018572ee5203d92ccf3392419d0452eec3cbfdb20535e04400767c627a6336024242c600a04fa70504478835db900ec9f5693a5991683, 0xc966799c920ce82297761e5fed9029af022003b3e1f5693a6336024242c6186e405da0708e9d3742e5cf38e0000d280e01c0014f2a9e1510623f2ee5203d92ccf3392419d0452eec3cbfdb20535e04400767c627a6336024, 0x5db900ecb1f38754e9e03119438073d0caaf6a8f3aa54e267141a2f079260ddc452dc3280001e6c814f2965dc966799caed2418797fe98ce822b36024c807658faee242c34e1a84402ad27c9e754a9c64c0e700007b2ee52, 0xc97a9c0f65dc3cbff4c3640a7948cf6741159b19c8245dc485869db65abb7201d963e9d93ad791ec0030a88311f9772901ec966799c920ce82297761e5fed9029af022003b3e313d319b0121216305043d81fd4ec34edb2d, 0x3862e08051524f69d41a2f9a04000001e6c84832ee4b33cce70f2ffd3014f296741159b012640d07742e8aed3b2c7d7712112aa082b437200400002e35c24108cc422000036281fa70a64474f9ab0ac27dd490f23f800120, 0xa794b2ee4b33cce576920c3cbff4c6741159b0126403b2bb97811001d9f0fab49d2cc898fea7242c34edb343043faa057944016c801000014e09064bd4e07b2ee1e5ffa61b2053ca467b3a08acd8ce4122ee242c34edb2d, 0x5ffa6029e52ce822b36024c81a0ee85d15da7658f89550539c8680003cd909065dc966799ce1e5ffa6029e52ce822b36024c81a0ee85d15da7658faf024e6c541463210002e59c93975d88200013db140a6b303e13c0f364, 0x1c042080000d675580f3640a794b2ee4b33cce576920c3cbff4c6741159b0126403b2bb97811001d9f0fab49d2cc898f92161a70e561044408563b55e2e0261f5996210436d3a844032788400003cd909065dc966799ce1e, 0xc966799caed2418797fe98ce822b36024c807658faee242c34e1816508806a049e3de420000141ec2780fd56c2b9772901ec966799c920ce82297761e5fed9029af022003b3e313d319b01212163013e9c14111e20f62900, 0x45e39c002e33164000001413c07eab61509f4e04188fcbb9480f64b33cce490674114bbb0f2ff6c814d7811001d9f189e98cd809090b182821ef598f62014227a83f06242286557b542a9590510a20028401e6c814f2965d, 0x669b14700e7b4e255414e93043fa21d79440380006c51edacf0ae5dca407b2599e6724833a08a5dd8797fb640a6bc08800ecf8c4f4c66c0484858c53828223c41aedc807658fb0d3860c5422011cf2786c1043de01e67515, 0x484858c1410f632b598f60a2400705089ea0fc188c52100c4000f603f55b0ae5dca407b2599e6724833a08a5dd8797fb640a6bc08800ecf8c4f4c66c0484858c53828220d76e403b27d5a4e96645a0ee85d163fa9d869db, 0x9f4e04188f2822780f87baac0c4990cb7bcdc4353df54b4327c851aa74f15a031001acc288510004269f2b70a20000a09e03f55b0a84fa7020c47e5dca407b2599e6724833a08a5dd8797fb640a6bc08800ecf8c4f4c66c, 0x5322395351312a7fd4147506200027d53ac22f00080516a9d0f688eb52254ffa828ea144005fea0c13c00120c97a9c0f65dc3cbff4c3640a7948cf6741159b19c8245dc485869db65abc08800ecf8c4d8c65ec400330a814, 0xb56069585385489c0016c73c616001000bdf3cc2880002848325e52cbba600f19ed4f879b2339ce8bfc29aed1159b17702424390186e833b276ee831f65b7441884fb576b80d51fa70a910c270a421b428a971ed5e6bb9ef, 0x194003424e816a0032f6826d2229522970795e6bb85813c0029c297af35dc2c010a2e00435000d089a82c000d358c32f6826d39a99919ed17a333db5305014f15324c2a08b4ce3b1159b32b90e061a01936cbc8c79027851, 0xcd4ccb2b90e061a019336833d9ef15324d1c2db231e4cd1acc4a9ff5041a46557900e3a469cfb1b0b00d4a7d8c40c00069ac61a2f4665ed04da735332cae438186806d0791413530502574c8e54eca642c0b59f2add58548, 0xd4002ff6000bc0000a6b30638572f69a6a7a0b4ce306d3a2f4666a114793233320041a84188f13c0c0085150bc49ed380a5086c07c0e54ec2d401000c2a1a84188f13da6b1868ccbda09b4822d32d4c14053c7622b3668b, 0xc03808bd0d10d4bd701aa4a65814788bac262795a09e0013e689e115955544f544580602820ca13c00308a97548b2a9ed11a14b615f5c81940016909e56550e9ead013c002aa2d85a1446e05c1d60a914f51d13c0034211a, 0x6d390741306d1595ce1af9d13a758e349d3649110e9622032d908373122a4ccb7c1a2003424bb19600359d79a8151820ad2b7aa7adf5bf148328005385613ec6c0795835167e5445442e8006b3c2a0402f001ab049ed3da8, 0x13dacf0aa991a33e5584fb0f236aa2cfca88a883c8001ca23f0ddcb67194db4e41d0592345192268c1917683ba1a1816282c8789b0b23551231059ea01a3a2f49e8f4ecc5a6708dd2a8505ac02152344006a01ca23c41e53, 0xd0592345192268c1917683ba1a1816282c87a1f0b5551ee32872a990f33e6caa355120286d0e00e039e8498d5d3117471ee2dc3a43c800d0921c74800d088c473800d0886870000af35dc688da001a109d0d10014e19c653, 0x2550b840800d4186ee5b38ca6da720e82c91a28c913460c8bb41dd0d0c0b141626cae5b89318927070d7ce892ecd274de96220c8482000d087dc7f00056a71c7c000029acc1880267194c4f0bac2b4e024dabc3772db4e41, 0x5a62065783b31b114b70c2270efce18200991a026000cb013026000003682885091cb86ee5b38ca6da720e82c91a28c913460c8bb41dd0d0c0b14162606e2a52690480b1148298d36ef0840b891eafc444a287c52e257112, 0x82b22dea9eb7d6fc5204c0000c70ad380921e5655950020535980267194c4f0bab5623c41e1bb96da720e82c91a28c913460c8bb41dd0d0c0b141643d0f95d4cd049f28d5448c4167a807c509a21579540feb40362be04d]
private def sub_c_0_5 : List Nat := [0x6d3a0b21e87d14649526571e73e43cdab035487329940dab09535335a971edb8995996702e801a895795a98aa7af02211072e46348112282c204002355133383c8000280c401338ca627b59e15a70126d58ba0f2132bcd46, 0x67192152297b97a0f2982caf35dee8369d1427872a99d0da0b209925049d09a30643e8ba5580a06e206aad110d022424dabb2a1e400db0b40b61705c800400036d3354c224005cb45da0ee8686058a0abcd774e887e5580a, 0xd17a6c922f9d3a5988832f692ba74b1ee64217ccc84b0019219c653d146489a124c3772c008106d39074130645c32c1bbd22dc17dbe05f00007c2cab6a134faa221b5a0454408004e887e6704c00005359831c2a0082661b, 0x3869db458b5d1da3c050375d2cbece1392cc51b4035274c8797505f8a42c8010003babaa2805f00023c41e1bb9600408338ca6da720e82c91a28c913460c8bb21e87059a0ee86865040140f8c4167a8072e570f212d3b693, 0xc57a45f5e71900c0006843f205400031cae05359e1500555ad753f00207c028101caa6418616c36ce3240c4b97a0f2982c167741b4e8ad41a1b41641324a254113460c8b91a84c0075dd69a97a654e15408109605510b1c, 0xee598536536d2ba74168ecbd90f0de87b96725000e902a0007280a5940547069ab50ce3240e7ca6da7452e9d05904c968e269a2d831c3442c700a800c2bacd655551943944788300207c080da1a20574d0feb27652f5863, 0x2a12f4de890bfa68f26995089d85a802001a247280a5959234982c5089d85a85f000029656572cc29b29b69d14ba741641d1d97b21e8bc91a1ce1992d38c718312446032c258001ca02965657d66056bb8daabc5e95954f, 0x9ea0084055b0020c0728d10f20580000a59595cbd5a85656503b96614c12f29b695d3a0b4765ec8786f43dcb39280074879001502a30864360c0002af55d5e00a800c2a05018eb30054227ad1fa6e0596500aaaa32872830, 0x340708d4a7e8c4278006504a62180000202a05abc297a70014400300ad6a07006a49394c146482fa1e429981115a2f4666acd2bc3361e41a66c142464102003286540f20030ad40a8c25965ac5b7b6f94f03000142165016, 0x40540b57852f4e002e15212206d3d9909359ed5886a8c105695bd53d6fedf0a41020029c2b09f63604309ec36ce3241f6b97a0f2982c0a630ee8369d0da0944b0146a3a04300058397b4d682d338c1b4e8bcd479069b32, 0xd35a671868b3c89d9420b50be00072e57c2d86d9c6480bf72f2982cd17a6c4268ac5c21825992d3887d8304b001941798860000080a816c2a016bc297a7020493acab32126b3d66b5621aa30415a56f54f5bfb7c29040800, 0xba1a1b2be8ed13a4cbdae9d1a2d49c966267a445d1892042f45a800884fb45e8bd001a121a0ba001a12758b50001630db38c9172f41e53059741b4e8ad0da0b20992504a249a30645c8d42609e00039408001b4e49c0504b, 0x12a2cf500370960594ce579f227ad5dae12d4e0bc2973294856106d112a996a5c7b6e2656659c0ba954548b5d17a6c922f9276a334e91069333c266963140759081d0012ac54b38ca6da741643d0f9234519226986ee5e83, 0xba361608b5d13a4c5d27e02c003424e617400160e8b24870d8e22b16a2d4006849722d4001781e43cc2e800ca093c260000042000a8810be3942c64805986ee5e83ba1a194127467194db4e41d05a28c913460c8b90fcab, 0x6c84832ee4b33cce70f2ffd3014f296741159b012640d07742e8aed3b2c7cffa8212b1d40e800004054400161023954c85f0b186d9c648b97a0f2982cba0da745686d05904c92745044d18322e43f2ac0e84c5601444f01f, 0x5ffa633a08acd8093201d963ebb890b0d11c7b53b01d020006d3d17402a10194750860030a88f10648325ea703d974cf339c3cbff4c3640a794b3a08acd80917712161a76d7811001d9f19a65e12a10c0813f0640c80001e, 0xc966799ce1e5ffa6029e52ce822b36024c81a0ee85d15da7658faee5e04400767c6264858c65ec400330ad08b32a5e9c08311e504830360d359c2e80038769ed412745ea126804c000079b2053ca59772599e672bb49061e, 0xa6f4e05e2a402c0000108002c10ebc04ca6f4e14b8020000080b080086079b2015d304832ee1ec96bfc29e5233d9d04566c67209176e403b2c7c02d780b6880260953ffa0ee85d150417418056098002bc00503cd909065d, 0xaa6b2a9bd385485e8180bc03e0040b573ab61604f338c916bb29a440f833aad03100005801120c9794b2ee9803c0c4cf61e6c95cd9ce745fe14c472ed1159b012640d06764f6dd063e076e8a7406000001553a78ad002830, 0xa1407d6d03001404ac9d94062052bb5680b0278260f70d186d9c648b56226e45cbd0794c166651ab741b4e8a1cda1b416413241753a2822682cd8322e43f2ac170a527c0480065005c0b800684222174006844ac13000002, 0x5945ea88d0a0600c40a565ae6126d709eb064b6d8ad8098a9ae45c757cae6a6031000136e304c00000aa9aca2f40c28551102405b0ad76ad01a024dab13d6c16c5c8b8ca981880002c00aa9d3c568b2a9bd385485e85e511, 0x2204005940ea1dc0061511e20c225930ee2b053657ca6599b4e8a5d3a088868ecbd90f45e48d0e70d7c93b325a7193b55249a599084c3321d400660cb0130260006946a04e0756f61300061502423c4181600554e9e2b4, 0x2423c4181600554e9e2b459420418058cae02b0b338c90177298b36d3a2b50089d0464aa213458164c3989c221a2c922f9d3ad274b32109866456000d089704e000d081cc39800102a8b562c222ab4150d09112000085a8, 0x554e9e2b402cb283a99c9f22581809e02c0001881202c00aa9d3c5681d4c059407a2b040d44060a727c89613c1d4002a2d59635612d2b5007c560000620480b002aa74f15a07507a204560305393e44b09e0ea00018e15, 0xaa78448a2a0a7381878d7802a0581800014848325e52cbba600f19ec3c70db2339ce8bfc29aed1159b01223ac80880ecb1f0b6a3e6981600016aff5d80fa2780900000554e9e2b40240c43b83d10205abb57302800800012, 0x65cd21a180bbfd7630b61b67192349e8fc35870210a03bc84ae83695fcba7428b4d1a4e721b063a288d1727450933c3a80002216aec29b26f556a221b11351ae0a955434e418800004046ff00402551820eacb7d6fd62d08, 0xbfd54e9e2ca5800c6b40dba88226a309158ab0ab85bd08ea7a91d3954a0c4000020b57faec2951041f70db38c9195c4f5cbd0794c165abba0da745049d0da0b20992a729d141134534c183aa1f45da2667e9b27622400666, 0x6253450508c22a9152d39c0c3c400de6b3256edea9ed596fadf8a4a8d5e00b0310000082d5febb01f44f049b562900014d004046ec0a0a8c2083e84b1400000105abfcb156121bb7b6f96029e9eaa9152d3914000001011, 0xd05a67180286d3a2f3568e3c8cc8870b65082b0ffe800d2da05a000d099fc560001342149064bca59774c01e29267b0f3646739d17f8535da22b362f05dc09090910c80c60071d92c19f18f8d214000001011bfc012f7dd9, 0x404418d93b2818831844a1016aff5ef00b51962ac2b7d6f54f0a0a4611ed759a16986d9c648b97a0f2982cba0da745686d05904c92825124d18322e46a1c06183b31a2ce228ad184e0c5a80001595c2d5fecbda69a9e68, 0x1041f70db38c900284f5cbd0794c165abb5d741b4e8a093997320bad0da0b2099254c9d141134a60c196a21f45d2ac1713e17a2242eaa25982ceb70a50620002d5efbb37f870dbbbc24045e8001457d96a5bd528b305d000, 0x5940282ecab1660b85293e0ba0000a508aa78454bd5e0038230809b16a000010110b56b809005a8d666cd55659405288d0aa9ab696c5c8b8eae556580436600448000040442d5efbb214aff5d8062112c9d94a10b285aa95, 0xca74e43ed89cc99942e8bd00d42800acab414204c806000b456656e17a000015d852b4e43edfe0082d5650d10bb42a9e2d13015102e80010586ee5dfe0face329b69c83a0b2468a3244d18322ebb087c16683ba1a1941274, 0x1fa3100005d59554f59815028174005110d039ae405d0000c401011bdf764295febb02e9665bd5855194a8a454d4c16a5c800cabea9acaa234287300600000aec5efbb21485d011bfcb32deac2a8ca994ad305a972041338, 0x33d879b2339ce8bfc29aed1159b0126403fe81cf2c7d19400327e504b43480064fca098c658000b57f8660c4ca6ce0beb53cd1a2c1468e4088304a8c316d1f4f28ca000da745682c8397b0de48b97a0c16192ba04d343306, 0xb90b7d6c2bdb41650318621400285a616c36ce3240f7b97a0f2982cba0da745686d05904c92825124d18322e46b2be0783b230dd882b8388a3086d800a134429cad81954446d0000b57f86564bca59740f0cb1a48470b699, 0x52a29153530b76b502e8000620080885abfc010035ab25c004095460836f54f5239e9495689230ba86c6d0db59554c70297af0018005530282d6bcd51a13441542d8b414bd5c8e00001696881102410491dbdbfd7be88868, 0xea001612c5b7c224005d8a754754a861062000015fe0622240305d5856f80b2c500c0002ed5302c0575981402c00284611aa600aff004585ab2df5bf228a800b539c0c3c45257802c000015efbb2148185ab174046ec546, 0x1c075c6d000d0930070000d092446d800d1e7a23f8da000ce329e57149a3b49ae927229000657d17a6c9d8a400020b0ddcbbfc1f59c6536d390741648d146489a30645d7610f82cd07743432824e995d4d07599fa249de9b, 0x174046ff004bb0b2844d46b1b7054a8820faa9a99d3ac2d86d9c6480141a16a2a1b97a0f2982ca6171ee8369d1581b43682c8264800a7450590c9a68760c87d174ab11c2cf50075a88af8524cf30891d204422dc368920db, 0xaf033c00546082b14678cf00036c03002bdf764295febb004ad5dae174b31535bda66b096a5b71c000001006062046ff004bdf764295d80616aed70ba1b54230891458456ea329554d4cd6a530c0c3c6f30db0017beec852, 0xa103856500a16985b0db38c90292e5e83ca60b2e8369d15a1b41641324a094493460c8b91acaf9b00ecc6c45184e0c7bd5553439abc81419e002bc565accabc73000a3944a85ebd0d0384000020237f8020cfaa78454b8f1, 0x62a905e068aa784465297a4a398788b500036c01006062046ff004a0a38002d46a17449615bd59833e7a523572021520b517802000002bfc010030e000b42c6d811a8cb0adeacc25d6ae828310b57bf03df80c6188500cf, 0xb2828004000004046ff004bb0018188db010a5430d46a16b0adeaccb564b85ad089eb48c70e075477e0678a0aa26000a544af0a68030001882d329b3819e000015fe00801aec00852a186858db023519615bd5984bad5d12, 0x237614ad465856f4308060b4b28678bca14a7a7a0a0b295441eab2028056c021b0622d40005a5a2044090412476f4655110d17216fabdb41650500c416994d9c0310000c0015fe0237614ad465856f4035089ea33d59593, 0x102d708831188282a6cf41e20200005acae31329b382fad4f3468bcd40a3471e46644385b07e158da3400c400000aec2950c22d6ccd53b56021528300235180305ab2954485814a9a05418a1b062002d580854a0c0015fe, 0x58422423dbfa100594fd3a02c00001011bfd7614ad465856f404031b5cb30238895414200400001000aff011bb0a56a32c2b7a18403030188b32ccd5602953450594b00ac8188000057f808dd852b519615bd0096ac97030, 0x5049d2c4dc000cb2868ac40155b41ecabb280b84713e166294188000057beec85217402003011bfc012ec016a8d7042e87d54d4ea99ad4a600c5650d15895c2df0142b77980b000c0d423089141e256ef3031000020015fe, 0x237beec852bfd76332e64174059665bd5855184107d54cce2dbe535a972299849a720c684553548abc4cda00021668d01600000808dfeb7ab0aa3082c3772c3eb38ca6da720e82c91a28c913460c8baec21f059a0ee8686, 0x6d3a2b43682c8264941289268c19172350e030c1d8b3d402b42e83db2818c312b94bb72010dc511303cc6c4570630844800c3772c8c2286ecdde60958d2da54448000d40542e800537446852da558aaee403100002003002, 0x2d6b809030082016a35bda17666ab29e59405280d7806286c448a0b006000b0000100080b5ae02404420dbd06001685a9e0b551accacaaac052bc031aaab4891d30a0226842806bfd7bc5a00ac36ce3245cbd0794c165d0, 0xa7348c528a50000175e90952ea912251118eb6aaa1315b029400539a46a91220ce1120000b5ab00416aff64bca59740f616d3267b0f3646739d17f85312abb44566c049903419d93ff7418fdd15081a4348000100080885a, 0xd0da0b2099251390c9a68760c8d4380c3167a8044e0753d7e052d050c618b44e8f2f7a358869111ba574b32335027c0300032595ed5841b7ba2f4d9245f3a7488349d2cc84528630c46a04f8a50016ac20dbda0b6514f03d, 0xd1ec584d0850c618844b23d2da54b014e6ee27c000630c46a04f889001416a8a9e0294e6bc2970e00009754d9e83c43480000405ad5812022106de830bfc0109700800c168348b4c2d86d9c64814972f41e53059741b4e8a, 0xd17a302988ad1c08b3de2a16d9b19268311374052889001a10ba0a500195d9c64814994f4519226827f45e9b248be74e9106aa2274b32113e00344e4867194f45192268da741643d0e5ec5268dd2386ee5e83ba1a1b13616, 0xca0988180000040470a80653d4e15200803e4bd6e0160000468b8f21e602000615a6ea78030000057f80201101005ad5812060106de806a1154f088690e0224010001122804480013f97b4d35308da0b4c99ec600a1b4e3b, 0x9e94754f070000a94010c4c2aa7a8e9af52f5504f800a8151967adca9a016c9d0153d42e9d2cc5495f885ac0a84a5eaa5791800c034b38c9194d221950e00015265ed34d4f41699c60da745e8ccd59199919a4e117434800, 0xc27c6209f00192f2965d03c1af0b69933d879b25566739d17f853186b317688acd93d177024242a7b2030da6f470f2a074037f908c7d12a27c0054000551967adc08353402d930e0a9485cf75815084f86baad5e566297, 0xc90292e5e83ca60b1225d06d3a28cae86d05904c92825124d18322e46b360500000040c1522dca15a69a9e680d38c01468b12ba389ea0416d235038a000157aaea9713e00002d40a9b7e038006bfc0104fd01c0d81c38000, 0x5ab4bed02a71800002d4f900d485528b50018569129e1680035457f14a000448700258554f0a503f5fe85acc0e00004487002401b0aa9ea70a92c98025b84bc85d0ba2e2f16653b13e280358a50000096e2a40602830db38, 0x1680028555529a294004f726e1c00010b19aa6c308001120583804f14ab305a0040c2a7b0350b002058000160e022452acc1697600104a16b6bec9d0152a186a6d560d63027f2c03be1840000254b42885cf735eb2a882bd, 0x5aa2d09881516a300000b5c9794b2e81ec2da64cf61e6c8ce73a2ff0a6bb44566c049900ecb1f0b62d4002130b616c00205cbda69a9e82d338c014369c77a2f4666a0a6228f20d3044cc8dd1a05179b2330b5000b5d6a897, 0xca60b2e8369d15a1b416413249d14113460c87d170c72db50966ccf19543d6555506233c002d75ab6e865000c3772d9c6536d390741648d146489a30643e0b341dd0d0c9d0522af40a336678c700000aa316d14ab2a87ad7, 0xc2b7f80161b671920525cbd0794c165d06d3a2b43682c826494113460c8b86daa44886546d800c2b4e537a1798e36c00615bb00094a8820fb4e59c648060a9329a4432a34400061bfd760010c01041f70db38c90292e5e83, 0x595552a150f5aeaa04b8cf00005aca0020953e29fa9ec2a18467d9ab5e0140904a00005aca0020953e29f8610e06014f615bb160c678d1a8c5b46d86baf00545a8cf000008180dbd341a74ce30a738ef459e4d92a2c6d800, 0x1406014b8012db518d609f0d75cc67800bfc31325e52cba07908e16d3267b0f3646739d17f8531862557688acd8093202073fe7963e8c4000008252ccb60b72d6016b28a7b0ad25a4804952091a8d5450dd5519b59967980, 0xc81a0cec9edba0c7c0edd14e836c002a50046bf25e52cba07b0b69933d879b2339ce8bfc298c35da22b36024c81a0d039d9ba0c7ee8a8b1623440004a59805aca002b616b16e0cfa0a3100353854b42885cf7594206aa596, 0xb5a05a8289f0b43104f80002d414252cc00433d6ddadb2801a9c4fd54b42885aca1023440f80713ea646d869c903813089f000ce329e4848865470000c9794b2e81e0d785b4c99ec3cd92b9b39ce8bfc2988e5da22b36024, 0x3581280001f25eb700b000a6f4e1520020100040f8105b83ce8500800005825011c2a0194f5389faa91580080200040300002c008252cc19eb6ed689f53d85692dd80b404862551a721c1521801801280004a59800867adb, 0xaba312b9ded1817b2ef5e9bbf79cad8cf0017aeacde9bce300adddebbe31000661cc4768600005481a4700b100000b25e52cba07b0b69933d879b2339ce8bfc298c35da22b36024c81a0d039d9ba0c7ee8a8b16227c0009e, 0xba0c7c0edd14e8300006844f2300002c00560ac006151215cd53dee18177aef95b18979c68de9120002f6dec1a2002c987f5801fc000025480188a2c2b1a05aa36155b94842509013e0c0500b121764e9e8630c4ae54bdee, 0x528a98600000fe0428b8010fe00004537a70a9003114004b0aa358db82a7c0b5121783c867cf953350aae87f0c61884802bb04b6c6007f00030325e52cba07b0b69933d879b2339ce8bfc2988e5da22b36024c81a0cec9ed, 0xbce346f487f001760088cfa8ca569d05a025aa2e08c0a176f88a51c1b4b106d00014400a9d53054cb5ea352e5844506d8000b57f8012c259f6f867800c0c4ba872d4188002ff004bdf766ec00100b81a87295a034155cd33, 0xfbaa0625be2376bc5d2a6b7630067800b1b51afb15b54d6ec600c4c0d79800a96aac31000501a60ae462000092b52980c00000183fdd8bdf7f82905abb2010088c0a17448620cfa8c0494aea85a97b86d8da30a56efdde6, 0x19f8544788300d92f2965d03c10c4fe1633c04040e7400222893da70795556229bae00f00001010200493da7a1555452ac45375c06d8005b81c46d0005b61c6d80710001fc03002bb17beff0520b57640201119f51809295, 0xc2a23c418060053e56e0db079484128772363982198fa84a6d6053e1cc000012dc0b186d9c648b97a0f2982cba0da745686d05904c9282268c19170c7a84380730003beb007000000c1fc012dc1b60f04f03c0000096e07f, 0x1b6ac06c2c19f95214daafaec39c000cfc2a1fc0300203e1c46dab00ac36160cfca903a07380019f8543f8060043987381f0e236d580561b0b067e53e1d03980029b55f574740000fe018012dc07836c28ab01ce0003f8cf, 0x9f2b706d8e955e202b1a9613f5dc180e51e785b0db38c9172f2982c6d3a28ac884c8264b45934386c189231c46a8847a8e6001a125e0f50000c16e69ad338c3459e41a6a2c928f30015dab9a961d20006787f00c00873adc, 0xfe33f0ad7552d5dc730e953223c4184d00c0096e0db33958d652d313f43c180e536aaa079dc7c2d86d9c648148ae6e5e83ca60b2c9dd06d3a28ac88419ba1b20992504a249a30645c8d66c0e700033f0a87f00c008730e7, 0x248be74eb55d2cc842b9991fa00325e52cba07b0b69933d879b2339ce8bfc2988e5da22b36024c81a0cec9edba0c7c0edd14e8074000e619f8543f8021d35d54ca96aee39c0f871aac6716550f554aa1135c7afeae473800, 0xe20f0da8250960000107f19f854388f06d3a0b21e871cb95c4788355171d138a93a8984ac8fe5d27b9041020e200342488204003421a51fc0003f8cfc2a23c41e570b0ce3240a4ca6da7456823241cc9a166220ba74768b, 0x6d3a2b43682c826493a282268c190fa2e99e12eaed4252cb36a5566b344282580019e10c2f858c3772d9c6536d390741648d146489a30643e0b341dd0d0ca093a0e545d2ac4a8b306e3994c84ba1e1ff0a88f10613553002, 0xb823980107f19f8546d19c5943c06d88f1076355b04b1d0abe90d5d1d20f14b01d1fab015ad42a94b36d859a2140f0000e60041fc67e151b43c0ce2b65940186d88f10639c0e8581fb86d9c648148335605cbd0794c165d0, 0x59a36ed85b103a1241e0000780083f8cfc2a3696104b02000493da7338294ceab4a8412c002c202013c00acb24f3e4ce04b0000083f8cfc2a368035c11cc3c0ce2ca56f6341e2b6b77681702aa04c3a552aa6a580f000006, 0xc2a36803546ae57046dab01b0b067bd3e5360180003c0041fc67e151b401b565beb7e36c03acfa8cac06c58558201c00007a80362c2ac100e00067e150fe01825eac0795ac74aaf0780001e0020fe33f0a8da00d6fadfacf, 0xe00001007a8c044046151b401ae000510249ed38a5588ad2a103c000014035bd004b0aff04fa2e49ed3e15082b155a0daa84294038000041fc67e151b40f00280700cb0827927b4e10452ac5569508030000780083f8cf, 0x5654f425800c0d822ac840c2026c2000000e7615781f07800b0a88311e3a40e89e04b48470077096000038115601586c2c19ee3c29f0e31d00041e00000c00802807a8d5bc08e150103694b579078ac02b0d8abab055753e, 0xe06015cda0b90b7d6adafd3d5b6fc8b70be0002d007025aa03edd852ab282b50aaab4e54d849aac158000070fa168012caa155554d0752f8aca9e85600001c0100103e7615784bbb00114a87dc0d4e4202caa34a683a97c, 0x300b016685f53343d550700be000382e4b901c0005935c8ae6e3870001576b6a960be00025806b7ab081e589b8001c015d8bde1482d5d90080494a87dbedaa1530c4b6e1582faafa7c601602b9b41721720560000180155d, 0xb7ab0ae00070be1c43a8e903a17c00056c2a23c4184b00d6f5615c000e00838d5d1d2a584f56d04ab343a8000ac12c035bd5840f2c4807004abc52d3e300b003bd2109400d69db7573682e42e40e2000038060053e4781f4, 0xc2b496ec052024a543edf6b5ea98605a0b90b7c5b87100000497840ab353802296c2a17c0000259ab296250aaab426aa29a0ac0001e00709615b0a85f5946728555514b3e54d8e9aac0744f049d5012c00056c2a12c1e006, 0x11e3a54b025aba1280f87100001d4e0e85373e400d760800744f004d516bf0a84903a000035bd58570025d420ac00966807a1417eae8711d2a580ede62b61d69084ab616c42485f0017beec875000158012cd00d7e403dbd, 0x43e8b82b1bd386a2c92812000b2803aaf0056bc248c0a73720205a0a1e1654bd540ac001722a856b33c200000960f0035bd58570003802a857e5668560be076aad6e0e2168020120fa103545af003a7aae81d00001f0a883, 0x6388842b00067194db4e82c87a1f240071cb95d578024c23f8acae93dc8208105600001c0eaafa7c294035bd0057602905a024a544107dbec0c35461b671920520e554d72f41e53059741b4e8ad0da0b209924e8a089a306, 0xac62014b0c8aef79ef4deb00355824856cbda69a98f3d05a6718028b60da71de8bd199a82988a1a608b233323746833628a8cc12c000071caabc0161b671922e5e536d3a2b416413244d183056b600c11a959d16490e18f5, 0x57289eca0a956a75267a611fc565749ee4104081b80000e1630ddcb67194db4e41d0592345192268c191702cd07743432820258544788303a0f00109ea420943b8c70ac0000e8071ca12c090d8c2aabc035bd5840f2c4802, 0x7801c2585606f3e5532990460dc00006b7ab0adb81d00e3972b812c2a23c418a5594abe9f03cb120082c61b671920525cbd0794c165d06d3a2b43682c826493a282c864d343b0643e8ba5589506e2cc2b4f953343c205c8, 0x24b706d05ac2a04800006b7ab080383c03aabc52aca0258544188f06f92f2965d03c10f0b69933d879b2563100ce73a2ff0a627d4b08acd8bc27cd775dc09090910532c600750fcf8aa954313b6f720a089d0240000901d, 0xb6ab54ce037b6cb1adbd2cc9794b2e81e1a585b4c99ed4f879b2339ce8bfc298925da22b362ee0484872030d3fe83cedc90078000c02be06e00009006b7ab0ae0007004b6d6e05a0114de9c5829f2a7c15a99a8407400002, 0xf7602901152b7dac4d0554d6de99ab90220000e81200d6f5615c000e0082d008a6f4e27ca9f1e0a66a11f40781a458e484c20f00001d00e0482d0089f23c29c006b7ab0ae053753ea66a11f40055b40fd1254a2f2aeaa7, 0x484432000ed067673e5d063e7d6e8a844e93a408800c9f941258110000480e83c0234de9c00854827e908080000f00e81200d6f5610070114de9c58954942a7bd2109428001ab55a7652dbab65734480400002401adeac2, 0xcae438566806d1a640401000369f459e4508d4c1400a0057fa8be151b449c27a89186388050000117f808001a2f854010da24e2947497aaaaa6ed3807c9794b2e81e0640470b69933d879b2339ce8bfc29aed1159b1782ee, 0x10257d3081d0000472b8080bd7f808001a2f854010da24e29474e01aaa01cce65ed34d4f34682c600a1b4e8bcd423b471e43e4cc8870b6159a01b42740153e4fc27c0251d005000ca094409000023a6b1865ed04da735332, 0x1020070ad1724f69c6d17aaaa2954d8e9aac0442480ac36ce3240a4b97a0f2982cba0da745686d05904c9274268c190f81db60b2d44a35b813456229aa853d9590020000299c65302392001008bfc04000d17c2a36ad3927, 0xaeca98050110140000101114544e85539a0820c24abc583716bf04d0a43befb5b3022002ff50d0220014d2a4a8608d50852b677d805000005478bc06c0100000f36400e000015aab520040300000401ade807010042ff04f, 0x55ea6c74553aec004362d754d46ee288309a0f0002d755554c1900000467285555a26abd568081bea6c055765aea9ae28a21fe3ec08df60a58546a08303a002d9aa2d580440000200d5555783da7867289aada1437d4dd68, 0xb93851ca84b00000851051d51486ecad40d9782f15aeb5f558ad0b154f4e6f304a000b4d53521bb010c0000200d44c1950f1be0f29f0cd08011169ab80a20f000002a2771687aa40894e55f883022136fb05208000001513, 0x9fb6513e2299a8160000020ad478040010d84bc080270ac0000100603ab2689832a1e0f021803b8a9d10f84a5128d6560e50978544188f09a158000021443ec7f8520ea1b2fb5e2abb6f4ad2a7bcd4e48a08513412c25800, 0xca6da720e82d146489a3060ac036908f01480755aa8946b4de9c2c953354c661950b0ada892bea58b4eaed171d74f721e87c4164d212b90c571c4cdb51136f965890b189d10fcac05c612218b82e0508a1bbe7741e017000, 0xb000003353c3772d9c6536d39074168a3244d18302cc2da0ee86860ac03690a35512074782b55922929bd38532332a99950b00b9608592db50ac729fb817044482e0009f114cd40b20000302c6a785b0ddcbd0774343338, 0xd1da274789c5d21c58b32f0b2598ae9280fa1f4006848521f400338ca6da720e82268c186605fd13a4c38a710f0003424e30e20006668b24870c2f31c43217c0068496c1780061511e20d9c6536d38586c592b1e3a8310be, 0xb9171ce007f102001a5660cb01fc3f800c881fc3f8001f421dbf07f00023c41b69c83a0983643d0fa2b2b87dd17a6c922f9d3a5988805e6aacbd74e96390c843f99941015c2c87d001a124007f000da720e8260d90f13657, 0x3244d1830561e0ad406e1559390f43e26149a8290a8946a0b84188f0b01e284023a1eb4c3e881d13a3cbd89cd1ac582ce9111ab54bf695b9171f4b07f6467001700011e20f2be8bd364917ce9d220d574b32133215c2cad5, 0xc2a20744e24439309374cc24a87c728e90aa0019c6536d3a0b21e87c3772f41dd0d0d95d44a8b0abaa1c6693193a2c1004200048005b380858757c534a6e1940580000cd4f0b01d05986ee5e83ba1a199c6536d39074168a, 0x19a9b38ca6da720e82d146489a306c3772f41dd0d0c2930b6a00580756485601a3c30aab505ca954e508a6e02e8788f0b01dd608420aa8d412d630ca5b6a111559a0b8006841261940000d54b4dc3ba294f808d5c29c, 0x9b4aee28210641f4000065b986ee5d089eaac82aa8946a1f70ad3704602c478775821fec958f0c61885f0810000095c059a262a83f8000040343ad13010b6969811bc01f4000020a3aa28fdaebb37602900d17544d53055, 0xaa72b0728030000080335367194f545ae10225a9c24407c3394cd53104000015d80a40343ad13174a9840800004b719c6536d390741306c3772f41dd0d0c2930b08154aa906f5130114e44187dd516b82487d0000183ead3, 0x5b8b607a5c85b20deb454455824c0000200cd4c16338ca7a28c91340fab71b4e41d04c1b0ddcbd077434308200744d4c8ccaa74f01eac919d3da88ad81e97216c837ad1511560900000191aa895b8b6969d11006b253a21f, 0x30910c5c1703702c8a18951ee1a2d187c132b04c00ea0b027039c0f2484411244c0f8002a221b5a36ec4c8000054f70ad11c4d95ec0d680280c6ad801b460dc51cfca8886ea63fe0b24555c873b8f6dcb29621d8fa44a800, 0xaab2559003a221f15786aa874f5682d8a897201b80300001801090058d4f0ddcbd0774343338ca6da720e82d146489a3060fab702a803a2603411d37c2b4216497aa228d544cf556590f438a4c2d95c74a7443f2b049d3d]
private def sub_c_0_6 : List Nat := [0x2f68090512cd23060c310589e2640054608364eca2a0b7b6f844895000b04c054608364d505bdb7c2243e0000040184405d05c00003028166d4c166a0c36ce2e5e83ca7741b4e8ad0da0b20992268c18172dc0fa242844f5, 0xd44c140076a786ee5b38ca6da720e82d146489a30646ba0ee8686058a2401805ac0052bc55cc87a1c520b302a0b96492738e3e284599198a5e7b07c12a54f0ad389f623c24a7c4535f25724d14f0050cb1c3869c745cdf, 0xe00c028995b4b4e88d2c59214accdf6247ab1688990000080302800ed4f0ddcb67194db4e41d05a28c913460c8d741dd0d0c0b14480300b5800a57814968c4cd53a780f5648bca220c41b8934375182cdef9f826400002, 0xac0052bc099d516b84e513b461a16cad45934bea9d08bcc1240aa97a703e0a9875a8c56d5004713200001006b5daa028805ac0052bc2daa22b26a9d0802aa5c7c09b12d4e04e0000a41d45d2b8a8d4115029d08e26c00006, 0x1ae280000750a57faf7aa55481129c8d7bcd7daf115a13e0000100600e00c02d600295e04cd0a216b26a9d08b320554bd6613d7bc4d8990000084d89fa2626c00153a8ca814e84713e0030ad380922780000200c01c01805, 0x436e0624b1160642238c7190fcdf6103226f68580005c66f0640005c665c63800ca0998620005737ac68dee180002a3593b28a74808b80015110daa1b822dc000520ea2e850153a8d64eca29db7a405660a30017faf7d04, 0x5a440689808adc56d46a395208ec6f849bd0e1ef50c01a37b8585b9588192dc0c79622bcc738488e4d832000c882bc57800ca09a46380000c01c1435367194db4e41d05a28c913460d86ee5a39d077434302c51b7bf130b3, 0xa260229cde6092568addabbc4b4c320000040183a852bde016b0014af1570038286a6ce329b69c83a0b45192268c1b1061bb97a0ee8686c2c0b05989fa113d56485dacb997320ba146a6aaa8bd16eb04c00eaa8d64c5c062, 0x5128d564a9b0bb5569e03d13e2be89a6f42e2c020a7c45330832000004016b05bd160b04c0593170224580005375109beac1600016d2d3bec0445780000c0083a805ac0052bc02800ed4d9c6530c80f40a8f80bb42152aa4, 0xc2a1dd60d444364dc8a8b75a13d86380000d8540a599a16b254d85daab4f01e8775835110d93722a2dd684f61800000300200b5800a57800e0a1a9b38ca6da720e82d146489a306c3772f41dd0d0c0b2f78520c96baccd0b, 0x54a33c0000200e00c02d60050d4d9c6530295e04c8641803204c8001900229baa5190000016150280a003b53c2c37c4b29b106126b2d661913d552aa4a26b4c268c919000295dc55503240002800ed4c63a523ec3200029b, 0x40196e005ac00a003b53c2c2cf5002cc2a33c6fa9b1061854b575a7c1083bd660b0b04248d11a55e05a8420005b6a111559a34800007050d4d9c6536d39074168a3244d18361bb97a0ee86861480b0d30591a200004537, 0x1c14353c3772f41dd0d0c0b2d78d151234400006004b7002d6053755564861bfd5182216da1eb5e898d9160350000065b955564b38ca6da720e8260d86ee5e83ba1a1852205b5f3d8d3581512a902cd0f5ae1c069800, 0x268c1b0ddcbd07743430a4058a251acd41be001668ca194002ff5efa1f6815284b1ae36c0000200cb7002d6053755564d3e0c210aff5efbb001c1435367194f451922680b0698d45825b6a10d159a32a87da054a12c6b8d8, 0x53755564d3e0c210af7807050d4d9c6536d39074168a3244d18361bb97a0ee868605835160a7c4525b6a10db5af44ed195319437f5469e5a95bee3acc5bf705508e01a80034216b1c0000038286a6ce329b69c83a0b45192, 0x5128d6610db0013da9ea9a1b0000010065b8016b029b0c3555648d4af14f54b0b4a1ea95525391a8000030025b8016b029baaab2430842bb00a003b531b035102cf654943d6bae4b4771c4bad4acc35000006004b7002d60, 0xa38b24be5551b0aca810db02aabb4f2a7d5028944a355a72a6649310545fe1f9052e037c108b275aed43a02a000d283a07400001c1435367194f4561b20651cc3c171be0032802a0540000316da855196227c453702e0998, 0xe0a1a9b38ca6da720e82d146489a306c3772f41dd0d0c00c0282cbde1442c28946b4783c042000008030995b801c1435367194db4e41d05a28c913460d86ee5e83ba1a1801805ac029016042bde3500450ba24a9537a17, 0x2aa1782fb5526044e8f013848e7c1a013000d280981300001801042132b701510b00e0a1a9b38ca6da720e82d146489a306c3772f41dd0d0c2900182c5128d43c059a2751820ad75a6b3ed9074000018010995b80a885cf7, 0xd0c00c028a40581e02cd13a3d5196b96db400dc2f0b2001aa2d78495a94bc2f0000040184cadc055428038286a6ce329b69c83a0b45192268c1b21e87c4186ee580300a29059ea005995d45e93639a2f4d92446ebe410697, 0xe9aa290dafccb9902907517404c5923763870f45871d1e9bc5cb2fa3c35c24593b2859c0980000c008038995b80a885cf60509103a6a8a436bf328130854f54bd0a5933dda9b38ca6da720e82d146489a306c3772f41dd0, 0x5721ea9787a001652c90591640002885e0b2afaca0740008d4d36a80bcb516fdc70b0002f785809000003002132b701510b9ec01c01805a1449c1435367194db4e41d05a28c913460d86ee5e83ba1a1b0b0b3d400b122042, 0xd0c00c028a405804e8e50f5af68c24058513aa2d785e5a8b7ee3813000008030055b942964d1ca1eb5ed18582173dc3a0700b0000030025b93dc02d0a59343d6bda32162c95f51c0b21e838070000a251a859a8d64eca16d, 0x3810e41a0a970c0800000200b5816b8b45ab5e2e38700e8b04c05935721d00016da843283a00002a2010287000000ad1da05ae160000060042656e02aa14b2485cf700e0a1a9b38ca6da720e82d146489a306c3772f41dd0, 0x6a6ce329e8a6d3a0b21e871320b145e93d37a5f0ddcbd0774343289d5195c59ea0d160809800300ab701550a24e04cb32e941050c88192268490522f96aba599088d2aba76908045939071050f052b5d6ada30a971d6a0ff, 0x18150995b94840980716200c02d0a5921608584a1400a40000600404c4cadc05442c038286a6ce329b69c83a0b45192268c1b0ddcbd077434302c512a2e90e936388dc100b10be2828984a5af7141000000401814007, 0x3244d183560c3772c160b10528d43c504a7203c1000000403e8980f000b4c512a701f7983a95a2b7788078000400a84cadc00e0a1a9b38ca6da720e82d146489a306c3772f41dd0d0c0b2908291981e137a370e2c70e1829, 0xd1464b0ddcbd077434302cc2c15806aa5a42a251a8780260000302800ed4c01805132b701550a9ee42d648130b01d287820006000210200400000100600e00c028995b80aa852c90b00800990b050d4d9c6536d39074168a, 0x54e0105159c1403c4a9d2fb28af81500000cb7085d780e00a4b6d42a9551ab791b11340c69615a7254c1480000cb7085ac130151ac9d0459e1f2b6d21112a76df0290013de9f2a55360201000000614d9c6536d3a0980e48, 0x1620a41480000401802d605b80a552d13010b5d4d82aaaab241480000401802d605b942814ac91680a8148000040196e338ca6da70b005ac169c152a51bc020308480801106b82a000008030050b169eb06115b842c14839, 0x400a4154f6548ce329e484883382c03900614db4e82603a28c961bb97a0ee8686058a251a8780800000153d9eca5d52513a3c0d15fabeb280e400002a2617969d2c0960d00000621618552808054000012dc026016b0020, 0x802d600280aaa9d9902b5984f0420a80004ddef084000032a452e912a98ce0800000100667194f242dc026016b00200520aa7b53d548a5d220ce0b00e4206a8a436bcca6c253b50aa32c1052000030025b804c02d60, 0xaf01002405e01e254090fc01e0029cd0401e03c006a812c1082f00000c0516485da780f67b0560bd4456d0930ba0004f8c70bc000010bca3ca942b00000401814b38ca792009805ac0052bc0400a8b268555554aa6c04013, 0xb5800a338ca75e3240400bb54c0ad996d385807aa51bd44c04539106126d58af5a61482680f0000180164867194c02d600295e02006838ead407d1ea70108245ab01e0004a953090000010060d0ad724338ca6016b0014, 0x9d6baccad314404c14821b8c1380068409c138005abacab4c51013052aa2e3070001983678290019808601300000801b38c9194c14813120016b0014af01002ed53b3203ed1d12b40aa2e32d3d5027024aa5a7203c00002, 0x50716c198000055e002d6064cda345e8e16c2980704e1989c438045d5025860d46540a7423845000da33e2890fc81c2289e3c55964fa7508a0000327154b6bacc87e5926c141e15d9716c3800000401a89d3910623ccc870, 0xc7608b361e46a60cd6e28b0400ab648399ed4129cac11a41154b033000b72bc0151002d42280000c03f4d699c76b731868b3c8a2f64aa4163429648580720e40000200c016b068bd1991819d7808aa914b99a4e154d649b0, 0x33d9a1a6e6a66595c870acd00da345e8e16c79002d6006747a85d120aca94662710d169c5f817aa75e00aa971f14e03f042d5005c0000200b58007e9ac61a672f0030a667b3434dcd4ccb2b90e159a0345e8ccf78a99208a, 0x6a7a33231e4c760cd5204e5b8a2e7b90ba15b241cab60021b008027072000010060669c0cd2a408b44e8f0010d80435d827aa64bd57ada36d4442700000ca646ad5308a0029c53a01a0cc0000200c03f4d630d3397801853, 0xcbc00c2999ecd0d3735332cae438566806d1a2cf204324b7154484a09400001006a269c0cd2a45b91756bcf721742821d3d5937154b84e0680d0002bf57d6502700000c0080b80fd358c34ce5e00614ccf66869b9a99968b, 0xa260d2855115b40d00000200c03f4d699c619780185333d9a1a6e6ad16d4f4664666405c1c834a26a90f22c906554d578e552e9d87c54353e1296d05654cb4ebad77d020d0005b2a597d82905600000a8981701fa6b18699, 0x8604c218000acaa809aa65a77604b07000001aa9d3c59215a88856000ab56d53eaaaacc2b00000c008068cc5329c70aecb17e0f75f0969f67f82500002e03f4d630d16d4f466463c9a6552270068330228bf068000012a4, 0x11479011646cf78a99910ecd8c905668064c05c1c834086a9433d13a7223ccc84a0e028809829064086e300f000a9969dd812c1c00019911eb716b81354cb4c74d6355e1280000209544e9c88311e664218430001c16e2d7, 0x5aeaaa9e0170019633001702e001a50d010e58dbd017000079b2120cbb92ccf339c3cbff4c053ca59d04566c04990341dd0ba2bb4ecb1f4f8048fc4740260000100600614f2b80fcbda69a9e68d3267b1834dc77a2f4666a, 0x45f36810800c978580f65d33cce729674115a6429e1e5ff9b012640d07742e8aee5e04400767c626bb4ecb1f242c630add8bde9d0471ed02605c06817001856ec2a60a57dade8a2a734048a16010a26844817b29716e32ba, 0x2c3700800038679d4c8565b8a2d04c9a0440004182104200325e16d4e07b2e99e6738797fe9904994b3a08a5dc485869db65ac6047941042a9969dd81d2203546d252d5901080000c70c5109db8b719700325248f164a83, 0x2000001006a26a94e183daa74f164a8345f42a88cc81268627b01600000b2ee5203d92ccf339c2d9d0452eec3cbfc29af022003b3e313d4fa6736024242c34edb2d5db900ecb1f02e08419aa44309c01151e0021b008027, 0x85aa011000a713ec4b1ec12a08800006386b2541a2f9a0084001c35b8a2d04c9a02e0000164bc2da9c0f65d33cce70f2ffd3394b3a08a0a79b0122ee242c34edb2d5db900ecb1f38604289aa53cea65388165b8a2d04c9a, 0x54a79d3881702c0500ad784ea880108880443e00b00000401b25e9903d85b2ee1eca467b3a08a0a6bff36339049a9d7712161a76d96aedc807658fd134e2a94f381702c04002d600295e14b815d07742e8888b3271c1107e, 0x3b6cb58c02a5b8b680a03daf00554ba754403e010d11b32a9433008a7223ca0836b56b4c578a20a4274648170000080301000b58325e16d4e07b2e99e6738797fe99ca59d045053cd80917712161a76d96aedc807658fd13, 0x73406c0064f06a0880000ca1555552a9b0100300064bd3394b1ae16cba078cf674115880062dc5b405288aa55481984f8440114e67d90623c0300000200c016b064bc2da9c0f65d33cce70f2ffd3209329674114bb890b0d, 0x603c08005ac192f0b06e02d9740f65233d9d0456990a78797fe6c672bb97811001d9f18981701849cd8ac93ead24e1b3b5da093201d963e4858c30dab95e00a9a1aa75cdde28b412088284799de73e26caf22e7240d91d, 0x401807803020016b0016c9785b2e81eca467b3a08ad3214f0f2ffcd8ce5772f022003b3e31302e03164824242c603701b0285142c2a75b8288102d30441455c546aa05b55701b000b01609800ed64ca73a404400003002, 0xb01381212161abb504ad7c807658fa8b63008341dd0ba2144110273f09f23b82900193f2825404e0016e54608964eca2cfa42ae6da875a5e226f35be2b608800014cc21615384e144b4c28ea8571a402250ba5ea5810000, 0x3d948cf674115a6429e1e5ff9b19caee5e04400767c62605c062c90b00a56982f144ae6c9d8f23c0a40000200c03c0181000b5800b64bc2d9740f65233d9d0456990a78797fe6c672bb97811001d9f18981701806ce3ac9, 0xca59740f616d3267b0f339ce8bfc4566c5dcbc012121220c600767c62604002d6002c05c062c903671c1057805354ecca97065aa02f042a700300002a3d8256820320017be7d82a0000080300f00604002d6002d92f0b65d, 0xa153646c2360360000300200b58164e4bc2da9c0f65d33cce70f2ffd3209329674114bb890b0d3b6cb40b0150280e96e50b14a05800006004016b02c9aaab700a5784ea8801081600142287ad701e0000100600614c07e4b, 0xc2d8797fe9904803d17ea7ca59d0452ee242c34edb2d506b258c6a800b5800b021aaab704e014a7947ed70bd1479973215c16eb04c0076b2653831b7604200001005ac1aa00d814a3f6babc0a3062a687082100070d6e28b, 0x49900ecb1f5dcbc08800ecf8c4c0dd13d07742e8d1f0aa31860dbdb276505c0890420000364bc2da9c0f65d33cce70f2ffd3209329674114bb890b0d3b6cb407ac95068bc108555b806eaa81b0000180101ecbb92ccf339, 0x413556b18a15920168e50f0b00a690a110640a400002a279480f65dc966799caedc2c0a433832c2a06447941b8e274148004de7963983200193f282460520000100cc9785b2e81eca467b3a08ad3200c29e1e5ff9b19caed, 0x42b7145a090520ca90d37538a6c0d005aac0840065203d9772599e672bb50883206400001006a2600f25e1603d974cf339ca59d0456990a78797fe6c04990341dd0ba2bb97811001d9f189aed3b2c7c90b1861a0316e28b, 0x6482b3403260686641a000cc1b401a00000cb7164d55a145f06c02c0003e41668bc9079014800005aa0060030a792f2965d03d85b4c99ec3cce73a2ff5da22b362ee5e009090910c80c34076833b39f2e831f6277440dd13, 0x6d3a2b4165ec906489a0351a4b047853e00aa6eb00250000196e05114a53564d63a1e34c1aad52620d4006841280d4000060194df0a88f106b732b8030a794d9c17d0f3a69a988ad17a333533651667b2367bc5443b689c2, 0x4a03c128000040842884f01800c29d1304a2a01a02d0e5a6b45884c3670d7cb01b96dad0ba6f06a094000124f88a65383500000a8980da8d64eca0b81b2226de83400000a89adc043aa006615a434dc3b88311e12412834, 0x1a127904400194132043001a12780390001c86b836000a68188f206a0003a85217599332e57cbda6b4119ec60da745e8ccd59ef1533221c709920acd00c98dc82c05a35c16800b2765031862350e0c160000420a40602c, 0x58ae160da316e1a01080000401806025a10b268f86c0abaa2d70a3ac0052bc03504200c2984f0a20b70ddcbd07743436484b01d4290ba053a2c1b546b276501a0925200e41b00001800eaaada17ab481c90150010c22039, 0x4b64ac784c016000092294f92b81280000c008060030a613c28ea804395c12d089eb47ed70555921483a86cccb990518baac005016d78c36ce3240a4c4594f451922680d6aa8bd06c70d7ce89d3a5d9aae9bd2c441909b9, 0x5736f6da0890580001080c00614ce1af9d32daf25e9ac5d95c14e89c37920522891ad8b74ddcb604c04bb1103248d49a69d6aba599080bbdf7f829025b276501a2d31457d95cdbdb6822405800c3772f0ad3701623ccc857, 0x687a0ee868651200f116573b28d576e536d2ba74116604b6503983900164ac78630c42f81b00005208405e8bd1c2db46343d077434328900788806053bde0b0ff2edca6da74130146a0941a8000a57fac9d94068b4c515f6, 0xc618b0ad3710623ca0b6f0580000582101800c29e8bd19a39a18b6d0788ae8686ba574c768ee06b8569b88311e0d81cb01d04da729b385da11b151febaec902b9990160001a80ca6f8544188f06c0a41080bd17a385b68c, 0x5e0000100601603010adc19a42c07d13538016b051c0c20b000006a113d5590210000300185304202f25e52cba07817e16d3267b0f339ce8bfc452ee5e19b0880242420398c67c6260b08f5ef9f41816080b00164c1614e, 0xba20bc28ea83f00493e03507b4202a81602c00145a098ee0d40000600792f0b01ecba6799ce1e5ffa6429e52ce822b36024c81a0ee85d1d4ebb890b0d3b6cb5769d963e70c0580c23c81d44def9f49f5592c03f542250adc, 0x16da0ee86864f8a2c17ab506b44c6b80f5ae288be5c5b5eb50178000040186690b0e4a729b805ac01841a800d093b01780000c02c060030a792f2965d03d85b4c99ec3cce73a2ff5da2297766c0484872030dd06766e831f, 0x40581480c0160856e0030a61440902fd33a6b0de93b97a0f11084ba05d980e8621e8a51ba7c072ad40e805ac01869bd1e1509bd0bca703a003424bd07200001006006144096a809e0581480c0160856e1c3d17a3347343, 0x180856e0cd21600c0e81606b44c0400f5a6b5ca686156428ae296da855395cac49fc4540b00003a0581480c0160856e0030a7a2f4d9c35f38c06b13c6d7955b330151386f2410f46f72c12def9f4b012922b07205800006, 0x42b706690b03aa7002d460835816796db7a186df015a6f40a85d1254e6fb04dfe009a78048250080030360704a0000100602c02c060215b833485d1301003d69ad729a184515c52db50aa72b95894048a81d0000080300b, 0x61a824162b202cb706690b29a184b6d76a8c2840480000c02c162b259203010adc2165f0025afd50024ce0810100680200000c0080582c5640135400c042b716497cb5e05866805a8d580b6e9e02a0240000200c0580580c, 0x42b7085804c9794b2e81ec2da64cf11f6739d17faed114bbb3602424390186e833b2826e831fba2a2c04d370100c80180000c0300582100992f4c8030a79480f65d33cce576e1623ebff3a08acd8093201d963ea2d77121, 0x601c61ea80139772901ec966799ce16ce82297711f5fe14d7811001d9f189aedd339b0126403b2c7c278cb0d85cc06d600c206c1a00b000008035370d831a8e50bb7a11d662c4b7e0240065015c0100000600614c0600b, 0xd0794ee8369d15a1b41641324a249a30646a1fc02d6018ea6eaa80c000a9401e4bca59740f007c2da64cf63523e14c61ea76739d0022ffd50229772f0cd84401212101cc373e1db6680e004867017855c608f01200001006, 0x146a6aaa8bd1702dd60809000018012a5006024185085920867a80c0d8036b00b00c8a6c0a29d187556a36a8b5c2f4392c11182dc0b00000c00801830a10b2410cf505385411d1f0ee20c478c35820d814353c36ce0525cb, 0xa234284981a0000180100306005a9bd381aa116a9805ac0a5c0a57802c000010060121b006d0b1c22f079560aa60500ad781f0a5c21048b560580000600400d528090614227a82159205a9bd260d8036b006402830ebc6a8, 0xc3772d9c6536d39074168a3244d183235c860a741dd0d0ca271683bc2c2cf5061511e20c1b0959ec9f11498d888309e006f70e39053bf025606347e9562c2340c000cb00600c00000c00c180095321142b55307b4f164cf6, 0x30000010060060c00b0961860a1a9b38ca6026b0014af01000c2c90bb4280c00000c0080183002c258618286a6ce329d600295e02055cc2c026a9da7b321500a89e1ef4ec0c0f81114456d01800000c1801612c30c14353, 0x46a062844f504208d648365a74468501a00a0755786aa7ab607a5c8a880dc0c00005200c180930b22cac996715a3deb2d6802807400002a1544401830b461a01bd56028ab2a65441e94f6c082e2cf5945681a00006802818, 0xd97faf7803a113d410ac9a2342818ada06968c0d2c1b5d510618f41a2068002b05836aa7bac95b34440d00000c058148030600270a89610623c61828166d4f0b61b670292e5e83ca60eee8369d15a1b41641324a249a306, 0x112a82df0090000240ad0a02c0540000200c0240183002c0603600dac0052bc01aa22b68445a31aa1a02edaeca630d9c0286a60580000200c0240183002c0603600dac0052bc01a59354ecca9702a3e02405e02a00003002, 0x63000c61ea80a213c65809a2642e854f7a4206d648520ea1b0085600415e0058d71756bad78580b612c068000055e004d13a8d4114bd532da1616b83704402c000060060240a8cb00e42c61d2118c5cc0680bb7b64eca546, 0xca447d7fe990a79d04566c048bb890b0d3b6bc08800ecf8cd01c313c6a0128981002ea9002d60a7223d4b38c13e010000060059772901ec966799ce16ce82297711f5fe01c29af022003b3e3135dba6736024c807658f921, 0x33c47c298c3d4e70d9ce745febb4452ee5e19b0880242439000730d3b39f0edb1f626cb40680800803c0dac945ea0c10ab214aa2cb6d429b2b111b5c0b826600200000403725e160120203380300e30f546a703d974cf339, 0xbfd7bc018300420a406ea8b5c1545d0a3ac01906b89102814ec9d94a8d5541681017b86d9c101b97a0f29dd06d3a1b4129051ac051da39962034006504b6040006504be0340000200c02689803c9794b2e81e19601f0b699, 0x140000300c548024040030080c0052c90a80f005000004024040030080c00555500b5814d80a0000080300901000c02030a260300785259203461ad315e192fb55555a0440600000c00804d1301eb24040040181b03a852, 0x616bb5405109e02004d1312c1483a86c1022eab009c1ae1840a50a9ef5416481a016028000030080c004808018a929c80a187aa2d70490100000100405200c180286a78599c653d146489a00a0fa016b00640295e0640c0, 0x1344c052d301000c020300020143651b0ac20c47aaa09b714008000040100180a1860a1a9b38ca60c004d1ea741b29b83e48802c0000201000c0203001213c28dae0154780286c0aa20a9085c0da35c0500000401801804, 0xa26029698050a57d83a808006010180baa474948a1235a20140000200a1d404d13014b4c295f6bc456adeddb016288018040617ed4f5e6b680515cd450160000100b01344c052d30118569608311eb8026dc500a0000100b, 0x5a8b26aeaa75595980500000602001004046a96965a3b8ab800500001185404800002168040000020100159b00a0000081f00800000802a1800c0000200c00c04d130080c00400100b66564d11a14b680080000402405d39, 0x9f803725e52cba0780383ac2da64cf61e0a75cd9ce745fe2397688acd8093206833da766e801363f7453a00d001a105580d00002c01d53a10a640600000200aab80b00000c008020100140300414408d52ec5a58028342d9, 0x34814f2f69acd04034c99ec60d353b63bd17a333508acd3919991a0cd8a2a3300f00002c72e5755ed4d30b381fd94d74959d16219041ee20403c00009004010008030100140580c5b636ad80e1a71b176155da840acfa582, 0x602c020050020269090bb461a164a9955e386842e4b8eb52d856652d53c0801100002d5780fc9794b2e81e00e3db0b69933d87829ea7386ce73a2ff1159b1770242428811b30d9a476d4532d02000005aaf05203c14648, 0x51a4d18322947335809000b256500a828c9004b4d668c61a2f471fd27a2da45a0d02400325e52cba07803827c2da64cf61e0a610f53b39ce8bfd7688acd8bb812121c80c35069f83b722c0a80053cb0e8e01400000803008, 0x6010048050113dc85da30d0b24c0011a8404ad84f65a9b0ae38e11061240ce5267004400004006024c0542abb54ec95945aab344bd8bb7556550014b7a054148c4024d4f0db3814972f41e53ba0da745686d05904c927c, 0xaee19725e52cba078038f6c2da64cf61e0a623809b39ce8bfd7688acd87b4126400200000100600200c0200900a0467b90bb461a164db09ed4f4fa2d4b8eaa2a16c21c20484188fa944280a000a395754b01200000803001, 0x5febb44566c5dc09090e4046c861869d981076d8f8bb65b329450150002c434a61c900500000200201401ec5b613d8fa6c2a840440000200c0200280401768c342c901842e7bd210220516adc75a8ae6c9d8fa76a9eae810, 0x2439008830d3b2038f39db63e26196a71934a280b00000800802806b461a16480d2173dc0850f0220300a81402a0000200200a01801da30d0b240690b9ee0428781101992f2965d03c01f0b69933d8d70f053d4e70d9ce74, 0x2173dc0850f023b140666402a0cc4188f02f50966aa022a05400005582602c990a02e0000200200c01401da30d0b240690b9ee042878110180500ae4bca59740f007c2da64cf61e0a7a9ce1b39ce8bfd7688acd8bb978024, 0x6de05c0000200200c04808017b1566aa022b706e058ca7005325e52cba0780386bc2da64cf61e0a74eeb9b39ce8bfc4488e5da22b36592049903419ed3b374009b1fba29d0098000020100100600a02c01809b461a16480d, 0x58364cc0062cbda69a9e82d3267b180286d38ed38e8bd199a82988a14c4f72367bc54cc8073248ba7f0b53c8030000048830c418f25e52cba07803e16d3267b0f0536739d17f88acd8bb9780242424418c00ecf8c4ca7141, 0xd0794d30dd06d3a2b43682c8264b16e430e64d3439662aac1974e8e411a2c2f9c35f24718e35583e8640e1f3802e6c8c0100000040200200a018058090060a40b03310768c342c901a42e7b810a1fb140655d02205409d42, 0x2fad4f4de8ccd41e723332360a0c6e80a00002405816066040478100000200580401201800802006016d1868592034858160540ce7b810a1fb140655d02205409d4258364cc00620c748493817cae0a40c61b671920525cb, 0x1a42e7b81102992f2965d03c01f0b69933d87829ea7386ce73a2ff5da22b362ee04848720236430c34ec9db63ecb538a8a9940340000300a020008060120280581054c3a54caaf55420287a965920febb8290d594d9c0a6, 0x33cce70b674114bbb0f2ff11601c29e6c0484858c1c366c4400767c6265043d80ca1e0996ada3b8e2740600002002447813000040048830220000500819e0400000a006a940680001403405000006018040041c22f29c00c, 0x9201400011026018040010140080580301a04004e4bca59740f007117858cf61e0a670d9ce745fecd84566c5dc0909091063003b3e3132821ec062c918a6727a8da00400008009002028068080040100981103d94b2ee4b, 0x2a0100480d00604801800006019648030000380180b33800c0000e00a052b3015000028058035380500000c002b6c0700001a01c050080213d410ac10ee030000010140400580315401c000050036c00080000401404810, 0x1000802aee004000150200254b00200000c070070180080300101601404065002000028130100441b008000014080080141dc0300001c050030cd00a0000180c0020080200e01e0100000e00b6b402000]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 2631 107 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
