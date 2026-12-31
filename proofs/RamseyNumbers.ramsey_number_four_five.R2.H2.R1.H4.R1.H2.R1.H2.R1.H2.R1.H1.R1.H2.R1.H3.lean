import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3`.
Each cube in `bin3` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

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

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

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
    cases h : Nat.beq (Nat.mod m 2) 0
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

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private theorem refute_via_eq {F1 F2 : List (Nat × Nat)} {a : Nat → Bool}
    (heq : F1 = F2) (href : (∀ cl ∈ F2, validCl a cl) → False)
    (h1 : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False :=
  href (heq ▸ h1)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def wAdjB7 (w i j : Nat) : Bool :=
  if i == j then false else let a := min i j; let b := max i j; w.testBit (b * (b - 1) / 2 + a)

private def xEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && wAdjB7 w a b then some (a, b) else none

private def xNonEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && !wAdjB7 w a b then some (a, b) else none

private def xInd3 (w : Nat) : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b =>
    if a < b && !wAdjB7 w a b then (List.range 7).filterMap fun c =>
      if b < c && !wAdjB7 w a c && !wAdjB7 w b c then some (a, b, c) else none
    else []

private def yEdges : List (Nat × Nat) :=
  [(0,1),(0,4),(1,7),(2,3),(2,5),(3,6),(4,5),(4,6),(5,7),(6,7)]
private def yNonEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(4,7),(5,6)]
private def yInd3 : List (Nat × Nat × Nat) :=
  [(0,2,6),(0,2,7),(0,3,5),(0,3,7),(0,5,6),(1,2,4),(1,2,6),(1,3,4),(1,3,5),(1,5,6),(2,4,7),(3,4,7)]
private def rPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def rTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
private def pPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def pTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

private def bMask : Nat → Nat
  | 0 => 22
  | 1 => 42
  | 2 => 137
  | _ => 69

private def aMask (a0 a1 a2 a3 : Nat) : Nat → Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

private def vXY (x y : Nat) : Nat := x * 8 + y
private def vXR (x r : Nat) : Nat := 56 + x * 4 + r
private def vYR (y r : Nat) : Nat := 84 + y * 4 + r
private def vRR (r1 r2 : Nat) : Nat := 116 + r2 * (r2 - 1) / 2 + r1
private def vRP (r k : Nat) : Nat := 122 + r * 4 + k

private def mkMask : List Nat → Nat
  | [] => 0
  | v :: vs => bit v ||| mkMask vs

private def mkPos (vs : List Nat) : Nat × Nat := (mkMask vs, 0)
private def mkNeg (vs : List Nat) : Nat × Nat := (0, mkMask vs)

private def lexGeR (r base : Nat) : List (Nat × Nat) :=
  let us := (List.range 7).map (fun x => vXR x r) ++ (List.range 8).map (fun y => vYR y r) ++ (List.range 4).map (fun k => vRP r k)
  let vs := (List.range 7).map (fun x => vXR x (r + 1)) ++ (List.range 8).map (fun y => vYR y (r + 1)) ++ (List.range 4).map (fun k => vRP (r + 1) k)
  (List.range 19).flatMap fun i =>
    let u := us[i]!
    let v := vs[i]!
    let eq := base + i
    if i == 0 then
      [(bit u, bit v), (bit eq, bit u ||| bit v), (bit u ||| bit v ||| bit eq, 0)]
    else
      let eqp := base + (i - 1)
      let c1 := [(bit u, bit eqp ||| bit v)]
      if i + 1 < 19 then
        c1 ++ [(bit eq, bit eqp ||| bit u ||| bit v), (bit u ||| bit v ||| bit eq, bit eqp)]
      else c1

private def clausesOf (w a0 a1 a2 a3 : Nat) : List (Nat × Nat) :=
  let xe := xEdges w
  let xne := xNonEdges w
  let xi3 := xInd3 w
  let xIn := fun x k => (aMask a0 a1 a2 a3 k).testBit x
  let yIn := fun y k => (bMask k).testBit y
  let c1 := (List.range 4).map fun r => mkPos [vRP r 0, vRP r 1, vRP r 2, vRP r 3]
  let k4_1 := xe.flatMap fun (x1, x2) => yEdges.map fun (y1, y2) =>
    mkNeg [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]
  let k4_2 := xe.flatMap fun (x1, x2) => (List.range 8).flatMap fun y => (List.range 4).map fun r =>
    mkNeg [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r]
  let k4_3 := (List.range 7).flatMap fun x => yEdges.flatMap fun (y1, y2) => (List.range 4).map fun r =>
    mkNeg [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r]
  let k4_4 := xe.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkNeg [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let k4_5 := yEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkNeg [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let k4_6 := (List.range 7).flatMap fun x => (List.range 8).flatMap fun y => rPairs.map fun (r1, r2) =>
    mkNeg [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2]
  let k4_7 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkNeg [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_8 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkNeg [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_9 := [mkNeg (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cx_1 := yInd3.flatMap fun (y1, y2, y3) => (List.range 4).map fun r =>
    mkPos [vYR y1 r, vYR y2 r, vYR y3 r]
  let cx_2 := yNonEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkPos [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let cx_3 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkPos [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let cx_4 := [mkPos (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cy_1 := xi3.flatMap fun (x1, x2, x3) => (List.range 4).map fun r =>
    mkPos [vXR x1 r, vXR x2 r, vXR x3 r]
  let cy_2 := xne.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkPos [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let cy_3 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkPos [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let hn := (List.range 4).flatMap fun k =>
    let xsk := (List.range 7).filter (fun x => xIn x k)
    let ysk := (List.range 8).filter (fun y => yIn y k)
    (xsk.flatMap fun x => ysk.flatMap fun y => (List.range 4).map fun r =>
      mkNeg [vXY x y, vXR x r, vYR y r, vRP r k]) ++
    (xsk.flatMap fun x => rPairs.map fun (r1, r2) =>
      mkNeg [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (ysk.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkNeg [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkNeg [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k, vRP r2 k, vRP r3 k])
  let hc2 := pTris.flatMap fun (k1, k2, k3) =>
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 || xIn x k3 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 || yIn y k3 then none else some (mkPos [vXY x y])) ++
        ((List.range 4).map fun r => mkPos [vXR x r, vRP r k1, vRP r k2, vRP r k3])) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 || yIn y k3 then []
      else (List.range 4).map fun r => mkPos [vYR y r, vRP r k1, vRP r k2, vRP r k3]) ++
    (rPairs.map fun (r1, r2) =>
      mkPos [vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r1 k3, vRP r2 k1, vRP r2 k2, vRP r2 k3])
  let hc3 := pPairs.flatMap fun (k1, k2) =>
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k1 || xIn x1 k2 || xIn x2 k1 || xIn x2 k2 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 then none else some (mkPos [vXY x1 y, vXY x2 y])) ++
        ((List.range 4).map fun r => mkPos [vXR x1 r, vXR x2 r, vRP r k1, vRP r k2])) ++
    (yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k1 || yIn y1 k2 || yIn y2 k1 || yIn y2 k2 then []
      else
        ((List.range 7).filterMap fun x =>
          if xIn x k1 || xIn x k2 then none else some (mkPos [vXY x y1, vXY x y2])) ++
        ((List.range 4).map fun r => mkPos [vYR y1 r, vYR y2 r, vRP r k1, vRP r k2])) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else (List.range 8).flatMap fun y =>
        if yIn y k1 || yIn y k2 then []
        else (List.range 4).map fun r => mkPos [vXY x y, vXR x r, vYR y r, vRP r k1, vRP r k2]) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkPos [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2, vRP r3 k1, vRP r3 k2])
  let hc4 := (List.range 4).flatMap fun k =>
    let xsOut := (List.range 7).filter (fun x => !xIn x k)
    let ysOut := (List.range 8).filter (fun y => !yIn y k)
    (xi3.flatMap fun (x1, x2, x3) =>
      if xIn x1 k || xIn x2 k || xIn x3 k then []
      else ysOut.map fun y => mkPos [vXY x1 y, vXY x2 y, vXY x3 y]) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else yNonEdges.flatMap fun (y1, y2) =>
        if yIn y1 k || yIn y2 k then []
        else [mkPos [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]]) ++
    (xsOut.flatMap fun x => yInd3.filterMap fun (y1, y2, y3) =>
      if yIn y1 k || yIn y2 k || yIn y3 k then none
      else some (mkPos [vXY x y1, vXY x y2, vXY x y3])) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else ysOut.flatMap fun y => (List.range 4).map fun r =>
        mkPos [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r, vRP r k]) ++
    (xsOut.flatMap fun x => yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k || yIn y2 k then []
      else (List.range 4).map fun r =>
        mkPos [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r, vRP r k]) ++
    (xsOut.flatMap fun x => ysOut.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkPos [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k])
  let lex := lexGeR 0 138 ++ lexGeR 1 156 ++ lexGeR 2 174
  c1 ++ k4_1 ++ k4_2 ++ k4_3 ++ k4_4 ++ k4_5 ++ k4_6 ++ k4_7 ++ k4_8 ++ k4_9 ++
  cx_1 ++ cx_2 ++ cx_3 ++ cx_4 ++ cy_1 ++ cy_2 ++ cy_3 ++ hn ++ hc2 ++ hc3 ++ hc4 ++ lex

private def unitCl (u : Nat × Bool) : Nat × Nat :=
  if u.2 then (bit u.1, 0) else (0, bit u.1)

private def clausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 37, 67, 28), [(124, true), (126, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x120358decf001c711231b38007e9c37dc487e5fc792cd002bbb1ebdb22be5354fb254e54160392cc,
0xa417fb4800121f9b45e43ccfc79e0a71c46a6ad10015bb39dea69151d44681ed10018c77967b4000,
0x92318822767ed5001da09627b50003ccfc402d06599940e965fed3002d17ddc33ccfcb41c765903,
0x2b6b01d44681ed20002409601b5800adeb8ae0007a95b7860c778f670df7122ce80e04b52008043a,
0x5fd03428a9b5c00b4ad37915b5aace811de455081d2d689d9c752b89aa24ae99f6323140d36205e9,
0x8922767ed7000487e6d281a0c0d642b5de479cf3b480056d6ab3a04776d63f10089d9667d9988296,
0x71d968119956e961d97f6552b1d69ab62d7104479ced2001f9b5c3f9aad70002e0c242b60000701e,
0x52708cc36b680011c057fe73090288a6d9002d8b5c4111e73b4c00b49f770cf33f100b4e06825e7,
0x8cc128e0e3611866210538c0038d9463d6838c0038d804150c4b8e938c005354f628e34b8e30000a,
0x391806412e5a18f27c00b1d4d53ec8b254e54160390e4001054312e3a52e0018461988416db00028,
0x6551570c2f4913179e42708af7a6d384ea0ab5a767aa3b65f989c248062327eda854e39b4088e2db,
0x81a098318e56967aeab8ae49f3f1c3775f79083527c0071d9680e04a4a97a55a80cc750c9f76dd7f,
0x6857453c00391905ed6b3754d001c37dc487e5e456d6ab3a0477ad689eb8ae98e632074d8af38c00,
0xa969d1684e000136221b4b98a5484e84dd8a969d16ac8000f43dddb2f29d84c0084ea853d60001aa,
0x12581d95d213929864e127340bc561600014f69d0e84c004b98a611525804e765742da1b84dd8,
0x2d974a8dd9580000726a9d02e8dac88541a139945821b9dcb605574929a1766a86112751d303a84e,
0x15e025b1ec47400234635b29b7b88d000f1385565ca9b16c5718cfe5580077dee45d72235720021b,
0x5945b15c633f857001505645b15c633f88d00077559652351da6c5b15cfe1dc0077dee4a11d62dc5,
0x651888541a052a0765dc5d23684e4a6193849dc12f158554d821c648419d9a98a9f08d1dd4e54ce1,
0x8a62d708af0143e80232536beaf2c71396015d2e612a0765742da1392815619162f158a05cb13800,
0x77ad071d9680e046ad9956d67a0e92a5e9534de72260a7fcd76dd7f654467dc246882249107101f9,
0x68822101318a62d8da3c2bc3e8002f056329dc269b01cab5d97715d15c00adad26049f38cf33f100,
0x828f3779e756c5b000487ddc33ccfc40124779c765a03811ab709b956e83a54477fde7829bc65424,
0x61e12855bf16df915d7f60e8815c0016df711a07828633d9157907556c5b001de79d5b18c0070c40,
0xb3a04779081d077461bf8decf0d27615c006d1bca0c77000fc401c765999a0e966f17f4285b00181,
0xd27627c00ac5951dd0a461836fe828decf0d0309d88d002ccac6d57305716dc37dc48b45f97915b,
0x635bf85534620b60009f5eab337ab554ab8636ba631144d1bf8558827c001dd7f462826fc748decf,
0x40d0a63077acd62ad6baae09f0018327cb61dd7f462826fe37b3c340c27627c005e9623798c54914,
0xa0a370d0309d8357ddc3b5cfc38c0071ece7dcfc70ce1000f6421c37dece812d689c8daece46449f,
0x401c76f6046ae83225ff659a25509f0009f7795e3860438eb1aece42d99127c001dd0a461835fdbf,
0x3f1e4474001dd3f6f596a0cfe000487ddc33f10071dbd811aba0c477fd96689542d8007e49f790fc,
0x4a0003cd00779a27fc4581e0a639762ad27634e95f128001e4401a2225ff22400ac4fe3f80071ce1,
0x639de5894e002d611a0789d8eae162ae94d0013f6f5a8a615460d8467d0e4a8894a1c3751f7892d6,
0x2d9f927d8784a156fd1d80e043fabb391914a077aceb5539f71194d829e479cf327c0070c4081cf3,
0x70ce1000e180e044a1c37ded6b520089c3a8c62067d4d000f63f1de5459f76a008043a092204a000,
0x769d767da265abb392758922f6459c0729aa4c4081d8361147379526358f4154e001c7384fc121f7,
0x68a293840015dce27dea386045394dac4fe38dbf8558727c00120477ddff70c243d8fc779bd57a83,
0x84a150c8337ddbf70c2f3f9244fe42b55b9709a865ad340238a55855fd07ab5e9575d9802010b424,
0x84a15a60337ddbf60d840bd246e6386158649d53002b173077384e1001e479cf65380038d8763981,
0x620e35e8de548e9611567de99b5acf062206fc38506721456200105430e93a4006118aa4ed755800,
0x146b35e99f8fab537a3110dffadd550e0a90819e18a5c9ca220dce1000f63f1a86f55475d9f54d87,
0x1f9476038114e386bbb30e473991589c36e9f7b5833b3e1289dbf61d887511845141508e389185,
0x5fd95909248c931b65c25805b002bbb30e4550b66f59154dd767dda892750729aa4c2fb6c088e0e3,
0x8305b73accac5cc16c0038eb165a836f6d556d0016c766899961d8184a15b4e29a5a970bdbf0fa00,
0x3c9e60d8006390a5fd89a16730d836001c278ea138c00ac6b21dab4b544e13800ac5cc1d80027e09,
0x13acc550b66f6b475d9f689da80283ace248be750f9b407233a684081e0a0c836568e33edc92caa1,
0x38c0027e068260c3845b000487ddc33d8fc71e03811a811dff090367a9e7818b6b309f138360005b,
0x2d7b61600001d35c320be749cad367293610084ba386218f8558654909379db590c62e21d3ddc1,
0x70cf63f1a86f55475d9f5829a0be4238dda802010e8248816000100689ff806230e4e38ca330b4e3,
0x9c006a1bd67e24881d40e838800f69ddda75d008c82609e6b9c99c1440f0252e901842469909800,
0xb6d86a6505458187068182da6588000340b9012e001d79d2726702743e2234e3e61905458bc34158,
0xd6cf84a27a6a42620263f1198c5ba750510e838802249ddda09d08672744b9628f843081ff09800,
0x58962000745818d629051d0005496337960000389dd628f843081ff09c0081a098314e581f7b5833,
0x63c7400188146741d1639b5628283409e3709c000823eb6c0ca6563001ff9b43b86c290d0318de3e,
0x45ac23415597da65880008c518487500074a6a931d5845818f635051d00009e120cc321d67658074,
0x75dde9d1606718d43d0524d84a65630000d4ba409d1860559c9dd0843dde34cd784960a6988b1105,
0x7914d89e317503a802241d56235d9c1d20711a12a682709c004210f35e126216335c00670741d000,
0x84a9811a076118f41474001884151661293a64d00609186e3e6980997e7211a0a0e074000fc465ba,
0x581a27fd8d559056218f84a0711474001f7b582767e24881d43d92875dde4016034ec4636c255474,
0x79074001cab34367e51d80e0409da86f5541d027000fc70df7b582709c001d1c33d8fc4a1de22500,
0xa65844150c6355226a7513c0842e223161b0488900186b6d0545a933408900158598df1d4007e9fc,
0x3e5da802011783a09299881844150c634685489100203226416e9f876a008043a334c2090f98805e,
0x546c154955584e224400225da800cd814913088900186b6d0545a9972c1805a1b82e81698d3001f8,
0x1f91d1c08558834e416e9f87688980201810cd8143a308f9178a2a6620611054318d1a15222400,
0x582397854d000408940701a8f01c0034d05a61844a0008558834e418fdba3e45ea65844150c348d7,
0x7018f0bdfa581ba7863954400810d7701fa465ba3221b901864a18884a981610f17a8401e0763c2f,
0x3094d090478c22517a99611514158d619529023f19e7513c0842e223221b0484f0018884a1510207,
0x816240fa00751da40156000f943dba6961b9045c7011922400224487ddfe7a9da802011803e8143a,
0x321192680011dff091563e50f7519c8916184a98089849d1054309a635522680034c89584006a19f,
0x855a586e987018446505635601be07118407dd620004826a048d5da800600fa056a10f35da586dc0,
0x268006e9d4902418901b8001159000856987001486d844158d581de454f62ddd4885630010f58612,
0x801de0f2075818f58800269f9589a867e0558cd35910076a00334f677960b118db09165547818a37,
0x2048d44459800768c880163001a867e050521b589d459221890b70291575c599c562001003d9da,
0x58d6c81c460ec3c7ddff8023533c40090d8404fa8da22891dd275605558d188f713c0063c6f5816c,
0xafc460ec3c7fe0009e3509022892744b89a0004f6ac9a6221285698701623e50f465ba751a586cb7,
0x70d576ac6f86d0f6949a0002755dab43d9c6961b2696326800ac6b21dab46fdbc4fd62002bd5b207,
0x6961b6e96c0ae38456771656c0002755c4f1d44f001bd3f1196e9d458abdafc9a8260c63c337dd60,
0x2bdafc4f81a098318f0cdf75802f786425b15770cb67e4fc3cd4e4760467dd738cb6001ab44900,
0x51ced5b0006e9d4592059022469c0a046169d5d654c008260c54c337ddba0be38538006198549ce3,
0x67d96a298146114505c65e1533d92475db99016c401a266601a5854655315c80076a009d45f67132,
0x6d1c69028a5e181451532656c5e91267275150214ca2b184555556c001a266601a5854655315e800,
0x6a19c6961b466750f20775d8f1bd375498c3797c5e80015132258555315537d72001723f1194fdba,
0x26a98610b6ac6b21dab4ad5916fd83adcfe38d4e27d6c6ad7a901ba6e524268005ca001801b81512,
0x7e4741d0006d5b44fd6c001bd589620009aaeeb160ab21dab46fcb6a29bd5889a001966d13f2d800,
0x58ab4ad698645bfae18460d6c38e83a294e9018118118451c663178ae97669e1679a0a8f0405e800,
0x308cf54640466258d986320470bddd81cf73d14d580073b6c4a12c2178955553e1689a002b1ac876,
0x55cba060b699280018884a157009ab35fa6e874121f77f9ea76a000fa050e97aaeebd55c75afc60,
0x2019d40c02e948902403000b35fa1d1571d5ba121fe76a000f860816403098646528415163221b,
0x18641516610d072e0b6c54d9dc1605605a5221188db5553e680160003c81c6f0a82b582766294d,
0x6ad0f6961b2dc5c8553e9018605905459585346281677054160013e8001b05e054f800034118913e,
0xfc586126ea980cdf76102f4163861827001bd3f1196e9d405816000270d9f9476038102609800,
0x99571d5ab09d9f6a2052de1534d648ed000b600768270001aa65840521b4142b8018676964400b7,
0x458f935e045545e35072a65136102700027729c0855571d4d36ae41585ba6a205400cd801da09c00,
0x2bbaf6bf13e09830274a1ca7021555c75b3cd37fa418edda786006e96033460816c41e23f30ac2,
0x8497a2dc00619854153461187a6072001c06e215a31876d5b44e50a60e9924cf96ea41619854d04f,
0xa1c936550f34c00611834b0c2002cd7e8746e8487de41901fe6fdea76a000fa052dd87251412dc00,
0x5b0fe35d8746141309c634e99a1dc724c1a815955fda84bd78174d300298a28c2604d70018730a99,
0x905ba6e4fc491966de8c2dc0026827ac6b21dab46444f1c8b734e416e9b93f124659b7a3027001bf,
0x4c8d30001b17e294c8563b54c2dc0013c722decd7e8746e848906407f9bf5b0d761c945044f000d3,
0x4c955184b7002cd7e8746e8487de407f9ea579ddaea36ae44081d8f548d3800605e0b74740015055,
0x2dc008022b04448084448814d001ea579ddaea36ae4b78001134e27548487dd8f81c402dc0017cb7,
0x8141b05200a3572656b944aba7a95e544005e0b75341b17e294c911046011845d09158a2cda23a35,
0x121f70bc4f000115ca2eae4217deba579e412a078d82f590007795e79c4a82961001ba900b76ada8,
0x38e83a294e6058246114505c66311d27d613d9ba546402ddab43da586d648003c81c6f579e47e636,
0xaeebd552bf2444f0002713ebbaf554afc9109c00ac6b21dab4ad59113d8884a15a61c06fd8460d6c,
0xab0667627519800ac6b21dab4645bc246156218727e416e9b9478b7001866153427c007016224400,
0x5505459cb82d1d3143c81d0b0a82b830e79d935629de580c50021ba05a647400340ce3dcfd16955,
0x1ba1b54a370f20a378484ed358fdbe34884810431b27c378005818db1116b08e75553b1694e00186,
0x636c24595572da682d540010b378de0020c8ede1582c41e2c246955169510014e1c5e177a76628a3,
0x78676629521b162469be168509fa1f881eb11e7c1980072e7e3723f08274675f6821eb58800582c4,
0x635be54960870501c5d8892209d4081201c8fe943504744e7c7ac5e00184378511721b19a9455071,
0x30cd8159d05555474df1685c4ec0c000f96accc17a057e1fd76a00804600e8a231641544664150c,
0xcc43ce72ee1b170184d694165d736e715159c371fe164000551d1710b538e7779351800076a00,
0x5800729571d45e6e9d490586b6d05459cb3420b0305981415182098311db3c2b171fe9dd0b6940c,
0xb6760a21b0f20a18cf3421e428d5b0580009dbd2debbaf44fafc9a059c003215030004a02605957,
0x65682a24300b9998de398d4477fc130922213c0080e0505a008ac480944408620098000f9f98dc2c,
0x8905e0006377a0a56c4a164000603c81e0a0a82b18e763cd087504f121f98dde428d5b13c007ddfe,
0x11837a1875001deae8f363a07790a85a87100060ad96eae1c94518c59eba198006449f1800009421,
0x1e7790f327c007e62511c9a0006660587a5eb65b9b4ae1c93edc27dc487e47156d677918e81e2a,
0x9da6e0d204178a2001ca6e0661d58161e97ad96e6d5b4ae1c93edc27dc487e47156de43e5f86ac71,
0x7fc7515c4e1d40019875605876dd6e2da955fd954c5083646382a860ec750011240195671d4a0830,
0x1c400b6c711d5f72dc6661eb65bab8725c23d58c59eba19800b3457138b700048b3c748dca26ada2,
0x174c5001bc460f84e9c95e0cb17605a245a665558d4508922309075002b65bab8725c23d58c59eba,
0x8d5a26662367d191668f6dcb6462967197f655784c4c1378003d908751951d699a1cb66d1c93e178,
0x378008acc518dde82a3d56c3c0fa050e8de3f1004912265999726965e17f3050a31400751e426a04,
0x8905054955634e2415165f8d031400791f911c417fe6a091890b956931192c87b828f29c1e608a1a,
0x6e4c2315ab449008d595671a586dd4a0818a66896f1183e13a429c9660de56dde4546f81c3b7fc24,
0x4dd8c2340064587308a268a0117a042348d001a586e851be070c03c9da770a4de001f77f87164587,
0x7256e60e82a641e03a249c81f07c002dcc5122cf7e4748de3d18c9f3d90856dd4236b65bab8726ba,
0x7e6378f46327cf34215b750a39d8290d02c8120517a008066e6725292c170668ca3db46050a4617f,
0x671a586dd4a0818a65bc4e8b711c417fe6a09224141526358a414c5001f98dc3f0c26a2dc00122cf,
0x5d0a4e84f5fc5a6f8755615587dd4191ed518160028ca65b43e118175c95e0df001ab449008d595,
0xa1e997197f6541a815784c4c107c00854669048d729b807df77f871645876e4c2314268ac1637dbc,
0x98008ac1f6058784a9535d7f655bc44908438fb689997fc63829c211578a105d09800309186f077,
0x6ad128d595671a5a2184416a463552762749c4227fc398284513c00099ab44995a558130918a1dbc,
0x99b56d0b6460fb6e18161e126e5c213e2b5e066a217f65529098006118338d0e900c406e8f19800,
0x4ad0818c5982a861184f0018161e1211a0a18d086559ca2184416a463552762759d02313c007ddfe,
0x25a98a65c617a008041986c1a2541044e2239cb552d7817c8d0004f309186f1b4a6299a1c185fd95,
0x6118392d054310e254c41bd78364d6811323494d185580980086e8f05095000603091850a526f077,
0x1916fc26121f913df81d1d4791b856dde775082358161e12a5c4681db4924333edb98e53ea6072,
0x5b8717deb8724487e44f7909f828f3401f811ad0689ff4503b606860980056d6a77aba2298c4d84f,
0x776ba229006392268a0146114770252a6168819e13c007284e098000582672acd15c4e0580009ab6,
0x1c8004150c64c5a6f9424b1585561c158db5fc5076113a422476c1c9d457000480d5f99089f56d6a,
0x13c008adab44995671a5a4277b60390e26a8943f234000ac3a05c9a27d6a20e3f61815459c182d1d,
0x13df7708fb3d5b471a03812832342b0e8172689f56d6aae8837998e8fe16619a7416ab1c83e0b637,
0x68a01094218808d002b6adeb813c4f001f81c8480d5f99089f7755b1c8007ddfe70c72000265b9c9,
0x9c81d2d400460c26d1bca1d95449ab8ac1f07c0012033b3c357e6126fe4227d8756d187747740044,
0x6ad1265695a21b4611833ece36e6382d4000ac2da3db82d8d7a55bc6553f4490867da27fdd788c39,
0x66578a245d42c006d1bc1de877197f655124c5ab8ad780b605304c5001bf07d8161e120be422d62b,
0x7dcb57283638416000b585587180c28ee416e4c54610a3e1c95fe82b610b4499c2de6a104b5001ab,
0xe6730fc417e4b50022b37c2d814750e81c26a6a0fcb5001ca0d85b13c0005a068260c1c84f6448d,
0x458157060b474c50021561c6030a3b904c56e518428f8725b75fd0ba09128d6d80d0b56961b0ae77,
0x61e120be423158460ce38e1b93edb46f28a2d400a22983157f654fb449b96ae388ad8638c2b0b605,
0xee0a1b0000ac3c81c2b0022b5e01b8146605db835cb6198006d1bca28c5002068260c2d5bf07d81,
0x1b01b0f02b816078283a0c9e826a7627c308c22611da093a0870466002009dc5544cc05606c7fc39,
0x82a2b5e0407e45d0fa05a103a2681f0018460d05430e363640548666ad128d5956961ba56a4a15b5,
0x32e050241c05cb79d23f11dff08066001bf07d8161e12314fb709b919a885fd9543912421ab66463,
0x6961b0f02b0601981e0aa263f0a99810e766242e0c2558dcb20fa059303a6a09f8c0190017837c75,
0x814421fe3f8b80d1d4009d9890b830956372c95d931d97921a56c4081c6f1b000659a8a346600066,
0xfc309cc75000419cd891d6300e20310a3f248e12c854574750012352ce57c21c384007909a0e203,
0xedff104249cd894563f0826f07224141526358a4147500092384b21515d454000e5ff090757e637,
0xa09128d419064006ad1240235655a586e8219818a65bc4610a4e8f8725b7066006fa770a47582a3d,
0x1d62b065186d1bc1de8ca6687719b80617f65578505084c4c11668e06400725b737dbc428f85fd0b,
0x9705f000470f9ff8a424164005fd804b01f0000caf991b32b1af2b21d8b50581f85587180c2905b9,
0x8dcb779034a16310ea050b4289d8b500223890241d400165f98f5e489c247fc4301a3f17cff6a8ab,
0x6168c71a416e1786e52407e95a1e96665128d45f671d41d59f2d4470f9ff092220481386c5f001f9,
0x205a3414464000e8c169e30510062ae5c4540011c3e8143a26a30790b50021561d18451b46f077,
0x12248d2889c247fc0612e5c4880039dc052ec05b6c11f9754a0007519f1d523002304560a01922,
0x1184514207db46f077a5687a59c660d995e12c449008d5190e8c169c9a511e4488b548c594a135,
0x61cc53edc25e136438c44edb8a5c956d6884a59517c002d93fa55956010851ce94ec005fd83a2136,
0x3ecd66e54e6295190ce53397e538006b59752151001054318d65db65720f7d9eb538008ac5f4d581,
0x82a0c7e42a27e760b94e461426d1bc1de87a35c660c3a4b231340e75f94e0018161e124da953150e,
0x575a13000046114509b46f077a1e8d719832f52c3417e5e5cd6c0e582cbe300fa2f8000f02b2d607,
0x4150c63449571540018a57243124e552154001f9101e40fe078282a638397fe309cc380c2aa78e4d,
0xa54c52d8fb4f151701b9310c011c41551e48d82f0ba099cc293000056e3077636102070aa73b6154,
0x5387b56c6f8260e635540020a845e85380017dab449008d5956961ba146653a772f98161e1285536,
0x7907b8289a0e1570015b8c06f824299cd895598a6350555800572642b9ad669455580065db67da0b,
0x55198a3556791f91223555cb59dd540015b1be070f03b9de30558150e0418f5560003f105f90fc00,
0x58000122358acb555c006ad12401a586c664e53c55154002b40996e5580013dbf60e150605ca6689,
0x30c9d681457d9cd5900030d6298e14338c3001ad699755880087113734c35d4c30003c0ae079d82a,
0x7aea25c8000d0439dacf7de3f2dd856701e071349825e89a222982f02cb49ca5408a016355c7a04c,
0x12d6086e8f01a0782839592048d6cf2895e776396eac0b06c35c9ad6a5755900099ac6132c5914d5,
0x5c800449004f05d6a8cb81699a25577e63779030592008ac25b3e760d20459821881640003a05e30,
0x1e072225f0008de310c0a59dacf7dcb70781c8897a002008ae3209448119f988a1a78dd474d71,
0x42e89a58f80609386d976d9b92d1a42ea057da0ba3d4e1295b5c83a5e848105f75f26a0b8308e964,
0x5c8006355c98de82021462c006b5a95d575002695c9056355c91c8c5e8003418a91d720013959199,
0xd1a42d2423e0311c23f615349798b828405c800b60306263a6e4f86a97a1020a62d054597239d7e,
0x99985b184c4d0f2b15e8298c330c00120410f9f7816350e8172684748ec1165755ca6a5827386d7c,
0x355c89160b635c500105458e73417e5e8007de350fcb748c345f2c1b0e739d8b401a0a3e04312e3f,
0x5cc36b5a96697e5b5457ae1fab1cb30c0030ecf832768e434811b93e0707157e851ef7c26330c00,
0xb3e370c2760d20459821880c3000c3791f91203e816350e89a30c0056ddd5ca370c16086da42ea05,
0x8198c514004610a4e9c96dd5613dbf60e15a09545e16465a95a5a87665bd44900b00c38022b09448,
0x81523164470e9b8895e457945a3283719566fc5f17c006f1bd5ed56735ad725f682d147bd5c5a1e8,
0x9d98c0b205305a795554001196fda7509353417e735ad7da0b53a6911935000487ddc355e2b8d43e,
0x6f077a1dc660d7840d2c615548022b0942111220550004d68c8de416e0306e5bab5df756ecf831dd,
0x1122055c00ad17b5595b735ad725f682d147bd5c5a1e88198c55000552b45595b71945a0d450004f,
0x7e5e45155413dbc1de87719835e1034b18555d35a32378f5b70c1158142c0b676454008022b09421,
0x465bf0e9428c4d039d7e4d400a3237905b80c1ba8c55b0ea057842c9d935000c36d295a59994005f,
0x8c2895e99c01a0a579dd7860c8e6766e870b018bb0575514006d1bca5a876658343cf940d2c61535,
0x56c935900043d3c8c17a1758da255c01a0a7a04ca89c5721a987c4c000b75f0b437cf805d0b1750f,
0x86cba69205a3c3a8c44c7dcb75157c478b413000b3e0c9d834811644f04c17417a644c0019929689,
0x5c18b829d91021a034008a6d47dc1e2dd45000f93f0a54d4004d5184293a4e5b76fe1560e370c160,
0x69135775452950f4f17a1747063699035f7110218980d000b70781c5f2242d00d956396eac0b0575,
0x7da0b9a6d47dd4e1000d00237a30306e2765142c1c0004610a4e9bf60e370c2760d02c0a60481677,
0x9a54e100467dc4c0004c801da579e18300d6d1bca5a876658343d2c1c1196fda7508d05f9cd6b4e7,
0x7dd85b3ed4802419da6e5821b0482c0780888870001bf461426f28760d194b1a73417e735ad7da0b,
0x940d0019f6817540c00295c882df66355c83deb294005fa14734eb7be0f29400a1e8c60db840ed7,
0x718700017803596132370c0706f1bd4e95b7860c9d8340b204814a56b57e5b48540e20078b79b9f7,
0x9fa39574135f270026222860188dda275752c400a1e8c60db74b14234135001f9034a5001c946077,
0x801da57975776c1b01ba252392c4002d43a05e048c1c82c40681e0a5f48c4598d7a21f5802a0b989,
0xa59996690f3e54a4d5bc4610a32cb17855b57ab56e99c75051addda806419d0a102e242c400830b1,
0x2c44c001bf131428d88c6e96d1300056d5e6e99c9a82e0c2368e84c5c8004311a34145001976a695,
0x6658d8c10f570ae5ca567758b0020b7d98d5720f7acb1001ad5257e51597a599943cf95c9dd13215,
0x8e9720013a515b45fa96735ad665c343cf97857271400830b170c00830b16d9c872dc48129645847,
0x215738a1a0130002c5cd6d97ea598b664f962c0056d5e76a016890f3e572671ba6d26a4602e0c1bf,
0xa59aa305c8e94a6f1b96610a1b06c00178715727860c62dad1319780e055fa960f83d801998c1da,
0x5257e58dcb579161bcde6365a5c8006b5495f8c858e0051677579972f86f785dd826966ddbf854de,
0x6fe37130007842b8015e7686c00048105f7131ab43cf96961b1b1727842b8015e7684c0020c2c5cd,
0x6e295a20955446c830b1735b65204c0001f130a56ad0f3e5a586c6c831726b549321639dd5e2f8de,
0x187848c53ed3f709f76e04681e970ce0c2c5cd6d948294005584f1318161e15315366fd294fd95,
0x4c724de5507013000604de6b57261cc54fd516e29737800ad17b5c800296b45ed5b735e170cde,
0x3e5e8fd8519800461426f0d0a1d2c60d8b001f9035a8814de8ddbf46518a1dbc5ec000c02c9d8de,
0x3c95d2c9c5002c15d575001a819a03815c8214d20f83d8022576880b05017ae1d69a1f1be079e040,
0x40d7576a008041771521201c433a2f87006829e81980077523752048e624349b9078a18fe6a61589,
0x2c4006b59a5257e529456618b6fe154d5bc6f50ab015b5b5e18317b12041231f74598d1997832e05,
0xf9f7815a80e97801da79a407001b76fe8c4d400830b17357e5158b72dc8811bf4598d91c300d276,
0x1c199198b17846c56d5e6f5da8028760d0a4d58b5fa147360b538077e40d6a2054642d8dc0700048,
0xa56975fd95601b76e105431473a5373adcd6b53270df6539e12bd766398c824070001f55295a584f,
0x121f730066001dd8d84c515b67d94e118407dc660017e851f07be43130007a807034001319601d81,
0xa1495694c45e0e90000caf8af0000d4edb8702976d5514a4a56557aa2095311786ad001995b791f9,
0x4ed3f3a5b8296975446600196a5697a2995601b86f5474edcd6b5ea70d5b7853b0013f4a5b865688,
0x616408f88329595a2184416a47a18d5dd3b001294c5967aa97a29b8b520005c1b814a5002bc2bc66,
0x714005edbe82df65397b0011aa95c182d4e5ec0005c1b81545001c27dc48118d981e0a41d8e0ce0c,
0x7dc1d9c1c76cd0ca959d7bd5271c005f9475308c6757371c00119f7100198d9ea0be0956dde774f6,
0x716078297b71dea79d086580056dc718e0c784337dc1971c00498f6616404f945801d40462712005,
0x3a0e27777000118407ddcc002779c43a07a2071c007a9e47e4487dc197140065a95a5e8a655b8,
0x8e18d549d8732078298e7a17778eaa772300e6779c56067030899a0539c193a58121f7711f05f866,
0x3106f5e1960004f198e40313b6593f4a4e96e1955ea88619842550ca90c45e1ab694f97155b77636,
0x7100045a0b705df00186636409464f549dd8d9cc81d962568fa601b8013e1565683dd57061771000,
0x791f912040001ec831c4779b893c745b1dd121f7a2a361017b10000785fe1183381dec0020c711de,
0x821e87f0007a9f87f9e47e4487b80060587848c54d90e3ec406e440001cab35c40004056dea7e1fe,
0x349581b8007d9fc844006d1bca320e001bf77d8610142705f67f040002068307278602001de63648,
0x7746e7865684d7e721cb812580c4309d86e001f274a1784c007f90894acf1ba569d8558003181061,
0x30a4b906536e5b88390a4e97fa086e4151682cd07497e1000063552845be6ee87a64df6d41886d1e,
0x221ff1ac001ba3791a3a1204111df77fd9e0ba6a0702489213000300d2761b8005b9911021561c60,
0x9184811df77fd9e7f82e1d5e18e809756569d1f20826888c00445e985aa869c1886eab2f2210006b,
0x9aa820c1d20007046114ad96a6d1c680e0463283ae9beae2b9a7c6b8857fa08811966a6283054a37,
0xa7c8322a68985fe7c9d2001c27dc48229f91d2372a1e381e0a74a1863a68ae883ae2b941d9b5fca7,
0x66e6a9c0301a69188c004151682d8472d5888d8161eb65a9d23ecf56d1c681283a48d66f886828ff,
0x6e2231c1145a8837480060587a5eb65a9b420cfb989c27dc48229f98dd072a2075fca763abaae2b9
]

private def ch_0_1 : List Nat := [
0x849773158e81cfb119f7709d0000833d5c27dc487e65d2a22300118509d074000855d261a4b92253,
0x39e23001a06a6058981b8001676a1100040725d277d866361192e487051a85de87418188d6a64587,
0x1d1078e5b86169792db54a62384505612984f945801d40862684400634d254958846110010c46948,
0x5fd0e41cd62ae047fc4426e269f5a08b40064587848c54d9ec3ed0e6e5c27dcd6811fd120d9111dd,
0xa663b55558680d089a331129a8b400168628163b00282a517f3590e8cc000601aa3e2e00212a2069,
0x196899c13d279ff12e330010e41c6b2ae047fc21801a10ac179123b00282a517f1ad0e8cc008b62e,
0x8cc1a8ba0584a8fa62885fd0e8ecd6812261122d002998ccd0561ac6986286e05772268ed7f29d92,
0x6364b5488341e6229d9b9c069262128ba33682261d6041123b0010c46a336123300105459847062d,
0x7fc839d82292e70619056758a54a11000fb709f71208a7e4742a207829b863a97ae9b5ae2b98b586,
0xc2beccac55baf2b21d981809de846b65aa3b6d1c681295a5e926e1ec21a07828744dc3211c05,
0x291874d8a40016a2a207638a45a276628a4001b471a951de92602b45a88681d0556d8e809686363b,
0x711ee844e4aeeb1642b21d9818ecfb709f7121f91d1b87029756db565e0243223779294210443de1,
0x7fe44684a50019161db9849364ed3b000e4aeeb1642b21d9ad6057261e12315363ed0e199b991400,
0x415167064a5fe956d4b68b5b88b400439072adff2789b9d27d6764a00212a20335fd9543907294ab,
0x681525558d831a980c2b8005e260008987581044950000cc69832706346525d52a09a002a2492800,
0x549559e98a69a1b1e5609dc790017f29e956d4b66e098432336122e294980024aa1a911967026254,
0x26e741e4b66d5b3a55954c5477860c6758d548790023089999682845541a815a92d8004311a675c1,
0x7909f82900119aba1a2a0dc790015b5a88a2a2078298eaeab8ae62d2610e41c6b810ab64dff1109e,
0x8322063447015ff54a70675a315513044007a9e47e4168ac59058003edc27dc487e53bad8261e5ea,
0xaeab8ae4690450545984aa01a8a456041ff549550e58a69a1b582770440061a3f05e008ac9c045e1,
0x71a0381295a5c77a0e923597f655b8ad8264bd116acd97ddc23d5240595b5a8862b5e981e0a63883,
0x260001ac88661ffade9653d956ada843c880001a062ab1e40029245030afb32b1af2b21d9811e5b4,
0x81e0a79a1669c882617f64a96a0999341586b1a969a1b52a9f0a9b17bd12785f29f89c002a7aa079,
0x9dc1527a061c58c0a6ba9ceb96282e0c15295dd5678752780020de68fe164f8887554a549ef27800,
0xae616ae9e68198c2d8003fde98589869ca40017f64a95a5a82664063403f561ac6a5a686cfaa7c3c,
0x85a825099b678d00fe6a1d558629ac6a5523ea9f7549c000262d8a4649427049e2709c0006b222b7,
0x82a4811a12618156210545a77341a65609e001f7708576109c712021c58caeab91acff291e95fd92,
0x75ae468a461130361ac5613b0017f66e909c03f46800122d6229f93fd1178d7f85a9067a202a43a,
0x6b15853c00711ee56d6a8098cb42baae2b91ac9e7dc9c70988848ff2b5e926a16732076798f1d552,
0x8ba1669c882618415d8884a2d53c98001e67a6063fd8c2d9678b80085aa7221844c1106ca2d000d8,
0x27c005a95a7a98c819e727df94209a121dc0e9a58ae2d000987dc48229f944488859e38b898001c2,
0x53dcc81d8f549b2440fa6499d33d4a9c29f7c1ed0881d8b1b2001a9141b256075480646c8007a89f,
0x6498a50952341a3561a93ea9f755b2001f770a2e858883fcad269b22715b59c9f8198c2700062212,
0x7aa1656de18318caeab8ae59e66c758826a2a60a9bc4601a127fd886c90c415a96f955871d87b400,
0x8596779a06630880013b09a2d2617fa5696a41992049c122d6229f97b488859e38b898000ff511e3,
0x2b5e97dc9a85857791a734230561a818a2baac3c4ec007a9e156cb60020c6360f821eb27000220b6,
0x5d2ba6a18c8323043c396961b9dc2b7b4006791a1d41d59c0077d93509c17d94e0189c2d9444008a,
0x81e0a3fde30ce0c2a49f8598c8815bae99eae2b94ec0070a2e3fe162b5a7269cc8289f56d67adeb9,
0x67a2c7ddc259cff730ad2696700048b584682a202a62c00026664884ed88849ed7dc48b588a119f9,
0x7a98c81a0c1c8268b472000814edc47b95b8098cb42ba742b8ae5888486b19567859e675a6f4ec00,
0xaac148b000832422d95a8adab6a1128c1a50e67759c000ac2daad5a0017fa5696a413b4ec005a95a,
0x5495b59d8c1c6baae62c929104c05a3815815c00360c65624a0003f07270908002d82b8ae330021b,
0x54a4b44d30618ed3826815c00098884448a2b5e97dc9a859c269ca46105762212732078298f0bc9f,
0x15dc47b95b8098cb42ba742b8ae5888486b4448a2b5e97f89a85aa773207829a76122c9258f20e4a,
0x678752612c07d8aa403f0726a260006098f81e9273098000e4032ccac6b21d8706d2b6a0c981c93b,
0x29000711ee56e02632ba5a2b8ae58d1ac985fe95a4182204654166a6289800111228ad7a5f726a16,
0x39ca4001c61c2b65c898220a45fd956001f4bd2b4c0ec26000a5696a41826640d55144400ad7909a,
0x5f9440017f60e874ec00444ad7a49a859a75e1ab6a12f3e595695e4a56858c18211d424b18b8c56f,
0x8021f0f25a001f73008078521955dd9500082df670d8d2d95c420f37addd385e36e63655000735cb,
0x8298c5125a7a84a44941524e79780056dde551ad6697e5b58b231f9a15e369a54370444062079421,
0x6012b51e627a61669d786ada843ca4001314c8ed988005081f4b295a599912d987fe16091e67a606,
0x1d14194c481e5fea668b8b1984c19a3188f5e54c351cd3b60d1e4005584f1ddbc4eca497982a5595,
0x7f8e7120741e4002da766295c9f8b33b874978005254a239fc0020b7d9fc23c0060a95a5cc5601b8,
0x26000260a4711ee5b95b615bc8093b77a4b9203179a1669c795081f4b144a56966608f669fc97908,
0x7fa4190094848a444598859e682a3c730a4000ad7a49a859cc81da75e22c1bd63578a4001b87020e,
0x120448823189d9f990007dcc0998008be3c6ea64001cc78e12490946ea4058c00711ee1d1fa121ba,
0x13e644452f2b5e926a1669d78161a8a14f9035e499a31120580019812dff8582479a0a12a6458e66,
0x31580291c41d1fa121ba7fa40250790004f65547989e9859a75e1a86ac892900007e95a5a87238a4,
0x92e48a60427989a859cc81da75e22c1bca4002bb642bcac8af1e6b41c1851ddbc4ec985045860a95,
0x859a75e22c6a1ab9290f4c195662969ac00711ee5b95b809de290a40005771a6400070614776f251,
0x81a0a4458c73046115f97dc9a8f03a1e9b95e1a86ad0f655a5a5a859dd98104299cc2e0c25711400,
0xa659529178175a7446167a66b001a86ad0f2900062212856642915613d91615bc4ee986126b799e9,
0x342b7a0974654a49b4007e49a121f72b5c23fe6c0022e709e37ddf91222e00156645bc13cc24ee87,
0x70955560d036e82a6920655cc81e0a190a40bc9f1d567678715d16700193415166498488555560e0,
0x448b68306e630718dd7411dff6786584c759a8096c98a9d152081d897d740012c445842b48a7de21,
0x6a2338aeab0f8710020c1b98c1c637ae8477feb96786584c759a8096c98a9d152081d897c65000a4,
0x5621c140db1d5207555a000d05605aa7d74194b61c6370d15a0c22b9cda501a0a9dc391c40011e30,
0x1c5c25682600048b3e371b8ff001f7709ed3fc712b471001ea791005d00056c711c4004305a6f955,
0x1c4007187080e04a0eb61c8262207939264854458ba1669e6c9b54259d7fa5696a4199205743fdf7,
0x2d9e0998480d64d0d400669b17f0810019130a6ba1e99654a45e05d69d11858c1801d95758c7820c,
0xb58447e65c8817401821802300f21b6a19f5e2c189cc1589b870e0e2d93140122220004452f205c3,
0x2fa77204000d4887de667a8b670d9a6b57e5b48c7e65c200067fd013e8242ba208c1a840c8800048,
0x308001c4e4642bc1e41f5092cb0295a594466481858882200069d985e12f205a86961b70cf9a142b,
0x51d12988b6830c18018c7655d40c006407960a95655802912b51d78989a730600859d95758c7820c,
0x9de76050a38a4340002f63e55549b974e401d455800683255856800306007655d631e0831220012b,
0x75a729291056a070f277694348ad5b7a8340004701a5c59c00090229d2726724a4415a81e590f034,
0xa2d034893259dff088342d900569a586e770ac340022b8cc3a9c89a26d745c63048d5a0020c6315d,
0xf25c0d0002f5e4268382ba3c9fdb96edc1494380015b8c1dd0e2068298c7324c8d9b92f4002f45d,
0x4c12292a1b5e1a50d0001204697038001f70d1786a0a46961b3e595a164aa583f4411359c389dcb5,
0xb32b16d0701dd3b2d4c23919162212854c5a6038610340d0006ad995e28b4885d444b5000344452f,
0x51e183241585ba3d9610019f48eb71d52474d23000a46955a0003409ce4aeeb16d0704ecc20d000,
0xa1eb55059959dff0915a99848111f95d2278c52348c007a807a155a585da48e008c03a568008a55e,
0x9299861130220008583448eccac6b26d0701dd3b2203400027392bbac590af01fac9b41dc98a5696,
0x5e0c26ad2c5081f51295a588109c00b32b1ac9b41c0774ed78220a46961b308e46559162212a5a87,
0x11f37d1f5b2acbaeecc3900c0d000615bc13c271d9ceb30270003469c8809ce4aeeb1641b41c13b,
0x48c006a0a46948984a850e00d8d4890018161e15700915b28a30800461146d07909c880000100803,
0x759619d561001ba6e52459c00029538912474d610015e585e170dad5897e1b55a001daadd9c75a75,
0x1a3056ab767d53224005c6297582502a75568007a80748e85569230010f449ea01e85569daadd9f,
0x25195291315e14d304c10012c5081f51295a5a8766481226165e16148d00999665345f7e41b97174,
0x90640305824b14207c895129666481859e979a0a8f1cc58de399912400e13717e9a5ad2240031695,
0x95285094dc801a64043c87de530400032b4ad4e413d90af0c21c11845088811b4261bc6153b50567,
0x4b14207d44a569666406660c18947a599787a807291a5a147a0017478d5b969de5519a6b57e5b58b,
0x2f80069d786aca465695a59824b14220544204007a5e681a0a4458c1e982a55956012b51e621e800,
0xb3c144a15a17c00671d417a7526d5d632068260c2348d001a8291a586cf9a140d2fa669dc480f25c,
0x231f99708d7ade5404070021faa43c801757688d002664005f55d157e65ca1574019ff236c1589c3,
0x291035e0070012c5081f51295a5a870d4be5e122174074485f01c007a8072da8570d9a6b5a65f96d,
0x9d41b1859c02a9e8a5b817c007742f81c067322f0d400642bc220afb00818587a2d40760a9565580,
0x69e160e1f72d52240e354c9957a8b68329656d8c575d60d6556e6408d8967320763d77549eb34e00,
0x8d5ea2da0c630810183c2f6770e00081e0a63ddc5de300e6771e913424ac204007ac7ea707a00178,
0x69d984c0c6a7179222357a8b68315b6308121d7d5ddef0e000120467e6075d033830816308800038,
0x2415017c0031cca408880010d4b5063a0810014346d173a05f0002717da86aca46961b3e595a5838,
0x120da425d89d1c7028218062268dd59580a0003f5f27023400565653c488000b9220810005f204d1,
0x2043002a35120da7e5095d1d87a2300e5c70860168e0f939c1028007a8c856e30505dd0e4cd235f7,
0x4bd306a1a586cad318f9a1555a71791a85f2208101a078298f0e40a9dc0a00230895e4204000ad60,
0x989a77a61602800a599902a167a5e681a0a63046731f78d63c7a8b66e55b0d6550280069d985e111,
0x9892f449982d8ed8321644d09631e93198d57577561d9800870fa5c028000e045029952912b51d78,
0xb3df7064350020c9d98c628285de37230280018884a15316986100a815190681486d95a2d2b51d99,
0x7fc530385f17c006358aa06760a4880027c82029476727605f000280b0298de812318d5dc38001e1,
0x6153b35e87a65950601a86d2ba38bc129555615b341cb0d60c87c8817df98f5cc79aae234002303d,
0x9a6b2d40080e0571890559915088d23400711ee5b95b6f18580a997781a83a536e0900015613dbc,
0x9b09e7ddcc7fa9a2d8d00fc6e5624616a21a7c65194001c1bc6149035e999201879a16aada72e400,
0x1959164d92ad96e45ab8ae5c68106b9921588555560e019400508b9ad96eae2b971a041ae8399215,
0x5628172cbd0019164d92ad96ea9d16ae2b971a041adae8855523400234b5711ee56e02631deae9d0,
0x2e6b65bab8ae5c620e041ad9ea0e4b992151d49e7dd86055fe2d8bd5fd1aa080984c6b002a888418,
0x1b5cb7161f56c358308817e278c62067c5f001c47b95b8098c77aba7406b80e05718901ac0023542,
0x630380d4001960a798a98586b099562d60513dbc6159135e995081806a1b83a412f1b86e55556124,
0x6f0714ec3800203815c62415613dbc6159135e995081806a1b83a412f1b86e558491cb7155b0d60c,
0x86da655558675cb87c6b75a74039ff0e51d635e85dc0e00216aada71ac0083a536e065000265584f,
0xe0005717d7bc35000e40318417c350e1c47b95b5aa021c1bc61591631de2404035e999214257418,
0x9784000074971a7661787f06f39d0417c001208c7f97d978400021b69a1f0d5eb7a101a05e50e625,
0x1b65e0a67717da617c007f931120e71d06d0025e76831b06a29ec357a05f002070a85f120407f97e,
0xa40f97a7e90149371f76e48e20255485dd1c4005f85f859a75e1796a4e2aa4fa5dde517c00759d9,
0x605f34285ab9a6759d9445981c5fe1b4dc52c40000b676ac11c58d62a7b9d8291c4005dc849ee7d,
0x6f0074ec27001c47b95b5aa021c1bc1dd85631de5113b92e485748f1099a0e0400183c8022573212,
0x341796a5a63e85f978290aa079dc3c10000420f33945f0015613dbc01d3b1000010026558278104f,
0x9c6546427000271e60471840711ee5116e56dbc616024ee877788f92065669e6859a76622c7f2af,
0x32d781b516634d25717e5e5e8735f665da6a346d000d05f9793c06d001b46f295a5935a1d1450985,
0x65dfea5696a348e668ba69979338d22150199e303ad9852880001e1b3dfe1c40092e48906536e4f8,
0x339f77f448776378e43005e009a9da66d7123c0099e652108d002038146d379858de474cc480f5f7,
0x208004cc8d23c8d001976d9c324000a56964d4b12399a660f87f13c6e48f7f85f22d0123c003ad01,
0x894130018d570aa7a038a881310cff7fdf726ca15f2229d00904c00341166355c2088d6164b92084,
0x6038001856324b9224194d5d6e4f832c5d2fc1345a815e9083ba5e404310aa0481ea2108060d5e5,
0x9da7e0c1eb2ba3787c48061fea88eb11e3004c000a4386921b9dc2a81c3c0e00099e650c5e887ea2,
0xa56962c59a04e038146da3585698ba4d179634d05708004c006a4825f979734134d1336348e57038,
0x108de32db58dd784783d330810e000634845dc27000e4642bc07ec009d184293a6fe1560e821c490,
0x850357bdeb958800018462215a61bf6f1181b4006ddbf83871906534293a6e57f6a603814f8a0a8d,
0x9f98a17c008520d7ac8d000de8de3a1203e7dddd0b9fa3e676330295e2772e8820011e774e647d97,
0x62a149d9976693da89980c6670d40017e142349c17c0065d9a3e93d3985f661fb3b667796a20c676,
0x3de19339f07dde2400fc122765923723c00398ce7f4800017e734806e64161482a3c18a245f57035,
0x708f73a4d0278005f5cd8348f6fd185b18784936119f74a4cf39cf726c00855874e50a3b583a08d0,
0x27a1561d3942983a08d03dcce7dc48119f9a19e40dd601ee3226c006fd183ed8784936119f7438cf,
0x4e50a60e82342197ae0d271e881a0ab3d8d21e47a18305807b8aca90016b5718f62a078258d26dea,
0x22c3383cb5001ea37572521b62a5bf460fb61cc2849b921e078298f27de75a6363cddd2a40085587,
0x2fc006fcbd460bd002b45a8be001bf61e123ec8781db963cb97dcb572db6500bd000cf0be432e400,
0x2a4002f61561d0a60e82342197ae0d7a09c82acf7dc8733a863f4180ec49a2630664c1001cd6d948,
0x27cd523d4823c00725183eca87e5c27dc48304002a4c1558be725183edc27dc487e4a881d8f63968,
0x602956d5b4544bf2a55c26d8f62a078258d836103055627a1561d0a60e82340f7339f7120ff7e604,
0xfccfa18180f200a25db6667943cf9670e65cc9b00048368ff81237a18440c03b8c6768c16426c00,
0x320005b49e8e82e1ce6a2a55e6710f66493a24c7001de7751c2a4006e5ba4789e002193dde226df7,
0x4610a725b75fd56a5dbf60d366d6822fd3926c78371f78dc3f31ced3227f0ec3da3c9b000ec36e35,
0x5b5ad31c005596b304ca0018784a15730467ddbf33cfb308f796db956c635b636774f63ccee31c00,
0x1ee1ba3da52e9781ec000f07b8ac7b0003b0f68f31c0031db76fe15a5d876d49b5449b00118308c7,
0x79d083cd9577695b11b53a4410ba6a672c1b0c9b00118428706de976d5512fd398409f79df942048,
0x124cd0015c63e078258d424ca26dea1ed8784a154d9cc119f97ddbf439273ecc2615b970ac08f236,
0x7e50823195a55b5544bd865eb7a1093440021e12a19870603b4610a6dd7f60e97a25b5665483e481,
0xe00a86c9d8e00028fa18de2e4b6278e0002356ad648ae765802da3cd3001ea375723360a27de7,
0xb3df78648c36e372dc30078e08d4d368a27320007ac8b7de19874b336e370c0e0320d352231124c8,
0xbd2e5f7a5cb56e1cb7354c2f400855874610a6dd7f60e97a09b5544bf4e4c844d0983de82b1ff,
0x3f51f32cb4230db810447dd7c2dc81002078298f321bf460fb61e126e5364a8bd6b59751e95654c8,
0x3361244e86735870ecc60603c4610a1c2806ddbf5fd83a5e91a25b56653943cf94f081399a512578,
0xaf1822055c63e073284f26c8f20400205565c9c9375182f8c181d8f639682040013c8f344c82c087,
0xbca39609b001cc119f97de367082f77609778f66e29731db58bd296ad955e2883109523c0039190,
0x2d1f78f8da44d0953e043489b001c23a43f90a708901e2d000821cb7220492913154da801f7580cf,
0x320004a9476ccc7000480ce0c778f6421ddb52008e5452dc004fd296e195a2184254e34aa4026da0,
0x654b77dccf31e086f9cb3f49b000c7676749c0053214c15a2767dd7890f6750c7001b36bcfd89c56,
0x449e7829ab665cc119f97de2b7083e815780e85d26a843200056c8f81d8f57c6a26db5a5e95a29b8,
0xa216c611b838c951fe078289f7e636121f70bcc8001cc1183b0f1f98f2258ac7f696057707f00108,
0x51600154b40013f4a4b46e195a2184254e34a8c49006881178929a544c551ea001e8007a8c865695,
0x33c2f1e9b5a5e95a29b8654c72d0b64211218dab8e23361586a39380548c15a7289dd71e8008e656,
0x2b184a2298654b74a5b86d69713c0044d0968cac7fcac001cb501be72204a60d8611132d0007ddc2,
0x53da381201110250862013c0013d916fd183ed816e536438c856c8f26e078298f5486a1e88b2d0b5,
0x13eb6559c9460fb60594709f7120da118d97e607828b427d8f6383383d5b2f952aeab8ae4a561113,
0x6e20fa5db51e9019f8e60ca0452044682262040053da381201110218987a00081030af62212856bc,
0x4b87a8827e112040c87a002b65b8be724c181d183ee4963d8e60594709f754aba7f44836ab81d0b4,
0x1e913424e34a94f810d292c7a00184676989d07a1e8007f64f33d863d08b001dd8e53e5160075025,
0x65a392568fa601a06e004f85590901a514f22c0011a0763d521a87a1e800120da1d0b46e2976d48b,
0x1a88b6e16c1d137a568a614055160092e701559d404f44a94f810d21e8007ee367749b002079242f,
0x5f90e73207925963b61b44da622c00205916fd183ed816e5364387a7ddc233c9b7320763c2f54a39,
0xae0a53e948398a5001a06a60389844294007ddfe22d6e725c23ec8b001916fd183ed816e5c24d89b,
0x255a6a611038c92900ca00196326003645541e40614c7002b65b9c9460fb60594639c2a5eba7f5b5,
0x1204681c749258f6e152295916fd183ed816e536438ca44d8469a1ba602a9f9c16f9401e80031e1b,
0xa6062501be1405a80e088a07e801da55c500020f704b4501586fa986109544cc622c001e9586b08b,
0x10e41da17fcab294001546180061001916fd183ed816e6974d9b54392922cda560c786c95a3cbb,
0x81e0a1d24963db854850ad96e2f8817248a561183ed816518e22ebaae2b91a461910a529d9b9c050,
0x659528e4ab83c8b958b46e17e7e8e6140003b496156005301b6e28f2ac00725c23ec8100048119f9,
0x7745721a0763e0f959c173d4c15c001e8507ddfe2056e645bf460fb605b94d89b439cc81e4963c2f,
0x6e64f2d00033dbb5fa4f398ab0016e2f9c971a038104545045000c5a5d6e2f9b76e1c680e047e937,
0x704b46ecab7de4f9004873c745f9476e1c809c84a99e9939d528c5e8016006e051ac5700256495dd,
0x532687048c820b400194644452ac0015d81115bf6f0771c06d4513b38d094c98c92e519218d54a0f,
0x86e2c0520569cca000f73f4d231c005b8be115c96048681e0aa5e4963db81d137120837fa4b3b586,
0x21dcc5f6257983b328ca001528226315887231eb81e208759e575e63286f31978879a78141433400,
0x920423284636a075617e63ced54a5218457001f77f8ed5f8cf31dc125a406e546774cd63c7881e57,
0x51db87868001585f8ed7fa5211a071858f548b4000572d1bf315bc1dd81a61c64506d6318592e51,
0x758080002a1be765e0682317d79a166a9a7815300f5ff68c6800074880a31a2573e9a7815a36b201,
0x6e54677408555ac18a05441a9020001a8560206881dcc0ee250200086c1404a058886b021e69d15d,
0x216e115c670a04358d848008000c56f0776053ba61c64506d6318592e51920c73b4427049651e40,
0x2d0080018131697a556e2f9b87188680e0481c746a58f11c057fd10548226767004800369f77f8cf,
0x8a4cf04201561db6a69f02000115141c1bc1dd854ec0a04800809ec77808561ac048454507061651,
0x31697a56b65b8be6e17f655c621a03812072914f3598f6393044552ae984229e97deb8aa1c206920,
0x4114099566f0776153b0280800181316955b97f655084c5e7818d97ded0708f50400056c0804981,
0x754360011409826001c96fd6e048000040200c047cdf47d6cab2c3472acd0d85b13810000087a9ee,
0xd80033cd84805b001589845a61a9f8fd454fa2b754b69584e0014f4c120674cf9d158265a91d69f,
0x7ddc23d5241c8869b207829e463d8e0bc8356d52aeab8ae4690d85b5604e16a9f76e008045909227,
0x36644c56f0776053b719146140a02800ad96e71a038128309981650d6a5e956e17f65511290d9,
0x4506d4c985631134264b922516b1585546a09c6768dff7a43985a720ee071bd7869c7d8167705036,
0x15c080d96e2f84571a046048681d4f0ca979258f4067e6e1c17e94c39808000c56f0776053ba61c6,
0x425326b19a6368b5701806a052106b5e5e64880a0000c2bd8884a15af2c70480a7b95b2ae027b1de,
0x63c36000c56f07761dc6451416140a6e8949000a0015b2da0c77a4b9200a3b56f5316d2300a00113,
0x92045424ed5bd4c5b48c114006355c211e885045002b45b8be2da0c719c280e043d4796308681d68,
0xad16e0d9c6a480a000c561d14505851395b2d8458300a77865028006e8949004e0015b2da0c77a4b,
0x1c609a041de92359114c12f365f7360ec709043d6d03aa092358f57036001ee7e874121f77f80a,
0x5068e6145c902412501b53408000365b8c56f07761d1450407a3818a2d99448b63b60c83d0963436,
0x195e895da8003a02800020e464182a5e956ddb85fd800299551dad73436ad0c2225673fa0531514,
0xd8006358a9d82a0a51d11400579daade0114aa2aa4586a57687d8c8306c0d80070df682d4e7b1cc,
0x1cc148e236631cc81e0a115ec1b1761ade60d8005f8e57c12f0d9ec26e0c732071167e0aa1b87da6,
0x1b160832769dc290280013a0c2204581d60801cc7689b5784e0006c78a1f1380040436230ce57285,
0x7d4259d3b61695a5a875112c9024123919225ee7e874121f77f8948480a668362cd5c6284e69a1b,
0x7d42a56960d96e2f9c680e041e436001bc6153ba1c654b11910036002b4ad4c2261bc1dd141c141,
0x25595de90b0280a000b3cb67dcc0138009158785440001ee56e02778366063b5b9873143600114,
0x5258b4b18501e05a5696a1d44a1519669fc83a41661b86e6164904e8318c0a1dd56d6912a0711428,
0x6f0774edc601d8161cc501c004501f50807a1d44465c313807001ad5c96f6f0774edc61011407d42,
0x1c007240aad16e028006f1350280002ac00d82801d6e5c8267358170df682e952d9f16550801c00,
0x75656481db8045307c002da2b05c598fe20618248060b459be72ea5985db7895205c0039190af007,
0x10c51db30a0005ee186787505e760a01f431056f94e07c006118aaa15207c1f001f6a95be0a000,
0x7a4ad81e0a56c2f0c98e20ebaae2b907c118561867a261d428612a80621b69958554644812536c16,
0x14477fd869d8224158a9c1526741f0002660697a56926e17f654d629111365f7708f54922d05886,
0x80e04a0c167b95b2fa02779d007d140390561a4b920830580060611a5e95a48716e08681c7494c32,
0x7782600011856180621b6b9a65541f00114039934140e000166f13b35d874500e4b016002b65b9c6,
0x56ebaaa2b8ae41f5ee0b8561872c1886d9e56261898bc099a88a417092019d8ef6295201c00809d2,
0x80e04a0c0e60697a56926e17f35911365f7708f54907264c869b1e92b60782905459e40c98e20d84,
0x63ab7aeab9020000040200c047cdf47d6cab2c34ac6b21d8106d00802807030afaf016646b65b9c6,
0x77d9341d7f64aa4539e87065d038007909f5d20a6adcc8aa860dc0a0015b2f9e33048a81e0a860a5,
0x5480e001ee028160015b2f9e33048a81e0a63abaae2b903a37022185fca766e709a8690c29103800,
0x1a430a441700191ad96e205f7121f90595b2f80e78cc181c1163acf02218832ba64ab8ae5056b98d,
0x5dd131f1ff68c1f002b65b881045f7121f98dc1656cbe021e3306075fca78618eaeab8ae59b9c26a,
0x6141f000245e91da50397fc22082740800019c2734a049d07c7fc2209000414e38718d901e854892,
0x44cd2810d4014006999d55420001b55b1296e223a3c95068bba61786f9aa07da6561556742099e4b,
0x809cc81e0a77a496399686c1fa5e9535e8e6e0744dc48015f76164b9013e076700810c4145a24958,
0x975c10800061db984a154d90e1981f001ee56e02779d00440005d876e612855360450e199ee56c9b,
0x2f9e3306078298eaeab8ae420022378617f29d9b9c26a1a430a4405001df081f685dc1080007a14e,
0x2b45b972205f7734487e60b7d816538be2a0080000c2bebc038050441fad96e205f7121f90595b,
0x871cd038006d4905b12988c0e0000861cc26e41f849ee56c9b7b1cc829c37356f5b5cb45a177a008,
0xad0170140061cc26e41f849367b95b26dec809cc829de03a97a55b860137415856364b570847a16f,
0x7c0037830816766a42a87c170016f7f0846626792d8503800ad16e02000460fb60405391900200e,
0xa91d07c006355c7a00e7361c04c178dc482c9f707c2e9d82a86e1f6981f0023a6e4f83c99863255,
0x9216f5e9b9799083e25e660318121a109cc89420002078281f4153445985510d094d6f5e90897829,
0xa89a90621f098003e0f2661e9868240018579a41869b9660f8088004153445813615443425392e41,
0x1f77f8ce3ad010a40009aa28e8ff7dc2e9da6a0a57c9dcba699790980086e1f69828000de1ba05,
0x8421001e82a80e895cd7321c04c224cc8e8c0246e5e329eb00a0180f037800260a448084258800e,
0x90003c8242c9f973022001b926dcc78e1aac1982153c7f029120d58dd010c1e59a8280783c80220
]

private def ch_0_2 : List Nat := [
0x7f1c8662b09942278c0e00013089b926dcc78ca7869987f1cd084240a0180f03709813001e57ad01,
0x579e104c0030c0d034007b95b1c6027781f018206355c03a48615332381344cae7ae25875cc7356f,
0x1cd7217e07c0080e043fdfe04e3011c4b01a0a8dc431ba60784a65d8130003a2ba00571da6360c,
0x5f88533a047dcff0180081e0a7a0170a2378e82a121f70ba7605c0044c1307e1c7ad5c635e283020,
0x2cf1c5fe5786c751daadc51802012862402e72056050b43e8dc0b0020c6355c05c068c0ae404e5,
0x197a5e8ca599a03ab56f49e4e6412398543cf94f1346602002c067341f8117e04cff7dcce40406,
0x5c007c9f19413325013001cd6d81f81149a5e8ca58b13fc8e1c5fe56c94ad5bd27a403e53c02c0e,
0x4e49e9040b0828fa183e7e5cc018004f0f902c52a640b0008e24e89080006d5bda301f001eb7895c,
0x6940d001f682c9c02c0039190af13a035ee0180e70df682ecf1c54e7f95b5786cad5daade008041f,
0x43c1900205a785a04400b3cb67dc19038000450b035be02ecf2d9f70640b00135a64df6d41886d0f,
0x7ddff9a8ce68d890b901954922ca3f09c679bc11001585f9a96cdb06be2808000415163417e6cdb1,
0x120ff812201100d002749d40903c7589204094d28fc090021c0a19d3401804689379988dc481043d,
0x9490f3ac09000d219e04024ff1d5f7070090010b0340e831be0658d549a0080117600907a24071f7,
0x56e0277a5392e4802505458d056038698050018d549a0025585f9a96b038815a62e9135e061330bb,
0xb2acb0d2b1ac87604007015c96dc086fe1561d0a5fd83a0806030af64460af13a905b93e00b035ee,
0x24000217e4d9b06cd0e5e1293121b65414a2009001ee56e027b1de1e8060000100803011f37d1f5,
0x12044118d97e6070598f6383356d52ae9a088025b5a00a101b66634776396e6b6912b866226529b3,
0x291295e1b5205f7a5e2a12046365f981db87913163c330aad48027e32406001a980e0506809205f7,
0x29d9b9c00b001366e50790185024000184f561ac025404f5103e9c118a05611a686e88310b85fd95,
0x9c81503400205f712046365f981e0a0598f6383356d528220fae8611fa0008c09ad8be912b8ae4a5,
0x4392a3218456e98a208f81d9563ca44a5525e1b5158c4a5db88a4b77dd9f0be24075d43d9de75e38,
0x6e195a2184254e33182b8024044c5503800a568a6545a44a8e6ae3303800501c118a0502c084d9b9,
0x23e0763d5203a0c7780f186406158638d374993839c0e0020f22dd16e13f03c000ccb6039b55b129,
0x56d52ae9b822c95184c980009094a0276b62fa44892b8ae4a525ca79c009000085f9366e50e3215b,
0x65006025ee56e027b1de140060004f5600d0388102df76f848118d97e60782a8aa601663d8e0cd6c,
0x81d8f63968024000040200c047cdf47d6cab2c34ac6b21d81001c05030af62212856bc049183ed81,
0xad091701bfa296c030000495b460fb025b926dcc81e0a63d5c2f6145bde87adcd8340b0016e2f8c1,
0x8309c8348d7c95c8418f7be0718d5b420f3655f0a22953dd6c39db849c956147f034007b80b02c00,
0x7e448028004d9b94380d2d817835f1420f3655f0a22954056c6e095310c65e4817dc460ce0703400,
0x31bf61d1803000049183ec0d7b80b8480961c0b0004f8516f7340a61c0d8480d0016e024817dc0a,
0x7ea97a568a121dd135807fa39530ed516002b1325c054034006e2976d5974a5404a94839c0d002b4,
0x641820301202d183ec0d13dad5bc0b001ee56c0961db98493626dec7320782a4963d8e5700d5b074,
0x63e077300d00187024090004f6b56f030000040200c047cdf47d6cab2c34ac6b21d81001c05018e4,
0x20a8f06289668fa440800300047d1e3980e001b926e4120985a3c18a259a4413d0d45f661e35721a,
0x81d8f570b52e5f703400031ee56e027787102518429c96dd7f0229760db565cbfa09395200e6e40d,
0x5b4b07ae078658f2ce370c0e0048003fcd581011001483b5fe7e0dc398fd03c008360f6340e001cc,
0x1ee56c09808714610a725b75fc08a5d836d4bfa0939038125be147bdeb570080000f045f77f8ed,
0x8247b634090015b7bd5c7ac8d83df17a20ab3cb63cddd3984c405b93b11f8d44926a307303ba1809,
0x18e46418202e150300813d6f851cd0256e029c946008001871c1186de976d539025ea3755c63e07,
0x18f63609028007a8dd5718f81e091ed8d024000040200c047cdf47d6cab2c34ac6b21d81001c05,
0xb3e2b030007bc0a57a0d768170300c0021ba3cba5e1ab6950f038000ec3c171ff8ada2120a28dc0c,
0x235e80300013d7e850090381817289664f93980c81e0a63d5c235e8024000f2000315c7ac8d83c13,
0x3fc46811d4a185e8003c03000571eb2360fb3c717f95e1b01376a00a3de57e43e0380081e0a63d5c,
0x2a0fb3c717f95e1b1da8028fa183e7e40d030003b40f045fe038008500c039ef0295e835f27f9f8,
0x7fa19250b38e6370b8e003400b3df77f8b91b2860380021cb0a1a0f1703c1b2cf8ac0d0000c03a0d,
0x7ddfe2500e8da397306ca180c000732a4f75787876a008dc3c0fa8f038005700d81c0e83c117adf7,
0x605d86ce6a3d783f4bb23074028003e9102000e000f442480034000317e5200d63c0a81e0983411,
0x2506c8e42e9da6a0aa075f0370280086e8f2e979699ac4400d0000f0340a5700e668eca24f943d3c,
0x4610a6dd7f60e9707e822fc9e4e641615ee031975200a03418172895e19a3e93d398cb7f5fb7e03f,
0x6140a54409004000040200c047cdf47d6cab2c34ac6b21d81001c05018e46418202e15022b461c70,
0x7d1f5b2acb0d2b1ac8760400701406391906080b85408ad1871c118429b75fd83a5c1f2fc9e4e641,
0x100803011f3
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1092 88 0x18000000000000d00000000002ffe00000000000ffc0000000000000000000000000000000004445400000401004401010100000041004400101010102000087c0051725f956000000000000000000000000000000008800000008008000000008000008000000800080800800846108831e100008900000204000008008000004000550005000004500055102220425000100030002205500401300450a7880000000000000000000000000000010000100001100011001001010100100110010100100058012800000000111090000000015055500000000011110114d180000000000000008404000000000000008210200000000011101125008000400080010208200308f777a3777020a20004977f777370000a208288777777762008208008255d55550510110110c324d0893cb22824881dfbbb302222202248e1965860961867863861941d1feefefffeeee000000000000000000020000000200000000000000000000000000000000000002000000000000000000000000000000000200208208308208000a088882084457464c4423ef7557f351505550111202000200035151501144224208000402000000c53545542512140040a200240432002040554454c732c2284552402440524000ffffbf5fd7fffffffd440f
      ((Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 129, 0) :: (Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x72970b100067103455ab61d9693e7ba242b09a7ab0c005b2a8b08007e9f3671ce40e4f6adac5b2c1,
0xb4457ee536c11e17a100f81f9d2c6001e87e1db72970b14007bc467b22c72d5e74e0db0de87e1db,
0x6c11e17a100fa0b9d0377ec1fb1c00119ecb159c80503455ab7558765a165c289635ca0fe709002b,
0x455ab7558765a165c27ba258d711cab1c228741e7fa4c69e8702c13962c7001ec9003d9c02b0b653,
0x7b6506adc40ca598741e7fa009303169e7aa1c0b04e529edce08e26b1c00755db7b6c80019c80503,
0x6c2500ca0db25a76468f875ae7155b3f5d0b28009324610ac90015eb1ac77a2c508ac85c1f4729b0,
0x6add561d96b267b69e98a42cb7b9c58741ea1c1302e58b10006458b8750a716cb001e87eac87d1a9,
0x43acc0019c4559685a7b17a100da0b112ca002a85aac700177b0ac4b1dcb8b04608aca6720140d15,
0x3cd74b3c003d0b35aece002cca7d816090eb34005714b11d14480d65b69f6f5e53da83a7c0061185,
0xb51550e9b9418d6c67897c1d9b2cd60eceb3d845714b210ae11cfe414a13cd74b34004451a318a1,
0xaf6be53150580e83a0006c6129409a0c50d9e8a8b380085a7b0d82682e7a0e4447ee10a706905853,
0x6f4f33d283af4005b574359982fa69580004c5173c9310002014e1053c0004818a6d4b002bc52d4f,
0x580ec3a508af4000954b942be0021ba48340ce089d0276198d5710f4553011cd836ca89b29c4c560,
0xaceb4af67a0c65052e1ba483482027af400afa1ba4abd0d0338214345a74618db2a18d5729c11d31,
0x5218d9e1c84f982285fb97e63106d0002bd60ebd00210848db1114b4561b634339d2cf000e8602af,
0x636d054555616cc4391d9c0c10ce1bb400038858b42d00019325dfba6d814398297e63106d100115,
0xb480052ebe9427a0c6d3002749c044b329c57e9f11c2e451209b0d62a56d9f1bdb4800ac6afb4515,
0xb315f11d14480d65b5bd3b27c435162a69f2a4009ea700998d43dc89d8270d208b500045543636d2,
0x11d203e16d5d0923788042c80001a06f4f883cf8002cdb3ebdb40e8abeb3ad2d386c33b48dba72d4,
0x57c842b8b35d268680840008085a7b0d82682e7a110397eecca7069a7d4320000b4e1b0ced4b315f,
0x36d312a29c581a03a65b2000085a7b0d82682e7a0e5fb1a51563484ae184ae6ba5aebb6f67f21000,
0x24800842cf1120b9ec36210003a2afaceb4ad88060084b4e1ba4833b5034822746198d57d154c047,
0x281fb1e256481761a0f6219792180085a7b0583609a0ba6e7a0e5fb606cc1a50e45151454a063678,
0xb52cc544e21608625e9b6050e45182282569e0d86350f20000455435218d9e274720444fa9c608a1,
0x835d053c8002e589481373a7b8a833b502320000a1da78fdce94ace2a480ac6af2118324ad386c33,
0x562a5a9ac46e2034191e6cdec118227bdd57d2488de236a8427fa00729c4876c76aeca929cb579d3,
0x711d5b1dab2861d870212a40002c09960a10020882c70218920018a64dfba603761e7643dc821800,
0x7406d434f6000300c9d39b1ee741ce968b3002762181330a5f2180080603671b87fcae001ca720fc,
0xdc412ce0d9ee7a7406d43486000427fa4c6b94e56ea669ca9218398220b248270d8419ecb38367a,
0x89ef249fe8024c2199a218000784286892000f68681e7fa4c6b94e56ea669ca9218398220b24827,
0x6361b9e033286706ac785693e000c02ea1b4c4006759a65d163e00085a7b0e60b0dcf60022b55c46,
0x2c1e7fa00754db9229c3d8f87dd314f9ae5395b5aaa569dce6ad8aa625261dd34e086001164c0d0,
0x4f9b38ad6c079ae9301e001ec7dc467bdac7556a4f800671937ec866e106479c46cdec87046089ef,
0x7f9d58d6470da0b3403486c1e001ec6ce400841d8740b026574f80007a1d089ec8adb307800285ab,
0x6b99a7f94ea95a761e90658927b22b6cc1e0004608892248000799685a7b3d9fb4f846089ef7d492,
0x7564732d1c4e8d02f21b4e800881ce93dab6b16c4f8006e1b3418860008640d157118d9e01e67543,
0xad10e72d827ba596b148001ec21a2b9399c72d0345640579c463596859d3836783d9fb741c80853e,
0x600e85e40085a7b0d20b0d9600019a69eae3a1f553ab06c612aca5060c320c60d9e82db329554581,
0x581310cd139d27032c4408e8aa702d1e2509695a5d5b16add01c94e441d394979b32d0a7e0100183,
0x4c0d032d8d86e8a0cd799c0230b4789425a569756c6cc7407253ad14429f74e010011550d8d3421b,
0x802875224c6e0864191e5163f711d5918848059d3e1433d9fb64c1e0020164cdb7ee9c3d93145913,
0x4e9b86c24c5b19a6c5f54e8004191e7554f9216a6c53a000320c42d9e8840001e4e846088927bdfe,
0x9015e7113e65a1674e0d754f67edd091e35084cb470d080a1b5801e00046248207bdfe8029c21250,
0x60e9b609814393a0001f8400d046524e800755db40e2b670cb001ca0793a7b0868ae4e671cb40d15,
0xb69ba2588ab8e860d826050e53c002f4348211f0913a9e2740f689622ae3a14e6c5ac848a196416,
0x6adb0a26530b6200014f5395b5b1882a1aba26539483d6c2744783e84099804006c5ac84a5396416,
0x5162017e1084a9a0fa086c070b1ea6ab8e8604a061951588e351400b310e45151280a00014e5b188,
0x9a470867a6721d55d914ea257354507e10036526adac5b0cb00278075c95140b02657514008051c,
0x5940057570735cb93d0a6adac5b201000cb5757072e4e7e5d28359d42a41465c565d8e85a7b3d9fb,
0x19d805db8ae4e671cb455435799661d9a74e0da42c369eae3a16cac2b2ad155584e68a800a9565,
0x8a80052287520007b08632d659a19d8a9036722b76d7087dcb7150a32c007e5cb57970b05db8ae68,
0x6c1ee941c50ca1d9480b8a80040d06629b0a625061c320c4848367aa71d02a04482d104b1cb76170,
0x32c46088927bdfe8022a6e10688dd5078005964c669f5521ae5395b5b1a78a9d56ad5d5c223735cb,
0x894cf034007354507e10036526adac5b00d001fe9319a8a8006e0867b203119efb21f432c002b81e,
0x7e1cb76dca9050a4655d7159763a1674a0d9ecf67ec2691c219ea1d6440d87e01034004ea1b03506,
0x4281e0022b7e1996711865987a408000170805cb8b1f96741e00080078cb595e87e99d8a8927b2c5,
0x675945622c57aa662dd3836c2741ab6b64fa39ce06101a3daa5140076dca5c01e72e1f8b1f97159d,
0x2545e842610f945001ef079e87fd99672020edfb878b191e34515f97cdcb579ce93dab6b16c07800,
0xac2b2ad155584e680400a9ac215dab6b652961ce405aaa668f6c41852e16a3a7b3da901724761d0c,
0x6c6592680094a58739016aa8f52e169ee90171874305e2b6108202c9a0005c14551400ab8e853954,
0x2a926a1084aac0fa0882c64ab46f2051b26800b4d4b0ecb77ee8f085aa9167c0005e2690c4705c,
0xb31144395135c585651a31908000e8abd80aceccad15f5bce03a800609814452d4389c3c0ea4209c,
0x4305c2065f1bc0084212a6a8d0fa0882c814306f3aab16049cabe634218654458468cc1ad591bc00,
0x9f19774e2c268007e5cb579d3835d0806a6b09ab6b5459a0579f2169ecf6a41fb099879e89a1bc99,
0x4200062197a409c0009a271d38b1196749a0020d9f1d09ee9061d2c4d45c62e59a38182700062290,
0x806a6b09ab6b49a15d5f8b1d3836687409a0019d2713557c009ee9005188a393562d450019661e90,
0x5150152daaa3c6f0019d91d353d9975bc002c49a72e2c6753542997714f67ee36085918749a0015e,
0x6094a389a001e87fd99671fe80a061bd082696f5622ca99cbb095e5c1ab6b5d383457949d0961ce,
0x6b25294c0b060656c28e47d8a17e109803e194002694e62298a5c94268006b25202d4f47c5f84a8d,
0x575cb749cd8362c7e5cf676414650a65d8e859c59ecf67ec2691c219ea1d6453a86c9a4311b29e20,
0x86d601bc00b157064c9a001cb9051942821639c5874a26455d8bccf7fe257493a1bc001bddb72970,
0x6461d1bc001bcf865d1972ec55c1ca7fd9c4216f1bc00858f67ee47269cb1be029050a6682171636,
0x621354b18b2060ba383e840164e8006746f76cb17a1ff6659c4220649d5f4d60165dc53d9fb8d821,
0x73a5201d4557e789d80605a9b4e8001401d95d5f0005c2060b95cb20f81da8a7806945002169ee90,
0x694d75b545002b1abd511584c389285140076e064ead352e7c8483b2ddfba3d9015d00085aa87501,
0x6a98b875004051c8c698a395f738162600c94a919d9790985c9ea57096cc514e85717f12d1443a5d,
0x6659c7fa02741084e9707299015e06516163da4762e8e060168486f002d352e120edfba3e47085a9,
0x4e80057c5c9613a05807a6e780193a00210a681f01a784e8001bd585de2ca99cbb095eb15ad74e0d,
0x85a96aa1d4010157dce949ac01e669e05c01a76a6c1615c0085a7b3d9fb0861d4e900430648485e,
0x1910091481171aa97e8f6c41e001a91928f190007299015dff6659c809088193ab4d4b8483b7ee8f,
0x2c57001ec2001e1946f7e9f972d5e805d3836a6742c26b4575c1db7fd996720281a7c9ecf67ec21,
0x805cb15df57b9b16b1c594259874320c41302e529ea7b08c2586c1e0019d3e1049edac714139621d,
0x6c6500c8312120d9ea9c09444822041edcf46c65001656981e11822249fe802876b56caa1aea9958,
0x1906361a875c5806a56a9a661e99a600582e742bc9e46c800020489dd54246923dfb1bc005696a,
0x4391d305b2a1481001fb23d09461b3754ab7dde92015369987a4c84941b153aa6aaaab5ca4334080,
0x6155c768e05eaa46f58c7ad6f0010e4e93a00185571da3804aa91450011d358c15b6856f53a00182,
0x9a0000bc4482260000813a2af4eab3616b4570e05e9465ccfb8c4001220882c7b1c2105e4813a13a,
0x9a0e8abeb3ad27c6155c3817a519733ed6f0010e474d63066d5cd9f9f000ac582abd0e474d630559,
0xa6297a4c84941b10614e56ea673aaa96aabab1d05caad340c01e147435d39e8260ba635be6084179,
0x8220b46c702be76868099fc009a0785e61043c4436e0b762a09fc00539586b8d0301169f00046187,
0x3ec003a2af602b3b32b4570e05e9733e8fb480fa001096cdd57dde95bd6f0007d9ea7fa7044080db,
0xaaeac5caad340c01d91945a5074e0d049d04356f1f67a3e8fb97e632310f46c7836e9c3ec0004e7f,
0xb32683a15c5a0e020000110209d1730025f98caf0751b9e09e5bc0054da6a1e7c6aaa6a66a8aa95b,
0x425186cdd52adf77a5906361a876707142557a01a9650739aa699876c65aa6693740785bd7384179,
0x6cdd52adf77a5ce61e892125a7402697e639dc36230788693dab59072eac3ec00194911bc803ec69,
0x1a6ab5caac342ad1f67f97e632310f46d6f36e9c3ec00740c281e360da7f0008b1e2775bc0042518,
0x2a86c6502129c1120b0da91562a7341a68da876ba9f002a5a9a910014e56ea5a99a6aaa8704cfb,
0x72dc57b865001e9b21f4a98002027b3d9fb3ee0489dca1a46f425f471190874fb0029f5a8913ecfb,
0x9206c6421a874653d9607ee3b1a5c491e0434158a969169ac7a1dad19400195ada1da6a9558804f8,
0x8919d72eab51c69aec00539588069f6b8577d69f002a554d58805901a5cb87547714c53f6ba00223,
0x63673075a23a15c5a0e05bc00ac6af544f9518666c959358dfa11a2000f94391d359a29b4f9001f5,
0x1d8fb6aa5066a998d9165803681e0b6223b098442b610a628946d796291851c8b5bdcb9deadb32ac,
0x640699ea99869094603682d872ad8d954442b610a267346d791e01db31a23a15c5a0e05bc00aecd0,
0x37d1a688003a15c5a0e05a0009ecf67eeba69a876b413a7e91aa2aa56d6f929cb74e0d89172099aa,
0x1e179942cc5a2b1abd51688ad2bd1b1209e9d09e0020b9cc052b5fb0751b518f92b40019959358de,
0x46187a5e9327a0d2125a74dce929477b99d278001a48f7ec6900109461872ad8da62939c17384084,
0x5bc9e562013e1cb7d4d03011919400a969169a876b6a8aa95b27aab891723ecf8278006421a87469,
0x2ac004263b3616095e1a02cab0014e562016b9cb7e4f815cf67ec2127800118227bea6664652446f,
0x6c3e822761c0d800268069798427806cad0027b3d9fb04c21914d09fcab2c61a8d80b66a5797c8c,
0x90c8f2ac008be1a2b4092b4002c4af82e3b1203e84034a71798c4d8000d8a701a0f4ad9c0fa2b400,
0x6a685e61006c3e9d0ad001ef2acf87e5f574e0d341aa1d8c07407aa66504590d98c13360ad085fb,
0x3ec006287da627a61cfaac582abcada70db0fa081c0d85e50e474c1566856e8f900212a801236000,
0x3ed351f4f99e9f3878fa2c4af82eb160a3b122af2f4d85e50e474c1566856e87d00187a4c1a1e270,
0x2be3666a6397c8c1f4002c4af4265f6299aa6116620af000f80d4c07e51674e0d741cf1e90d98c13,
0x30a6397c8c2ac0054da6a1dad27a91aa2aa56eabab172ab4ab0edfb0862f914d06aa991f67b04e7f,
0x451956be0f360006057f3a0c500114439333b4c20026397c8c2bc002ae36888d0315c5404ab0019a,
0xfa0882d862315195c58469113186b564c6002cc4510e544d8174ed3c57d3600006016848f90011a,
0x362105e4d14811d174ed564d41ad2831800359591985d346534144c3440006c3e9d0d8000d860e10,
0x5a15c62c2d0ac78381274d57a68dbd3a60f9a4b81e000ac6af31981612a15458763697a4c2d0f42b,
0xa5299a5c3e821aa621876191c4d55c3817a4d8f31e0004510e3b4c35e9bd3c684344005fd84a6293,
0x2ac005e9363ccab002169ecf67ec138782186a1d2ae2c72dd383622740269e8af3e4c63a07834580,
0xd5fb8782107c3e8220b876746182f5727a380255e8f4445daa8c1201a530bc002ace05acf33d11a,
0x3b5855e95c6f4f185e0f469da82d8c2ca98309870bc0060294a66976a9874051c738ab4d5887d43b,
0x632a40bc00570e05e9bd319a0631984a0d1789d77ccd1002a4860f93440083deb794c60002f4510e,
0x8b1f93e0d1001cb74e0d88ab4ad9d00bd7fa6297a4d8034585ae2ccae67a5ac266f5e14ea0c3e59f,
0x608da95cf3000310967a3a400616cc4767a30426565ba35a85a4cf961ea1350003a2af0beb30bc00,
0x7ad98680004a10b414f05e8008761c0856f001af480c16e9593ec00661957ed59114de86a504740f,
0xabcd44510e175af615823b4af3e17d319a535000604fb351516817a3ce0983deb774d40006771959,
0x6995b1e07800114438c330c00555591ac675e8f3000d172d5e80622a95d3835a73a5d0a1dad6bab1,
0x69a876b478aa0d156c2f3cc00352169ecf67ecf91e287a6da6a96ae604f330cd4001ad27aa5a46a8,
0x69aa553a016c5c54ac780014b049ad27aa5a85a661d8da6297a4c8b362748780522c003a2aea9691,
0xaa16a1f4001e20476d0923c697ee27084780007d64069425db2c56f3ccd460e108481b0608b1e287,
0x341e6e1b57fa00195ec6cdf0401991e07da1da6a955356201641cb5bdf97159d4280d001ad27a91,
0x72d91ac50a5bdae651fba1c4569a48a9d636e2c7aa599aade8711ca4a81e0029169ec7a1dad07800,
0x749ac286589481308e7a9c2608418e151199d9947ec39092081940041df16d9fe6681eab8e8552b0,
0x74a5a73d0f2fcb986c78001ff929cd74a521e0007d999641577fe29575a6582873e0336b40b9296a,
0xa96ae3a14d6c1ab84a50965832118243a9560465001ad02d5a5a8576b25804e7b1e1997a1cd94832,
0x3707c86d1956c3313e741e000079b47b046088927bdfe891f5921cb715b8875918e11f19478a1da6,
0x6ae129425921032a7295110208220b1f0e8ab9a7918369ece91e07d00183609814387c0010747dc5,
0x4e47963a9c5cc580029ba569a2611963a70b30795456238c980024a43cb9350008365a0c88b001b0,
0x86d910cd0747db46b0d474a52161838429a1102082078160002618143982616565442e38c589e962,
0x351d21e185adeb55547943acc475989ea0c0c5b2940980018361a10820441e4005456238c780021d,
0x875919191f5803682e1b112103e454a6e781f01d95858000f8261c51614bb4e500c858001018f1d0,
0x89ef891f5921cb6e2051f55a5aac7a46ae3a1cdac2b222dcf162169ecf67ec6a4650a639b4715ac,
0x574331f5d2835d01e1852618361a108204316000b310e9c18106a95260008adf82e59c4547d00046,
0x7b1076d0f300287161ec6d08641d017c605669a7ab8e8552b0ac5cb6450a8f16f651fb710f6115ef,
0x76cbe001838429a10c1b8220b041816182c0dd511e27638dd0592512f8cc6091799d9b10c006d892,
0x756117fd9953400abab033000a1da7551cb42a3c651fb115ef2f81e699d555de8664be000581f605,
0x536c561d38581ff815995880076dca5c16000191651fb5bc457bd4d1f60576dc47495d53400079ad,
0x7420d74d2a76dca7495d590007fde88159958c006ccbe6b95bac5d0835d342a3c332a569d8ba6188,
0x4adb858d6456d5e6b9cb645c9a1d0a8f12a5bda7ab9947eddb10c78115ef5d43374a0d2618558800,
0x2f80056d5e6b97a7ee873d9a7ab8e858962001b86cd2b68c00591d5711705f40072c6a4297a00162,
0x41d017c59a68d63589d05920d74d0a8f0be552c5582a569d8b92a9867187460be0017a7ecf62f94d,
0x41d015e99a6461c8694d58db880e48a98b16664a53400755c419458575ae7355b22dd0534007b1b4,
0x740324f65073db0569e5001636e203922a62c5996424a54eab69a8715dadaaa91ab8cc3a2b158800,
0x2ae330e8ac5ac15eb29618204e7b795751e1cdadc7922eb54391d73d55304d486c57001ce22e52,
0x875918e162754651624802c577295d735d2949ac6ad6a15c0015e91b1dab6c1e5941750c9cd94857,
0x3a07810d8526058001b47161d6451f161dbb21096724a8ecf8858bd19400196488f9b816000535c5,
0x4ac91715098bc6903400195074057a5912a7ed9a645c956ddb3da3c5bdae161750ce8774a0d69eae,
0x224577fde8664ae160006e0867c204664570000d6e4f37fa002f846089ef7d62472c57161636e248,
0x858459ee1e194b17f88216058001ff7a24e670658d065001b5218b1000b12de03194000da0b20d1f,
0x16000194460889258db82446c88c65001ec8b1b93cda358c65001d67bc467b1b48b1f96751990597,
0x7bcf67ca1f8d0897159c8049c69da647e392f4b7001b93cc82000584292a7b99d195fe24a2c6e4f3,
0x5c5846f27e0980011ce1509445ecf211c007fa02249ec2c4828b1f95964e675db7291942997859d6,
0x8069120d009e988b0a98a25b0849a60b41a0fc2b0594094e73a30996b01d95c7c3a2afaceb411d5c,
0x8b1f9346162c59d66a7b3d9fb5964e4650a905db729d67bd5d7ca1f8d21e74a0d7158a0da0b73c26,
0x4648347c890fdb8219f066627729934243f0016593a2a76da67ca34a1d8a27a986203f00092209ec,
0x72a2c562911182211223a71b8212c2941b00fc007bc46115ec7ee2c7e4d185a1e0859d66a7b0da0b,
0x33d8b69e505e4496b903a61b06658897a683a17f43934450ee11c000fdd63f50a4a9ee7660b675db,
0x7bdd63f50a4a9ee41d2b7660782d9d241fb76dca112108f17a5769c0d2165ca28551d273c84a2ad3,
0x33d8b69da940e34a1e98a65996b43e0d210859ae621791265ea72683a17f43934450ee0980011822,
0x160b709a000fdb911dec6d0fd4292a7b9074add981e0b674907eddb72a3c0857a575728a154a95cf,
0x97a683a15c5a4e111c007be500f834842166c29c5e4332fc1a45670666cc97a683a15c5a4e10fc00,
0x4085a0010e474fb306852dc005fd8043934450ee160000f83484216a71790ccbf069159c1996b6cc,
0x5586e0d400144e413523134001b8e71cd371b800531501fa9d745e04b86e559c7730ff1f80016866,
0x60a7b0d4bf430bc2dd838421206c189d85a55559130dd239023fa6a6c8f74b58f9c184a047e13552,
0x5ca87a61a973dcd1d4cf6b988a6449162bc3a04d7e1db0fc4793dab0d6620d400665874544d00013,
0x3a2629a035001ec6cdb43f50a7b9077660782d9d240d97edd08f0215ea308a154a95c462da79156e,
0x112108f17aa703485a308a154a9484a29c462da7940495e6455b972a1e986c1b873ccf6b98813458,
0x7660b675b811158a46c2a71b0212500fc006e435118227bdd63f50a7b9077660782d9d240d97edd0,
0x4625073d9c569f46c034001ec8b1f96ce2a595a6a1c9e6b691b084700046089ef759d53f50a7ba23,
0x93dac6ad6c0d0007fa000d4471183f7bdca759d53f50a7b9d981e0b674448f24aa7034858b9210d4,
0x270898054e715ac5be4f6451f20c5f822100b03500034248827b22c7e5b36764e429db729d6575cd,
0x119ef665d6429ee6764a1940d00092209ec8b1f96cd9d595ff7a11942a412b997859d67bda666602,
0x6e558a46a8aa834001d6429ee67572651917ee3f24026001fc035dc098340d5fe58db86cdec80de9,
0x231aa74070aaa63a66619b2ab5e4db3e8c26093c474ec0fc000d19d669478d88f0d4005c991aae38,
0x6e4808583a8220b09c288367a0fd7256291aaea8aa826000d0465476288fa623661dae43d4e56e91,
0x69a876b43f1440034cc88e047001ec08a1a6422354c9169a876b426771cb8917234c26000260d5f5,
0x894241940008a1a88c910d45a001ee7d5b4341f946422302168683a8220b640270a20d88d539e891,
0xa1dad0545a95c6523c6e8062290d8802421a26758bc1a168007158e5be750246e0016a5c1ac71652,
0x6e558a46a8aa85a000471459d668f88591942a360ea0882db4104370a05a6416f889c51440054da6,
0x8365a0a87e000fd429d082a0d62c280aa16a625004987062a11cc0054d7269aaba1dad0d16f715a3,
0x7411062298a4e970160882c1c0f4410de749c0d8842570b57901e50948180a216204e85153a1cc00,
0x10e4bd113d089000e99401804aa1048006e5b468c8300158a969169aa8b1e8756c8f054737387e,
0x9252762e9861d8843412858f90ea0882ea1090413165295c1184089609853a15c5a0ab3807b4cc7b,
0x82c4195c8c23a930703d9d0d8840072380061d88a850d3148923800609853a15c2c1da382a423000,
0x1a56f86909088217ec7374e0d7407b73a5223a160bc1261e98a4e970160b0f4ad10657168003e43a,
0xa84c5439805e5863a212544591310201c000703d9d0d88400701c000bc1261e930f4ad0480016990,
0x1c0072dd383572741901a4af5be1a424217ec12858f90ea0882c8c01e52738249240700007a4d87,
0x3a07a9a2570886c88c0700051562a5a45a6a1dad056a8b1d5baa85a7d5aaa64077e422869905caab,
0x4a90a7660782cd07403a0fa1684158a9691a728a5e44962da6a628761d886b4154c913aa1672c858,
0xa458baa298aa98743dcaaad726704d0480058db880de9666040f1ef099b34008301ddc758fd7b9a3,
0xb225e621b844ec2160e86e4907ee680857a8a051001a76990721a4c6e42f00158550905e9fb09800,
0x6e1b340051001ef758fd429d981e0b675d00e83e85a10a728a5e426a444962ea859dcf0bc12a62a6,
0x699d881d8aa61d062110164001443c115fb87821758fd429d981d9d651d009a918a2a86e567b09cf,
0x73eadab069b09b96d10114400146c756ddb754594aac26d051001ef87845168006e1b3219ed40109,
0x1dc72ec756d60891d574e0d6e4fc425cfb0aad1a6ac16400145dc72ec756d60755d3834fc425d0,
0x5e9a78a287a6012622c8978583a0132046c002c776dd5b20fc425d882d9c0ea163e0341a5908f834,
0x429d981e0b6758b7403a1121684167a728a5e5cf210499406cb0a3f6e1a7a9812048006e4907ed07,
0x7d412001ee7e5b416400118227d5b9b09b84188014400771d67b834000517b04608a1a16434758fd,
0x14400aa2aa04834b1d5b76dd5b20fc425d881e0b671cf0ea16ab4517b05972eac1a5937eec2115b9,
0x6ae37949b00ca501a40072cc874d605dd9c4550913596859aba4c3a8225209c2b9e84d001a66b687,
0x56dce1b000219fa931a7a1c156b95b135ee7e5ce1188b7d5d044069419b0940310c8a89e84d001d5,
0x429c51b0000d04d6e5f57c4467b1b413400135ec7dc461b1b841a377544d0024c8f9a7a1c156b869,
0x1ce5274c7b00103672c87b560729918847a001d56ac6994a4e1d1ca5747300045b19fb72d916516f,
0x56c6c1e9d56ae37961b0848131edce7355d2a5c45bd918988085a762e4534486c0003a0920820000,
0x231f84e18723800729d25748c0022486991204006e0867b106119d58dc7b0024c8a9a75de87055ae,
0x5c88f001d5712378d57233c8f0006c6e63869e876b95b204227b1b4405647420d755d34298ba6188,
0x21044a70730023e4192a0f9b076c8ca72500b4319e8a9001b9241fb0857a8a23023d0640d2a33dca,
0x939ca2315d949cd23800239dc758fd429d982d9d23e4c5dda7a1c152a5d51ce37735b05765072a4e,
0x48001b1b96d17a4055e8c17d1b000755ab8d48e1b09a6d17a23800771d64282f67594a1e28055b9,
0x1cc3c118457b1fb0848e1b1dc758fd4292a0bdd982d9476dcaa1c3e886420569c0683d9cc1d02657,
0x72a210bc00755c48846c0004608a382044d001588a82f001dc758344299d0982600291048511347b,
0xbc005624c321ae7e4465208e001ee7c5cb6e6011cc000bdb9135ec6d1076695472d915bc6c4a9db,
0x11a386c612941830c4328367a94acc7387823c006e5b47b1f51188e0007b0bc73239b96d1ec7d446,
0x23c6e6e507135ec6d01200158804f86761672d0a466360ea0b6b0379606e1b8001cdac23a0172df9,
0x6e23641045716a65bd90078006e44d7b0836d15707999b201e00012ab8cc3a2b10982f69a87055ae,
0xab8cc3a2a709ab1aa2a90bc1e1cc8e8056572eab715b87e56f11990a98070001e562015959d66aab,
0x64dfb5dc45322027d4d3078005c1d5424fc629cf7628eab496ab25faa412001fe8003801c5a04aa5,
0x6aa9b5c11b94a99314a26b0c25be1a5e610018217ec1b1067898c500bc00580126416f889c44259c,
0x34d7767103455d54224669c4d001a66b41e7fd99672024203cb4c64859187d6900e8f982c8733462,
0x61e98a187c3a15c381416a18983deb7748300237919b069cc8a3d770559c949036ac73002020f1f5,
0x61c7c25a8c0bc007d5aa1cdd5419093f1b08498a671d882e505de550e83134e929e9791202db3112,
0xf045b19fb5dcc891a3675472419093f27a6a5b08498a64dcf7620bab43a85aaca486daa5303aa5f,
0x8083c34df5048002b84d582406299ca217732246755063f1b0760969665f6b08e0002f2b96013483,
0x580c8900fc8898a642885c0967625f238000bc8e699ad049ff8199c0bc005801290190672225dcc8,
0xbc0040d156ad9685a52064178488e0002f7be1e16a4f0f2026b1ab23a32419032d02f001997fd77,
0x5dd9c239a66b508a3c64461b10641852e165808733652a6c3a82e065c11b1019098d6f1705001a75,
0x420c51011898d6021ccd8197046d90140c21716f5e6109d42c01a52100007382f0e2020f1f56a8d3,
0x46cc5640c25be1a5e610084087ec1b1067898c5006c000e20234c190614b85977a6e900ea0882d9c,
0x6c00699ada668f6c5b01001b0481e048007fd996710880a064603c0614b858873369ba403a82d70,
0x5dd9c9001b06c00492467541e00103455d561d7091a35711a73204589a99a617720cb98580582024,
0x8069174e0db09d00bdf17cdaa048ae5801b0e20234d776708e455964221669c808e8120004d078c8,
0x40d157541b5dcd39211c6c0ce85a503a41b0008e65908859ce69c8041e3a34c1b001f97e9dc72d5e,
0x2b0b6506c01941a526ac1e001cb57a0174e0d7401b6717734d1c33a163a6506c106921d506c00,
0x6708e40dcd134005dd9d4291965e160ea0809e7a07a896214e6b02f949cd2023910000064178482f,
0x231cb728d21015d06c00135cb06d5e5824074d8aa20f906216940290967a06c00939db7288c57440,
0xb096ca45588059d72d0a4664e6b197859db7283a0be082315a949cd418653481b0001bb22c57e2a6,
0x8988017000581db72a46885911400056201669cb91a4e76c4d002020f1ef06c1b000ae7a0400001b,
0x2d106194007bc5c755033f19c7620b5dc3a858f817000919708dd9a6a5771cd9c1e9ce455c465a16
]

private def ch_1_1 : List Nat := [
0x141f8939cb579d3170658785a9019c5dd9d66904919ce2d24f419ab06c00b19776759a8d943919d5,
0x84a2003e2303c00806c5581995dd9d6691688988642985c18a90109169d5134001001b0e04da46c2,
0x5be759e80fb096ca46ae3a1b16b212964a10587ca6c0f001ad03d006a5b0a3c0f001ab7365253c17,
0xb303700038135cb939db728c72320d5757773d9d3e19a85a369050a4643a8220b115c5638270de38,
0x1f04d002c25b291ab8e856201675cb42919939ac65e1676c3a0be082320d948277382c8427a1e183,
0x575cf1357719062401ab73652140006764142919b4e16272ae3a03a3e42f8214ea6dac94a580b210,
0x4018a7628e060969540f00050921cb34d605dc5c1cc006a5b0a3c650019c4211817000939ca2320d,
0x6228e4658b1340072d5e805d3b4e16a40f96228e4d58b0dc0003e020f1ef0ddad196a61cddb75509,
0x3a1b184a7c8598305a90336a146cc53080f000371342a9414b8583a0a2080dc00b4c4d85a90560f9,
0x414f50dc0019dc6566156601b0001b6980f7fde86719980a064205c0f08734a480ddadb096ca46ae,
0x7365213400402326a5b0849d6a6579428fd90924b318b7660ba603e12588160e8544524512006d25,
0x858620dc4d69d240dc008c9ab7364f1c4003e1585dc6213503402321c46575a7a0dd2464437001ab,
0x56177a448731ec2101ca2320d575cf0dc7a0010a905d616873002211c5d6428fd675d982d585dc3a,
0x7bdd6428fd675d982d585de910ea1621cd2b0aa667196455a66b45052e06942d30a807000381cd9d,
0xaa5052e160e82882040000402b8cb048007fde86640f00007248827b0b15941203ddc9387a8083c,
0xf0644205c818871882188d905be1a109ec102d38583a334f98211ba6d5f9e41a01aa29482c14000,
0xa9a1a64064000126b4506e1b57fa007a4510e02166553811900f21a14000595ff7a00f7fa026999c,
0xa96ae3a03816821a9e0153aa9aac64119ec6cd007c1c8642795bc1a7169568c066c6129647c1e800,
0x23c000844589e366416f889c44023d720249e44f984170465221c0013c61a6c4f001b86d5fe80051,
0x269007555d1341718e6121c0073dd85749a001936424d888a6875c44023d720249e44f9841704652,
0x7409f00116410ba270005757073d001346356dd04fca64586d27e7223c000e8ce8220b44d1f21c8f,
0x5e0a90017f3a151158e24a176228bb564560022723ca2001db755094023d629d8a38962706156e5f,
0xa6579b30562251430cd73b578158002980e998ab00210a2979256cca3a980526315889450c335ced,
0x7158560ce88755c12c0876a1467d8c4d8a9000142ae64875c52ac00a6e8ba681498cab875c54adaa,
0xa39aa256991580018c6194a9b040ad0014e2a43e82c56042522ae882568da6697265aa315f1224c2,
0x12e1467d8c4d84b001008f50973dc85d679740726367a1b42344ca49d8ad538a91596f041c52ad2b,
0x12c005395b740724fe7a7206d9e676634aba6e8e022122568f9647c3a297a297f0fa0b22585571da,
0x46c9715800834878589f289936422212e4d8d84512c00159ab7121d299f147ca412c639484d73975,
0x15861a398a21d099002189d907121d1580076dd25d487001048d9ac116589359362a27a380e25a12,
0x12df96759a904738d84512c00770c81584b674f885a361164d64d8a89e8e038168484b001d356c63,
0x3a15c6004a225bca0cb83c120128005194a3b089002272695d46c4d26612a340e2528e21c0066577,
0xa5e892511b73dc89e41c13a1d128c2619803a151389762266f2e0b64681c00192655172240061181,
0x4103a8220b758270a20d8da7a1164d904ce47c87155c4a6e8e0706353c4d73975070005395b620a8,
0x321c58884b001fa7e1f031ddb6ad7793d9a736335d5ce1280012dfab21f87c0c75dd9d3e19a85916,
0x6ac9f0019d3e2169358aa380e05a1222400939f9904c76757721c001299964d905de4d8659d7e5f3,
0x47c1c0018aa386103a125395ba3c976a9d046e66258a20024d62a8e03a1225c168591b270968f659,
0x12c0076dd54244a0003c119ec0705a21ddc1284b666275dcc815a0d2249f28a4076d7023e16298ce,
0x631984157835c870011d4f0ec224004510ea08d76f5bc5f8870003a822610a01794856002275c0a6,
0x46d3d6ac568586d9ea7021e1098444020005e49914e589c47c3a0b3abeb3ad08722585570ac96d9f,
0x910a2835d3020001919029a2257a01320726a9f97ba99a3dce6c40e22e9ba39d0020954427972100,
0x25d1b26896954560004089c2127e4d3218a7e68e0c80e9404b0019d0d1f53400889c4b299db1295e,
0x834879344a0862302000191930864d2240012e0d21e4d1282188c4b0018aa38560381889c8700212,
0x5744d73d00070005dc8712a230864d674d00d1f5070000e01c7bea6665770208912cf88583a82028,
0x9e887000347d4d0561aaa668f6c41852e16a6e8ea403a334c52566146d793084b0001c6705c12862,
0x1706212c89934425bdc44012773d5f759759e5ce01a5212c0012d8b6755812c003e41885a50af829,
0xa6e8e12d770bcd0676480d0080008993442b4d6f859c40bd0049dcf57dd65d679738069482f00108,
0x61c4eb4e899c81e078003419d92034070006b47a5945169865022020f0407be0da981c64d9012887,
0x2382f0004021e9b0781c5dd9c2391565a160e85e822100b01e0001e88c21936886281e001934564d,
0x1fa8806056070004564d086237118d5be7902451002599601912c006711565a160e85e822100a02c,
0x672270868825c0e8481e001efa99d58dc387fa02109ec2c5650782f5dc1c12c5164d8a5762373421,
0x9d9c80256f9068874e0d251d0a653f6a856001dc1cc510004d7484b0024d16845756350bc0064d8a,
0x14646669585dda73286018a5812d5d5d5c428c56a3894a66976a988465d383652741ce4045600013,
0x5dd8b3286018a889604b1695d710a35bc73919a7a38130267607800771d68b8730002f079fa7e1db,
0x1fa7e19d76c4b561778d55d62ccd85845710b9a221b0380a84a7614c0e0001e7e9f86759476d58,
0x8d4855dc621e8cd85a580385b05013a6c0e0019d215f9918c82140016845756351f800335968587a,
0x9482d0adec94046030000500a0580c9d80a00106479ab0703c11a027b038219651581e4547e901db,
0xaae9baa691ab8e81f01c000a75d5d02a110070000f046808388d4850500085a890e817820270a27a,
0x5c801a41e00187031965dd9d051ef940347d4d0808388d646214c80ca0d0727a9c8aa6355b579ae,
0x2015e899ce0780080838079f81884b575c486cb98583a2020894828078000ca7a29d5d7121b2e616,
0x1681c0001c7e99d651585dd8ba20210783c1fa020e01c001ef94031078752fc2a8595d05dc494873,
0xa4aad1c9d074c48ab27a44aa93a98797c7c02a8c0ac0040d156ae590281c76dd57bc3c11a0290038,
0x74c830ac000f0462d2027e24e0e1936299c7721e5ddd5674c83f22d491d881e0b715cf0ea015ba91,
0x671d881e0b8b577955cf0e99d02834a21f534202a48381211261e98a307c3a2ae69d247156e911ce,
0x4652044004c42344252741ac56c7a0018729e989e9a70c54ea20611580076c2b7bdd5b20fc64d8a,
0x92c560019d7e83464d8a7d64657570320a67e5ee0ca0d715cf86c5643d1225c99a20319e87a85880,
0x740a84b0c47227615800771d61ccfd711d94925569c6504c099d87a0015d5c1cf771d643c620dc4d,
0xa008f000e8abd7facd14438c3ad0ee5d08e0011430c5255489000130267621c008367a158531e95e,
0x23d20254e263d252761b0ccbb9dd596108a6ea0922400545551fd983957e70de17ac950005d149af,
0x158327b1f874862574531ea46579a774c65a61ae621107420721e5995dab1041d9e67623ab1abc89,
0xacd1443ab43b96b4e574220960005d1495523c006115138852495762ec8a5648e0011217a16a4979,
0x5647f229761d0a79e895001dc758731e910710a37660b49049160e823d14481413ac7a000e8abd7f,
0x85dbd5b5746e99b84c990007429e7a25c00ac6af23d14480eb2554114c87965ab7b5f64944c86cbb,
0x1ea46579ae254e8abd7facd1443ab42649f74d102587a0020d6155c75ddd42e7d971bd6797427c00,
0xacd14256b427c00771d6764fd258004389f85c996f5bc6b97e931b72540085a9216d79a6e8c05588,
0x44001e83a328178220b0a20d9e896919a719698a65ae5e6cc27eb1abc8f54541388a2000e8abd7f,
0x9401133d77674d00d1f50440080838045585dd9c181fa6518ba20210c628868892895d5c09777244,
0x48921131ce9482e0025995dab0b9259e84cb321b2ed5924dba37a810b800674347e64632089001ef,
0x5be1b8b8870cdce9665a6ac3123a770b800711256806770d7e25c00835d00b81321d829d96f721c4,
0x440f15f0b87769e0b80074c74441d082828861dd7517614c00451205045e14e160b9d31d11074097,
0x5045e8599814e0c7ad8581de17697c1d00070dba5f853000e20b852175af5bd5919c6b42c53835d0,
0x5744b12c0054555614e54391d14d9883053002465c15e69c65a61ae622b1abc2e545553945d45120,
0x12c1b43982965ab13124524ee06c006041ba6e8c149af6206c44d49694ee8301b001144801b25d25,
0x60c74771d61cc9681e0b3f43a0fa16a48490ddc4491a7a61881605306ce206c00575cf748370dc00,
0xad09912c4c441393b837001dc74d5e13000919dc7587325a074903771037001dd571857520d12c00,
0x4400225585dd9c181fa7e19462c62a20211162806ce8abc3769c65a62996b9885fd79acd144389f,
0x576465d593295c44f9fa87591070000702b0443c11a027b0380de1e168712155d56193155faa218b,
0x22ca80c9037427a62a650c68802851001dc7590a0dc00919047582b001ef0f046808388c8711442f,
0x32103455776ad876580c14400576215c1917e851321d35dc4d67103134007e50a4644673a507d469,
0x11425469001ab71259949ce1819127e26030802e4874551228c620016f8764d29460001fa14593,
0xada98251121a4801c4745d16b66eb9972b81c400481413ac80001bd6967d839851d000324f15d071,
0x7152172279068855fd1443985570893c4741c4005b48a4a5493bc8900298a26862505b448850009f,
0xad869200745ad74ae59b326b897062001bd694747ae0c12c74001d3835d018903670a57d8716461d,
0x1a49335a504683237a411d0004765d84c320b5ec76a0b9043d014319dc690020d1890329494b2d12,
0x12c005b56b5d2b966cc9ae0741d00040d15935476adc4084d20321b2e40c00289a188516d1516c00,
0xa606216c0c670a5252cb44ab612d142000c000746f5a57ae0c12de17895c96d0b1a5ab3d5ed9b9d2,
0x2cc4510e571da85dbc6ddbd5f84b000380ada719699055ae5e6b356c4d1459a5dc714291973988,
0x7037031fe8083c9402a0a60d9e8250b616a243a82d7f12d79a65a750d16b24cf621777e5f534c0c,
0x934690029969d4341116189ef0f0b480a1e0e062001d5b20fc671d882d770ea162ea8a8a43e18800,
0x1221644987a61a741116271c565e3957a441303873a362d0839568802848001ef0f2020e21e168b4,
0x72279068855fd1443985570896f5a53182b001db188690ddd5b204a3f1936718a7620782e2d5dc3a,
0x7d4d30ac000e02b69c65a64156b979acd5bad04d29451669915de1d869c4714467b10a74e0d74121,
0xea0b5fc4b12c000adfe8083c33e505dc2a0a60d9e8250b616a243a82d7f12d79a65a745ac9621f9,
0x9364769c2111465a66506b9790c6b356eb412c380561a135911440c001fe8082a8367a3a6160b689,
0x9342f6ac2186a590287ca6dae0540956c4d9e4516359a645770782b000e8abaaf1201c030370ad43,
0xb8946214116c520f61d06a79361c80766b06c009421a23d4117894a20311e8560bc0040d1512943,
0x8028825112504521761d5641da587c6044e95d0e9e4680b8000f41a9e4d87213b9acd7074001141b,
0x8761a711c5119ec485c89e42f451252742f001af1755919d49694c6831850bc008a02f119ec7e01b,
0x835d00f44b3882e0bd9142a1d7142e0015514e163945d1794112c0040628715911803d000e20b991,
0xb9d346588a605b252cb8a01b554e51754106c00389411485d8761a565c4119ec076007b41b06c00,
0x6c0006d58538c86b90a6b2590287ca6c1b0004869c65a65ae0555bac44dabca51545164d9a5dccf,
0x5dc1d12188b25f57e4d30ac00aba01538786b1ce9481d000380ac1b4124676c48756c8805937162d,
0x195ae56dd00b97733cd21d5034564d1715d6adc40856f7e81e6441e000701d91c0b80050d04458cf,
0x20000dc1b8083c9402a0a60d9e8250b6cc85a890e8178202b07aae56201538780b9d006c00121a7,
0x212941830a8298367a096cc858780ea087402e0300014008039b86c212595a90440c60c1b07069,
0x858280b25204400039ae47d0717e16759f5651974580e00040a6d4b836166045f4391c615d01e00e,
0x741010380003a10045ae1029b83581439851e01d741010380041dac759f58e194109ec4583e82197,
0x60003219a0d1f97d446044007fa020f1ef03018065b103983840116b84052e0d8583a821861e01d,
0x164d90206291db21c14a35a6014000451f41dac75a38119ec0fa086182c1e070858f87e5d318e52,
0x47d07715ac8664f7382c8220a1e03a85ab7614f8ad5fa7e55518ce696166355023f8c94149ba218a,
0x2088283a859854391d661b28301b000c8669f90500060e10061ef8785a119ec014c8669f901400,
0x70007bc467b01447d07715ac8664f73878adeb55541b0b21017c54858f87e4639607c02887a6c1b,
0x96252609d34391d1e1b2ade0cad5985541e0005f858f87e463961821f00a4391da6db204e0ca1598,
0x9c81db301b001b10141b0451f41dac75a38119ec072100fa080b01e7e5948da41114050006333a16,
0x74e374104509664f18295c68234d7802793684513e816bc1c001943e216411160e8178218e0a20d,
0x860290010e4760c604d624d95a5a8111425001af6e920078000e85f8220b44c2809e0d9eacc54478,
0x544e3598256e81e481b793287698250002560a570a60035d144818135a960940036845a0e8177488,
0x598296098595c2a174d79328769825001204987f1de5a0a8004391d661ba83029001d31ca0d9eacc,
0x4609425001821f00a47429a6c1304c00599593982a000296ea850a4004106109478adeb5554e6,
0xb410a19874c12c03d902682500181040a086e79018100007f475206160d23c3295cd79328769829,
0x2a2501181c01400858f87e813965ac7c5ee7dcc818cd3410a60965086a550a47874c728367a7406d,
0xb096ca46ae330e8ac9588040e0e005849830a8250e85f05e0809c288367ab3078075d0404fd434c8,
0x846454e2788da6246870fc11000121ec290003c11a027b0386ccb18010015c5a76096b1c2500165,
0xb5fe2c42b7b02d000380a5b56660008464aad720b4006d4420a42b000383219a050110a5b566600,
0xb40056291aa2aa0b43c11825809ec81c38219b32c457801f0401cf0845a6655a1bddb094007bea6,
0x6814001f90d1f534c2e0003c11a027b038219b32c457801f0400211699989d9312909569cf74a0d,
0x834969e847044358e03f044007b0146ce2f0b8f8676160dd0445a360ea0b714418065762009a2679,
0xe0296d599800218686454e2788da6a1c1505091046163e0347d447340c0464110003a8220b09c28,
0x676380dc14000347d411001b641dd66d1ec8e04202000020056e0250b5efa98117f8b10adec01400,
0x1d62583782d07405940e844841548a28aa717962da712484a628794188160e823da2480250019a,
0xe0218681105029758960dc2582dec41d01650d90f9541ce9c69c1aa1e790540995c090023820429,
0x6a9c0fa080b01556daea1e9569eae3a181018786190e6098594405001d37420d054007bc087fa00,
0x79deaafec0034077f4056e4090f046809ec0e1b441d017c5b666a000845a8a06a645c90dd0a5be79,
0x3afc05a95bb01c006d1b6801017c4457ede3086281a9914296f7906c3f0060000100803011e6,
0x8b42e000455be36184a4a6c87060006047c8410e060150019a3205903400561b96d1077040604806,
0x41dd66d1ac70201714157e59d9063611415001cb18cce7f65860815062002c42e0480f05400779e4,
0x792277e2406701800045086366745906012419de7907e89df86702f0000f779e489df8664180011f,
0x67406001fb7f44572df99059d070000b42f061f99059d0600072c630721604e586b10429818049de,
0xda0b9043e8409e17c16a6d1f1f1b1964150003c808380180d055b96c5c284a010a983070180d037,
0x61ab7606b5452826dc1f001dc72c4c57a01835d06e5b440418000593e19d85a7b3d837412366d1ac,
0x85a010a81c905c5638215bd91055fe808f907d1f709f08bda10700017e100f81f822781c0a11e29b,
0x2320d77c786149806000119ec019fc060590722c551b420a001157a7ec060019d429196d1ac70197,
0x78d6f060388846c76cfc060007f1cb5e9fb8f0f610c33060fc76c8c835d01e18526018001d51f55a,
0x10c330b60a8348b0c023a72700681a001d01e1852602d00021089fd070007b1b441d01705ae645c9,
0x715197da3e5bd8e699a4a1d1f286780805484020001b441d016b9917256f868387f1cb5e9fb8f0f6,
0x2ca10ce5808d8e465103721078c543f08776c398208c0925202c009e1738405408c005e86a6b1c0,
0x77dcd1e08b1e6b76150e476b560555a55982120c941b202c0047d076b1c0715f68f96f69999a1e25,
0x6e5bf020117fa0058dde0601c0680b0e21a0a437094907ec0b001fc72c207ecf602dc16ba3e7555a,
0x61b184a5060c310ca0d9eacc1e1d02a1100600004429668f88591f9ec5f8403682c440600056154,
0x184a6a218a819de12a2308c00701c54182e03c200019a06c1a0001105014001b902409001fc72c26,
0xa6c8f07920a0cdf02800800920adfd06823081ee6b2596080a1f10e476963580a000c80810408000,
0x8482a9400ca99830ca0d0281c0c61a9eacc54478740a84410d72cc818dfd33a164586b04c6196010,
0x820270a20d9e81db318602000029fe249fc7f409038090000a7f09208a000600a00038051b96c5c2,
0x859ac701c53d9fb3e56f0841f6451f70aa68bda102000031b1064110219d039fd72d19429978583a,
0x9050a05c161b9ac9629b1f00e001fc72c590559a028007fa02021fc209cb0a9f9675199050a65d8e,
0x8480ca9983039fd06c5904199811de89c2129a00080b102000049068ddd50400072c59674f885837,
0x7aabfb000501eae330e8ac6b26faa8a9c0602c08ad161554e601800025ec0200a03438051b96c5c2,
0x2c00701c58b61f76c0a0001203c0900007ab8cc3a2b1ac954ad161554e6020000040200c04799e7,
0xad4fe409552e0de9a90566c090000d0e21e16a002c4097780b6d00a72c599059d0240041d048ccb5,
0x842120b20a199854080a000097f1cb1659d668f8410f69edb46b21e0aa4193c3673a541e2b760877,
0x72c821642a6751942a4165e166b1c0714215be4f645ce1e2b71deb55540a17d1f709f08bda100400,
0x7f17a004000040200c04799e77aabfb000501eae330e8ac6b2019ef119ec020097fa020f03b7f1fb,
0x803799e701c067bc467b008005586e5b441db67fa00168457ec38
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 829 73 0x18000000000000d0000000001affe00000000000dfc0000000000000000080002000000000000040000000000004400000000000000010000001000002000087c0051325e956000000000000000000000000000000008800000000008000000000008008000008080000880800846108831410000000000000000800000800000000007000000000400004440220002000000003000330440040130045087880082082002000082002080082080098000018000981819800981019800180198001980198058010840000000100090000000044044500000000000100114d180000000002220028c240000000000000002102000000200199819a70080004011800102412003417777b3b3f024104104b773773370000928004a777777743000000000044444440411101102c32c30c924b24920881ddff3f00002000218409258219648e5867820965c6eeeeeeeeeefe00000000000000000000000000020000020000000000000000000000000000000000000200000000000000000000000000028a20a28228a08800080400aa8a440707444437377767775750141055020200030003031442144433010000000300000045340514256621044093013431b300a001700404733341144553493c40434000ffffff5fd7fdfffffc400f
      ((0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 129, 0) :: (Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x7100070dc4075c3001950d43e669937145e595d036497640008c16d5b400004026364b63d905ad8f,
0x562203d3283e4d0019d84d4f50118930000f83b7081d0799c0ec003b0da3515c4d1e478c161359b,
0x169364d0023a8c1408ed6d8c63e8ca33902352ea4e5896141e4f001e48615b57158564ee93800,
0x8964c0015f93d119305c5a4af5a19e6a05f0ed9a788351364d791db570d93c04c1990d501598610d,
0x8f0005023b84d115a05c2bd9e6a05f0ed9a64de20d5db780250c64c6f601052500014c085f905c06,
0x17c3b669930d5db780250c64c6f6010524c002135a05c5a4af6a03b7884d935ba79250934008ea3c,
0xca0080421940009319d67d4f0485f6699e0d56b76de03c0250c56564e010b0218024c00168679a8,
0x5a0af6a1e20ee50001ba7924c941682bda87883b930006759f17cb1669e20d41e76de0708250b031,
0x3fc594e06a7ed281dc1c0013601c597e5fb1a47744c9400059169c883094164000942c0860094400,
0x3c1c20c81c03d3283c59002284fe128561e015ae071b74d8072505908dff70579070002cc2b071b3,
0x2c59a595930d47d655e10701c0000f4ca0f1a80078e506759f53c5f2c59a679e20d47d6556b07861,
0x1a14363d8f1408ed11934485824c05459210160306a8a13f0719e53d4c8640c0016b5a19f3c05f,
0x1b789cb2854004d8076d9fb519280015b5796135c940011b0fcf68ad85164006f6010cdb10c41c,
0x8f23051c605016d509c284e1f0c9604fcf84c81c945db250598553601d280f43388dc1169797fc59,
0x5459e5ada43c1686759f595930f81e165118e9408ee138f55f0300017cb11859a7847d1f15c7223d,
0x6e9bd03c59001342812864d653c0445e1e46ec0f6f4a34a00007a5170a010c92800243910590000c,
0x64df905e1d00071885363a4dc279280013203dba371361c4002a1521547188a45165ed4a0e94d8a3,
0x4ca228841316400398e3284a1001284d21d4c80f399db7804d9443a78a1d002228741576c2594421,
0x28550072016689f074dc709366e8980c0577c9f20022288413874005259a670351f059875bd070a1,
0x5149f110dc78c9011dff11c0028ca037227001f22a15228ceb371bb27e010d1b17cd8488400398e3,
0x3c0a811c000540f88a4400044570ec240006f61d4ca210d83e66d9380565364d3132273d4e638cec,
0x570063ae085d55d3c0bf0010842e4945909430bf164008f8bb905189185911d284d2447904457090,
0x7ca010f99327cdc4d93a6ddae0e0a1000a8156224c8bf6f62189c36804bf00128911ba4d1e44d807,
0x4d80777c2c5702619d9b34ceb31d5027cf06ec4e601d33984c4c9e28745b7f447001bd8753238ca1,
0x16b6916857d9d67e1353d408ea3c91da643e4851d9070c5911d0e440bf28528911ba4d1386cde4,
0x13250420008c1405b63193a322fc008e9192840070d477341d7385b8e91945c5c27c00501598605b,
0x2f1284d1e42fe3a8f0a18f9089014770c3b2405f2c59c7884c4240045d0e51d386cddf0986766ceb,
0x285108fa4051dc30ed931610b1c4e988a1d2d96c84090045e442c004d1e4240b617d9c3ad0d42c00,
0x6e8e54d9090463a8f10b4423e2ee4004400500bf4d071370e988a1d850114be104456c044008ea3c,
0x790bf8ea3c5723e364142f0a127d694200601dbe7fd7905000441119005c940141319b0500053244,
0x4fce53d4a3280ff804a5130008f0a18fa4051dc30ed93160d871250280168044c001ba4d8e137134,
0x284b52b593140005013f8644d0004c370df3e8a32999b38e011348d141e370c90130004d04c50219,
0x28ca03fe012944c0023a2850e4e1b06cd3a090e180569281be399801c400370d437d3628db73d44d,
0x745041d0358d2e4f86a6588856de3140005c13c33a053d0458d5d5140002f057130501c44d394f5,
0x2959b0719a17d1193d636f86a5ec50001366de162cc824447100110140a53cd364c616140000719a,
0x30008c1405b6311361985e328cce5584505c48238ce11c450000c7328db83ca5208003d4501c4f3,
0x4e83181c71001341423a8f1104463e901472edc30ed931600c398e371088940500005f2d99c030d8,
0x23a4c54085882000712cd1128531502161c4003d4e31363a285105a5c08397b6199b0d1ae6c423,
0x45bd87532050155884c140dc37d366dc715c5c083986209104457b66cb30d1ae6c4234e83181c14,
0x5908800195661811c4006157a66d980d85900235751d5074500004d864f54bc4c00247920590c400,
0x41490001961c4350f99a64c1d591d56657a2340014cfd20530149056ad5365850164710d83e64dcc,
0x73d7f6cd7e39c9f6794f1314c3d52f87a1f205053d0c1368d63249f000475a23484d5e27c0050553,
0x2f00056d33790bb001854557f5f9b3284006b1961c4350d83e6699b64c1d2356451d996157a8d515,
0x6e9054a8136f4545312c6796b5a19d8b9505b1b93e800619144e1806ccc90013f4bcf5304008c91e,
0x7394743000655db1b9141d5863690b0022d70413424000fa5176d08000f5398e3370c96fe2d5b815,
0x8b5db05517001a253d9e6996b45800594373b10c609f74513743c00655db0dc217dd0d0001905dc3,
0x27000461666fd322b2288493f464004462414518000318ea30305405b61e86d310dd0c3e9f743c29,
0x270e3145105e04870c9c001328a13f86c37430ac7dd114dc2915c51439ed3ad78535bd70c9c51dc9,
0x53517001824f1b67cd66279114f000535105e14670df751c2d7253c00037430297dd190001546582,
0x5a165674ec53d178f63c8ed4084c9c6e9db4d91986e234fc383d5328a0136f4214f1181d566705b6,
0x535bb58c006f44d8755f8a01504dba570008493c6f61d57e254293f4f0005322557c114f0005ac47,
0x55ba5a5092200057e328ce448605b6e95822088001b9649695c4002408827dc14ed5a41c880009e,
0x8f6288ec156e93604d63705115a4110015f04411000318ea30305405b63187a1f4c5635c4888b520,
0x58e29304001344c3d44c0015f050140023a0c50a57c14220005015c130314c84c0014c221320450a,
0x6417801fe70c2666d473045a2794d3a5347803a611e27cc0916dc83fc990e800441111685a00011,
0x7a582428009121816d5841d3b6b189628d230400051328f53c8a23b0dc156e9db4210d4d81309421,
0x8a9c50e1c40001503e286880042193428355f91d5c49a3fd81000751e9c55f800475b62657100195,
0x24cff734004511d4dc977106c5a56c361c4001b26d8c9014da2d86c7a5fe0bc6c001662b1b65c405,
0x1d5950d4805f8eb1d4007118673475654352017e3adc4000da344b6611ad3ad385a5b46d51a7a066,
0x70d78909e30d40570a042448f3fc910019a7f81d0bdc278c0051c5c909d40006624cff20000618da,
0x1662b0682450b1b8350bde5715fe4e022840236b8990e22a244003ace94e1b06cde50948090dd4,
0x1c450d4d1d5144753725c7266c91368d6600c96cd69800e9088ae42e100d4236b9c5264388a891,
0x6b5134e1b46d49342c00451b64e1b06cc9924d13244004809158d0b6eceb50c11044002d96c4250b,
0x3556a29d297493b1ec004791b5a87b3a87b00167578bc78c002044075dc4000b61d475000912e584,
0x8181308e287f9e31ee2a09dda035f25915b2f20e000d73556a29d297493b7c8000a1da0347b56cd7,
0x2128a8381ec7b00017435ff0bd797de060842704dde8a00d56df203400609950bc438600970d78,
0x3a91e000b9611ad6c5134e0056d1b51959b1d5ec02e0e368838600978dc31ec0d4791b5a8403a9f2,
0x8a8377f8237f6065e40b001131ec6566c0b4780d70d470264016e06720230bdfe034004791b5a840,
0x6b5b06cc056681d02c6c1b8687940b001ec02c0d78e1816d583f5307100b000971c86f66dc502c38,
0x1a0004c1c4044005a56c3ac0d0023f689ba42193045545bdb2648c942cdb31ceb279f2451b64dd38,
0x6c9ec3246f001542409f1b8003ace93f8c61b00020c75451371b8685509027c68001b21b1381a1e5,
0x3255a3a47b001431b86e001b27b0c91d4001588673056000ea3f4e714c874cc6c2795a20dc11a06e,
0x64d581bd30204f41404f124457fc46348f95915b1586e1ec0d649b21a0eb7bcc131c0b001b97b075,
0x7dd45158006c5b661050001652b0f034cc71180053d4c674e55a00b57e328ce448521816dba420bf,
0x945957c5821a0002b9bb3ace9119930f908688d03fc566c5f361056000051059a47513074781a5c8,
0xf5b71a4c2721ea51d4570c077e092795f14e068000ff1051d44d846b5386d1b524cd95949264c3e,
0x41d2a5850864d653c10c4282f7dd37085e81a000140056681d1a0c73a0d31050b5959344ce50fa51,
0x1654306e0bc376546e001f74dc2109d14469841a5fa689797792656d90409821b8003ac685bd6e,
0x10011609c7389981dd14511f74dc6f0016f5b92a4b15e1b9930f908584ea35d30205a33887152c6e,
0x2414549a4015800205842e1ad46d381dd1a7dc69240004511d4dc777dc810015e584943a9ea4c081,
0x6c1b31fc2c395db1dc566f423091fe07023000da405821fd1d1b800158682786e140056681d1bd2a,
0x51d45709f70c8787a8562510878201040560012a240560007f1b5c879c6066c12090004511d4dd38,
0x2e11f1d87e174e4108001b94308d84109826b5b1669380751a090e51a456901c8498412a0ff08c00,
0x70a37248320c0fd8056a1a11f3353b621ab0c000610b96b513721381a5456d5f70b1db1be3446e35,
0x1bd7d8d0da0c07f1045647d1c5a8403f4300013b339ab401886151215800045137206d51e358d8d9,
0x4be1e87e1b4c4235516f140056681d0c0e51fd131b4246cd3808c0034042451386b5b06cc2c76de5,
0x3a01d249c879947515c380807231ff108004e1b06cd3a0ac2c38450871e531ce834c41249130c000,
0x2305f7fdea01c56001545bc30451b5611822e5b144c3d6dc6d870e5365314fc693860a87cc70159a,
0x799c078000159a0441d091c8394d951d451a5c315a025b92a4115e224ea7e161249db7c02c15800,
0x51e40498560011446824611826c4e50f5b74fe1c88e1f4c469158411dcff7dca851640498240001d,
0xc000091386b5b06cd844e82b0b11d871db7957d158417cc502d96e7a92a25024000e83fc962a1c2,
0x90006198234442000c908d0150c24090001fdc851c6066dc20c841000245bc301091488d846c43d,
0x87e1b4c4245516f6c8c908c303982300024370e9109142053751640498a827901600ab6ce0080422,
0x44941a4f23f4c55a91f174004c61c0e1ae6c53a611140c0000f8410900064c3e6541e104e54fe1e,
0x8de3846e391a0005516f31d0b140e13ac384be1c88e1f0dd0c464ae015f776d3709d14608b979913,
0x584523a86d0012f87e1b50c37431197dddb4dc274511a60984798f07e8942a1798d12a49a358d8b8,
0x24d4790e40908560011446982611b13c0386dca888c37431197e9f776d791a5a26f6055b92a4b15e,
0x4b83f4f95b7199412c4b00037431197dde509c6e001950c05d45c681b5386b5b06cd8447497159c2,
0x804a00412c7707356cee1bc0074522128458a06f001ff7ed790be0490a015b9470412a40de27715e,
0x6111d25c791ba1b88d3f0e01b0a8283cde524e4312c6f9024112c008116e4a9035792e1bc3f7f821,
0x1d2230dd0c465f77e8271a5793cd2623e085b92a4092c5795b779a2585bd3a85212c004e1ad6c1b3,
0x1d1794986f8d12a8d6362e2378e11b8e4270015e56cd5408ce1bc003984b4511a609846c4f00e1b7,
0x44c111a4f23f56a315293edf6538270004b4be1f86c374306e43df74e14309d1446982610f0799fa,
0xd99a66c27715d025c240003009d545bcc742c50384eb0e12f8722387c374306e2b9f74e1142e474,
0x5a98e6657a6218545424001034a92e4f95e09d6a229a76657f6151512c003b9ac1c4270002415835,
0x741e6699c0d5950c05d45c681b5386c1b31ba1b88d3f0e02a0a1e50981c085f912d6e4ec5054c27,
0x364d30904b65435715d025c2300042450283712f4de1b0dd0c7dc4b001314e9ae870380a00032424,
0x174004be1e87e194c40b02c005bd5a41c56001950d5c574097090005ac475a19d67e3f84d4f08d65,
0x4757190c7250d527520f87dc3531034b89d695ca5dc680003e0ec1e0699b51c727201a001bd83c34,
0x469841f57e6c59a7bc5f50d5287c5d4fd034b93e275a5665255e99b80c65174004e1ad6c1b361093,
0x804a0134005304d128001f57e669cd3b45f50d5287d254fc4a40e284b845696095e8450015b1a114,
0x4761f2652e831d20bd950b445002448605b560d741d672d92d1a000481a2245cd60465001bd2960f,
0x4c4dc114c9114008821e5612e4f9961a000384f31346857de3481a24a8d7354b6421932746511543,
0x41d2e4f9aa66471165850d49a669210754773c45002448606d0015856507069932d9644b46900068,
0x57d6464e1806962174001146988131370e13ccc91346d57de38fd206892a2d90864c65591431761f,
0x2d9331b0ef1010a0d41175e1721469000f540c45174684c40d4b56a59cd7114001a6204c40d4812d,
0x20d413bd96311353f469000dc38450324c736d0b1349957e32911ba1b5082fc5321d581ee1a35cd2,
0x6017d6b935149dd0d1cc2186e000e638cca1b0001a5318821a1a158564f435cee59de32f08204e17,
0x3f4c74d4523f1aa78e171bc715053e3d06f000350d99a66dcc17d7a4946f00186324cc450d43f53a,
0x828745213ce73dca15e86f000b62cdb704c6e37c6f13453689ef31024609144e9386c06e000e8,
0x681991c5850d5d175c971b800330a566e0f1c8829106f149e46b0e74cc6f0015f78da26e8ea14872,
0x3f8351001175e1721411001318821e86958564a306993590bc56c6e4a46f3f452288823d1e34f92e,
0x5516f1b0691b8dc38450324c736c4d2650b57e321b6446e95b561594205321cf9868757b8bb2d90a,
0x338833d0684f98959199164d4360a131cf911400370e1324c736c4d42d5f1b5596b0f96284000045,
0x101318821e86959069ac64c451a5e335cea590cb3d13e664716143575dd125c400008285c131a400,
0x1140057de3480d73a8b62cdb76256432cd42f0f4628b11493e7d4711643666dca23547114005506c,
0x5fd7c77459001318821e86959069ac64c452086950cce3d0684f98959199164bc62ca156dee39c86,
0x1a00014c13482172d943194530015f78d20689ba35cea68cb642193590652f15356d991658521915,
0x1664416dba421936b18a34989590bc56c531a1435495385c710d59a5280a81840001ee7bc872d920,
0x80c091240061d7a6720606c53000861151561c49818490017f5f1dd11400100f5114dc384f33244d,
0x14c990e11d7d07d6694a8188e7292151c2d001b18318414c0056c49381f427453455ca6217f1145c,
0x134b62c50864c6554953665850b4a566d7a45588451841e9b17189951d210b40012597354a77482d,
0x2c4a394115b93b1016a560bc6aa20585ba4c618370e157de33258a3982d550c742cdb044003cd20,
0xdd931fc49000505c499611ad44d386d5b424c400015731cdb3790b0b4006851650023679a853d9d,
0x5e46023d937fd654302d002064988f16400421db64d19594530005e52926134006c453610396551d,
0xd99a66c5e23449001521352c6689d0d4d76b071100000b4f33e0b288c40548491359a6703316640,
0x350d83e6699b7305e5e92416400274a76f4d51495b7d9e42d8107be01428361480035dac1c435,
0x88c495a9616385254840135bd668331f1b1475840b4001492c2a0a0165957a4536f5846c6010d052,
0x3243064cf81fc30000350f07c655b14744261040000dc384c93982d5bd6e3cd2a40cb26dd5e4f92e,
0x398a841cf030c30000df12d867151d82c96124005b85610800655c80c0424513a0a1ae64c3d0c000,
0xc63a8c23b4c56d5023f8821e871584bd3f2c840668e83f41d17a40498300f80464d653b842124c9,
0x30520023a8c23b501428f63f87e134fc2d0b4002cca34444b001a76e1a953849001ac7557710000,
0x418a4614b472d2711408001875d9d5158005744e81dc91f16564dc80785300110444b63ac4870d78,
0x19d0e5e1c351c5379010022017f0ab04834099ae5188b6d5dd801c8738200a56564e231fcb215904,
0x15153da1114005ed78368340012f0b42d001c3709780c99b3697b04800144a815c9e6f4d676c25,
0x741200056441112d85f668eb3a4351f595581341495631daf7cce834cbe2551316c00144a83ac56,
0x120e13acd62b8625b1825e21b88dc87393f595931fc3d6b8e50a82b1f207801371800070c120d19c,
0x19400165d959059001c3739471800044111180350d83e6699b64c1d0d16570dce51c340019504947,
0xe228881c5640b225c651a06e56c401251b16473088003b9d9758731b8004b9303c8680016a590ee,
0x24000d4360f874669938041d594107915d139d31817801d0e811375f467794227f83986e234fc04,
0x212e3c8f64d5398ad1261408000086b1a95d8a941808000607241d6699c1382e6b81c02420099dd,
0x76d820946743978049470256564c1e1042c722000a61b88d3f0f5ae8a07c14cb281de45cc10804ab,
0x8ed6d8c5408f4235082d87c08000318f63c8c16d5021316c34144e13acd64c857279ba6f41308995,
0xe83fcc70700015ddb19d0e120e14c89e57011000318ec11024001159e5ac47691a65a0088ea30,
0x5e4060015c4f1a205d0d05c00044eb3a448439386b5b06cd846001c24d13255f3549553983a13011,
0x5c061a81604400045c305d32370e14d160019a215dbd070a5804a01b0f501c006e9e401c067fe08,
0x279287203a3ac1c254c07cc160000744111034114c95c4f1a24345a01c00370e14d0af121e270c84,
0x197541d705d0bc35d64064000cc05868050006c3d417001325713c8a0179110d70c5a065471554d,
0x17d9c70e4d01c002a055548a00721788819689bd804a506400861e0561847cc950159a075c851dc3,
0x159a44c1d18178439386c1b324c05001104445c17d9c70e4d0580001c16370e14d017065104445c,
0x34cc7148f32a1523c050608996bd134e1b06cc9301400058a8155526ec1c85c0734cc73c1827cc99,
0x2a819441111203b64c1104400548a014201265a244ddb19819000db3ccc701c0006993015606f807,
0xd43666819155522822814201265a244c0670d471210e4e0bd6b52361006001104445f0640065405,
0x564114397b0657541d705d0bc35d6404400141b56d09924d13064004e06477dfe08411001606f811,
0x1800370e105d3401c06058a8548a06ec11654052a9598046d014000d4360f99b64e011b5a20bd58,
0x4e1806cc06000502651304538438195ec16001b06cddf20011001950e8070017532850064992f513,
0x1554d279633ac0636c1c31c070d49a669130281118d387f50e5e4060000601c3666c16574da5ed0e,
0x4c95c4f228689ba04d0864c063a49e2b911014004d1e4019104445a0350d7043566979029ff01800,
0x1800688062d9bc8b954018006e52055006000148f63b015366ddba055a26f62812d3205c0500005,
0xc4098ec0b05c066f96f0356e4b45d5a96735c05001318821a5615928c427000657c699114320dbc,
0x649b96f16c018006f96f5ba2e8b1034a8a88bd2c13c060019d5a19e545a8222305b6315004a39405,
0x562d50a1f4bce18b15003e2f028000195250e1f4be2f8b00f01800649b96ed6c01c000192f87d43,
0x6029ba02d2f87d428b4136f5634256e4a92c4145401800385be8b1505ba2f40d2a4b04f02c00,
0x3942401c004a92c40c4f01c0002007550064fe1f509438b4fa055ba04dbd58d095b92a4b10515006,
0x3b8601013b4b91f3c533028006fcb36e55454a2c8bc0f421938b96501d3b54c270d4436691413428,
0x2c00a399864513a6b83d0f1938342865404010002ccc837deb619144e9ae0f43c64d9a5941d17865,
0x398514417b1219b04836018008ea308ed6d8c5408f4064c62087a1c5613f4bc4201c090c0b2550db,
0x4e9ed9459359519018000f43864c0a000350f82f6699306d65430d9091fb0e009001a285407000e3,
0x1050101c00019182cdbf38d6001800018b312dbd4440f2a152144d801d3f87e1b5080965582029ae,
0x900a0dc9c7ec356681b034008a21502c004fe1f86d42340070f993594ad3b0070019545d93078b5,
0x15c513600d64c3e0783d655ae105824e82a0acd943a0030829405ed5ed9b535bd2980700165430d9,
0x4c80b4fe1f86d4201cb312dbd4451827809535951440a6b8d84e9827b65164d65464060000744518,
0x1859b0c80a001bf38d6002400158b6440e93adbb4d0b11215670c0c1604478407001366ddba05406,
0x2a28055ba04dbd58d0864dc159572598ec028004fe1b2b8d03a4eb119931443e0791010448405c2,
0x30f20362b46d8560cdd02c00579352e8cf73c0d000c54f43f7600c0012c4ad042883f1c0e202c00,
0x7ddfb4dc3881dc51ad1325dd30381f7680b00195708386b9b10c898259fb0aa01721497e42176c0b,
0x378612c0da111e14d0108440300165160d3368f02c0842b8622dde288c102c81802c350d89b8042f,
0x5b54084c060211801c094c80a50a1f8993f5805185592441c155946521c302d930f81e708410c99b,
0x92d8f00da1691515ad9e004000040200d8c6359192a4b63d16014456796b11d6867c040c63d8f230,
0x40263591
]

private def chunks_2 : List Nat := List.flatten [ch_2_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 422 65 0xc00000000000068000000000c7ff00000000002df60000000000000104100004800000000000040000800000004400080000000000000400080000000000043e0008912f403000000000000000000000000000000044400400004440000040000404004000004040040040004421084418608000400000000000000000000000000008800220000000002200000220200000202220000220020098022813c400000000000000410010010400400000000000000804004008004080800400400048c004002c000400000000088848000000002022a8000000000808800a68c0104004102120134e220000000000000001081000000000040404518040002011c00080410400412aaa8aaa28045104145bbbbbbb80010400400533bb33b9180000400412a22aa2828888008045165805964104004402e8cdd81111001124b0800890002c924008b088000577557665574000000000000000000000000100000000000000000000000000000000000000000000000000040000000000000040000000001101144141145004504004145222b0322223abaa222a0301030101100100000101030a202902018a00000020280000021b0a13a292009002131001231200100233821322129a10a0388a18a202180085efffd8febfcfffdd62207
      ((0, Nat.shiftLeft 1 129) :: (Nat.shiftLeft 1 128, 0) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x70c00005bc70a8000dbd739d06c184749be0000170a8000dc3711846f400005bca00036f5be6c003,
0xa634768966c92273400005c2a00036f5be73da1749d4611c4000016f28000dbd6f9cd5edd274db0,
0x3fd787e19b7695d59e483ec3f101c625a466543a8d2350541b85a5b01dcd001a69bddd781e30d569,
0x73c004191b36cdb0003f101c69181c0ea348d41501e1673800425013d1cd515ad775e10dca529944,
0x25a3519d507707a73c006586771a5806c67001b268122740007058860d22758966586771a359601b,
0xae1274c00705885dd227e1cf5154e699e078c750a5f076c3804c2b849cf001ad78437299ce46dcf,
0x1cf74dad78437298ff5e0db7e15d73a4873c00515a69bde078d690a5f07a9884894e1d6620e013,
0x4894e1d4a198a5f0e02b06612750006b5e10dca63fd7836df8576480fc4075dc66581c96e3506dd3,
0xfc6700145539a678c7576dd60e02b659d7848790665f1e40074d4569a6f775e078d690a5067a988,
0x81079000fc679cd741cf751c162177489f81e5ad784a646c968d4677595060c7a770670019619dd7,
0x130428e273c00679ad78631101c60edc80e5cd001da6c99b4c1f830150655c610820721d56a436,
0x960007695d751459bd6977837296485384071988655e876c002a1c86a8ec6b5e10de480e840719d4,
0x5ce6c9b66e19d6f9518c5c109404f473ddb6c9a03ee585114e695dd2a1c8289aa3b067000a56b1e1,
0x54079000a8751c8575a91e5cb812470d97d83479002709de729e6739e9394f13a4f54a355db00268,
0x97dad299e11e4005154e9bda66a5c868a1c109c61c5955425f0016f1e54e6a5c81084171a51654c0,
0x595de7803769a483f03f101c65d6510e9c88b03b1e4004c10a3d4d8a04006c99b7e1784c0793f0ff,
0x6325456d6e705c968282109c872da919c00719cc65682001093d0797695d56e535c281751459bd69,
0x6b47a784a646d5d759dc60e83001b2681d05415b5b9c77319b109c87e1a9081d75387a1e40019c79,
0x72042a10005154e9bca577969a0c00632549556f3f0797a1885b9775412226283538a42a5f526000,
0x3fdad784a6a1800300f56a8bd721c610a85000fe405837595d955704656fa0c7a752513d4bd719aa,
0xa194553a6fa1d658b22f27dc8274f160e834ac9b77a2e0dc649789b001d676183a1c001ea51a14fc,
0x781e37e042870350a5782663442a2d191e75d00e8825f001a56b1dd274007a188542845b97495170,
0x6389826db26815097e835bc7919c00952865c2830014553a6f274fb3ad2866da297da97219e699dd,
0x1f8670ec6b5e1295fa0d9d97f0b92600092250101c60e1c80e879001db99e685ce6c9b66e19d98,
0x26cec6a9c80e0a829dd9429440d8be79e02201a28465f001ad7843729879428052a24620c8985c9b,
0x63898576843edaf51169778371e498002585116959de0a100097df82619c6819b44c9800178081c6,
0x7e1a60dda7920407181c8d5758f53952d3e33d39001665a16d45d390027a4e53c4e93d528d535400,
0x3eda04f178428682a1fb528007e836765fc0e18372d3c0015da11d43ed304a5af5e19e6b5dd78544,
0x9a2709dd429e47a75c9835539a18ec6b5e129544528980019c6a9c87e0a85e130a1800775e1694a6,
0x428ffa15d42a00572e515ba88001b262ce24f1cb5e0a84294a00098529b7288ec2600099e699a400,
0x260000dca6a21f05e1f866dfa0d9d97f0385f5cb528002614aa18ec6b5e129a885e1f84f19b26000,
0x62d4a001093d1da261af6a5c8108382a1c6a09958258362e0e26000510984054a784a23b0fc35a86,
0x948be219e7a20007e19b7e8360f9d97f2092ee88001af528f6825a9720425280029dc86a9a971d13,
0x164620e1e60e896819b3ae5f001fa7f036a24003c5a2a2178081c626cec3f1aa2f5c8844a81fd0a,
0x26cec6a9c82a10a2f88679e5f000986618e97de8a1c980014a5128897df8670ec6b5dd785a50dc79,
0x71a3106e8a001c885c19225d981c360d1f58c41da28006bca7721aa6a4ec44ceb6e68800178081c6,
0x4fe1b060107c0b47dd050946b8be5f001f8670ec679ad784377c0790155d918fe20d5b9468a1083b,
0x5e02097dc626cec3f19c6a8bd72175948382a1d91fd6042a112f9e7135648d4fa4001e23d628653e,
0x7e19c3b19e6b5e10de48101c66541c0e9c88d40606e4673a5120d5b4065b29539a121e62c980028a,
0x375320014459d6d3b95466dce000741d8f73f4ac52c0052d3e33d390009897d8e424f4575d4a0578,
0x97d44739675b47652d064a8fd574ae752074c8006bca56a50644cdd97c000e0a881d4b738a541932,
0xe1ce81d4b4c8000155d9515b3e10459daf512840013263a88955440155d59e543e15b4c8004c9c8,
0x7528473800670ec6b5dd785a60dca67c1395a2769d53f4ca847525594e486395b101c64103a721af,
0x28886201643f2115d68568e524e5609d96d3e91c9d56878d654fc6c8bd051ae84000ec3d5ad775e1,
0x739ad784a87228897dce002843b0f56b49b775d46396757506a10006a9c82a10a298be779e179d69,
0x79d4421a4697045738004c9f85e02071a84511af739aa720a8428a6784a26b1283adb74c8003b0f5,
0x5765b956487358e5d5d35b4002965e101c60e9c80e0a798a840019c6a9c87e0422a1c65e10aa10be,
0x5d41b3fdf85e132001d494e483d55b101c65e2647e1cd06dd3001835ca5456e84511675b5173e160,
0x60d6d001327a1ce3b19e6b5dd785a60dca64e5685b5d30155d9515b412643e1675107597840735c6,
0x3d54b5e1f866d5434e0e62a1e20e460187e9554b0014a2947341a5f721b90e0a88394a001e8771d6,
0x3dcac26c0085c19764367d4240421973400418ee52dcb60d8b5ca4620e17064898394b000382a207,
0x6b5dd785a60ddf04e6765a2754fd4a511a552d8e9549b0157830a4620c5b734420e0a886607178fd,
0x68e524e5605a0fa5280026d9c6a9c87e0422a1c65e10a2f9e72188091a1111572511ca6889b000ec,
0x8645e3f4f72b14b0019c6a9c87e0422a1c65e209429af298be785e7510a221880591a778cfc84685,
0x9197f20de285d94260001003a7183a00083735ce000420e0a881cf53094b91806016557280020c5b,
0x26c001e9d72618c659325b49b528ec6b5dd785a60ddf04e6765a2754fdca7203a79e48590053e908,
0x4e6769d53f16d325a1e38b46c59905528003e908598ae8b1f70d13200178309f8738358d00803a1a,
0x4fc5b4c96878e2d1b16641532000370e9f079e4859005918832189b3d4ff1a0895d61b84a351c408,
0x5a968598fa728008d09b79c22071c626c001a0897a61b8496405c8626df01c6343fd39021759da75,
0x74de75900803a1a2096295cfa581d400022071c674c0020d323d57826df826c000a42878e3769939,
0x3fcc020652a10005904d3e8ff580c094a5f001d379d640200e1361a3fd62300fa94960878005e1f8,
0x78435729f08d09b750f51a21ea100e1365f3fd623021a94811205f78482a0982b8dc9b001e77a464,
0x8d1640d5dd699399d9689d4fa4223a4fd60650ae7665785c14a1400779e1728358d14a001d7529de,
0x310007209b328c43d5787e28520dce0d68b74de7038088689b0014a8d037a2c007514a0dc3a7c1e7,
0x864c452a8b0ddf00d5dd699399d9689d53f16d4b17a07414f7225e95fe1b591e2640c4001d3039e7,
0x5908605df03fd758d4087dc348b02552d399d9669d5004fcb416d0573800698718714b00178309f8,
0x878f500037014791e40087a847dc4d97c0e3fd62868c0049f0948118780020cc43d6031a0897a61b,
0x3fe482f9ce002841365f038ff58a1a3007f949ce0009b10838105d975c3673a4601879529d43d468,
0x51e72f84071814001642023a3e908651602b9d986e5705014000ca75e46081c673a35529750dc05,
0x764b47dcf72b21e00086191e7750007390a05064135e77380052a8b0ddf00d5dd699399d9689d53f,
0x401052d132001435353f348d2001c885d320d532001d97dcac3ccf72d0ac000fa420da5352d16cae,
0x225d77a56405df04c8ec3f24167035055f885d780e1d9878ac2bd002b000678f520d3267038764ac,
0x79cc675d323b19c2f9c67e0202b000678f5528be718404c8002b10a41d78678f57e19c2b00032868,
0x30003e9005888f86a1b4f81a178105a1057de131ac258bc6b000c62f9d7718203180016cac219d4,
0x302521fd60205e986d64588fa1ac00319e75904d2023503257580fa1adf0588188680c0000c02a1a,
0x19e6a9a6689c27750a729e4d59d098348ac1ad9e3d59c7e17873867000ec3f19c5d5f85e00c428ca,
0x200fa86d624c80067a365d5025e1f908c1d94960025e9590fa401623721b4788026000749845edd1,
0x9003590000409d4718bd2f9e794964580fa8e8001083e815d400175409787e42307652580097a564,
0x23a315c62f9e7590803e908582522f6405fcae765e20d9947d0398b02c0ba158e8007c0372dde1,
0x1328d8be79d6497d623e90858257029f908c6875e528e8c150cc8000c82f9c62f8002208086a5f,
0x3ea57580c8002849487f2061ba14001041f8645d0608a906170d684001e92288195a520281f8663a,
0xe0af0001817a41414b18e8003e90849cda49c0067098321073e468300cb5d5f98da3a592855880a,
0x2be3a2bc00604bc766850023a906190ddde7842978c3c5a1f54f838764912d1058e8000d4af76617,
0xd84108df5478003e8dc370004011e370dc000ef3e468300cb5d63649d62a11d79496020500a14d2,
0x7e41c5283f0e9c8918061e68c0005d210d295c5e581053f4dc2c56479de9a2c09071f98e800755d7,
0x19e30a365d68c8645d2123a34a57221e717960191053f68b2c63a0016220a57580fa591e77a409,
0x6d9145519ba40003028f0f1f50183b1e632a3c007863f0e9c80ee8f0001b01e52a38000f43f7868d,
0x4110627e93001e897172970006619642692002915b598659daa4400a40456be093d995a4400511a7,
0x7d4061e5de786321c1399d9685a9e39d5000a46c8e58294105651901d1eba455da4a5ca40456bdac,
0x7ea91002915769297290115af6b1044189fa400079de91908a8661aa3646a3a8f948819001376436,
0x7d4380187994232a41eb965949398ca4598654f4a4400972915c8458814469e91001013c55b10d9b,
0x5a2270028fa44762d0e1765210e0ba7218589c3a2e80041474614914fa395a1dd781e3641920f029,
0x89d051d185245ee4fa395a1dd781e36403c0a5f592290016322e8002d0e1765210e0917d53e0f1dd,
0xf41f775e18d9680dd754fa3433cb1484ba00246a3a362e8c094a91204b4764387d6170f0ba000ba,
0x3b0e5c80e4000f41fa35dd785e75a0371353e8d0cf11cb1446270029359088135008661a30cba,
0x6a10d8504789c00588ba582572121986a27a3a528d8c00e63f8b03c599f54f83876447244583ccba,
0x79c3f778705a939a3c0089cfd3e8e4591e9460c0206528e400582579488406c398b1660b13e4e4cf,
0x228605a82d3c13e4e4476a214a40002ea39105f50d9d9a3cfa42060848321c42b4e637598ba00164,
0x2e8f95d4c08da84948817a5642bcba0004107df50d9d9a4162866847a48aa100049d6479de90fdde,
0x5d4c05be369489167d6040df296597a40009aa699a2709ca74320f25e11e315c68e8ef1a2857e4d2,
0x742d1df8959089400670f2315c6a465c66195658f4a4c00695b566d0ca44004850540ce148400,
0x5f00050c6942d9230df38641864800485002457c8d81d9480986c117da2550c6965deb77de56c57c,
0x581007ca6565d7c000f940a405e0c57e4683bcbe68de75917c582579481d8d99f6497f7adee71599,
0x19625001073bcbe6c40068c253bdf71a199001625a13e5f175a42368c1073bc9167c6e2f9e794964,
0x66195658f4a40005d56f8c06e94a47580fd3e96479de904d996c4687dc1185211178340e9434fe32,
0x3e50290178315c67e4686c5e7590fa421609481d3063050d665fd3e7b9b4a425c695b56cd366cc00,
0x5d56f8da301ba4491d606d1643e9005a08f4fa94001e77a43a084138c9f70d1b4001d791a935f225,
0xa4036765e86197aa56301a96f3024f910136cc003e64047d651a9d61a8005d57447e95001f95e102,
0xba76e679cd459a2716a1e39b1a69b66e9bdb31042372294672913c8ef5e17032c717191e7d612,
0x49cfa4216036a444356f76cd22217f869e2642960004108df50d9d9065e9848177c0320ac268de94,
0x5e96599297002449596f76c8434a1a16c5840cf311d904f9668c22e0a46c7c1e45fe2e0016405df0,
0x3edac4d0007a25b5ba5b0029679de907019205d98ba2e001db516686a1e39b2309b66e9be917a16d,
0x11d904f968599dd781e38b16a0a46c7c17f1c9c596d34510436bdac3ee96001b669d348817a5b954,
0x9d5053dc355fd669062c220728699071534510436bdac3ec43001e906481229d9912568685840cf3,
0x590177c07211d3e5a1e31b1055824496c4310c0033c47444470021b8688a1c8006a1399d9681b1dd,
0x11d214f97f59a306a06c8ecf75a19079134001758d99e02cefa14c0a5e6a9a2709c8d29d05b8ba96,
0x8d99e02cef3e640a153476d459a1a878e6c8c26d9ba6fa45e85b5865e96547d340026a1ca683485b,
0x56db634dfd9698e1e4d30010d3b4f3384e1001db516686a1e39b1a69b66e9be917a1865ea95a5800,
0x779e60e8bf7201943544694d38e0041e65a6d936551b2178006bdac880fb5b90d00291695b545936,
0x1780078e37178270a1908d07202c5e00064135e7190000dc2877828001e47885e1d8e45916a79de9,
0x5fe4496c64179621c8474f968599e38eda8178003848c4f966179a81b23b8f1e409c28642341c80b,
0x9a270a2c35055dd865a609c5d4e63c3496616d2134c000700d79c76000ef3e6401a2853485b48560,
0x3c978478c571a904ee9410c7634c5e9c2719a2739a8430013406e969a85e9a05e0019e30a36a5a6a,
0x4d000408f95e1f903de90341734cef97c0b05634434001a285508d30027099e719a2739a85e0019c,
0x79de96c48a32e196d8000781f75c1e0017e175f0868177a45503c197dd44001787e40f34de941e5f,
0x510004d144509b603c687a50797d34001f9079b65901797df09050787835775684f8cf23d2d6d800,
0x7dc2314dd77a6525902e49e125a0424f8cf67d2d6485816000435758d80b4d134000f23bd7834df9,
0x1755f9f08d8372dc28779070a5e3a14bc766371616249d647a48114e577e40a160008687f15657,
0x511342e94217458408f990178605d94c9f60e1c81543486a2c58825851a84e67659a753f53f1b192,
0x5900da2c35775a609d398f168598fa6d8002600f7a5640368b0d4157765f69827371398f16626000,
0x9a2729d19267a365d5025e1f908c1d261b62ea5250a08025e917581a321a7d811049f02e80003de9,
0x5e11e7e4239199266196a4a90718f482042720d853845279a9779d85a49e0025c541b2648009aa69,
0x14e4b845790005e170479f99525308d9266196a4a90718f41f95d1083e721d8811a976000408f9,
0x8780041d275a13e23c913cd004b4d77900075e466499865a92a41c6791b27695d5a5de0dc4092192,
0x621e854000878fa4216059a579113e12c2e3061250d94789896152f12c005a13e23c913cd004bcd7,
0x4248e238006cc9e5d56f8da30760f26484108dc87e44b591e70e9de541981bd064248e12c00541b2,
0x812321104400041a50667208e615e759017792483995d5392e5ddc1725a9398000e86f7798500106,
0x4f85067df19959739800660e675d96a4a90718420f9d47209a615e784817035f003c19921f757434,
0x8791ea50e611000591e77a40f065d97dc118443a0d1de8c96a4f85019503415432d100000fa40168,
0x479f9a525494c0f7a4055900d8c8e60b83b848440024439960398003c9a3111501ba4491d60400fa,
0xe1d9014e667d081a5435fde2640ed3ccb41a400968c142deb65d827cce6001755be368c0445e170,
0x485682453e3b400581664f8503981d1a4690024496db26754e459af56d6e3ae82398000b83984a32,
0x315c882185362485395d6a5da64800540e6314e60001d8c02e8484271a901a550920686c469000fa,
0x85e3f399e86197aa5444001b26954e4592927ce60000b3b61b58069398690019865a92a41c63d042,
0x99d459a1a878e6c69a6d9ba6f12c44408f990178479f9a500f7a56405c0d649501a0698da340d415,
0x10c001d819a2c35056172e80076d509a26d9b069001b310c43001c6108c50fa087d42312c002e9db,
0x9aa685085d60685764ef0e19e8d9752ea8c86a8e08df50fa190f28d775e76982f591398f168598fa,
0x3159c2789e0004108df97d59ca583e71a90178009de79354440005e1119c3c9784784ba413b10c69,
0x2926483705dde79c6f1bc006197aa54ba0024627a901a65ca4db2695f94586823529278007184b,
0x6bceb1bc007a06a5e86a00175408f95e11e1789e2e86f7a1b26954e6bceb66da9721f40e1d90d85e,
0x1a56bcfb825651bc004086a1bdc85e1a56bc38764eb0d99b7d06a001866c9e8278005386a695a9,
0x615e705e4857604769a9354001a49e5386a5bc6e94445355a56bc6f3ac42721a91bc005b664594d5,
0x1982398579c179215d399da705774ec006c9a5538ee6a4e6001d71bd9865a92a41c63d0420f9c8,
0xf25419c7e56d001a56a5af3ad3b0000b35441a501f721784ec9e541e887da5354005e9774b950,
0x1bc00479f5a41c60f86a000692786f5384108dc81a96f1ba479113b7a16d5e1f50d9d904c2684869,
0xdd95718c79206f0014e1bdd79199611501769651bc00104231986a5e08e409504b96f7058c94d5d,
0x6a1e39b9a69bc5e8da30354696606f694e6720ee109c6654430006f619ea705675955d5a5de3b8fb,
0x19c006729117800004026f1bf70a7fa00036f5be70dc419db0685d15ec431127099e689aa6c5166d,
0x7e5f44ec67631704ba0a25d69418670025519d29418685a47e83c670019325e4e644163c5a263e14,
0x83c701ba475fa410a0691117c8946f0027157a7349d68518a36ba5d985ec65d8261e3e568e01a400,
0x1bd932392e29e0a595693e0670018c6464e238004a5063b96963e82851af21c5c059e78298c9547e,
0xb8993e1164044c5d56f25e3291c34099f71bc0010838019d91e5de784360d4675e1503c90268d6f,
0x1bc00918677213b1bd294189e72d7a83c687e56d5e0670016958dde79c3a27800639937a47923a12,
0x632560d63691e535fa410a06f9c55e9cd275a14628dae7b260609875699a3823e35400111e458100,
0x129418ee6898f8461427a0f1a07132df9856095e01976487171e73c9024b8160e9e12f9755bc6e,
0x5bcd584993419cb278670002e26a4781426764363540075c6713cd563993239013c4996898f85467,
0x1a5178678c175409165e0487e4232341d949299104f1a15b83c5e0006710423721f94ed784096d,
0x47c4c114fe23806722260143a921000000f035e939800459293b84866df9074689125256c4f83c67,
0x3865d6ad9200168518a36b87d97585001605916c4714e0015e5716b4713b0001d39a4694809121e9,
0x5004900057500491391d1240015c5f490570013a4f46d3510e449353786d0014f8a9876cc001187d,
0x615b31187d648e19762b8448c6917f61d5a544b2126789ea7b9f27d9f94754ccc124001b449338d0,
0x66cef12dc93d110a141b0707679d635864891a52a3805784451221b86a2604dd9538445796b4cd1c,
0x15c00104328484e00049104230c82f7d5f9848360f9d966c1a3b9c9865610bc0019d9d8d1007e59c,
0xa1f0409784782f639937a48e138578d19d4588d7e59c66d0c0bc001300d3f848236527e41b6704b,
0x409755be360786d10838764368295f95c0a05a191d800848d51b4006719b4305f002308dd752e827,
0x3be479106815957330003c90268d6f846151b5a90b838766440d95f8288c000f13ac4f25daf7e578,
0x766520595f8520f664d00016f332120b89a91cef099d968c16850ce000420e1c6764162ce1468c2c,
0x33000639932387663e1b231785c1f99388d25e3602cce3e64034212854383319956e0f1d8000b826,
0x34000952531f95d83cd4000f99006715a363300f95e520582c850d0001e986d6302e0f9187e01a55,
0x5f0690006803cd495d8c57e0a378005e170a15f91a1573516f5b95b3e64083cab1cdf672cd071842,
0xe9e11f8be1b83591d7e904281a46f9c55e9cd275a146119ae7b26061d37668e08f8690006911225,
0x5bc9a84614856366a41a76436058de7e56d888421a56357e561bc00829cc630b221de79525335249,
0x2698f5e894846148883a1701a109c68c83991d7e0d1577dc681d8001d929418ee63cd03c90268d75,
0x1a40010838019d90da0a6448e64d293b86863df95b611850691a40058d5d79de994d93631293b92e,
0x6399323869000f268c761a4d483d8c5ea0a0d9d90e06d72d931a4001ba511a46d35593889295b468,
0x68d63730878518f7248d25d1f1bc0017c6f458f83ed755bdaf8d8695e1707e65494cd41a07e4a501,
0x86879779e11c1e70d418124d00006f7e59c66cef4407113e589187e9558e01a221bc001a0ef6c5e7,
0x561b380002349747cde0019c66c1b3bd101c44f91a8e94845120fe3418e64c8e340007262258406,
0x1a01d6c5e737909644e047c4f91a52114099380689837016481bc001224495d5b03c0d05dc98d18f,
0x424d0644d00011f83c4856e443840013e46948450264e019c8898370143a920d0000c57186f341f9,
0x13d6155e8e868b01704989037061de79c2d12400074e113e4694845025e93407e58e5572c063e000,
0x1258e64cde9548e7e59c66cef12d10a141b13d5791a521587e3f849000f87e59c66cef12d1072685,
0x1023e6405e2947d5f90d9d966c268499304cf495d911a40075c69676365d4ba408f9901785c06f,
0x95c811240076e67515a878da61782f1244108dc81a5755be366745f7e5785406d355933ba226a42f,
0x66d10454ee3d17a645c995d6101c72178006799d4a45f418ee7e58f6a5785407272d0202c0a58de9,
0x66c2b442372e469099f050437061de7858e0f61920a4e5c270111ca0f400126365d5025e2947e59c,
0x58d253fa5f57c0a95c6f0020a0d9d90acb98de0d099f02dcbc41c69001025e11e7d5f90d83e7659c,
0x17df95e0f22c069402679c0444d0c85085d1603d0018e239000012e1a44f1bc69001af6a4eb2c000,
0x1be0a0d9d90e2120a869178009c0444d0c85085d160580004108dc8179937a44e8483d5d6366799d,
0x31468824ef41c5822170938698c214339a25550e001a869d551a4003c85899d004b84f25e467e445,
0x401013c58f86c0b9187944a0f438c56be094380058d5f49652136320e43b71a120cc2e8c1120020f,
0x50544434c82b5d9508b347400721f40e1d90d90e001758d99d17c5e5e1f925d0e99d441605e0018e,
0x25e3647d9d17d0e2c11d639003c58f86c0b9187944a0f31468824ef1a61468da255524002679c044,
0x66c5f12cef4419da157a13e36a3a1b585c76bc6978da55566f9ba6b9a6689c044509628e45e000de,
0x13e46a3a1b2085799e701128c15c00639001e64e15d709c044528570005e408f990178221247e59c,
0xa318f86c690019c66c4b440ee5e84f7268e5861b1780064de91799e8d975379025e1f96719b12d10,
0x2604f0341747e3438015212191a40091a521211f114d058c7e72e550189800270110d3261b612d15,
0x6719b12d103b9155e84f229c9a396186869000090740f948d0001e9179f90746999d702e8f8314c2,
0x1200099d7026098000d07e59c66c5f12cef4408a5e84f7268e5861a3800067a365d5025e069341f9,
0x3e578381e91784d7e41d1204f4341799ce119c68674ef8d25f05448002521211f5e8989c04451132,
0x351636320f5e84572e0a0e1d90d867001787e50e14cd31a1e999cb05c1633320f72d7a178005d502,
0x3c9021616f99c677e56d02a57205e958c4910838019d97308e0d9af8282f001c812449000531a1e9,
0x278480005899d6f5764a94c81631300f4006c82f0f5d715c69122366745f3b9064a58f1c80b9185e,
0x5b59c5d5c07aa3658de96783d76e675156f575a868e4a94e3057d8c404f413c9063e463ee1111476,
0x16f94e54125dc4415d63dea425066444a9261a57c1a766646006e55c570017a1f9ea124003c902,
0x95413764060d9f517c008da3015c5e5e890701ea4595b5765315c007711f56d5f94e49575914245e,
0x7a4675ea95771108d96363d0686c4a1a400701ea58c67000575d4ba06cf99005e701ea13d5d91a52,
0x8d99e3be852615d2e9db508811c8c002e52260005c16f94cba001094198c1287276d456a05726000,
0x1116c564e08d97522d1f33000678ef1c8e9129624a8e0000981791f6315f56d0957563928cc00175,
0x1cd5933d3e4fcd1508c58e8ef384f930081948e1002395a1e01c169554e1001dc4418f332679c1db,
0x6a1e3698ef3e6851c1425c05f120001e43a720063e0005d4988d98f240ee2600099e7076c445056c,
0xa5f08d01367a4a4595b17c0075c485e1f96704b1a4cc5e84f701ea19de7918e1114983e1de5a555,
0x5f4411f63d5f56e1a5850658d5d9285f0017a7a86779c945743fa35de786190b435584ee63e14,
0x17c005d4818da573819163cf42600017d758d99e07e19584ee4198f574ba9c1db1116c588e04d85f,
0x7784a0a5068505979c2d17c0017e679c1db1116c564cf4fcd1181428e8ef260f99028f04d0b95ce7,
0x16c5816245c60000f25e11ea51f512c360f9d90685f701d6a1d7aa55914423695d8f04df086837,
0x1ce18180445acb85454f1f0781ed050c00061c985a1468a4a36b8da415ec998b82e0004a91736898,
0x779e18da320c19e0f5db99d455bd5d6a1e394e4a8dd8c57db47c0d53d12e4c2478898f24039301c6,
0x67036765100ad8f8de1b099f01290616563758300005f671f95e150409c07a86779d752783f0868d,
0x76c580f4009265457c7f01a64516120b9a88c00600048105c80c1e98484e19d7aa556d8d9787e5f5,
0x1a4676717aa55dc8d963679094199112a1b019023e48076e675c05e018000f6675bd8c2380601800,
0x670581600047d162405e0015f95d913d10958de72f84899d41508ab605f61600056d5d92848001e9,
0x57d69514fb6a1a38c07612400408f9179789005816000701dc5e85f0015f95d91425631226734cef,
0x16c582734811c9c4b54fd43244543f4f0325c62fc540017a24045125ea19de74a4ba928f877853,
0x1456a2301b8697c24f151801815741cb71d8005f8137655760069000445ad5e4cd1c368c154460,
0x1d9e75388e515a88c06e1a4607c24f41cb7601571a4002065f41c8e000762047f6c61a1705d55c76,
0x14e8599d70514576a0060019c0f6675bc491a52e424ba57449001916325794d5f57664411ea4184a,
0x5849000f25e11e12c398b02e0b21563d10430900c0000c023018d003e369199e17c58124f23bcd3,
0x7e64e9521b08c7902c4a449456a0ce8c0490004f2409795df95e06f0281e515a88c06d1083876619,
0x1621b63d10430901240012962498580019c0f45700100638fe57d5b910306703d1252e3c5785c18f,
0x590581600024097431f963c8b86c309115b99e701116c590581a4005d6366784999e701116c59057,
0x1003f95f56e441a4004411f22c580005e57c694418f86c581127099d5b9103006c1d7e4300016c,
0x8c2150b8300026776d1d1bc0012c308d8de7e41b1604f1a6679c044504b9764367d4419495f53830,
0xa314a86c3fa3830000f990030671f908cde25e3647c6f4018e1a4f163e1b02c4a91879449456a1a3,
0x591603d8fa63d6286c0600163125025e11e0c19e8d8de7e59c1604b5e84f06ded1a6679c1db1101c,
0xe1d913c9795df90580a07a190c000019937a430701d6a1c5f5e9776450060267766701129495cbb,
0x7e497234ea3c6303bd8f0b9a3854300019c12c390701b8c84900175366368c0ef0b99c35a123c442,
0x42d7112800408f95e0d838d0e8909e1240064d8e7a50058cfe7b46957d5b0c1025e17047a541e449,
0x469175a15628dae965f265c5f000445ac4a5a946118582a8a04144a002294c5711600049d6861629,
0x41449002461144a8884a002735b1609c51a45c8f5a13e1bc00479f908e46116220ec4a9cd6c58271
]

private def ch_3_1 : List Nat := [
0x2518fa04d83ee118509a0e89e779e11723217c6f1116b128236d1f091cb81b8397195153c781ec7c,
0x94e4c3e55b644e33d0fb63d618681a059d901800671a3125755bcba8da3092a5357d8c404f413c90,
0xa41c6768f41083e721a98102f0002f01988335db99dc0515a878da60c0677a9e77a55d124f25c0ba,
0x91578632673c857124000bdd7478665e0f2409758d99e15e670c191632450c0007692e6c83000196,
0x13c575be4a57d013ec90128003c8ef5e0ba34c6a13c0099e7076c4415ccd5b0e05644a001966451e,
0x8da32678f9900d80d05e7d95f2cc4899d42018005d63667849424f458de77a59563dc631c421295d,
0x2679a5db9ac300000666030129025e11e65a92a41c63d16379de912c42315c818c406706a08cd0,
0x63c8a869615892a3a5184d96038c483ec550019c4d0c87e54234c5d605f61561a584ee419293604a,
0x6a05d0015f5385e001e795a8d580074863616c748e64d244455505d001635764c17000424f458de9,
0x4f8ae765660d9f50123f8e1ac6d54817c0022a19175644cd9417a5716c474853e5fd667896878e3b,
0x4f8ae76566988367d4048fe386b1a878d486944a0018a37dea3d85d7a64e5905e4ce579245b11d21,
0x128ef12d44a14d3508d2314556458c171065847263c5f4405d7a64e5905e4ce579245a05c5b11d21,
0x8da437cd9f17400599688dc5d09c5d0014977d7617c0079a425fc5d0024e85c04154009c1db1116c,
0x5b1641793395e4905d5b4705d6b0a119d1f6185d0023f155940640f764367d4a01754977c5f6257f,
0x640f764367d4049553b1105d959604845b1413f010004111f37c66002499515f1150447cdf17c00,
0x5a1a584fb458e317c000681676416001615891717400425066456159d4817d5b198a11163f93455,
0x8698f17c006a1a678c4a000f99004a9a1709ad456a1e317e9201004001635745c7a6536455b3d18f,
0x95a4995c0d5915ba2d1c0d5dd598278f0670015f5805e4851c9305b5a9de0164d19c0064484208f4,
0x9c96c4e6749da754fc5f19d8c4256379de99595f58009405217e4746715412ca50714a0100017067,
0x590dc3e84d2c68b1a8003d20163c236d8d07a65786d64581623e8670000467a36129459ae689c044,
0x19d8c1aa5695c5b03521a2d660d5dd8f02709c005812116e4d1a9e77a4f80254a7e41c6704b1a800,
0x17c38066120ac260aa3719c00765fd2c9807305f0019e12a365166b17e689c0449c9399d2769d53f,
0x8e0f5f007001db2206795d603e96297e1a63cf47258c62a4d4417219c004359c3be8534d42804c5,
0x5a2364f85095e4d01cf48058f0261b01c0001e1a86c1a7640917c36109f501c0063c07725f962972,
0x21b63dc93b96e1985a759a5521ac8fc55154003d20163c0f86c6a0001502e3414000484fa3b562,
0x7d45f108660016419e685c26b516736a1e39c4075825792417034501a8550640f7645f0d8427d407,
0x4846608c0f026468d8f8778679a26b516736a1e39c4ed5a93e245183f4e401c0034d426c46700201,
0xe013848260aa3704c00764660d846001211194f519683e8fd390090000779de995813765600d8b3,
0x1d1c072476109cc37cb2839571a078001c872da91d80062980839571a0740018f045c98198019c00,
0x1a80f399e9140171a80095e4d0255c94c13764460d8b308c78424f4769fa1f9af6a5c88244202400,
0x9ad456a1e30246a19c46064137a64905c0d1545001c0003ce67a4171421b1564904dd919c6700201,
0x644f4805da1a8239180910838764367e9af1160901000720766a572a25015f40900007112709a170,
0x918077e93ca24360f9d9824382d9f002409001af6a4457220910807001025e11e0102f09cf990007,
0x3d1da63c095e0f2a059c6dc3d9a26b515a868e3085211269a98560a069d90d8090011e8046a0bc23,
0x14000695ac5202700023034273b9a56b148034006dc07521a5419293506809c00705dc5c80d00109,
0x1418f8445519da97ec420e05f03400705d660067001d993c1315400724ee8017209dd677075105fb,
0x721fb7d5af6a4b00f9cc3d9ac5ca4d0640b85c3e0019c0f6685be6b9265395145015e16a1a378c0d,
0x5ba4f024000f8231a0d39a16f2ea6b9265451405785a878c5509c783b9060e0763518a0f80011838,
0x6d23291c3903400025911258c9140d3c8ef5e2850f9c175867765830e1dc08e947d5fb95ca441056,
0x4f821001c87d578078f2816186703d1c96f03664300600e6735816c8ca714811c2556a4f82100021,
0x57d67520a108442105c6990398c81c7e5783c83d2f668619579acb741c609cd605b2714811c2556a,
0x55e4c2dd07182735816c9c520470955a93e0f80086e1a069d90d98098837061de785e795a4c0a5e3,
0x719d9602620ddde7842978d67520a1990398c83e7e41c021e7070005e01e3ca196703d2f47f06186,
0xe41c000bc06957864cb118007e5f567036764f2629105ca549356f9c044065e95383e000420e041,
0x5ca301546d0d98081446989f70481179e47300605816c9cd20472715a8b54f943244953f632325c6,
0x5b11c4cd7e3c8ef3698a535102b9839881c0015f0703e5e01e3c99c0f47f5bd8651653951a8015de,
0x260fba16274d94d508e332e84028006458c171067a9610858f07257926565bd6e9c04405d647c057,
0x35e1d084003c8ef2e9db2041e002561224a0596f9c1db1121a15d445b00b02962584f23bc5d4784b,
0x6d00d000cb301c69440d03400108411f5c6945512f4500008f28d2f118004691723d685483e00187,
0x9a16f2ea6ba05456a1a378e308449e0e9e1520a11146f1116b0f96651952084464a80d544c191e51,
0x15046001093d10158de963c0f84646278455201c0001c424f458d5d79de963c0a57d010799c0f5f9,
0x19c0f6685be6b515a868e30071916305c94e54155ea5c98061a641b9575f9f02dd071814e79de9,
0x5df05bd7e15d423bc681500057c463c8efa146834e685bcba5c26b57545425ea6a18a1555760046,
0x121e94041c03da291948114460000d08c461510958d5d7a64a5bddb15c533bc0d001916325695e49,
0x779e109de36a031719450b48184cef1fc0f001093d101071637a5a203d489184507000151093d163,
0x231195f071916305c4196103c5e112709a16f9ae5395145015e16a1e309c0f001e77a40f918f8,
0x95106015e109c53001db15c813bc4600163178449c10941a685bd8c9ae5395145015e16a1e309c1c,
0x3d15d0298f02800071e911a685be6b515a878c53424f45758f079a38449e6a548070006458c9305c,
0x5096c590f23bccb300d27191c4ce2e1c85b5fcda444476413e71568775ac6b954028007a65664509,
0x6703d5216f9295f404fb284040000f0700a58d09419916316195e4905df05bd5b9c1db1117e15d44,
0x2877000a0016357cfe02400011758d99e0240a03449424f458d5d79d957184231c40721e113c9e,
0x9a16f5e26b515a868e301b438105f7035f00461b8561102c9991948114a96a4f602c00060128500d,
0x560460c034009a16f2e9709ae5451405785a878c278c0554309a0da127e84101c050019c0f5f9,
0x1b60a0e1d90d80d000f23bd78a14d90167076c44591603e9621c98f4300d7c037779e10a5e309c05,
0x844876a4fb521a502c000159c0f40b9a16f9ad456a2300358f3588c3397093805001ff801786bdbb,
0x8658f07d0c91a581e5e17e83c014005bcba5c07e9500f0019c0f6685be6b515a868de38c00d63e14,
0x1d97f0b902c000240a015013f88502cf23bd78a151e03e7076c4450964580cb2bcfa3a08858a1a,
0x3c9780340015cf23bd7834e85508cb3024403d015b9cc6be897e8bb764360440002c367d5fa29c0f,
0x718a70b0f18558f04400028119a16f9ae44515a88c02e848420e1c67642c0da1563cf1034a7671fa,
0x3400075f96701b12c0d001758d99e0140d58c693f8118c22c0e43b71a120cc050002e5961252042,
0x6a418001013f8fb285e129412001faa24367640b2b50102c0058c693f811036308b0390edc684833,
0xf99000b6bc18670efa141c3c5a972042106090700029c7303dc834c686a55771d8607000439ff,
0x719e129459ae689c04403c0b7c037729de010006bc1d1140f08db69180f000f16a5c8108418241d,
0x4026f1bf70a7fa00036f5be70dc410d7b749b0684069b4300119864d8e7a500015025e11e0340a,
0x9c1db1127250886136740514a3d4a6018007ea8902df00d9d90dc28165de0e0fe0a6122663701400,
0xd9d90e00f000fc3fd9e01a689ac0b515a66d5e078e0a464297c036764ad8340d001ad299e102c00,
0x27076c449c9429d09b0500003e7076c449c9429d0d22b1ce3d40f002685be6b515a66d62d8286d,
0x2ddd78631429a50dc797c0a8722126a8340516fa0dfe0e65113a2f265013ece569d0f63da28500f,
0x14009a16f9ad456d60a0d9d90e2123542a8bc1e001c80e1d90da0263da28441c0019e8d40e03dad,
0x61788352b0da051c4ca516462180500148015780357503cec071aa07a7076c449c9429d0d22b06b,
0x7407295de9182d79c8501c0066193639e9028056bc1d29c7311688722122c1a9961c762d5744d9c,
0xadd90da0a7e97803c009c1db11272508d29d0ac3d59c7e1787380d001af6a5c884442105c675e90,
0x6ddf85e28182836755d98342f080381d9fb60c68406105f5f02d80f0019e036689ad456d5a678e1c,
0xd9d9404385f47601400a04ff2a1751da047ec148d5860d9d5090680382f8421469c140000f3b19c,
0x6719b44c0f0026d0c005424f47698f01d48071a203daa3b19e6b40b784370e9f079c145e1faa253c,
0x81c60e2907321060d013c6095f5745b9f063cca91c370a1de82c398ca2f0a5937a40e0b21405000,
0x732108250a191db5c96fa0c140019e6b40b7850a3fd2b2a1c85d43a79e35130180020a0d9d57660d,
0x2b06b6780d050000607a75c6b081c616a908241c00014060ec3f128a19aa7217567598108412a235,
0x6b258775744ada68d5451901c001da02998028006c9a003df85e01499e7076c4453272508d29d01c,
0x8484c1cd2b55e0d13436516051c41c0019e03667071093d18f01c0700198074a71cdc855da92c1c7,
0xa19aa721756b19d27e310140001cfc4a1756b19d8d631071099604c79c1d18c070019864c9f7a41d,
0x6c80f7e178060ec3f128a19aa721756b19d27e3101c000140a6c9a00500f049f85e007060ec3f128,
0x44f15e1a9721f81089f7181b8b007001631201400193a20113c5a9720a827d0a8b00b5d4fc02800,
0x3adc863c38766110d9a380c1b001787e19c3b19e035735c2540280001e6d0c15b9101442593a200a,
0xc15b05244425930440a06cec3f19c5d5f88be2c139d70e5c60801c0019e036689ad45699dd6b0b0,
0x274b03ad8f68a1101c003f1285d5616b19d8c41d424f458de963e5605a1a0740064c9f85c1d0026d,
0x428ff4acd906c006bc1257c07071b203df85e01d6780d99d7356c1406e4b4252b9b9937a4865166f,
0x3b0fc6a9c85d41c9b5480c1651a62c0ec1c001b2681285861b63c8076cf15cd6fa0e4b55c5a07000,
0x79d8f66c3a522116881d0001c424f458e8179ca87203a6a9e13b0a207000661937a563024fe06c0b,
0x7e19c3b1ad7841d64de958cfe078309b5b26800f03c0056d8e1e6545c1db50a8a1e81e001093d163,
0x635c56b9ba53c1d0016c591624981c00178029f856e679c1db1119c9c9429d0ec678f50280007178,
0x1588ad8209c005ad5e4b171635e28acc308c005841c1116b5781d074000e02b8481f001264b171,
0x7897f09c006c90f55da33194b872050b833105d78b6195d0231116c5912c09cc365cfa909e25fc23,
0x81433105d78642a09d5e59044018005ad6c1102a0012c09d58608b47b9144e1b809c0030d973ea42,
0x95017219f0515a6775e30d6340381f766500d81d86d8f020f17e05a08d486d5a743d5768cc652e1c,
0x6c842718bd0b14255e155cd8f92cf1168110022f8b04e75c3971820038006780699d7356d8e1a64b,
0x19864de958c093f80a06c063b0fc671757e01199e7076c44508d22180c0180056c690382e04612,
0x59c23001e078d690c5c65202d682133ed610440057c48034009c1db11272508d29d0ac1ad9e03409,
0x8b09a0ad57300ca944060005a60e46888410ac001116046923148b44fc27001459ae6d6c9a0554fb,
0x350104423698ec3f19c6dda35d4ba5be11a049e0e9e152035680fb5859d86a358cc10068637dc34,
0x862351840f0005a0ae46268328bc0d000c032a5101c0001c0f019093d16379de963c0999e685cd5d,
0x84c1a764279c67303d5762cd8904280a62f26a2204546160aa1422861c0f0016a5a1270440065463,
0x2e96fa065492881515a38449e0e9de785480d4070340f146140a43171a41654e255c0d000fb5861a,
0xd4298d022000fb488dd068005d4ba5be35a064a08896718813ed45585a6782130b40f000ec3f175,
0x359e08e6d5226b5a5e0515a60340003c1a2585186822699453348355646279c810423001dd781e3,
0x9b40f144cd869195c0829300f001a678c220c5c674d950b5f887178a054b55ce23fd7526a2d08800,
0x8458544c1946631ec20189c63cc7708000654c771823000290c5c6905953895708800678225166b,
0x268208d42158052469798a5e565007000440857163493794210011a085514b465084001bc3e11146,
0x5a4352840f3b0fc671752e96f7e2819524a01c81515a38442278e141442355d8b38a410442854a2f,
0x85a462a01573e345e1d37e007000ec6aa86720e22a10703400026679a1730a95d034121cca5779e1,
0x64c0905a6d3d0cd63e86868ec2081803400404fe58de77a5933d18f01c0d679ad784370e83f3e1c8,
0x161070449c2675cd5b63a5492d7005c8306c0b515a6775e30741f9400f00163051e999ddb95830,
0x31235a380a0000902a675cc1b56e4b05c5a21a5e515a6781e31c031719570b58b3761c3ae232700a,
0x2180c030006780f86d8f3c40a6b40b7861706c420e041719d75e1f807a679c1db1119c0227250a74,
0x4b171635ef789ae01400592734b27103c5b608b43ddef8a9ab03c005613f1880f0027076c44508d2,
0x92c0e05c865942e848420e041719d975e502f42c8558f3c4a716a5e55d8b885aa0e9e103c44579b3,
0x71043011d1685d2610050180757c0d4259864de9028ec3f19c5d5f85e01b032675cd6f0a98e1a654,
0x5b99670006419c91d842731af68148695a778c07001934000600001009bc6fdc29fe8000dbd6f9c3,
0x30c679c0c0000a591e73e03a91a1620c0a000fa421605fe57788836521b0280099d73632549155b,
0x3e0b49190316c0a0025695d6416cfa4217f2b9d9789903dcf32d00d000ec3f19c6a9c85d5f82a107,
0x868896718f4540d0027076c44508d20247a6b5dd785a60ddf04e5680280d580fd3e86c591e704dd9,
0x60013001b903d22048000641f044006bda75200f000ff36c0e0026b20e6d3352246c92144867a5f8,
0x5cd6f632540380002a679a17363006936545bc0d0380b515a6781e30a4117641374012034007aa62,
0x34004180d03000004026f1bf70a7fa00036f5be70dc4011d1685d2610053f00e508090300900267,
0x6994502dad784ff0dd787e19c454a87203a79c088d01585dcd065d93098055c0800011764677400f,
0xe01909a1202c007643619dd0198241d1c91d9cc2a207096118503a79c870440063dc961922035e3,
0x9ac0802c0800038065e9848177c02604800069040440078da65163d02dad784ff0ddf05e1f867011,
0x10c04745a174984015910259e02a679a1730398c01a4d915960305c0440d78da68f412764677426d,
0x7258f1d8420e1d9730b2681af7f40f521a28501021de900400004026f1bf70a7fa00036f5be70dc4,
0x6f1bf70a7fa00036f5be70dc410c04745a174984015910240a99d7363006916546580801d6e56dc0,
0x402
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 790 83 0x600000000000dbc000000000014f800000000002ff0000000000000020000000000000000000501100000000441000000000001000500104004000000000021f00102417e5580000000000010000000000000000000300010000001200110100220000000100000000000000001180220c78400020000000800020800000000000000000014000000000014400000004000404040000400001004c011421e20020800020000820800020000000002000040000600006000060200202000042002020020006004a10000000040424000800014115140000000000440045346000000000080800a309000000000800800894480000000002020228c02004500460114012490032dddccdcdcc00000000095455545400104000925dddddcd8c0000008209555555414040000430c00a22490002480205f7c4dc008800810418649618258e59e196086c82cbbabbbba9bbb8000000000000000000000000000000000000000000000000000000000000000100000000000800004800000000004000000004904b14924124003008830d8089c8899988d5d1d514154c0c5c14444008000c00445555441488cc888888000400000111c0011015400100800c00a011000041845d04013d450249956d065001440043ff5c7d7f57fffffff510b
      ((0, Nat.shiftLeft 1 128) :: (Nat.shiftLeft 1 130, 0) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x83b51d7c009461981e579644480a5dd78008ca4e8ae4f1124b97602d74008d10990d090034682a0a,
0x65c00110231001fa4d950010d8de8143400d47526500000e3f9023200c0065197d69956610c43000,
0x8e61cabb5200296a6c657b93d9000093c964ce2fa2c370f3210131f2aef2060b29d93d0d9ee7629b,
0xc4e2206aed019f8cb6fa2af610028dc87080131f2aefabd0b0d800065cdc0ea764f4367624065c00,
0xd493387a2fa2c3765f600f36193e96370674f50d00321d80043f31f4f4ab27cb2bcb600003c06e53,
0x69227a322565e398ae53434004ce1e8be8b0df600f36193e96370674f5970010db3e8169227a3225,
0x9722a93c44d88004f54b3edcfcaf61002398ae53d800081e019452a001e8425090010d7c12a90e5c,
0xa3266898364da93820439af6600296a5c22d94009a296884654cf64001953fa689a5dbd8c008c64d,
0x9304d001fbd9f6a00036b69fb3ab676776900272ccc2f0bb15da0007c9f5c9b67001db089418a221,
0xd6359d690c6990c0034682b47d2349d2f6a4e54d7e0b8bdaefc504e2c017137215d98d471c443de7,
0x78e74000443fa72a4c229300019482a5f656e8bf88a81194008846f92e49809a6001f87dd5d47000,
0x92b6b002709d274002a3a6c36d68008821b9a3659c8bf3fa4b3e4651344d0024bb2cfed640090e74,
0x80a4b9e4441024fb0e2bac400996679a8929a800daeb1ab6059966724aad00070949364f5db87a05,
0x2e314ab6b100e6a1c1db60a4a9a76392e1e8c8655576cbbc4dd390c2c44d002278a1badb00082205,
0x5395977a913c76e001d89aa08816029ca4b08844a7f6d0023f8220292e571106500297d96722fd4d,
0x9ca52089d8ad36f000039a9d8dc0004e93dda6763d0f6b876f00065db7699ba76ac4f69aae176cf7,
0x8220292e791124f8af6f0000376e699d632db800dbc65db76eda66eac66a9a5dbdb400dbf7082205,
0x82e0ad1df570720c9b4816c5c55d49819c3b9c4d00252ad1d8dc8009aa08dbd3ddc4009ab6e9a800,
0x9a04ddb771dc2059ba7282022dca0292c4493eee8ac2f0c247c55e17602e9f59cd3b463d826a45d0,
0x7924999ddb9a2210366d05f69c4a2b8793319c00814037864999c67a6c3699a6d8845b0022086e66,
0xb2f69001f8135a489e22a32edbc2ef894b050cc4c54270a82f31a769c85b60867822b14f46700003,
0x6549600266dc62169a7579373002699b5e4dc4000da763dae179269538f777a91564f1db400ac602,
0xa5a1cdd40099667790929a7740015fda40325a6599de49a6758c89600373db6daaeb6e9a09692ecb,
0x18c3804689bbc25dd00099667dd1e4dc64a8ca65001d8dd66992a1c88668ab2972ff76001e476e49,
0x2763cc3ab16ee0ab1509a910e01704689bbc25ddc00786763cc3a3dec5bb9360aa26c55a209a91,
0xbbf793b778b837400329de404a2c35de4008761e5737a00314c481a1472d5284bde4000e025a2778,
0xdd0009a64ad66218ca669a26bdb28cdd3770da9b2fc53a5e930e843c7c05deb1406b2d0184b528b0,
0xc544106e890b8c4c4c2dcb14a018b0bbf7b00003995d8ddb74791db9a249882216929bdc6270db77,
0xa276cd99a20b5fccc80612eef528b014c006929b89e8c0da6689a21505db9904326eee688c6da1fc,
0x3137d001f74718b85615002669a0360e822a4f7c0021edee2099a68c503676c5306aba507338c83c,
0x2718227d3cd9db834682b47dfb48dff800020b8350cdfc007018b70488df800bbef02c0c650f15,
0x2088166e949e1e0c00b99c280382002718227d3ced78c565aa86fe0000b5f80b5c009daa33cf81,
0xe05a489e8c899a26534f67a059cacbdef7b0034ed3f4f00380e0e44761e19ba76e05953ce20aab80,
0xe0141884d41be7d3ceaa8c620a6f84001db26e64e0000e02214cd4193965879db761e48c620a5b54,
0x85400e150c6af467f20ad1df5c9b487c77f57782e1800d3b4682e0a62f82e140082205e0e72949d8,
0x524a270f2fe1c00e1380506219f4f30ea4f67746bba0ad1c2b0bf48da3158543ca2426a442d05eef,
0x854009f6d70ea4f8c6ee4c82b8ba8bda03cb5c00d3b467ce0b82b477d730c998bd21fa802e771d7c,
0x71dc55277b0020e4334e8320e0015fe1a08817839ba724da52b2f87671d885765deed7885658c453,
0xe1d0c856669a2d7671fc08a1e7631ea5f1406b2cded9d78f629345314c00d1a0ad1df1d215d802e7,
0x9d2cbe1c538559ce01d85077c8ca7d14c00dab4e433506759c651e3d5243936203aa66b5c009d2cb,
0xda95fe1853002084f53694a05e0e6e9c8534e540dab4e433506759c651e03aa66d524388053002d7,
0x4ed578024b71c441024f9dec18a6d7000535a608e15abd1a0ad1f48dfd8be0a15001fea3853e15ab,
0xa6ede3538050785001abd1a0ad1f48dfdc2819937fe8eb5f7b60df17eb1ee08007edf2c7b7b00203,
0xe0a084f652815fce0e6e9cb1e671d8d97857cb50675947835490e1be08009d21bae0229904393e2a,
0x68b86002268a28cac400ac6088153d8140081a03b5d3b55f248024b710441024f9dec18a7830010c,
0xdd00076a68882215978800249929e492800d8a5cdd3740023119c67001f47f726e1c009a64a8cab1,
0xb0f1f40b890036376376dd1e3675d2e238116e3159532aaa218ca688b83676e6b36e93bc8222ab1f,
0x8af740023125b8b0024d4cab078e2167669749e476e64b8436e26daaea2be28008b8db93ef28acaa,
0x5e4d7a2cd107c004f1397fa8edd15fdce1ce2e4d4cb8a78dda992686762174a69792e10db89b6aba,
0x86c1f9a6218ca68b69da1025c2a800791db99268a581f8865cdc5e3676e174836b6b80c7cae2a97e,
0x409e3676e174836c7eda2b8d1a2d7e35c1f0026953a218ca66b68369d8f30aee1bbddea44175e400,
0x1fd8a2a93de3110dbaaa980ea760d81f000aa69222bc179791db07e649a21c656214f53397371,
0x6094d791db992686562192e5cb3f7110d02e024fbb93db0e2a0da76b842b201dda45ba05c82bbc1f,
0xa38672b836a6e4c86ecfd94d10026e9db630eacfbbb650bc2b86f15690c42b800a5ab586caa0001f,
0xa5c70b78399d9e1b94f018a91bbcdf88aca6e882208006935a88862bbf890036508a1bae179001fe,
0x665c0e28973829c82ef0ec1ac40070828d2b8009cacfd8cd1001f8345585e672d8e4bb3f6ce261b,
0x9d8f6e280010f6508a1ba4f5a0da763db89000d110f650897993e1ba4f5a0da6e9d8aed8e4b39691,
0x60dd111e06985aec2dc6e3400e2672d8e4be2a1ba5c702e31487aad554f9a34a52c6efe3000d685b,
0xb797b0e676878fc78714b95d4070f0a46fc1cca8c5427c4b8d0380ca38270031fcb405023267c580,
0x5e6723f82700082659a16bf4682a222bb6ca3225e31585e67209eb816e761c03ab78270021ba5c70,
0x97038a25fe0642965aef73b200ec1ac40070828d09c005e672baa0192c44102c22080009e078064b,
0x929d82a9db9a6218ca669ac2720a07ba843d9422e264f86e936935a0da6e9da222004092ce5a46ee,
0xbb25cbb838a268b351fe064290f9b5659afbbef473b517ff4f127204d99e0684f16b112080000e65,
0xc5837a2c35e3000bb25caa8d4776916d71688671911e4b6c350de8b3f800d68369d83a3d8e520291,
0x6c2a2000ec712a2b127a86a7a000200368de40009125d8878f00271aae21e38009daa33978d00291,
0x93eee228c97f9966c746829f5d45ff1274fbbf90c4f100788d5573b13efc73b277c5809e957819fd,
0x6c746829f5d4449d3eedbbef0228c9e4313c401e23555cec4fbf1cec9df16027a55e067f5b012400,
0x124007e1febc27a0038ee3ddb78676a8f8da4480e32db35151505d5872a2250497e1febc04900196,
0x3fa27a3225125b53525daade179276a8f8da4541203169e9b1d45f9d3eedbc1997fc755547832e89,
0xbcc4c56270c0fe230006d48c67b4ed19f382e0ad1f1e709bf7f06a6c580d21fa208001024b20a66,
0x230000bcc40c315208002ab6586da4a6e221266e0da662088c9e9b1d474f679e19121c8864e12400,
0x912a2000eb0ae76a88007fb48a3b7f70a06802d74edf17eb1e6ac00d39ab3f800888829eaee6c5ff,
0xc7aa2000ff1aa6455c9975b06e380092dab685b131351d3f1567a27bb2a299aaa2f0809d99978628,
0x910bc001fe6ae4bbb844e38000bea211030209a4685fed228ed277fd2dc281ad7da042e39807c5fa,
0x5058a65666065f989eef2300091257d7657000bc99a6824822a7e57760bc000bc08d959ba9f78632,
0xa2429bbdf950492a7db508a1babf9200316e3075b6d551e08da279100044bb88c2f257785e49ba76,
0x1e4762db664d4545dea4791e44000e8369db93002ee7fe57785e47627666418cc812a479106438,
0xcc8110429112400785e49dadb25094003919138f9775d666db6d628ac47b88155c56aa3ba911cf91,
0xa8b8e685b188b517f34fbdd9e2339210e64afc22e4e66e45ffa3af025244e3f5db6db53d06186e95,
0xa9ab4d39f374e1bc7b2f691b873a22894803967ac5afa04c940025291c65d748c000493fb4682b47,
0x33a88a88e5c5813bc9fe686fa89791001b8b8e20a88001104392e64afe02088d44d94133a881b19c,
0xad7160d28bc3ccb07955bcc4fe500065353e480026f80992bf6734e088d47cdd3a9b1ecbdce73d48,
0x7955bcc4f32c0062a318829ed5207e53940002110b10e54007f81865b92d3d0c7f1f9c7b327c812,
0x4334ed3df373f2f74b5395a518a8c9002077fa59d4e1bd5353001fc7e73204b16e32640d28bc3ccb,
0x8c62ab8d3c935e032c00e014154602dbe4b755d81102393f65a4e2b3267dc3795ccc2ebb818e50cb,
0x27490e70780cb000cbb7a469e1e09c2e32764b808955a4950004410e4b992021b141d4c0093ede,
0xd1a0a7f227a331e895f27c539576006c2e7dff7e78c7abf3152adc61cf325a9c5e58008c62a59794,
0xc4dafbf04fe600006c0da36ef01c0d00313c481a0d68bccc41e5c0006c0da340d0016514d966bda1,
0xe69fedf68edf400bf04fe5ce2e660d83db0e6800701c12208e4e399000df3894338800ccf6806a7a,
0xdf40089e8c8940de6041c401adf50cd39af7fb7ba3867df400651fcd3f50d1b1ecb20a7c9f1042b5,
0xe69fedee8e19f7d001af7f31e7c7998360f6c39a001e3775e0537980037d972e337d478968cbdc30,
0x83c007fb7ba386719c0080936506c84f4fd1b26476296e3031e539686da4d5222df798b8d9dd1a0a,
0xc41d52d151d3101a374a71cb400279b0e1c22e95531843939a0039a22399b0d3f34b960020d83db0,
0x9f5384ecf22dc00e308ee5ac8e69d8d96938708b9f5385322931ddc3924555cca71289cedcc2df4d,
0x8a6759f5fcccb96c58e81673e1640004aee0bc26c5796001d802ec0c788b7c98e91400d96938708b,
0x88a27a322519dafe4b4f83dc0704b49906c505517e5d5bbf90c4c1ebcc0a13d8d91765a4cb78708b,
0x6340008441a2f120d4e8000de239382dc009906cb6d413ce1c9f4b4002e3677468820ad1df569354,
0x7d5fc83f1e701f2ad54a5b0edca4b73a28d634996c2e771f388c22959164001388a67371157ce206,
0x202ee9e812061afcc9fc634009f61c4d941b221e1b0df5927a0c28cda2253a0e259000659afd1a0a,
0x7636586da4888b4e318d9f56487136b221e9167a0c368a30e8894e22d000659afd19fc7c71e91400,
0x7f5b0164007c4d2c799202e27bbcd200030da02140442a268b544850d1d56eb16c40800c69521400,
0x2de281af56c25871859000592d2794f6c35661cd9485bb9fe659af68746829f988a0f700d261206,
0x166cb965e0b8d9da9e2082b7b7c9a46bf1e89e8c83dfc8977e705c09e6c3871f92208bd95384ed5b,
0x7637ca4c232140099859e00c9504cb8ae07a1c590009581ccbdf64b08c598c62ad8ae3b2de016400,
0x6777b7c9afc79fc1640086e20594c9000ea7825c2d000b7969e520132c9500380506028af6f92e7d,
0x801b025400dedf26bf1e7f0850035393c590d885b0dd8d969308a6808e4b8089581ccbe50c9a6cb4,
0x8546786eaad68e8001af6864583c55705c034888256e086e22d6aefaaa273a0004e13b3c8d2001f7,
0x7f101000e83cd0165885535393961b2aa9b1b036b6f8c404007fa15bba1b201a4404006760a214e8,
0x59000407628c62a14d404c9e38ba8baaae00f038a4431ccc1ac370f09a1dbbb5406012e4b4f43332,
0x24f10e64af46c404003a169e162a2174e65b823a000404430ea641b1643a2db3cce8000938c6aa,
0x293b0dd8698004f5697620192e4c63400885a61be4b9e67d76365404e881e015a4e8000cb3a0e8,
0x7c60f576006c2e771549d05cc8a5b93a00086e2ad529b65085d424c002e55a5792d245002076358d,
0x110430ea4bb02989f602763664db6568a1e7f314c781a74333cb03ca258d32e459305365b46829f2,
0x8825c74b2f739cf631c3a6a7e86a4500384aa9f28831ed51fc4334fe498d000e899a680d8221b1a6,
0xa358f71cd900288a2a8c0d429a47123781ba354971e4c0031e7f10cd3e0be498b705bdd5200221fa,
0x8a64915d07c9f14315d1560f80095705b0b9ef513e4c365328c620a6cd9002256862ea2cd90f0d6,
0x91400a6da48898d9eb7b2019d63c0065b92d3d0c7c9fcc798d0005358996d18f382ae06343a93e93,
0xcb8558d3661b8ab5463cd900169e161b63754634008561b8ab54a6d8fdef4ee0a150024fa6043,
0xca9191ae3e60ce0002208e6836400164e8e009e8ca4b9e67d809d835136d977c914d981e015a459,
0xb589e8ac369986ea1ee386d40945e3338004d9698064b1124f3669fa4ed62783633a66a2e1b1bac8,
0xa1ce88aa5675ec20da66a886e78d50629ce74f2f634009453c75ce80036533a0292c443664fa7e93,
0x80b6f92c443669f634007ccce635698064b366d6ad21b91a7875cce0020292c443664fa7ed627a2b,
0x8a9bf69222202ee9e9bd7e9fd4ed57869c4a1a1500259b2de096000b5a8786ea29453c782150013d,
0x9e9bd7e9fd4ed577ddc49de29b04369980b87eef64a279e800d9693df036856077d4cbcc2a29621b,
0xd838a26bf0a77b6f5a17ea22202efbb9f77f53b39c00e4716dec1339f0139c006e1bf69222202ee,
0x3d49055ec1712860000b8819239ea2704363a4f524157b05c439c003cd50628e5a449b74f2f738e7,
0x685fa88882bbeee7ddfd4ece70028619f48649fa3d49055ec171286001bd685fa888d27deef89d92,
0x5418a739d3cbce7002077d4cbcc22a9e8e79983605686704f33d950628e5a449b0e289afc29dedbd,
0x93e9fa989e8ae1539e7a81e59b2e5875db839c00b58e89e80039ed6a1e2a959d7b083699aa2881e3,
0x706e004c09de071a4488c49a3378b552686001b86fe582021a802ee9f9fd711578540080a4b110d9,
0xbbc22de071a46b4c49a3378b55247100141597946bda126e6489c22a9ab4854c999b7c054f6bd6ef,
0x749da9922ea2f2f359ce528b5001af6849e92c715013293625769d7992d826e4cabc710022089e68,
0x6849e3524c88266056f504c091c471001404ca4daa9da9921d89688054351c64c003628c5d750132,
0x3da661c400706e022071df2205024d749da9932f73dce630dea478c0cb78a24150a6ef1c4002d5af,
0x3ce1a58a7e74dc4cbd4970cb50024fa189e9f471d5ad1855b2d5c71002b18c9a5278001c4f350220,
0x16962e077d4cb14f30e49bd7e9f71c44410e4b9920008aa6ad03a998b588140aa8f314c006e1bf,
0x6f7483380081cce2d40086eb4a8422366649a24babc4326e4f8820174e2a9732fe648578dce53471,
0x24c0093eee8a9b5690822025c9f6cae62918be8b0c9bd002d608a6410e4f8aade9589b78ed36c800,
0x1bd7f53b55dc49de2986ac1ad2a10d822990dfe31bd0004410e649702278de0a99500e8936d494,
0x7ddc4bbe7702e1ad95bd002a69f4229923226d4126c0024e4f8a9b5691bd51d50896883ce2f9f493,
0xbbaf01104392e64254224e2b47640d2e5e05349419c00985c4525c3ca81ac4c1e2e70b2e4004ed57,
0x6366e82e0ad1df57cdbfcc31e7f0e7339367e8938c4676d5a488a27a322526cf3200f6999bd819fd,
0x914340db1626c00253628c5e350094001b58ae4f94c4378ebc2500000e6524c0099d9cd3b468148c,
0x1124b2e50cd3b4682e0ad1e1564e7a81a0170a4c002076adb1854007e45ea36ed0f0b90022b2368b,
0x99a1d88313aa820a3798a445e145b114400785e49e53d5654e77a9126da588c78a243799022ae69f,
0x8aa15bb5f91440086ddad95d7535d4146157e6edbbe2a18e66b6e203ba91aab98144006157b560eb,
0x251da501398826675cebae494001b5b58948c615aa9f918eef25000804cb3fa63d1a0ad1c516d6d6,
0xc55ce1d33d6301070edf040000bc26c5615001f97f2efc78547cdf2d47501500032cfe98f4682b47,
0x7500605b3d040000780a0407b739d4cbf10744a10f262c1dc604000cf57101874c347b000a31ef2f,
0x4334ed1a0b7ce0ad1c85ded93c78ce34e067d1fa7f68e91730c0c13c5833856f07dd3834810c4f12,
0x95f5d1104392e646965d08a2327a2855451252074aad69e93c76b65ae604781403ae668800d9f054,
0x20d849b081a034ec94003487ef7fe0dc21ec009e27481c54002047c9b1709fbe0c510024c94a47,
0x7b9d27a001ce777279e000709b0dfe740020680e004ee65000441019536666a4cf6245d7a78a3,
0x9e860005432e849c2439ba767c9e3a0678540a392e659e80324de49a632886660e8f6244f7b7a84,
0xdc13d8aa1cac2a600139baa8610e4f8aaa200362a1a879d83a3ce56a840078436b6a870013953582,
0x3628c48f121daa99e10d93a53a1c77a91ac22a93e450e4dbc7ea505a8e03aa600276a8c3a3de4f,
0xa8aa6a1e760e8f7b78f36ede94bab4763812fda6a5c4087136e1863422feaf4005395977a913c6b4,
0x42b87b5adb9d9e14e94e88ddea470443a3853e8f3b2df0003a3dedeb6c007fb6ab5800d21b0b4c00,
0xb7c00755dea47143c438a261e0a477a3177896fe002db9d8b47804495af3001e94b9086c5a27ee28,
0x77831c6b030008f781509e2fe002df6eef3b59a1bf94e7866e9d83a3dcf33daea540229e1a697040,
0x8a10ae1f037853a53a2377a91c110e8e14fa3cec428009d83a3de4fad1365557b7621c3c6918ba94,
0xb6c40ad1a6760bfe052e001c2b4d0aaf66eba1e1428007cadfd8a31bf9bb7a52e421b168b867eed6,
0x101a608aeab361c7a5c4cc1f5b6f628c62a76ab0a88009dec18a5e9002a2a9a879ba769964b0e8f7,
0x80762b3de336d9dd1a0ad1c4873ad3c7f2f05a8e7c9f17f583a98009ba7680e6592c3a3de4f4ed57,
0xb0ec1001e4ad2c0538f777a910e28ba985432e079f246782bd002318b93251e2a93e459c84492e65,
0xa71b575f04002a5a4dd7c0c008c62a50251269e3991da08aa5b7c00150cb81e469f1e09f0000e8f7,
0x92e64b02010886c4d6a59fdda5036ca32256e9a1d5f7bd390cd57506506c002c3c0c223066830400,
0x70ad3dff2c002071b13cb6a0192e2a93c44c680081272916df1b12a95a4b1106c001e0c10c111043,
0x8a95f196e83fb469960ad1e746af4100245a62cf36f38001854f2088aa4fba0fed184492e6582b47,
0x8ff2cd064fb0e2a8213257d393fb468ba8b829f574838ca446529cecbdf16395d84b2c0004492f38,
0xd04420c36880d3b55de9713660024b9943cccf680b83b8a30d6941ae3e68ac1dad0400b6abd8c762,
0x1b19d06181a00c953b4d1637e8e96b62472a7bda80093ec38aa084c940911b19d22ea2dff81aee,
0x4f76a002bd8c7628fde067746829f57cad6cc3661133892e2a4c9408ba88748db896c0daa0823366,
0xa228aa3029a47708ff6a9d20699600c793b4d1637e8e96ba2d9ef407137d001e47794edc00082202,
0xcbc4c89230d353fd306a13000a41df735b79ec6a759c4cf365d021c3b95c52e1e13314130004ca25,
0x98304e3c4c7fd594f4f12f9f9872f5d9413027122f800131601ab4b6df4c77f4da422413000749da,
0xbe00e4a24de488668b010a10e72994be0027481a6580272c7b354ed3410e647eac0d29ae79061,
0x194f823890dc32053ece70c650037d89e8c894beda8039289379370a453aad21c1c295de057bbcbe,
0x3b06b10cd4007e61ca5dd758250be1cabe00077dd66dd600013ab014e10e72996d36ed08709c0,
0x4fa358b1106d8a90011f2a5373e8a6660a6001162a5686f9102a400621564591f0011f4512354914,
0xbbef401f35ccf2a739432a5ac29a0928103c626c219cb7254501c002995a4f8fa29800450a656b3a,
0x2180001ddf3a6504fdca1ab4dd3007001b71a93f8c2909edd671365d00f10e289a2d4b0a02925f15,
0xa3807a228aa322d0a690d01df01c008940701c005691f25c00115c4a2e508b5df9ec45001d786f65,
0xc12749138f9a206996009cb1e4ed3491443089fad29ae2184501d3d872f8a22978b560a3c07001ff,
0xa213f7286ad374c1a8001124b2d19dd1a0ad1df57cad6cc1a16bc63d474fd60be888657923f9836a,
0xe2890a6ef7e45724e2187268a542228000791028fe60911ff7830421a219a022a4d60942908b630,
0x9c86a116c02824b2649c4fc6a00196685af6c1aed1b478886399672d286a4ea75b00994fce98c340,
0xa3293895d651f4b3a960208007fc039289379370a44564e838a261c0a695bbc5728000b4f4a6ba03,
0x8a658a9e5936488a4e7b75dc45828f29800888a0bbb677ead3d29ae1aa039ca008a64ba40d90c082,
0xc57680b82dcaaef734a4cf0a4001ff280039289379370a44564eb788729528000b4dae80e009ca4b,
0x911e0c12219a022a4dd7582908b6888944c114004eac0538994fce98c09c92e90d037d0e016a2627,
0x55de97104c001fab4f4a6ba0680e720bc452093454e29712909eddf1140029934114a47906140a60,
0x4ea698e492cb09200208409049a4be0023984c03928a9002078064b9584429000780ea934820013b,
0x791024b4f49124ea963d76a5c40c00ba2da27d03002073a93c3e80081e0192ec2110ea000037924a,
0x4080324f719d62140c002a53a7910200e44d764e83a21685a58d910002c211043992bf089032a53a,
0x4e9029fd9ed3b4f8319499f548d103002e88210299e499a62199a320dada4400040c3699910ba208,
0xab2cb024f80052f1946c7353537001f8451230025cb3de347c001f462bbd140026e9c903440a9,
0xa7b714ce228d994d3c3a9da1e8ef50a951f3c07da479848d37757130369537d4d4fb1f014a2ca53e,
0x4b51fafc434b40000c937924a8d19ed3f5465145002084080324ddb92a649a2341c1958864b69354,
0x639c280d3e000a94e93e5175f83b4f6859e790f49da44d764e8da3d69634886669a036302c2a9444,
0x9da563dde36f15a001e476e6867b4f65621652ecd522055800820fed1b474fb7f862d360e0354800,
0x36e4ee1a791f881880013a9a582dce3288668b6b9395a9e76968001569a5828ca2199ada0db93,
0x20800c9376070a5eb886d5a001034b55200c939295a1c168791db40a6865621dc588b0ada27d52,
0x429680019e6f34f78f5165256d2349d504492f4b99505709ac001e476d56992726f0aa10de395968,
0xd1d687f1b68198380df1c7968001c2b4f7f6d80000c93929d85a269a1a32886669a26b5e6726b12e,
0x9ba726f80324d4592a69762219a17972400d7e0ed3da1679e19135d93a363ae66696216f8003fb46,
0x79800944a4958a98884492e5c8f627a32694ce255150cd3d5468b928be8b7e2edbbc3ca34b072c00,
0xacf8c9922108c22b42180000324e4a8d1a4d523672dee7990c516694ea3d8861c8e6b082400d39e6,
0x290230023987135ace25a3227ac38f08c23001e4dc2914ea758e6364d65166625a2a8c7a21c0a666,
0x85a0e68423d3a0c08c0067a189135d8d9a58d0234e93d938f49da3d886669a0c0a7aa5111e020a5c,
0x38e8da81ea4b259bec3c4b00000e4483a196859695d3d8da0c112396678f976348723dac0c000209,
0xd3ed6e4a2c0013a9a61c8f621ac2090020e865a165a794f5598da0c432396659e8d21cdc291a645e,
0x2a4404d9a68791708b14c041c2a32606008cb423000c04b09392a34d522c431454ea098e6350034e,
0x81e358580324e4a7ba34d522c4319e515947866e9da69d42328f62199a687c9f5b5a4d9703a18cf7,
0xa6e3645f4fe49947f9a28cb71d6836e4e76202ee45c004319e515e19ba69a8c408f5ea9711700023,
0x112398738f976b08f635001d8791e19ba9be06a3101397aa5c2a63d506350000324e4a7623469354,
0xa6f81a8c404e54d7a8802a622e365cbdd36504f699a25c585516af4be83e0f8008d9998d23595e52,
0x265256d36ee0d8fe60002ef18f16856f006012cca490016159cf28fc00e5a15ccaee0605a001d8,
0xc3570088f217f72cc81a04a8ed1726869f1b554971e670007e89eaa1f800a32491d649000442f0bc,
0x1ca49bbd5538cb1a468ecc41299c004da608fe491d622b1667a4716de267001de16824378390ce64,
0xbb432a247589c2999aaa6543e0028cbbc75c5819dde8e1d4002f24b996d36ee0d1fa8c99ca97e6c5,
0x6417a3872002279353276a648968ae30291c8000f99942ea399d41544a97e5dea4539b14e31c955,
0x99a68b14630e9da16a9196778bbdf99807500141544a97e5dea45393cec51ca8c8953288266de2ef,
0x99d393cc7589e4d7a1da9a1996547e0f800a307589475000a986f65dc9d808aaf99c004e5323ce20,
0x82539515f0479a24f7601c80045e0e865a165b4682b47831f54319e7f23591de47866e9da820f872,
0x72c72002070f8c04b09392a34692361c8a94e93d515db99268479a28854d4cd128be8b52cd70f800,
0x34e8300324e4a8d1a41c8720010c67945790f49da5a6fa0140d2d1d400d3a0c00c93929e6d5236,
0x1f800a6ea31024b7aa0195a5c0e6648f579a09030000324e4a516344e9a4d51e176236a8dcb7a8c0,
0x1f8001f8f71908199af7bc19592e2525665b4dbb835613c9e25eb05941ca190004d8bc92c7e98249,
0x8c0079218505e1725fc9d87e1910386f65a0a348d999190007619942e3619282190003aa0192c40,
0xf80008c3e4f1582a4724319e3020ed7da1d434688a0ad1c649125293a361d5994ea21999be9d8f7,
0x1d40036765acce81c8000fa668859942e238a270bbe049cb1e02eb608ab97fc81bc0640003a3de57,
0x1121995c640034e830c0002769f0a9000649744495dff39a8ea46ee058816661c1ca72c7e0474b36,
0x4f6577e4440e43a992669778f6650b88e289c2ef81272c782202eb90e4004e94e84df91935e97475,
0x1d4009bb1e191ff3def6c581319000ad159e331617a8db003404e8bbc43c10a4b190009135d190f4,
0xd96a03a10b001ffbd813c583a05438a26ee0a481da2ef6642d92e1c1c90300232190640027090dea,
0xb0c409b8340db1651400812651d4fed1a0ad1df29e92d001e026d0b6961c45c0088c78a24b92e400,
0x5853c945175840084e01ba0cb3f9f2def1e192ec8c6de6843a99a2289c0bbbd610004410a4fa2e2b,
0x1900072539ba0f38d2a072c007cb1e6fb62972536843ca26270b6ef0540b999c9001e075ea06f800,
0xd1a0ad1db6584009ba7226da587365586077f8cb659cb84ee87cb1e192ec8c5a189e22bbc1502e66,
0x811cb6fa516f8008cab4999a588618001fed4596d3f46829999d21c4b234d8aa0781cb00213804fe,
0xd8aa0501e34b0004f139b14f372c0026da5873656f8544f13981dfe3cd96d1aa082a349d1be0012d,
0x9450b871a58ac8da26ed0b4640036542ce878eb3ab82242c007fb5165b4fd1a0a666748712c8d231,
0xd1df26d87b8189464c8d003704e959a45f938c5ea368e5164bda8b91926558618b41be72d2d8112c,
0xa3aeeddc304b000858fed1a0ad1df27d5b6cc2069960392c441024f1310b0013c85a045a4fed1a0a,
0x6661c7a1d8ab12c002238a2edbbc3ca34b12c40092e591119593e669a1d28addae05d8a7c22c7c0e,
0x82b474b1414d89e763818d1b6b9a654b0007e52c995b6300238c7624ca3b8ba8b554e3a45de544b1,
0x505368c89e886660ea4f8a8233fb4682b476da6592ecd100d96992d0008d81d0b1513972cf367746,
0x84cfed1a0ad1db69964b111951024f9a22b8a961a7db5088bfba90b001d8871a6a6f652feea58400,
0x1900084d616f8008107e8064b1522a93c441f8003fb4682b476da0680d934ee125840081d0b1512d
]

private def ch_4_1 : List Nat := [
0x7392c000fed1a0ad1db642c0011040364bca4cbc000647866e8152c42c7e6f92d1d4fed1a0ad1e84,
0x72d2d0024b9950b838c01d42385996d8a317aaaa0ea4f8a9394c9d28ba8b0e03ca472177846ce54a,
0x364bc93e66a4d41545d877a91a7c38a248a4b4fe5850bd19f581a031333074199cec782280084e16,
0xbc0bc001f2def1ed474f40c8d002041f93c22800192797866e8168222a071f88d190004b04465440,
0x2100004c09c452c0035069d9421354551d789646210004f2512374e7819b665d78736540c0020623,
0x40e138064b1124fbba2b0a830da28c6971510a89871d50bb65c81cf4b31e211586090021000211f2,
0xa45f9bd8bc40e133f9f2def1ed474f6661c757654b1030020722a6e9c9e1dc13a53a75a45f9bd8bc,
0x6544093e66bb9e93dc30a3141545f977a9105c38a26ef731ad88a254d52d0026e9c9e1dc13a53a75,
0x8dc162f135501a58ba8b74a1c0e31f1caaa40c003f90bd1a0ad1df281a6580ed792e841ed3b55c44,
0x9bae87850300023d8a318aa4f7a8440eaaa4b40040d2d8387508e1665b628c7704ea75a45ea7e613,
0x93e66bba2a3dc3068541546227e5dea46ef05dad0026eba1e15840040c544f12d3f90b82a0660e03,
0xddde1190009ba72585e1def67dc13a53a75d474f7e6f62f1997561c4b3656d800996d792f4811195,
0xa388440e193f90bd1a0ad1df581a846da6580dad92d3bb98446544093e6684aee13030cc1f24e53e,
0x93e668484c8ac38a268b4f984606c00a68c7c87b7fe8ea9b30b5da16b9f5894cf5e884000647fe08,
0x11103002052102384f628c5ea4ca2ea2c3899aaa65484000fe42f4682b4781a6580e4b4ec4465440,
0x6b4008220256658a9ce35e80084d0308e0880959962a738d03003628c5ea4ca2ea2c38b1eaa0ca4f,
0x7fef604f160d83820815a26450a62bbbec0de043a9eee0b7686b40093159870e317a8dd954592dc9,
0x6da66c5813bd6f602dffd964c871be000360e015a26450a62abbda1889b60017a3fae8dedf2c79ad,
0x93e2b8aa9e29086a1d82e32641adbe000849c9be6f8008220292d595168d17945000feba37b7cb1e,
0x38d597fe8e7243805f78a26ef0a5de00266e326408aa58806b501c9002136fa0722a019ca4b110d9,
0x9b97a6c561dec84000649d8a9787704ea75a45f9515be7788440e726b4640020722a724f251782c9,
0x5f4e326d176bc78a24d30dec00dc0040e6e787704e884a448400205145b17093c81ad7a39fe40c00,
0x1e2898a2ee10b68210002120722a6e9c93c945e17cb7bdc13a53a75a471e73dfacbb2f605d228540,
0xdc13a53a75a462b73da22118e7c5fac7884001f2def1ecbb2f6bdfa2762a60646285d255d7d629fd,
0xdc009b9e132d3a26d8ededb180b6f92daf1124f8a8e3001f17eb1e26c0081c8a8066e92de11124f,
0x6c60680ed7a39837f864001e41910cd3b4682e0c82b4733837210e3814516c5c281a03b5e8e60dfe,
0x1322a7fe8e702eeb5e290c348cfda17f2224faef7c81505f28210004334ed1a0b8320ad1cce70851,
0x38c542a6163d13a2100008e2a38c003f90bd1a0ad1e069960392e844ee5a111951024f99a127e657,
0x8e3d6eec98ba8b500320f29174b21cbf25119ce7e95e3794c5b9e271e62118001f8642121394a54,
0x71dc352545001e27714c45c0081ad740c0094a4e9525a4e9ff8668e994613d27694535b4ca97820d,
0x18725c7dfa3ba8d1083c93eaa917931840040d45a45bb3b85c5f4ee000420f24b0f00040dbb45e62,
0x382c7586763983a95d61001df3a6625c9c3584003ba8e40d45a45bb1785c5f545001ff7f5843b800,
0xa478c2e6c0564f42e40008e31d89404c9d278e2ea2f2f738615394580dbb586910e266aa99518400,
0x13032000a99c2430e5e368681500a334c9192e669778f6669c88e28bbc0b2e615bc01804b320e400,
0xe3e1cac032002167c846251f90e42318631d8ad35013281a6580e4b78e2ea2ea71104010a4f0cb21,
0xa2e2e1180081c8a0e4000c8544f13908e31867624ca5794a3b8ba8b110db92e647e555975da2c599,
0xc8610010b4fa069964b7c87b6113ba9c446544093e66cbdffbb9e973830a31c3632253829168438,
0x7fdf21ef30bb9a17d430a3135894610024d5013278e70677477486142e0680d3b11a1211800838c0,
0xa24420e3210c8001186111800838c065832d1c32000fe42f4781a6580e4ba10441024f8c657b684c,
0xd3b503fb5f118000c90b81a6580e4b4ed57968446544093e6695de9131ffa39c7119fccfe29681cc,
0xda3153fc2e5332a70dcd9de5f8a461001f27c55db2e001180081644d74840e46411b46828320c800,
0x228008a6907354f518cf332c0298f4228008962e684840013b55e0092e5a1124f84a577feee0c02f,
0x25000110d993e577feee0c02fa3368c5442a2c2eca8844d5327d631cc1ae2708a4d3003329375d60,
0xd83ed98b90024f95dffa3aee29a3150132d068b8b8a6001a125036054450f8a600266aab8f881b5,
0xa313462f6810a8b2113257231461ae4fc9c2280092e5d801667d730298b9250360f807298008c6aa,
0x4410a577feee0c3681080098d0b81846c79fcba37b780617e8a61108a95df97fee64eaee80030,
0x3ac360fa450f0a610e64089daa9619949597e4b166621872b02280095dff866ee4f36830628664a6,
0xd83e01ea501c008aa31916aa0d8b10021338e5429800228c008f628c5404c9e38ba8b10a4b976aa,
0xd83e1a8c1cc1f51a8001124b976658026e9c93b10e647c49b08b1ed21fcd474fba19e780862c494,
0x76664264b1002298b5342500092e5d996009ba724ed347c49bc7b487f3516874fba19e78086251b5,
0x2c6e87f31e7c53b55e0096a1270094cfe7771cb1001f2dec86c7861ca9fa6b89c2529077dcd6dd4f,
0xbb86a0c0b178c490c90367b4fd235101c009ba72782e85356812449001bc0ca6e9c842a2c2fc542e,
0x1a8000d834c5849002633f90bd1a0ad1e0601c5432e849b9f267b4f1ef5101c0001e4f95e2a7fe8e,
0x5369575031c4007000542a64678215c8049a4dd766e9e7cb7b7389dc7b51d3d47541fc678d03d2c0,
0x1e071fa019ba7292c42a2cd91124f95dffbb82f0c315da02e1aa2a2929e21a1bb0958125001a215,
0x7fe8e3a21dbba930bc30a30360d266c5768894841b8216eb7bd3940c4f12315a9401d45bc5e08400,
0x99b8f881a50409e502287fdda9904393eee0bf68c543c06e891d312510780d000110423668b95e9e,
0x257a4dff08a649a2ee0d78f0bda5c109e8a0813af68c55c90f01ba2474c49441e05e000360d049,
0xccc3b06b0f1a00066db52162199836b046c178003a21dd94349145e10e641ad4088266df0ebc6834,
0xa45f9234210002192e5d0d0210034ed3f7bd445e0005e3a21d0d28bd946893c43992bc1ac340003c,
0x9ba724f135945e01799e086318ba8b5004226a64974221aea566c3e999f2e3f1e041fc3d14e4e8e6,
0x80e4b67b4f4ed571104093f5195de9d21ffa39c7084009ba72228461859ed3c9bd47480d00081c39,
0x3d14e4e8e6a45f923442000390c8fed199ed3e0ad1df2d447b0d000084fe42f4682b47818340ca65,
0xdf0616661c8864e01c00206ee10e641ad627e4bc184007c842c79fc1080095c101103a99b8f04000,
0x7f49a9916655c6b71277b521a0840001c21150a90d26e9c85e32d9e81e51780107fcf41099b3a365,
0x98b0c718340016262dd286b2f9f9ce70d8c18400599576f5c488e77b461a0d000110723649dbb940,
0x6b35747130f01ebf70771861003566ff5720efd04f1639834819fdbb84399022acc612f1f74e1d9,
0x5019134e45185fd55dbd712b718400a38bc7dd6634a0618662aa5d93769a1840071d4970dc5c772f,
0xa338f0d0e8d94615889a76a640840088c0d1864fbb9fd59957131bd3368b6d0ca1840010e640886b,
0x7831e6bf920d010085f6cc010000a9b7e4f8c44399140089daa9434000813d02192e5d0fa28ac666,
0xe39fea384493c30da1c78a83ca2e7770094084000410b6c606ded3bb2e000400081d3c4d6517cb7b,
0x5460d8e8a9fd7cdafa78fabbb1e4721b0da660c365bbc0b0f80042ccb6c606ded3b55d838024b,
0x110d993e2395df60f9f2def1ecc1af8a89d2a481bb9fd4ed57131c40da669de29a75bd87e2864810,
0xc215a4413bbc17c586a00157131c40da669dee38a628a75bd184000ca6e9c89b0402181e0192e5a,
0x81c398066e92c9b968443664f88e570f9f67cb7bc7b306be2a274a9919e0704d27dc617f68ebbaf6,
0x5022126a646e06b1d00098db16f37b78d391b0000e4641a800084391aa72084001926e26c2108400,
0x1c0055d937db30131c41104392e778022998abe7887e001fd3caf653013393161e0000d8d399ae3,
0x81d3c945f2dede0c79af0d1c1349f71d2451f9fd3c8785303a054e4a46ee0e2890aeefda2230b65a,
0xe3c22696b988e2802eef084002a43408c10000074334ed3f4668a0b82b47338100846a9ba7226c6c,
0x82b47084cb2988a01c0081c2180613968210013c945f278216c781010a579484410c3a992667e65d,
0x825e17b9d8a8c320024d90e3108c32000373019e0840000e44d7407838c04319ed44329ba72d4346,
0x9ad4e269ec54032000320d19e79a43d882308c00790754b6768e5e14e83400032799e8679e41d5ea,
0x9453c799ee7819e041e49a62199ab43dc100020192c443664f38c54919ee799e8b319ea7a2b7909d,
0x4b3d08c00790377866924e4a8ca2199a689aeb40d82210cf7c0c210002124e4a08e070e66e9c832,
0x88669595339b5db74e641ba4b8783a93f2f738238be8b1a023001a26be26a2a8c2682b0a691bb818,
0xbbc290d000d51d7d961ce214058a209a1db0c80024f5475f6587023e214058a209a1db08c002a77c,
0xa322f89d33b8e2b0da450c8008c5402686b99042002e062cdea45f7385577f6f604f1605438de289,
0x899fd5204c73f2e1ac008ca2b93eab0e86a0006b9904326a4f6be2b108000c9b8109af6863289688,
0x5006e1a9a26be231d2ed1aeab1e22855d937db30131c46f443992b70886a000150eaef8a02bbdeee,
0x2a4d27dc341add71ab7c08c00d51b81ac0075c6a1a8005a4347d94c527302872f739cf6303400042,
0x274365407873861cb832002514f135780219c59ed3b4fd185e82b477cb7be4b1e08e0b339c126c32,
0xdedaf8a8a9918320c80017b51d209b639d07f31e0d000688ce88c9b0f8d27cb7b75df7c79af10a93,
0x220786d157869c4a1432000a491a2a18400150ea8a84200266dc6210f80082dc10d1a233a2326c3e,
0xd185e82b477cb7bc7b921add721b65a4ca90da661bae38ca2124e9f82c327d8ce706a8cc09b349f7,
0x67b4ed3f4682e0ad1c343389b60d8e7f5d0bb82f0c368c55000b94dca9ce1a800780219c59ed3b4f,
0x7769176e683c195886ec0c80081c399ba7208e0192c443664f18432560420d86a24e4a0f82300037,
0xeb939d91fbb1bc8cabd7846a000420c9bc0c80093e45e4c61001e49a632b6e76a1c42001e353686,
0x74ddb991b1c7cdc1813d534271b000a606b76185b6a32372d01ac00a6e9286c6b0022a8c64f18444,
0x1b0009c83295844e4e5c1ac6cb69d076168a6db18826876e869ac60c7ca2017301ac008ca2bb4156,
0x6f06e00269bb1e43d9bc1d0008ca2b506ec790f66f06e00158b0a560da6e0c8320026476e699ae32,
0x6c5957e2ec881a4452221d4008ca219a2da089d8a4c74000361027692e651b8748866876e86428f3,
0x6f1b1655f8bb22069114888750006110c321d66eba0367629bd961b0c8001b8749a5e476d569a1bc,
0x8866876e861b958109ac4306b6f03200078e4c6e93c6e002da7629b86cbfa5c7800269791db55a68,
0x8a436998d970255a76328ac6db22e238517a44320020326c343386b000939283e1a86c0ca721d632,
0xdedb11ac00150320dd0b9c59ed3e0682c6b60d8e4ed577d5d08024bcc04493dc41322a9dc409ba72,
0xc7c21001f5b5b306c751d3d9e42a069960392c441024f1306b0003767b4f82c6b1907bd446400034,
0x21a561580042adbbce7681a6580e4b784361124fb0d4edc29113256cb821c0dcf432ea15a8e74816,
0x679bcd3c566c5a27ee281b4440ea762d02100256781e39da78ba85a5c72773c6d001ac652ead5043,
0x84006c5fbc945674c5600018a3aee05a910ae151ac009a46d8ca2868856000758ca219a1db1ac21,
0x9c091bf86a000212a68432e439c03a67b4f9e1e35428128cf692e65b4dc21ac56d459441749d534b,
0x9286c0f86a0866e9cb1edeccb6c45e679e478669ad13adc291886683de1c6d82215e95084001aa43,
0x2828e75438a2429a330e0c8441964b0c80093eee315ba895357d6d6d9f30130450c8000c9f219093,
0xd4594d23497ef54e0f4b70905114004319e792849a632884639a10a81aa20d882786c1ad14edc291,
0xbb816a442a0ac26c5432001e4a12698ca2142a68178001103a9d8b4b25bc6ede47852b4e8570005e,
0xa46a2dc1e10c8002448f5004500032d3c456c77bd22d67ec5194783e1d6615c5e6f1e015a760628e,
0x24e4a761e1ddb81e2051001f2190939286c0f832116706f2317905e501329a6063428b8ca219a038,
0x70f2f178006c75115c00790379a4939286c8ca219a05e4b85600231d893278e2ea2dbc0e2910df70,
0x9c59e6f34f78cf39da5994c3615f487f85e742da57e2b14400cc3267e95d801c2796617117c524a2,
0x3fb4682b47084321513c4e5f5144560dc939283e01c009c59e6f34f78c57965ab24c3e1580014456,
0xd19d082f47c783439cce4d85326c716e0676c821000939283e04000004028fa419235bd700704023,
0x185548340034f73f51e496bd53868826876c32000a20173008c000de088166e9c8596359cd3b4f,
0x1103a10e769ca5c08f2fc7c606847a1f68cc56251cc32430345685b5ee209a21e3f0bdc4afc05032,
0x5343e61582408709c9db9a195b3c9188188a7ada3703e001d809caa8c5793443e001e323ceda4656,
0x60d1f995f4b4f297f4a2c7c606847da3225c08141455a16d7b88268878bdc481400185b689f14400,
0x5000b08510f80056ae50ea4f8aac2b78369b8980c8000f9e323ced0ca567c4440eb9310e4b9da72,
0xfa31d8a2a93c619c8440ea4bb3ea5995d235a8b86ed36ef1f8baa6a469517d4773b2f7c54c4e0de,
0x2bd0c73c530035469222bb5f82950cd3f92144008c62a93c61110dbb3c3e0015805032616e11c036,
0x9dae13cc5600044e4c4392eda8cb6e27e689a53d5662b35cf9a2e8d8bd483e0518825cb3dd2c7f2b,
0xcaf61431ce65c57000560dada8ca2b9a53d4cf808be8b0e03c35f215f8a2c7f61430ab2caf215800,
0x600f87bd1ac730746053001029c99592ecf8836d692da89e8c8ae254ce2fa2c380f0d7c854b010fb,
0x5368676e68884574f5598aeda0db6d9ba76b859592ce5a46cf972653e438a2c3f9e1ce0d5f1c818e,
0x10a86a1e763deb47605686cbfa5c420003ae4e76249e115c00a6f810d8560014d09c270005393c56,
0x50270034e43350659947e062d56ef889a7d5c5e0005686e97a58bf15c00792698ca219a05793e2a,
0x1d809e31d8a2a0f8610c8d178c270002715c3278e561139310d1fa6e209a1db9a632db05ed1b47,
0x18510b6a2b4f4140034614c34001580d10cd3b46d1c14050008c62a0fa4f1844447d9dd1b4705032,
0xb85e49a6b43dc1f002daaea2b07c00108270c8140d34e43350659947e1fea3b54bd84d07e6e9c836,
0x789175332073432001e1a866eb159dd1b74997476bdbbb4d087018b220270009657e4d78c1f0da76,
0x1080070dc5c743e002e00cb7e0c8009ba720d8431d03400374995a16bdbbb4e25570fcbf126c2ded,
0x530738f1e2cdc27001cd0fb20b61dc8a66f134007018b8a44223970a003e108009bdc60fb375a873,
0xdb28c09c34dd265659a16bf466c3478955c3f2fc0c8f31ea76c5436a4c431092656f0b7b44d5a946,
0xe5388d66acb4a00869bb9ce42788320001f7637615b7ae224d9665388268c51db2fdd59a6978c81a,
0x9e31d884536e4f4c99dd1a2ea2c480e03c35b21529cecbdf15757c7103257d8e5f90f0500076376,
0xe1f250627677e42956290c80045e428e229b66550d8409daeb3d42700054084939286c040144f139,
0x4ecd24e27617c36c7ec3b652040a691080070dc75b8340003245c279ba420da388a6d90c8007eb67,
0xccc36b0d023ed4e0c8004ec4c8024b0da6e10042001bbb4c340c963240427e8e99db67c94180c800,
0x9daeb3a4420025577e76062ee0a82b09b151340081a039c9661ca4b80042000db0ca0610a039ba72,
0xeac30da6e1024b995bbb4cd20d02709c00ace973a053000426eed30d1fae1f25599863284d1103a,
0xdc02793c3ae4cdbb947027c53aee1c09c000f28dc8427e513a8866876c270021c8ac32108531c2e5,
0x9a5da886b0158000e8db9d9e1b9470a9453e221c1080093c3ae4cdb9da927861cb97881c2a50c800,
0x955177e84dc944d001691c10492ea5a4c369ba656eed30d2eb240f5955177e84dc94570021cdd696,
0x597888866815df513436a4c229cb1fdac0e03312c9af204c0c0026e9db6392e656eed30d2eb240f5,
0x9354078c0e00270674218c762d1df224c6c041404c8488ba8bcbc3835a9173827760320f28d10856,
0x75e1ba5832001d878692b961b1c2a50c80009e70677460840c9280c0000e24631040cb9ba0509c00,
0x674218c7628aa4f7c89392810184440eb939d86cb3f381232f739478ba8b0e2910cb70b9470a95da,
0x870b6879334da219a0700828da4c5233577080007cafe13400d390cd41941200032de0d884200270,
0x9ba7681493928101b0910ea4f23e2a22550a0643321dda4438a2c351374e1210cd51d775294c4710,
0xd384843196d51f87edd775332d97118721e4cd368c8f7c70a7a3aee05c87bbdba308320000c0c842,
0x9a26a76ec39a5041000078e78540420024378d50a05dda446b0e289a2c290a035c54327ca780c800,
0x880380f354693218880448f1fe4b4f430182aef219400a79d786e971900095a5c3d85700040d8d95,
0x6873d1f7961b400b793d2606a0007008a68b7a21e026919c0019070b7a328ae694cddbe02688be8b,
0xa38170d2efa0df7044717eb87252dc0d000b10d21c4007e062bbc6e0006d7ef32168120aeee1b400,
0x5c46da45d53c3145504e1b800d1b477ca78b4d713ec6da47270e0f0a268b73d0cd0c290b46ecf4a7,
0x9e032000f6196811ac67a79d7a5e938706a40a6988434659f818af51b9dd75291c50f0139540d000,
0x9c8be36693699d88ad3d0d0009ba7681493928101b03a93c4092e6515de30d03247d5021b54121f2,
0x14c6287281589020c8005a6de8ac650029e14e209a21c76d621880032c2124e4a040362d04493c40,
0x5e910981e0015c4e8a8760acbd37c9b8fc194000d26e9d8328140e24e4a040f60ea4f945e319470,
0x755afc5065076f4054b3d9c650000902b32d9ca7194001961ca5dd8539d5c530e0241ebd019a3aee,
0x7018b8ac6e00387130e977e5b71153a3c6a0132fc95c317d4f1a800a2f068b46a0026953a3288668,
0x6cdd72ee4d19400b8165df888881056cc750022b595338822fa2f540122c4331f2ac71001382391d,
0x826774682b477c9f5b59bbb4f30195e476e688846a7e8151306e7def51c5af1d61ca5488e6505,
0x9a5db1bac36bdd8d90fc2a2f41c4008ac714cef28bc6e00014dd20a6586500070a4dd81953907c1f,
0x23991ba54c4e03e438c70bb171f800a8399de291415276cd492dc7b002f4bd4fc4d9552947800221,
0x761e11e0a84d955870a51ee27971401581f002ef88c7b2fc7e7010549da3a694930c3ec381c1ec00,
0x9d8a90d81f194826774682b477c9f5b59bbb4f306846a7e815131fda3aee1c66876e698cac3699af,
0xf9c37132f55c04a25fd392910a2ee0a7150b87b001c04163868c719dd577107b001fd1feee1c400,
0x128904a910a68c1f9c0415a31d953c19ca891e2a007b0009023ace53dc51f8003487b2408e532ce,
0xa32efc45537dc06021caac825000f60387f000140c99d6ef46d1df27d6d3cc07b7eb67e1c18c7f32,
0x42105b81b368f7a1c4257e8d255dc4386919551709400d9c190631fcc804a268b04a91094350a476,
0x8be8b1b8040631f07c006bc7b094902387eb394f4fdc470c88c8ae07e9e455d3a391e1c9c25001c0,
0x9b859094009ca050406c1024b9941f1fe70677461960ad1df27d6d66eed3cc0258ca2b9a53376e68,
0x1e476d029a2e0df936884c9414756ccd2241154c46e0013d4e902194008cb809a4590003782205,
0x89e8c711ca54c63000902394f4fcc77dc88b80f718d36bd61e2a314d9f32c95d504a910131b3c463,
0x701b34146e0022a15243135d71235413400195d8d946e9a5628866808863701056cda3768719369d,
0x503208085001c37364220c006265cbadd270f2f20800100be9bac30d8810032fc95c37ea731d400,
0x21dd819481b0e4b870708045321c00d9693870703664b5a60121c0000a3e9040700c8c820030019d,
0x4a93c7b83900065206c392e1c1c20114c530008724e080dd8d6734e2d48700025928101b0590d843,
0x945ee14c00004028fa419235bd700700e070e66e9c88784093928101b0590d84314dd8a4cd992e01,
0x14d7960e6486e0610e4fae2d3b9cd992dfda39c7bb9490f83b0682ec34870009330037670810013c,
0x22a7db2a2187a3b504fd7c2fc971c689f0b03517e5dbb3888d002068016723000168f389eaa22800,
0x235db506211567d24aaa6ee278feef7dc8d000803ceee535fd395571268b71e8d0f092002642ab8c,
0x8a499cf88d00277ade1a2600071dc5a354c3fc96002d3b9dc57196cc2cdf45dbb2480092c8cb4ee7,
0xbbc920024f8a9a1a6e220da66234d91bd41b21db3f6642ab8c465f0bf0abcc8928196755c98259ae,
0xda2aa6c6600266884559f56463da135222404923cd4d39449a2c6813c66bd066001bbaaa3f89df7,
0x71dc43b28dcd3971a469003530ea7d8ee3d4c88c0021386d36d508d11043d4e4b9908c76ed319861,
0x1e873c547a000362329308a649a069505f0d8a4da6e201a400884559f6f51fc6b13dbbcc9c55254c,
0x6b0d0cc000f02da248c0028b1a068001db3f5f046664d8a4dbf38c686272adc6ccb0b715175b1bb,
0x57769b4ee77dd361a666e11011e9411be211567dbd4f313eaa8c6206869b248681248a0cc8cccc2c,
0xa309c22ee2be5c4729531240026cee118000bc30c56ef09030001d8859fcd971e7c4871993911acb,
0x99b30c7a2102ef502413c58310c2ee11ad38198458049501f0545d5e5713a345202c008c5a16ba27,
0x4326e9c996d18cb82b4783c339e76a1955992d0984f6f871f91107293ecb96658a9f65b0df57c836,
0x11000110409ba720d8590c030001a6b0c2276365d921c455670cc002f8d969830000c0822050de0e,
0x8e44f000549c0cb90df2109212469e13c008aa314c849001a49029b8da56d9da22a046002068013b,
0xb5a27cc2fc118a82af1ec973299404a2c08b4c35c445a9d8b41a9bb118001c102a4e697606513e09,
0x73100ec0013da6b0c229a1d8887649a61e3f446152437b8460023b125a49029b8da56971f2689f5,
0x3f41d5231375442000549c2437c842799ee78d0c9e0913d8651b691a78f00e070564f9a37431483b,
0x55d53331c649add13c0019559872393e68dd960976e68aba217c11bd8a5c692278da8c68a2514b08,
0x888ae1080095a5c15df5e2a276edf2b5b30bf0a8d9f25cc85ae1e9106404a2c35c4406bbc8ca345c,
0xae2a33cc7f5362a690ae8884f00042763658713687a3b3f049692366884f7baa378eb54e54d5e789,
0x668e05c420005918443118369ba769946bb4c3b1087040a698863d9a25c13c65826390ec00761ee,
0x29f2d0c400de2910c424c670d754240000dc4dd50694b108182be8e10800c7f2d0128b01835bbf12,
0x201bb1707e6cd056e47155df17eb26198008b84915400a7a561c1f04f75213c004ea098e446000b2,
0x29c121fb116cc4a414ba5cc680028ebb82a0af150982ea44160e28bc7f2d74d0c434556904f8d9f5,
0x349577deef23024a36c671c367a46d001594f61c8e7523e68d1fea07c0a597227092ef1a4007eb32,
0x4ccf689e1e6ec6d7c5facc3320128b29c121fa910d7116cc6812905a5d731081a3be1f2334210800,
0x501f7c83288b306ec04a2c681b8902394f4fc827de27bbc690022b8bd331a0008d8691c11ed4acf,
0xe289a2c290d71102006a4eef0da2223024a347f72dbb7c9ee1f85ccc30854f06289c678ae909000,
0x4edfacc812022910e28b0d468c46de87b524cc24001f51a636109d8a5b6487a3b3f2f42a33204a91,
0x971d217000a7a561c1d2b7acf8f442001e476dd39a10c88424a7a561c1d2b3e27a32254d622bbdf7,
0x8144092e4a1b265b4dfd092698c8427fb92d3d0c1723d89cf607c6e6ee222408ebbd3f7dc24002cf,
0xdf1609428f71063001fd1b847102007ddbbbbc8888aa018e1c108004ed3f26e03241bb100009cb1f,
0x7f5fa4ec1e002d36ba06994442666e4ff7c582309428f7106900004a2c42b4dae81a00994449b894,
0x7a2718ed31a600078007f46e18dbb2408e53c8218c0080099100630028c89463c941e88aef25469,
0x4d0330d8330002502c25002218ca6876c22a79f57fb92d3d0c0780b1b03b07800050217c8321b330,
0x783b9a414409f20cade7d62c433300ced36ec6e18c9023a2753d3f10a291d41900206802651126e,
0x1f94f4fece209f7711c389f22bbdfa05557c9ce409000a7867078000e81993c240964a1b0301664b,
0xc7c18bb82a0ac26c5442001f58b01f43330888241ba328ac68a2e694cc04c7c182aef2090002408e,
0x18000628ebb816a442a0ac26c5418000147c8326ec24a7ade1c024002321a063000380f291c8404,
0x6926989c19a328e76dd3432ee894660a9d8c5696d90260ba9187b11cb41701af5bbca888935d9f8a,
0x7c0095935b78641c0260035469024090004275412346d1c5cb4c06018009c28190de3064001563d,
0x5346d1c5cb4c248826876c1f95ade76870190620180007ed686daf1ed3a76297ab4bfc51d52e171,
0x10818a2f1f0d4631540682b4e1210c67596d505778d1f3d90688268b79db1c286190620180001885,
0x761d7972209a1db539d5c5009076f407c001219dd511f2d2209a2c276e69a1a322fedaa4dd806000,
0x4db64557752fe69b3e21db02ac530e0282402800754b85c42a0002e3132d5c47e701274914909000,
0x3181aab8240022b18e8b4cef2010abc7c1f0001fa4c7002a328ae6976e68a58c9028006bec31e0a8,
0x7dc880fa270baefc362206aa00280076e688841f1b8902394f4fece31c827dc3e89c2ebbf15c3622,
0xb963279269028007d6d6cc1a11a9fa0544c7f68ebb80ad522c430249a6321b8902394f4fece31c82,
0x7c04676293158704d8240000a8a8456760a0500c030000634682b4705034b4df26ec0a95b031c2de,
0x6cd051296d11400b0c78760a8d90420025cb3df00ac009a4468f45b971ee0a8008aa31d88495023b,
0x125f7bdaef2ae22ab845c4d2c1494b3ef2d1f8586cd4914042001385791d124007541a52cafcb47e,
0x8b10ccc0421a81f7e9fd130450025613dee114007d7301a9fa0544c7f68e1087047a93d49d84ce1e,
0x18055d3b7a5d111d1abfd6d720310022b18e8b4f4380f0d7c854b07cfb0c41f001f22d1bb115f5,
0x6411618800159a86a879158004bd9867d071e59a1580005c11bbc55001052e97313c00129c5a904c,
0xa268b6ec351ce91c44771304f6cea411c94713445d81aa5455a345625c624c12244d7507c005fd78,
0xd84d7030006501fd3f58b0c7047b524e54d4ce2244a1e52f19312ee7f4b2c7c317c5facc042cc804,
0x24f01a760d80c4242b09354123466920ad1e3689e8cb4e251169bb085b7d41f431a274e2b18e8b,
0x7c00050347cb2f73c318825c5d1ce0d000d522ca96e51c031001090ade68c5a48d9a2373604f41f,
0x3c004334ed3dd3828344242b7981fd52317605b8b392693642d2a5946278ee227e154bbcb003e8e,
0x313c49d5128765cd573a40d002a5945548880dc4c0f2aca8c7f3201408c9808002f4bf0b003e8e,
0xa5a1e3f0087d6d6cc2fc2aca8c7f32e1c04a268b1f8358bdb3415b90341ba345055d5377e24a3c08,
0x3400c7f2f17c0f53d4c3a40f001c57366103c0077ce9985c4717095cc2329f524f40d001d87bb64
]

private def ch_4_2 : List Nat := [
0x7540f0007e6cd0503c05cc004a2c35034231604a71711b661ed8133034005314928423001fa03726,
0x3db3415b9b65c80fb190f5d5c343d000dcd813d0d000238904e2ce7ddc30fb220f415bbc2cc3719,
0xcc953a3dc529e3a5cc420000d0d03d7e9df3a732c8a6117dc353c0d0003d5305fc7c0508f300f400,
0x200d7c3524cd3d1c09fa95f5cc0420f47e6cd056e6d9729c471542020007e9df3a787d9e5b2c9c4,
0x8c1461280008dc4c7ed84a0ada38da610b2114007d1f560c420005f3b31f01423ca43d001f22d1bb,
0xca7233c1c75f04a0014c5256c0f5bb117290e0f0a2d54129c7a39febedec52d6d46845002d89bccf,
0x6ec4ab626f8c25bb39d17bcdac7d8455cada38b212800715c30f84a7117c3c2914dcfb3e13d12800,
0x257dc485204c000e017a26ef0a02cc54550015d8e53d12449001c471f2314000b608e242ce13000,
0x421144a131c570c3e141575f1fda38497def6154136011b5654b5f51104c003685f6cf3241413,
0xa268b15543bd0280d411077151cf110681ca5411001df3a40da3df0d494d4cdec73a3ac89737140d,
0x33f1f5cefa4a5255341d000383c016a2d43c7ccf745b3c244f7b01d0014f2e9b38c340d10383c017,
0xa454d0e28b7b0cf13db30d0000d1b911ccfa2f1fbe83c4a6bbd48340001107691d03980d1b911e30,
0xa343453cba6cf4c8c349d00383c289bed5450df07b35252d3d1589718930489135d41d000347c398,
0xd0474a31f0740053c11a3630d00383c289bed5450df07b35252d3d1589718930489135d4340001d,
0x35bb07731c8b322bdc305a9156411e609f2c9286e726bd8cf7d6fa4f1f8034007141d415b3d3349,
0x9d8080441d059b305800758ba96c1d0008e3568b9eccf8c14605800035c471f240440054dc672b4d,
0x7eb87058140c9bb17c8ec7c6e6cca1dba680772471c16000468d9e476c2b9a23d89e8c032250eb93,
0x5032217467c9bbd1c8eb4dfa17f87c7ca1cc3247d40571edc0d000d51a4123466534fd63477c6d3,
0x895940234fd605ba6c110581d6cc8e11e6fcbe307365b0580093c069d82a791db0ae680323d03000,
0x76cea01b38c011000344275469048d1a36d1df1b4dfae1c0c0eb939d82a791db0ae688f627a301f,
0x4240cd51a4123460eb939da36d1df10aad3791db0ae687ea3d89e8c07f87895940234fd605ba6c11,
0x660580c93928100c24b0581105032217467c9bb0d2760ea4f01816001df3a65b53dc470f2e0d000,
0xd276b4c6b7eb32e1c3c1094f240efa46dc04b670480016291c9cef7365b10800711c7c903c00272,
0x4b467c9bbd1de223ad37eb870f255048002040b92909d5048d1b470ec3b000140c885d19f26ef47,
0x266217613f538d8a2dd50ff14bd00902400814259b88132c210840024e4a0c0300024b0ec140c885,
0x80120001610c2124e4a0403092c590ec1205085d1a00994339b9f2dec9b1c1020db1e6ba69a4c15,
0x2e4a0403092d090ee72d5048d181980f477c631d8ad347c5c0adbbc7c4617dd87b834a8c0900014,
0xc7d3ce2cf67f8bf9da8e76376a5c36de818c500506b79cb45d12d4a0580020506d500b0000904881,
0x7faee201bad5c18002da1d1d89a76576f759a0c9060009c91f8163188268929db9a6868cb6c1805e,
0xd5420040300601800205096720800092c1610c610964a1641809e2a06000060369d85778e8640ade,
0x53dc30d00093c069d80a0d80a00205086720840082a14d38484319d6585402c1824d9c0dc2500354,
0x68dcaa3227972cf7683f0026976e688825c649d78eb6410800b5b49d2e3364dc027c3f0007e23b22,
0xa3e5b0d03f6ce337023227e6961cd7a2c638bd33870f9a36991443f0003f68442886329a1c06bd05,
0x114007e89b1bb83e1dbb238904fd4f8a68f20ddf77327114009ca03b4dbb7eb8754c0a0ea7677ce9,
0x9bb4b1c13f0da938c1d6a3c330035407ad68b10c116d36ba06802650cc999b8704fc36a4e305828f,
0x10800a3ddf7894f20ddcc9c470008e2404053e29a3c8377ddcc9c4000348b4daed2a06802650cc99,
0xa321c72b65a75d708a68972200cc008cda38907ca3047000478cc4268e219a224a336c971da21940,
0xfc0005012217467c832d1e700fc4318459114337e89be0f876ed53101c010847a3de77b5a31947c,
0x76c2b9a1bb89e3da301f2d2256534fd629b16c0d2ea6f6ce300fc008c76247c2b6ec463a5d87baa3,
0x9a2278f68c07e256534fd6008a6c5b0341d96de27bea4b9070034000fc0c6903ae4e768d82a3a5e4,
0xd1a03d1df1b4dfae1c3f0363147c5cbadbbc7f2f70c5f53c090000c045a40eb939da360a9e476c2b,
0xd700700c3924c370859cd3a0a044000824a1b00d000250242124e4a0403092c330ed099c819d5048,
0x5882848c5ec542d0b0c2d0c21002720651f05a312d2760283a058006eb5707400004028fa419235b,
0xa453b0e289a2e170a0291dc35b7b1555311408c213a69bbef62cc0e000f61f6de16a91408383c289,
0x774c8a453b0e28b85f100d4b606e8dc455405c4ebd40e0001d15de375f6587021039507e211751dd,
0xd38484319d65b54d540b0584318459038540600b000b47ee760389123c272244d971507e211a51d4,
0x8941f16e9b04c0e000140483203800004028fa419235bd700700c39044200364a0403092c091120a,
0x403092c091100b0383b426720651fd5048d1a318f747031a49a6d30eb939da3689e8c791db9a0b4,
0x1a4d685b0aa36791db0ae688f627a301f8941304c00004028fa419235bd700700c39044200364a,
0x90069d836018000eb939d8138c42bb3c5c118dbc7c53785585685f8e4d6a2d4c4e2caa9a9137813,
0x1090183ae4c139d80c6902a8d9e476c2b9a23d89e8c07c088940600231d882b7b8460300093c0c,
0xd22605533bbe230100027c638bd335561c3e68da645103000c7f2f17d4c7348370e5b2421f6cc08,
0xa382c15691c38de0681ca5405001e476e680c50c884080173001023a2c0c1b88e2407e4e2ce03df7,
0x28c894049a6218c8051b90ce1a2ca957b1c0040008e2407e53138b39f770c3e0d05005557bbdfd,
0xa58c90300076e698cb6c972cf76808003546900489c5cc7c089a05f76d4c9a4828ca28241a21b804,
0x415e720e426bdc57ef220580068e9a72015001495303d04c00755d45c40f00268886209a65c75f75,
0x15c004c1603c157613a538f87ac3e978040029a0543ec381a072970540075dda0540fc380f00233,
0x800d928100c24b0244402c0e9c19d6ef46d1ed39c80605012029f20eb939d804031db0226988632,
0x56970da76348712615771005001d875d3a538f87ac3e978050000100a3e90648d6f5c01c030e411,
0x500060028c0148e4e22920e73cb83e711577f6ee0bc2ec5405001c005b4b68f4968625099f5cc005,
0x1549531e2239c00225b90a3c014007103c71e8da3b307ec41a2dfd7d484c2935190080025c76886,
0x800d928100c24b0244402c0e9c19d6ef46d1ed3010431843b16414049f2031db08a6988406db28c,
0x433301b88e2414c4e0828a6279cdc40f9577f6ee0bc2ec54010000100a3e90648d6f5c01c030e411,
0xe4110800d928100c24b0244402c0e9c19d6ef46d1ed3010431843b16414049f2017546901e8b1f5,
0x100a3e90648d6f5c01c03
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1, ch_4_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1194 73 0x60000000000003400000000001ff8000000000037b0000000800000000000000000000000000131100000001103004800400001010200000040004000000021f00142c9765580000000000000000000000000000000000020000022000200000000000400200000000000000021180220c40400000c004004000000000000000000000c0004000000000044018804004000004180008800400404c011421a2012492414500412580416416010090e00008c000cc0e0ee00cc0ececcc0e00ce006ce00e4016004a100000000000040000000004050400000000000000043060580012003ab80baf390000000010031010a488000005960eee0cebc00008901de02240a28a208a9dfd9d9d9c0b2cb28a2fdddddddc00a28a28a29ddddd9d1c000000000066444440444404c092896c8249068a2802077e6cec08898888923965b6490cd65121927965964fffbbbfbfbfba000000000000000000080000000008820000008000800000000000000000000000000000000000a08008a00000000000003aa8228028ee920880202880aa01301d111311ddddc49ddc5d5dddc15c0800001c091819c409c5119d1b1310001c0000031dc104199cd1401d00380811ddbc11951dd9101119dc5451189c1dd000cc0003fffff07f5ffffffff5013
      ((Nat.shiftLeft 1 128, 0) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0xe980e6b4f99c6e534d99800033ce980e7b3f804d40153ab402660000ccba60399cd65203,
0x79f178fc8e521a7eb15cc3b14e975ec8be61b5d3c0105856b67e00a6555f33d00006653c,
0x86b439703aa8028549a3cb83c9297a8a9e350ddba9e00add745b6e7ba6912835235303c4,
0xc804c2b6bab00397038180258d896b5a9f014eaaa5cfcb6a485d6597888464bd2ab0d78f,
0xc87500156aa8dc7149c240714009cc1202d84eaaabcfcb6bfabe2eb288847a534c0da109,
0x1a59f242eb68501fbeeb80241d54aa60fb5f7f758011e84e43aa00178debf637f2623d09,
0xc788449a548000280fdf760002e3d5944427d29a44dc2e10012b7a8b24a3e906b2400194,
0x4c81e15bee1002090181b61a04db411ba9d6b1d79fd0baf9f6ea1ea0f5d2109c870adbd8,
0x4c2a25d1e44a4b4f18251aedb8f171eacf0d20987322c6872f8813d0f1721c7074221970,
0x2c9830e442e5d2eda5f6c00d0ccf2cbef3d77680046eaf6401473ed7c5a76ba3defc8e,
0xee8026075e04c001db8af752c997944ad59b9876c010eee28d7288ee801d2eda44e261dc,
0x54bcaf200329d5c1c091de401dd329d660e01cde5d2eae02fa4d260077261300027336f2,
0xe47290c3a5caf0ca190076e0b10da6f21526bcf72619b54bc9e400bcba5db4bbc802f39b,
0x4f8dc715da092ada2eb2d9c59da4891a1b6bd71680cf3c80984fafdce7033a17abcb8dc7,
0x543dd18a4790005c7a0966522004a9f6be2d3b5f6e8987ba3a024c4d2bb4b1692231ad7e,
0x4b2651ab10069de44a790005c91b3eba4e376b70922004fbc9e4003e8c28f26000b4ed74,
0x7abbb47bb82ac417410dd7702830c8021cde8463b201105da6d7bd1959cb7276b02c00b1,
0x9554db0f9a65489b2db4480332e8f76524d0e5f12311481bce4d5f169dae8f74d246daf2,
0x3a1cc8380980012c9933bc801007cd32a51b0f555256e93d9e5ef73728934a444a440131,
0x20d540130b68baca2325e43321398002602acbe464041511d0e78098002d1909004545b4,
0xb5e3c5568c8480276d5112887a5df1307cc75a1161ce263801a1079842168f233c296fb4,
0x7ba5d8e00a15265d1e1c25e8efd7bdbae81daea09a982e2715e1c7e47290d5586c261715,
0x9745a497363801252f93d9d442eb6bf29238a3a452200a9ca637529eb598f017f262e92e,
0xccf1c273f866413308aa80202fec2c9286371c611c40096539b12d63c01f34ca946f1491,
0x50de4011eaadb6e6a2905a32e2abc800e674b85cc002eb2888464bb469640a235e3e1adc,
0x7cd4ae31b7bd69c542a48e03c1ba1d768f24bf20da9c4e2de5aee186e3c522ab46963e6a,
0x70c261b6b8ec872013b6e0ae61d345771884415fb0400512aa3268d25b9eaf753e080100,
0xc6399d04c1cc434c96533d4d99d36002d1205112ae7a5cf076ba4c7ae314e82c7001aed8,
0x7aa094e6c006385521cbe3dad2086a89a1cbe212ae714e28741841aef1f91aebf7290486,
0x1192ed1a590288d78f86b41b999e5f122813e2d5721c7e416a110ce52fd32868c44348e8,
0x9e802f35394c6ea55736405c4f7b9076bb84c620ae600a15247143a3e0a3c6cb68baca22,
0xb288847a535e3e1ad06e72f891477f178fc8e5219cccc1ceede0f162530014c9ebe65353,
0x11da34b20511af1f0d68373330720cc3000e980022c6c360005a35ad8d40101553f2da2e,
0xc61ec995f7eb51e130b6de45521cbe3dad2020a8b007339802d1a5901294579000b8ef65,
0xc125d28f7425bb181dc10028f7fc3405098c0edd6dcf89800299428f1b12ef7b7076ba82,
0x6c5d6986c0045ee4f77c310e6001c0d660736c38643688fe0a0268365b92ef7360013b17,
0x86b41b9cbe23bf8af3e3f23770ce53c20a8662e08015394c6ea55736526029dc20dc3a73,
0xa4e36029d55611f96d1b955062eb2e184423b4697056bc784cd6d770c263f90494770400,
0x6bb861b1fb463c558b00490aa92c0c624f67370d949bf7a8c73e3600389fc9ac5a0dc400,
0x360012581c5c7aab6dc70a85379aa8032f8f8fc35acd0e3f22290c9ff293286873a31c00,
0x8de29c40036401f3528dd6b04381a87a876e7b86eb75d7150a8e36bf20da9c4e2d562d73,
0x5563e5d1e3a5b61a154b8bacad0e5f11ee23e2dbb21c7e4106110ce52dd0c4e00401f352,
0x1b876ea740013a930181a7554d08f3f2db0986dac5c13b2e40464e000e06ac7af9ec9c9d,
0xf5d56e006b38aa71ba9138e87b1c51e02aa7e5b45d652588ed0ac901380149c2404f600,
0x364b29cd89693a5353638e06b4348c909c00a49ee0237a1aaa48fcb6a485d6793b1c0038,
0xa906c3d6e48802a7298dd483b30b7531f0d84880003329e74c0735a6d425300a99b0013d,
0xe76bddeeee6d30014c6bb61c30d7c47f1f728b250f86ad538800f9c154a36c7000d522f9,
0x8c6aa986925ab29ad0848f321960a92c010677ed69a006bb86130b3563c2815df640b626,
0x5558ebd567e5b46efeadd7c5d65b3888476816695234163d4e531ba9075c575c33d8f9a1,
0xadb1c004b48cd2a90125802270fa08e06b47bfbfa235b488013b4280938004e9cc06809d,
0xf5b9c400a9c6ea41db73ddf0a7693d4d3a0c8072d21371002270fa08e287259dd85fd11,
0x4a0f4f30d94b5b558f3514000130adae98001c0d6872536d7ac6feadd35a109713e6a41b,
0x1b8d28725281b6bcfeafd35a109a6653206913da5a5047b3e343a0b7c6078638b2fd5892,
0xa4c968638270009c4b2955154c7284e69325a18e096007e5b45d65b3888462cd2b8a827b,
0x50a3625184b299c7a13918c01538dd49f578065ac256d283f5f6a729001c989249400142,
0x803e6a4e4c4942377831c5a2eb631802e3707bbe15e6fb38b250a277bdb77b882a0196c6,
0x8b5c5ee69ddc15e2cb5930510ae5220cfdb835001deee5e9a4002f1b8e2bf847a1c75c52,
0xe3972190acaa661024003930e2bd42063f946b17048001289043a51080200f9a939236b6,
0xd7090002d7edb9c8490eae129ae83c7c18d6c96d0b8710056ebe21c7857b0243e2523ed6,
0xdd8d6e2f00dd76fc8312002a7298dd49f551bdc592ef7786eddc71af8904235c7db8281d,
0xa8d69f5528d890014392a4d3b28b259de82e37db449007cd49c9588dc516c69355062d24,
0x51482d1216b71f91ca430f9ccc973ad0a6e976c3a906a0056aaf293180048371c18f0914,
0x7edd2e5bb063bdddb485b738fc885729e4868739992e729ba5db48378012ef07eeeddeee,
0x78e14b09a571f8dd6750c9ca40094c6ea4f97d149b10735458df8553c19ddbb29001eef0,
0x78e205b852ac9370924d49ece8037290e200178dc715fa0e105af4d714aa78d34eef70f0,
0x2d9f081d1a5b8e67483a2369b13da2000110565110008696db87b0054f1a69803cf76f0,
0x4424ef719440011b6dd79f9c87c3cab8f2007d885c98f3f03f588d000b70b7e836ef74f4,
0x7abbb49bb8c3d3081db95ba2c2dafa536a7c10b931e8007eb11a004ba9e2cf577690f35f,
0x8f482d1971287001bbdd6d5e80510e131e1d07dc8e7ac0b1d0630dd06a5b81cb48f43800,
0xb35a2422312db5ad8fcbf1f91d813c2a19cad82655a867539ac1230e00038ef512a9f4d8,
0xa93e510f778234382d7edb9c81d24e130cf47d41f5cd8351be2c1c0057c38934ebe9b120,
0x783c70a6a0046ea4f953bdedc1daea09c98c7ed7de9ae0a5af1e12b68847a00a09c6531b,
0x1108ce620d2dd4518f3dc3762dc0890b20710056f6afb72211057e37802a66979eecd200,
0xa93b9f3bbdd3d00b654e9bce2f77edb9c81daea08e200bf25d091672631f67cb68775f70,
0xdd74aa83bf090002431c50a5430e0d4e329a9c01f35272078ab5db706c3800351a6363d,
0xc63ecf96d0eebee02211db841a57c0a2eb8f3dc3762dc0890b204200401f3527207adcf7,
0x1a892a7298d8f6a557353bb75bb37bd00b65213ddfb6e72076ba821e8012ec4bf45908e4,
0x74bb4d4e38943a886a00144a69ca4438d40078415e2cb31801e8396614801ce6e1080038,
0xc96d02011d1640107300050438f38802af142171f91ca43398c66addbcca46f003bddcc9,
0x38d7c5a0d7abbb3fb81883401a7523dde081b8db89250c041c3e7306e432808086881a00,
0x4505c0190ca0434417045a41000776ef70f03f268a000a1c91251893c7ece2e370cadb69,
0x8b3bf001f04047690d0bb9cd4c96dba5da7286510380081215c0db95902193a74ba940ad,
0xac470ab5d8a3635d22b40345e58afe260e5050c624f1fb3e9c5c6eb6ed95cf778206e3bb,
0x7e5b5ef14dd9e95d0531b05868b1e802b8d5e5f1399c50e4a87b4137ca6a7007cbcea4e4,
0xc7ecf5ca40a95481ce6f8f401c72e43215954cc208000178dce15fb18b5fd1c545d29cef,
0x10e3c6000a750238580072f89cce2bcc7b439224a4f67171badafc543f9e35fdd884e2ee,
0x94d4df3521eb408c58185b45d65b388e4e929250c6fd4b1b62383d003f150fe85d7fb030,
0xb2d9e39177b548462cb9691f3188ce3354bf24a50fc7fb4ebc26ef6875212e1c84742600,
0x16bfadd5e4c127ab094a387211d350005e371c57e836316bfb0aa84c3ddfafcb6dd05c7a,
0x3e6aa311fd0b85edd63a58ce4007abbb48da8c1aabe7dc32b15e4985dd6323cb1f5cde00,
0xeb9f4bb8641b51e6f0d99cc01538dd48debb3957c5afe7edbaff74d519231a439000fb86,
0xc863e130d4c2d70cfe8b6d6e4f024b68e400803e6a5718dc59251f6b387ad5eb1bfa175f,
0x40685a91879a4b5d16ebde8787b0054d4f1ba93d501a4c675ce83c39801ee73396bc4c28,
0xe3f2367ca82a1874b93d8004c28c863e121439c01f3528d9ed4318d085ae37a7c1cc00f5,
0x3780200f9a946cf6ee6d1250775b1c70f60050c623fa16b387ad63eba0cbad4e26fb8af3,
0xa9c6e615239002827237d7c5afec29bc007dc32b15f0b39ebcf75353c6ddc6f6d3e09375,
0x378d4e4feaf615317feabddb18bb7472a46a0ebe718220056ebe7d393e6a41e0ddb8e400,
0x1c8ed85bfbdedd740f548d0f90ed76a78c411a800d0230c2da2e3d596ce2211da059a5,
0x7ac7bb3a36872f89147702f76b18282c01011e8f40035354a6a6f9a907adcf70dd746c6a,
0x4a64953493e6a51893d92cf1f171b865b0028f673349357e382d3b362e9227ba6948b3,
0x4c124c9a48c251567fb49808d093793642e139003b39070c74de006bb72451e3016b2060,
0x44a1d104c9cc0052ddbbddcbb2900273479357c5a76c2bdedd748e549f21d3454f18a8,
0x8088b97c4e64538a42e3f23948631b98a4f979d4b76ef772a192feadba5da739c5223422,
0x79b9f765129aa538e97694a473a891a8010682bc19663003a5db4b29000966aa082eae72,
0x75bab62be08bb32a720025d4ec27742b6279afed05a5bbf16c003e1c9475ce3238f80100,
0xda9cc42e3c794e1815ec270810a8448d9595b03b02a0016bf6dce70ed74a6734e2a70708,
0x3db60d119b9690c4150048a41683d802250e39a667e790038ca453549c801bb2c9cab75f,
0xbf4fe20847416c00f7b7076ba827444a20f256c8dd5602d802825b7b9e5c6722985538a9,
0x16892834906c7244d80680085c7e47290ce631ef0d5538dd487ccc2dd242a15000d4b6c2,
0x11571aa1ce5f139934a3f1629070aca6495349401f2f3a949ec967720bada55aeeb8e35f,
0x171badb13a385682350f2deff6e7c088010f1926f0f11ad8af7e2dcfbd430a4b73dc2a00,
0xb70ac0035bfc46ba24a91d03af8b7090001e5bdb9f024004a6495349401f3528c49ecf58,
0x71f913fe52c50ce67393c9e007bbc2dd71d6c58230b49370b841ca648683e001d03af8,
0x2af1c9f148af3d9dd0e8b3da2d94393c00d6213723f66b47321623b6b4e396212f631e55,
0x7c362ead3bb731e269216ef5a7b20daddc11b163d482510db4b590175944022002496d87,
0x7f56c48001155e2747c3092830f4aa6e235bae8b457528dd4e00836a7138af31f13e2d71,
0xad046a1eb73dc375d1b054004b2a088000d1112c493480962b3527c834009189d153711,
0xb73dc375dbf159069d6a496c2f869bc4d225004a6495349401f3528c49ecf58171badb13,
0x8c2c1f6d17596ce2011da05834c847f43946b01cbbc1038004271c7f041e0f0015c6a1e,
0x3c777ad77846160fb68baca2011da3211f075adac4107802f4d38b3c52587ddeb630ef,
0x4961c1fcfe803ada21c7f6216cee8b3da2d94381c002ea65944023b46423e0eb5b58820e,
0xa946ea70012d061e9b88d6eba2d2b276556203df970f78b5c40e0041b51e6077c5bae316,
0x7f1f92e5e540a576ae191c0e009fc321099078013711add745a560ead6dd167c5f01c00,
0xb095c6b11ae9583aaab71b5eef853b4f97c47abba28f1e2e933bb7d6868142885e4f1e14,
0x381c0151ac4fa012aa9d666d1ba93e814008981e77459281c00077cd4e360e87c968362,
0x89c461e9b06800140d89c461e9b05002b81ca4ca81a00a1834440a03d70384e9501c0015,
0x171badba7db2b9ee81785c77716296003e0808ed21a176f2f08a0800562af0094d4c1c00,
0x851672ac17642d7cd73d8200129a9c01f2f338549c850d762638a183b623127b259e451f,
0x6a87293cbe273229c57182085c7e47290c6373144a6724e2a707baddc21d6ea79ec59811,
0x8f8e614b0530f0c5a405000f722262c34b18d23d42c626492b805129aa41400050381b5c,
0x3b99b440e0072f89cc8a41f8af02171f91ca43399912384029aee11f91a1b21b46bb2bb4,
0x1feb80c0e1659c5c05db028000e8c6902db91da94ee66d103800b08ce91ea16d56e486a5,
0xe2b7b91ca433319a670780128ab3fda4c046849bc1e0026c85c20e001a2e5168bdf414d0,
0x6046103a4d1669ea1808327723a0880318985445ee44907c623fa470b58c9d96872f8914,
0x763ad3c18000cc4c18ce85c01c7e405400d76837397c43d93229c5d2b7b904ae5219d049,
0x167175617dc8638e158af29d086028003115e4b77950295da83000744091f4bb64af95c9,
0x75a01e0a4dabe2e7a335b6e41123427b23fca9bf20e1d747c0c94db1240b65b3b538827,
0xba48bb2f76872f88ae8a715e66eb3b7a4ea12837dd015437280a00c2bddfb748e549f353,
0x9a4a603532c549f20500016af341e81400051ec042605004e40b2905d4e8cf93854a38d8,
0x9a4100c000080a65379e74ba6039acccd93d038bc6e38afd76822d3982096223b0141b57,
0x96064100094d4df35203ce6381903802030481865a163185b46f431759e49274901c014e,
0x14ca6f3ce974c0735999b27a05258880c240382273018257ac676af9f4e9524846c0e00,
0xaf9d546a6753fe960a0002829b385101720a006d31f0a10db54678050021b0bda0200001,
0x4c4b81600ddef1dca105448f3411a878916e5e06dd2ed9fd82894a9182800e3292f08a0a,
0x862331e9f149af4a0b0026150c397111fe9aa5a25725275ec81a00a08d6e97e0da0d1d81,
0xa3c1c150682bc017ae06a38c36b5417d12a4050018aae865acbe0d0002cf2e306a398aae,
0x836eddc525e298ea0a003dc169606c20c36bcb17c245d086ac16008299776a92902c0143,
0x4c6348090046ea700a782c01313dc8aa7007cbcea40a178dc715fa0eb85a79719101774,
0xa4d086b2e8f02ea4f9a9a5deef0b7024bd0a794232b902e0a9298f2082401b4061077c94,
0x5d3aa96ff53428eb5fda7601a00ba5dc5a0c00419e09a5223912a805801adc70af290c0a,
0x46601d4119035bc73df8c42d9f04000f25206c0a96ec752781a001a87adc0e0038ca4bc,
0x4a89c09003628f2d838265324a9a49f2f3a94be3127b38b8dd6d05ef376ee523dee20c,
0x614b76f006b582bca4302802003826a492ea303400a6549d41800e3b7b9c0b0050c1008,
0x9e8140f5c6af2f892ce640f8b518a025b12d040bc6e38afd76834939cc5c75379eb81644,
0x87d064b431c0040004a8cb008000344e8b4787d0470060000405329bcf3a5d301cd6666c,
0x19b00a0700c1206d30080005329b80e6a6c0281c02060244e8b3b
]

private def chunks_5 : List Nat := List.flatten [ch_5_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 3 9 511 31 304 70 0x60000000000003400000000000078000000000007f0000000000000000020000000000000000040000000000004000000000000010000000000000000000021f00102c16a5580000000000000000000000000000000100010000011000110000000000000000000000000000001180220c40400000000000000000000000000000000100000000000000000000000000000004100011000000004c011401a2010412010000410400010000000000a00004400040000c0000800088a0000008008880088006004a00000000000004000000004001140000000000000004306000000000202002a9210208208008008018b4c8000001040a0808aa40000cd015603340a208008259dd999d9800000002095555551400000000825d99999d9c00000000000000444044440040b2000802ca00800002046644cc080808888400658440051240208049049643b2bbbaabbb30000000000000000000000000000000000000000000000000000000000000000000000000000000800020000000004000000024024000120100002000000104880080888991d1401014181800001400000018101410401104088888888000100000009180000015400014000000011110010084400000144001088548114000400003b7dc707f1f7ffdb8f501b
      ((0, Nat.shiftLeft 1 128) :: (0, Nat.shiftLeft 1 130) :: F_0) chunks_5 = true := by
  decide +kernel

private def cube_1 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((483585, 5, 26, 34, 81), [])
private def F_1 : List (Nat × Nat) := clausesOfCube cube_1

private def ch_6_0 : List Nat := [
0x918008c2436ff1e0007e26e1ec740049530845a56ce39881a21ad059aa514e05519020952c715f1c,
0x2300a8358d61e8a1a56e2989d43dc8000775e6946cbb1c649a81607e20c7c008031e0aa35919a5,
0xc88008d23a6f02a8c142143210024676de384f2014142689b18be399e27b9f1a50c61e0f03da6320,
0x1c8509bc71634c80005b71cc81f57e6196e1db78e13c8722042740f4399f31c002309d4358783d,
0x16459f215b17d45f230008e231314f9c3790fd9bee607f210031cc81f5899a58d6393e1a250b1c,
0x5a48e231314f9c33f627b96e665a54081170011727578560782388c6652e89dc345c005b17d45f24,
0xb30270c60f03e136be790f32345d6ec95695e11245c002388c4c53ea64fd64e6ab981fc9400c9117,
0x2101607ee6b21afc98008e299a21e484c2a8c010c94005a5784497800140509dd689b18be348e63d,
0xc8c005e08e2313e89ce864e659aaee2101f67ae6c9c005b9675e3192388cc61314fb15c95939966a,
0x6a2670cb236bdb6ca213790fd9bec805b27000358c23e03e396ada255b2800138c8e1368a398f40f,
0xc83270016dc82007822445db33ea0fc9b27c9c00591785e0002388c4c728001c3c9d6492c8e2313e,
0x6ce2c45cfac9b24ca327c70005b6467a72a003297a5f25b720ca400801f9975c8ca400c9de980246,
0x83e22c9b29001a26aa2fc9c002707f8f9aa4addb1c677c98005a163c7178ca72ac82007a5e087a24,
0x6f22f8e63d21c0f9f72c001bf23e30cac006b7275092b8ef295b5e384c8f14230ca400c82263e9e9,
0x832c0020a92a526565479a51083290031cca72cc820a7d64e7a71c0016d7e5e97d61178e13cad42,
0x5b720cac00ca72059b2b975bf8c23d6f138648cb9972b001e9cb1404972b84de3cac007999594654,
0x963acc40009c29bcf300007124277cbc000762005814b2f2e000200ca548801405acbcb400cae4e,
0xcc21eb2b31cc4005917745b340006e1593eccc008eaf30a3320025408017946c8b2c308801aa9038,
0x84cfc78e6ecde510cb2dcd456cdc00cb81d15b35cdc0059177457360013cba5c6cd4006bf2f8320f,
0x1af2732f83f30878399f1db9bb2dcba51cbc000c81d94739000f92fcba507380016bc932400050,
0xce6205ac16052cbcd16c5bb36cdc5ecdc00ceb341585ec5d3c4fb157aa6dbe9c6cd0005a57a45b3a,
0xceb3f0016c5bb24cd85084cfcb233c15b3e0001705a24cf400cecbf3093ecf000b9d3971b3b0032f,
0xcf73ed0167c5c6ecff154defa79efa00336c5c6ec573f4f9372fde74e6f71e34000065b21af1596b,
0x3b07f8c23eccafa9b8505ac9ccbf3114000141e384c5000167cdb36001ea79d37cdc00cde5408251,
0x3ba1ea903d14a7ccac0093b29ca4004e2686c5db9f2fa0032b6b7274e1424ad9e69e6599d9259b20,
0xb303145e7db5807bc80b9c82c9941a04ea645c0067992996ee39cec0920f8f94050995689b18d027,
0x4e4d4cac0006813a9afa0032b4cd389a2fa65654689b18be39cb1db7749c0824d696e69ed3d7821e,
0x872b0016ec932400084238864df2f0032b5b9672108ec63374fb158e0d466d49cac00c90782113c,
0x19723b5a7d01efabca79032d60013e4dcd44e5494772f0032b2132f4fac6230169aa7d06afaa9a79,
0x4cd389a195951a26c62f8d2398f72c7742093651696e64f4f27820f87a24b3031c908ecae6599f2f,
0x369b89d7200020a975bf6f23db5800c832945ed667992bb8ec501426565468a39bbda52ed3045c00,
0x5092b13b20cac16b22cb0825405320002208901f946c8cba5405f2b000dec83200005d1ae20c8c00,
0x532b003206fd4050995cb2546f239b5820cf46d945afb2130408fc84e7d03f20002308f4246f2ee,
0xcba541b5303f2134002150142a99026c4529e1000002007e548801405acbcc400cac16b22cb08254,
0x1416858d78c65175b5004cd386572c95268b586d6f2396953d1400064a659ab23c83296bf2bcc651,
0x97c21b5936250e1892a40f43906a79bf01ec70002687d87ad6001bc7163445c002f8c14f5000031c,
0x1a0b2a49c894372cbc8000caf3db2d0058d66721174ed2d6b47b34e3a99db870a0c83c2c9c9db,
0x7e5b3c8000721174b5b870a0c83f2058d9816e40b2dddc80001ecd38ea67c82c805e1e09c2b8fb20,
0xc700058e4ac9dad4ef200031c9ab2030563599c845ed683d2d70b1c0013d4db205b566415e688198,
0x8d6399aa008a02a8f9a2191dd0c56d494f82ce9ea9821cf800c7320660c116df54f536b2dad77600,
0xa906e197374f937bdc8c341ae35220b2a624e4388e82b8f878cfc00660c116df589ac8b2dad694be,
0x2c8b2f3f9c9db2420c9b81a3f2a6c906e197374faf76b8d43125ed00002a6f039e0c83c4d06b24,
0x58d6692b36c9dad69e6599d9ec5d2b1e4c9c57403701787a249c8a9bc0e783c2b8fa7709e3a0f33e,
0x41a200e0e28e9696b8278783d0e67940d396663890404727410002b09e3e09c0031cc999f400033e,
0x8fb420021eb283d09a3a9f039d080058f36c5f15d0272372c8b2c1a3f2a6a93240846e197374f937,
0x18931498bf311e7c0a5e6bb440003d05679d0c006605b2ce40b22a6a91db78c219ca9e0b3420ac31,
0x4f9372fd034e74100131498bf3110350f46003439e6f10e7450002b09e3e8eb32bc431d0e240e2a4,
0x721174b5b870a0c83f4258f419966acdb4069c73caf3d9c8fcb2ddbc925f1b821d121e0f745d18fd,
0x841ed0f1c0031ccfb415b566660c116ec81904e9966abb883c8c24c793076db83f20c9c82213800,
0x22e3a88027878180e679cf8009966acac8340166c81c845d2d4edc28320f6b47b8e9e309e1e97efc,
0x8399eca1e4d5cfd30cfc0006aa60873e20cfc19267598d34af2745e4ad040040166c81174ec7b,
0x4a0fad0400caf3db2f4184e7d0d03022e300400c03e7acfd001933f00166cdb17c573fc813b45f3f,
0x84ce778d66660b589a406f341000831926759879d06ca354274c2f33f20c39f41000850c27d3f130,
0x2363a1ed66661f9845e3d0400d06c805e1e892cc0ac27236348e8380f1300eb40bce7704aa6a9021,
0x8e87b59998305f94d9e6d080009c8d8e9361ede6599f966342003416b4d322e679f483b201787827,
0xd08004ef2045f410033fd07424f53b305e959a6e45f3f001ad22e7dd0a1e05c3db201aa98219e439,
0x3f1e3cae6ed180084e7d0d6300400f9eb440021eb28170c2c89f4fc234002344f9cc4f0032745e4a,
0x4c22669f276e08d8ef4478c8d00346660c14c22670b4600341d092b3a8e770a4a679a7bc0a923744,
0xcfe0f235add1b47d0a4a709c84b48d00198306117d5c2d1c005999830619d1800d1966660c18653d,
0x87a7305c0d8bec8b2c1aa933f5b16e26c9549937771932da418cc78cfc001bb3a1953e4dce2cfc00,
0xd200078cfcbfb2bd1800929c84b5c26e20c83c8178c4f9ca5fcfd3dbf8fccaf3f0008b1ee208e827,
0x78f4600336d0b17c573f6b7414af40679a799c79d1a0c84ce7bc0a9d22730c4358fb3f000100363d,
0x13800845f92cde384ea6087470033f660c1d19add1e117d60c45dc878e40cfc008993045dc28323b,
0x78e13a9821c7000919adc9e3b234001396b5a31c2341ecfd66660c1d1dadc9d308ecb378e13a9821,
0x7a5e64d92578e0c84dc239cea08656a99af67968bbaf0d00112a672cfc005999830747235e6494b3,
0xcd3338806ccd0005b16e15b3cd280083213708ea086a62cd63c834069e65678e7046f09c8a9d2400,
0xa8268faca0c679d30fb30943ae1b2d34004f9373c74c0033accc6c17a20d2c00708e79baf3d2b3a,
0xd0e1e8927909e3ad3b3accc5616899cdd398e199cd0005b16e1585a2653cd3800d2d6c5bb4a8e856,
0x660c18031ed182a8d5a5c78006b7278ed3b661af678fc69e6599f3604c79c5f15cd20fa934dbf81e,
0xd2b4d0019830746d24004ad30d08c1cd000c79adc9d2b4ef49205a79944d9c811a9b340871e00163,
0xd333707a389e59916939d24005b16e15b4c180fb30a1eae1390c5b29e74e00027878399e41ebfb4b,
0xcd349cdb4292b41c5db8721c28320f3f340c565f9c82104cda046a4d363a0aa3ed386eceb4b15afe,
0x9e6a40362f0bec62534d5b16e1586025537d34001bb3ad2f4d000da251362500015b334dce2d2c00,
0x8eb4dd2400660c17d5fc7234e00336d0a4a7212d97db870a0c83c2104c8109e1e9c84f9cc170e411,
0xcfafc07b3e0016c5b85ed34603ecc287943ae02b8f9b20c679d3c004c53e36f4d0034934c8b1ee20,
0xd474d182240634fc7000178bf31224ae03dd15b007b3cbc7510006ed345e1b220d40005b33ace800,
0xe61e0e400c733fc7b4e58f36d0a4a7212d97db870a0c83c2120672d26659ab3e3f07336b3ad416e,
0x721af0861bcfc0058f416bcdad024e9c9b8cf800c79ad939c87092dc7800d07346bdc293b1e00027,
0x30611696358e4f86892dcfc0058f426b52d939c8cfc00cfd30cd0c158f340033e660c12ce264f6a6,
0x6b4d31ee3ac7a0f9383909e1eb583d720179f1db36a5f4d82133e79b181e252fca901125000cfd98,
0x304be2ce6aa985508536bf1ad696358e42a3c0f88f9a2a929e708318a04e0024e86dc8bf00058f42,
0x9dedfbc01967a90a4000032d501805a8a900031864f15a4094002540825113b1c5ad6dcd33f25198,
0x76cb3a41b89e80d0429e3d0008a08e0c7284fa9e0427a2a49459e908320f2083d9de900007270ce8,
0x8e87c0e16785eb365a17001ad695b38d6398822458d780a8f83d2308f9a2660be9a88cc66434b5e0,
0xc70009cb4058d786605b20a9eb2e178f82a0ae3a878390f67ca40000c4888792c0f5ae232209f039,
0x4a4fbcd0006b87c342b3cd000c703122273b292c4b80d8d0d0095ae49ab33ef1e0022f8f80d0ae73,
0x65a518e32d1f2fe8f0b8cfc00c7a790e63a0aa3ecd2ca238339452619f1e00026cd1314b1ab33ab3,
0x4699355a386b9c90133f0033fd3a381f349cfc0064d994d34e00115565563edab505fd6674900067,
0x3d87a2409e3a0f03d0031e7933f8fb1c0aa3a9e439c7800cfe3a0e4279e6ca2202f9446a4e543,
0x45dc84ad3b6e1c283dafa41db37240b2d9858f36d01a7b5a6599f17c543dc79691634e8ce7f79290,
0x33fd263c8123e71a3a0ab3f000d46b941011c9cfc0065b4ec780058f1769e65c56f78cd93bdc00,
0x8fa340c5a2a7b4f00163c834269ed699daf4acc9d2651cba6e76e779f02a8e839d24000832db7b49,
0xbfc78d480015867c7ae5c963c71b51000b376e722a6f201406a88050003dd25988989a3ea1e0ac27,
0xc648c23b284f882790fdb21af4eed56c5a28be348f4319e49c04c054a0572df52c6351c575100167,
0x8be3d0c679270134a0050140097a0b33230725c059e38c7b520001f07651074000cb39356519a978,
0x9a8135e08cca005790050032769d3b04c0023b284f8823f5a8d48ff946c80c1afb193bb54576c5a2,
0x83c57660058980500163c834204e676792b1e4c9240e79caf02a4570019816e038b1e087b5199c1d,
0x8901d0d26a8c01003e358e43c6892b4eddb9df405e3192308eca13e20a0c2507259c9000213a434f,
0x4ee3b76db870a0c83dafc8a720f6cb043409f27a5e0398e80f2082a8fa9c85c900022680e2c7821e,
0x252f79fde425000251e47aa124c5ae250008e33f19e51cb433bfaca2e0d08f0940019816c9045d2b,
0xf40149058f41cdb4204e6599daf67b1ec5d2b327152505783c3dd2405001b870a0c83e72b59db,
0x6b9fd011c9a40003ed577f5ab3ce3e8e82aa4000791ea4c6126b8f40033905220250008ce7f79090,
0xb1892cc89000163cfb36b5b40c5e72c54dcb2c149ab1e24290240000501d88014000f48e115a4159,
0xe63a9e8988800f85c004ec906605bbf1fc76f229ca7c043400e63a9e9780aa3e03c82cd29c85ecb,
0x791ea49805002cbb18da33d36cb4003d238c81ae7f404727220023c811c6c8000bf1fc76f229f010,
0x164e45dc84b5b870a0c83c3d2421766163cdad634c7b8eb170e7159f0dccb4149ab1ec89698cc58,
0x66317d0a4ac55c84b5b870a0c206729fddc85c00241e9845f578e0c708dc001fc00dc8240005af24,
0x77131849b4cf800c81b47f4047273900169591786b6173723366315c5e170016858d785e0006b4dc,
0x7a53615464b2243001ad1ec8b8ea2037198d0a4acd9c8c5d2dc55b870a0c83f222056c5ba72c7739,
0xce8db6c34d784fbbe6b33323e0948100217cfa170016858d9816cbe1a66a944dc199a58d42a3e243,
0x92b36723174b7156e1c28320f78cfe2065109e1e97e7213e1766596c7a6a4d14105814cb8c4b1b2d,
0x9c9e30f4da97f3a3134dc75565b8d22221e1c0e49e4a8002436b4d31ec8b99e358ea20370ac66342,
0x7a7278ee1700342cdb414ad9965b1e9966a1cc83d013450413332308faeecad22928ab2a1c28320f,
0x5ba2d71ab30023e90e337a96e8b5c971a3aa4c3c7727790c00349ab879e18e2047f5c990c00d18dc,
0x39de187a6ebc1e384ca90d23ed1031cb4000772e881afce85e1593e4f2430aa3aacdea8e339be400,
0x50dc97da4f7ab4f002f7905ae72404d2400c832dcb4004b1564f11acf80071a277a8f383d6c8b5c2,
0xbde38ce6201e23e0d3390034f8e349d24007727f6bb4f8496e7ab4f0004d2a60cbc0e7134006b8d4,
0x832137085739f3accb4fcfb2dce56e771ea4c45700349ce5dc9fdae84a157861e3623ed1031d3c00,
0x15de3bfa6e70a0fbdc672e16ccfb4913400cb739bde38cfef7001dc7916cce400a19264a4fbcb400,
0x9fe864571d566126b857002338e115c75596b9fd011c915c0004d9e99667c787922651be44d9c84f,
0x66596c7a659a969505341cf2e310dbcf9313ed6e1c1089e43916af11340015d6c5a69015c0015ddc,
0xd19e98ee0045c050021766342cdb414af17d03151364a721b870a0c83e7213de33fa510f65f15ca8,
0x9aa190881d0f67d9f01c0e6f113400cbac89a86415c007e64613c00ca9e97e44d000052044d58d98,
0x1c0009f7440d2309cc101c000d231c9cc3113c005a05b135254f6266e04f78ddb8327215c556be65,
0x4953678c4dd00706e256899ad014005a04d16cbe9a8571544d001f923481002131c3489cc350c63e,
0x70c8d0031e86a0e1b850001ae6af3e138002c0c5a884d00311c4c50138055b5666606994466205e9,
0x33e2a0d45a00064d99d3a6977954001544e543470a8000502346e30a5b725c670d2e14000849f6,
0x64141118001184557c450023aa302a8f831918006e12b4c1bc8f5d894dbf7512885c00635894ddf9,
0x239116c997c44bc99e1003f568400013367af210c4257a5f001b86fd286e0000771e9a95f0018d,
0x12c4c5844b0018d79d6ebdc001e1ae9896e755ec536900021789a86002237cdb497c00725c34b95a,
0x7524c6fc4c87ebc6ce200c04c0000468dab8cd61001fa011fd72404001254b5e6775bf8884c0004a,
0x87c006258daeebe540846a207766490824d96d907f40092e57635fa001bd5cdc31f1314b4004952d,
0x905a68d5c08c02a87c008e63d69a1f91c2a87c006ba3c6adbd8befe001504dd2646af900238911c0,
0x1b9318e0008307008a1f000fd4061381000495365411a540000123887e01811ae80400bfa1f68e3c,
0xc5400c7993d3a489518d082515ba471ba7d4f906bf80064f4e4e58d40d6e91c00a7a9c03e41000fd,
0x8d23a5863e0a961001ae69a338cc007a5e34973f00265bba1fcb400751e69332a000348c00f0427a,
0x33e718f381e6d565b68f000835f57a6330020d865e958400011616ba338d42a3e644010008f320,
0x61d32c80008fdf871df800186c2d86001a06e8019100054d4c681ba629d2004440004410c4257843,
0x6fa3f711a9916420ab46001d256d8b74c02d08007c5f4005e87c400681ba911f17d1e8d040065d8a,
0x761d6581d728e09d2400d1b418ff497fe026b1ff001be71e300aa35915a4d24008be348e63d69202,
0x1d474a5575a490824d6394c4c93f61ec9284458d67a0aa302b8ae001a16ef4975342d240094253,
0x1976515e4c9245398f6466573de6a944b8c23d09349bb99d955ba575a26f1f257800c2d86c4186,
0x94253761d6580a357b0b8e63d12ea573d2f841a457800d2741575a26f2567d5e66558f9625a0830b,
0xc2c4176249b24c00fd351040011447114004c93f2ab0b00136538ab105d6502c928445104009224c,
0xb274161e860030b6faf2d2710575a0d07202bac9a18a1a1800689bc95b10001d87594e11c0010ef2,
0x85d3b8b1f269c30076d82b800689bc7ca5263f4f0014e3014c4c93f63e868c23d0aa35d27101155d,
0x924209365110e867a4ae8e63d1044510400d274f575a06eb4165f202b94c4cac963cc1646659a8a1,
0x2c951956a170585860fa1a00010ef211d8f204906959e1013d2904000133500ab11c00579d474847,
0x54400832a106e860026681813d02679cc3385c0045c779995e0008180e3b45cae0030b2a99d65c68,
0xd4400694ac94b49000ae9b188b60006e1bf544ad6f8aa896f2c81919966a03ac4bbb2d0b3319c836,
0x11c68424470000e883492ba6cd4652d4a6a9b9922b80005b31051afb8f520019899a06c9d2b2a617,
0x85c546bdb7bb05400003819981a0008e63d114409365008249951d2759354914e73c49a19512baf2,
0x250001a1a21508180e001ee35694540018f66250999d26b413996674d52453a6cb612b9babb25049,
0x758544ce52250ae6b41399667648328826ed4854002669c1929a832883522b800206038007b8d5a5,
0x538b2316a6110006b413996bb649af9b8ae9204465cbdd055504c0007414882e3058ae0002092654,
0x110001524d944139486804c006889463d335018804e6664a6a110aecb9af04c00922547484430124,
0x65151001d21515d681ba954540024d94020925d275854575a06ea552f400685bbd0854001c870928,
0x922535455d685bb28d602914054ca765ea5841cf75c0075ca3824a3002257d1a46dc00681bad0655,
0x63d33501886fe300aa35116c97585475da46812a575cf685bba94a329d6004c0020640721f400054,
0x29ea573d2f515a40fa7a0f8007d1bf722308f58c9202a8d5a0655a497155694470004704dbc2f5f4,
0x4e19ebc9a05743e0f80000c9400c009425310dd60f96015239bc9a46753a0f800685bb28c5400049,
0x5455d11c47001f400c940025094dd615160290a754ea565dcf840470004700d8c922506544363e06,
0x6921004c002040345c03001a26f20a1a04700094632489425310d8f759424e03e11e3dbc8ab0f800,
0x6f83e001976530b104007fd9d65d944c83e0004104c3e11e398f44b00d8c92253a95d673d244bd94,
0x3a2057816972bdc9c33999b8cb42d9cc481254e00c00d18017edbe12c009225010ef20f8417c5fb,
0x2a448af72d0cc2d9cc400004700e2f8d2398f43e63040934209265412d97650414c94cbc9919a998,
0xc41e976249d3e4d08041002398f4450f9d462b20c2d4c4cac9bc9919a9d810cac9341f8813053816,
0xb673120495383e000031063d12d9710003001a26f0417532a9225094df2655d863e589682010400,
0x82040002398f43e1144b62b20b25974cb0b101919aaf2250439358c03a20530162b2bd4ac332a72d,
0x629d456d8b74c0200800911ff005f80040065c4057553685bb63e506298c56d8b74c0210400681ba,
0xf80165c411009457553685bb00a4894253650a41513f580a6a95d04c2116b5a58d44c8c02a00800,
0xb933d6f014004c2116b5b35d003001f07ddfe81405c3307c3708c3b0fc270a4410f4398604c03,
0x835a70faca100270ae3e919aa10400a62870aa300284000030a342a8f9aa0be9c0f80070875a8c13,
0x3cdf689dae11c009f69c78c45000417081383ea3af03d77685a2c0aa3c0f880388e9c50e69510c00,
0x4b9433a0d44f05400229c7970b7e596984c001c656849001e17656912000200474ba9677047001c6,
0x29881122f9a046769a0e29800a3a9f44ca60017359f14c48a300201a39ea25000340d43614120400,
0x5653e4c51a2ac004b9434f19046ad7548862a4001231e5c164c5312120000122912048000a3c7a01,
0x80404001ea7656c43c005c164c53124380012404120472f400c78a312448201ae3424b505902b000,
0x9625a0815100256501c8514000e5c59f29576d2f0021e890278e83809abc45c007a9d95b91000004,
0x1fe3a879407172a776de08017b65530023e6a945ca8cdafcc79dd5170a0ca86860681104ac854c00,
0xc09436ad5e001af69d74574002f4492b0482af1d43d5b0001705ade554000526a6496f5c9530a82b,
0x9966a5772e62c006597061800010947a8498b4940019966d4d5c0002aef9340ba43960000fb3de5e,
0x2520f67a1e09da2000816d1a65d5a10010f7859e000a3438494548020559bad58bb41642ad967400,
0x33d955d2806cc2783df5835c26e8006cc5b1565670a0d15c696e000c799965a6a4d32e6c1a500004,
0x28e6f70dd70001d1762074c001f338439bf0013e4c74d469846f0000131e28d0e125ae81dbb0032a,
0x8320fa8686a8c3d0e4259f2bc048149a81a046c8800005b175c4b147e00028d10c78047d00001196,
0x6e80005005af0050008d95f1e79e4b965900825b820000f4270e6818a67c699c06f615a59dc80400,
0x1219c202ed5610a85c009760a722379719584000846326b6090003033e205d16f6cdba8e99583498,
0x8944986a99684ac001f689da1894002b31e4f93128d0e671c3202ed5608a2b0007d19e124046ee6d,
0xc4b149100083e1a2361a0010e179695d712c5240001b46b9a65d617002378ee03715a10020f85cac,
0x9c0009713e901ae998006a1b09125c0008d83a5a0013ed35b09f21a0e65800232685ad954005a575,
0xa64d04dd263229c0013e4c4c8a640031cda9de8e002328dc901edaa8ee7a0013795d26489b936d80,
0x5cab5661d88df0800133500cbbb0001255a8e8d28f82abac0070ceb9a6076a2d80012c51d1fa7c00,
0x2d6a22949fb0b0a0013b4f5aa3056fc24007518c8dc909563a0aa7a8f9d40030811068959d8c2000,
0x5a0ce1f2f97d30f001afc9abb5c89f2d4b0a8b0e001ad6cd74c34005be326630b002c2b04a1b0400,
0xa344ccf8ab679f44200426cfbc79f89804e1300085f0f43a409131e265f48384ca046a6f4a813000,
0x6e612c3c00679f40131e4384e4547881d56724d450df8000b5648b011626a3ea21100927c40b1064,
0x5f856c9c00679f47e23a011151f31ecfa075f9bdc80002aef9343100010e9131e0119e2ae818a5b4,
0x22c6427ca5b13270004ec8327340d495d3749941469c9700a360056c8000cf93e4c4ce46a576f580,
0x7d0044571e98f38001ae6a1ab4f32d00004849d5ce65600068959d81a000501455c9922d4b0836a2,
0x8c00e001ae6a13ed1800ce342c79fa28dca725c655f380000484b3974742001f4ce09b913380019e,
0x911159fc00d190e9131e170048a5dc4c52685da6881d5a067f03af002ebe971397196ecdeb60d010,
0xaf420926541ec738d63a1a1c8111c58320f4a2863f83d09c39878c77427c0ef38039f43ecf326d57,
0xa8cb8e9287f3387a73f3708b83219250f3c78a3d2400835f21120f0f52fce0006618f6224d94172,
0xd240095347d1c00d271e43b53000b527ea2d480083f4f58637d4400370447cb4f0032d6b9a88f93c,
0x4c58970e4fd5000c786796b5300349d1af943a4419f1e6d227a6dcc70db960b4900349d4e44011e1,
0x1199094e5e67b55001ea422ffd5000be75328d0e236084c75475de775c001f23a125bb822080013e,
0xd204fd4b476e283d25d7d5804785ea67a5388e0e5b1d5725ec5484f0031e28cfbd564ba9dc3d5800,
0x2407b3723a7c9c84a33813c005ca0d8dcbe1a464936517a73f22e0c84e208cca14967db10c7740b0,
0x6e1254a2163e9b80034027a86a841a2c172240dc7c9c8ce23a0aa7704412b21b8000d399e7fd444f,
0x5ca33000047aa0e7cdc9855c38320f0f5b893420a1a497459e87b390ae3e9df404952b345d70018f,
0x9365008249950687d31e3ed0ec750f81e609790a5b312637144a633731525f8b573000495283e8b5,
0xd474f5ca0d8dde949747278b0c7b56878a34387e73000082491a0445c9921a60d8cc008320f0f5b8,
0xe4493ce7c151434b93c2a5db3dd1a01d80bc19f2a4006a32d8f93c0aa3a3cdd7001d7732339358f,
0x60b38001d7c747eb2a230c1c3a6e7f0031e28d0e3ef1d1f9ae75e67b28309f7480be3ea3c2a23e3a,
0x5ca0d8df3f7a61349747d00a9011eace0fb9fe4426e1e0ae77a4ddc9fc006ba7f9fc005bb127b314,
0xb4d436adbd8bdcc0010e9131e26e1e0102b9de9377357001726486983749002339365163f51d3c3d,
0x8286926541a1f43ef4972128d01d07f198d5daec75d74566743d520ca200131e637065f96c0588a,
0x63f570020c6e24d792860c88a881d07f198c1816b4dc950dab6f62f9fc007327f8320f0f5b893650,
0x7a5252adfc00115564fab5928d5e0c6e24d3fa86741fc661885fabbc51b0c49849fdfc00233d3e4d,
0x722864a1d09fc005cb498363793651cfde983125d1cab8227f003466ba674f93164dfc5c99283637,
0x8ce8692654831151a31e06dc87e97eabd286e714d01d09cb1298f397f0009ff5737090831f26e24d,
0x9260c1a0f472128d00fed6342d19aeaecda6f1bc0027c9dc398e82ad60007f27f6618f936505c820,
0x741b8001fc011bc9ff466ba674c62770e0c6e0f4937490c889456a07f0006618f6224d5c8208ce86,
0x8de517a73f8321349747be753d00abd61b4881dba08348c00f9fc00d5cdc2420c7c9b8935c8a1928,
0x1a31e720044a3403f9d0d634277131499b42ea20892f50ca67af4730eef309c0e7f0006e172d260d,
0xaf4730eef309c0e0380083f518ce4d63ea00003d7f10e9127f6618f6224d9417208233a1a499520c,
0x6224d9417208233a1a499520c1a31e720046f128913403f9d0d634277131499b42ea20892f50ca67,
0x26c40380013dcca803d7f0a3039b89fd72d260d8de51911e9cfe0c49747be4abd4dae038006618f,
0xa3f52a880f026c40ec0003940949c85c9922d60d8dc647a73f84d2523e302c1d004352c9ea2a3c0f,
0x6ed0e911dcc7a1213c00679f4011bb8f31e3f80013a179134d26df413c00191e923e30494102c1d0,
0x28dfa125b8002209f68dd202a0f2308f9aa0c61eb2ac00be51760400804c8d2390e67c13cfe2af10,
0x6f1cc28d0e1e16813c00c7850730001390e910566c9b44f1bc001b81390e9131e961b46e00086b1e,
0xa69aa8f83413c002c1d0c3b52a9aa2aec4f0c834946308f83e0400f6aacaa3e820c64676249a2427,
0x5a23c0002aa34329443eb282b366988cc004952b762496aa3e082513643eb29fc0020c84c3b13d2b,
0x9ce87c3cfec404c002510faca918270c6898f31e9fc417627f00249b2450025bca0a7f000a343878,
0x1728dcb513f3f7f0b074352a9aa1a8abbc3a338c23e6aa7f080330c82d9261e882ca029d813234,
0x6f1cc28d0e1248e35a5b6f000760c19267f001c880e22c984f00140131c889a033e9e983f268884c,
0x4f5ca377f2338c23e2d4b07430e6ab52a9aa2aee7fa604092653b26c00800991831a0a890f1b8,
0x8c23e0f7586a836ccb3087839b2ac0a500a3fa73c430f3f800722263e9e983c4f13c0080e37721cc,
0x2f44956f10c7a072a4a6001cc13d722d67f495d0d00b0a86a2d4aa6c3abb3fb3f0ee130ec006f233,
0x2a4000db3209c39b282f8be3e0a8a6924a943a44c7860d3404804a600310204942a7562a40029b0f,
0xa3c0f8827d29a3e2f4a600254a98212a400298a9926c805ca6000310beca2f4000a82b8eacac3ca9,
0xd6308f8106a831a3e413f8002273f1924d946131c0a929a87a60108c02a298000f75876e8504283,
0x8828d0f02a8c23e9dc106a9dba1e73a570f0e710cc99e7d036010fb1f331c78549bcce70d2915000,
0x8ea8da60270ca51b283e0f8008f9aaa78bd944328828d0f277a2ddb3f8003fa1eb283e944200ca49,
0x2554bca6002308f8106aa8f8ee41740bd94686150005ca379fcb0742a12983e0a8fe2a4540f800,
0x741d8782498882005c448320fa843dd601a046c8298008984483c3dd60a68e82a8f8549ea8b76c54,
0x2264d0f8001303b4a3400f8fe151e9cfe0c898440ec00150a6878d5150006863b8e9aa8f82a3f800,
0x162f9150009dc112a4aec7ade0105013a441584c05de1b8ef97784c00224b91b8778c24d04c0018f
]

private def ch_6_1 : List Nat := [
0x9e089180c2910a834854002f92ad06226445a0d4a408900056778e001139664890031e1404e91060,
0x8f9aa8f08908021944bd9f40f0c235b2abf0a027152241303c13000952de2b88900017b8c54a9811,
0x7ee3f909a928800150a2539354911823c004c93f5311b150007a73f83213110e71c7320f94023e30,
0x1396834878be4ab86af73518d98aaa0a23523d8a748a229a45809c723c002b6318d9ac71df129800,
0x87a24b902783c8f9231e1404e91056170584d0890008f9105617134778e201269ccd8d1256e23c00,
0x11bb1271e1226d81db56c180bb71442b12b4c89001407207f3b2308f889cc9aa0824d9463cb6417,
0xaa93f000d21387886aaad398d23c002258f93420a18330ca499521e8804439eca556decc960679f4,
0x39c7f8fad9cc9aa05e248f31756f124fd6823c4c002441593f4fc00c531656c00b3c495bb331b9b4,
0x4fa254c51a15980611b93d0700f8004ad286aa3e1fc89001d0130897624994ec0080d51f60f50044,
0x84a1a0f758773398316c1248aaa48f0002a1fe355018fd003e934200cc3292654882cac7881011a2,
0x9a5c0179804fc00010f484a13cdca92c53f0031e0108f501c89b8ae23c0063c79d024d0ce1e7e1f6,
0x926c00802783c500f800950209365163d405a1c81e26e5bb3d1bad94593f64d99d393ecde5e41a20,
0x6b8508be3e68c7f2013c501436c18f9356c22850001aa138500031756f120fa308f9aa1393fc788f,
0x3e28d155fb14c485092dc6125c983d2e50c3d0e4d49f33e4f0db6aa3e5b07f22a4d5018f0f800,
0x3f13f00199d38a87196e1bb3341a20d2c8f0018fd024d080339265487b1e0119e84a1a7703dd6050,
0xb8c8f013375bb4a1260c3f08f00050501c81fe3e9b8ae951aa0833d946d9b8c8f0133783b4a1260c,
0xc4acf4fc8f63e4d080330ca499521e8831e6d0044f99e0f800501c81fe3e9b8ae951aa0833d946d9,
0x8f8ec6a94063e4d080330ca499521e882cac810e9131e15850011b46793e038000f90e913171595b,
0x9eb2a0ee26105c810c3e001ad1ee0d0ec00039ad69e670ed8864abb5c9af2244c0fa348eb320aa30,
0x9ea943e8e8416b5f510d728346613000709c82420f0f52f10c00899a1ca84110dc8104000aa3e,
0xf83e001ad3f9d8742a50f8418e841000506b4fe4c1d81400084211760500018f2904c4c2116b44c,
0x12441002107632a7415104dc27220faf1420f5c554e3a1ec1300050106107632a741f5836a510e3a,
0xa87f2059d2af1e25066001421fe3e2f63c9f71ec5c0456f12104f45a16e1e0500024415b37b3d6e,
0x5087f5a23e6ae3c7e342c7866001c53363e55481b64ab7d0803cc9b455436108a20400708503363e,
0x43a44c7b171580456f37c48415bacf83dc97183d0e52e9f1dc1040019a0c83ea30f4270e61e9f081,
0x141c53c8cd8fa6e0a87f8d416b64332b21e104005085083cfa140008eb320aa3e3b1aa5086600066,
0x9b82a1fe3569f2e07620afdaf05885b64332b21e1400004dad69e67aeebf6bc301d48588066105d8,
0x761aa8400e0008123dad69e6714050002107632a5448f001c871542204004c12b761c53c8778fa0a,
0xb2dd80c0268803a00ef3740e7a8c3e0000e752489325094c4c0f98864972104508e82a1ee3e4c12b,
0x6b84c0007c1d13c4f8d2104000f940720ec3e33289ae0761e99262c082510c03e001d47764c94ebc,
0xa9804c78940008f38b4e49804770940010e91121308e25348f000d6349434e4ed2c4a31400084931,
0x29000c615bc489e2396c5bb1d83c91278004f9930122777339a13446e49e0010e911122514714ddc,
0xc02606acae000acc49f9c52842b000b51c37260cce700981ab2b000238d21fa0f4f15a246235b189,
0x49af7c7999988a90e81ab213f000e74c69f39c00278a32913e2b1dc010ae3b5c9cca677eb2d39c00,
0x918310f1b36c4bb9f27976c102531939dae1f0a3c615bc496e1b88c9f53f18b39a9804c78e70004c,
0x495d02c1dbd4aa2aeebeb2464294098368f0341084e8c0b1b19de7b0f0e7001e07a61e892ccb0e0d,
0x76db19f03e001402d4e776125740b076f52a8abe02864a0287836460f5b19f0e70024994c20944e7,
0x1c27d626260f89ed426c4e7002348e82a8c23e0f8e7751ddcaa4c94ebc835d80c02f88003a303c,
0x4fe300e55354c0049403881d47764c0c2bc55400740b039e878640a6c6a2508b554c009f27b0f13f,
0xaf864675a189a9872160001b3c29a1001f583443674006c496835680014050b2a6c496835600002a,
0x899d02c1b3c2960001d8555d02c2a154d609f27b0f5a16cdf55844354c0089a98205a10003958352,
0x27c007add2571447bca6000a69160271c9f00081272529f1b1581e0892c36cc9f4add01344d00155,
0x581a20063d12c4b002318d9c77c6026b1a2001fb8fdff8c6366b1c4809600018a63854570002889f,
0x439c33a26d81dae6b0007933870ce8b9cb4438503513e14000740b0a89a9001254ade0891b358000,
0x6d5e4ce1c33a33b2d10e1ca761407899d3ccb65f93d9014000011ac188b12d34eced8d5b9b5000a3,
0x6d6176ec8c4188f4988f001b896c49ce2626ec006e04997e4f641b8000a3839996e0004c69f6d400,
0xb443a6f1e32d99d3c359b689df92996c779cc0025b93df3641bc001e4188a3438492326f6ec00,
0x6822f6edcc124a66f2171280028d6ece0b42c4044d18d73000125bc7333b2c5b69bca6755de5b0a6,
0x511e07a61e891cfb32c38342783db3a89606c53f8d68d2b5b703e137a01a6172b3a48f142f02a93a,
0x49544781e987a24b0e0d09c3583e13581e2069b16145071ce9bc1f10fda44e83f0004a6f9f16a525,
0x6148f3a43f00050741a9d4abbafac3b242e84de02942c6843dd60a500125511e073ec3d4850000b0,
0x438b42c73b128001084a8c23d0aa35d04a52c03f49544781e987a24b320d09c3583e136cd6078a8d,
0x87a24b32c38342783db3580e96c53f8d68d23c4a84c3503e301280006b2b6edcc125bc85ca69d872,
0xafac3191e0539e877d85885c123c000fd8171c4a141d0d4ac37814e7a1df8843f000b049544781e9,
0x500b51355c12deb7494c0fd2773c8f2c04a495e07a61e83585581e284db19e0358f8310fc00a8752,
0x29091278ac0f80028cb427afe6b88c8384d001b5ca07c6b9b828e0ebf84a00153926530824d945d4,
0x935d409e0f503512d55c581b32504b2ef197add214012b201a84e9a0d6308f80f042350c44a1347c,
0xaa3a0fdb3b067b25d6c88ee26244a00226a61c20fc000f83f76d55761e07a64994e1e892ccb0c20,
0x4497fc53121353f25ce06ca34d39bd0124f7a84a0023a09c97d443f9edb313400238d21faeb8fb51,
0x12800779e14988f0010e911125517f011a6785f6140004fc7c3e6444a52e3804d001314b04a43a44,
0xa34500004a136358e827127510fdb3b062089050c65ae2324f7cf1262714c5b1881c8fb8590352bd,
0x56f125b88eca220be531131ae64f1e66648950a9a9a134e420944b578d03bde1ba7a626cdb13a93f,
0x911125ff14c496e27804d3b1e252549ec6e3893112800779ea4989e00193d39993813925000c6718,
0x393519ed3f6cc3f29400135ae8ea07124a40012c569ae81c940031e25254a9a7c064500004a28c50,
0xa93f8c23e042131e23478c0d8368c6c4940023a124f39bc3f2f8a60008f0105028d0e250a44c71d,
0x7a99e925f30824d6425b298004c52c7a99e926535b020935d54a5c92023e6f1ab29000250a44c4a6,
0xa7a7c6c44a001eabe44c79e51c7a5408094000a3250a4135ae8eaa7124a6131fa9224c9420813400,
0x4a87a808a1c229644c644dc615bc496c2500464f4ec7999950a9a9a134e420944b5065e340e1b,
0x193d3b1e66648950a9a9a139a58d082512d5e370e1b5ba471ba9e4f9b1232209f13f6cc3d0fc4d,
0x4d28dac70e076ba6d9bd1a6a267cacbe0524856732190a984dfd3f56cc743f0a93f8f9681384d,
0xfcaf8c02a14000952a6318c25044e000041350e91193d3b1e5524895050891c3634e25b93e1b84d,
0x68ce84f0a5003510fd3f6c9b1cf85700134504fb2db516a5b3100400002030a5115d41834fb6ce87,
0x911de44b4ebe57f7a9e187a24c53125b9c38b9f397dc213850924403aca509f5115db3100008d2f3,
0xb7c2093651285e7b3ada640a50031856f121393e89d93140007a96c93f1d78624d44576cc4e0010e,
0x88f1d15c4e001907f5342a800286c9d49523ec808fb519ddab6cc9d4f22a7f4a1002f989cab778be,
0x94208284007aa4f766490824d6f057001f67cdea14000140a57a84e7b1d9926530824d755bc284aa,
0xe63a0aa308f810a00330c6679f699230a1001c31c84e6b85015ef9778a17e993666e1138009224c,
0x13440c644e28f1856f125b9e47aa13be4a979e51c78a1d461a6bb4699cab0ca206cc0e0003d9f358,
0x1000070dc983c3d9f3586c8ca50c3e0030cc1c0e5d16f648558c83e16e7fb2d55775d02c1dba844a,
0x27b4fc030ff0d7d61910c4e000971e276134009f2776c88050c4a0003d9f3580e5b232b3250ced,
0x3a33228611494034c209881b60ca515f5e60f800468ab5f5771932bb7c20b20178930d7d61910ca1,
0x74cfd84ca9284008452500d30826206d9ad0ca515dd740c055776c5100005b16e6c03e89d931020f,
0xc95932940089d931011a2ad772c0a17d61910ca100255c35ad881740ca516bc30b15ddbe5e79bf2b,
0x5eca10003e2843d9f3580e63a20a0c1c973c5d20c617b567191ec3e0020f295c33a0a1cc8a100173,
0x76de35aca50023acc82a8fa7a28573100e8831db78d6b28400c5d2064f185640489cf48331970c7b,
0xc5d2064f1856627c8a0cc65c36b57b7d61110ca1001731011a76ca583180244ac00237954902a800,
0x284008c8906b4fe2400058d66c5f36100000f8a15b1dc01193100ac2ae328ddad2403e000a12a8ac,
0x8320f2943d4bf5819b4013c007a56b6bde087acc355dd500aa002264c1c28320f295e30f758c9082,
0x5af24722147084376e0f8e83db582a1ec7c8fb582853131f3423aca198006b5a799c4f2aa264c1c2,
0x8a0107229e2a8003724ebf211c91c210ddb8320f8e83d0a87c8c35804082a0131238a10004f3724e,
0xf8640006478e1342d4216c69b20640020c83de30f724d627c208396c63a0a87c8c1314b08e42280,
0x2b4003e1c88ea2809e0f23849b7caa001db2a9c289a28c36209edb11932423b282313e70e4bd1a67,
0x4c482a46920ac64001ead52f69e43403e30318002b628a44724c5ea9bdc9729482d80023b28b7dc3,
0xf4fad612876caa000a11912500d3088224c7dddc92cb2301716e5474caa509b12dcb68320f0f4c6,
0x59576450e2001445f1e538000769ef5e4c60015c12dd27594f491ef2d800950ad074ad0020c83c82,
0x79cb6388fe18cea318e07b9115e4630004b65c54c0d043a8ea0017c5a9113f8004ea6b710ea00162,
0x3184b3a99118c00318e07b9115e4c60032b052043f613a98348c23e2c27703e35580910a0bbb50ae,
0x92f0dd19b699e2ccc833936510c2d02b4c1500b5270639bde479e13534343ae7776c91b50b6388fe,
0x9019974154647a5e087a24c92cc239dd18dae1f23a92c2783c4918c004f9312a9c31c8e81134f,
0xd22309f4342a8001904956a348e82a1f12d8c1ea422f69f40f1900092dae9bdeabe6df79e5108064,
0x4b13ccc8e83a8001255a8d23a4b71d5b0644201d9f464001ae1f23a92c49380001c891d60c600010,
0x41000cfd25832132c0a92aa870f4e01924b3a8270e6809f1dbceb1d31931190008e82a8f9abcb667,
0x3d75cf3d62674f0ac2b000586982e70d8926f6790b001314b0f31e23e5842aa60b9c36249bd9e,
0x5201084de30f8001264b410722b13ed183e99c3e000aca1d0b0aa308f81084f2d99de30ca2000cac,
0x99d745771f0f8003803e8d23a3a82a8c23e92dc9569c34b4d28792967a5e9810a2d56c50b1d47687,
0x15400ceb1b18c001571f154005917318e375b5e9191e6944201a6499503e831e3844034c2206b432,
0x198005e319240008dc90190001996d18c55cfd25832132c1db2a8a9a1f1e0f758010722504c5b31d,
0x250005b97b44c660031a1996d7a4555b97b458550006613d6e3724ebf1c8850b070a0c2a71e010f4,
0x2ab1ea1c9426e1e0d6308f8319f48b03e8f2d400845306b4ac002132aa810d6308f8319f48b03e8f,
0x5af24722142c1c276e0c83ca90f71ed600431e677a9e40b65149867038005b5e9198ac2c1e384ca9,
0xc496e4a50d13c002cd40509d4920b70f80003b11c4f14c58406483ec6064240555a4b513cdc93afc,
0xc5316c5ca35f91511400ce45528d5e6fd15564b00006214d6c1540043a449031714d314b15b26cb8,
0x435876ca5742a1a1a510483e11648951d4086b00f8000501d07220b1845335403da8313f342c312,
0x4c52c26d085b84f0008b03e8f11400835f21cdc88521b10dc231e3a8320fbc732bcc2a1ee308f83d,
0x2904f000b014cb45b0a8220b0000b05b116221804b8512c000179314b31d4216e2c00043a4490053,
0xa32c1ec600c626c8fd3526130d0636bc2d40081e60724b00004fcb4b028e4b381c970d319831d,
0x900534c52c26d081825460a9b659994a5344704f0032d2d718c6b1b601227b0046653463596920b5,
0x182545b8046590d665411bc000d0458c0450032a502ec8c23e1bc458827d21c4fc4b14c58b543a44,
0xce96c45b2a13cb77a8b5011991bc00be66665a1d2dc002a74713c4f00108435432d40017b4d26de1,
0x1bc00318047b1e1600c600199658b5505343ee5c60b384891a4720b5d6404b1cd39295318001bd69,
0xbe48d2df4d4f931489c36024bc53122dc00380d0636bc2dc001bf11c4b2a13f1431af92dd967b004,
0xcd65ebccf7318003816c75d0892d5a2dc003184f2dc1413c00c473a59d643834d31800ca8a343a66,
0x8827d1bc4f2df11ce9675931d0f80028d0e26cfb2df12c5180459227b0c66b87c8ea07124b7001d7,
0x1f23e578a413c00a475876c45001a70f9e9370832b1f55c961cacc778e0c84c3d2ab5876c36a0c45,
0x1fb1d879e0a02281144f8302ccad5d845e38359d8e9c80aa3086c1013c00088724b8f38eaf3cc82a,
0x679ea926530824d754464a62370ca6001c92023ecb607298a40010e5931128c0059ca3c446f000fb,
0x641a89a4c6001e0291552980411b559232d8f9d30a83f29800784a62980093650cc5d4577512dc00,
0x2dc00c44a6298000f44f13c0083cb729a1ebacc676457926536a020945d4756dd62f512980001207,
0xa441976e772dc00584a142c0092e6d6a104001ea5b1e17b61e8917dbade992c036a0ea76d3c13897,
0x4213708615868c6c50e000b7411c9126eb8ea1e3a82a8c1e0982800421342d5dcaf319442c62e54,
0xb75de298005543f0fc007815576dd0439047a9e15b10e001c3126eb8d23a3aa808a02a4fe30a9c0d,
0x6f28c4f83ca6380b743a1e8908ebac5d5b24b4132d6a23e0a83f7624994c20945d4d455d62ecc,
0xc51125fd0e0031923b1856cb7c47122dc005b16ec4eeb7624994e4f309d46a1349a7517795db2cb7,
0x3086e7517f5356ed455db31de4455a126346f4b70024f9b59fbb8e83b52e2f1a3bbd1100311c4a44,
0x58527000046666950d9f3b6ee48000568498d1bd450007821e890162dd0e5e1697627f9024994d12,
0x8c1c22be870fc004512715c0482d9949c0049da36ca34139270012078624176400fe26cf93f709b1,
0x4f0ea6c84e13800011999a60b6a0af001785a555449db5fd275b9ea1ba54011d3659990fe265042a,
0x5961b2d5d0fc0013849bae348ea808a02a4fe300341084dc278d61a31b1138002bdea15d6c6a1ae,
0x78e0d86dc849c00c450ec4b19c5316c604e0003fc671856f13555db1396e2386e952280501d881c2,
0xc616e56d27c4c4f0020f2dc3f0fc007a88e1ba1e950047801407620665965562805941b2d0d84d5d,
0x68dbd15d2d0000466543979a349c007a86e950040501d881996581650534b2dc06c20b2dc00c644f,
0x50d2d0fc0076dd0d627c0e6348e82a8c0b75b8fb26e241745e49d2dcf92c50c592d2f1a84222dc00,
0x1424f95d96951e79442013c002984e0fc3d13d785a5125fcb7555e07621e924278d0c21b96e3ed27,
0xf544000a6791264e80084c1003e7d0c61ea01e02dc0079e5108249951d874cba554ab2980068dbd,
0x67e5cbbb2b3a20f0b03dd614c0004f8be348e63d2dd3a5b16e25dc693da64f93167f39bba7c3a20f,
0xce5b9872a19d41074274555e0530005325c77b31b32cb944179532e530004f9392fd53001264df39,
0x1c315880c8176405a512771599d1e05880093e57299540013a5b16e5324f7255a83d434b83d664b4,
0x5320c84caa58954d1a5c5a73194512cba48950a97533db2dde499502d27f535440015a5b8a6499b9,
0x83c3dd61630020c70d6e60884cad5dd3cdc752487c81d74dc2a6962001695fd1253000c531351153,
0x595644f9531f23a71963001314b87c8e9c659400321dc70e0f0f7585900049937321dc5893a5b9c3,
0xd1b1856f13551635b0a64ea0c4993770d622111a44f2b5555d76214836aa3e8a60011258ca65b9c9,
0x9f462220003208433230cadc05751358982188dc7c9c8851d070aa144c004691ca49130014453319,
0xa99d4175c044d3a8b2267a488001ce721824e8004a1402cd13001134f93454cba1b0c43623e222a6,
0x1c08132bd34df9d5440006c9022044c00c6746c625e56dc9c4d6e22131498ba1b0c43624888230,
0x87b4355000221785a54c5516e7252750e3471888001134f9316e54449e5e8be398f65c2df2b3f554,
0xbb9a5950248c23e551138e2132de3914527144005b8ed49e348e6f2bbda601c1e4c6d73a20f03c27,
0x211852163e8a60025981e570825179c880004e29804664882be6982d785a54c9719fcaf3193651,
0x9e1e9f1e076e11a455d0b32b58800221c9595c38320f790820f75876e7e6e4a65772b2100bbd0b7,
0x965fa940206f03e001c9595c358c008320f0f5628e87c4fa991d358bb9db29a7e5740bcad6200039,
0x93d8d92250659bc964200fc00220af65a5479e510803f000640f9745bc3f1446f28f462dd6223563,
0x936c66401492256588005b339374b0bf6c6052540841e9e4b70027cd60398ea991f051001f695c3f,
0xa8dd1d0a5e6416200256634ca000c8a669c1f23a7183950cca2dd629501407620b18162dc000833d,
0x2a39b240902400b2f4d340d4b1966000140762005acb5896cce74d978d0352c65880032a50af076,
0x2679d16240e6c3bc5455d16f148591752b5140069c835f6ba6318f29d59514c35c945000319cc0d,
0x8e9c60e4279e41ebf47436eeecac0bc72730363d024062dc000a87c8c23e4fb4d1d19ccaeee02c06,
0x516a401800c70319cc0d8f40901806000b758a489525663420cf64d5b3392c25e086ab59895a9145,
0xe44711c000b80c8c0090016cce4dd36c042c32bcc6cb9340b0524895021aac069e745890398e838,
0x17e49952b22da3a05026b18b6001749c1620024894014642bc0134211e3e802a38e826514000aa3a,
0x1e806000048734211e3059009a1aa193410cac1263e84575403e90c5caac1e8b65d1804884700052,
0x4dd4132074bb806c470cc1f12c51456315011d9c11a4d5f9520833107e49881983e95d76016986bd,
0x63314c594dc5d982d80070e5a5bb1167199c498c53714c5998c5c470006f58dc95960c83c3d144b7,
0xc498fc5316c5d9554170500a7012a57444700047830b672541664b4d0aa111c005ba0ec471267199,
0x25a95a0c2dc009201465abc0125a84a0e83076ce5d1a8c76001264dc479224c94253cb8db5b311,
0x660764dcb65c248654060018d65a481d80058e0f0f4511440011c762dd8d6656e5b1c9595dc97847,
0x146721bdb9665413323e9dc3c8e825aa311c498fc594dc5d9511c00018471456e83b11c4b14c5b17,
0x5b6b24310745e7938cb700199505c9332308f9c02daa8094268e8b600311c498fc594dc5d952d800,
0x2df14c4d8863ca7656100156f5c8137613011c005414029ca7001805f8da6619574d505012b29cfa,
0x4309a780cb5c96dc2c4e29eae11c00654055bd724c2d62dc006704736cb61bd637260f5043d642ae,
0x268009224c942530501d882bc11c04868f4832130f67d1c1c3d602f8f9621bc2b3321e368b754128,
0x9a358e8070963ebe2ec094000121a3d20c84c3d2a87070f586e5624e8dba1182369d34adcd38e96,
0x749d64d52453d1928800004a268801002b24ac255e96d431079e439166f129c00621d8b12611eac6,
0x1bd63724511d20c83cdb790ff9343d2c046314c3924a7369745eb0cc1ccb8f95c2884b0063411800,
0xc4868aa8b70003d3ead6d615236ccc8c18070107001637260f548fa2dc0066252501c82699c6194d,
0x762011816118001bd700109a792132a4702d1b95053a268005bd72488b71bf1756d0783c4492a52,
0x5e8b03682126930c8cc3adcb7000c51b6b726800540b766252501c826963831e4011702c0c595014,
0x2dc6fc609048982720811ce3a50a5dcc82a8f9e63356bb19dd1180058dc91460c504db7900467199,
0x1cf29975c579b325aec677447001264dcc82132b57447119d4c4713c53161019865654ca420cf651,
0x58dc983e5e0f5992c0212dda757574cadb12127940c1ebf4c80025dadde62dc001bf1866c90609a7,
0x1bcb03820f1f23a060210e5c69e6fd07818001405099592254753110833d9471379c86c531601047,
0xc619b6655356e5e40f13724d8312309f58ca99c00b1824e8ec272e0bba77cc80914a794ac9627000,
0x2fe540825179e5e3613a8c1c03600069d5d5d319caf319448479c8662e489513e011068818d17418,
0xa650779de49447007c6a881b96093a4891a50d747345d4ac700000466d9960a5e7023033107000ba,
0x6732b36d8036930316499501407595880a7058a70006f1c07000329949957524836000720d84f931,
0x5391845c000501d6562005ac63507a566b431649094250013e230d48801606254b181441c0021074,
0x922546315c084c5494ab3687c8e97409c4b878cb8c1d215117301e877e21a29c76f971094004d524,
0x270d87207058dc9594518320f7903d0125e664ff936512c190218c341c84670a7caf14c4f0cc1c25,
0x1302acc770a0c83c7c0f7581bca52ea48750a70024a829d4caa5376151270005025272070000c8,
0xc58400018f7525029c000956f5c9a71c09c720818e9429742a1ee3e29cd17a61e7816b751d894c25,
0x9402007e49952201a0161120c83ebd06c3d0b47922b58958ca65aa9abdc97925e01800c471310314,
0x93420cc41f926201a016900448320faf74d0f42dd6025003460fc06118256616f5c9a71018f29e4d,
0xa05437001c0024d0833107e5488266618169021aaf74d0f6779602d83332088460016f5c9a71c18f,
0x2a2402d1312a00084caa0272b6c01c950a92ec15890a8900b44c4680001d61a7d7da5a0c41c9446a,
0x771311a0009de7c31c220e525bbaf1169531a02ccadb02a18601212969e416800950c52ec15892a6,
0x20e1375ab44d524768e978a8a6151b03000011de756cbb196e0db30cc8498a4a80001d61a2001240,
0xa0ca000363204972732c08c80024f9a5b032000b2ec60db32bb84b125d293c546c153cf2dc3bc0c,
0xa23503c9f6980784dd2c14547ad19491e83d5852a0003a5e261519001da7898341c00125c98eb02,
0x5c0c3314764c0ab5b913168004c52644e402fe200c0a81d99b5b80c77895ad0c8caec220eb932a71,
0x1db029c56e724ab00113d413e4c72b14cfd84ca92a000168689225457020cf6512a09177053012a6,
0xa914d3149a402fe200c00f8d4ab321de7540c5b91a000041d96e320c80032bb2c8377aac01028,
0x8905fb0807c15eb465247a1df60d1b0034d900bf882240c00c010c85c00c001dc23d267556e0300c,
0x2a11a84c0ccaecb20eac46ddc77926030000119966d701dab92ae355b89f2449574931ad454901a6,
0x1b651ab023b1830882669699966eb9514004dd706c21a488000242c84d1a000689225457020cf651,
0x4894e950201b651ab02351404667029c5c94e9c00300079dde515450001d61a2086a66538000833d,
0x3c40031c2c496b23146da985a44c624c45a002b95ba5cd323acf05a0005a0327731c22496ee46b2b,
0xae65c54cf1acaa414853514283e6c6c088f538008d63a27dc674adc759354911841d45000f13be3a,
0xa4cc41ac006599966c769215c16b58d3750902208916e0c14e1b46b4c061a9aa4310f150c5a002ac,
0x5b9533c545000c7a3b581a34d7724884a93571d59716e54d453e4c40006d494c7187581a34d772a6,
0x24ec6bc43889015168001680479dde1aeac312b25167c0e63a0a026b185a00068d35dc922127565c,
0x8e925ac826762c6984281ac000833d9445a499375c0db6c0041ae779f1e4ab0c70e63a83ab20a026,
0x1de254045b87625400496b2316a614d26778950116e1d8c4002499501407468882779f01631c39,
0x25404a919966c53148ab8d6b94c49f69a4074ac215007c15eb41d247a0f56140c001265c1dc01145,
0x8d53120e40882ac03e1346c5a0000c8320f1ac20cf45a9472bb2f2e920830b15cab3582a0c4515de,
0x9dc0943979b24fe7b8ea40998ef4f931caeb43a023bba720261302c6b000a85b8c82472bb2cab,
0x771c393e666ca7b320001686b5b98244d3e4c4c4cadb037e5e168008123884d4349e3903d039f4c4,
0x4c6403c620892b4ad4300646db1aa6ae7320a2359704b126dc749d6151242c8e9a5e185c5a416800,
0x5bacbb189d0de5ccca93bbb3c468c8001966659b1da489515c0833d9445a77af779ecb2743750cc8,
0x778c8770f1cc6cbb325105e54cb85a0025c999539edb23c4004c513900ba882489501f945d5cf430,
0x314b4a9846002ec8c23e1180c0f60f169264dd5048b319472e950c5a98b45054d4700c0005a0121a,
0x5b8951acc88320fa902c15758154003a091bba77468c80003d83c911ac6b001133105a001375414d,
0x6f4550004677804664244f9539a5136f6345b9c609000154240ba13bb8fd67e64ae73f090008c05a,
0x5b85f4945a8c06b03da684eb93f024002358e4f949c6b0002a0ba3584da63f2b91680054e6971a34,
0x4f9313c65e82d446e45a000556c25e82dc916800caf319472e9533db2c244c52644e402fe20891de,
0x50dc66f6342a00044de79453e4c420951b0619f6962346e44f511431ac000119961a541696e44ca8,
0x8d24e0cbc5e41661c55b158805d3c4005346b5ba4f2a06b000f199a241a0da9512517c68001c9,
0x3785a1a06b664bf84a587da348e93ed35b92d04f0a93f8c23e700f15b9e4832132aa1f2a41cbc40c,
0x664a81564f4819f68e3dbb9540900044d3e4c63884c462a42e8c1de2d0c407000031741394c44824,
0x95985001c1c0d80300c001a7575741394ccaf31936514498b9533db2c1c5b824779261181c00004,
0x725b02d21c2a41c0016dc90130030cc1d889100c29dd49224c94c056558b5bd72840137613003000,
0x20e5dcadc89841c09137cf23a77828b181c001b024dbc7254150dde71ac6cc824001992fe274f931,
0x79f37499dc792132a4b450604cadb037e579f1c94e942975e65b56b20473166f1070005b813cb085,
0x32db054e6971a3a72428c081c000811cdc8cc9589c5c911800608817223a508470aa3e334250001c,
0x3e677d34250025ec09b00a34cad0250019595020cf64d9441c0119966c251196dcb083976649872b,
0xbca99f4610bc00b9dbc6c0470009d724f989f4d61a549dc6d31d2511800011869506d494c70949d,
0x7782f2e8b84faf124c25002540833d1b64d9452579c2f4fb4c17a20ad0300a2c60bc006c024ae030,
0x9604983c3d0bc008e846095992fc0489d3e4c74d6c1c38320f7903dd621c31d0c494250002550543,
0x4f9b01189d7265893e5782d86951e7944201180050543979c689e4f61a5479e5108046001992fe27,
0xc4d7810169c531669d983601c50070bb23e5b46620f2b0942f1185e8801f1b24d11dc97194301800,
0x1c7a0255192a4781c001da41dcb88425001354911841c1c002208901d9506003000018a303311,
0xbb0d18c00f84e7937837bb80b9c9dc0bdda789072c8e9885eb5c6fbd05bea7446001464912a4782f,
0x51c4f00030b182808e3501c468fa76bb1dc5d05d36947118003483111974530de68e3d9e40f11800
]

private def ch_6_2 : List Nat := [
0x9f2720dc0bbb846001dc0d82fbb9da789192c8e9026217ad71109bebee9dd0455000de1767c770da,
0x3164d9461e6f0475b70cc1ea66c1885726d12dd5779d2b6c542804613d74bb2308f8313467d0b055,
0x20f1824055000bc2e25412c00718973bcf383eb4ad446075860122d7a84600248950201b86d18121,
0x27068000d87204665648951d50824d1545a0023abc42a0f03608a77164007184611d8cc4d6dc5316,
0x986100195922547558c082515b5782172cb1a610a0b8000681689c00140509584746b001721c081,
0x45de24857f31e8ed602509400758c07a0f5b25855c4a0d062b4a9cb300001b73f4966118428a92c6,
0x766533000090cc75d14c18400922540824d944615b6acc330762028572c6004260c1d2ac85430124,
0x3606b7209c8d23abc4598320f4b42a0f23e104b80941d61a43186b209ac60b428ab261cfc9c001d5,
0x270c7000200ce4995302764147a89c310005bd7210073bc4ef3cc6883d8f29e4dc2249080a700198,
0x8fb1d26e1e3125131e541b825778c0270250030249c28096b425425001de270df0001461867010c0,
0x65648951d4c44201b8609361e5b4df1563acb05983c2a8fa610a15e0940011a348e8598320f0a83c,
0x4f13412c5929d983605a20540975959232c7516d094009a60b6c0460014150c4b29d983606b72025,
0xc471304f14c5883c6090168005bd72101a71c18c154006618f100460015d095c93ee0f119ea15db0,
0x2c8425c4420009d724fb83dbc9a4af444ed5feeebb23e024c80c52c9e5b2270004d1415351c20c00,
0x1097f68d9fbbc9f001a7bb2308f870ad0abc0a358e82983c9f71ab5445d6749d83145449305a98e9,
0x16b0cc1d88632c35015c20dde2540466c7627143978bc27e6d2a1c68eaf10aa3e104425fc25001a8,
0x168001056c7a86e95004658420007630004104000301617825caf31b2e4d052489506e1821e11855,
0x82c76001ea43e4994d6cc4420935d56318f5008310800094424d1417245a6a0af15c250016991311,
0x50e5e6a32d6ba3e9b42a8e9c627000636489401431abc724d050e5e719d783cea254004d1416a1c9,
0x25dde302cbb3588101981accb5d05d37a7cce4da4c29f4ac25000041d895271c93ee0f410e025400,
0x13cde7b67cc04da47d3010800094a325442c75e183e1e892eb058576a32d6ba3e4f1343a8800d613,
0x892ccbacd60595d15ebd6a32d6ba3e1193c3a86825c4250142975959211dcb18c5f442000cb5d05d,
0x6a32d75e3e83d3c0a8808e9291c84d43d6c88e496424d0804d001dc1344d000c05b31d785de83e1e,
0x135c94a5c38320fc75d73dd0f5b24994f11080c29365163dd46421c086b162c70ab261cfc4f00057,
0x761d04c1250158c014001084f6b87c8e8577184983dc90f71d1f8398790f5b249a58209375510800,
0x4dd80140070cb48320fa84f709ef30144f6630b5c873014000144004d95cfc050025d984ec13c00,
0x951e1879d90501db322d575c90152c4a615a6dc68d23a12ca768c2abc45983d98654613dc4fcfd25,
0x95021066139e40d07af11d0220daf49cf2b02c42002cbb1836cc80c001ea108a31680c664bf30a49,
0x30c4f001d07512512c00c760f3810472514bad5a125c387a348e8ea4a4e43942a8f8b04fcce03014,
0x13c00922541573d0841984e7703036cac0b9cc0aab44f69d7417ddb7752513c002684b295254c0b7,
0x3a9290aa302c08613f32bc45995021064159e44f0001407620b1816164001d022bd04fcb8360de77,
0x5d32bb2db1469dd9dd6076c7e00061cb0b7ab0ec1f8001c33fab061000e0411c94515a125c38e908,
0xb2c5f76ddd49480000d818481cb2ac200008d23abcc2a1f074411d74f1bd2c108bd0219e47e69d5d,
0x23a4d9461e1184f8320f0f4f72018b185955bd721a073bcc4f0024895055cf47e0e67c201a757574,
0xb60864a44f0004fc4590936507604b07e206368605abd0ccd4878a44a5c39b6076a04b000425b10a,
0xbc58857022b24019ddd276c54070a007000799d45ad6d776cb5749236081722f3cc8b73de0fb190d,
0x8504980493a873000f783ce0b61044b0498d23a420ea0aa3e2c0212681984d259e73f0556dc3307,
0x2c02130c19315300720f3dc7e07000569089e415bc4223b27776d74b65a70706107000832133810d,
0x11990154425b08e8784f50073cfc1c1860f380494101c0003d3dc612018b184008e82a1f23e4132d,
0x720180015d62e54cac1821018000709846100207411ae13c00380494104b0004b926530833d93651,
0x5b70cc1d886315cad4010e1d2b085445ca07a1df0be21465cb088006b88c3822083cf70625d82a61,
0x83c4970d5a8d23a3a9294202a8f8b0218c3166489533d1cc2131419b19309e415bc4229dc36cacfc,
0x4c0f71ea0f148fcbe1c3a9d6dc3307021886315cb2401749cf1502f280080025d829c85ca613dc7a,
0x951745bf2b1cc5f2102c4f1c6422348e9bd0aa3ebd32d0240b2c2729cc199e4156c6f1508ec30f04,
0xc533107e205f95d05998af4611e805000425b0180010a23a4d9461e1199013dc90602269d5d62e48,
0x2dabc06000c471210714c5b1766170655d4920080002501404664a30700806311c499066a4d9418c,
0x2000660465bd72af479070002bccc6a2307026260818071981196faf479060001c0556541c00250,
0x20c0500004664085b86e9501407596881414d016672cb57418169b09881c535955bd72156a8af075,
0x5acd138e1e018007c1f77fa050080e9966a0f8060146f021ea4424994d6ec442030a4d105d411940,
0x20006a9ad8f93d0a8348e86dba08102000019ad6c53d5ac6d01800ca5c82063a9742a1ee3ecb13d,
0x16e7a9e7cdd267920c84ca92d0b19a9418132b020665b40800006023292063a1ed3f4f4362eef1,
0x5800cf723caf3ac6c5ec680e308b44c40e0000e779e72e23a09335038004d1416c0247250d95c0e,
0x6f1c68e83a2e022003460fdc914565ce41c0005a5b3460fde77254106000664c22d1318484c6d05a,
0x779c68e83a2e02f0022db9d93094000601c089b44f9312c424000227265b95de7088005054379dde,
0x7242f5072d79eb8090002a40e9a8160906e5b060878257242f50cd20380015c256d025001c950543,
0x7a824000240d83e6d0254fa276c1939ab2b090001b82511e6acac250002215c3e0032d070570d800,
0x3af3983e770f4240000e0919930816072a6168c39a85cb20564fb3752db497dce8700e000245b018,
0x9e5b209400070220bdb44f93189f3964e779c83d83c0b3a2ee08800664c20705a09131849b409000,
0x38000886e1821e09436c76eb83c220002f0f9b48b59b525b064ecc77941274fb3b60fbb8c80252c,
0x1ee3a204220016c061ea060005b46d799022153d9a08b6b6209f65d984d78f80e0b0240896c061ea,
0x60000200e088137a9e7cdd267920c84dc33a0a995cb12d26abb818cf4096c2c8038001b5e64f668,
0x2ce8bb80b00006088130602484e381b05e880060002e4063e561aa7232909000b22e6d40818e93f,
0x879b206279026ee3b7020a0298d63a83c07126d701c000f43c83e3532807b5c18000539de720f60f,
0x2bc9c72407000065b46d799024f70522dad8827d976619905e35cc36a1b0a9ac80b23802d314b060,
0x66d4964e6acf4075b982088065ac5a211a8b9a5e989c82063a3323e0a0cd6aac6975dd0180001c5a,
0x3d20c2361aaa0ee8e82a1ee3e4f5aa760fa9740700311c4c40c531665654c6020936512400e01199,
0x5b910cdc671a809972c8cba6a1940b0021aaa0ee8e82a1ee3e4f5aa760fa974090005a5b10fd1867,
0x499dc0381870e0f0f67c0e63a0a87b8f93d6a9d83ea5d0380089ed197e200c0180006a196c803800,
0x8fab38e82a09000162ccaf1b033d3c5291d06000d180e4f9376d22016030af00e0025ccbacb9a858,
0x960f70ed18b4300380009c7d8e93d1ec25001b209025b444d09000725c68e9294fddc094000c0cd,
0x385072615771c383c3d9f0398e82a1ee3e4f5aa760fa9740b0000e7a9e187a246d0180912c4f1a8,
0x50b45a809000334cf8f93d0aa3a760819a0180014150c581aebc1fe3e3340e00199010071700b,
0x7780e4d0247256e440092786579213d18aa0ba3070288a0425018000a8348ea7d1a081409adba02e,
0x4f5d801c006a8778ea101edd84f4070000675248932536556f5cb1756f1202c18af0149ab1e01007,
0x1ee3e4f4d18785f0240020729b99ad2113dcdcf283c4b02400922536544001e3e0aa3a1a0816b668,
0x23ce42c27908418001314f80b3f6c8038001474d02c0001d8cc44406565408251088135ac098e82a,
0x72792c021024001f03c0e828b18e10e33a0601c58c0b2c2a4b20c39a81a02c00c760f70eeb56a1e,
0x9225463311082515b46d799022153d22dad8827d9766135e3ecb64b7240b8e8781260f50c3d3dc39,
0x387c2323a880813cb294f70d02c000e5b18eb29268b71f13d7234d5b6cb416203840b000095c995,
0x38818e87c3c0988913ea90171d0fdbc6c80440e00329b9b0d880842313e038003740b9e50204d6d,
0x2c0003a790e5b18eb292dc7c720c39a93e5b47441620ccaf33843ab2ec604426a900e001020796d,
0x600017c6d878132380e003461456558e0c83f390f49c2c02102d6c0393d17c9a879b10ae3e9e431,
0xb2e7b0c13cb19c64207abcc0c83c3775e792c021030001f08c8ea202070dca41e000743f6f3b9881,
0x5b41e030817223a0aa3ecb4b0084192ddb19e5085692e4f20f060f7030009a329b99dd6c70d88084,
0x3903c2c2790840b001ea23a1e2707305c0c7990588268c34e1975c89847a3de0fb19c32192903000,
0xc8d059a83584ce1ba679b32fa018007240b0393d0316c04f1d83d0241620bad5a124e087a3a3a9e1,
0x25745bd9592254633110825102e4b13da8d19ae75f2d83e3e7a93c038ea5b0134f4977861e89102,
0x8c496f1ae0257435e3e6ad434b09d2444a02400384e6128914b0979e4a904811b2c09000061bca3,
0xcb020936514f668409058827dc365d722611e8288e80983c3d0e42787a799f0172a41a046c802400,
0xb28170c0cf88174c34e1ca6cb204115b4a940a7902c00921955bd7201c0700311100135b1959506d,
0x41417b296d23b283c32f208fda9358b201102c00c340c2607b5d0180016d9872c030000e42787a7c,
0xb296b23b2858f2f89ce864f32204969a32184e7b774a9b1411064008320f0f40b8e8280622089030,
0xb208e221b007800065ea1ba6f06400cbd3164de49bc190001e0670dca4818e82806018002200c105,
0x8827dc340c9747a0a23ac8849078193806e64f2f02c00cf72330d74ce863a991633f1a06949b2b18,
0x83cf206400790fdb98818eb320a83c8f8ed2f4ae0849a9e5b106400010f40600002c185b72c40905,
0x660c84c352a6308f8bd9f40fca2351c8e80f3329dc81044129a2cb774090001864c194c47c3823a,
0x79d262c5e484ca9024000246f5bb181b890cbc0864c04020000240b4f4bb1b56d5ac5f03a1e8932f,
0x2153db288b6b620030280a63a83c496f1b48b5936659b524060006e027370119966d490240064c04,
0x26c819ad01c004cd3801a6599c0763311c4c40c5316656540824d9440828c5a5e00904d6e1b422,
0x2400121c9728088d23a0a8991ee30882f50c03203ec68705c69939a05b20367902400715c655c08,
0x28d156117e26f144fb126b87c8ea4b021c902c00c5f1e56c04c499e5b96c4f9372e858024d0072ca,
0x4f9372ea6a658090100c121c9728088e82a2647b8c23e8813bbd5aa03eb6024003401cb280c0006f,
0x2348e82a2647b3e5bf8c220bd55f0c80faf61c171a650e816c80d9e40b0000bc5d5bc496e5b09b,
0x24d31cc66ac7848011ca771524fc58b2c5c2a143a05b20421c02c007153b34ebd172d2725ca0200c,
0x1709c7240e0023abcc7c1d26599d31c782d013587700e000a316b1726d5bc480c8eaf302c2a8c0ed,
0x1f0931d2674c7310b706d61dc02c0034dad99c1c6a26304800c5d5bc480e7153b34e67af41c6a03f,
0x19ec702c00061a89971e02c000240b1bd6ec5f1256c090000b4558426c0e5fb14c48124edc58eaf3,
0xad80f0d23002c008d23a68c2a1ee308fa814edaa042b60380002c5a6c3319a9f4c7865011e44989e,
0x44c99882b6bd40f038001bf171a95bc4aa902d394d067658040619e1693e6d220039c54edad1ee35,
0xa316b171a89b56f120323abcc2a1ee308f93b6a80e24cedcc66a5046519c58b1c0c001344f867,
0x21c9048000493b7163abcc2a8f8743b667b2952228ce50c12003171ab1e65a6556c76c499e0700e,
0x83c3d3d825b5a1e0240b030184540e5fb14c48127a8fb42943978f38d1a3018000493e6b87c8e9fa,
0x13d364f6ca33c07001f07ddfe814020140666046936505bd721002092654751367610901c447220c,
0xf4f63ed2f8e952bcc7b1f08652aca1d007001d479a53760ac4f43b6b63a674090002042a492a1d8,
0x6b63a6740c001364cde97827f5ac0b0016f5c8404557ec531201e51025364cde978222111c883d28,
0xa450a0b6672704f72418002132a8120000c7a5e6944ac4f50a78e1322cb59f40e0016b780ac4f43b,
0x725ca022348e80d0aa300429e6c53f9e5db0f60f521c3020004283207e679bc9c72419001e678e51,
0xaf2a50c22002a30c342a8e99d01c00c440e5d1e04f628a00120616d285c8c36202301994430b284f,
0xaf1d00c1ba882a5c340a8c19d8e82a020007a88e8780702c087532a93253025d85d13da0155775d0,
0xaa30a001002aab02800034089fdd894d337500e001364f5dd020080031104c0d001d45564893253,
0x5840e001745bc0e7a5364f72a79b119456c08249c760f42ce0c36208903299de113c4b8eaeb724ea,
0xc53125b31d83f51111adc26224ec8976db11c67601c00025d493009001e94d93dcab116b56c3731d,
0x10ca603800782d687a0f344d58fa6758c3584c1c13c0a000070280e034094d933762499fd724557e,
0x721c58320f8e9280f4f60961e1f1d0bcc174faa11d26599c1a326c8d6011028006b43b8eb4f7cb51,
0xa48f804400029d40272a94d7476008028004d9337a5d89267f0816f5c9155fb14c480e4ec0a88844,
0x4c8170018a639874c817001e43f66f402e6204130003d04411000821ca0c04800d604576c2b09e3a,
0x709db48eea4fce75a0152ccbe55eff2a50179ed505c01288e23f9e57b9e853c01000173899465d91,
0x882242313e4c4120460f58e4bd18ea996670ca4d94430af2ca2b41384c358c23e03e358e4783e292,
0x4000f4270acfa8e87c4c412d629276c120034692dc9595c31460f049db0acfaa48110013d2870d,
0xb301199c339441283d633824b4f9313a9b0b95e79bc5d4edc58b0ad304132ee13b98210d63e810ae,
0xe206c67b0ca67d181c92eaf7249c3fd6c376cb598db4dc0300163382df044000356d005e087a24,
0xd364cc0b879e9306540356d0041283c1404401001dd005e979a514f4201a7234e011831e306e11,
0x99c034d93d2b1ad33df510eca5842700c007a40d5b40c8783335538204778fae60d6133f40300174,
0x1c0ac4440004038320f045e95b40c87825004004f4ac6b5e36743b8e811001633824b4f931d18ea,
0x32220253302d723e8f64a12f7423abcea11f13e4c474994b101c0009c2b0963e836466a8030006f,
0xd440e2253b76c71345b19d813001725b67f02533048007800c8880902c445c80a0020f0f403879e0,
0x13b3463e0a8358ea13c89c58b08c57e544f82030638b9815001c276c717c9ad4ecd16c67605000,
0x1d6e19c62498070000383c4404e2200c00c47131000d5ac0c87b14b5a0f23814055ad851f272015,
0x82519fd3bc5d5bc4803879e002a0c83c3d3e8f28e928a2c2a8f9d0085aaa86b001c6e1816c01c00,
0xc531670b185b561c69e622e510f4639f46976d389f0878f8398e82a01c007a412055d8026494cc0e,
0x5bf1913b1856f1304c087627f94d3375001001e9ca93604c0001d364f4ac0460c027116b713101f5,
0x350d366a6d106d3a1a054005d16f439789fdd894d3375007001f07ddfe81402014061900101d74,
0x851c5259ad8b0159515f0766a010567a93e869b4054000806e946e60567c9d82c99456be93719c15,
0x3045b35654b18cf4ecd18f82a8e9c58b15f0766a010567a93e869b4010004e0d18f82a364358ea13,
0x2c66acb8030015f03e29a06822a0160340019c6249809000091000d0316b87a24b59dd83ecc05015,
0x927170f4f23e8f68e8201825156ef34a28ba142a8fb1274010085aaa86b00256e036202653e4c493,
0xd3d011745bd0e5e00800c002b1ad0ee3a6740400007048044cc0e00e1e4ede00300a02e0c83dd8,
0x45ad22c20951383727d2e66a21e3e58466c782b8789b25001001f07ddfe81402014061900128c5a,
0x7c1f77fa050080501864004a3168037a413c45364f7131017879a51c5069
]

private def chunks_6 : List Nat := List.flatten [ch_6_0, ch_6_1, ch_6_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_6_ok :
    checkRef 4 10 1023 31 1510 72 0x5bfc000000000002d8000000000005b0000000000000000200000000200000004010800400008c000c000400000000000000000800c080c008201020010002100100000000000400000000004000004000000000019801881100008000180000100011000018000000000080180090100001190100101a1019100107090013820020000000000000000000000000031000000011003030002002002000010000000200000222000002004800100042002001000000040000000000000000000000000002a0060680000006200000006200600000000620280200000006004262000600610c4008448018102000000000606006b92100200200cc0c1000000000000c0c00000d6971e500000000000d0d00000d7975ed00000008034230356a90010000018001b996b840fc81bb037606ec000041208b777737ff420822800ddddfd0000800800cccddcdfd0000820837777f4000040028800008a08208a0920933733737422222a210410451453450410000400481059b9b9bbb9bba0000000000000000000000000000000000000200000000000000000000008000200000008000000000000000000000000000000009008220268209208802f13033733333353333370120332333133333333333377333372441000151151d4001103330333313333333333333333333433703333337310000111d5dc01d3f5fffffbeff7d97c5f
      (F_1) chunks_6 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 130 (fun hT_130_0 => (split_var 128 (fun hT_128_0 => (split_var 129 (fun hT_129_0 => (split_var 122 (fun hT_122_0 => checkRef_sound leaf_0_ok a hT_122_0) (fun hF_122_1 => checkRef_sound leaf_1_ok a hF_122_1) hT_129_0)) (fun hF_129_2 => checkRef_sound leaf_2_ok a hF_129_2) hT_128_0)) (fun hF_128_3 => checkRef_sound leaf_3_ok a hF_128_3) hT_130_0)) (fun hF_130_4 => (split_var 128 (fun hT_128_4 => checkRef_sound leaf_4_ok a hT_128_4) (fun hF_128_5 => checkRef_sound leaf_5_ok a hF_128_5) hF_130_4)) hF)

private theorem refute_cube_1 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_1, validCl a cl) : False :=
  checkRef_sound leaf_6_ok a hF

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_1 a) hF
  cases hc
