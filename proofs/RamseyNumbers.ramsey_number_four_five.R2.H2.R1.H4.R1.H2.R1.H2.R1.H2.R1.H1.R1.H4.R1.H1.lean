import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1`.
Each cube in `bin1` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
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

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((746529, 21, 38, 26, 73), [(123, true), (125, false), (128, true), (127, false)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x1cb2fcd73f587ac59f670c148da352ce68121e6115477dea0a2b20010a3f9a3ac4004452566ab0,
0x56dc07b177a9519a8eb4001804b192671406692a625be610c08c5a3638c1ad000762b2601924b2b3,
0x68ce66117c78eb50029fa86b3ad1cb2fcd73f55cac5234b19f52dd45ecbb3043c68ce6611b90da14,
0xadd8e8c59246e5e625be64585365fb57ab8000c1399a3adc006117c78eb6000bf3f587ac57e67cc1,
0x4f0a2ad000ae0c0361846f95477de0624325391b3a16e45d787215695d91304ff682b8001875fab6,
0x761924511b625ba6f83d60d842f0c05e17278ab77156e638cb8bd4b54dd4755df8121e5206028cb6,
0x97992762156398c444bc615b95e036751c545d4b5c9e232d6eae40043110ac2a6ad2b560292a46b8,
0x649d88555d568d5ae800ad580a4a91ae584635be6251b649d88555d568d5ae4002e8c05697eadd90,
0x6e9be0f5858511163abc002158458e6251146d856f18c7a9ae2f0c35e0624bebb00184635be6251b,
0xafc00355d9569ac83abe001d89fd5caf400602ba2e8c056987adebc7615d765acaeebb0019246d89,
0xb0000afd9c5590d3397845d7a585c0afc00a6d1446d5377d99a66460a20452c04a45eca5161a591e,
0x10d446a26655477d0f0a14b812c10019c5590d33aa25b1547a6469441505dd65c5c059dda8ddb3,
0x635bc7aa02af95d95957afd7bb02c1b0a0452d0f42d997b161466ab4391a47cacae4002088434ac2,
0x751d5520f456a140f5bf6c09d766bb002b9a7ea1aa6aaaedcb2fcd73f6b161d9067cbb306b768d84,
0x4354ea8ac00014048999b0000354d856ab78518dafc0072cbf35cfdac59f306b768d8d489994814b,
0x7156e32d5377e46b02c0001114899db0400306bfb029212dd4a454bb0000a7ea14bc93b01a3674cf,
0x602c40015d355d9569b27583c852bf0d9b9616c3001d8aed924511b625ba6f83d60d852f1785c9e2,
0x33957539699111a002c1a910e0010d466ab4391a47cac2b000a8aa3a8c00ad2b944ac1b0dd8b02bb,
0xb1400570cb3dd56642570c9e15d1175e961702ab001cb35d5c47c00601cb2fcd75eebd7a5905b0cc,
0x63ac7000cb3deab615116754067d9c2f1145c9e25bac6000c168d40aad145e961702ab001c871578,
0x3718768dfbb200064dd85750e629ba6f8176111ab16c65711446d5378183538dc31aab5698585511,
0xde518f9710221ab3000304fe67ecb0019115e51b28006711f558fe95991b24004b19c4a94060d62,
0x2fcd75ede90596c33ac948d4b519d4b2d91af67eb306a0c9df551539a97170a3958acd0021e95954,
0x3326a68d718e6ce001c472ac46069fa86a9aa8aca8aa3b1d10ac2a6629ba6faa505d8444ec8601cb,
0x7c0d862ad0002394097162a6a7c1537814f538edb3c0035ebd52dd40cc6a9fa575b02e77a4753972,
0x3590776a415955b6d5b3758750f0b68519f0d8c47ac5a0ee479f96c5940052ecf7506ab3c00589a3,
0x7023163ad1000575c5656282a765027a95e611cf701b5639b16fdc18c5ae0f62f594007c21a5780f,
0x9a96e779e2911720b8bc5eed273df07e18a639b16e631611650015e58507b48006282a409ea57984,
0x7818554c212ee6a9087bb3c0035cf7601c95f97fa86ce00113b39807257fb42cf32cf75a54661d65,
0x39acf00165a96a3b394b752cfb4d7eb49c3726b459400a7ea1b4c005f981726d2000d83318a6f94e,
0x5faa1a8ea544c6a15dda85db50a1e7169ee34d4fb5000600bf5ede905dba6282a3f6b1791a367d84,
0xa8deab4d8412cc092c7eb58001a857359dab55bf7ac222864b4f04ab58000d9b1851c056ed500187,
0x6e5ea621131a8d676ad5b6000300dc1f97b92de9056d70014b7503cb50cf24c53b591366aa562126,
0x621ea610c03707e5ee4b7a407b600044c57b655e73dc07b9b1169ebb6800359da6ced90003cb5d84,
0xb55b96fe417ad84168223124b6380786de901165002dab642a579f0b680033c53b61d47580d906da,
0x7803253a7e5e16c71e475fd729a971b3ed632d46b617ea86a3a951315eda7583c1aad4359da035b5,
0x32d7f5a55695e440c9df53954332ce61da3a8d07a955e2211373df06d6d134d6f5940048d65551df,
0x1a9b5751d66ccca5bde0789541f6ce61cf75714b48ed1001fb7e82ab3800645656711f57192601c9,
0x77d4e18c0a7c81379de81682f23a4795d6c0b8ce99d697a00066aa5615bea8d8ab4cff5fad400113,
0xb446a6d5b1751b96fdc1709840ad8a0aa1b300ba8c5875f9510cc3d7ea9f8522f6b855766428fd54,
0x61d7e0cdfaa7e471687d77de718c137c9e800165304d96395e731e871dc95b1802f2cb59400b5113,
0x6d5b1751d66e5b3610ca86de85bde0789541f6ce61cf73718367c6f485e8001c17082b6282a30231,
0x5ce470c9df552d040ad60015e1a9d673df06cdb50a8ca7b96f78973b4400304d9b518e579137306a,
0x6398c311046d5846e5be9d0367518a0f9029d954b440078a475396f0c9df3b554b60007c18a0a9ee,
0xb58005895b8518e3105a7ac1315de99a97b67104b58005c6d135ad65895bb61725ce6a671924fe15,
0x612d678a475383277d54b41023b58a53df0b40005cad67c1c06282a638c07ba3161c5a649e79a857,
0xb46d05786a759cf7c1c06282a639b16e5ee610888c64764972b6a6ab4000359dab65d66d43cb55b9,
0xb4d7eb4584300bd3718a6e97b60de904df3295e714de291d4e0c9df33154594006f9ea0aad100113,
0x64ad5001e291d4e0c9df33154b40005f9a34b140671e800165721cb5b1c7601e86457fb42a5622a3,
0x629893f6d6000c03718a6f983b580046d2a6712a002a5622a3b46d3610c02f4dc6047e60e4846d1f,
0xa96d5a8ed3b4ab8b5400b598361ed1b6c005e17245eda0011b4a91f5fe9f726b8606d8002d6611be,
0x61da3b4584b6ed860cbc5e1175b8cb5712c9797eb6000a9585a8ce6b4ed2b6c00b68bcb6d1bb611f,
0x5940047d92b6c00b591b671066692aa7d97b6000646d57894eb62d6330e846d5477d560ca57b5400,
0x17eb49c3726c4aa400aa6aa2b0ac00165b16d5304d96395eb6187b4584615fb62a31b6d2cae2b5,
0xad4c03fda0ad400629816f9f0611623710667eb50029f65ea9aa97f41ad865ab4001c3726b4606aa,
0x1de4714eb8300dc629816e83db12c546d56aa8005eed7751e901c79882c4001845f1e4ae000306d4,
0x3a0cc55246ad5239f67e0f9d45b0157a6c400192559cbad400aaab5646560b9de538cf3a0cc55246,
0x750110544a275e47993c5b08a2f2aa000c03718a5eec4644c1b2d9f601067c162b10009582e7794e,
0x53ec4002d6aaaa1a8ea54aac4611b96f1be0ad8a0aab236192551df781239194e33ce824d6e9ac3e,
0x799310a562706d70016c91d721f5df91a6b0f9d487a040549e6fc287943d2122fb5400b38d0555e0,
0xaad5000d9b12d52f0ce5eed71f5e29b16eb100077de0918945ba6c9ad730f9d487a04054a418024,
0xb119168e569f67e0b9e15b2d59183e7521e810150a1e9794116fc840f62facc0055102b55557c1ee,
0xb10005e16c91d729ac3e7521e8101512828181e54f084174c395459159e716400aceb2add9263923,
0x3d5f056c5900123b119168e569f82e779e15b14eb3df053c59551553b4590024616459000c1b118e,
0xaa6d1a8584a8ea544c59b212a62989ac859002b3629ba0f4596719272cbfb24fe630ce8516c566cf,
0xaa80064d65ae9843f6d161d65000c02eab756abc2feb167d650010c442b0a9ab42b16576033aa987,
0x59400b58f746d5cacc00aa69fa84aca8ea2b1eabb1985571117c11467561502b200184635beaf98a,
0xfab20015d57902aac00b15657615dacd87aa590b469f2b2abb1985572bd4451b63989856b2568d5,
0x856140cc3d1b5bf95db10b9de73d4f34eabac99c64ab1aac009f67e5b2475c97342dda1f49e75246,
0x5b0c691d5a5447e08a11908c36b01d9c23e5a40ba028c2448e8feb2002b92eab756985445136758e,
0x55c7b941f00019d49ab473df06d585310bb219ad845f00015e359529094e53cedad00095e7e55d78,
0x2e80a309123a3f7c0000c9e102e41041f04466666985498bb305b36b5d68443b568308f8c68fc1d,
0xb1dba762069215d03c5d08df095eb255cc656951856119098c6b01d2f1785b2471f82230e708f969,
0x9b022ae4005e16c4d2475cab20014e7887e9201746aab00187aa590b469fa85842b2a3a8aab62993,
0x8f81d78a445a4ce9a572b18000eca67514b721cb5e0a54f2c4002b2720ce5716943e445181d5ba3e,
0xa06c80015daa8d8330f72f58a64dba55c968180faad1860648ae4327840bb1887571c8b1c0043ec4,
0xb9e190c93b220e096816b1ae326c80015ab22c80029fa84aca8acf001181de4d55c2e326436b82f,
0x78246538cf3a0935ba6b0f9d427415128117a5e64f16c228bc59400b3eb85b0ce9f8fa5a47793557,
0xfac80029fa84aca8df0001657c2d6b1dd864c33360c03f584635b96f1be64ad10ac2a43ec8551df,
0x1364d0b837779e15b80d42e3e51ad70009d28dbf3243d56a14b5400551e09194e12dd43a16e42e6b,
0xb74005b04d9f9e70eade0015a3244f7a56c1367e79c38b7400304ff682dc0003d8515a3244f7a477,
0x851c85696c325e913edd001ba6fc2a625b0482dd852de9382e779e15b8934d28510d719ad558ded9,
0xf6de8515ab7800274a17aca10003e52e746b62c0a98979df3296de000cf3a2d5751d65a6dd0f6d7,
0x33a4d5a6df00247939e95a41332cceac97224ddf42d55285d47583e9d1b3b79bf8ddb05c685b7c00,
0xb79d42744b7ae46082370003eb7a46556de001bf275b0751d6a143e5c64655637b6637002df5b077,
0xaeec0360c0649807258d5f2c8b717f620acb45852edf8b7557b7cfa5b247939e95c96904d0b32e37,
0x146c0000bd6357c855e97e15a56c1399a326b5718adaf3117391e776c1eb0ec3975abb001d864c33,
0xac9340c88777d535c9e272d6e17279646666b6c03717b60de97cc13b00006357c855e9568138a9f3,
0x338fb5714b5a6169105277d4e5b8324d26c1197388ade0017b5f0dcb7400b45852ecc15fcacaec96,
0x64413999e66b429816100415a888b75c5b4a16df000c1366cb6159f6f9894182a4819d7910d5b1c8,
0xb01ba1ac2a79ec0001bf7aca6b80005b04d720ce52dd45a6160f2445396e4d174784320a02495de7,
0xbd37096b797f620acb458560cbb482df7a41313cb756a15b80367514b72178b02d01fadf002b2,
0x8ae2a6bcc45ce47b403277de1aec8cb806b6c1e7a142a54c51819c872d2011ac0aec006f9e40aae1,
0x7e02856de799a3204dad5c5e6a14296d22baec007a41313ee1614bb3057f620ac7e15b99a326b571,
0xb76df6361556abb5b1c82f0ce3e95c5a49613644b794e5b97f6213442cacb45747854b6148a858bb,
0x3dd93605c955e48aeec5a495ca451b4526552dd554de0625ba5216e81823320ce03c75b6a3d16400,
0x55d5cb050e46d147c19954ddf605c9418325fe574b59159400b345959512b050e7c2a98dd5db0ccc,
0x300ac1745e49a37002c55950c442b0b5ab3b611b551df6455c0c8cb95d5659400574d8330f7acda6,
0x2c4c02f9a0b00006457f95cac1eaa95b2471fe7134db5aec007227e55aa90018b669ba6f9066117f,
0x48648680462f8b125ccd4d47ab340035ccb3dda5601c95a55477de092032538cf8dd13aecf8419a6,
0x77554781846f1be6b94e62cd23a2cd5bacd001a6629be41984370de67ed8000c03f6216958071106,
0x2b11317a37001cbaf6bd000d8300fd551df781846f980724325398b920e844d69aeed8002d8360c0,
0xcac0002d6aaac7629c46e8bd606abb3eab0010c442b0b5ac0b3591b618a6eabd69580726485fe37,
0x93a475a47fa00c49f02f6be4386010860000c9e102e3e0ec3975ac7000bd370a6259838fab902de1,
0x3c5d47ac063615b1e57ae496860fa645063e4be2c165002b9ac9832f2b900096231de3e87a5e16c,
0x1785d49a370011043a18001658dd5d360cc3dda655eab44ac14398b6e9be7c2062a09f6158171248,
0x5b17291eb9001a6b4a9fb3df02b218629ba8de486001772cbf35d1f5ee6d7a5537816c5b8ceaac00,
0x335ea1e9e206ecd0001708de99096c02016074ce8f946b00009218072cd747e6d54ddf780325b8ce,
0x8d9b2b60006018272cbf47ebd2b17b642b048e216454b751d5520f4546c06e9bf62c3644e311a984,
0x5b2471fcd034d9168db5af67169569416de001c83395c5a56eaee6c3407fb78007824255021759d9,
0x5b1c85727e642b0a9ade002477a47f088133c1e714ee0000bf411a5b7c006e98b44513b614e1eade,
0x9b18c55a3195d90b8000b35c4726d15f984a7df02e8ac546de08c5e909135387a66aa5616df5eee0,
0x5786a759c66c5b56ccb8aec0008c5e909135387a0756e62d9a616064fedf03c705ee3eb80225b1c8,
0x340cd222de002de35ccb69580711c95a6d15f984a7cba2b151b81ba6fed862c7a44513aecd033497,
0x8c5e909130758b81a1103ec7aec006fee00dae3002158c55ab8800602cd35ecd001d68d9b2b8000,
0x442c18615d62dba7c17e7251a05d1a00187aec3277d54764d56b151b35c4726d15f984a7cacb8ae3,
0x575905f8d59795a5721532d8c2f178b69e245d6eaec00aaeb94690cb3d905f9c9600d7af51a002bb,
0x62dbe616cd669842eae2b7d836311bb90004411257590764d5915b27595a15a157ac36b3400432cf,
0x4a98935d1faf52c642e5002e45fa9f7c0ac8605e44d9a501996951b47ee4001c772416608ac17913,
0xadae6002e46e98b44513b957ea49c9a45822b12a624d747ebd52dd4451911a953780cd1eae40029f,
0x5714b751149786a54de0644cd7b54fb9c006e9bf62d114aae56269235e91af54b751900d9108c587,
0xb9ee56f98460cbab88bf639a5410dd68ee700292ada912eae263ae735da5625be60d04375a3b9c00,
0xaec0066940665a546d1fb980071ee605acd61ee762d9a6f984614bab8adf60d8c46ecd0011144d2a,
0xb99be2fd114a98346800aeee4921822b2cd5f9f0862e64452ab95be60d842fcbab89a563940375a3,
0x4957e5fe18576aa37abb0011b60d993752d6097f72565001d85951ab16bb69ad2a7df0502186958a,
0xd83277de130deb54d74190564d2e5002cd4415d64cd8b9000ac18464cc0b340060a9fa8197726a3,
0x720d78e54bb9800441128615d64d907c1d93557e71dc96c9b47595a914165b180851c833a7e35d8d,
0x8e6e77103395d570b9de3b56fb9c0005de90596c7ae7e1583277e6a54ee7001c7726459816c60171,
0x2a5af215266c9d60dae65facfb9d807103395e7e55c2e779e15b0ed0b66453df125ebb001cb35d4b,
0x810150a24679c20b9400b6d65aeee4b96b06698457593640bab7dd9569835edac8510f84e106b8e3,
0x1586149a1f2a579312e8001c4724330b9de7867e5b2477a57204e6ab946f8e16f5cd71342e6001d4,
0x8a2e85fa459507712cc3498842a6102e1ad9817115e1f79c5877c2816000b3d5477e510a06079d31,
0x6698461d93640bab7e56569835ec378518c9f50fb998205d807a5cb0596c52dd433a045a5468f808,
0xb9e1ac8cf24ee9000584421864d907c2199597e71dc9020370596c8f9c82f0ce60d4648058002b0,
0xb5c0093a4d1deec001f56c2855c6302a4924f6eb0000b2263e904a5040757cdfd60eea002569f957,
0xba9e190c8bbaeea001831bdf3871885ccbebb8002744b7ae46082ed001c8338fa5a6ec55ed5b5dd4,
0x5c81313cc955e4e5a44932eed7514b7402fba8a58f80b90c108142779c54312646bc58002ee37588,
0xb351044a1864df0a8cd8864c03f6dda818d69580649c472614492c80cc0f1195aba6d75b2b291de9,
0xa7aa81651a6510d4458b6e9be0f585aec58b1565648bf63214566c8442b01600064d5a3d2c800058,
0x6e9be4b83d610b7165db6b9aa8151a00154211e08154e6a8e75ba95a51965a543972b516400a72a7,
0x211846f2eb0011c4b19a50d2e65aea002925f9c9602bb000d752dd581149520f464ed24551c6299a,
0x5ed397a49c6fc13295ebbc0006597f2f8dd5cd8387d391484a91aef001be791895ed392d8a2bb800,
0x54de04680060169711c90cc2e786a90a1785b2eebc0b62893c4e493624836ea700f5aa816a900183,
0x5fabb72596ac582bb80046992aeeea64d9095a7d55d4b751d581149520d52e8c939ca3baea94516e,
0x304dd696f2001a35c61f14861919310544a255e54e5fd20ef2001965fcddbc4004451da769fb4a92,
0xbcd7bbc1e98d813295e7bc8007f4e20298d82af30014c751d5812f052428090c9bc516a8ed3a76f2,
0xbd14c751d528d49326f5000d57654974db2bd000bc8d57655a525d575e031c80e6aa430988e0953c,
0x811490a0ba326eba92f6616f2bdc006e5beb45e462d88044d9306461497d45af60017bbc2e1bc000,
0x64d9091e569f57255c2e7866abd6f7355d956949755d780c0e6b243a9025b4585bc91a0014c751d5,
0x270523e2f70011c4da9360cbc5b2475c932a56f2002ee469c872ec55e16c71d92aed80711d0ba833,
0x4769da7ef8002dd7a413056460801a79debbdd1d6597f65d06bdc0061588305a53750660d974e516,
0xcb5a64e55c2e779e133d6e24e6b46154be4006597fa7ef1a757b435e9bbc153e24614aef00111,
0x20df52d948bbc000801a14a1f5ccbe31264621af79de504efb0017b60de94e4130549c919eb082fa,
0x5502e7851824ef700247bdef8a9185bbd16a8ed3a76f9be8bc5e2fb77e460a0240544a795e94e411,
0xa09eb0f4a75ba143cc380bc4589a3f79842be5164cd9689800a8c52142d331e9d5be1cbe40091a4d,
0x9196e5529789800be2a4616f70544a052267826b5ba26001540851824c447863e9042e5d09a6fe44,
0xcef264e9b360c0531d47558d81149bbd6c720bc33a7e3e9485197b60d69a693989a93bb0770b9de,
0x3f98171188b44fe0022672cbf35cfd52dd47558364d484e536128a232169ad64d8980064980711c9,
0x64cfdbbc0062e4d72cd73f8fe001926018971136b4593620c0b724d0009c52dd54e54952189664f4,
0x3fe26002266e5be3f91cbe19362cfd934fe002ef62e4d72cbf35cfe7514b3f8004759665d424e189,
0x52dd564d8a6e9be81149521154b83d610b7165db6a9ae8145900192601c4ba993301846fad162d88,
0xac916695c87e161a5c0072cd752d53751e09196e054ce7a56c93400a569789800be19a899cb35cfd,
0xa5a4d64980711c90ce9747537658590019aa5dbeb458a62d883fe9700184614c02f4de64c965fd43,
0xbe40087ccd5cde25bef7001df91893054fa7a56cbbc00476f8659975fd06a5c00b5a9816693b7626,
0xbf40031dada225d5a6fc001e0bbd4e462ef001965fe9fbc4be41a9d5ed0dbdc522c5e0bbcfa53ab2,
0x87efe5b0ce3e969284937864404c895bde631e5d6b62c8ac2b2840091efbbf8005bd6377975225f1,
0xbe516a8ed3a74a15ecbc5b247bf9df91828055e5991738c21f214a1000c4991af99000bbd5414918,
0xb5d6c91de9bb413284004daf26f989bbc00ba993360c0bd54c751d56349d6e5bf55e0428d496143d,
0xad40091de90801313deb2ddb0275dbb5c0064980711c90ce97a90a1b76ef64cd83014c7518d275bf,
0xa4d81711c9a54334cab57a6d705646164005b0ce3e96951ab50fc4dbb2418f8cc76c9f6fdaa6c0b7,
0x5b8e855e885bd4f700590011c456d6a6295a58a1000593f8a172cbf35cfd52dd47557b64d499351c,
0xa4a94be0a164cd83f4c0531d564aba5254846d14625996fa2c4b58560e9f594bc36e9db69e26b50d,
0x39d1a00192672b13f80028593674d83f4ff531926460446d1495a7d55c51780e85b8a10011a166c5,
0xa4a942851a4712c455923fa95a58bf629bea61832840064d90959573f9149f54b54dd5781495216e,
0x1923f9cb2fcd7b26cbb497b52dd53399147115525485b256629ba39de9539de05dc40b91a002c5,
0x811495226a2dc7c2a16539cc65a484551df81646181aa12a674f174ac40051d4e7823c551aa76d65,
0x8565000c62115477e0591828181aa055e55b0ce5a65c99c2ead40072cbf35ecb5ed4b751d56464d,
0x6a8758bce26397b2ecc156d7f7e2b1001de7882e9116933a695cab5001d475604524b7ad54e595e0,
0x5ec7238af90027e9b038081e7bb400629ba6f83d612b1601c472565531dbad54e319496b1d782203,
0x1cb35d4bbe400711c90ced1612b763a2f0f5bab802abe56c33aed5baed00247081e704c3a7a67d,
0x2e94c551e0611bc8114e7aac2ac400525d3755d7531d96b1aa80ef9601c4ad6ed9183e32e6b5baed,
0x553917d3c22c957997b044bf7d54839ea917c00b4abb72ef975548524f4aec004711561eb1bb4d5,
0xa01487f4a24e58920e2c7942504ee5aa4005a6a99c1486a9a77f60b2883d6e939626a9001df9184a,
0x63557bd4c9bac5f55118aa5cb3d148aa400601c4724330b9e19f82824c8b255785b2f090e47aa4e7,
0x5eef009890095e98d93c04ca579cfe001d475604526a9468003f91a64cfe002b164d90354ba95a7d,
0x64d9095a7d55ef54694cbe54b355d9601c4725c85255a75c2e785785b2036a872039d06b0d2bce43,
0x6e9be0f584595c42dcdc602cb646896b9aa815650014cbe4cc3618071193ad5155391a002bb3fab1,
0x360fd30180712dc0ceb5646569f6a955ee9bd4c9552eb17c5f0011c456eb538c9aa40064d1c4558a,
0xcd919faef5b184b86a900193674d83f4ff601c4644339fae95b29591d7259400469d47560452565,
0x596a9605c40ceb5ac6ef936954c85f002d6629bea6184898bd5ba96258ceacab1000fd30180712dc,
0xb257b64d49320ce3a16c71d477a415102460863c53915a4d8171033b86b191ed7be8590005fa4edd,
0x11ca4edd605c40ceb5bcae15b0ce5b932a545f001d816594284fe17d9272cbf35cfdbe5d475548,
0x77c3224e6c99c7e5d26e93400ad496538e85a65c99c2e594006b9aa814fe00293605c40ceb5ac4a1,
0x5eca146915755492dcfe595c46001772cd77a56c33969935de781e25d1531fa6e17c005396e33154,
0x69ca1a4eb88996c5b8ce17c0045554539df3a0cf24d6999e5c0b8a10019317d8a6e9be0f5842f4dc,
0x1b9808364680089536624a1002db17cd83f4c05754c7518071033ad6efb59846e5bea60360aa02,
0x56eb1000180963faa4007ac362760c4e40f19a3e9340032cce1a4875b13991de9275bf04c227ad65,
0x58c00672c2b258b50997b5d6858d5b31d63001ee7c497b5c00b72b15fec90018568142b08002edf8,
0x33cc924ddf1042082deb0d9630014793422081bf77c362748b4e4699d963a5d8562edc8c97f5c516,
0x26a447f56e225342840091d72a556358c00720bc5218c82e0c6a8753ced70016cac9e993a4704d63,
0x2842a625655a6d75e16c7a41358c3b0c9df785eb550362760b831396a8400400f1c0c93cec793559,
0x9611ccf8308c784366fc327ac2291d63000d83f4c05754c751d5601c97743c525a78cd1a61225,
0x2600062da569942ba40067ec2b94002ecc15fc8fac5198c971b5c005b97278ab200247ac972a564d,
0x4d09611d6333e0669c4251c8c786850ca4e559d0ba49890c0c904407f58cb9615b5c0c0002b26224,
0x11e4d0c88777ccb552b24d00c001655a40c720fa5589693a440c9df7856e551744d00c00178aca95,
0xb0a97671630007190440038988318c0b5fd260001086f7f4980015d531d47543c03183624bc81978,
0x330f751d5c7217821e4d11c8c78606626e9261d40f0697cd633057f62297ac614630367f80c00185,
0x119e181a0c0c989ba5a795e85261a0b959fb454241988030003057f645168c971260007a6e104c0c,
0x93a570fe416aa852619f6169750991364fb2c5650000c5b1c82f0ce3e9566316925a445ba954d174,
0x21ddf32cf7552b24d2d7001c833946571565a4f79115d531d45ba230f2958bd345d046786060cae9,
0x32d6a618a89a0611ed7720ce559695ba4403000030bd37096632d759583625be030005e16c93432,
0x100f33cc0088cb757441331e655e445b94e4d174229e188c004d95da6ccca695789a445b9650011f,
0x6fae10ad890fcd7be5d475641270365254888cf37988a4f04d2763e3309b0fc005d08a7848a00041,
0x720bc338fa519690fed6a618a6e9be89a0608d845b9e08f1531d8f72dd4c755490fc00595836e5bc,
0x13e41bc1d41c441001ba81ac603cf3002d6a618a611ba89a062f6b25c9e203c0b32c1db123e22800,
0x3b0e5d60e4002f4dc3cee9104b75255a80e151c4bb3057f64697999ad1040063985a5c7100041,
0x854395942aba4f3616c2a5d96644d9578887b841001ba8181d03ec7594000aae979cc162191a5cf3,
0x37591a5d9950da62ee666b43f000c1375a537400a553488c004da9b55e9a9e6265c953789cb1058d,
0xb843277de104c8a88eb25c9e232ce854d4772c41625ba60c515945c371fe84e154f18d1c5b0bc689,
0x285817240c0fc9611cfa33e065b08c7858ab8432bca47a6d7289a9a60d892fc0c0003f5e16c935e9,
0x338fa5b8649b03f001826998b4ac41001e406e47b4064968bd69c3f00293b740c71180604fd03000,
0x91d7f05dbf5a5160d8c88c8405ce059908a0015377de00c96e3396c5ca471c400469ea0fc1b7896c,
0x8c9396c171a14a1001164cd964cc006c1b42ddfe0001d08a3e370001d9aa88a855c4a1001c77a64e,
0x7a413284002856c91c8a06d857a88a000ce3ea6c5a47e06e44461ea1118361641371bf28436270b7,
0xa748a0ee4d7894e4603f191833e96c7a65a05dbf7f89c4e43f0001b79ca15b0fa1907e4624d001c7,
0x20ce3e96951a418f876075e2326441f9574543f0018a1051cb2d5d644ccbe14755d88a9133a8ed3,
0x5754c7511c7758469d1a1c400601cb2fcd7af4fdbe51f751d55ec3c525481c43f6ea0605de95b016,
0x26000911699a67547c8762657ba49858da07a9e45f52b621063f0d92c098000961f91822800360c0,
0x8303269e4e95d69a002f90c2b0c5bc7960504c40039d4754c805548965cb081893cec2615a06592b,
0x27d5d635579113c3de155a66947c697587519cc82600006d8a4715d635573de152614e46047231e1,
0xfa33d6c53a47460327848c2c000228fa2f4cf5e16c5c947261ba6fa060898403c478f91c904dc,
0x711c91c498788b025918b414e5b0e8331c85a56e5754c551d4755df4703c524323266c3f9569700c,
0x84d4c0be820fd9a17d966712e0fc0041d441845f002ee671913e15e18dfb511a60fc0017eb90303f,
0x756c07114b5968d845ac0fc009b11f5715663180712578540f119909065c1d8102dd49545ac7563f,
0xaa0882b0be5fc98001a5658c12eda323d3117c00629876e9be818236103f0c9df785545d0c652551,
0x1ba6f823075838fe3e0ee272c2ee6399d17d422c0006145f261a3698c12c00038d071cc52a9d0d,
0x510c12ec9823e278fc213cc006f1ea072a93dc00675a34ccf830452615b989c363cc00bb942674e8,
0x3c460403277e8da09b22c02a626e93dcf36599f7e0c12eda34ad316b577999da5783f000e83cd85,
0x4701d6e98a2c0004614e0fd1c57590319495455a74dd575e1583603be54b1d98d63180711c99b26a,
0x2c2db64e6c454330c9c477d4e60154be5d5319492c0000fc96111c4600d7be51f752bd9b03b6423e,
0x1ba8181d1747402d3c8f8a53e80025864711156014e552f9754c6524f3001c82f0ce5ed695196e,
0xba51c56a1583603634761d4e25eee17a4073f6ee3a19d6592b2c000614c12ed7f6b5f899a74578fd,
0x71154600c6be5d5524f3000b05e16c71e470c9df784f34614e550c6525d575ef9601c40ccfa62989,
0x5a5465b83f9b11f559807125711d908191c6283f002db64d15538f391d6c33a6c5b8fa000320cddf,
0x47230c65255a835630011f9fd060011c4558a53954818d23187675d493f40091d6c720bc3397b,
0x5255a75e0d1d8b0001e23eab92c03f0c9df784fd5759041980711634614e348c65255a75e0d1d83f,
0x970870014753a3c3e80057590419807108a2c15795c32785634614e9116932cce9e48721c00348c6,
0x2b921d1c4558a6e9be1fa0608d8430c7675d493e8c653154751df0f0323fa635b1c833a8a5a556,
0x5d02e7126e601e4001785b13c7918005cbf7a57b790007124b128cb5a64e99c2e79000a2a635b0fd,
0x25c99c2e92c000b40a8be121d9f80014c551d4755df78149324a83f8fd1f893790ce5a56e97267
]

private def ch_0_1 : List Nat := [
0x306579f97f68c2e785724c4e39a8633b558701cf5c5aba9cacaa25a002f8baa59001946458e3064d,
0x711c97e04725a083f5ac3cc00968fe1da4b8496932cce52c3e1c86f5e268039f87f5f80022f63a4d,
0x33a7e8257406a6e79c7e07a350da147919f3d5082183f000bb38486790003cde431949755d7be580,
0x650f3539de782b57118005dcb2fcd7be6cb751d554d7b68d9108420525487a66a3ea422dd6c2a076,
0x75d8e531d96aa2f0f43c8d8f3001cbbe5d5525483d0870003f21edb64d1c4558a61dba6f83d61259,
0xdca7296143c63e6347038a121b8f300236b8c3c851e40011c4565961d4e652d1bd5842eab7525d5,
0x4e49a7e000b6c33ad4f357590355d9bd2579f949569d575daa55c2e785783480d03a432413c7903d,
0x52e82096d160e356758e17ce826098002f84cd851485f41cf868e350027e5b247b84a1089837ae3e,
0x1d410119ac08cc33897b630989e4f155c98000707e032191df4613c5445c8ee3f0763e0eca589dc8,
0x519748f8443a1a32f8f822030000e3510993a00057590355d9bd149569d575daa8560d80de46340f,
0x79cf80019a68cbe25cae4d4b81e85e335131cce8000320e430595e18fc2a0ade704de55b1c83394b,
0x1cc7300178118ce9fa065b8380aa6c79c22790004f05c29ce25ece8510972f9919f96c2964728453,
0x8fc2b030009658eadda50c1e43e0908fc1081a1262c7368ce83756e1bccb0c00038edf2a46f44d07,
0x610bab89496b15174dd575e036c94c6aae330c239081d0c18c2f0e25e16c29c751013c81862241e5,
0x60d896f830002db63215564f25255a8ed15544300000caec3f21d80711c93ceb92611c455dd61ed1,
0x1d47490474000d732c30518300011f570cb5196e78030575544547300127a543f0016eac8bc0c11b,
0x5216e318d5338c851d5764e79642b31d0bf995836f1be20c418aacb646f86668b3d5ad0300062606,
0x4f4590019f688c116000be28b6b43000058a3e901640cb1692a503f1cd2c46d5d0c14b54dd578149,
0x54dd4755df525480c8d52e4c8949836e5bc6f8a20d883628418562a160f50c19156cc1365cc6c463,
0x616f86758e502155fd5a364c657957b3a7b220740014b54dd577d490c8c69ed571cc005e2da7154b,
0xbe12b6748700299aaa96390df4609620c001d19968af8304d96395e856ce5688831a7b55c74000e5,
0x6d58a6e9f205ce8001e1231caa117626000164737157670dcab45831d18220c87665404b59d16400,
0x60a9d305cc63a15568383cdb144d856f9ea628282022a3a0006fdeb058f3001284c1c65e9996ed2b,
0x38e8be1994b5823d5be7a98a2008000183614e53d4000a08080e2a568800019d644f9578633a29f,
0x40149755d752c72714d15e08000265165003acc553957460980ca7b95d78b699071647521d3755d7,
0x5d1c372859b450060c831d18269887501991640064cd84019054e507142e729763a0005b88064cd5,
0x37c6495d5655ceb1d0004b11ba6d86201de781e2b68e89945971553351505223b51d463ac5900176,
0x1c8f8001e29408a55cee3a0005b9747788300157942575383246098200004bdc5570d4566156358c,
0x318d555d9394257538327851858c7400100201933ac7420c7400178ac9c557100200eb5e800755d7,
0x5d97820dca346d13e18361149390df3194e779e29408a0ba535e8005e874571c55d883728d13e149,
0x790c63ad495456e20e3b715461640051d4e779e2942da37c7e94c2e72976715505223b79000571c5,
0xa60fe60ce22dcb9525ac790f880ceb56483714740005963c7447115a5a986197a400d4629be60d84,
0xa3e90a503f5c0597607435500525d53e14b7157820cd11640064d1c4552c76d8a6e9bea598f0f584,
0xce9194a570b9de7854e10dd43b8a214c749443c8515aac1947a2a64aab7b507400153081f41d000,
0x3925160dbe0c9ea9481b1d00063d5c9457a001765e08370dca346d1610e460d1ba618f63296b8a94,
0xc88a0015c4b11ba6d83a64b9a5a94a454b521d55e800360d5401871d1c554ddf9557a4b11baa990,
0x2294e3b88a0012c46d9360e0637c0f229903314e55dde9100b04a3e7900094ce80748a8fa5202de1,
0x5e083728d1734167918f22ab0672a6502a5699624a91374983395b17adff2817a0019381a5303ce8,
0x761934b2b063d9ca99949165195940a95535892a715865d9ca7ec2e779e8538cc5e8005e9c573976,
0x64c3d4b2b063d9ca999491656502a55892a619837ece57a18e33214539de5642e729c55d9d20017a,
0x672a691540a95a65892a619837ece57a18e330bd539de78a501fa530f42e72a145d959715f8001d8,
0xb6a9401691791505223b1d000715cd5d88372816791e40008094cc63ac235456e908800012cac18f,
0x3502e7861e10c80001701d18a6e9be6117a351d27e1938188063d9046e9b994cca654e55de2a5a44,
0x3ac3b750720ec00779e15383231a525687e854df6317a002b07e2a62e6a560d2a54000761d295993,
0x62dba4b83d56a14228004752a20000629ba6f9842015064e0694c0f5e97402cd1228e83724153a52,
0x4c5a2304be25d500009637d8c8555a3194e231de3a000360d561ed1610e460d8cb88806159aadd94,
0x2298a0edbe61150ac19ca9940a95a658880709865c5fb0ec0064ce85411d6719d501500018566940,
0x2a7aa0ac1d000589c27ed71164001669ca9e9eaa29f7c2cf2b2181d114a551763e945d97872a91,
0xa7df0a9880a957a00170a569422a9ca9e9eac2a8a7df0672a61d140a95a620059618590028fa408a,
0x5e800471154b18a6f95477de063d8453859956510ca52b687e37cee60d6ea569422a9ca9e9eac2a8,
0x989840ba817483d0e9ba6fc2a6c1e7448147514c790008515a325b4449aa69e0b748005e95d64dd8,
0x614e6398006fad1619872019a62d883fdf80018f6411b450cf301865b8936352f5d97872833b467b,
0x9194e792515c114a5517a508aa72a75d9caa7aa8a7df0861f8610ba3915a60d8c850800f5ba6698b,
0x615a06411144d0a9444c6705198662001847e2d16097f61edc96800a72a7a7aa8b3e350015477de0,
0x739765e08370dca9692961ad198887665406752d63e5655c2e784ee24ce60029f6097fa74c1b70d9,
0x610ba300e460d8c202e26159aadd2e652620015d760e6461275c235a3d4c751d5811492e8f4521c5,
0x524ba3d25a521ce0ec00a729e9d4000fe969d000989f89880045d2f5c16e24e513b832b6a5299c00,
0x5454975e426a8755396e3c4e60003b5e8e6471154b15477de063d4e99d7670dca98a9f9d68f531d5,
0x778eb5b8f1000e6ae8ba5255a75603531ac764e6001154b27463d92a6253775896e9be08e06610ba,
0x98800355d95255a69e0a828002e8c05255a755d76414c765aa388753e206af2b7609c40ce5755c2e,
0x919e479000916519597f5505155d189866271182304d96144c44c51000330b9de786525b893b68ee,
0x726f84357f614bebdc52956461fc7891c78001d2791549617fb7194be10d614522faf77900077de0,
0x382daac9e2a216f1e0001e2dc689915fdc7be10d9618569cbb871ad5b4e09f2da7896f1e00060994,
0x525920f62c14590791571e154539e0144001e03371182b71a26457f71ef843658615a72ee1c6b56d,
0x75e156a875634e21e000a7e75a3c8aa76940fd703991c4a5896e9be60cf16360a5315d751d576204,
0x3c400624806158badce60028f22a940fce64712921d896f99960d406752d649d88195d355d95255a,
0x45dc506de26396e5714e4b8eb574f1001ba3c55d569d9845ac3c4004b2b063ea663a53a96b744c5e,
0x760f13c400612ba6fab0626a6202a55b4002e8c0b89873c5893991b201f87a9ca63d8b6697694eb7,
0x11a185b6067e0c03985100078a7275a9e351d2a87c2185b4ba300f16492c56abcadda56512d1e000,
0x3ad4e1e0005c11445c595d9787295016400144785c11449e9545d92a508aa7275a9d7672a91aa1f0,
0x76127001a669540540003c51167540688d97ed5e49c0066985500c1688f1001a68dce6002daac9e2,
0xaa1f02b218629be165503c4804458649d2c63d926724594d40589fb7a0cc2f54e7887e1640064d27,
0x688d97ed5e200004552c63d927624594d277a0d97ed5e5b400330bd539e21f9270029c9d6a78d69f,
0x21d896f985664c1501a3674cc2f52d55d8f95e501914e460800018a6f8f12011d6196d64d9d76140,
0x54000625be819833c5d7524da71576119ca3c4001d476388f1000b73687675d48368005408047129,
0x64a983c52c00193760f146d29a618f629be9d245819185fc47728c15d985716f85718e8555a564f2,
0x4611d2f200001668f22a940fd702012c64d503c58271129a618a9d2064604716400471154b274,
0x714f14b1853057f71c160223e04a5b9116e4b000be0f25fd919152c000d97ed5e3c8005655c3c8f1,
0x21d995012d6743f0018a611be4bc0064d8daa9d88552956986625ba6f8c68194755c80711ca60976,
0x5e8594bd1c4a593635d8626158195a0fe9c9d6a743aa87c03b0028f2288072a945d83f715704b0f1,
0x1ba6fa061749f6140fb1e5763d1b995991183fa8197a8d1e0fc004c12d646b12f8970fc000ec51,
0x5e1746248ca0df4345fe6fca716400a81975fea33e4c14351e6154e78ad11f9863f11b2218f95c51,
0x4bd7c4411243ac164d8d762488555d568cc55c3f0a85946e656243f0018f3c657715ce0c83978576,
0x6e585304bb68904674ae998c46b5af84051002835d9177168d54cf90015a164590011b9958920000,
0x8f80b164006282a4411243ac164d5d62e48331571448063e570c9df16615630f96d0b76c9d60f036,
0x378006159a3790468880001b26b1121ac0064a488192703c464311755d70172579413c0c86b7841d,
0x74e03379930cd0c95d4e7782e164009221549d8c4315795c3277cf91acb72a112201116758e67104,
0x1fa52b41701dd17119ce9cd5c164006483d651ce570d4566146318e394de000cc165ce570d452159,
0xac15477c80954321747e949913c99481a651185c4f05d0018f1655d43110ac15477d9c0c8de92206,
0x644510024881a6549c2303c461710c4f1572a09f298e28f8751c00b7863d0cada9eca60015d43110,
0x16c4c759e79081f07c00145ba6f85946d14619835c05d330a664c33b919443110539de2002e3ca57,
0x33154956461f87791c1f001de781e20bada14e569ecc26464d20dfb3662f715552a1531d13c984a0,
0x5c07745e475d9781f853a04d19e0f810dd4520152e5e5631ae8bc1f0011b4518660d702011307d4e,
0x605c47243f2f496145d864c3343110ac18a6e9be6503d07d8f64a577382e779e15594e3315494646,
0x74851001ba6f83d6111055d8d33dd2852c8565c55d9ca0b9e1a049310c0070e455d97045c3f002d2,
0xf5bf165b044984ae1f81dea065e465511ea8851002815d917a316e16400852c8565c57397696a81,
0x45dc55c15694553316845654874c9385203a383d6fdb01ad12325846f1ae144000b82a779e124c51,
0x7b07458851001d89599210c5143110ac15461194946dc5c17f45df87297610c0055d8d33c5172976,
0x325ac1ad7672a5ab8446738775727310c0045dc55b95c31559522031ac00649944285d0019a68197,
0x94991b70ea6087a1d05d0018f0fd7e360c05f0435750c442b0551e0611bc6714e33c5117621775ae,
0x7b4800017c175105758d356155686b00184ad9beb45ea7117e3615d432b05505177de0954325381b,
0x60874200a660db96f1be7a836751ae62d4b30ded14de2579615b94f3b053000e4411a52980066962,
0x6e5be78db16257d44c74201994286b001d81acba302e25f9c3726455d9907150c442b07758e646b7,
0x551df782559294e5b823170778fcee256da4f0a37500d03a3d17000579cc1ad8560cf2391891ac00,
0x6e82f058170f62f171d9879ac6d14b84e611e00437cc229d3c1889179e3f798387582477c2117000,
0x726455d9907150c442b0545916524dadcd986c6b171be78d895f4e41d0801610a1700060ce4af189,
0x2dc6897f4292d6746b0015477de0956460a14e0701b810cf034778f5e901c62000ba3017e70dc7,
0x7280b77a62164590012d436a0a8862002b6175846f1be5fad17a9c4624d81890c1ad946098b4745d,
0xa89896e9bea82190f585852bf304bb56ab16455b8b0170fe56701ad7a57e55c3771816021d28f977,
0x5387733c1f0017e3615d551e09194e33c777a44f3255a8503d6e98962c6b13c0018994676c34790a,
0x3ba488aa7275a441f10d1b451865c0531717c1751044ac1635991644f71e45640d85755478246,
0x6150a7e45816400689a34285300186665e33d44f001d48104bbad1210c0036154782465387733c3b,
0x564674f5d125c78002b661c6b00199689f42f826152438f40e1740014cc11700062c2a13c53305a0,
0x1e0006355a850a60015478246538773b8d24216ea569322a9110d104483e6344b758d49ae788505e,
0x7445d0b843001104d88a63e93916955c0e2001a3589f6378001e0d5400a644143a3d497558f0fa4f,
0x1e1993898d640a68524595a4f354f48b17055d5477e95326932287c10e914483e0184b75a6b56467,
0x44ac1615b96f1e3809b009dd95507712ddf750d2028797985d001946091d4598b6e9be0f416614de,
0x22a93a547835500525d575c720ec00551e09194e5b8773b8780018d6424595a4f5c157a569322a9c,
0x6360a299120f1d66c8430011038a8f525863e1e33098310c007603b1ac43171a0428583085d4428f,
0x9e07a414ea6883b002dc429a21740010d5d551e04408a53a93a55705ba4a3b87710c00355d940043,
0x33c7724e54929695c0d1a569322a9cac0511759460a2177474020056c2414f0097982d8080a750a2,
0x1e000681627b051001a2670ab9b26d1fc7a340430017c0ec43ad9841adb96f0273615d551df7814e,
0x1e26d9e2541a5d40f8ec0001c1ea3f3a8c723ce20004a0f9d42ac005a405345059047a9e072289d4,
0x10e281c2b521d13880078d8661c2733c931445d4c59418e21774086b9b03253c54443484e295570,
0x10c004c53f18cf91e0e295187045d4b44047460752078001705ba554147a3e4001e2542ac1175278,
0x395a21e00065221774086b9b0324d2545ac24d3c10c7868162380b12b8b831db51e9c6954975c26e,
0x680513957b10c0061c5c78d8e045d4808042b8000c8ec5ecb910c786805d61c537b4d957843000c1,
0x744c22e451651d857123520f810c0014c807b4d94296714400551df7814e10dd8919942badc175a2,
0x1d87747169d87469d4b454c7450052c510029c9d6b0a7ea1a9874a8ea544c433610061de3b457b,
0x5514c781d56214e526f8325916ba5f10c0078ed15edd1308b9521d53e14c400ae0018262d9447453,
0x636be8095d551d8918531445d61de304404750430019d66af84469c1440010e8f144532b987362dc,
0x658584acb9a919938a8f8294c755485755477e047e42839400a7275a9ea87c0e2001846e5bc6f843,
0x1e0c1621835ede77d1e6280297f1290029c438e23b0003959d680783057b78d88be111a70e50010a,
0x2643b0017b044c27adff28130000954c497264c44b000394244a45d4285c659854ace50019d682f8,
0x7555d551d877de0811499194e0a0f43241505148744e56099414dbe47516091854c1e64b1627c5f7,
0x54de77442a3940068c8026400a3d49755d7531001c83e346545a4430003b10d1c634eca3e0a531d4,
0x880e31b46d00169014d190440041e650000402e305c162a45e2e0e37de6d6b95b5c211842459543a,
0xd8156fde62a52c38c6d0006d79807055d6905b202e432393c4c44e25cd12f86e5de381b4000392c,
0x6b00848ce5551df0b46d7452c179bf0d9d452cd4521d70240e7986d0026d955704b000502541b5d4,
0x15d551d893d9414dba474160f5858518c43e6b0fae881140002b0a9994762a5b89dd885136398c,
0x762e28458c62ce544d610011d62dba846130f614841ae38daf2a485981265c4566c9d6770f30d950,
0xe2a7e181d18778d832646d428581b4001b55a642455c140765ac585854459463ae21b40054194,
0x5b400765ac395266c9d60d8f315a45645f6578cd53de09082139400615116518eb89610010a16140,
0x28c604f0a300194762e2630e5551df7812c0c94e1e96d688f94166c5a47f950e11dce5001f63355e,
0x62dba5699091570a5693a44a3765ac540a30015d551d877de093c3d53877850d26326b0f8ab75204,
0x55e04395e77d1882f9f6bdd67555df4f4613e4000a1df1481a78a1f3b56f3940061de3584e5476b0,
0x93c3d12dd48503e6326b28c00765006d1b2758e3270a9541d83e5943e4000d83c851500024f9583e,
0x264990016114dbe3e400501821d0a3441124895a6418b6e9be9141660d615c056480f33e55d551d8,
0x6419d615b96f1be9166078db109d8b5c019618d9b0ea94824f83e0e149df630619ad3d2ac3b00187,
0x5c64526400731c65dc6d0003b2e8c0391515ec43a7275a9ea81b4a368d971d0de67c9944112b055a,
0x525ac74d8e80c682eca300074589c21b5b57bc9930480638278bdf26b97976cd3551e05bc8000191,
0x6e91144c170f48065a9f9d68f28ddb5514c77dd47564681149130602dd012a0ab4f0de000fe2de2f,
0x6465f5b4000207690567000fe6a83d90606021610003c1a8a3365a36465f48800761934718a4bd9a,
0x3055e639cc6c4f37724597c1e5857a2dd49790000e838851dc001a361cf25f400539478ed7a001a3,
0x1b4d93c9b51a9d67bdb309cca7c96f779756cc00489d47594c331477916d584b7545495e922000d9,
0x7c8277a0007f9aa89e3c085e4001515257a5e8006751c6292f669ba44c175f5229d69f1d16270899,
0x55d47779e078a441f4523417a2dd67889755a9e49c9e8750060fa4101df203845a35e800011055e3,
0x5ea03834b06b4ca8d16f779e28ec7e02e6e2c0002dcc68a47c539e2908187aad106e6e060003314e,
0x272a343e54cab751d1082d10a8f57d1ec000d9305cc681856e5bc6f9af7a19091570061515255a,
0x63e8b9ec306d4398a93d068a079cb0000bd2dd6781a225c64563e699ec32191ec6d1aa4f23c16df0,
0x58aa4470e2a3d93574b0689a3620cc5395751d7a781e291169345f06818d2edc0855715dd73914c4,
0x5b66f365692c568a30d0709755bd192c4000f43c761f00011c6748745aa4a8cde000de6cd114359a,
0x97ddb0f64d364c13c922579bb731a884a0b6a5ab329ef5d4277c8b100154531df781d424d4e7c0fe,
0x61dd8364c17b43d639688bddb3f8b0000bd2c4b75257a754cc530b1000b13314e51dde59d618196d,
0x308fa001d73e949318de001d876c3d3f8b1001a62c29ca769fa84de6292f668516e91d05cb168d7d,
0x425ab424002c4f268991915701f0de1d92270a1a578d64054a756123e8fa000995dd35488003e06f,
0x755d728cc13c9d86383d8bca3001a2646455c122709095794d761db44c3d28ca30010176ad93e113,
0x489c2578d68b94a2121a8147628c0091a04210600a13c79c4a280d43094860dfc3e8003e8b7525d3,
0x3f8fa0ca573f66c560931f9054b26e5a64b3e80028d54531df751d57c1492dca83e8f26899191570,
0x80e10851496bd8c318c4539de7886595cfd0b87e9b94d00154531df781d47554e7c149850b7630a8,
0x1e1a2646455c1227015b3e94d2dd4980dac6b5db7695e28c001f0b137ab4579aa1d93576a066b43d,
0x9155d5c0fa1f076378a3000b75255a74dd780e15638c12eda2489c0579da425ad3e80028d85304bb,
0x19d44f06a1293ea34632c4009b82e912695a54d001937620657567331474240061ca364d9076206,
0x281483cdd12793e18dd89e82e2c400331272c54e51dde59d6181a5f9c98f644d953570924128f844,
0x5e9d53314c28c002a1092c554531df781d475493539f05253c3fa5f9bd8f64569364c13468c39ca2,
0x26d1f9e29b01d0c9e18fa8402d6d001702c4b1000d13acf839c005a56e924b1000a32f4b12dd49,
0x6ac0030cb75257a74dd5530e75a6540f8b15b58f6724c41d56744964c4637868d02db28f93c19866,
0x319545754c77dd40c9f03fa051563d3f47e6ae555c055000ee37cfd6306e82cfd000931f93c9e0ab,
0x664a07d0fd0018f96593641d84255d2dccc5e8a3000a36099476206020662a07659dd751c0552654,
0x754e73316961e549303e5b556744963f55a4b99660904510c1631778e8fd002158458c204c2411e7,
0x3f4550012eba996a7d824129d3058c435718e9ab00206020fd1d967379471f0cc3f40030cb75257a,
0x7447841096609a24c4be25cfd00076424de1f0fd0018a4bdba6f816156f8614a3915706ad937615d,
0x1e02a615ea7e586424006e9be818a305985022453f4c32dd495e95a754e7855699524c0f96d5598c,
0x39e0d3321580d69025909524c9143e4266d1fa6c0c9e1a102c0402a798f75ed851e10900156631d1,
0x56a0d5b4004ce6da8d27b4d90a76451f0de1da225c4c1614185255a8347c000c32dd495e95a755d7,
0x5dd351f0006f0180600075cf86a898a35ab001495b5d71d876000188a5279bad10ac19aa41800149,
0x621ec7a9e406909000c12eda2a2d446a577888fd000fd62d091f18f9147606185304786898c8c971,
0x5e957781e22de7b59c32191ab3f5856e5bc424d97929d43555731e86bc7c0029fa8516a8de4001a2,
0x44e00770a07593c6d272a34111cc4f745f40a8a3002f8a907c5c0b1914d163ca36418b2f4cc53947,
0x7503e130005c24563d906467b2f4c136432190886395e8560c730396a0a36fcf32a0a04f0a3001b1,
0x18e616154ad420e4f1a7d8660dd1a74df2582a44d4479c65280ef4f1ff5a9b4159b19ca8d7684c,
0x39cfa2c418000b73194e51d5759e445a4d128e6963d9c9165706032130c12ec784898c7021556c18,
0x13df4130001f0186ea06058081307659cc651c18000b7199495e98239cfa2c44c00041061495e876,
0x63d909ec320e456261631cdd115800131a78098530632689775105600272a343e1ccab751d14c02a,
0xa750d15a6963cf191657744320e5630a86661602b45a761a68a35f42ac56000c18c971198005c245,
0x61983a7de7a74a044dff6c5b77695e1f0002edc056ca300202b45a761a68a35f42ac7c002f8a91e4,
0x130004adbb5a909001b11a9d63cddc3f40063cf167257744320e5630a944194ef5d47c28d85b092b,
0x81816048088f818000411587c9a67b5c0320e64564191304d9b7888578fc730643f5096144c809a7,
0x85408568c6539579100504a3e13000a3c55471937615d0618d8555a3194e51d5777a445a4d1131ba,
0x3c8d97bd8709c6a758cc7c868539de5d4ca1a00056d5e35856001b71b4550000504a3e0140064e06,
0x539de925709b66e6708c51097234d31f000265ed61c27331f2539de5d57934c6d0005670855265b5,
0x1b55b3295853e441b4007bc6d7b5bd689919157015e6e3cde76c5c625d0834c81235e184c281b400,
0x688998e1c0579018e46f1f000132a6a95131b43d652141a06d002068540801468398a91f0cc31987,
0x751303ac006718c410fc0015e204ed334c7539e06895290821751070f8ed0015853e442040030478,
0x630e841131688972f8e80006d6387c650e681808016543b4fc9b52c5c0b1916496454e7d8eb0f953,
0x5c0e8304bb1e1a21ed8ca2e6d6b423846425694e3187b000e63a0e80024592590538cc3b4009b66e,
0x50800638fc305a2644994fe45700eb7617093d938783e9ad07554e80011dac18564c4c81808014ed,
0x7bdb51540077e460380a011e654c00689912653f93dc20f95b41e2d555e06b14e31952000c128c99,
0x1b4eb02005638fc42d235c0ed154003a04c1b61b762a676e1e0f6a58522f44dae815523655355455,
0x5c2a69513f9e2a50f8ab751130f06a1b62f2a13c182172656f334600018e3f06d0007b1559476206,
0x15da9aa544c7b7095e15ad975a140f0a8000995bcf23a9871ec00650e6762064b255574080159c,
0x798eb001a264499b293f959c2868f30dd4f56c080163e414d61b946279d437dd154c9692e056b8e8,
0x919930f6a686e148bea5509133a0d93adc27ed6f61cea3a00053d5b340ea32894291d44c40a01091,
0x7017053d055a46e950eb5755ea9901a943e751130d8573cc60001d89ad930faa6b32a53ac002a1d8,
0x860746292f6e9be05c161555477de053860ac193575d806000180e86386d30478689912653f91638,
0xb9e188c247982925624180001746b17138614596f8550018164d150ec000ed812c018a727538a9f,
0xa3c8a10e93354ba3d14c7557c5220474455608536e9be474170f5841818f4d943664600024595970,
0x10833d73789575befc2c00077e460a0241dc4b79de6420975109540ca05145717a552640043115,
0x9ed692c65d9adad2acb8514a42c000689882645287d715de455118f640b024c77786540b9699ec99,
0x798292c1997d1fc280ab79c252e18f19e560dc2e900670026b2c67a3b9572e00051095325579598f,
0x9597055d343248b255e626400a3d4c751d58114874433265f62faf725c5277de0918280914f1dc4b,
0x7fa44335a26213f421e70f8549ea862c438001f653d55334cd001df2658f2e03e4fd0f664b000245,
0x86408016541dc4b751d62c03891656265e15c03755c2e8f8ee745595190b0e00063d900e0cf3cd57,
0x4214f25df1048000ba7b5a4b1bb2444d0cf3348968908bf09753df12c000958997842e19c0019d12,
0x33cb855cab9edf42c5999b108515732a63004800148b0779e133428091a2621e77724004837bb2fc,
0x6ca87a187f048002997c634f48b2140e29ca3d4c751d5811487443319d8f6402f049df918281dc4b,
0x2a4e8000523361f6896fbf0b0001570b9e13264325438000122e8c010d9044a4593d701dc4b758e1,
0x9524f5a58f0be7b0e0120006763c2f0e27b5a4b1952449b0b077e6b0a0932adf46650825d734f630,
0xb82c9b9e61fcbe688924f412000128d518b4e8f10d4c751d5a74ba3d22c81148635d1850333a130,
0x61412361d9355006415a298439164f95a14391125c0376317b6d1b27593430ce31288e190a99026c,
0x1285919d48755d701c4a001d1521d73e040a1099128007660a6c1120e000608536e9be474170583d,
0x4758d64185665b96f1be9164f808383a04a0101175012001e3128270655aaa60e12800a3d203a000,
0x1846f9e314d87174eb0017b391845f1be8d68f14cae175872b8000490a501a2658e4308b91e2dc,
0x3e5ba5c0170f5348508e6310b0b09130ce31ddd9401ac0fa1083daf216608e5710480079a430b02c,
0x38daf216605c6388e46f180007603b180122b8eb2e8c03915a10e9c9d59050235446a09164f95853,
0x2386044a196d1b2020c338c05190a99524c9b0ab0dc2c9002e9b87f2f9a22493d14c006b21084dae,
0x4f4600003b2e8c039043a72755010c8d511a80533e5ba5755a640170583d76500916145c18c4d10b,
0x5688e8542c244c338c641818125a35525d575c3e03a8418000391001718c2aca99b66c1fcbe68892,
0x2ec661618c5c430888ae318b751d673b4005694980cae001ba6fa0605c16614080165493157330c6,
0x8d599a4d2089a983b40062c19391403b4006058a8d6d3a74ed615bc78c27066a92ba29064001e0c1,
0x318b751d673f00056949755d78543ea102d039e60b40047511a729dbe2a03e4003b460a3e9ca453f,
0x664563d90330bd9615751c64258449ee415a5aa950b75b42d02419001ba818170580811c059502d,
0x8d0ca5bc50000e755e579ed8f39c00318b7369576aa1295c0464272414002e8430b400605183f18b,
0x3dc78614ca0018f6426c33157910dc6e9bf62d8a06d501e1856f0f77a81c961888fdb23645089c85,
0x3e28403905568ae2421539d692c5469b8509164c55a6c329ba058dc08e3e90835078f30640062c1b,
0x669a3449b4b0cc362dbe191859b0be1fc190028f0b581065185ecc22e4df19096111d1521d3755d7,
0x6d1b2020c3014649326c0dc7f9026e0b81e001d806635604ba300e4b89d96417b632455c1349b4ed,
0x6e64f3a09c6c43e4f6161486177c19001ba6f83d616bf8501e6301e0001214c350019a68d12864be,
0x391d94002d9d55a6417b8d645a81704d08e0d59a68d12981b46c9d630c4d0798badec31604f36585,
0x3902d4495a6417b8d64593e565c0774d0c3238911e46c0b21406400431150b581078000643b2e8c0
]

private def ch_0_2 : List Nat := [
0xd4007021c5a06f40450000641366c79c1b0d40093e561dd5733c2c0001e0655d760120ed9a2e8c0,
0x7867b0b9d1a114b0d40033e77bf5733bc53002870d4cfa1957bf5733bd699525d0f9ad9ad0183c52,
0x170c12edb0275d4758586202c63ddc141710d534a38b10cc2a9ede755c4d33c35000352c45319093,
0x79e8e0a84d0027b9e8333e1d1520530015a2983d6e9bf62c4f0d6aa0e0350015d0499a681123a078,
0x344531b0001dc6424de1951699ed570bad5751d1a114b184004d0b13445355ed533cc97584d6d1dc,
0x2c0062c4f1e05c304e81602c6218f1346133d571b1699504b750500f977405687c48922de10b000,
0xa18be1fc4d002569106c6402f770cd2c4cf3cda2621b026de7a1a3e15146381d11b80b7860b90c0e,
0x583d02214016541dc4b751d6135579598f02d2443d9902c000f80b2e00b000cf3b9d268c5c2c687,
0x5c47f8728669c2c0029c9d635606a05f00b762155755a3540b00035354f457412669a04482c6ea19,
0x1602c9602c001a61fd082f9a212c006c0356fc160d40069db06fe0c27c088f8350019068e4542066,
0x8adaf311739b03226072289d4184002c67b1cc32260500002c5c245961900b0009b68612c7830466,
0x12c000b1a70d60c8700859c4790503744509b46162c4b6e9e20581d8f8350004f1e0bb1628b4e430,
0x621a7109e607170916586401c0026da181c12c409063c022225cd6f3401c000c240d9f59d0888973,
0x70006fa020d5487442ab45f961835001d53e004262540c9699ec3500035615a06f1be78e0262c27,
0x18f3c65774432785630b0000717b308b90d5850b07869d8b6ea0c0580811e3e015d1910500766d,
0x6f2027a84209c3579804045d40700001c157503500078198bb8c858960305bd73a2daa8acd36bc30,
0x5755aaaa0a3198155d47462d3a742c070641127b95e415a4b1642549126d9b0dc6e9bf62c1b0c185,
0x13a8c265e6748310c0005a4b19526c89814056930c1df090284a43000052069017d0ab0c00076215,
0x1570b9e1135d224d34a30b112c00172dc1e1a26217b78c4fa68303467b55c2e786d533c244e493,
0x89a9a6199960cc238173150978c1e72a4a04f430000b077e6b0a0ab7d19960ce01fd73a1e1c69c4d,
0x744330c18f93c140553019c0b0029b0c18262dba6fa2c0583d12c6c5a4b1952449b1301369da8693,
0xc000761dd69d1a6122562c781998c070006340ba3c8a0703b828433d15d531d47541281148669a0,
0xb704f155a25c69870168404697d139059bf2744b001ba6f81705837611e6254c9891470a63e82408,
0x185681be1558b070000703395c2e7848b12c128124f66815798950d029890120003c0c18b1642a,
0x901dc3cde7274540a13c8245b020108f44d0008b0c0300004f155366684b0018f915704d22604812,
0x612254d8336199960e7b3802e0dde10c04d1389d0d93c810a00a1e702c003cdff2804e002140be43,
0xa88f90640b43115a3c8a6057ca4c433d0d5531d4755487441c049325c0b1914d112d8b6e9be059f0,
0x774e069d8c83012000bb7014a06400304be60897464120000b43516a729d65982a7d8165d0a02c00,
0x658746a54a730120018265074465dd121a783019000126899191570505324d52265c740659425c48,
0x641d893c140553019c19000125759d76194428f6689961d1a9529cc04800454126818e0650a3d9a2,
0x79815064006818e428f6175a26599c364194546b4d986665ed5295e56dd844e14279bf0f4190015d,
0x60df40c0002248b7841c0001930478509915ed409159d5c2334d1320cd8c95e140b9e10d03c22e4f,
0x619ed56d5e31d582054f781e29ec20b1de7124a04f009000366fcf30583030983631360c000138a0,
0x651d85743c456337757c69d1a612250a98b0c20b831aa02009040c97981c4d1702c6453458f64536,
0x786068303210657159910bdcc304d990da83f42b6f11361412000433d0d5531d4755487441206582,
0x6f20269c429c819011d4045e379827010000f8040189879a4103804000150d5d4904060640011c8c,
0x105be21d8509c00a7ea14a2a20700095e4c190322216926108344f867d482e419001903f513615b9,
0x1000508c1505a209c0009c5606591011cc0100095c19190d9359a22190806400644043640400182,
0x6052f0edd8455186355d67615568c655d470b012744509b41ca740409c416ea06058088f80507644,
0x3ad404285db0512308b91e199642c3615b96f1be3a24593c3812804001d88555d568d502400a3c09,
0x479905ed409159476170b895d4d06d766e342e6d179131818b0b4000129c432356359d6057c02594,
0x11cb937dd119148368e7568b151a159ba3e6381d789041fda22f81d00041628300002d2e8c03929c,
0x5795741e57930640c9e15a4e158cd1195d152dd4289504f4f315c27001824a0306e8fc818165ec08,
0x6426d365cc2f4fd1904444e6c9058506daa11629960f701000305a2646455c0273e92250476700c6,
0x101e6742d6043b762354601ca3d5da741d09d8e8555a158c62dd5751c2c59e06628127441914191,
0x4614e49e449b569344b32d4de02c000040200db66e2acab6aeabc0c07d6b70dc7725765b1800600b,
0x220fd801dc281d6084de2ccb7aa909615beb442a619f4060008d4ec629ba0584c03000a3d5f74496,
0x63a15568560328f57dc57456c06118258122f6aa03000539e0911693467b9a4395c245644d9732de,
0x539839407864585364f2578880a9fa0300070dc75d80c304786459e916572f5701926d4612703000,
0x619603b1c5be17672999b44f5048006740c5ad1b45198619703b28f57dc55d9782a883729189eed1,
0x7440b3b18a6ea06058080140b002f85e80b67878615beb442a619f902c002f40b2dc0b0011b45198,
0x2309611de15adc32f6060c99e636571e215615bc0bc2b90c0b0014e910125ad6970dc79a5765b160,
0x97c2e0cd8f9ee445a40c0019b64dd8574cc55c0b726655ac0b001810300b8d518a3ef82a95f745c5,
0x6310b048000498f915709b82e0ce5704800535602c5d10b8339ec120028f51d7a57cb77456758606,
0x5b14e7798a4bdba49c170580ca7275ac0e2a7ea61d2a544c12762066cc68022150158e924781f170,
0x441274bc190011c4bd9849e535c295a508aa7275ac0e2a7ea64aaa5060006556b70dc77251547176,
0x4aaa507400606927108a739105812f4512763e480b83395c1c0010c4548aa481b000186069222a48,
0x295a5818000cc0481b539de0711c62998a61be46d8f0601d22a94a569604800a727538acda7ea6,
0x6c1860692229cea45605991435164521598741c0011c662980629422a9c9d4e2ac29fa992aa9418,
0x34453644ea5616f7081f001662ac3e7d2042081e001b34c47b2a063366d9759910da453cc5707400,
0x521645661d01800746010b9583a8d3248a4752430188f8f4bb54d8e86c060010f078d49ad705ba45,
0x1800a727538ab0a7ea61d2a544c1d762460f4804c41f63d9c916564857007a78351011f82325006,
0x5d96c551df7818a4bd986e94e2f41605c9301a8f531d4755f0524c93fa6f5a4d12ce052120902005,
0x300002ccc539de0300b00154531e0751d5539f05266f324fe02c0002c12071955adc371dc94551c,
0x551df4b25524d9c5c131486789b89718d5c2ac3e34df45bc8285c0b001de925709b8964c497234d3,
0x8d518a3d5f11dd102c004b915472a6651d84bd98818bd020059500ba70e21d2a5399132a40c538cc,
0x14008d518a3d5f2a9c5030006556b70dc7724306e9765b1820580b64dd88195d020cc015579114e,
0x66d8f0712506594048000301866d93761149955d580306e8cc7160655d4e5d9787280f911cd01416,
0x778cc538060001b0319b64d8199406001a1019a602c056069222a9c7381206d9b64e650140058114,
0xb340ba9aa5048009b6b5064005e174338120011f6721e486f902c00019604511766d78060ceb4974,
0x11f631d876c3d8bcfea70e2ac00ba9aa50640033127539de04a6e0651f631d876c3d8bcfea70e2,
0x6f8120650bbe55f7529c9d6a738a1eac29faa2a61d2a544c6a07194aac12002cb5f5918e66a5c41c,
0xabc046900572cbf35d9e59806654128d68f57c05001600499b64dd841a6d64127048004718a661ba,
0x841ae04911616b738d8b2a61349885b9c190019463abf04800a3d5f018000040200db66e2acab6ae,
0x8383d6fd852791302000444e57a985adee662dba05c377a56c0580833a3e518080003c541b96fe14,
0xac2a6a95131a8166526db885eb8c08002cb409a30580056990146bd06604959570219440ab763a14,
0x621ea4af9a440b001955ee3538a9f582181d1986b1870219bac2a602ea50200042ef9752280221e,
0x1c0a79807001cb2fcd7679662e8c076406a72750200b46d14661604400c6417e978080019b47d0c,
0x3b2c16355d762925f199a44073d5944352da8ea001c006e6d1809ca275d45d9c55994875e61a100e,
0xa80b0000766d8f430184403fa4a91029485915987407001c57397672a5a0280046d98619104490e,
0x551e08614e611986f1be02d6659160325ae05a6b576b097ddd64594b70070019b63e5f05800745f9,
0x5c25105824798310a605064007e6d16181600184661be02c0b0029c9d4076556b70dc78d4e25d96c,
0x25e1f8c13d2901e00194646dc0740055c2e784cf24c1c0015477de0918285381405530324b22ce6b,
0x952440513007533be2a2b4e9d079856f8160a80b0007862d826ea2c2c1df0f66b0a0ab7d19938173,
0xb9e7a043a74807001955adc371dc95d96c744c202d1c66d8d575d881033065180725614cb15a66c,
0x31785d8aa70dcaa5018551df781cd02a95a599ba6d8d575d89194e5c16ea6a040cc149467b61828,
0x74a81020000040200db66e2acab6aeabc0401408684c03619e2e407a3c8a0194c751d55240b71692,
0x6481b0629222a91884460200046d14661896e8830211c4408aa48080018d575d80cc3d9ed570b81c,
0x55c1733de91dc080019b6481b884185829245e915d9ca1180b0016b601c902800715785d9ca0219b,
0x280801966a727502d1b45198625ba6f960440ec6355db05d85f261665850f4628501d6503f95ac9,
0x3b183b04bc66585ac862374cb64566978d85f80a00001008036d9b8ab2adabaaf0100501da1300d8,
0xab6aeabc0401407022c501a9c9d40a66d9206d6045d782f19e630bab880a0011b45198625be58110,
0x5a59ca9a44a954e484709047502d9e611bc2d9ae590c902c002eae25918c2d80b00001008036e2ac,
0xa7154780e2886b05380f672a6324d2a94ad2bd212d8c51c0759040c000065729c38a2132eb003d56,
0x1d2a5376b744da317ae3b615477c7a0ca471fcc4385b52be7132d6905000679846f2d16b98736071,
0x1d4408182a7942b8fc8e05af86158badc0b0019c638ddbc4db68c8f4c4160029c9d4e2ac29fa998e,
0x649d847115776b96600b721785b1d0030ba302e254587632d10528f525d575d4c6aae330c232b4b6,
0xadda3694e34e8a9058006158badc0c00001008036d9b8ab2adabaaf0100501c0802995601c47259b,
0x1c840820cb0a9697942b032f8059940ceb79398e0ba2f90c3d0be369f43c05800762e2b8d8e29cdd,
0x1e504df379ca5060006fee06c55073c5605c000197a525d575dd0bd54c765ac6aa0330cad2d875,
0x7000765ac0641a6fee06c49e73d025881b0003d8bdae815e506040590b6068000aa130a01a77c19,
0x1ac06819068006e9bf0a9b173d6253c1c2bcd298cf06b85a795e704c1c000cb9ad6957a7176973,
0x2b2a6a9513069d8776b9b88140500065033ad6b791d4e6397206d5477c1c06a632bc9332e4b5a41a,
0x294397ce1101a9c9d6a70329faa0ac44c5e068000642279c16000bc5e16c05a9c9d6a738ab0a7ea8,
0x9d6a70c913a7ea82b2471e87f7b8c4589b5386712bd6932c16000239081691c1a79c2a8456505800,
0x7541b001131d01c06800762b9b88166398567d3705800adc166e9bfb8ed80a80c0d9d4551df5329c,
0x5c00651a54dc1c002b767d3706ae00f22f3fa9c9d513a7c1705c005501ba727506a9f068005254c,
0x652a5add136385a8522f7b9ae1595b814d60d55591816001ba0301cadd9f4dd8e06817b801508246,
0xce479f819645e73ec5a05c0005833ad64753972065e705ca50f5f301a9c9d6a738ab0a7ea82b2a6,
0x9d6a738ab0a7ea82b2a6a951305eb7651a5762b9b885eb8d5477c3291e7e1fd913ec160019f63a31,
0x6fc2a279d679ddc05c007a4a1059d97755477de00cd4e98c9392d69338cb2bc16001ac059c801a9c,
0x168170f62f035ac6b819815e704ddc7586a9ad5359a1e034007665c598379ae3e1a9d40340d001ba,
0xae6e263ab76945eb8d5477c329b27e1fd913ec0d00033ad5949b27e53ab79359167e1b364fb1f5df,
0x1d413000ba3015161ed10517b0596c720ce01960a7275a9d69518e2ac29faa0aca9aa544c0d761dd,
0xa9994a96dc44d710518e6c60e73c560340028dc0541d657ad905000774716ba213240f1c0ad904b6,
0x6e5bc2f2d161cd8551df7814e33c932bccb5a6b29ae7604e4b6b8c906daca7275a9ce2ac29faa0ac,
0x3d0f2e004c000040200db66e2acab6aeabc04014070200a65580711c902d1c4559843c0d67984,
0xd1bfb824327813b458544e9c2baf56b13b0500061cec018ae7402504c00575d93555a04c1285012,
0x27e9f56c2bc3e750d2055ae79416000d8409909fa575e1570b814adeaa6360a3b0140018e8503d,
0x3b1d269d4c0d202811fd09014001846b9bc058005681406cec8d5ac550199181605000645903fc17,
0x109544601900024615fd4ad3b0d0295fd96850d93a55b2916a7041600014354ba325666798d2c816,
0xbd41b531d42e8f68119e63419090167f4c1bc434246144c4a35dc16001b96f1beb86020ac117f646,
0x598cf34a70740b25a41666187b45842eab75681b63a148d43d6fd54918ab0f9d47cc1128412000ec,
0x61c1405000be111a70160018b622dc050006519d048179fa7d95d785b1570b9e191d7242c14764af,
0x6b21384029991ae90c9730d31240170015d5527d918af0f9d4348e1810151508479417001846fad1,
0x2e8c05699061e7e95ed15b1570b9e16140c6ea47adc3d5c93305c1b2b9d96b014002758d69f05dd9,
0x46185031baadc5f05c182d1a32f80e000e34f8a90600025cbe5fc8f990db0618305c006605143c14,
0x91a6b090152ade97d411044002e8c006d492b9d575d90766f495daa0b9e130c0e2b64304c8e09ad1,
0x50eca928f019e47229d5e16c435d091d720399e6360a5754c75204045bebd82a03800616f1beddf,
0x6a96c30ee12b57b2d81100001008036d9b8ab2adabaaf0100501c0802995601c47240b0343304816,
0xabaaf0100501c0802995601c402c0d039d80255d635d9360d56fad16258743cec019495b5d772075,
0x75c461d5c86a8107416c30cad2d8c85ed83ac8702866aaa5f32963e7ac9a018000040200db8ab2ad,
0x100501c0802995601c402c0d039d8ae4095758d764d83559056ae308c11846066b00f3b28f01949,
0x5758d764d8356e304406030166758eadcecbd14975d3b6a8a938c0700001008036d9b8ab2adabaaf,
0x180c0598eadc076b0aea7275a9d13a7ea82b05e004000040200db6abaaf01005029950340e76009,
0x1008036e2acab6aeabc0401408029950340e762b90255d635d9360d5b8c11
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1216 72 0x78000000000006d00000000002dfe00000000007ffc100100108100108104004000000000400c00c0445444408400540098084000044444008095c5dc08880384039003e483e0000000000000000000000000000000000000000000000000000000000000000000000000000001280500492000000000000010000000000010010c0000040c00cc08c440044000000004404400400000c4c4cc4c001c401c804f841f00000000000000008000000000000000400110000100144001000044040000100110040044444420c024024300000000000000010c18000004cd00000000000000010c1804000000202a20b8ab400000000000000000000000004404d14a00000101000080000000003333303230165965965bbbbbbbb380000000402aaaaaa8a8161900160bbbbbb3b98888888965961865965924165d0feecfe1111101104b2cb2cb04104b2cb04b24b2c377777777777700000000000000000000000000000000000000000000000000000000000000000090000000000000000000000080000000000002580480000001000100002039b9080139b313313319000282000000390180000302102200001300000018a880008883128288003200000013800038b23000013282000193801039108001019080005ffbfff5ee6d1f37ade307
      ((Nat.shiftLeft 1 126, 0) :: (Nat.shiftLeft 1 124, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x9e8003b8f63f26b56a6c6058b661eb9b54b61187625765d1933f4157a97b6959d53d3b68dc908679,
0x52d87725745d45137a7b0013b68c259e94b53186640a65d97a6298f0c4227f61a1567b0018972421,
0x9d0ef3cd002709c0015a6058b661549eca96854c611765dcfd9ec0053d588aa7b674f24266b9b26d,
0x64c157a97b6959d5613b251a38a8259e822085c2539d373cc105083794f30027b9b66f9b8ef000f2,
0x565a4302434867b002488dd369d00073dc7051d6000a8758854000061187625516058b661eb5d176,
0x64a7c6959d561354ee2a8967b3bc005dd7b2b67c001a30a8256fe264ccbc25100539d6118ce1be74,
0x33a790002a89a2b11a7b706294cc6f338f3001bb9e49c9ae6c3bceb3e4f352d8862d516159174499,
0x9300067cb79091d9f8003267970e7d29e7b59a493896b9f4004f1368ee7d0019f2dd239ec004cc6f,
0x6959d6c9584d53b68d74740944014e758f389e4c11a799f6243cc0070e260a1c09f93c6b63b93121,
0x4d53b68c159327a088217a94e74dcf250c1051e51c883700f30015161589645d10554b6209964a7c,
0x9ae6c9e40052e7a5394f36dd6000ea3acf92726b3cd8162d987ad4b611876267c5d9746959d64d58,
0x2dd659451d4f9bf459389f4004f1303c1084fa7f0007370c6f2d45e1e1b98982d9f40039c9c27000,
0x35d6635c0053e7a530a62b5db49a0c8d5355d58f2657a10d85681c808485105ae71d3b9f67f67ca7,
0x50d48669a287d459f4a92e54c6118762421714d74f1303c13670d33479825dd756519726582000a7,
0x9e9766b94d4e8f43c19b5592549d342b91d48e24a000052d516267d000e961a6d569546ee797fa6a,
0x3a81001824be805a54f9e94c298ad76d26832355d58f5e9a0215ae4e93b42182000a93614c61085,
0x4820c415354f53770d5658908899334e93c0a027709382e8e01f9ae5d97a6298f072170e822855f3,
0x96e812ad4c6127a5d94d680f4215566b93a3c19b4d12549cae47523892810016953e7a530a676d26,
0x9227ba14003c19b4212aa10006b1775d59465c99a0c00705c3489376b1775d59465c99a08004be5c,
0x215aea0a86a0d3d9fca75956638682001284891e702350a0845d4b34821709a2ba153c4c284a1800,
0x4dd3570e7e4f27f506847221e570430a1c2458851f8bb608002acc25318461d895d81708422681c5,
0x4595ca04009f4e9618f9569546ee6d7fa799a9435219a68a1f51582a068253e7a530a676d268313d,
0x1fe83126a18004f2823c19b474b449cf48d150a0c004c15c720c450a820013d4dd359f93c50684,
0x6f2105e681002818468367ca72dd4a476860ad536dce83d063570c035078922395607381d0b0f281,
0x6f179a1c0026585629513a58d9b55a6ed4c9e61f298ab9a920514432a085a05c170e1948937069b9,
0x5ad5c2a8f454e89000c443d4a54ce891c63229b7a24004a02b6e5bc5e688001c170e1948937069b9,
0x211a25bba182b6e6885e635a2800568310a8fc9bd5849a6e8adfd9e6859a93c514a821688a255f,
0x619923f55161589530a62ad20a1e8a4f5374d67e9fe1e0a9bb87df30a1c20600e02e160bc916e681,
0x6ee8ba04003f26fa3000a1a880adb96f979a2c004f5374d67e4f27fa11c851d422aa8a0019a68a81,
0x3e5915468a0018963551a1c00a05489aa6b9b26d9b9516158926415531923f4a62ad20a1e8aa315a,
0x9a8f34f537676265e5b91d8300adfd3cc00530eb3e551615d12654864a6a3cd774f59da34006314c,
0x2519d4eda34015789e4c1ce4c0013d4ddc34259d9f97b9fdd48788768c59208a8a38003a9d156148,
0x9f1b94f53770e7e9fe1e0a02f0a9c27ce1f02c0e062163cc00520159aa6b9b26ea315aa38ad9f0c9,
0x4e0f04213ea3c00a0d9f29cb752942474f494562a380070e7ea0e4c00151614993f4f39319a6b179,
0x9b55a2657a616799a94810d9a689db87d452a0856b93b93073a39bfa3d3ca09363c290000a72dd42,
0x509472a8ef0019a6b02a5de7c2ad374d55889a8d0028d298ab4d690544f361592264f3000e9618f9,
0x4bd0244d5f3cc003cdbb568e93f15161499648fda35489a8ef4f53770d9d5dcab7a1359f93c50508,
0x3a8f33cc00568e63a4fc9bd5161499648fda35489aa6c9ba904d4f3a34002ada55de90001585a61c,
0x13b4e908a4c005226a9ae6ca48f99b692000f35326e7a28ca454251ccba480044d6257cf4a4400,
0x615f32641c039923f57b9f13d4de1503dd4049005a14544e92001863e57a9b6799a9452a1ae21694,
0x896295586f4124e4c12e3324e0000d019c6a54006299226592001355a692669a26b21f4be93a5151,
0x6f64e5206e689c85146c2a24e0010920ca86a96893934a592f44cec58e4e0019968882055c6a5800,
0xab3094c3a8eb3e555a4177231b7545854a1226edc07061d56831478e6808b90100a212957c974,
0x5c9f9a68006ed282fd267fa880acfd84099a64003d8fc4154c56962298dfa1953a60005612889697,
0x2268ad37490bca6c00a6158a655a0a8e63a626545851cc990c6293f5221c8bf499fda21bd83574,
0x56956298ad87df38d5204dc1c03973856267e80f09e17a70005629b0a9bb4a0bf498906e5fe0ae9b,
0xa4d9968e94a4548514a8a7085a4800a2a8da4a8d0029aa4e946b9516157a3f5002529b3d8fc4154c,
0x68e9454585264fda71002529ba48005a14544e9c000f63f14ca492f68a1c5214755ccb76142a4800,
0x520fd55d7a69e9a00158a661c5692f398e99be9c2a29a669489a8f39b26ea68004d6925621c4be93,
0x3f2985315a6ed2f688a6a2d483f66a265859ae6c5466da6000a68f63f2985315a6ed2f688a6a2e1c,
0x54e2a0b216188ba3806f8f02a095c28e69d951747c80f7180a075f103c002144643dc724a9d000f6,
0x168538714480f5dd556f20248928231c06de1d02804a59d203c0029a1132d2049942865fd47a88,
0x3c004bd99679a24e9300514851c159aa6c9ba0101c0f7614232d77555bc809224a08c6dc048740f,
0x4d29856299568e63a66f54585264313f40f3c0ec4e99968d59a702a4022b251242cd267f55554ccb,
0x9394c4094a57d13311486894593800299267f4623d15954caa938005295f37c620024e5a68da4a9a,
0x4a08c701b78740c02804a55f2861746f68d4c1c80546e6699c6a8851b80029d9f2dd4a460f8a3400,
0x91ce818db77c604111c08745007413749c85219a4c02aa1698000aa37d6ba480053177555bc80922,
0x6ddf1810447021d1401d04dd272148669300aa85a68009386e298ab84462499587f6888aa9250953,
0x2589871ca32509d2f046001aa32574275f228c69a7400721d9048851190f71c96a7000529423a063,
0x118003d0ec5292a29d9b4f09d0029a29caa4f1306796b51d9a3e8c4a242a539458061ea74851190f,
0x2a9305ad47668fa0aa1e4d8465ddbc48928231b7876380c8fa000a62ae11499587f62ba212491c46,
0x299568e63a551614990c4fda6163274fa598a62ae11119265602a669fd51e883029a8a846000a7,
0x6fa8b0adb75d4fd26461616107c951489c07066d0900d9e66a52043689c65168329d4a509533d046,
0x5153b930733e9b39453e4d9162dd386fd1da0c005896b572343e800118f63f14ca055a6eca62b686,
0x1fe498fc8d69152289000e9618f99b55a6ec995e985532819e4ab3266a4d54810d9a68a1f21694,
0xa2400939bba50f64154ca04a6a4a7c54e89938004a0bf499fe55462a48f454e940015a0c4fc93a4e,
0xf6a067c8d547690c095927a50004a126561fe89c2b54db76e41c3a23792579865474ca402d032,
0x6dc62a49533a29851d9a0aa7489a99001a43011ba60006ee944a0bf30920499357f95518a92a2694,
0x4ca9a000a62ad264d5587f62554e3791d2167da44d94766a260aa9a001282fcc249935561fd5542b,
0x7f54e5161e49a9c2fd22231b7874049380052a9a531553e2027f5262fd22231c16de9818d592d238,
0x809fd498bf4888c6de1d012940024ea515a0c4e63f299a68a72aa924f1306796b51d9a554c40aa02,
0x9a8aa90e6b5087370dc89f930a780058ce5a64ab309224a08c6de1d8e032a74004d5588de9900155,
0x3c1634f0f63f0b79ee81569bb5013870a7c0a24611800a74f63f14ca055a2acc99f1358d54851c15,
0x6b9354ee4c1ce51a39bf4da8f1180060988a1d9203c46a28ef03c0011a8354585264fd9393ea789d,
0x584e961a6d569bb9e66a5219a688fa87d451194359ddb11800622872a0995e8436154c214ab631db,
0x2a09d3bd472a9a430142721302dd8290e421cc4600132485c1608003d10258cef0014a57cc427400,
0x56547668c4a642a539452ae1ea529c93800118ea3ad64398e95467d61589645d16201564a904d56a,
0x3a24e0015951d9a0aa269d2740024e4fa9a29caa4c13651d9a8782a93800a769a29caa4f1306796b,
0x939bb4a0bf309204d56a276892a8c45ae4e00031939282fcc2499355a9587f49d0adb79d0aaa6153,
0x3bd4a274a75a93c30a84489c070484478b9a0400938ef5289d29d6a4f0c2a11227053d4ccb993800,
0x5986e1b80029caa4f1306796b51d9a3116a539452acc2555224a08c6edb780a1d0a80487a9ca0c00,
0x7021d1401d04dd27206c1b8005ad4766a530f02a215749210f7e530229b75ca1e0ca0d8747283400,
0xa0683529421b9bb4a0bf6f28b5dc6e000311b8a62ad265a9587f4a8a215391ce8836986ddf181044,
0x609c15d61b864d47e67b069b91e02d9211d0028b9f1354de4c81000590e63a561545853ac9993a01,
0xa09422ddc84b84171d1d8320754c2b6dc0e3a21046122702180900d7191d00135930734de512b51d,
0x9a94810d9a3ea1f8d485084c46cd736b94a8111d3d15349e0c2d1354ee4ca10734e1bf945321b800,
0x2dd386fd329fa511cd1d00188a1d921b8f65854c3a5869b4a62ad5a6ec995e861616794816a53da0,
0x4c1c8878127282f0b9b97e400475765e98a63c1c5d6192b53d4de849f93c47400680856b93ba113c,
0x181c7180002644e0718f946195d5322b4b72d1374c1217021e0a2040018a2641c63e195d4ad4de7e,
0x4de512b5365d4b763d324b982704438661b351c8069b99ec781064871c2d1180070e7e4c1c887812,
0x2ad5a591546ed205a8f6831fe9b54f4d6799a94850d9a688fa87e35475f95d9a06ce046142118073,
0x48928231c06de028740a011d276296834004d5588711d000e99b5643a86e000461ba7d59ce9618a6,
0x5467d614ea3ad8859192835695a91d76191508cb5dd556f20248928231b70121d834002acc2a4155,
0x8993228936334a200177555bc7f522a5d264d0b33c0944e9a34024c0012f6894851e6a9ae6c1b961,
0x5a958288a8288004a0bf6f126a21796e5fd0c24c001bb8a8314924c32d593b1044d1486682a095bf,
0x64899931bb0c4a22acc2556944888c701c16de028751e028b9a54847ca845d13c6f4c7284a200169,
0xf122702843c02821134898c84d8a2001675328793800590e63a5615467d615893acef645885295f,
0x288f6584e961a6d569bb9e6079a9489719a96e4e298ab6320c5a5544158854d566489932e8b0ae10,
0x2b5374f626a102809dc24f2174e0222e9f30e80e02e180e800681ae215ae001882a17a215aea0400,
0x9b4a62ad5a6ee795a56a4d66a4169368d48971568d61f96e8150d5476dfe481ae5e9766298f07175,
0x701c16edb780a1d47831028042e695285f26f574a04005a535a4da340094a6e81000f65864e3a586,
0x2acc2555224a08c701c16de028740c4780a010b9a55378541c1c629a04002a2812acc2555224a08c,
0x11a0d2883a590e63a5615467d614eb6219226681a41d15a56a0569368d006b8945d1d003c00a056a,
0x288005d98652c3a2ae9059cfd288004743a4bc3a000ab36d67118005a69368e7a53d4d3bc3a0000f,
0x7f9fd0c4db000a26118a52ce9619645e8f963d4c9b4ab9e66a50ddb055c8768145d5ca674944f5e4,
0x489287054e3f5ef8751e9e9a3231b7010b94e9c44f52fa10a20014b3a586591545d98a3e54c29926,
0x610fc5d957618fd759a3a41774e922706314792f2e6844f500000a236d840e9762acc21198659d55,
0x4bd5c688e451e81001766194b585d6669a33f53a4ee934bd47712585097732e0d000ab3084659d4c,
0x565bb89c5e1e1b90722606d3772812241c6791208651ea0cf04c936336830013c0f0c87dc36a0c00,
0x7087c93e2d4887c001324d8cda28000a8786ee8800281a4d059719968d6255a5b51421088e4305df,
0x2934159968d560842277e88899372b575126331046c72812251c6791208651ea28f04f0c833538,
0x3ed4a8b6586bd7d5f9103451923db61f000085dfa206c8a12e2e892441d55f4906da554649e3462d,
0x6294b530e9619909b4a65517a9e58f9a943a0d6a3047c4bd5c6659e68a1c4e93b4c01451d56728cb,
0x288003d8fc55e1c8dd4549e6a8aa6b9b27b9b53052d84721760559328800288f6401694d54f83584,
0x52d4c3e60d001849e976539864000051caa690c059542364a22acda598a2001355a8e44f8a2a6563,
0x5d6338d4411b2740c5ca901fd4882d6e61d17a6c001454016a9a94b9ae6c3e66d93c002ac4659d00,
0xe9619905517a5d9846282163e6c3a8f95926c0014f5326d77e79a226a50d5c76c60364db4dcad,
0x602b6ddb95fa400c8b44b8658f6162468b0013e58e99a240076dc54813029d65365509d1bba2683,
0x590a6a0d4229caa4c1509d1bb3e2278181703a8b73dac4dd7e89a0f1da8b0012049928865fe83d1e,
0x481264c1509d1bb7f8f889d285502b6ddb905e065e61903a404cc180c8b44b8658f6162463d00167,
0x53d933a8eb56289a2e3d555776b2839d0aa39165288006edfe4a1262fe83000a6a0d43509eb29caa,
0x4a1c187533010b9721c44f67f514a75956644e3d000a2669a28353593cc19b14b611876267a5d821,
0x5950829d3c9b0002acc211a0d669675563d6114b530f98f4005d98664cfd52d4e05690231b77bd22,
0x6118a52cdb618f95e94c9b58f9e66a50ddb055da721750519d7293d251e49fc005aa4f515a344d3b,
0x57d503663d0027f5d98652d89a2cef3d1d668d3b4213c2de7b4e1c28aa2b0a27f0015f540e4a2c00,
0x541b87e7f0019a68c154edc8420144e1c2728280b62b9fc008f689475589b27f590e952d61624ef,
0x909401e1372b6465d46e00105588d9541596edec7f927179b92d1239fc2177e888ac2d71c417221e,
0x167584ab3a5866406e4d54f5a9545e97662a793058f9a9439fd6e4f8d93c0ec565bb4f0b79ecd6,
0x599404e1c24dcada254b61d897257505a4690c286ed598b000619015e94563cd95d5596ee460a289,
0x711764ee6c3f5083053c2de7b359386fc784ce7e4de7c91a430013e580f03b22c4f16229cb79ee42,
0x29c6e0013553e2c4156244ce450d596ee43619905d98a9b14555e1c90c003067f9b00052dd6611a3,
0x8ac281f0001f0a28f4f61b8fc552432acc21194c611575d9863f6905dd22706314cd452e69150566,
0x6fa0c5de43001603d0a24f0a767d66830315660b301754b5bc8f4003c19b4a8a20013c2de7b4e1c2,
0x5d9846298f530ab6320c8f50558959390d95aa3d0014b5858461cfc66176551933f63d4156239159,
0x489c00551e0da843c19b211324d125a28cd89a252b8770d8004e83668dc608836002433a5865517a,
0xe9619909b5545e9766118a9e58f5326a2998c8320350e5c480315665b7f60b32d75125bc94219,
0x1dc003da3d0d9692ae0d68d674e99828836001055583652d61610fc5d954588fd391596fa0c5dc36,
0x5559836e83611895d98664e8b0c4ef3d1fd759a3565264e9af34925334005a4ab835a359d3a660a2,
0x590eb3be4c6ed4d0c67a68e0e4e97e3c1bc4d122a5c77000fda2e4c6ecf40c5597f4cb54dbe00167,
0x498db611895d98664dbe5856a3bd5f540d9334001dccd298ab6312636d8461d895d98664d746f961,
0xd80059d66660aa36d89541be000cd59d556628336d846257661a8b3d159390aa594cd000a62ad8c,
0x1dc0051d50668e8400210a8c1a14444c21d714100c9b7040000d877335633d0ec6f98c2892a4f19f,
0x91c310420e7e1721dc003f64c6ee2a91c317f55439a0e5c9f8040aa691654b4d93754e111c072420,
0x6f122231b7874321dc00298ab63126560db6118762576619935d0775856a5916e3ace63664c6ee2a,
0x374005994c610aa5d94766986758cd001631dd67599be660aa3a0db6114766976834fd5624c5de47,
0x4a92c2d2381945e6e6181706933ccd001a43012d6f8006199352dd661d9a0c54782da4301754b5bc,
0x298ab8314f3757a5d9846294b0c66d63dfd82e795d66a6f15c489be51d59669a23a24f038c17b12d,
0x4aa0b3a0210a975125df6f219285224b5c047a468ccb48e02c10518179b78580c33400848fc550cd,
0x6616737400335675856e298ab3a5866426d4814f5a9545e97662a79304d97b20c63c319a9475659a,
0x5d98a9e4c18318f0c66a82d5c5d4d96f1475659a0842a77ca1956334c0cd000773d960334770018c,
0x628219e58f0c5df9aa0b571756f1227008345884956334c22500167584ab3a5866426d53d6a5517a,
0x5523d51d9a8354f9e94c83225334002a8e45963d001475659a688fb93dd60a83c305866426d5e976,
0x5642a560f88ae8591c3c09530869c550e6a9ac107c51b0c9ad8741e489f82fd26078003d8cd848fc,
0x5aa4c6ee2a0c60e5c9f8040aa36565040005664704010002128f4fda2d4766a4c6ee0d75a7a08821,
0x7097e1f40a6ddbc43c4c22a38078001dccd36d8461d895d98664d740796758564298ab3ace649958,
0x8e21c4d04c000db591265618461dc43a61c5d81f53d744d1933adff0564c6edc68a8317f60e54c23,
0x18c5e0fe1d078006ddb90285c718d1089256bc63000fb13028954849622d130008743f6ddb918c2d,
0x5a965508c1078f65854f3a586641cc711545e9766294a80e8663c1505031729fd82d756f1227004c,
0x55162712587bc840125587428010004a155875ef02804719c407c630014b530f91300059ca62accb,
0x6dc638c4fc55c040001e391655a0cb1184c611875d98664cfd055776f122231c06dc633d8fc53dd6,
0x2700f6058b1b836374104bd99679a24e93051c045a4ab3084659d227004c611875d9933f4155dc8c,
0x12fa05a2731475a0e404000611ef5d9546190650e5c4be81711695384603c009967099e719ca73,
0x98a5f9801000186641033d57661162530f432d50040003d80f52d4c2ad6953c104165c44d065880f,
0x1cbe0ce28044058580f000104be81689473916532d557bd4b531030780097113979650429157ced,
0xf079692ac46555667bd4b5318640d7662a5c5159e688144c147728ac2949278d196d9b87ed78,
0x4706e00164560f54361c975534d25f42c36718226bd257f5fe0c4630007d1edc20d8005e1706d81e,
0x8b5af961196d97923d101ec004697c6d9b823c90471106f13b1dc005595387135376034697c6e1bc,
0x7d063001866417a5d9846298f52814055ca078b2344633b8f653dcc1b90d5507b4ecdd80c7718c00,
0x4c14732d655086352d61611877bdc43d9765d15454c1f56193870154d1c642a5f975d30d8b25c172,
0x640f55d98459105589015414a32c0f0014b585897bcf63bd545415f32d0454c6e0012f6659e6893a,
0x4940e2d0cf460698606e0025c1b9903d5644156236501540630000f59ca62ad695a8c118e5c1b986,
0x9a954a226680d351dd3029d9f595421b8604de552b5751ec00879372b6335d477001596edfe7dd27,
0x10d552882847780d1a5f1b86f11c284004c06c334a19017c80d354dc6028400954ad5d4cd000f5,
0x669a20882177c7b50d5c76dec480a15646e8d61f551535f17d5d41783ca7820ad85d304dc27878a1,
0x1863d41e50e0f76d265f8003b8f65854f9b586642795e9760798f284a1000cb365655e00054147,
0x1558c3c935154005c1727d1ad001bb5f94b585847bc2b6e5ad6b12683d705c9f46b0005f1793adad,
0x51d9a28564561ac5642a9d22b09455640f55415c434630014b61187625765d02264e1a0c5ad83926,
0x54e082b4a75057800164561632854b625503d147669ac0aa748ac550945500190435502840018d78,
0x832354d53e1dd754c0ad909376b0005646e66a0c51d358b17d000f52865c5654766a351b97c5f575,
0x124dd80d29154004d53e1de744c0a72de425092e5013776cad48175126178bc260963b8d93f12400,
0x5a8c118d6e364553b8f65854f58186641ec5e9760798a63d785517d3d14766822085dfa21ac0c5fd,
0x2b44900049832354d5752b537505c39f8490002a0c5fd124dd80e0b469b85d51c6f04900167298ab,
0x2a9a4a61b859570464d118c0051d9a759866417a5d98a63c22125543d55c2855954e35850a75d541,
0x54d434dca776d304821e85c2705c00831f74dc0e1a6154a40058049970f441962551017bd4b12400,
0x469b85d51c6f017001351de744c15729cd6335424dc601dc0087e3505d752b4e34a554454f58520f,
0x759866426d5e9760798a0867963cbe088175955c29c7b4c1ce05c0005d590a831285541dcdd80e0b,
0x76d261ddfe5f9541240056431285fd55077001eb3d526551fe7f431124003b8f653c4904147669a2,
0x52c10001471254b611877bdad5d974551931dd2683e0e0c449001db7ad431dc00619766284950d5c,
0x72896788174d9c3879320a9bb2d05e6dd1b1240097e6105c00298ab05c499701058cf45815062503,
0x51c0f001557bd4b53186641035d81e6295050e5c5725d2f947669a245163598a129e644c26372012,
0x79c991540050d45714e14c16629c100018162d6f03c5518c10124f6531847bd7655186419d666a5c,
0x5d5774c15729cd7599424f5c60485592028701c24887e79cbb264550027b1f22b4402870042488e3,
0x5ad501565c4045500147669a20867a0892f53cc2040f59a99c5515a6ee662143d7be356a9a081c37,
0x15d1e8e6522e4474b5dd468005955c2a92f5a1a737400970f51dd623d1055807b0010144d601dc00,
0xd5e77a89311c006bddd0852900122701c10a11e8e4b92cc474b1dd11c002644e055ea489c070428,
0x2649379d1a00166580aa2952f5a599679a269cc24e93055cac8c61c5d5774d129495196ea3a46847,
0x4b000495196d9b86ea568e85c1911b0d5755dcaf3712c489ea468994d5944b000706521bd2c001ea,
0x1652d4c21e4d8168e93f000b760a3a8e4164b4002a8a54bd99679a74e93055cac871344b1af6d485,
0x489c07042847a392e537212074400810a0538c61020006bdb52156e001c97112f690c049e4955da0,
0x7d3a4c15771a1c8c4154d1755dd6e10808495272f4470019479c9338c424413d2e5334e5bf10800,
0x5219a688219e92f53c1011c003d66a67154569bb999ef7f83711d2c5093f53cc23692f6659e689a7,
0x6893a521033d5a75318461d5aa0da5a41754681510855000ee3d94c9b58461d899e5761547b37447,
0x14c53e7a2100040cf56714c53d8461d89569bb4fe83509b22a9755dc3a651972643a000da4bd99,
0x154001543a50d48669a24bd452a9a4a61b7680844514a6118922c212d5c522530104342de164603a,
0x544a001662a8a54bd696659e6893a4c1482b1033d59c69d4c611875696ea0d196e9b2a40355d51a,
0x3d55aa0db25d57765d9426484000da4bda2521033d5a73fd4c6118756957a0e1c6ca901297579d1a,
0x6892f514aa692986ddb86b94a6108b4653b3499549a837f55a0c1bd0e8005308461187669a35213b,
0x5682a5661e4da5f4284a0003a5d98453103521a24bcaa5994a4503a000550e8f21288440d145219a,
0x50d66714a74c0550014c40e5d129145996329d0d4c15aa0dd165421505cf128005414a744a7a0d30,
0x51d9a6892f129846267a5d8215405553cc2040f56715a6ec856a9a04c15735c798ae850400040d14,
0x589bb5d8dd6819c3d08526d606bd08465b82111b30a4d160100025c5703a000109707740c100003a,
0xf5a34ec55001a430127128005ad652a8cb5a4470016711d550416b594a52a9680e9033d54c6115a,
0x1dd605a9643b9058313515693559a389dae5bd76629f71383d3c4550004a541897cd4a29d3c41d08,
0x5e81e7d98f33d750d4ad7213770d309f835000f640d641dc00971013d554569bb154f640d6415400,
0x2560d5a0670592159a68d3b2113c4c1c8878156293722a7c44103000b760a398ea511cc840016f,
0x6ddb850830179192d5034fa3a4696f5d835629f78d48d054667201401e160d400682511cc6f70d1a,
0x16a591cc3ba0c4bd350d54766a1f40da0670854b0005bd76629f71383d3c503000aa129a430298,
0x215aa6813055ca72dd4276e83a18ee4d4ce3893770e7e338004f9408de429ed378acce0a1c21f8ce,
0x4998c4753b3c835000ee8313540c000d54766a1f40d9c338350004a92557560ee830354d4350019a,
0x4dc732b6515d53663cb7185827c8d422c676dc60000f55515a6edfe1dd4f4b0354bd997315787103,
0x9e976681b381185084604b13e50150435272d12e48d3286c60000cb1294a435400025f9452c00060,
0xa74c13670dc84c8124b1e2500002dcb44c136485c0878284b0007fa83a18ee3d9038d52053df9,
0x29d780017a5d81e6118a2c84e504aa29d3c4c1c8049ca2581b5021e42c287087e2580054d4a43541,
0x5f4006ee1f18154259a06cc855e12c4b9824c9c33021b4d92329d0d50589540600025f42d0a4f153,
0x48136821d5d819729ae0010d529849e97653e533d9586b0005644a5f8002a8a7565308793697d0a,
0x6dc3f4c21e4da5f6b810000d62de7b4612e88a21104340fe162d48d2258a0fc004f13042dc887885,
0x10400618f510c350027d61810298ab11c550d54397548669a276d2f514605682a5f5ac5657e69298,
0x11c001105070050001d243c1d7093811c004f13072013875210d6625458505c990559a9750f76485,
0x978ed05e6010400508412dd8211c410017a255bd15400989516141726431974ed11c506f5715d1f2,
0x552dd304da1e154004b9326fe1b094550025c41047000aa690c0a61b7529f12285561a621065c,
0x95130224006ed5a1055911d476682a1550a97e5d3d551614311819c215aa95130104005c5747c860,
0x2a2545a9cf73c002acda599d1001066d566388d21d9cf000a67a1266d4001a8078617d0002a215aa,
0x692986ddb85082b465c87f530050b74612e5f5f5745cf0e6188583b0b1c686c1d708184e23c5f800,
0x2dc21cc2887868000a72dd9f509188600e1a19a7657d758005f8314286097e5d6708966947054aa,
0x195c20a4c392e1a465ed090bf2ad4c3d9e0a0dd90016a41909160812fcbf001d9720680559a8621f,
0x5f9f31a9ba7665d521a205d459889d5f8003b5d64f1301a1422a8c451d9a5383d0399c860605c00b,
0x1516157e76d47690c04b1825f800669d90a85576c007ce1f1a80e072188540b6fd364c8b776400,
0x5e19db75f8005f9863d4355e948689452a0c4a09b3529422dd0d7211849c3435218255b719c35,
0x5097e6197a10db3a08b7460340d000546626141776d7e0018610dc80d2185f8d46092705e6498c34,
0x50a48245e80a1c01692210dc38427e4d443000ee3c85a1680048937840430025d521a2514a83114a,
0x181701987a2bc43001861dc995e9855319c084a62ac8553ca87395724d6a4c1c7338c929d530adb9,
0x5e895670b5164844c21e4da3a46834001857cc151a9d6721301680066843545f31a83d039ba67218,
0x404996154a540aa0d4000d55a0d04351caa129a430298745b750a490ad57560a83d94c40c5a54586,
0x4f96383048000075f4432dd9f460430013c66cf0465184d8b42c61546d276dcf40c0487c84300186,
0x120a74f10766cf04653630e1e5c0596a8480014a3d26254c179804812000585643d884001133fd66,
0x6149156848669d93fa5f0d00011ced97e609894a29d3c4d9c366d3249cb424400569f31a9ba10c84,
0x598d2439265ddb224c0076d82054b77213012000978f4588f53b66297e600d400104349725e0d551,
0x338000545a720314c0602dd9c4609b5f5f5141bd0adfd24d6a2a0b52163c1cc6f70cc3001066d54c,
0x6edf31699a0c03d1819c120003b4c3668ce6edf10c460671bd140c3000300ac607f59c24c855a8a8,
0x460734de18904ad0ec1a0661771d20251d7068007221e048131cc1671e2e064c3001516144830d5a
]

private def ch_1_1 : List Nat := [
0x6ed4c53d9c9242b29957561fd2a1d83b903830850e45968d3b0981a6092c068008e8c34c0b74b639,
0x8a473072150d0000d16b0e8aa690c0a61d16ddb8529192283550848618f51dc995e8612558556962,
0x19c5ba960d1f32243a075f546c0a2f5fb4643b001c0935210e8001a97d01dba19918464ae33121,
0x12000531553d83b001d85a1573d4ed545850ec600c5bb7cd7d0d1af0f40b709d20a424869fe09834,
0x782834a0311819c6f4855b8830e834001a75e98654574181850c415a0dd0695e95fc61000ab32d69,
0x6e83b1cd1b19dfd935bd494288e46700134871560d1421214c0ecf6560c21856855cc73d55153985,
0x1aa16460ba24893465b87ec0a025c224c00309e04a0c30016a584c2780f64a095000a5120c7465b8,
0xe24d2e800255066d54c30c932e8bd935250a25424c0046d276e1cf464ba000510e47370dc785418,
0x54c25709c67f41d495f52f51b19c008f01c19d4a509c62e8937f42b091b79351b19c006f4507c51b,
0x46119330a52f54246db7718300adf6025c286883200af19c00568313b467224850a83d558c78ad42,
0x1868356191871354ecf218400538bf254c241909160830019c69c825a14e5b8676edf31a97d6e866,
0x19d71181ba0c5bb5c1f30c1b75f40519a282bc321e8bd465af0f40b7082986883761421214c0ecf6,
0x5ba1c5a56a509e819d1b6dc2b40e830d0002f4dc465b86e9284706a3ba074d467001852641505186,
0x3d4775304852835404610012f6659e6893a4c1470d061545863d57a568776ed9c69d4c5a1572ac48,
0x5458519ced97e609895f52847294484943b7f9fd0c43b0015a211f3a446a6e969464ab2956619c00,
0x7cd271a9ba464ae4c9238903b0015a211bba45692ad4c3d8c33bd4d20c0061901265855406700061,
0x981349895f529b111cc75c460558317ce270381c1ce1511c000ed6b19d5120ced11e5f559596ed34,
0x9680f04188a1d9206834971486892f010000d25e0ed9b4e93c68c471856b19c3400151614833b65f,
0x3a963384da5ac1a000e93e55a9b4fa9e4e139d6058cf4068009665a040005752f570e103c0001259,
0x465256e8ec8c934019c81b46c2e4b50d06f47a440ec00705c348873910340001a9f5516249d530f4,
0xd1320199b4e93c78645029c2094060011b8c8ae465ba019c81b46c2e4b54786f91006001ab46cbd,
0x4c594018009f55161589620a86494c214ea3ad55a4177231b74a283568310a8e6809fd0ed593b134,
0x5100f970109965b99e6906806618e93e55a6ed4c9b5846261f63679085543dce7715fe13a83a0290,
0x3d0f05593487025001863e5766126d532792ace7561466661c4e9343c01a00148669a2519452acc2,
0x2d23e3c13270c6c4d8d629d650ec005154e710340001a52d89094465154e7101a0016951999a2d3a,
0x39d46679a236c14661ca4c4ad790940680052c34118c15199e711a653cea5623058e3d565bb49c7c,
0x578066058b50c1a576818f547689465140f0180097010996679a41a0ed863e5766118a9b54c9e4ab,
0x5314b3a8eb619903d41e5402155cbe34d145896529d307389f91c5f4a1b9695790ec009966706800,
0x6298f2c81507dd371836184005a96839047000ab119675a0e41180018d47669a2518ab3084659d00,
0x12165508e41856152cea7fd584753b8710c4d03b001441854b7bdc45554f3a86d001867317a5d81e,
0x1857662954568b5051f72346601e16120005114232c470018162d6f0ed2f665a24e947118473046d,
0x39e0c4d483002836311d4ed0c1b4005e9760796f628b27dc142346601e161840069dd85be7d618f5,
0x39e074d4bf0015524cea27c0012a49254004e93420c933aa836551d4ed0c20c005314f710930006d,
0x569576ee1c2553a5a13420d54621925e82b6dd9c5b91b2f4dc465ba1a89f2fd286311d4ed0c20c00,
0x9351b2fc006ec957cd3a5a1341a97d6e86d0142b6de280c8bd371194a1af6303d4ed161b400618f5,
0xb2857d616075c20e423325fd1d82c0013a5a1345b8bf7f5266311d4ed0c2fc0054c892e82b091b7,
0xb5b90e568559150e4002dcc04e08a44039001588706d568313b460672962fcb767e984b9188817d,
0x15a0c4ed1819c2083954d155a2986dc2b7c5bd14039001fd84d3b4c535324ad87051099c786894,
0x7cd685f4058a06d8313587157559150b00054c2b6ddb9958325e5732f4dc45dfc23c45701c70806d,
0x646016f2839306a6e88c6dc3188c32180bd6716e464320011d4ed0c0e400298cb0b0e73a8396ec5a,
0x27cea3ad585de1c0c8b767e9816a8d6e12e464315f620349fd806854993b0a9b00b0004e9684d039,
0x30de06716e2e926224d249432001466659e6893051c471216a20e7d5454e6158962192050990b093,
0x71815650424c50c2e4587093911c005454e624c3530390015a3d4ed9f55153985625880c54c181fd,
0xa0da50e5863d5575921c4d0475dd7b17d8a6e4995e45c34032000eb53187635ef711751841f67037,
0x714854c0e21e62ba1439001846294c139143c5500f5f30e4006659e6893051c483693a5a0326edfe,
0x668399f5516258853192104eb4a2900c800618f5569646ee8387ce155c39a40eb53189635000859c,
0x5b81592a1c5dd754d0420212549cbd02000669a20843d4bdc581d304c4d70e400554324bcda51d6b,
0x3aa4e5318461d89a1d51618f55d95a551bb671fe7bc370e5473693f3752f6659e07da74e93071957,
0x488bd465b66e1ba0b40d79dc605432001c1906291bc2c0022789816058005743b0b0ab309440c8e7,
0xb464034af7182c0552279c2c001016c54d9e9c9669a34e8f04d03a0a05705957558b5959770b121,
0x16b541010c800368325a0355956226da0534a58d2563b19b21459725196d9b86e9774d03a0585c,
0x5d96f59d867bd543b65f98262a2d600b000a1d51618f55d95a551bb671fe7bc370c82c581010d42c,
0x16658cf43b2325404b4859b6ad3c78da90503b001bb7f85f6e45d0e40039cea531846242c6058b,
0x6058b5bd677bd4c52ceb619905d81e628d30e4317f45d6e44017e1d0ec42541593d03b0004618c42,
0x1027d62192a42835695941040001863d4675915a6edfea0c3917db96945c5ecd010000544320c800,
0x27d5458562588531923ae90a0d5a0c4ed181fd97e609894a57ca5411b1494420016b0c989530eb,
0x51310e9e616092440470003917e905edb96285c264d00e400615892654c3ac3917d7b6e4d017046,
0x5956226caa294ec8d19b535196e1ba0567a7183a03447001b140560368e35367a669a30553a720f0,
0x68dd74e8583c03a0b0000d5655889b2a8a53b19b53568465b64d1c96802d1641612c002659711c35,
0xec40109863d564569bb7fa83694460e4eb5318461defa1d765d59c0dc4779c4b6c501580da5367a,
0x2d11848e16880110c8002a84a6ed5a3d4ed5458997e6052a620e4004e9343c037000ab309440b155,
0xc98162c635bd596ed271f0b43c13270d3629d53595ef52d4a40432000390c959615bb7cc1449c07,
0x169558623d0400018162d6f52d897bc25550633b55097e6098825000f5731570ec00870378c1a6,
0xb1466659e68832560ea53c3b584259f5516258853192100420d55f0100010491569f31a9ba10c42,
0x3014a3d1270e5bb978109955a56cfc018000040200d8060e759da779e00401a6806a59042660225e,
0x56959410250003d0f107094000196c5ad13526686681a964101065e2455a7cdd90f0f0020002a9a4,
0x56ced1810697e606714966934988850a95f528c74113655a260b0005b16b44d499a19a06a59095f3,
0x6a47a5f4af19839000ed97e604d26257d4a410a55591989d9b0713a4f1a331c0e1ce150c80056831,
0x3d032002590425e0b1bb7cc6a6e8320ec390d55f0b000464a52f54a49cf40ec0066dab6c53c18170,
0xdd3468d4c3c0c6290a94f071219092148731dd454d207fa1985d1e14cb62f522700560e40057d62,
0x54320e4f43b1604d0ea89e2955ca831977101b4741740e4004a0d52d87270d1e100005596389cf6,
0x942c9941a9c0fd9a27126a6a9ca732704f9e66b0e506a326e3bd5f44d0458c080015aa45bb87d69,
0x583a0a016001499a19a068109ea5e5365f98a600e4003d91358c2c0016d9f551615896209964808,
0x535a39e82c000ed41016128d96ed006695b524f60e400558393d8ef56dbb5367a725a34e8373c19b,
0x3b43900039551ef5be6506a703a8eb9a27156d64268ef9c82c44e733b234270157a8a24a93c67d3a,
0x52d8461d895d974549930e42c57c32594f43b4aa058080016c5426240a68068105be5e7bc1798154,
0x13e29484bd465b86e80d71824029ef058003d0ef525ab49cbd495197c1fe5c95483c16000086058b,
0x5dc370000e0f0696e99b8611949c652b82c0001657cd95367a669a3524154e8379c8f066e730e89c,
0x1e02e4f1ee0c80065d316867c0e4000bc2e6e42e00127494ae48e2b0a078708d84e0861d87995ca4,
0x68821519c50e5282d9240ca060f02c66ce3594a332925555fe058000c95438ce17f898558378ad9b,
0xf0f043c4d0c8006118762552544ea3ad8162d5b6ed765d14364c34268c10596c541023d1495799a,
0x87e3449c4f2f4e7495fe554c62b546218f2020005695b3f0370016c5ac325695b565150c8007ce1f,
0x3d4109701600008970109967096e710594b6218b5b55152185669a2265453f4a8268850c9ab0ddbb,
0x5254d6ae7a49d4a2f5257f955550df0e40097148042656acf949d52614bd26525621fe55032000e9,
0x9941a9c26a9c6799c89c9cc400004a58d62101130e59a524390025c0c810995903e5521000044d01,
0x102591040c0f5d342488218ad0180068d3a66c3a0edb66e05c030b21988d8580c00097051dc10400,
0x8d00c001640e4ec8d14901a5c52010995903e552018001dd529b585625907cc990554c01988551fe,
0x1ed4966a1f0f44e3c406000773aa689983900265068ea9a26d100320025c042653a9526416d0c948,
0x4c9bf70c7f4da46388750ec005695b641523aa65040399700c001bb0180c0c8100e552615907cd6d,
0x54a6d61589641f39e4995316d5ad486683c9a58863cf066d0841554219270b1fe2b5255d4ae33d23,
0x70e154c8692c51947db885d1b09cb48993409c0049c2c494ae33d234c9c38ad361d4e20b00039cea,
0x625907cc995316b5219a0f18887c0e3c19b5504e0704d7f8f713d10218ad2a4885602c3d14a32136,
0x2c04025549500d5140940064025094009941a3e6689b4400b000970109941a96c3b590f954985,
0xc83964152020000040200d8060e759da779e004021860580c6ec065b027095645b4320e59054806,
0x55c5e720b501c8d19a1609c005a558924250003d425d3218882b4160019a87c3d138f1030005916d,
0x1d8792c03200163094a909d2f4e99e1853069d57871348f07470e391c0792d825000aa926986dd42,
0xec0009d2f4e99e18530671a737557871348f0322b4e25d4596ca2b4a126490b00d4001d1c38e470,
0x94181d0a90d5690580070e3906059858bb19818000e2334590d4000d425094001293a6bd27494bd,
0x5315a6ed8863df3551fe0314951c151041668c3b09d2f4e99e01c614c19c69cdd55e1c4d23c138ff,
0x550be269fe179b93405d094005ad14541857cc0c03000926986dd571785f35418001526158964099,
0x3000618f50202c964161dc3952668575a256dbb9992f518eb0940c12818020006058b5d97a0798a,
0xc02b7d9fe025c286857150af030005c0602bc7a060002a85a508160019a6883d4bd9ca61b718030,
0x31476680e0f618670660600c0000c0592f6659e4e97d19818671a70f4826bd19294bd5091b6de96,
0x34002685d29018000ea3da669a0160000c6058b52d545bdef0300056a7d545bb615887cd921a9ba,
0x55d30d9c6508a54a5196e9fb0f86b291d4498250019a68d47054634e9af46e4d2f438465ba74c0d,
0x2c07f491c28ac280b000a658e4a126824b0111c14782c0015316ca309c004bd4d6659e6893a4c147,
0x367a08821094635b1475410e87c98134270b0a931486508f2714324c00d001580b0f2219de4a126,
0x2aa925b0250018162d4b5bd8461d897bdad5d974548be64cb20595b555bb83c2b6ddb9060eb99a68,
0x181495759a6899c5183d214a96a93184d534556ba61b77d42b141bd094006edf31a9d61a13009c00,
0x49028914250003d02dc2671090a060218580a4a9869584ec818ad962c1240b0000954209d5b0c506,
0x4195b6edf31a97d6e82c6bd18464a52f54249d1b6dc487a0300ac8a5a1287f9f643d26a58b0025c2,
0x5296646db71203022968181f64390f38177a59b2025c24902891409000254bd99679a24e93052547,
0x243d02dc2671090a0605d03e160300a5b93ae1a1749a098b07422b49009001af0ed18464a52f542,
0x5ad9a87c0e0f618424661940b6fc3e9c0e01c2719ca73270090012f6659e6893a4c17d5254705466,
0x6080c00259030ed0356d9f5516158962192264255301656d556edf37f86a6e80909d44508aa5b147,
0x62581549763ad9313c250000d5b5516149913cfd058006058b5d18752c0d0021f51da43004a8e92c,
0x2c0d047924705c35ca1b4b827305006bc3b8f2450e82809c0011072828de4dc27000166227d52d84,
0x7c0292d9693cd348ea3c54e7a084a5534f8775190b0004788e4921686c050a40059d557a9fe4a126,
0x17db96a1790c80040022219d44a1260a5fe83cb60adb92789079431001ea4a1267f95481a0f01d72,
0x87c0c51c154bd996793a4c01409cad2902c5920601c318f13489d580c8b60a58e4cd3770c2700128,
0x9b9e8a3142588df0c800561e9539577366f9b82c001889f54b6118762581549763a8eb64d5b6ec9a,
0x555348ea3c54c8637d095a0852a02c0002c871348ea3c58c3274174671a76c8829f1d42182c0014c,
0x4d4b68c52270173075fc074008460b0c07a6dcaf029c21f8300002c4a0292f0b02d9265a5587fa1c,
0x2a0bd465b653c9071c5214509074002190921c852a16855cc7871424d07171a3a8661754d1e20030,
0x4f4a567509751795cdb621dfa6be3c0ed194f8fb020004801d6be3c4d12a89e291895655d213a0c6,
0x9f55164985624376edf32661f030fd51c154bd996789a4e930050070b1063a94c2b4a4075e865942,
0x5a1f024000040200d8060e759da779e004018080266506a709a26a9c4409ca732726b094270356d,
0x5180f03c006218ba1d486892f514c4528095180f024003b8f65498526586024105fa5d0240099437,
0x6530729c8048130019d5d4a4769975cc134f93770dfc05d3398cb61161d1290d990130014968945,
0xfe5f6b8190004a4366498c174b18205800384a95b160219a4a61b704dbe2d8d54792b705c322cb7,
0x1b37b1765294009c004b1234b93286c1d0015a56515068002a9a4302986dd4a059bb5682a155ac,
0x656c069bb87df30704e0383d0f10b134274b01d461824c915860d4865541a45e6e51f7f8cf17013,
0x690c04b182064005b04d448e153c274b11860932860d486469179b947ccf17019002590425d04d4f,
0xa61b7178b58008d0813c42c1a53ce12a4d528020000b73591825e16080002147e709df0801a00019,
0x7cd540704e039fe064205b1120f10b214d62e1a04c07e709767202804a1e7281b04c00690c0128e5,
0x4c176629c8049ca0b81b87819000ee3d9526158952d4c6198f64148669a24bd4504e650dcfc6ee1f,
0xf6653e41a0015253df306a590f43c42c1a002654483c42c852e07e069c215cd48011b0680067db3,
0x615897f9f313019038205b0e10680e0004e97d8597410995523e41b0001a45150625f3528a74f10b,
0x3845e54966355cb4a01a0016c385580690a1f12742cb4215232e22b1f9c20a01a002653a4f955152,
0x13554504127881a0001b03a590425d069b3065fe5509603800068aa3009512a986dc165610a52989,
0x669a20381a4b01d6093270cc0351365b0a7358e16b1581e2480380067da46cc194c1766118a7f9c8,
0x7181a0000c03945679a24c147520a72544a605575d9844354a0300003990365525416c4500e00148,
0x3e41b000e99641007a5d83cd12c8be06934871560b5b643519528ac78c920680097d0a42c3b0d822,
0x6893a4c14752181641766118a54814055ca0695406d6f079f72f807179b70ce28044058580500265,
0x4b81c458862f07f491bf65d33030000d857708e01fd247501c0012549cbd030006198f0312f6659e,
0x75122498a45dd668fce31b09279420000861fcbc070008ea3c58d56084e3031d5249e51b0788a22b,
0x8a556560263a21a081212f5196d9b80b45d0600a794b35dc3a1b07f6763f4880c001af4a4217541c,
0x994fd8180b0448e880b6560110000702e1602c00551fe7bd6f996703f67126a729cc9c13c0c4d21c,
0x60364a126444b01fc0b002653f6062680b0708e750b34980b001fe83d55091c25c9cb08df04a170,
0x5be659c1343f6069c49a01e729cc9c13e3a58d16218bc0a53365c0b0000b5bdef6b42b555b92c9cb,
0x99670096719ca73270110007d0910f7bc0a6ddb8464a52f48a028000440b6fdc28687d090267be1c,
0x2c003652f6659e689c44e930050155341f989c60300b6bc114d03a8700a558e80280005e3c97410,
0x5b147541a287e624bc0b964105be5d125ef6b4175502b6e60f1341845c05002659c0259c6729cc9c,
0x367d545890249d56e1f02c105fa5d024006214304d5b6ec059f54b61187625810d1525d8c164c0a,
0x690c03d81b0414256dbb9761f03816a1d4a030005b1476892f514096197a60499615525411402800,
0x60e759da779e004018085700f0140a0300d521a24bd4502405001865e98152099689854bd45548aa,
0x7f831091af0443a01c000416f975ef6b4170adb76e60f4d0330621c3ad585f23f024000040200d80,
0x1341843807000d94bd99679a27113a050155341f989c6026659c2063ae7101c9a9c8ad292734989c,
0x59d612114b61187624f60d1cb5d95b6ecc14a19301d6c51d5087e6202c105be5d7bdad05c2b6e60f,
0x26123561c643a2b048186e42f728090000100803601839d6769de78010060215c0155e5b58162d43,
0x591bb3a6590416f07a5d83cb22f96c51d502859a68a1f0892f514191b81d495275057833cae31436,
0x100803601839d6769de78010060215c0155e5b58162d4359c07619905e9766118a5498f3d95b,
0x5b58162d4301d866417a5d9846295263cf656d646ece99640918d2f6659e6893a4c0140541a72801,
0x40200d809d6769de78010060215c0155e
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 762 78 0x78000000000006d00000000002dfe00000000006ffc20020000830010000010400800802040040041445400144800100150004004044440000115055000c40384039003c003e00000000000000000000000000000000000000000000000000000000000000000000000000000012801004800000000100000100000000100000108000000044488000080000000000008000000000008c840c804081c401c000d041f00004000000000100000100820020804600510000002042005020044224002000100060024466420c004020300000000000000010c180000084900000000000000010c1800092012a06a6ebbaf400000000000000082080086026266c92a00000101800081040040043333301110965965965bbbbbbbb380400410402aaaaaa8880410400412aaaaaaa88888808961021825965d2416510ffe8ee1110101120a2cb24b24000b00000208b2c177777775575500000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000580500000001000000002039903a2b393303103319001383000000000000000301100300001300000039100001988113038000338380003100003802900002b300000193000039910001809180005bcefed5e2601d378fc307
      ((0, Nat.shiftLeft 1 126) :: (Nat.shiftLeft 1 124, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0x80004190a97a5f9b000975064617c9ac0058d596a229002288a42a648000059099e686459259591,
0x8d968416f0bd945cce73317e0800096a5c970009ae6c9b4005e57c39d1b5d56f659cf7a02108215,
0x4110e4e5578a4c78fc2a6de3e0b1a96bd3d231b3780220810a9b65c5a9ac8981204c451d5fe72c06,
0x7b26f4290d5e57c1b8e7461d2271443706e0017b5bd7339e6f002128400a9b8004250c52d7664948,
0xd19a6209c37db95915e44a700016a6b226048131d5cc72c1a250238601850e6b96e6e0bd946682d,
0x6d1e04ec2273c6e96a5c9ad439c10a9bd940bc33841cc0281a856182506e001795f0e75d56f7b10d,
0x9990744d192d0b40010a4797b4780052d76649484110e4e5578a4c78ca3f0a9b78f82c6bd3d231b3,
0x8c09544c005f952330df6c1d15d4b96218c668f60d16024c56809a074185045b88c1d42550700112,
0x155463f272000131d5cb9c4000a94d1b23f37d779980004c447291f0493b732180681e89d19001b8,
0x519558751944c006cdb502d3d41148536288ad77624df2e5363e4f655456826161be28002669c61d,
0x2310739d758a2669c89444d9a6209c6e4df3f15e5dd4688d07000348091362d857840c6d1e07d422,
0x681858a00055e2931d07711463f07e44d77649488fe3e0a907000cc35cf62dd13000df3f17e3f000,
0x8a1c44f54d6cde07d61d2989c6685d04c34492025508574907001461f9476e1d835db01355c630ce,
0x3ccb59d000412330ea73001925210e8fe299c80039ccc5fa280017941d0e93548929925dccc37d75,
0x1588087e744394d711461f8d5505982ad9a0b9b58258941c0055e299cd4853622710dd0187e0ea16,
0x5d6652d1c4374c91f8d53ccbb9d00096a5c992652d25e9810d41db76edf78102a5d6289c97732560,
0x175cf4916f9d0005187e4495b5a57a7220c5bc064361301dcb031b37d46c9d4005e56d6de049914d,
0x2e560548f98303a9d40043a4b5224a649395de74330df44d7524df30ee757114d4f4b9875e01dc22,
0x6919002755dd925223e4f5b36d1f5780459c49c669465542225023465190011324e751ddc4449d1,
0x7cc3b0d5c85bd0d4642a9c97737e7546400464df3f17751a1c7113d6cdb4780129c53b0889473218,
0x6b96331e7455e4c89a4a4e5195e56d6ddf7812640a83a5d6652d27237577534c98cc80080008a175,
0x21d355a0e62e4fa000cb3e97d1b8006f96570dc5585bc700205c06e4154050e4e47a6141d6a6a1ac,
0x9293d6cdb47d5e04ec45178d24d0a441c0053466471264513d6cdb45a86c4ed0d3496f65999291c8,
0x9dc00779f35ba760000800dcb9d40083c50161e147c34668b5621376c1529d0007d5e0179190024b,
0x6695c6803461602680002e5512f0e6765d821a7800092360959d275016740017d5b9934dd88545b0,
0x875074a65a97126992652d25e9810d4640b4f64a9364f946769de746e2784dd2a548936c0d76218c,
0x87623464276a65e5795d00e603a50d5f8544dd5163d88669d00541473a74000cc37d751b9703e9b7,
0x5f9375459c5d6749d9a0001075342a8915d3a62c5aa780021d41d070012996a5c49a64535b7994b4,
0x6599961c845cc874822e1b16d355f09915c994b49d0006817764a78969269914d994b488d5e574e9,
0x5055c89d98574ab650e95cd705a9d1744006a62e0240d1ce1399000992652d0b4001758117d5b993,
0x6cdb49e13b5dcd23a0a460e74326645b4b47450d5ecb05cd204a9ea624976be170a1a00006c3547a,
0x2bd1c4f5b36d06c4ecd2990845b5f02d15c16cd589d5e7440054140681796ddbb7dd4d471264513d,
0x450af471264f5b44ecd221e655dccc37c6e3e9703e8008915d3e22c5aa65001795cdb77dd0d53514,
0x7801374c239d00041d2996a5c499192d25e4f66047d0d2d46f4dd7d331775fa233e15d41c005342a,
0x738d273c121d8a45c1dd284cc1b8fa001775c59288d0d0bc54868b428446370a10024d9293d6cd19,
0x47a616818e66d6e64d9666587615a4744fa6de1d41caf9464f9d24b5a24a4f5b36d1f5780134ec22,
0x6fd6557dc63ea489253d6d24b4550f9364f944af4a526535e0178db6e18141c0095e624150996663,
0x2c3d84cdb6e0fb60981835431ed9b3f56e6599921dd1001b47813b178ed6e18168000705c3515bd,
0x1f94766d706c146761d96218c669b8134246a4ce05585749d8002489253992d0f9364f944af4a5a0,
0x84275042269d800659cf7204d5a0ce66d85519b89d00096a5c498b4979489819243577330df9dc6e,
0x9224992e78001e07d44b9dc00331751ba765c16a6b1ae9d16e3159b50d46851b8071b56260905015,
0x518db9ec006399b5b98077a7a0000b0f61336db83ed826060d50c7b66cfd5b996664879e40042515,
0x4a8ee5f562511989e400922497453992e4d43e4f944af4a6796cc1c8527b66e7a5b9930b9d100143,
0x699a72ae79001b3070558514236a792bd2454567679f05f44b82df000126761482ad925dcd52ed37,
0x64d9661d85691f002e79490af499d84dd485e45b2ad7d86df787ccf010102a2107c000545676797d,
0x3ee1452179071b36d59286df702d895de0916e1f04004840a835cc92ed754de045f5d80018e66d6e,
0x7dd485e5929d9779d0004ed4283604001705aa747c00096a5c2d25e9810d7c15051a7b499d836db8,
0x810da21d14521925de746cc1c838737dd791b8cc9d00002e139d00c9d000334fd2da76000871cd14,
0x374da2213b52a0677d839d0006cdb406c320b86c775ec3543027e6e9f0001b8cc1b8005155f4fe76,
0x9f8005962931cf52da7d0024b929399d1be43965585489d9925dc6e5e5736ddf74354d9f00b84c73,
0xe0da738737dc270bda9840149fc006ce770702a851423688742139838737dd791b9778fd595761c,
0x701616f9c75167e0027455e7d6f94557d3f6f27686d489f80b4713984e7f9d0004211c2bd1c00204,
0x7dc732740055c4986d1f4e43a841f70be7f0016e5a193659997c0de5187d638d661d859d1a49d000,
0x5a9a86b1ae541469edb83ee14071b36d40b626090527f92e4a4e60484e100309d0413486c8f0be19,
0x4806e2a1796dddd7b4306c9b585c6c028d58409f9fc005a97664a1c5215d8b0fb0011e9d0c532d9b,
0x61d859d9a42a4874514864a7f4190a5ed734806e5c5cf0904e6a4ff054a3739dd050ff0017c5dcf7,
0x35a80a08005655d88281000c73d4b6a000092e4a4e604368fb32cde5b9685d193659995187d638d6,
0x5c46ea0c007c16e3159b080ff0014557d3f6f161274ff55e1b52281a09768fa3f0a89d000cb3787d,
0x92d0e0902561e4a521cf6913964a834290d5de741b9745f1796ddde3de7c2a008775cb0449d00173,
0x2766327400705c3515656f8a80027e275be595613fccb37a825b96864d96665461f5638a5a86bd8e,
0x9ed3c835f0000ff4fdc22755f922829264b55e813fc006f965716828a64b27648924ff0025798a59,
0x5a1c87c0003159b08020000a83fdf0275c24fdbe715653fc00921399264b9324e4fdc27c16e3159b,
0x105a9a1400922499240092e4ca10005c16a7c0c566c209213c6d13d9d00095e6296663080200016e,
0x31c676bd639d0008a4c72e0f83d44d73dc9a0c764290d8746c9982a535798fd77354bb4017c7dc3a,
0x4fdbe939c4595c59d0cb3796e5a19666684926579293d6cdb44ee854394d6dde08742304dcb230c4,
0x107a15b77821d0885e211cf72534452831d81254d0a775a45e46e284a10006553534450afa1400,
0x659992864a92e4c569ac93dc9566512bc863e0a10013d6cdb426d3b348a42855a879c90a822780a1,
0x875e00482273dcc14c1a4d08f17a116e02360de90d1949bd0a435799c0fc118a1000cb3796e5a193,
0x2840095e6298ca15c16a6a1ac7c15a3159b41e4b50d5052d7692a1c4f5b36d15d4ee2c3494d6dca4,
0xff6f5bf9d1c170d656f95f286489253d6d24b9313b568ac6b24f3496a5665132cf85b99666487,
0x6a4fc6cd3d92274930157387500cca7788a5d11ca1800501503a6740018e691879300003c13738fc,
0x4ecd229285875e004c85178234a5d354256002512be524a6549565695400569ac879590a9b78742c,
0x6a1af04424095cf74e831950a985d8774006f5bf4fdc170d6557e8641e5593e4d9264a4f5b36d09b,
0x2d0642a135ed73a0c738306e73d67091af4a9647740047a61761d8001b37801b0b9dd7b03085c28,
0x55e81774007767a745747740095e6296663969d85d25593e4d92939810da2a48745148648887767f,
0x18e9e9856042e3be1d2527195800958a85184b5167e4fdbc7098e9316157c7d61d85a08d69d9dd,
0xa18002691f4f67f7dd7999a1d7827108e85000410e9a99fc009213d6cdb44ee565013c8c0d361656,
0x436864113d6cc9ba157ca1c2a1b2668fd77355002ee560021d7827108e8700148535b7649795dc6e,
0x27cd535c7e27c00536864f5e042822a0dcfa140055e2931e82710b8230f53e092135cfa0e5695d0a,
0x6493996a8571146a087d63a4c58daf61d85091cfa0d0a434b45dc6e5e45b6de1f9f01502dd605210,
0x6ce1902c0c84dc0000cb3796e64d96665dd6fa4e595c3715616f1c09590e9364995e625224a96663,
0x4e6044a465184db6e183701965b99b52e7b7a6140c9b56260907834895d600185360901ee140704f,
0x62434826560002a759d6002497464d9564f7740095e6296663761769559293d48935148fe4a2bd5d,
0x135e03600b020032461372c05700003159b701466e1c0001965b8c566d4652e7b6e21460c1c6d5e9,
0x57ddd95e6296663761769559293d4893514928af4e6044a461759b78b4276be567016e5d1cf77822,
0x97a603750d7598e614d89d887491542cdab6218c33d9e581c000140518d86e185758006f93f6f1c2,
0x70165585bc4fe4e439c59364995e6252020966636496e64d966665a9717673d1e0904d6bcb498563,
0x1929c9480aa3e9f000479f72d179959775f9928314857a328c80044cdf1fa56001bf7113f71000,
0x95e620825947a635b9936665a2d17773e3295824135a90e9796ddd64102a93148888490500685a32,
0x862090781587e2b0018e66e7a615805b9936642e6cdeb73e4c02d81091a90561336c0c0f5d3a2000,
0x74c0c8ac00501469edd68acdb1358160db26d1b67addf6240c0d43b52830855cb730286bc3806c67,
0x780db02c3d84dd303288001488ad8e66e886dd855b98064c676a5cf7ae4c08981055e036c0b0f613,
0x87c3480a89429164c0ad8ac005dd755e4cca24006399ba21855b98064d9973deb93022091a960415,
0x519d636db81358160db26d1b6615cf7ade377d890c00c5b8350edcc8566f72c1b0a1af824600541d,
0x72cce77de3134300a1af9bdcc1801b824150761f0d06780a89429164c0ad4c0008ca484e67f8ae88,
0x4fdbe595618a5c531cdd9f1768ad965b8c566c209213c6c9b46d9469fdeb031b80d43b8558260d89,
0x25798a594711e98e5a5dcb4959797dc3a87c803d8d72ee320023f8f82a8ac009213c4e60d77c00,
0x6f1c286d61521bea055f31cdd8ad768ca484e63e66d6e6599973e88091a90e930001469ecdb77e3e,
0x5942a5354e716441367b001c05193c36dc00018e66e7a6056e64c2e36de012dc0001c1711c055d30,
0x4f5b36d13b701bf9ed9b9e96e64c2e73de0089c00014f4f140314db3a0d35b9964fc8573d856f9e0,
0x3b20f1428b0019b5b9939ee4c0568a0024d3ea4f956880015a879ce00c75778ca5d08a4727b00248,
0x4358f6228b0010a475062c11d001795d57c39e8b00196665cfa2dce9ec753988a219089ec001e005,
0x650ec83e6f1610a4351f2d1792c5033e57e1e0004710852d1d2d1795f28b39d367b16f545670d19a,
0x2088a398ec0000b4f64aa215a6b21e5642a6de1d0b1a9a29405427b5b8c5a2c8a398757387801415,
0x4cfc669ce0cc75730e60e9fe1793414ca089e1a05c530024aa215a8782a6dde0874443f19342e8b,
0x9ec0009d796be2863e7064d889ec0088e240a9030010a419272c0e60015a8782a6dde08742c6a422,
0x85e706250a4197b5be6f65137480e72ad5159d9814c00450e62d17c4dcb0545674367b6dc651b20b,
0x2c24c6150d9e453000c566d503b13b348a414cfa4a57652d9240e7b535b7780276bc221788f73db8,
0x6d0535b9936599973c227802a534320ba1e7b15a3ea884524a2bce62193b4a4b45f0f01953752db8,
0x9e4780011421087780c40a8782e078001705a9f03b000995763789b195341e0002849f969701e1b3,
0x4f4f822886420780024b9293d6cdb426d3b348a41e14d7802217884215cf4d2835550a43524930b4,
0xbe1a060a04d12023cab844e5244530016e5a193659993b0de1e15a6b21e725590a9b708a1d780c1,
0x6a1ac649035695d92e2c9294d54db74f5b36d21d780124ec22730d273c1a292704297b5be6f650e7,
0x971309ac8600105760a11e000705c32a1bd6fd656f9c657c534166b9725b1e0c532d9b52d705d96a,
0x5dd791b8e5000cb081704fdbc6fdc2585459f95f21957a061b374c75222b5d9058c8a1280001e0fb,
0x6a4e542a8373c22059e002ce793149358928d5877e43a4211d3e800054490bdce052108593939c00,
0x6bd0a419ec0544939d7ba0d730a1ce02c066cd2073e0c0705513967850dc9154262a17760006dc27,
0x2d9f05dd7c2d06e3ad202ec553cdf00010a4197b5cc4e4805537144629a7915677c00009ce50d1a9,
0x2d06e481739e4f33d87e7c00007214509f073e834290d5dcb4156793cd42000246a5af124284d217,
0xa8655398e93187615d87b5426cc0b021f042a8373c246a415125ce72c140321684d393e8005dd7c,
0x2188600157a061b374c75222b3ea5c50a828c9763e8004166b508003fd683b1059acde5d25b778fa,
0x4e63293149358d320d4b7a083000150bdce0500684232001675912a7c000428e65cd6b1b9d800170,
0x149539b735a2d09ce55e5a96bc768ac6e7c1c95760c20c83000a127de80026b8ea5c6156892e4a,
0x4826f5de2509da96be6520c001b9732ae793f92a1f8623566f0022b8955d894005e6321ba0c7c265,
0x11421c5220d925dce56dc6e7b54e5cd8e9310d614ab9e4fe5807e698ee530830008363a4c61d85,
0x1a103f8005f0b420d4864977395b71b9ed5397363a4c435852ae794912a21c663f8ee5814c69883,
0xa0d73971de73c6e5a24b088246a5af929f04e60c3fa4c539e002c0884c0c01dcb994000541073814,
0x644885276206790019c55a0a6e58a9c000090168d63a2495d35a809bc007a16e1e17b64d999ad74,
0x5cd8726db36d5461b80b84c0c9bdcf5bcc69e59c51e0a6e58a9ec00579f08ea388d04323492841cb,
0x1b971a216f64d9973d879be8a000c680df4671476e5f661984021e18000c121cba20006519a93283,
0x62db59e68b0028a5cd997c56f3f9a97d00d84c0e1ce8b781f61328a0000872c051222d3bd53a2c00,
0x54d6235cd97c1af0b23d619967856fa2df15ccc6612002958b6cdb502c0c9e6790000d038733bca5,
0x815470d1b980d86a2c0059d607c1af4a8cf589868f42a0b1b7a2800539b70d1ec52e8a59d6049d2a,
0x86d459fa654250c9b5749716892e4a4e60436a7ba2d469e6650018e6858762d935cd9f5bc6ea299c,
0x50a6c28665002655211439a65001c12a05341d0c9b65c92e4a4f5b31ac4587679001c34fdbc6fdc2,
0x639a161d9a5cc52832258c9a909e7b0025a96d7a50a5e2851b97e6c0010a41a794fdc257e6596a5b,
0x6bc279ec005dce56dc6e539736868d00192521148ad5d9ed4e525b78e0275e5a961d9a83232a3000,
0x20e7b001094317ca3592521142c12a18a7b53946525b7a30eb09daf7c27b001a19ed731486e895f0,
0xa3800704a814d074f5b34306b1161da30004fd396f1bf70a045167e57cda9ede85b87864d9666574,
0x97c780016892e4aa313f4e67b6f1bf70a045167e57cdaa39e85b87864d966657420c780010946d7c,
0xa393f4e5bf70a8d811459f9461f55f648da639a13594862e764519f21c780026c1e25c5089f97a8e,
0x67dd308e7b0013f521bf64a7e994005e5736dda15388300259994782d25a96e4b50a4a7a28c4250c,
0x155524e93a4008715d8b265704a86f53d535b364a1d7801308a7b555493a68f0018e655d762c92,
0x64d9a1496f894c609c346bdec7c14c69e91001c170ca84f5b357d03574e96546b875e004c229ee90,
0xa0c61429923967b001bd71d4571c0064a904fd39521bc6fdc2811145155f2c0da4dd4f6399568587,
0xd1ec0c21a85c170a05c6a2274a95d5ace317000639956858b6046b6dd9f34e1d78013088239edd3,
0x38c0086a1705c286a2275ad5d38ce300052a0d7389dcc1b85457938671f655854000a526d9a801d0,
0x7288239412429065bcb03845c1519480434611ec38d2a17df68f15c1500038c30731713247756df6,
0x8023a6085c001454f5bf6cdb44fd3b718d22927b539554f1b7875e04a5233a0f004c221848465992,
0x14e5193e53db36d1e0445230713c13092398b08520e3b9f635a80521371287c5757d804c9a2852,
0x1443480c5f000cf144a3851dc5105f0005c639956858061d93669735be8b1b9f4521f06a1147605c,
0x578cf0c22a28dfc7718720800639956858762d936697367d6f1b8c65adac6b8147405f1f15b85205,
0x21b89949358921d911210001e2489253e6cdb492de00701b4f28f0884c851cc0c5f61287c511ec,
0x86d601f9577d8784f85f001715adac211571e2489253e53d398124b781230884c2c1cf3b96f20882,
0x4564855cac5ea8186cf55212f2c1005adac8987617c005d05f539466dc821b9735b5996a56f09cc9,
0x3184a5119c57a3a60a003bc8728c006b2261d8840018e655a162d9f21cef605896c8820005f42678,
0x701b4f214838e1a0d731b8a35bd9673c879bcef608a3001947ec270bda9840150ddce384005cc52,
0x7801c4f04c838d37d98257a3838400426784564855d682b1398128186cdaa08f55212f2093e6cdb4,
0x655a16018762d935cd9f5bcc67d167580cf14586852455102a6ddab09daf590e10013e539496cdb4,
0x24892539810da170e11b973665a15bd3e538c95807e7d85c0005c92c5c00157a061ba09483858e,
0x668d30d14b7b1230020c67156511f68500b071b539e7039c00685f1539b70e9a909ce300108474e1,
0xd1a96bdec054490a1ce85c140c1d04e000539496dc276a43a48e389bd5e73d6f318e739c0061d8b,
0x86cdda09488ace14e60438e835cc6e39d8e61d8b64d9a67d6f4e1b78142a59d60914cf6185c00027,
0x974e10025d971684e1b78142a59d60914cf6185f0026241a6317ca35d05c964784326d971575a281,
0x6a41c06d3c838d3294394d1ce1259a0dc98840e30018e655a161d8b6697367c5f17c0096a5c4425e,
0x31cf5520922122b17d102b56b5e9001700028d7438d8e6545f61d935bc5f0014e5253e6ddb36d027,
0x926589697a92cac55cada05003d56b2105c0025f172579224996139810da3856892cac55e8186e82,
0x6ec1c0c93c839827e8ef21c5f0018e209804bd745f1e64012e0e9a92ec9735c5f0005c4291695e48,
0x2b1398105f17c0028cbb3ccf61f8e7000d73547e28c004551119497000f52485f5393e6cdb44bdfb,
0x3353800257a38f600157a061b376825222b395776dc6e25ce717e5798a594266b98cb496c5f00248,
0x3598b67e7621d550017920db71954e6399562c6b6cdb502d8934cf6922496013992de684d291ccb6,
0x1700095e6298c781e0004e06e5de658ad145761c5ad5595e6298cb4554009264b48a3e1f58e655a1,
0x2a1459f93f6f1c25855f1705f9e1745f078922494e64b810da4e1551b9779962b5761c5ad255c691,
0x7b02985c3040c1a06211068009e24b5d0549625a17e5f3868d20d921ba905c454001254597c17c00,
0x7b14c15000922494f5b36d13b348a41515a8782a6dde08742204cfc669ce728330d16808dd045574,
0x1526d970c1115b33e13d229084741a0017c395793d99240c6e3a56b638b461d936695e5bc3469cc6,
0x9e65c569ac5a854000cb171bd6fd3f705c35955f06a5798a594250c1e2635d15a6b21e5642a6de1d,
0x5761c5aa5a9705f9b65f17054001c3150f697c5c5a9ac56a4ba324a1500096a5c2d1429785c0026d,
0x318270d1af7b164531a73040096a5c2d25d978830025798a59426635d8544fe656fdc25167e57e2b,
0x6cdb43358e2fd4e4f1293be2d2349504dcb2fc002d0b04a9371894f28d8e655a161d93668525be25,
0x1499f8948709da9336322d9eb34d81118005393e6ce2d11846000c15accc5bd69659997788760070,
0x64a2b1195d87046000c566d3e4f1b42fc005d1382fd254356b330df5a446639956848262d8061d9a,
0x62d811ad9f34de08746108c1374cc50014f5253c3a0c1001c34fd39995bc6fdc281114585459f8da,
0x62d9f21ccd2d8d3605896c8cd0026211a63118005955f709c74fd92704a87193d6cdb44ecc163995,
0x455765f0c570d3f4e6656fe045167e36a2b5761c5651411a5896a5c3363e48a5d118006399568482,
0x899459f8c7520da8ad771896d44cdf1dc460006244e5637d1224c620017939db744862198d518800,
0x5f57e440cc39ce8001314b4b04087e1f0ee3a0001196a92dac6b95a70d3f4e5576f1bf70a04a061b,
0x5ad693309100116441272c0e90016a92cac55e8186e26211480d9b38ac4507176656144be3e3a17a,
0x368e845576995928ad5d87159450cd4f94f539496cdb46dd298b4134f0276a5af234d3245cb3a56d,
0x6854922492fc46244e8569ac5a9155d8c5068009e24b5d8c53a00070d3f4e5bc6fdc2811615167e,
0x98a5998c5311800922492fd3d6cd6e64c465690792d749e94f539297805e11800878fc0aa1d11800,
0x7767a4453e53d4e680780025798a5998ca05b993659993e878218540016557dc271d3f704a811a57,
0x4d049165a987c2738c0043de84c170314005d1769e9dea093e53d4e0d5a03d4e344491001d192d74,
0x31d488ac91315683b0ac3d49238d3e6cdb40701b26d3c83934262100ddce0e4383bc1a0018e93187,
0x4995a1500065cc34f0460001a119c34fdbc6fdc2585459f854922492fd395b993810da1e157a061b,
0x4703a7c967570ea5dd5e40c78002484f5b36d13b348a4118bd29534179e4780426a42a534655b21e,
0x228004a5264654d22800569ac879590a9b7875780b1a94151e0556c98579171ce96a601d4b43288a,
0x22a4a4724d535b793d79944af4a492320ce2a91f2c5374a97e308df228004f5b44ecd2229502f597,
0x92dae9296a4f5b36d0c84ec92348a424534540bd65c8a000aa1699789e74574910025a170b49810d,
0x98a5998c78229786dde25346545098445292bc8a0016c92e4a4f6646d0d24ec980010547a612296c,
0x3a00037dd951ce30017f2ed37328005e1766de65195144a4af2f4005955f709c74fdc12a1c615257,
0x994b55457742dd928d392ee04368b500126995485de1b28ce35fd7916cca4dde287cda2d40447e04,
0x62147199ab3a0005fd184805b2f40096a5c509461f597320aa5c0bd47a61170b49810d3a0af45124,
0x190dc190005bcb03192a190ee000b4440b4000e842a2f5bd7b319201f18c33cea0017c5dd20390df,
0x6f1c281161074da84073166194d0ba3514e65da3224e8995924502d7b0ee1912a545676886400066,
0x3e8bd1910a8bd6f5ecc64807c630cf190002a89e65cd4538fa001be595616f1c505c1d840ee0013f,
0x7b5f80284c0ba1737dd0624187c234060005c994665e20780d84c0e3b9454fdc28507f075428425b,
0x7e1971318b37db17c0fc001b36d40b28a103f000078fa2a8a71661465cc38414e52c0b035b36d1ef,
0x3f14e1adb565d9d62d6f6c4cc319f06299c8294706000350ba10ced3f03206c2e841ec02c0d52def,
0x2c0d6d14e54def7e26e3c84c6256337e34578fc001454fdbc70a045847f368186519a149145221b,
0xb9b50c46d730c32891d002056702e6d54762a0a4640028ccc57141621a541c003e8aa29cee65cc3,
0x465605715e365864754a369251b58b7863458c2890e152e80c6ccd41ac180019730d4b494007b5e9,
0x7157728d07505b03f00042a6d96e2f061be43965586726f14d7147f3f1946682441d7173d6f31984,
0x668fc6f9454fdc28107f3694214a5b452655dccc37d6f65947198256c1d46191d00165585bc4fe72,
0x1910c0617f46d73651e23e8a70361006000060f6475974954e7b4d45d549331925dc18000aa12194,
0x6505b19120190005c97346cfa000aa16d0d5cde2034ee4fdc207610278d434c6b6d46a1900032096,
0x531448be11610238019f52d4c000ee8413f7081d4e000350d31adb51a927001725b99946c005fcfa,
0x428f60001e2a85a50a5b49c9e4e00b035b36d1e21ac0a091ef530f6459550004c37cdc5c5cf5bdd5,
0x1c5593f7081b8400b6d1ef0294c530006f965585bc9c9c541c1b5c6107300b6d0309b956000f6,
0x2c6a09428840ef854475861e6f8194fc81850810014c631b51a94c0010e450e639800368ed2e98c,
0x5bc7e131c93dc478400b6cdef1ac810026d96e2f399485354a648da2e94c1954e1adb36d59f6c5ad,
0x2c0d6c5ad7bc7f4744c509f837e5b7c0f700127264815f0fc6f9454fdc2810da1491499577330df,
0x630f76d46a3dc005290e4fe04474003ddbe558fc8be6d96cf7001454fdbc70a045848e06d8c8414b,
0x11dcc5c418001454fdbc3696114914994f71954e1adb36c40b0a213031cb864081cde65300035099,
0x46d0c555946682461cf6204487391d531be43965584fc6f14d716729b4f796d4e1adb58bdad0c107,
0x515505394b3b4810018b121cb021b31acd41e5bc709611fdbe6b5455414b3b481000185a1747b464,
0x651997885a0350c3b96e4fdc23207f3dc0064d96665de09572430814952761c796f1c25847f6f9ad,
0xf697c810016c92da96ba1f9296a4e418418b45f16b460f75c8fa3d8cc5d5695bded2051d06000,
0x9ca4a5d8c81f4d450107374da58daf528967b5da09907000412e9af3c96341c007093f6f9c5594fa,
0x2c15159c5b68818000c83518c2e87b4a6142401c6cc0b84c7303219460006f90e93965585bc5364d,
0x978815c91b651e23e9075153f57dbc586552d64f9364a4e604369185da65450e6894af5f05a4dd20,
0x2057246e522bd9493d3722a4d2c1679290d4f5b382c6c41c007113f5350e2d4002a01896a5c2d142,
0x6fa1e57c98000186fcb5705c35356543914951c641d6c2621f8b9e2148180025a970b4399425f05c,
0x65c9e5d1277b4090017246d94664c865c1e1fcaa851422f5a396cea2d118000d43c8ba41c005955a,
0x84047420005a1747b538669876c428864730e1e672c08530002a93849c9e4e000651e2074aa02610,
0x90525cd084e60484c0c5319d321975bc7f2a98b1219a330c65ad772d22f46560578cf8e1861a5ca,
0xa05bc6fe1b585455222b3757641c65539084447d32280359080016c6a5ae87d18430f61adb302c09,
0x2925855e908d50000dd41d070025a970b450a5e2057246de23207f87e73535c43747d41d180013f,
0x5c57773e2f5bd845419a4642e5815e7b4cf4958662de18d0288540e251e686035511d5558003b8aa,
0x651e23b80d66c0041d4d411394f5b36d0320713b55994788ee03556001720910c3d9ef5cc4c958dc,
0x78aa2f50c68ce85c99942a2f788ea5bc4131917411842f9ea8614a2f400535044e53d6cc6b43172,
0x65c8966cdd2f59466972430f66746b62db35cd6f6c4fc31a2f61119580cf619e17a40c0a21522400,
0x4958b122392f40d84c0e72c357b96f3317757a052f8007983572c236596f33177579f82f4005594e,
0x4ecbe078ee0340a78a155c82525196430f67be185bd73540c61288900194669720b90c3d9ef7b573,
0x3b86402db45553b9b80a7106a854ef25017000c81fc9650a5b2d0897114d2319b411394f5b36d032,
0x2f400120648540a0a2136c43852cef120000949467cef52c640001d05c5a2a94249e5b2d8b445d39,
0xa2150ac25031e105c005348c66d04351394f5b49f4792d9ef4ec9650a4396cb4120bd72c0d03a13,
0x55d086fa72586296f17631d185b1a987c895a17446ded430f605d946697361cbd41c655386b6cdb1,
0xdd41c411adb3798700ac0095e629666305c1700001642679a1916f4a89f8180002a0609870cfa,
0x264be001111fd4087daa9cd80798bd001075386b6cc0b84c7165d740ac2b0024b9364e485112b889
]

private def ch_2_1 : List Nat := [
0x5f1774b8f419848001749f4b67b4962f56c5a1ae87cbe7381112187669d007411000470dd388419a,
0x5dce43d0f92e4ea001732007a428d75dce8000be429f85bd5e330be0017c5de663910d5bcbe00106,
0x6a9403a8005b0aca121f93a5090e53180483a0ea428f957971815cf5bcea000f9330df2e4f90017c,
0x2c7184cfc00165585bc4fe722262931c2b5353d6cdb49506b4ecd4044c81189662caa6682e3a911,
0x3518c2386a52db26a98123800320963f0d441cba4212955e81460005b24b6b959420005386b6cd97,
0x1954e1adb35200b1c23f84de65300e23800238655386b25db36a87d02c7062cd69da137987323800,
0x52d1d63121001578a61b6f93f3a8003a9be4fd5f6f1bf81145369185d1ed2396c92d0887d5741e1b,
0x5bc480013f515bf54000420ea44529501bc5853800107420ea485ed5d0c8259114a5406f16149400,
0x541be43965585bc8a54031cf5259111216ca11ae87e503a2531805d3e5ff5dd6b42a2f5c58473cc6,
0xe8416561f6f8096f13f0240053550438ee9ce1f238000908e6554e53cd4525924954d4f5b49513c,
0x48651e21080d2380992e4d4464e4fdbc81161369293000900157026296f93fa0409001073754e,
0x77d4316000654585d1ed1a9b26d581071ad8507b16000321971ec58850580006525d291f4ba35848,
0x409966943000731d21965c0c6cc1b840102659a484004f1216d1b679c0c1cc743f619240e800058,
0x5ad0a419737c1f866c005550a4357c1b0f4558005cd6f33155001775ace6398005d1ed1a9b506e10,
0x6b589605b2484002403e84d217894365d9d6084090a2a66d55559b3428059d57c798e45d52100177,
0x1f4c8a00d625c004853f6f889484006f1616f95f810da120d441d8c2e95d4a46164a1b160e865521,
0xa04085543001742f43e8409e2659a50c005386b6546b001c44849855c978a5be4fe814840041c97,
0x2f4280fa1584c94100ef4f19550c6a29d9a84899264003228066c0050d972a98b669aa0b83e7b613,
0x7b42e64d565dd0a419732f809000aa62d9a0b9ed0a21529d116a9402f4000f84084ca7001742d9ed,
0x4f5506cdb4439be4ec98586296f23f31c6b3519b264462f59553d404443e29e13854746082878a43,
0x788c81ca132387465cc35394f35107525383a9256bd636f93f57e04368e823800025a96bd6c4854d,
0x5246b6cd6c6a62b6540b87d1884d4c030480024b1225a9718c17c5897e5d385225f0480017246d94,
0x400b925c00651e23b8721600041c2b539950ac006f1bf585be57d50810da12157a061b41c9752061,
0x6541165d9d2a98b66a430b8972656b459105cd6f57a0529c003e5555fd16400ad264005f177390f4,
0x658995ad16441735bd5e814990004625c391d18279a430d5cb095962656b459105cd6f57a052b400,
0x3b99a0b9ed2b568044640e49972d7c5dc25658f45546c4cc11000ef1903872c6400039609cb90c25,
0x44009765e094005b2842b1a96ba1f93a500ad4d4f48c6cdb49506b4ee531606029d494f2220de13,
0x7b5270ac001213f6f965584899c9578a4c70465a9705f97ce15f17709522448663d07d1adb37113d,
0x2623f56629871be574110008e026580ac480453f321be2267d024003514e1adb36540b3f2135d071,
0x812256f0da58452651e2078593020e4a4731d0613f4d3242178640c6d0464f17446d957b46a02400,
0xac001842b3402b001740b99a118aa0e4001a86385c2b000fa4e4095d9925201192d144393f57d50,
0x84c3c1200064a243055d9002b5c9e2990061cde183c4f0ac001ad950e5ed0adaa4a58b3004679980,
0xf9a984c7460a39574973a65a5b658419f856d5e570d7160005c91b949e21504693e640187435111,
0x5565817e5a0e4003a65a5b658429067e1565bcb056d5c590c68f535628630013a53d3c5012938096,
0x5de5f3d025199120f000118c816195674392a98b651ed6a8612583c0f9a96be130a07485c635dd56,
0x5cdf856d5c35d5e8e6271e45f0017c5dcf4559961986c21d0d4d4c45ccb9330580025a970e917d7c,
0x89d801e63918400399716a02885d8a4d5648156f5a5c8184007860f13c4f001e279980160e942906,
0x184f1ccc41857c5dc58664f41986c435355bcbc32409000e9429065b4b03c646184cc3e56f575de,
0x2a1bf5353d6cdb459498950324edbe71a4b935143495f2921e0ad761206b350395d1ed0f25817e64,
0x4522536852665e21ce1905d9733a3e2411105c005d16e7b4cd52c17001786dc2a05e4892409705c3,
0x705c32a0535355f40c815762c5a85c3842b00248925816d1b692d3d03182705c43e9394fe6557e04,
0x970b4508252057014d3054025001b705e5798a5998c2b3e9504fcfb6f1bf21a5a970812d02505c00,
0x430f68755d4f5b36d0128d9fe4ec04018d284e101cc2f6519a3117361c0f3e6285c56f7200f0025a,
0x66100bd9a825a40b54b7b1e50ca2d04e7503c0095e6296663094fb5aa4b6b1ae704a814c2b8724a,
0x605b44f417001c13e93f9955757e818ac120001703e48605b26d1b66240b4f40c704fa4fe654e60d,
0x20ce1094005c16e73c17001be068de6e0db5d99203c12541c3569ac5a81795e62966630940f00248,
0xac005d82064a725202a6dd040b1a94f5396cde008817430810956a5a226115b87f98766a3208000,
0xac2b000254448127c2d0002b431f95b9960542372c2b000a526d9a0d02f054337b26e72c6a250ef,
0x5dd00354bb044000ace50f000a0d7b5cdcf8306e0904e6bd5c590d98c5860e40064a720a82c6a5e0,
0x5346b6cd044f43c001e85b9966666b45e8596d3d4e67f6cdb42d13b0e50a4357c0f1b70aa661b011,
0x1213d4e67f6cdb4781f126c456693b08a83876210d02b06c2f7b1cc9b8300440045e4a93a8412000,
0xc15c5826e8f0cf10d8634d9f52c200022955cc72302032cde5d0b83d4f82482d5a011430f60f1b7,
0x6666ba165c92a4b04400430810964b9293d4e5b36d1e026ca51159366a1d8856f0d01b131ec741f6,
0x45e4a4115392e4c55c49054397380605216018000450e5214d6dd925d8cb37a865d10a418207a16e,
0x481a7155416e4d9618060000b84c0c01dcb0e40057164365866ae3d51c2a8f02b001579fc3908000,
0xb1af58c200010a5ed73a0c6e73c220904e6a5af58cc7374064e43b0810e5202b830396cde026d4e,
0x7a02d9ad6896cb40197c5dd201b8a32ad41571a60180008176395e841a6b9b25c5a0060e4009ca7c,
0x6d6726383061d9a7401d87c15051ce0b4002816e64d9666574778396dc2a1954e9c98e9317661d85,
0x854286bdcd0900875df411d5c581ce365861463d5210e8a438376181053b7f439001b77b42a1ad4e,
0x539b36d5a16380ba0d8762d8964d9a67cd35bc347b030740190e64a1224b2da2931c430013984c0c,
0x6cdb502c6a0c1d00cc190e4190024a4104892d4854e2955d8e31e2162cb6115b534c6a138000a86b,
0xe5b36d41902c6a0c0eea21d057160578333663a619238f5490640006c45742210c1b20be6e0e400,
0x10e4746736833001936696f0d1ec139390650e474da19daf0a21508de002c0c84c190022955e82,
0x11cd3739490162115400090168d451000300a4286bc247303355c4f248479062252429000d69f44f,
0x145f19cda8dd3b01dfd01c006a5af01d637f4dd4ec8b3bc5f000f53f4881600055c4f24851730a2,
0x649b61db36d58e02d4601d0412153064004e613032150a5ec1b4311550e54c5824851730a211dce,
0x1947c5a10d1ec139390a50e0cda96bd4854c153f96373a213d476154008a67f3742900173a0c6e,
0x6bcef0a03f8545f0015713e21114766cdce02c0584c580018e67d8b1380041048139537b19f1b448,
0xe5b36d54902d2301c070010e0cdaf54d6317e4362c5f0009b61db36d40b01c61001ec7854b52833,
0x58c06000cb5d1680b4203950610c555ce83065961b96f12139139461859a0d1ec52e885785f55c58,
0x6b819000c53fc070000903d65585bc4fc06379769c8206dc2a018000190c3d881094075d96a6a27c,
0x38ca35e4ab5055c789985d5ed0b64a4124d52a29368e70b4004e429474da39c416bd630b4005a96c,
0x3dc250025a094b4980a3435415702d689705fcc81f4f441c6658daf4ac96094009c8206dc2a08000,
0x5bc2d968b428d47571a209400a116c065a9928c84e47d0cd078a42d001b7096845b0196a64a87d39,
0x98e5a2d0a351da2589674a8390001299526450af0cc00595616f13f938205dc25a25790d0cc37dec,
0x3f9a91200044893198d7589a255137308ed6e982605b610c0028d4768958589674a8410025798a59,
0x5a658434487c95835d5b7385512c3d79043000ed155ba9086c6cc0502e1315400609816d85500042,
0x4000419109625a120005e6895dccc37e027b16f0e648925394764d93e512bd264a54886c4110e5a,
0x4297b5bcb00416d6a496109021f90112c3d79010000cc3196b6b1ae050108400b0f9b34081c1f214,
0x10c0010c3d9681095e590f80092249121399364f944af499295201086c10001284597b0f40096a58,
0x6b10a41a200516f57a103199c02db35101c85014000cc44d6f5a5f27395b1200095d1e9657718a5a,
0xcd1b5c994664340f95786e810bc276a4c73741510e484e43a0503d5dc62050009696d960485dd6b,
0x10d12198df354f32ec55000e7958430015786e8131c620f8000240f03c000500f01d150500002515,
0x6f17257c146dd77811e2368c00fa4d93e51160664492a28d472c0bb59da21600037cd532858000c7,
0x11b5c9941185417c540002a53498499142bc61001b76e834609857845f000a8514073e93f0cd39,
0x47da31a003001f380803021857840c015cb00c0092249161bf4fdc170d3d6d15f184547a1c05c058,
0x6dd1b5c994875791e08a0d1ba7d53d9291c9364f944af00e895d5033315d579a2545365f8b2548e2,
0x2ecb186cda42c048100400126329373695159d4a661ed5d453000df0e4390015f708fa704a814c61,
0xdc33e9504fc336f1bf050c55dca35c994788040f9573768100c000e57f2ac5b87c532bd1449148,
0x49977520cc86d693f810001a987c42168594d03900257964040003d9845895e6298e592d05c9810d,
0x70c614f5b457c547a1c05c003000fa5413f0cd396f1bf57c14316045c994664da788c00e43a5b410,
0x6d96a6b80c8983a015eb9d41400098569ac0a9b75a82c6a56c068de0400043d1500e5a01248041c1,
0x155100e4005e96b3ad002ecb7330330011b5c9947881e83874119976d13e06800069b836cf2605b4,
0x5dd164416f2c03a200cf915867e99f0c9b34f80d0022f31984511ea754285a247119b26243a00043,
0x65a96b9073d4276dc9287c2a0692f14994665e20741e1640d8420e851341d00e1cc9e34e190cc39,
0x5659286d77330df5bc41038009224992cac041c33e9504fd3955dbc6fc128121ba04da520c70516c,
0x70ca86fc102289192e4a4f5b36d1f54ed4d34914290af4d010000fa5413f6f1bf1fc7d87d0709d79,
0x5d56f929f3809ec435392a91d6218c3687b2ea144d01c141b36d4577840c02030865cd0a003001c1,
0x46d726a5ae6519932096040fa5413f039bc6fc7f2d07d87d7a5acd441c270d1793915d5650864a3b,
0x2000004026359099e689a66a6441800d6570d3f585bc00c0003c0303657989094790598ca15b019,
0x9287f1361f0b0345e6725de89330df809ec5bd0d0213d6cc6c782777d61d2147604dca020007102d,
0x4694d1bc5d859e002c0d0010e934b592a1d4f5b304de07d4a617485491d25500d0016c066846a4c8,
0xa82c6a5af439048762358d39578c77c8758c80d000cc37d758080d8a4c744cf92e560159f29fd04,
0x9fca331e333e47a03800035b77882a2d54d9ca294117731e7f8ccf916c0d000345e40d5dd929c948,
0x94080000d0397903d7728d41571a20340064a725202a412774f40f001b77882a53672439045de29,
0x2ad9e6997d0340071006425053149d01800025094790546d72651999864e0225a170b49810d035c4,
0x37d6024d88271b363d3d5064a8c64d55c0f001b77dd4d2d6730380003dd65de4c638a3959855055c,
0x6599905e5a1702209016135a96bcb498163434c70340e5e40f5dd929c9480a9047813d0100044ccc,
0x6359099e689a66a6441800dbe595c3715616f2570126298c08018114251e414a07a2612864e5b993,
0x1402e9aa91096101af85428034006dde0a1c5f0d05e785826aa3050008001c07a1700180000402,
0x84c2302a1503c005de895e4f97b27f7900d7861308c0a8540e00182036302b85e10244342152400d,
0x259a9898155b56b1200e001aa8c140040009fde403d82035ec0b9a353d404f2448c0d02480d001e1,
0x65199118080a94d0ca72039e184c0f615e4040722ba44020001d1827880e0f65a960102b84091271,
0x6e0db6041100008a10ac93a504b14d7821d174449c65125132115ba6058b3bc080010f4540646d72,
0x2481200008024112fcb85d0120f1e087687174449c5322504e2953c3bc080016e9e99653a8704800,
0x6a4142940a2487d4440a001326549a6693c124f0050003f4d8250a485532028698400a002823d511,
0x539e01745e9451194284028000f1b77805d02a8493a5094e5452221110454c80a000125d9929c82c,
0x24e9412c9454d175e005000044062fd0f2e2844b250536517805d01800024112fcb85d00a01a7a,
0x2b90f04017615820c9e1018000528443c170a94d0ca72039e184c0f615e491072038007805f12c17,
0x6c0a01915a10ac9392c5354878221174449c532250456e98162cef018000191b5c99466446038ac,
0x10098d642679a2699a991060036f96570dc5585bc01248924894e62955cc74f48c6cdb44ec08,
0x664f50b8606bc92779ec600281461573c21028006dde0884676a4225b0112fd6e5a0ec724f51d808,
0x3c8cb1c0140013b044bf4f8715b9966658e21d813bc140016c5c9a97886703800044bf5b8ec64d96,
0x854676bc8f0280043d2ca114894251038146cdb40200a0c8080000b84c0c051eb0ec3572c058996a,
0x4ec461c58217cf23b4100a88f6bc9019e44034006cdb47913b1180f12caa608173c8ed0402a1000d,
0xa111b5c994788340280b84c0c8540d7ade30ec3572c156a4670b00e6098330c07000109109603800,
0x7813b4f284214ef9408794407000072b0ae53cc543c1046d72651977898261434784070000893807,
0x6f00492249225398a55731c06710203742901c095da82378cb5b97413d966667a2494f5393e6d111,
0x10d71730317b0309ba080bc0a000131d9ce02000004026359099e689a66a6441800dbe595c371561,
0xd0cd7b2530a1af95067028006cdb406c6b6dd3b780e50880888548952532093c524d30cca545910,
0x72dd009831799ec19daf0a00d00176378cb3d5745a0840280b4f87084d95639eb7980c61d9a4ee15,
0xec3572c058996a378cb1c0050013b044bf4f8700d8715a19563a26885876056a0a8ef3d6220e047,
0x8540c000a5609956ed3c394678d4ee6519a820510b9ec0c1cca0d164c57a02c0002e1303215035eb,
0x8842a0ca220de1302c0c601813be060fc38855cb0a1af0986779808001bb638676bd3c3be060fc28,
0x1dd1203400031164417110c0c0017a5b52d4c6565c40c000fd0fe150a20681c8b02c00210082496a,
0x50005e96d4b53195a5d1316f96cdc961447d9db59010000320c5e073022038005dd7910d1337c93,
0x8607a128d1054007801f72c950fe3586010459105bc43130145cc7a804d112810000c65119c76d64,
0x2341f09a35791ec05828732150c03f7f21812814001cb0503f8601400173805e407c4c72c950fe35,
0x44cdf1dc0d001104b57a0400002d826ec670340c7200e040144412d5e80b000435f9315bc1531814,
0x5bcc6055600502b0140067147511b98618621e034c82e668a905400581664081400177035b70e56d,
0x6d01b0713b044bf5a0083d56a6a1ac6ba2604c456553c02c0d030107200e10de103d7e781e44c573,
0x2cc05000435dd6b459735c62f73d6f319195815e33e436198267dfa4f9b30c8080000a4b148015b3,
0xa124e940050256c065a96b92c3c8f519db75209278a1f0a8248883784cee66808041771557a4012e,
0x9a991060036f96570dc5585bc01248924894e62955cc7019c4080dd0a40701515025763781201400,
0x60036f96570dc501248924898a4067102001c052b0ae4551102576a0801000010098d642679a269,
0x10098d642679a2699a991
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 753 75 0x3c0000000000036800000000016ff00000000017ffe000002004180000000002000002000000000402228800c04004200000240040200200000ca0224000401c201c000c041f0000000000000000000000000000000000001010000001000000000000000100000001000000000940280249000000000000000000000008008000620000002206600222000220000000020220002000060606606020c200c4025c00f800000000000000000000000000000001002000020010230000100200000000000000300002020106012012180000000002222028e2c000002268000000000000000860c000000000020004c96a000000000000000410000030133336c9500001180c0004000000000199998088808208208219999999980000000208555551454090000cb04dcdddcccc4000044324b2092cb2c924b2a97e777f08088800164965961821820005824900161bbb331b3bbb9000000000000000000000000000000002000000000000000000000000000000000000000000000000400000010000000000410010800000c30c28802830010dd9c1099dcc18d88888c0448040000044c008004058181818000058000040c8800000805818088440181980401c1001cd1180005d981000489c0080cc8800844c880007af77beaff100f9bd6e183
      ((0, Nat.shiftLeft 1 124) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0x9bb1c0016d5c178619d4722214351e74de76bdd067a3e8769f0422ca780f6de8ea9abf6d0379bb1b,
0x1ee5ec78007222174d9636d19682f8beb06bef07c7400785746d5e78d65e1d19636cd085d1910db2,
0xbe2fac1afbc1d7900172c4712c4d645cd793b0ec001ac8ee3d6991e751cea4c108aa2ca471d5c874,
0x48a41722218021474e1dc4dbd5b5747850d73a406991b70dac68e91c4c00c6f1e46da667a8fc4c00,
0xc79a36b22a8b23d539a0699d4466d036dd165b1e001d946d1e68dd45c2d06b1d1a461d70f1b00120,
0x7827c270565a9e27910ec8400499eb8d66f6ddb26d146c8000c79a646f1e0023aab5d16c61dc7c00,
0x68db58aa2c978180ba9703c0aa38370be149b9b4a629b08e4ac86f9beefdbf96e615f0c4c00c1b07,
0x44527540f1c6c005e71371b1bc7f1e5b5707510d4794e79daf7423e7222189226ad6bdb09d387720,
0x79e3597a6e0b9b4a6c3e92b1ec6de07b16e5d5e21827e8ddfac88007a9e45d6797b8453e15dc7800,
0x183247924a0f8239aae1174a245f2500255471a7c90008d65e7b16e5d5e21823781df84ab23001b5,
0x6d1fe9ab2500298a6f230e2d6c95ea7b2d7c990e47d4d3bcef0004b29571c98005b975789e698c2e,
0xc1de07bb1b9f09c575563e322003223bde07b845c6d56574f83bc003bf1b7a97578a1842da13bc00,
0x4a85d0031e9283e9a85d4212a3e05d0031b7a97578a1842da1ca000781ee1171b575563e32700306,
0x9240f02837319578021497dfcc9698a6f223be916de359782ec9f287b16e5d5e21750ec9255249c4,
0x2b7ad8384a800721d3884ef0021d8f1916c5d47423e4354e770bb7222189226ad6bd061df06697,
0x175d44785d001d18f8ef43d4e726986c6b74a8388d4190e622931df77110c780083e1e7f21480298,
0x8d5c96c439adc5d0005d699ac8ed1e751c973a93ac0108a838c7aaf65855174005e1a38aa2cc7991,
0xc6d357c94957cf6c88004d61842dc14d4007b1e65d71e001c6c7c5d499df88a267210f5314ea61b7,
0x716bdc89a66b23d174005e191679a38b1d08fa9fa780f6828ea980a6de3531b25c8b2710cb984b1e,
0x7852fc8800481403bd91699ac8f713003137585d48122905c83be2489a008521d725df7f10d47926,
0x6a1278f070824d781ee7f1975fa42401ea49d000023c658db8a80868e93a5d6506a1278c20935fc,
0x654ea3a800699ac7323b486aeaf9e9c88ef43e986c6e50e100a465e1d1000000868ef8a4e9759706,
0x1d2d95b975a44a2182c845df8c9c003ab2242d497c8ea001a17e20cc8800c1a7cc1c9c7b8565756a,
0x2d798326799757a94f4391f3c0f0001ecc78805b97598ed928860b21177e2c8000388d65e0e5ec,
0x8aa2c744ef8f818155a043e20a5d0a6c40aad5e93a9e0c1f06c9ed63c31e85a637f07490928b20ea,
0x401a0585a6b96e40e100002298b22f02011a4e97a38240d6909747140000c4dc6c7ebd40178645a3,
0xaf6e5b90386de9cbb4180e697938088b03c03e6faa1b4b20003bd0f4829871b1f7463e6c6bdad5e9,
0x7fa5d40000759c788624899d2725df3a9234021d64596732ae7a6c8715a6ac8ea00121500d8719b1,
0x7210f481fc852166c431802bfb02990e1b78ec27a731300100459a667a8f71b1fb2000681a9a41b4,
0x6fac7c4c00c4dcc402c868dac8aa3b8f691699b74665eae8db7a5965d072c4c006456d74a2189de9,
0x3a979c4cef43d20a61c66c5d18ea3ec9de95b6c76985d002bfb0038c9c008763cc4dbd76920719b1,
0x1a36b22a8c857222afca00045900841b7b92bf7a713001c67463a8f9a6c9ec77a4ea0022b5ac5d,
0xcac000428ca241109a2d0928668123796167852f2e8997f249840096decbca8008aa3215c88b2f29,
0x599e24a52e35cc8654d70018c5d4c832de24532c0032bc890b491e26921acac00c1a72c1de277911,
0x8b72b0228909286680d735c00932cd06e220e72b00008a32890249606a2289a49cadf57b32cbeef9,
0xcaad2cb123794d785a35785b74be107f0d7001a06a686cb00079612859e144d2f37cba265fc84057,
0x35f136f8d70000487a05ca80048a4181729001b13ab28c4da667a3a8f640ab6b9741ce14de95d329,
0x69a98b41b1750ea478d700328ca9b135d2646da66fa407390dc4d74c81e735c00795e185b13001cc,
0x2bfc9e3e6d5b7741168422e6822980f2e000ef7463e43d4ea61e96c727cb40035cef719d18e90f,
0xd78f205455fc80a1135c0035d6d5c0eb7532dca9b1cb9e94790d7423e79f2068db58ca5e1d0d7,
0xcbc009ce6023b310032d4372873a4046da6cc00079de15d32f0016d5c1e77510dcb4009ba6f10ceb,
0x681a98a69080f30002308cdb480e29680ebcbd0742896cc331795747ade98d72e6d570459cc69ab9,
0x7a5d474a2189ebfb03278f957720396d5b7741284585c6822fac44d0a699cc00069ac77a6bf6d516,
0xcc3326991bb1da36d5ac8aab6a4457b1c005b72d6f7203adb58d5b26d1eb2394acc800cc16d5c1bd,
0x34915cc000718ef7463acbda676570539d4cbc0047ad07532f0023c8161e455b180a1185f2f71aad,
0x2306397f300032fcab30ca11b499a66fa407390dc4d74c81e7cbc005b72dcca176f72068e2a8c8dd,
0x8422e45a038a5a0cc0005d33045ae4682296de3184203cc0006999ecb1237971384b3141c968ce87,
0xcbf32744ea8f96dc9de935c0083e1e817330032a6c7305b5707a72ecc800ca1cccc1e9afeb96dda6,
0x6822c8bc110268e0d6c785ceb1707655249268760008114a649240db1c00b96e40e0ea0017935ec7,
0x85321cc9e03c3210032242d497cb3200080b1ed90824a0b614c872242d497cb2f0031e782c700123,
0x6cde464b35002149342fa38350ae68cd0005996a668edcbc0003c0aa3a8b0de6e0fb2fb5c209282d,
0xa259eb94388d65eb1c2eccb06c1dee527347842a924379b836a2c3e92b35789665a8851d80086111,
0x89226ad6bd749c977de9644ef7463e43c7668e2a8b01906057681284285c84a1777081808cf90f21,
0x77d26441a38a9dc0664c1d8008f191815d44551e53a0285dd08f9c88922606b2793886c840071e21,
0xa4457cd00046d1e6b23b725ce4aa930422aa4457c84005e076c84ef7463e539c9add2a0e2350e622,
0x6a629746908f2031d8006b1a3cd336002f85970678f07781ee5f9977a8e44456a775e291b350022a,
0x8a5b78c61080f37001a6716adc8400719d6ab47669b2171e2489ab5af5c977de9cd73648cea8f9a0,
0x73226ab9df7a737be165cd70678f07781ee5f9ea445dd919e1429c08b9b770ee4ce000ca123b91a0,
0x8cdc52651e465c911a4cce000585786f73400321ce11b479ac8edc973ab0a4c38042afcd293001c7,
0x2064ece800c81eb8d5e76dd0d532108b9c9152038b6b70f04093b390022a8b23215cdd681b7ad915,
0x8c33c002108ba0580e2d4560285e4e0a026062b4cec000e6356dd4c8422e1520580e2d6d1151026f,
0x7871a2b40001357b1f563f3e77b07c1897855476873f0014b438a3cf8007a1f278992cf40081603,
0x25a6eb63400ab3d9a5357b1f56498fcf9dec1f0625e1551da47f637d0400852169c0301d24d9a41c,
0x4d5ec7d59263f3e77b07c189785508691fd8df380023ebb1d0bb000046492f40d4550c9ec8c6d050,
0xc4c54cedb78d6b6b540815e2da3009cf23c1e480bb011d0649680bd036319b1b414264976d8d033d,
0x9b88185c1a08a8920400044bd9273a0033868d1b4999e6f9c577e2289b39ceac0addc94354eb59dc,
0x48da08a62c8be31cf1b47023c841b7afde91e6e443d9e716adaf40826809cea3ebb4bf2eaf092437,
0x26c277a5e12a4ebb96a5cf439b64ba42e18445c17d15f17400781ecb1f075bb31c18a525d142e800,
0xce1c788624899d2725df205a38aa2c8c8dd15da06ddc38d5158c233adaafae10a978d2846176d1c5,
0x1f4798fae5b59120d0d284617b65e12a4ebcf4ba42e18445c17d15f1d80017729ccdb135c76a4f34,
0x16d585c788624899a38aa2c749c9281df8c8dd15da0222358c23382ebdae10a979b470dc5644c5,
0x71d795c1a38a9d474a2737457484348faaf314c609e991d800892b8274ba00232841a38173482c81,
0x5e70671e2489b07abab37b9e07a49d5fa108b9ea80e2d49c55159821d8001d9e96d635afdaf204ba,
0x5d01078de584ad29b66b238088901f4a05492853001c789226281df48d54700bf00076ca1ac732f8,
0x35c008ca108ba0580e298b60b6d0bf5e5a048d16679a68ea3d9028f740266c730ab6b97f8537a689,
0x68229cf23c3163e0d227bb5d2a4c0035ecb35c006dc888b404cf28f0009d15e2dcf23c1f6cdac1ce,
0x7489d77de9af523716e4a94c58f205cf2298c20b681c0cd4530023ebb434a94005e4d77a5ebafd23,
0x71e21892262e9d2275df7a6bd48d61715a08a6e4cf2a58f0c5a4c0073053a3e35a4dc78862489aae,
0xcd0bf6816d5c1167a72e6bc530028f8d6935e56d5c1e97add289ebf48c348f9a08a4c5cf23ca4c00,
0x63e700c1e67fa4a9a45e18127178006f5afce6930016dcb5bdc80760007614e938422e8173c8a60b,
0xa640d308c9a3a8a4a1d01e486b624e80a7b25b3f7c85e3ae5c8482a0c2699281c178007a33d85992,
0x1ec79992cb4004d5ec6498f79b3e9cde47fa4a9a41fca000852160c6f0000c91e5289c00004649,
0x6f83704d1d9b88693a02bc33dca1f57b90bc1f22c185e0032823a120c24acb50b447227a9e459b28,
0x5311d6fb2e0002810059ac27000235b9ab6b543902427addc91650db59dcc4c5e8faec7427064699,
0x179b10d23e046a7a38c2178001066e0f2179384016670ac2b7ac4268edb10d03d0468ba9cc2cc000,
0xa4c5e001a673a40cd400179a68f64009dcea8d0d6c713c857417800cd076681df7162289854cc235,
0x28ba240fce400b5ab072738002328422e8173c8a62d8ce0b6d32e179bdc81e7437351d9df71626,
0x8f205cea0bd0000adeb62773b00205cf2298b63015cda09db4ad8348f8c5a643a9bb390f43b85f3a,
0x8f33c35c004991b17a8f8d5ebd01a635e3a77f2188834178005856db559e77dc588839cec348f8c5,
0xa05f8d0800c6f3277b06c1f410011e509d4724466464c3163e770348890a77f400023babcc515e2d,
0xcb616789e44af40001b1d01c567abdd0a220d33a8fa3c3173a001df42b417b1e05b975c1c60c1a37,
0x7c96920ad710544e912264990024e928529ef404d5ddc1f067da0c8d9c46e1ad665c4001ec7d592,
0x5b5a38aa2c978dd15cda682308ce0b6d1c3ceab67151e465d47262411991d0a229307d325dcce10a,
0x771c47100082c048167b0033470da38aa2c978dd15da08c2336d33aad9c54791972446931c400161,
0xa3cd770e356b178265a38a9eb374274423079db49b9c45c1d4479af7423eafcc5a643a0de2726400,
0x5317a7b26632205a3be1ac8ee3d5e70669b07479ee725ce892b0778388d439889df7815014c00,
0x5219e7423e80c38ce2b709883ce4830005e6b05e0011b531d9204008ee3d6991e73ab00e0b88d45e,
0x1a19920c004a11d71881178838d4b82c6b7204006d5615b5a38aa2c75a9109da064695a65d41351e,
0xc7b2d7b8d7001df8881320df5cb48300099c8b0620f077b8830010b4928334499003069e27cc1ce4,
0x68e2a8b11e4365e15cda681c57423e77072abeb6930276bc17a5699938463494844a0323a1220f41,
0x369a04434147ac4abdec7423e09c1fa642f92017938d24488e84b1e79afb59af935c00759915e1d4,
0x469d9645787423e678100468c5200035db52222a585a335c008d4d75e56d5c1a38aa2c7add497857,
0x9e4ea5699348118b10944a0323a1220c830022a8b41080e8c468116c61f540006dc888aa2d87e03,
0xc86220d0d7000d74991b522357ad615b6d5679d6715df889910e5d47423eadd0dc4ddc93017540da,
0xcd63a9010dc4cd78d4882de2d80d1a425c680a17ab5af2c2e85d0eb77c3eac64e0a148001eb5d1df,
0x68f368aaaf220830008120d48179ac8ee3d449a68091e73ab02243893aaf05c9a930810012646da6,
0x6a6905200069b3567a3aab550741afb4b2b26948000882de2dac2037391ab35c6adedc6bcb7001ac,
0x2e0b1adcb1000832de3552057abecb09deb48da06a629a920320c008b6034690971a0285d48459a0,
0x6b1a3a44830011648da67663dab5466be038b57409f137969541e6025948001a06a629a42032dc00,
0xb71217191a476038a62d680888d516afc348f8c6a9c53001d06be3ec9cb7000834a11d718b12dd48,
0x47adc485d27a62771abf0d23ea9cc62040014dd572a248f1c88148171d7920d705b5d474a277a4b7,
0x7a5c6d06967b02284b1e79afb59af952000205d06bcb77a5512e2b77191aa9db49b83a0de2720c00,
0xcb71e7b89f0016d7ad0a79c8380214921fc27d12284b9b1725522dc4e1c620c00679d06bcb78eab6,
0xad9af6c6960f61285cd027f4177e22140a1c890b491f2788d164c83003069e27cc1cd17791128400,
0x5200042d247c9e2345932840068dc38aa2c97991680ac7508371d1e4359e741c58f9dc1ca4c91c19,
0xea6e52000800b9c965fa744668148c890b490a18a9f22514752000c1a78c1c5b779ee5594b56cf9,
0x4991b751eb77e22679d07150d0e45077313cee4c6c6960f61285c3027ccd0ee477f11252109a9db4,
0x5b4767add27a62748ebf681b28b22f6c4348f811a6aa70f617802140edfc9b9122e476001d671d91,
0x3341d928475c66c4b18d6b70e23e20dd671d91751d04787600170751d0b7083001b78d48352170,
0x1d671c835312646db78d5df889a6c863a0d083001ac17928449516ddfc859df88aaf0c09a91c83,
0x8f21d7207620d79402c868e2a6b23b8f691699b770e354665eabcdb2b01965a48750728017420453,
0x479c973ab00e0398d481001df7810acc876001c8779c756c5d0030f58f103b05d14e2b5add572a24,
0x3b0006dc8317624899ca77e1e83d237ee2f680b10028f82883001ac68e3b8f62c699a01da22899c7,
0x8d4ec4022c8bda52560b2c4006807645a2269b218e8344000017624899ca77d236822c8bda52561e,
0x26d4026c008422e7e6298b22fcf1a4111fb2520a8555e2426c25954499c72fe26af52226d48000b1,
0xbd4c9204007e55a8c0927ee8c248008b22f6949582c950015c5205d89226725ca77d5d5509caf5c5,
0x7bafc20599bf8810008126cec2c495681008d47645a2289b35c859e779c76bd4b5359b2d8928f238,
0x2c400012c6695a28aa5e8c0263768908a1285c9f33722650a1850af248006dc8320c00c1efb384e0,
0x539dc1e6ec31cbd924e00020aca892000c51323ea3034ab6b77250dc4cb1010926e404001f97ee30,
0x2d5ce004249b9695a28aa3043026374e06c520aae412d43d85dfb7dc3b994e0002b7ad9c90650d,
0xf6ab400008fa8e31cc7001a66b23d3b000459237159e77deb88a260e48071ee6381a6c863a0d0e0,
0x520004354e402bfad8792d6271565f2020052994c4d00001af6c43488a2777c761e732ba31e84842,
0x85150001fba300f31d00725480d22277c7642b327731e84a4c06d00002b7ad8398881977e4c429dc,
0x785941d0a98ed0fc8c79906bf6c55600100905b1afeb6520557250d5387989c805290cc4d942a4af,
0x6d63002218987977c7643d0accb1e859e12a594574007159e541c788626af5df1d85542b32c7a16,
0xe480ac10c2bd94794ad8484397c469201f0ba3b248002a4af850af0014a42b3220222772c784a4c,
0xb96d320026726c6a25489302285c1405000249b968a30375564e1196c4dbafd5d71d1e7256377e22,
0x8aad2c400464140500082a7b2bc00689386c59fafe8c2c44605163726e5479e90500077deb88b38,
0x1f44c8ee3e6b0147159e740b177deb88a26ce08071c04010005290acc96332622b1e1206ad9a243d,
0x51b10d122a38c205000adab7061c9a250dc4d94334d385c140009520da58d62a681a2978e0248c5,
0x87095000cd651e178e46248000f6170ec159924903483001df7ae2289839201c74a2e61e6ec04410,
0x641802011a2483ab721b642284a17b1c159249244c957b8fe6e1f495e5349cbc0500054d33345a4,
0x77d54202ed3ab277a4830001446d3d6c6e4afde9050007159e05126551c78862489880af5d2726ed,
0x92417254004995471e2189226202bd7481a022890f721ab6d9088920011b4f5c788624899b1749c9,
0x85c837159e249df88a260e48071d28255b10d23e4881130a8e05000adec072479436ec770110ce4b,
0x88a26ac4130482920ead254221028920c006bdb148aa31f4c269822a2b38a242420c00050419b83c,
0x899d2029df0695493a89146ed044b16c522474c21e6ae08c25a288300321ab6d9088b10014c499df,
0xf21720d1b4f5c788624899b167dd27240a77c1a5528914416bb6b53a9e9010007159e20dc788624,
0x891d3725207463e0e327b95e920c002bdb9012108b9f96d2298b22f9773c68dfb7fa34052359be67,
0x8faeba303874c0fac10fa39ceb5cb1888510c6602c4001d81b848f0c99e63fd4f5d5ea2c40071e21,
0x118e000110cc9dc9304697ce06dcb12c40087b3383e56801f765265786110f0e0001a2461257459f,
0xc0f0001b768918495d167e3a8f851bac38982b00c0e00c68e03c359bc3c85c220a2893c0009225f,
0x3c1df440b1771b99325683c4606e177dc3c994b100222ac4f087b3383e207ec4097eb08002884a4f,
0xac1ce09a3b1ed252022277d10ccad9b1e120a0f00023520d1b479a36d62a8b1d4726e3105a0464db,
0xbf1a17e0c088d4f0008346d1e68e2a8b1d4725a03c1b96dda258d2577e22200830033383e207e440,
0xe02b42f6528e34a1103c35a326e11a4c7714fc890b775e87897553c007b1f56498f78afe4ad29,
0x1d02e93d78001b9689634e1df7ae227459f8f839202eb0bab04950c7387453c4384a17794d26514f,
0x68e2a8b1d47265e6811936d4fcce0f881f95e22277d10cc9dcb1e129301b53c000e480ac12509a3b,
0x5d44306de10a9e29242f97c4f879b96894a23994575fc90a436b060b6724288a57d13f13c0046d1e,
0x7a62189226b91d274dc977da38aa2c43d20486e5979a01d9d18ea3e36c3942b32771ecb1e128596e,
0x2c706e125740088624899d377d206c61ecce0f881fb8bc1a849a0b1d0acc93f000b120ebf53dc7,
0x200348faeb74d204a1b11ef3383e5e881f95e19100110cc9dc9315d888800d2eb74d0f4a1513c991,
0x9a3b1ed181e2eb74d0f7dcb09960a001b9689b14e1c40013f71d1b479a38aa2c751c96819177e22,
0x6c61e83dfb7de2f995a01062a459a313c0046d1e68e2a8b1d472441681c487b3383e207edf9102b0,
0x9aecb59b58c00068c108faec745d34820b00224af4180222a2c00013d918d60a71e2174d0f480b0,
0xcc9b53b1e6ba338b5d75627267aa06536256e23000222ac412980210c687a39a6745184807b8edd3,
0x8023093eb0adc268ee3d6bc7b6991849478a38cc889dfb5c200a2121e0007250d8c1df1d81a84923,
0x48918905a28bdfb8f0006c5d18fab70e2300021ecce0f881fb8be8c681f903cb071e0b8a8411025f,
0x3359493e7b6e1f28609500256791ea64a7b0011152c90958007d5e66699264ced93c000f09525400,
0x93c008a62c8bda30401149b132566fc80b20fad6494519826c1d4300364992c4655dfb90826a264a,
0x93d9436cd085d570a02233289a380f3300021a4f85e4e0a24f0003c3426693f2242df27d95a831ba,
0x2958f665ba3d21347087a4400a0d4da4000779ea5d68f000a532190a0c000a022a264f001dfc4eb1,
0x1a06894633000255a068925518516d660b587533332b5de6a3e917b9f26250e38ca55c4950014d,
0x1d4306c80d66a7b6e1f28619a0027b95a4da3de2861a46e95c9ec00799f5a3d9a52ce36e89096d9a,
0x886272562a68c1049a8c77f13044cc669b49be670cc961464955c097eedd25400495461466099e6c,
0x99e5d0cc2b9264d7719aa44ff25de061d1429695002184cdb8a44007a1e277575668004354e771d3,
0x5c4e31e000288a547ea4002129824f02aa3001b87c9f4956990022c8bc100241193e12a38200d66f,
0x746308ea3ec9f2172438255c77a62189abdb59d377d28b5e956807642b3277299a8de65d5eaa9199,
0x48da08b1a524892001a38aa2c155a06890a529dc2008ea66d91b99d654e3254008d4786e5b78f1b1,
0x68e2c6810acc892001236822c8bc090449554d277d199001a4124941125325400781ecb1e125b895,
0x6dcf39795a3c50d726b76c522ca5503c400443324fc0071e218993faf5d3749dfc85207463e24999,
0x7b9b87c987435c9cd6b0b542607c6028c6895150001a38aa2c681a2c890b4913f77e220e4804950c,
0x9ee6c259577eedd0249557127490f63c4006e1f286230001a0688ccc890c6dda58a90b4925e3cd5a,
0x37c71000f1499df7ae2289839201508b22f6963c4a1256c5d18f9b4adec00465d7268e0b10dc4e30,
0x7adf5889b17463a8f83920321adc114973863dc9a39b4bf90d976fcc4c71c7a1293ec67ee0355d94,
0x541ad1a2134900064950698d78e8d70018fb546054000516377e124002298b22f68da582d268f1df,
0x905004000043529725a17e2b788e370d23e1cd2900126331eb7d5b76962a9792435f134373563ed5,
0x4950cbf1b7c797585a5e788a94a713401b17463eadec0ad8bd724555399474c8634a4b2f40048b29,
0x6e4923c5ec1c5a06892468cec8a9007d4bd1c40058d4a7248089d4e74d00001df7ae2263c39202fe,
0x10003b0924410076518480f274e27430802f40077deb8883920338494268ec7babe5e0617824800,
0x4344f000047544f7159e1e07187b3383e207ee2fa31a07e4b071e0b8a8bd499df24a2269b218e834,
0x198630e31e0002bdd590e1eccdfb8825f108ad18eb098e8806a220487100116499eb5b574cd713,
0x4413f7b31e8596e5d5e1bfaffc0471001eb5b5743b1e58491947843751ce1c5b91e1f56e1ef86871,
0x4962e755d1b42eb74d0f7dcbd7850a79612980518881a0580a01e89058008465c0f0bd0004f68c71,
0x61970388e20023da1c273c8006e5b7330f1001a36d62a5b5746b0ec8ed1e1ec38751ce90ab07e518,
0x12a29a1824401b9c804a000af7573388100000f12bdd57460f879207e5fb74d183ca2abb04a12800,
0x188625ef4a400679a68eb2c741461e1b47d6678c09641d240011b4999ecd5a68ea40437135d1e7,
0x9b096485ce541d58433c7ee068d1314a4bd7f129002437ee0645587bfd297f21185a0179613c0550,
0x7f8ff7bd894a400491507d5298c124001981e0e36e9d289e23141fa9b2157d950001f56e20c861f6,
0x89e43145fb9b1157dd290026f99c973fe1561de8bfd75397013fc007547d8422eb01b47a65d99d74,
0x3fc008321849dfa7da6c1462289c0b74aed0444994c0b001293fdb26d22e7463ec9c113aa8e73835,
0x8b22f49123550ff6607838dba74a2788c517ea6c855f6144006e1f402cff6d22e461d18e9b169929,
0x6e1f47d5ef96924000af401d583e1e7ee2f681f94599e69a3a900f28b5d1092a23fc006e5b73c629,
0x2c005b975bfce5c0563001f57ad74795e37be5a4a400680f18d51648c4f7ada68e974741e578c78,
0x12a35679a613f2c02c001440b1e15074a275508002c006e1f458c0b02c008d451144004a5ec5500b,
0x7984a000e38197188da169d37144006e5c41e2e57504a000718d416058003fdb94922c8bda502d1b,
0x7e5184962e7544a6e1f458def84c8749d1c3d0a261c4a0004a879fb97e0014598624fc42b3278616,
0x732be12a3597aafae82e065e95d0722b614921e10610a401b91e1b87d12901000105b51ec385d242,
0x40200e0983717c6319c6853c12f8c16f92056f5c804beefd3880b68cec6b22a8b23b8f5a046416,
0x75dcb83d387e44a001b9689a84e016001b858df05d1ef84f0c624e388e04855f2429e57d61a02c00,
0x74dcd31ed874051002fbbf707c270abfb0b02c4a459a68e9d01e1b975caf02c003b1ac8f4162bdd5,
0x6a122905fb14e35b55eb1c4003c4415da5f80053000af7560f879f97ee8c03e0b8a8f2699cb48118,
0x8b9186a1d18e88100176c30e65698bc89ec1e00045923679df899c7145b9331a56ba2a8ee3d315a6,
0x8d4433c4006e5a2205ae8ee3d315a805922ca6417ece28d65e558745d8e2000411ee5f5da0038800,
0xcc883c7a12afc4253dc77a624b95c920c00679c51468c2c1c714400a620043d0c97dd389c7584841,
0x12a2a388af401d583e1e7e5fb3c576144838d4b16d44082b3871e2109a3d74dcb48083000926450a,
0x879f97ec514591e68c4a8a9d4726fe3c70ac2176249913c03953ec0128008d4b182892003071c5a3,
0x51fe050006800b20efc1da22899c7129a2205a56ba2a8f41669afec2b081c4e202c002bd007560f,
0xc30e662dec555a4832187d9e298414001eebf1debf94b63da4251ec8325681a6c57896128006d25d,
0x38c8300309c2b0bc30e662c514f95528871001a4252157a09078a5c144007ac145d9fe12b09c2b0b,
0x8d6b120c716d2679bc130f217a2829050005d8711c4007bafc77afe52da4252152426c140966415e,
0x5126551c788624898c9af5d2b6418bb68966422849e079864c2589c29020500077e22898c971c14,
0x1b9694816ac4c4f414c1ce17b89b0500067da8a184c0019e716866a1a68fe3c7ee037544c30a34,
0x500002e298b22f68c836e5a505081beefd6af07c244cc293dbf99e69a8602c002bdd583e1e7ec83,
0xc1f0920f0abf8830021d2be0ecce0580dcf9011a72c92001b96958d051164f5a913083001a67423a,
0x6a04c8ea400901db4db15db0c3998b638511dd5c471f42c0007a5b2aba5d08c1c0764a07400beefd,
0xb59e938c00a1aad6adb1460e200176c30e662c51571b87d1278a1e6859fa78a152c4004591b4f5c7,
0x250498ee57bb42778af0a2a460acf1000410f26e3c0008d66f38c180f24e38c008d29c73dcd0e2ae,
0x819f680589991fd78a167a282b1c43870f1000f16ea06831ecb1cfb859754b9e23c4006258e571a4,
0x8f1186ae036d196974d57f8e32e0f18d1cf736d6ab9e92c40006289938cd055133c5b87d0fe8a255,
0x38da88eaad0d0f10023f8f11873e038d0e3001c78862489abd749c977c0902123550b1389a88fd1d,
0x8d29c73438b82b0724e3001a81323a900e26ac24741764946484a601bc1265a8934ce2001eb0e738,
0x37b38435e71c4005d871c31fe1921639a62789fc62d32145fa25e361c4003c635ac4e28fd1838e03,
0x1b87d60c86206789893c4008d6b138a3f461fb6ae03a18716d2679bcf085c500482265a4fa2440,
0x250ff000413c2113c4fe6ea0640623832257b0f6bd282724cbadea70d0cb00189571e269094854fe,
0x436a772434adc680015c3fa16690941a1e65799d870df1a0006ea064060c895ecc7a123da3710e82,
0x461fb80c686d176c30623998b145ec571276e1e48624d788680025d7f8cbb54ff624687d4f18c2f0,
0x88a2671d1bc85a68e8341c4002c19e714b14994c77e2238c717ac39ce0686a23aab4341a0008fe3c,
0x226af5df7804454c4400309c2b0b1a068000b045946679a66ae862c0006a44c4f59e69b2c2c000,
0x89844075d2781c564153b4c49a9449001df7ae220d2d3ab5c52c4004f63f715fb111c74984a7ac4a,
0x781c554d3d691a8132400901d63ed7b4c516c61a5d86407400129a81323a901ab091462c52671e21,
0x89ab171dde46d4b679c56909438a158fc907ee6c140966415e81a0c894c80740049923551c789844,
0x2fa4cc884711947110008a62c8bda3249b9694832c01dc1ce17b89b074001a1eebf2fe1241d77e22,
0xbf91a1128c03ea6741903110e535dd7264c066af4a87a6bd8f110007ee44741903110e5351f775c9,
0xa99fb03e8c11000740be640490021d2be0e24a2d1a4dd8f5f9469cb11c00695a26ba2a8ee3d699a8,
0x97f0c800e678ac96398b12c77452ee7fc4a002fb7bafc1da22899c5bf9c777b0a1130849d1c126d1,
0x4344a0023512c53144007ac78b55b7130008d6b1981b75dacf1904b000db15507abcd0845b710576,
0x6dc98b3c4b000347aec9b55b713000a300fa99d06584a48ddf88a26049c7144390d04caddf572630,
0xc2efebf5c5129fb911d06584b156af6dd76b270c3998e62c7a1deee45df80580048ddf8884c8d44b,
0x1103812800b4ead71447002f5b39c91100011db9695a26ba2a8ee3d059a8679a6468dd11307c270a
]

private def ch_3_1 : List Nat := [
0xbf44a8d65e2c50acc9ecc7a165d5e2182377e9f84204b001b511db15d84a7ed097ddfc2f44a00245,
0x1da261744a0004bbedeebf07688a2612a35bf83471dde2c6ad4fdc547939750be6404a00309c2afe,
0x874af83b33815f973e40469cb02c006e5a23322e461a38a99f6a23a8f6403c9ac73c4ac1ce1bedee,
0xa610f0740073dca9022472dc84741600001008038260dc5f18c671a01304be305be40b075a00584a,
0x7ac55b86aa08a173344b00126b7ddf7ac26966b1aa8758482212c00a7a9f0404a00016cce1d5acef,
0x6b23b501ce726b00e4388d451002d8751d8436e0479dc741c58ea3e72c4a6796160daf12db58d6b6,
0x5ae988021443dcd74e2189dc712dd714dcb7463a12c001451bbb321cd44a6bd0d679e159453000ec,
0x93868001a01190a772589320285dc90691e14dc7ab85d002028464e7f08659c53001007561ecce0f,
0x2261e23571c3847ab072483002228983971eb0479c91e00071e24aceae064187a4535fe5821815,
0x75da64f5ac8ec8377c9471c68892b3ab9a00641842853772581a00047910725dcac24c0e019abc94,
0x85c0c9e27a3449b0009f576129601a14cb0000892c8539ba5894b3d5740c9e89b000380be5e26000,
0x7702d919e12623b8f827a200a26e35100539625206e170303c9949b000b0cc89b9f1767f2589481b,
0x1740077d10175dc9325206e170303c9945d001c78862489aae725df0dde9586d668da01769e42a5f,
0x3db06c258ec28c350d3269e0c87201174008d5b50e0411023e586d414da3a785d8880e980310c0e0,
0x1751b4f5da174004854276c9b0009bb81d472624b62b01747877d107724c06d5d85c99c6e02c89de,
0x3db06c258ec28c350d3269e0c8720132c0071e2489aaeaf5df7a4190616114da09610a770b00009b,
0x1b55859e68e9e37c0077d26441dc9301b84a17808cb7831e8d5b55859e68e9e330002671bc89de,
0xa24e2001dc786595ec6f8486438400679a0a8013980310c2483801741e4e772023c2592d0645d8b4,
0xac0cc88af00e635ac438104408f8df498b4388310c1e5921695ec5a7f1313844b002129802203812,
0x5b5d42dee07a45d0004b8760e24a298b733815cf9021f72d18475cd1a05d714b0b81d4725db892d8,
0x1749b2c11e7686889d8d74868001d476d8d2c0007698d4f4c68edac5b5e96d635aec391a00069970,
0x5013d7f9d45c1ac73a3b2d2bb7a58a2d4b29a8cc000390e2352d000ccdd573e40839cb8151d87dcd,
0xbf70ac2effc3301788e5799e1795333c400062af6d4f0628b23c400768cc38c0072dd18e8e100118,
0x5c1d76b1ce8ee3daf8b4ac2bb3c422aa818abc416d66a628b238c0084a173c62a68ef8beb06bef09,
0xc2afe69a3d900263c4003b0df8d5705b5d47423e7ad2fb804ab842885d9e341833c40038d1e46dd4,
0x3c40049aec1299ebe2fa60f06becd385f09bf4cdc290dbfb3534c003c6ec1299ebe2fac1afbc26fd,
0x74005c16d2dde93f800761d75c0f2000f18aaaa34cec37da38d5705b583751eb4bee0b84cd85c28,
0x2bc1d12c688756b401d587a0fa62008510f735d389ce1461fe38cf23c4fe69b354bde15d1e96beb9,
0x205aba34278b44b5d0687462b8433c1a0008fe038ad6b73d22802147f1e14bc68001e96beb912c00,
0x23da34273fc006a23a8f5d063481745ab8ae10a373c8b4273c4003f9cc69b35051bb8ea3d9018d,
0xbef09bf70abf92a0020580f298b4ff699707423e44d2473dcd17529002328cc1149000a9e8e30913,
0x3c5188fd1d6ad298adcd4a9a63b014900ff635cfaa9d334cd300170751d08fae073c4a67af8beb06,
0xc18d377b1b799ec598d300309c7b0ac2d35c31e234c001a0d36f9bb4623f475ab4a62b7352a1a000,
0xaece37f2aba5c2284a170422a8b0753c58a2d72538c006d6357ad1034183680d3be732bef1e3c400,
0x238190567d9242a4c4000601aad131001fec966b10d2a0022b5adcd755d3886277fabe488b480214,
0x308db8c92468e8a5a463851e1440a779612af8674c57f6d5eb8d4e3001b41f6b04a931938f08d6af,
0x8521285de1809343246489d671e47daec790011e46dd45c1bb6b1ce8ee3d634e381603ca62d509d5,
0x1f4007986e5a87d00079635d474a272d2bb7a58ab95b4218348d66f3c03392c79000c2a286329c29,
0x886272d07d0d2e5c9de91f4008d4e26d5e50c18ab964d929b4784179bcf085c329259a1f5114cdf4,
0x232491a3be113be969c1afb78f09c28797386a2987d7498d30a8a18ca70a61485de1809341f400,
0x5c16d74a276d5e98d6bf0d23e44cc61e4006b1cc8eebe1f5d573d8d319d289d132d079aed747a479,
0x73ebb1f40081603ca62d3fc793d5bb459195c16d74a276d5e98d6bf0d23e44cc61e4004f54236c79,
0x89cdb2d183aeda38b1e968174628726d25e9b4f0845e57850a308005c16d751d289db57a63550039,
0xbeb062d2fbaef097a70ac2d74c30e6395981e40048940801d433227635d332400755cf2c18d485d2,
0x324008ae10cf0c2001188fd1d6ace31e62b5adcd769fe4f47d6b23b325d573cc28a98d68ef874a27,
0x550e3259a099d31002f8beb06beefdc26fec28e30018ab95b133000c9db10d176af02929e1255064,
0x38c6b4c40099e8603937002031b245040b4a84cc7a7276c4348d576ba5b573516326bc6c82984864,
0x324cc7a543001aba34ff8aa2d309d173d8d751d289d214c69c2d0cc7a7270d2356d5166c93768183,
0x1435b4e37a5478d5b5459b26822999d3704824a5d43000390d2c051c006b1cc459a9a34ffa70b4,
0x51cc9af2450a617808c90016d38de951e356d5166c9a08a66f99d3779c12038244be89350cf85d4f,
0x6b1cc459a9a346c424c97a574330630e4b4916a880a171c0360a66b9aab10c03f06e4e9201a1c000,
0x6c9a08a62e496674ddda73c120382443e97a24d433e171c0004c4818b925635cf751d289d2150d4f,
0x6d62e459c01c0001a0796a23a8f6401c11e751ce5c068000706ed705b4e374a277a5478d5b5459c0,
0x8f84a4623f474166ad298ac700011e749e9886271c118475c0721168c9a31c0006a23ab05478d5c6,
0xbcef50e079001188fd1da79ab4a5a38ac167222412a9f8f808742d21e4006ed705b5d41c19e741be,
0xe0c90019e1e5a88e9d05c0eccd72c519236acff8b4c2059d171aad6bdb15d167c4de58592f7f245,
0x71aadac9b17216743ccc7f2118520218d965d1d289db20d13733c00914c97a6e7ba43833000bcef5,
0x7531d1a0006a23a8f64033ec171a2e30a2d6acff33c006b1ce46d16485cc681a98a68d3086b059d1,
0x50b0636f077b997608e41c00050329726248adc81c0001a1791c07933d1d4f5a38aa2c8c81650329,
0x33c00751c9892d97212817064848cf0022e30a2d6acff1e4008fd1d4f47005a2b8c8c28b60568ef8,
0x4240071e21899d277c5c84864b5ed90d0e4001b58d5eb0d22289ccf479c774ab2b65cd4a05c19212,
0x7511e71dd288531000cf585a38a8ff6ad253911e75129424342c6d933c001bc6484929002d7ac5df,
0xa5d0f7f214858241928db641e0c24d54000be2fac1b07c22fcc2afe53c0068e2a8b0db6811950c00,
0x8085c0019654150001ac46dc7732b25580053d4346d1671e24899a08a62cacabd725df021cd33154,
0x77c70000706a23a8f6401e416745c6ab5b159d315595033d1b71e2489ab2725df7355443ccc17217,
0x85e4e9c0cf002023c03ca01b43300005b296a23aab5b16bd671c126531df899c81c00071ce489954,
0x66ce6558007b1f563d9266ce6540008489f4d4997cb22c1b07c21dec2927534a3390008d5094a4cc,
0x39043559b43c0eb9a55a4d5ec7d58f64b3e790e4001f27a19235de452d5a0027f541357c9e863d92,
0x10e7f5415c445277c9e85358f28ce40028f7915c0021227c99c8b06c1f087b9dec2927534a355800,
0x2169cf3dcfc965bc000c09f9295c49d4d28d5e001fe33d470e7381886a93a4a14c5fb7ce45588e,
0xd039add480010dc4ce459db4cc235b9ad50d039523381664e14d56238eb5bc9f4d5f27a15e63ce4,
0x88a26151723923e44c111c000a4deb8d567ac5293321793a705c800391c95223533d676d33039000,
0xab4ff741b16bdab59d254a5090d0b1b6470000708ca108b8c21e6298b6056a1a08cd1dca5232fddf,
0xab5d02c4348899644055341dc85ebd06dc89314e7254c00126531df899c8390001c1a38aa9e6a23a,
0xaf5d277d7648da08a62c0229fa5da890024a1978001a38aa9e154e165976000e468e2aa79a83863a,
0x8ea3d901093fdd0099ab5d996a5d25af4db19212721079814e77012889c906e4c0580071e2189226,
0x17000171c5059a63b079391c7732b20580053d9e1c22b5ac165e0e45323568e2a8b0df6d5a06a0e1,
0x1676d3301c2d51c0008f913490cf0010dc4d56238eb5bc9f4d5f27a15e63c700023533d676d330,
0x5584335e7f391117b1f563f3e058007cb3d7a2165798f390006d08ecc2693ad5a4d5ec7d4d752cd7,
0x6a2334592347729715df88a26150bf5c85c0e7381aa4e808cf51d487250dc4c707f8629295c17edf,
0x63d92cf8e67798b1c000928e457111cf9ec63c5c000166edd653e2b8ca108b8c21e6298b5a3815c0,
0x9294c001f58c1f24450b3d9ea601240005c19ed82ff3dbc24da295a0d66935c001c1ec7a9112fc00,
0xdc00490bf5583f9fcd7cf6110f0d70024a3915c9fe7452d4d1049028eb6c1b0a273095580019c5f,
0x532d8b7c2735db421a4e928f0572b60ddf57c9110dc001714b5366e3ae12270a30dc9f5c68a264c1,
0x35d11cf9ec63d560028f7a9e463e4a5781f0b26d35c007d5f24d51123a12a3de40c24a170007f862,
0x14dc9437130dd676d086938f0b5427171563926e3ae120e89f57a8a2659035cc1534370032804e8a,
0x64a8f52d4d24c875a8370023a2c45c0022b8ca108b8c21e6298b6056ada88cf291a8cf7403451d48,
0xddcf736d4b7c5c6a1188ff2948a9e12a9f8f96b8021482c345229c72408436b6c4c41c95242fde2,
0x24e9fa5da83863a0a212a369c74021851e2a3d4b534c428d902c4000420ba7093000710e561ce19e,
0x8021474064c95fc1c1357aa902fc002c4ff6a23f48a968021408a17788cd64a8f64d4b21cb10022a,
0x7aa83438700010d2c4bf8a893a7da8c7e3a1c1d07a911a40b100026104ffa5da804a3f4884a8fa60,
0xa5c386a1bec7c2884a171128d0c06408614921fc1c1e264a8f52db61ea138660116e23110001c135,
0x98413fe976a0128fd22982008503019325921fc05c70929e25719252db621e13110008a893a729f,
0x5714b1c135439e62d99211000788d12416a1c00073c44796129802804a97110002c5d4726d874c44,
0x6a1d4724b48fe9ea5ad808a1285dd3794301929c09c41100f00f035a2af00c5fc97e4804c1799a4a,
0xa7a96b602284a1774c64a7027104f00f035a2af00c5fc97d3504de299a8f1c1272400011240b8338,
0x9205a2c4003fc266a2978fe9ea59220482285e008503c78a66a3c7049cb100240b83386a1d42d23f,
0x6e16262f06c3b09c370b110007c90d751c9b61d32c62a24e9fa5da86f82884a86a35960c1a008507,
0x8ad6b736d4b7c4449518192126a2409802873c12a5c44001ab111ee7d49073cb14450b8628f7a8f6,
0x6a0472fc00495ab2423fca6038b5cf1a8ff3321793a4f218129dcb1001a8ab4ff8b5b180ecf24000,
0x3040019d4c939673c1b42c4002fd252c5abb5090734678ff2930a2d1a8cc938900012929967ca5b1,
0xa283556800649b621e13558004d5f579992a3d0e52cb6390003327785c1208a8935c00219b4938f0,
0x10027389e50c0b1b5053305674a4e4569e2a3d5e7b9f55d5276d88784c440015652d5e00211bc0f0,
0x28f6494d52db6310a384e195c45816e4c16c005859e11090903386a0b48ee3e4623fbb1ab80e2d,
0x67b2c519aba34ff8a82929e1255c218506c2a16b24e9fa5db1386cfa71fc0e2e84905b789e64d437,
0x16c004d5e6a3d2b438cda0d697423e6784a110000de35ac4446eda6c87358f6401e50d73ddcc4d65,
0x78a8f52cd11c16abe29e67844002aa08a1285de516c38addc9436e0335cf5a44a6784a002eca71d3,
0x7c1355d5e216c0073c26aad22a5c2284a1780214049e51903c7f266111ee7d5f04d5757884400044,
0x4389079cb63727e1100078a8f52c9021cd185d66be02267a9624c005aa13be1a467a9e240007b9f5,
0x28c0052d2b4389079cb63727e24c00112e0751c9b62b7568b41023e7f0e21905b24d3579a8f52d2b,
0x8a1721dc076cf0515222ccf6802144c1fc28c00be17a2a00067a9608a173c0cd6c83641e8a38031,
0x3d98e5553e2f87000211bc0f0a28362cc0028de64d5117f1e4934a300093779752a19e28e9664d96,
0x73e83489144c0f811000724a328c00788a867a9ea582285cf00f1b20da8a0c65f04e661c14b515de,
0x24087128008ad6b736df1284109c442df27b023eb6040389d379430190b37f05b1c1357989328ee0,
0x16e8f52d2b240dc129e79f85b00327b023b8f89309dde2cd75129453d9894f9297f1352884916c00,
0x7f13524c0052d2b4391179cc879a1285a6f1bdb459dfe7f26da01cd73edfb8060751901c0002a1a0,
0x3db06c270a6b5a74f870001ea5b89359dbd30720225e7add0d72493001fe4a4e662db49acf0845e6,
0x124a2124001c05b797134352b7268fadf278f8403885b0007077893c9ec08ee3e100e27990b86322,
0x16339a24e203c31a284900040addc91614d1600077a8f5d7278f84a7a26f6d1b259d454a4f65553e,
0x85af03c03c8082144e8a6d0369fdd0b01cd56ad8128001254b2404a344dc85d7559a79be0290899e,
0x80e058a62d1044a125ee7d5f05b975789118609342dc169f278ed3e6b4370005b125e21240084614,
0x8f9ac38ad4798c114d674d5291100046d26cb9c577e22898376bdeb8d721ab6b16a1188fdab11329,
0x585a38c9cd73ed4ac1ea4450e320b65c51c28849001ef595a38ca9e735cf6791e726b00e4b41023b,
0x68e32736d4a3d1143939320a264049001ee110495d444000ec37c4a001c9125ce6b23bac03812400,
0x470a2110000e4b33883038031a280f0da889bc469319a11135125e60c400739ac8eeb00e05800161,
0x889df441dc9304606e1285e880f00f9968a32de67828f5d4444391f23ca2c1b0ac24310007c2d971,
0x7262416161681a346632a79cd73dd5b52d8ac0381023b8f8c114c2759c31426e11e1df0c4004a431,
0x124000c525461a88ea3d901ac2fc4742434172d9741310c4006acff6a23f4772980e058a44a4c51e,
0x74d96682b07f1db46515800e00c01f9b45c0022277c496a11d736e1af9ac16c008ea3d6b2d974131,
0x171a88ea3d6b10911c34170004623f4744a6adfe7353147abe725ac09d61426d4b61a350e2c0e55a,
0x48a003803084a6d0882e8eeab07c40ac08f0023a8f6403fc4773c266ac34a5d2504864980700005b,
0x48a5f80093000ec479c9160900016168e2c680706a1188fd1d129fe7353147943466d8725d3659db,
0x7a98f66ce628c004454d7b0a563ca50028f649117b0a30023f4744a74d3147943465c965a4c76c46,
0x981c5679be7417665abd3424e0f8ebcf4a37b8b65d4b30c4007a9ec444b60016e62ce62cc0028ca5,
0x77da0441dc24da83863a8f6403fc4773c266adb1a5d2503c6484a16aa29b06de10e24c7240a47ae8,
0x741766594eaf4d07364eb503e3af3d2d8a37b9752cc3e001b5104318ad6b170905848f88a2768e2c,
0x8021434dfc0f8008ea3d900ff11dcf099aba5c814951803c6484a166c69b06de1931c9479c5679be,
0xabe0209ccba228a03c5c0016b0f9a84623f4769e74d9e4c51e50dc989196931db06d5d849224fc64,
0xf85c900ff2fdab4943e001a84623f47729a79ab80e05735d373d9e26ee0726249304606c1957617,
0x270981fa5ce003c3aa281f001755998fbe6febf093000bfca5256a1ab3fc8f0022289ddf441dc,
0x16168e2c8ca5e6803e0e73873c8f5ac706a1188fe9e489ab67a00479197241f8eeaf0b81992027,
0xad818156975a40867a9e020004c51eb61c9891d393017066af09a4e34169659a38b1c09781f4643e,
0x726249301b5761285c64340d3be0a168e2cc8808001c56beb61556968d9ea783e000390f9c56beb7,
0xe62206d5d84a17190d0659c076d22802147f0d3be13f8b1a30200073d22802147f1e1022220f91e,
0x808f61c135555f23458228c004a4b859c70001a317232170008ad6b73408b81d472624b62b0931d3,
0x479c56bc3eafeb678616156c7c6dea599627befe60afc3a18b65dbd17000ac24c06d5d85f1b264d0,
0x7861485a32062f00843068ef8a2a4a531676d2680ae215731b799ec5985c0022289c5cbe2fa28dc9,
0x509c032c0085830934a3c6dea791662f800799ec598a30005c0e6b07251eb81c56bc3e73467afeb6,
0x6ac08ca60381629171cf8c9a3be0cb78616080a391e4dc6dc97911e599af7aabf020000f96936d19,
0x1291be1259c206f5b1ab6bf7151eb79c9891cd930179295cc6f1e7b93956cf4170006a1188fd1d,
0x19212858eb785b23811937cdb5a408001c56bead380004c51eb7943725cd65a4c43dbd065fcb30df,
0x91c30170003b1ac8ed1e73878251df09c0009deb441dc79c088f6401e4ff099cf6ac81495181716b,
0x4e55b3d0810022b5adcd16d1d6a0e18f6403802673d314790f72624930170664e341966f6cc7f216,
0xca6057363233da3be1475a4be784810023a1e547735cf4752843e02b31bd23a120c24a5731bc79ee,
0xca605735e18c8cf68ef8740beb643e0013147ad9726240e64cac017066af09a4e340816a1188fd1d,
0x7ebe020008e8470d081001c567a9e6a23aab434170007ad10b85dc170816bce0afda84623f4743e,
0x7c000c63509c080f96168e2c8ca5e6805b0e73873c5c47919724816a1188fd1dca5226adcd5ae00,
0x7f0d30c400585656ecec6b0908ee3d8d57f479a8725ce4623f1e1b480ddf5ad107f9dc7866991c2e,
0x6c9834645a0f8006ecec6b23d47aaf6a1c973a244623f4764c1e2037349e06e125aebe5086480214,
0x1a84623f476aa7f9cdb62e174c2284a9c190a3c6ddec270ac2f0c399556118e194c41cd419a5db,
0x4c51e726249303e8ea40b79cf7351d4a0e1a7010a5c5c16d472f9e15a45a359190f800190288485c,
0x37c004623f80c650016b0f9af382bf6a11daa9cdb842284a1728ccdc6d837a9bd59962600e60f800,
0x891289301737c5b51cbe7856916919359b23ae1228c30c6e4a57008001291be1259c206f6475ede1,
0x4a1296c56707c000dc088aa2d68ef830b0607db58d5eb441dc79c310f8656a23a900e0b791e735c9,
0xb65e3919e1428f54d06f848a32643144527788d15a81f001f43d9970c4008ea401e54773dcd12729,
0x8220c0dc006d5e98d6b8afeae7301f6a1188fd1dca4658b605734670623233e4e68ef851c15808cb,
0x224530dec77b1e0859755b9e22883ec913ea04f6124001823b0a87363a516f03e001357c95f525c1,
0x769d373ddcabb381c0be219b42264e3c25e124490016716c37809fc844be001ec781752cc5b001b4,
0x2c77b1e0859755b9e27903ec90cb001292f8376d2c784a164a82a0be4930800585a368232429cd,
0x918df001a368232979d30b8c259c8693a4a78ccbcc8cf7cb2f7912734473654df000b644566790cf,
0x16d29680370c40042934682f81be1285d69b1c1578c999183144527788d15a831001dc37d6978de1,
0x735cfaf9acce2d90e499001e37864612400125bb3b1ac7323b50ab3ab8db0641814c3137cc159d7f,
0x8f6401e5ac73d61205a38aad923c31001a84623f47729196298b6050c4998c9a3585ac732be0c400,
0x47c44000a2c2971c2448c184800211852463c02d0d68a0b4008f6401e5ac73d6123e2a68c8f00031,
0x1b66c11c37c00788b37aa556d9b047099000381023e14cc159d290dde0120445d4b3110007a844,
0x6053305674a437780e2852160b42111000265757a8df9562884f3d21e0185e6f470220d448a2ce2,
0x12a298b5ab111616edac7317faceae304181100068da08ca9e429cf735da772ae12444ce2e56b2b3,
0x6a11819629701a04f5c5699617a5afad4310001f0c635111096b1ccaf81f0008f6a1188fd1dca465,
0x112767c1e84cc23001e01104400245b2b276c465001676c727aa00fa240e981e65d56a5f0ed11000,
0x7a5b2aba6f731cd79ed94a10f19602846177f01a35167939b109727a35ab08e29aa1a0be00fa240e,
0x1e670d6a8aa41123c00be17f6c4eab9645bb6a880a170d81a350eb4dc0fa240e9d9e87a91111000,
0x5fc4418e146c5e03aae5916edaa2027f2170d81a3513703e8901e60799755a97c3b444001a0cb22f,
0x3a9c518c0008d096edcc6a554acaae3fe8d8aa2d7146c485151ac4480e45324ea6c4230008fbe169,
0xcb22f01c469b00c0164904645809fc8440c001b123a173aa029148f001ab700ff8b603914c96c6ad,
0x2323de9ab947732d908c0018d25032d92048f001bb731a9ac8ffa362a7146c4851523d675fda0,
0x3842323de918d252fdbb731a9032b23fe8d8a9c51b1214546b1100c002ae7352843c651be178088f,
0x425bb731a965ab2a346b715210c40049554700230006417260a5c0a07c0007d230c63a9007973f29,
0x7f211852163c22a8b430a724d0401ea5e8d0901f000316b2d75841f68e2a494ff6ac310012308c1f,
0x8499e08a960c4008f64073c1f475cd76ab2501c507c00384316d5e948eae08db2731cd07ed943c65,
0x735da74eae659e90c44a4854336d615fe9caa9ac6d038afa6fb942285c3b07c004f55469ad758464,
0x8ed2150cdb5957faa9b408a1285c640c6149a0ad0ee69b9438110007f1e14d0310023507da84611d,
0x4f554715a65859e5e29673f380e6d919022848440004a585ac112be1100068d4367a9e128003b1ac,
0xaca8d1adc548479002d92046300118475c073540ac9c5128006a1188fd1d7f9cd769d3ab9967a444,
0x18c6417216a5c657a56111da08b2a504023002ae7350f195fc19400b646351de918c006edcc6a596,
0x11da38aa2c6c4ff099a016daba5d0a4940acc86485a7c98e7219460789622d8470012308c4a38479,
0x8ad6b07c448ea3d901cf08dac18c47475cd76ab2501c502000384477a6ae19616734644a04700161,
0xa582284864b1d0c0dc0c00001008038260dc5f18c671a0100b074680580871e2189226749c977c0c,
0xe2af06455659312edd27159e74249b8296b4498851cd08a127f1121900c002414894080214679fc,
0x2808aab07400ce0940e19eabe960642284a4c191c9546e07341600221892267240c315cf72b38,
0xc79ee77845534160016d585a38aa2c6810a7700c71c1673e4148a00851e17f01d8486427d4a0dc0c,
0x5800430167264c0662a68c09be25f34e1210c160011eb801d848d3be1a367a2a8b29f065a04fe4c,
0x5741b84a88c6c218528f7f1e24313507c0090520489cd72200851fc0586484822076abb8042726b0,
0x58007b1621b902610440024cac01b8883908c00545cdaeae0751c965a4cac0558a83988810026f7,
0x1c7441dc058c573c1f1921208a9608dc97291e6bd9ebe327c1844c6dea77a8f58b092cf0bc3b0d,
0x8610b6fc4500110479e7785af67af83af275a4440d4558ab1b041eaa21665881178a8a8610b6a81f,
0xc9c558a9cd6bda3042f8a20440444542938771e7924eb0a9b49b6ca7f81f001b23ade70ca4966933,
0x111549273cc4a001dc79e499700d11c0019212858290881a06e96aacc573dcaa681f749e965aae,
0x84e0c80447000290881aa229a04547bddfc85216800a3469fe11d0a6ca690b8ad9284a7d1e45e847,
0x5800749e9abb27735af44920484c573c9e6585550cd88aaf80404784a1728c4a7d1975ddbc39a18,
0x1688624899c907c4744151736e073e414881d84a00852c70c5fc431fe0dd356c9f278a5d2a1a0,
0x319cd316a744a44802147f01f00151736e0b09cf722414881d84a1738e00851a38aa2c7f10c3c41f,
0x7501f1921208a9611d1e6797938c0c000fe749e989d4051cc5a68470001f3f9d27a6274847d50147,
0x912a7aee00851cd7f11205800769c03c91246a44802147f01f00047a68f20580070c0c6d6af05970,
0x4ccf318000912f751c1f001705b4fe751d289de96c83951f270582284a171903b9b83a07d40315cf,
0x42dbf19400789e85986300112181bd702ca469fc85200180006588a9b9e707dfc85ac7129f457d53,
0x7816e121024ed597d0450004418d338610b6fc44001bd7005bb291a1160097c118b1a0be0634ce18,
0x30007a5b2c9eae6bdcd48520315ca1806484a16088433ac1ba5a9a79c65112f86822c8bc11115ec,
0x8a65d9c56a64885058000312648c1671e2189226749c911561b55a08b0380433873d20a7dda67940,
0x1233a8457f0310590c5945b7f9a06d25d05800912f70d045001fc0c53443135595f27f9e268199,
0x58005957f78db76d24d9a4ac1a00050d655fcad6ddb49a465000160c54359416002f711439b9460,
0x1c74c62189226abab372521500c5729961ac6005a148011a6adfe195231a1a08b22f974110d68a,
0x82277487965af7636005e51a50dab7f923195a01f400755d3480790022c8be5d0468a0d436aec65,
0x1cc0597478c7d0c641315cf91081751d289c390d2e505800bdd8d0e5caac0810021485a4d08430,
0x4e9d47347d50da38a99609dd5c7214905228007d002f85957f786166dca3aeb1b7a97e599623947d,
0x468a2b000751d289c390d2e5250006598d50d7923c007547988627481c77208062885001104991e,
0x3ac2e0d65ea2810046881100023d43be1c788624596aeacdc9784558a94042844041cf6a4eba2035,
0x1c71c621892ae069c9aad2173cd8111a08b22f19411a282c0ae4a11000be1655fde178db71124a,
0x11174635e35e5a08a62c8bcd50468a1c4d69282e2aa6d05800500ea73dca0d227ac0651082c92871,
0x725dc9307d001cc7a6bbae8381c40073dce500440007d73016192128582908885a6894658ac48da9,
0x1d0793be219052297a00851a3be1fc34d0c2b400848eb6c9384647d754749066d7f8ac0019623c5a,
0x4793a79db5751cdae8ac190ad6588f1f543be1c989119508a3721b2c6e6e7a9dea3cb52cc0c001d5,
0x4d5e2a3d27346137095664eaf154780011e7519623d4377d611e04405800031bb698161107144126,
0x849b44a878001a65b56177e22899a367a2a0e696ce02284a1773de527e414812280214735fcb510c,
0x735d51e4ef89ed82005162816000784793a059d4735d51e4ef89e4148ad880214145fc5d18a431e5,
0x71e261e0000591b6996db7ed5734384833873c16000781921208a96059a667961058004793a059d4,
0x735cf4800c000161e16d5d1a679612858221b47d75474216419b5fc7f90c0580065a9a2507d001df,
0x7313a1f4005b73877e220e46d001c36eddbb89ebb5ad50e0160000c7ac1670dbb5b6d51e038b7f38,
0xc556c5f4ee2b4005cc7e1fe94561ed7c5f34d8ac003096397139b0bc308f001665898039885001a6,
0x234843063681d8422cee510360005640d9d304005a8562b636804bf001645a18139cb5003162b314,
0x6108b19b0ac24569f00a2b314c556c234843b9442340003c363026e23dee2fde2860ac6c314c556c,
0x2356a2b6186ce6e22cac0d800346018d8ad000ad4500a1f27c23c562b000789e48624a6cdc16c26e,
0x54644a682e1c9dc2ecb89324972818318988531116f12ccb1bc18857ab270f6172843b2d7160daa6,
0x7a885be1a38b1a04fc8b0016d587381b4390e22289ee2b66af68e2a8b1d474931740550665e6810d,
0xbe5f263012cefcbfb002b000a3d759e5ee7e95b536373e498000392e22222c5b575ca9308d0031b,
0x10ceb97f259f91aa984e3f4358858e4b5de2fc0016c8588a26be2f968e2a97819155962ec729243a,
0x778ac002f868e2a8b25e0645568196740bb912490be147f0bf5d47688a260ea5f260bf001e678a12,
0x30659962c370b39b09611ee65da38aa7515856001ec2b30e2ff0659962c370b39b097b9e08995b,
0x58b09c3b0dc2cbf002f9ccafbbf5ec5bafe2b000715dc2373b2b31b22deac3856be1a38b1a04fc8d,
0x6000236c4b15ca38da38aa2c978186802e2b3062ff1b7a966589e439a4a61066060007b1e016d66,
0xf6170ee6e6c90a4e1dc6d049215f065d772a0e6234005453a441af79f27061d45c2d9715c90e6b7
]

private def ch_3_2 : List Nat := [
0xb103d85d47319ca912a738e00851a38aa5e064150aa490300071d3189196b65c950ef851d21a688a,
0xac1ca48140c75d405800032be73520315cf0587d0d9ebb89b5abc187a7276bc8d5c1d47484789d21,
0xd800751706984445ab01c57f629a08a62c72810482973bcd665818001b55b57f629a6111a38aa2c,
0x99c9611ef9beefdbf9855b9f006000c18857c1e84b9333208f77a5b37c47001a611140ac0717298a,
0x25c918553c6e07d00016060365b5703f9e974a2189d1650121c9db2315cf9beb079c33728e36822f,
0xc18857c1e84cde0c248fc287a2893c23400be1a08b22f97667045fe9251aa76008500766abda4495,
0x234915fed66819e8b1cf0429f234007a5afc9c9100140485cf16b387a48a6caae9b9cd79c33b287d,
0x48471afabb168d81ad7f6822c8bc650468a0b0350ae4d9be4a0cc1a84a49191dc4d2f67f01a002e2,
0x1e5d272596069b55fda350e2a71455af418001230688d53dca6822c5001067a9f0680069844731a9,
0x422156cc8d002f90681a001925d5ee1ac007ab03a9302c02fcc990e535f206800061c71e22189226,
0x851fc7850c0688b4d524788ad64c1a001e61adeaa930a06b065a887470ce23604bbdeec270706800,
0x449967f214742f0802a7234006d57fba2d6425a367a2a73c1d84a17a5a9f90520488643c0d073600,
0xb7ddf889cdac520315cfac338729afc9ec92369667af8215ea7c14b56d4d3e41a0002284a17190cd,
0x6981a059705b6df2ddcd481cfac1ca38c8d216f9bed752cc1a001ea7c14b56d4d3e48d001c506926,
0x489cd802beb7ed80761285db51e4205fd96921a38aa2c3405a68107058000597046da6058004790d,
0xc1127f214bc24d8015c46913129d07d54d52cc83e5904eca2060000601a75016726b073dce90520,
0x7c14d52cf91e89c6381a00085be6fb5d4b307400715df88a26b26b10621298022a5a9a0381a00064,
0xa687dc188518df04cde01208f4f07a0800046d26b7dcd480c573ddbac2d6729afc9c1ab0ce3075ea,
0x817038dd289da08be9d99c0e25a9ab883b08a170300071c7820ecab8a00851fc448648482206e96,
0xb88160022b5ac0c8d4386dc1670dbb069da480c573ddbac2d6728917a516487276c9c09bd1a0cde7,
0xa0327aba6b74a275a43379c477941a001bb5c0fe5b5d289d16485e96f5c046a053de4451eea4a4fc,
0x3c2119b9fc79d34080008d4386dc368e205cf2298b51a682f8369fe332115fd79939fc7a5b2634d8,
0xc51a80dfe8a4686804700244114940c0001c5e96c9eb73f27ae8209104551e27748200033c8b441,
0x6822c8bc1004496a2a629b02c03405b372b0e006abc48000592764aa26b3b6c1701649014000c205,
0x29de584822121b7abc5a635d225227910ca816a7068005e4572762a6822fcac9601a6c168005fd8a,
0xbaa38735cfaec5a0020580d1a120008a62d6805738c20001a673116486be6a529068203a97478c47,
0x581a5c0fe5b6c374a27459e96c8b4c9c20122440d2356dc5a4a6e21417938c16001a01426714000,
0xd83c34a7f140008d4386ddb55b5745fda67303668e2a486be3752946a338e277332112583106800,
0x928540d800250c6912a7814680022a978571c98d190005fd8a68e2a8b0dd15da0abd0a0e04178611,
0x58005b574699cc78d21af9291a18d5e5a38a8da37457abeb30e1b70d8508cde525a1698ca90b912,
0x1510a449e5258a998c360003c34a7f06800059c3068366d4917a521ae9cc5c1d231a2751e44a9e05,
0x8c689b6c650d4072ae6e9b03301405001a38aa2c368dd15da050aafacdb71045872a3306a11939e1,
0xa443a2805abee4276240d22708eb01949a1082c44a4a15005000386deb0aeef1728592743488a27,
0x5d1e30d9166a5a08a62c8bc4804011910058d4386deb08e1ca01400016127948111ef1cdc0500022,
0x486cd258700c016001ceac07022512430546d24a974aa05800059d45c1bb699cc7398daf8715e529,
0x46aa7682f86d03abc2fa9bafb18efd2d9635f81600179274578922a8b5a08bc480264c0189a9b016,
0x31916080005b574699cc78ebeae816191a35e58d750684841600116b9016635d2252279120512229,
0xe231ce1cf05800015676de35abc205b4166ec05000917a6ba73170751d289d2151e4481448a9c20,
0xb24450d129b6423002e248ed5682290e1b71233829845181c5b26bd27420001c36ed23586d5701a0,
0xee7f0d8000e1b71073859dcf16c1a84617cc88508c487f0be9fd2918ed92db2751c3dce43000244,
0xce1cf0d8b67a9f27a1270f2490a8bc845952b4230003abc27f2a43c0032751ea7ce43abc03d85ca9,
0xb1f320d8360003a0be6a108009366833df27a0ad59a75654730d80059c5b08f32120be21529b64b4,
0x92a4e32cd2cc9357c8ad5255f5a8f640d2711c007f836b64c27f2028444200042a9e4951c2a84616,
0xb685007d472e2d9ce0a607c0021a4a938cbcc8cf7c8adcbd957907349c5000042b694cafaba4a486,
0x57c7d00331b1f328610ba15c11c0000dd1232c679286800211858d2b1c37190002e0a6ce05900244,
0x9b83b22400164641a20285e4e3ac67cf47d7b1e01ad6e1b8a20fa1b45e75684810004a8610b7d1c1,
0x191120aa0285e4910ceb0be6acf4b61f46b7816e0fa37a05fd1f400c9eba206d951ea7ce43a0f617,
0x2385984a17afad9b1cd20db3223614936f00782ba281e0002a9243a04e6e9e27ccf5063713223400,
0xce2e5b66c7349cf0d3328cea7236f007c007159eaf6a027419154309782e08db411c1f120891407d,
0x1082a9242f0c081ae8501f41f002beb64682d03a80a17ce26e97dcfcf4131c0300008e2e05984a17,
0x73c34912a7bc03a7f27fcf5118610b7d1c16c1590d800180be0c0006ddb4abe5e274190b81f18064,
0x6addc1241e50c1f59c36275ca282afacc6019041069fc9391219c1e0005bcc8850c129b64b4ce2e5,
0xc0001807d1405330820001675fd291820512229469a04283007c005842068e2a8b0da375a04690a,
0x81291be1285ec7cc83642c30080007c8adcbd95788739352779036000b6446181ae757d1c11cd9c,
0x121a302411912e492432036646d03546a8a1b009001164e10a279b477049595a350e2a8b25e3682e,
0x3b4470006c2e465a282b0d42c9366e18c35002f8665a30c800445337d030001dc12565682298b22f,
0x7bde29197e0562a7a006970350022c8bc110c835469b49744778a140868a0ac2c93435001665a97c,
0x2435181341222980a11682f87f17b11def7897e2d809001292986f84a17b1c300d5a0be17b11de3,
0x8a62d80a11682f836a4e7f17b11cd87bd8265d773a01e00016079a673121afaaeacc9d07db7081a9,
0x18000ac2c9342b002f8c181f7c1eec396658b097bf0b5ef0d0800065d776f0e88701f000454d048,
0x23a12b1c30081a08a62c8be5d1203268c11b892911de2850210ae8a6ac1c8c69d919cd01ada9b007,
0x34b3211c364461842df4791c19359c4c82a30e49070006c9a08b22f990460440d9240d0010a6c81e,
0x10a44115474a6d9018006c80d9b9692280d0017b035164e09e68d438aa2c6d25e374eb84a170bac7,
0x8620c0bde28656a8101c001b76f6af2e806771e71241c035164e09e6d26e2308a5a5a38aa2c9782e,
0x7929b6434910488a7322141c7c14907000114be078000d244814488b6a736ef00e9699b9a36ce5e,
0x68c45b892907000be14f2145b7c03007de83ac1e001dc79c490340d001164e10a6d5dc79cba1245b,
0x9245e948727ab9cc01967071c348dc046a053deca7594f8c5a001800071b20341e682298b048,
0x7301c000917a5b5486ae48c0d732e24a45a4d2027f2110340070dbb05ae248de94a5c01691a81409,
0x1ad93559ea470a220971ce47707c00c18857a81e7830923f0a1e8a24701e0003714c4a07800426be,
0xdd9e01cb1782e5af6ae3889d01400699ccb9543abab32741ecc876a641f852160b4210780038899,
0x59c090357f07129bda05122298b51a680da105ab48d0a7704907b3873c629dc1a84617029fc93d12,
0x4780a67a4f01c00892267240a47a4f6780700057152b301800015c71e22189226749c901a350e1b7,
0x24004991068c908a9dcce109368dd105cf29a389de3306a1185e4e7f27f0cc0705e4c925c904e22,
0x19c1c0000777e22ac529029cf1aa38814488a62d469a0024070033820da6028009de3335c9667919,
0x73512062167f0090001c6ed6d5840701c005fc075b58a6991b4e91e68e2a160da374417281a93806,
0x435e79bdb206009be2fa53f06215ea7c17752efe1eafc23c0900238b3dca06000814488b51a36809,
0x742441222d15c1938c1d7a9f052d4d6d8871e8f96389c930157761b01c00715df88a26adeb172529,
0x15e2a68c090018d7511e698b738c8b075ec024008d4386dd6701db546d26699afb7f2702570b0dd4,
0x2169371e571ee5355b3ec1c0014c14ebeb81cf9fc3c10c3f84aa792b1e7415c7ba900600002579,
0xba4c7251e6bd9e71727b26a022dec16e2289885be4185441c7842a9243a0bc982cf01bf300bf818,
0x77018be306215f07b19722f1bc9daf479c9891dec1f09c2b0b39b0c0240068e2a978da3745706427,
0x8e5b87ea15070007bafc63efe07800bcad419c1c0002e18a5ece038060007ad26441c36d5e7abc09,
0x2d8851aef90796e2cce615d9b4c9b886e511b84ead24906c1b0001c22dec2146bbe5e20796e3999b,
0xc2c7c30f0c451e2070000e041ce1cf8cc1a84617939e1071fc9fc33cf41bba1c98924c05c1b0008b,
0x8573a487e1fd045601c00314c556c210e9ab021001ed7c5604d9f308000788ad5a81f0030923f0a,
0xba14c0e62289ef216c2312332c6cbb1c9d0c1885927390bc4d8503d85ca10ec1c7b81f861b39b820,
0x368dd09da04681806eaf9785706455c464cc49c94799e716a00708b7b085be41e2cd7505800c9ed4,
0xf11e536a7740f93119c06c001041a55a117881b000851aef92cc1e0600049910059dc5fda38aa2c,
0x6419c725015341b000dd06c1b000851ae3066d8f3981c000b67a9f27a12706eafb541968e4c979c9,
0x51dc99124c814488b417066a793aaf0e81a05c002d9ea7c92706e2a8b5a31211bb5644715d01e948,
0xb7da38a8572f6af07c00b5147532444b2027f211070007b1f524d9b63ce606c00773135401c06ee8,
0xb541968e4c97815846172a4439fc2000085be41e5b975398b366db88620c789f684647934524b05f,
0x435c906c1c07cb67a9e849c208aa2d68c4846e447154805c00374206d84121c1a8461378820002af,
0x39912040128b1fc2a63998df827d0b060002d9ea7c9e25781f000fa7251252244809fc8441b00017,
0x7a95ca3dde2164d929e25b8668628469017000dd1041a8461707c851ac18be5e215c1ead16e4a64f,
0x28005841770d1bb7ed5679c55301b436e8c4c188aa2d04048a26445204c276b44a4228491227c4a,
0x6291b4e91e68e2a368dd15eaf160417281a93867018060001677e22898b4029cf1886a05da67391e,
0x7244820eb0179df0e6f7028005b5bb6991b479d46357915e2a68c09001672d7160240a5b5bb6997f,
0x44413c89de9f1620f8170010d429c977e229301c05611938a92192c058006eda646d1e4c4278b5ce,
0x8598f238a94494c21abe92aa45701800017936f0572a79251149dd02f1f240d9c060000a9e29250b,
0xb52e8530b85441a001dfc4c6d88a262d2e8061ec2d9ea7c9275349c3e4c4638180006b061f579a12,
0xa90a55b9ee07800ccb1b9d56640c737918e9364a7789c7883f21ada453252b81c001ec7ab1b06c00,
0x931c94799e716a00601a06c1c07a16c79e67b89305800784a91ac9f849e22391253086afae0929e4,
0xab3d1ae4904e227816e0f81300275a06377e01a000b404f38cc5cf04c00c79e67b89306000059dc,
0x5c00ccb1b599627924d9282a7883f21a4942e180f9510bdc2270b89aaf47f4180001884a163ade1,
0x7b0b67a9277c94d270f93118e05c0006813061dfc4e228986b05e111ce4dbc1e4a9d11741f234595,
0x4e809001dc931c94799ea8017b52e80e4b8889df54467928187b0130681300332c6c477901800017,
0xb55a38aa2c70e5e368dd15c19155a00b91a6d01604d0d429c977e22932480542f93aa751d48219c5,
0x65dbc3a21c04c00238eb6c9b452816001a38aa2c978da375a00602e46a4a6d03f9b8130000902961,
0x68e2a8b0b4376b7469c96d14d0689c06000479c99309e465426c88c9b8170001b04ef85ec47589ef,
0x479d46357915e2a68c13000a3c7af8be6fb07800770176bdc5c9c1b04ca379ac7c7af888a26a3dee,
0x38c1b911a38aa2c8165e369a0cc91a0b9666d1e49ba4a0fc180017915e2a68c180001807813c9daf,
0x58b0dbfb0bbf3090780068e2a8b25e368dd15c196802e46a4c0701c0001ec6c18635d4479a62ddd0,
0x5dc56bf2706f0e079a30722a8b2c7c7a26374197b9de46a4c6d1c90694d27005002f8be94fc1966,
0xc6319c680402f0fc40086ba3b8f5a8033293140501c066deaf025eb6f526441e705a1204c18029dc,
0xbe5e04011a2029096be01c009601585e4e2391219c86ae807001fc34a11018000040200e0983717,
0xabc19961dc428306c99a9b80a00126441b5772af15c1996009000888d6af15c1901cd201a1793a50,
0xabeb30e1ccce0110017f585d7030007ac0971c917a471892264c6ae7285b735124a6e2b65b5bc03a,
0x44150e43888aaf77c13429dc04c00ac338725a647815000570665804c0071c788910a729dc96019,
0x77ddcac6594a4090000c6801704c118d4150e00c0018a5b5d705c0015dcaabeb00e0160000a031a0,
0x6380d000911c49b5c0e3319a04580a0000a8d4386d6b07240971c781c40db89da4a512024000250d,
0x59c060580c024b00291e435a66bec438f276801d7a9f05340d8d44f7ac1b018006d6c352c9c1e8f9,
0x3654001c000040200e0983717c63190100b020052bf33755cf9009283a298b5cb8146936a3b87c07,
0x6d51b025a6176df098070023d90026024007ad26441b578407075a306e5e51e3e1d007000e35a4ec,
0x38deb215ac4401bae8070011b6beecc9c10a7d9ebe2fa38c85bec147c1ea6618c52d050280001e35,
0x8ec0d0007b6d6ec46c0c001eb20126431b568dfe38dac8eeba1d0b29a40a000078a80a6d5a38d6f8,
0x111d45c00e0001203a9f0300010026aec0a00007032359780a01c0000c0402c08014065ae1d1d061,
0x8d5b502a2d04413501163581260c07001a612c13001a06ca67048005c0fe75140044002d091aed40,
0xb1da3be05622f0e01c008d5b5499dfac6591700e001d71451b698e0028003c8077a40e8ee3e51c0c,
0x48a98735c8802140340771c0ab61d44c5d84bee06bcb7715dc039eb49ae106db51702884a5eada59,
0xa7cc70400f8b00a00001008038260dc5f18c671a0100b020052bc065ae1d754e11e5008862790520,
0x6991b0280000e0983404020052bc06875d53850048a3d900098b4a40928d02400b61614c59e7423e,
0x489cd722008500d01c09028f205d6d5d1a67854046d106b23b796121ecde9798368c010000a75c51,
0x76974430317f9e59b40200001008038260dc5f180100b020052bc065ae1d754e11e5008862790520,
0x9807b8f80c00400008038260dc5c0402c052bc065ae1d754e11e6219052048a988021403407005c7,
0x38260dc5c0402c08014af0196b875d53847988627481c801c0171c17008801d635
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1246 68 0x7800000000014ed00000000002dfe00000000006ffc20000000830820820000400000002040040041154444444400500004504004044444004151551d44444384039003e483e0000000000000000000000000000400000880088800888080088008888008888008008008998881280500492000000000000000000000010000000440000000448c080000004000c00000000400040000c0408c00481c401c804f841f00000000000000000000000000000000000000000002020000000046420000000200020060440020c024024300000000011110114d180001084500000000010111114d18000000000000041925400000001101040000000002022202c92a020089008044800400010432333233300208a8820d9999999180410410412aaaaa2aa8165841145bbbbbbbba8888888861821825945165d6dc6fefffe311111101cb2cb0c30c368b2cb0db28b2c9775775777777000000000000000000004000000000006000000000000000000000004000000100100000000000004000000100800000000145004140144164b1111452414508ba898abbbb2b13133a2203232202003a0280202b21000100222b000222383101011127a3217224732032200382803aa3301020a3310021b3a0222bb30010019100007dfbfff5fe6f1f3fafe3a7
      ((Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 124, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_3 = true := by
  decide +kernel

private def ch_4_0 : List Nat := [
0x4813560e0b83890b780054a0a645a96b11d4dd9b6796bb7800775f06a5ac47d3766da48696b67add,
0xb7800b26bdb28e3afac0b315c645174d58382e0e242df002deb26bdb28e3afac0b315c5ad9167917,
0x60e0b112de001a40ba9dacdbdb80006a5ac47d3766da48696b67adf002de869a4482df829a96b137,
0x47edd002c9af6caafaccb02e1002de85434b7e0ab26bdb28e3afac0b316bb821a8799e4dcc245d35,
0x87a8703848935120a02979db5902e3002bdafecbb02ccb880044a406d6de002ddb795eb860a66d9d,
0x138538bae50021c579d7b851a4895263dd58319d14e12b8ae36443c4765b138378bae4002150d2e0,
0x845d7302129e00e57c006461f45d1d75d8f7560c4883cb965b0dd53002d6b5ed854d5f590eb3ac00,
0x54c00b85521ead675dde54e15b821e57d530021f010c26461e856e0b580048a2175d64000c287d17,
0xb821a56ab367ad6002dd591538715eb91d7675de54c00b7d535707ab59d77791a7560860ed4b54eb,
0x8498f7560c636d66443c96c377aae549c9c22201a404a08e4f9f02a0ac70122401c0008569d0d1bd,
0x1d777a0f7560883183b5152b558d63cebb59910f12796ee50de400021c579d7b86e2675de83d52,
0x348bc86a1e9d43211043a79156f59e56a400019d829e31c24031c7000152572e1b600063591b5ad7,
0x1a578dd7451d37aa409000086a1e0ca9e6f55aacd9eb7400836117558f8220c0f25b1ca2b13927,
0x451d37aadf66d272205780690320239f2400020d849d563e0c1203c9f25b0842386c2da722b07edf,
0xb5ed61c2dd69120901598299b665a543ea3871cd79de96f42b7469e9f03286e7f0847000240871d7,
0x3aceb002e1b8870902a375c047899d1c000779f1676a3001598299b6750f7c5e2735e7746400018d,
0x11a0993678050281b443a3a4645459164001f0ca1327893c430a871919b76e62d42db590000b52d5,
0x480905184a950346feb3900006a5a586a1e67859636d6b7459001f1789cc839d7729f3901251e0c5,
0x7fda67d1fc54ed81c15e3aec9af4e35ac59901dd7780475c590018db5ed6836dd63d8382e0e690bc,
0x2b69eacdbd2b400745cd79d53002468f9b738c00775de011d7010006a1f96999a7d070001f66a1f9,
0x879c87cdca059e50a95338dad2b6151f12531446826780500ca3821082722b4001e03249c7c13253,
0x53df07cda7059e50a87138cad001f1a8da95796b000ad871f075cad001a969de247d0f731d7839a5,
0x49d6b001aab3199704e26d29b53499491458583e82dc938c000116b2b55c6a99db31e2704e26d1d7,
0x7780049c782e8468560982e9d0d00c6f676acdcc679ad662b7a6c14056738a41c7a81177400314ca,
0x650fd8d4ea0012451501b5000610911163591800705b40fd45900000581c9ce3e00037051ea9cc1c,
0x1f21593c780c871a79bd0beb39525c679ad66183032ada6e7677a090f8074ee4091ad46e9615b8ea,
0x85d61725cb6e9e9425b64ec00835e360e0e730fd001a969d1f43da56061a878e35718d5ae787744c,
0x7054031e21534972669b778006447c855dd00182725df5ac004ed24859c94ec006d2cc57191855c0,
0x5845a86dba7968e314ba058178a5b00450b8ba3834dde0016b431de571dd435403c5de002cc384e2,
0x701616e9e57a43d6da4eb55d02aa17b58007a10960ad5001cc4edde6d2cc57191776159350d7015b,
0x5ad0c4914031ddd572cc384e27054d100999da9b605984dc400010d500f1500006d2cc571918564d,
0xb0499b0d4d5d0e4390006160b60d6b83d1a431a938d40571dd3a8003a8fd6160982cdb60e1377ad6,
0xacd9e6b598a6ce47793e5b96c6d9e78b5d06e1dfab98639000648ef77d19759e66d9d079dde001c1,
0x518f25b00053d3f3c93f001835ae0d4690a4950c6a5a538e1a8784c5707c6361593c320a871a79bd,
0x390003a8e48220b611df7adc79644c49d2569de37616c53d3f385d4571e663dce930e4001c44090b,
0x46881821a58798d724327fa9e6f96c001ba6d9e93a8003912449a167260b839c55143e2429b48198,
0x20d469256961e6344c0ca4fa78716f96e649e8799fe75a13000ea585bc70215971916398f79a0d,
0x662d70001003a1e93c340ba9eab800585c08559184d8363e0e932541309349de869d9278d6e73e13,
0x496e60018582ed64ed3b0018382e0e616d7b6123b90001307c93edf00127518f2b60000f890a6d20,
0xc71307cb7d141c5ba586135b9bc3fe535b0004eee631edf489141c5ba84d6e5b0ef4593b002e4,
0x6460982e156a5a586a1e636d69369d0d1c06f55b586b3168ea1b19e6b68eaaed55244f369035e840,
0x705b453c9c534e4a6c99491455ae0b0f8400019825d3739000100e46d2cc5713b5b2e4b9a0f46985,
0x2b5aa829d7221ea451d34ec005d4e468291a359e6f537acd8d2b400b26bdb2abe2b44057acc384e2,
0x9fcd60dc3b8bad600213791ea73457566d6001d30de7f84c008360a63dd5830577aa5c0dd6c00034,
0x71735e9390008713b855915b1aa5d4e42b5a0a4432a359e482d69718f0be882b400b591475d7b,
0x5091c654ed79ad400084641e65b0005aed4430cf71db679a186413b0016c69d0f3915915dd37a8e4,
0xbe789d4310ade70e64e0400e8260b94c148a9b78dc4f48ed44ee5f986652113b001b46e9616f96c,
0x6361a8790fa6e930c9bdacd9e542d415d3b7a857001591c5e593c1603e7bb500015c7d335e59702a,
0x4a8da975de239000270571f2d4789f175cad0015e3ac970009c2b47c77615391e3885a725cbc,
0x701be6f110b58002e80e8a6d4001aa6961e2e93b526831040e8a53b00056316294ec0049de369ceb,
0x966d6b92e7ba2cb546cc16dc16d14d5150641800b549172e17ba00055561902e7001b671176b9000,
0xb31c16d1457ad8aadc0083e8363c07b521e2e2290c41096c7d791ea05a2e34e383b9b5ade378f889,
0x56e3985ee9ba1cb8410963dce932390020e93ad5742e90018a289e88e4917164e81dd08e400b2d51,
0x6f91051000ba1b6b9dc0511263c4f1001e77a42bba8006fae76d9b889ae8000b82ea1eadc00ade40,
0xd1bd1d6b343d98a6e8c144968260c678065403e48eab4ed0621c56ade29ba8f1512e78e4f1001c0,
0x8e02a6d6372e0006f47549d9185434acd98a6e8c1449601a0c679d55420f4ed06002233ad918569d,
0x644518569b0d198accb80029da4d91666114180041a8da7a9da4c1f0ca1e660959e4b84822935aae,
0x826116445130a1587a9ba582e661bdaccf100164634f175d1474de47a81605e2e2e209419bd1d527,
0x6eed7540b8002386c1b58a637ab82a8e4008795f57c006f47549d913089a8561ea6c2e662b34ec00,
0x674531e8f14ee8da79a06355f0ba15645253ad8f75dd58325c848370b1e47aa2e05e39358e544946,
0xa6c6d0d0969340d3918da79bdacd9e540f152683106d42b40026cc58a4f1002a37895339000390b8,
0x636b36629ba319e5d5aa82a0f1460c754b8000ad2e20a565a96a9a747d0f49eb7665a586a1e1e215,
0x43da063dcfa36572c4f1002a37c1d73900015d91854342e1d7565537450d43d8f73cb195cb800122,
0x8dcb8001bd2e08249cb80020a5659d6a914525755edcd19aea9f13b001d782959675aa54dd15d50d,
0x55db76d6264180048914635d3791ea05a2e2e28da75066801f645759e67c49d253c8e5ab90b0a9b5,
0xd8259d6d4002376ddb58aa43209d3446930028d681753950664451a5a3900127844f248d0bb5db0,
0xe55192e33aeb0019114615a6e8e0d198086b34827c0ba1eba83103a5b934280a657a4cd68ba2a,
0x870e415cf14ecb86745383e1263dd5832396f6d449e1120a2e74eeb419464bad76c1576ddb589840,
0x2e0007aa2e90822081b0a4a2c01cad000348565c0ec378b8570019a7d1f87ed9c6ce041015225cad,
0x75a758d0b95fb50005d67c3d40e879180b998a5639000070462c4ec00aae8e0f8f10003c0de5b,
0x63c57a3da28e5ea8b8ad372eb001d3450b8855bf540f1086d45d67c8e4f503a1e2402e4569566239,
0x8782ea559825539bb4008727c734109742a0ae28bb00049d2566c4e011e375dd58220c60d5284612,
0x138134462c6c2edbb0041c985bb0006a975adda948aec0000483eec63c7296c7200238378e59040e,
0x6359964615a5434bb800b26bdb28e1616cc011c16c8e266d4bbb40021615a38340f421a3da20822e,
0x25511bc0006a99b444b3592ee665d7159e28b19163496a52ef001a95d5a2a3c342ce152cc00489f1,
0x1b56e5e9bd000711c6442f3001e47aa2ebb20c356f20016457ed40b933a5598bc4006369da5475,
0x6f9b8586f7002f68d9b9bd1e59083d1f65bbd800bd5e57a82a3420c8a8d4bd8000f4dc96e2e1f6f5,
0x7aaf590af4bcee452d324410e4159531a34414000c43d79641bcd4b4c8ef41544441616eaf8001b2,
0x1ef296c7dbc8005d6f1636f0a76958b075660131591146e0f84ab72418f462f6bdef896c7db59e4,
0x756ec001d31f61c96d8f83c568b2f0590f957d1b0b998a5456001b03c22c46c13158ee83e124898f,
0xb998a54ba0003dbc856792428e0138b096bb21c2eab7879640b8f9a56b266096001d783e12bb20c,
0x8711b75cf945087000967a9d315a1c0d487848ba636f0ade958b1981051b904f015800590f957d1b,
0xbbc04646150d1bfa3da254105394564351163c4e21d8d2ea1c75dd5832122b63915800a76951d598,
0x8b83d04e2c1c9b08e04e0011121d141398d0bad48ba2a872877543509e5b95c360967513800bb552,
0x636f0a762c1d4134462e34072001aa3940483d8354a122158f8564da38340868f0801a138d0791ea,
0x82cdb1444e1c952b26cab31c16c8e252d9b0120f60c4e002ef216150120fa383460e8f688205d6f1,
0x7a828a3c7204c158ba8e080870022c8a1b00a638904de1c800011858260b36d8383c56002eb15a09,
0x60e08754870004e5715e25c87494eb755ca8204e0005669da944564adda58787811a158264d0d0d0,
0x570e1b31c16c8e252c96001d572a082e800871e231cad0018363e087561c1f04c950960000478e0d,
0xbe5c1f5ea348229cceb0020b83a592280e2400a9048a000e1b31c16c8e252ce5000ba870ad69c96,
0x46c8a3ae090803c416780ae28938131062e460cd23a73888000302f9ccb87a8d2414000367603a78,
0x4c2b8a0960019b396230021c888ad31c4c69da58798188d0f3955c1f2df63615a402a0ca95a7998,
0x45e2275d0a721d37aa235715e2221531c4c696df87a907c6590a8326058da3e9e3ae09089058ba78,
0xa82b8a0138b822376853ac0031d647c514a14bc8798d088328ba9504c958b0eb002c9af6ca21c96,
0x78d9941400871d774d0a451d5830fc5d5a2a3c342c2152e0fc001ea380888569008e793ae7c0424f,
0x59078879a52b4002595225ceb3f0c71f215590bc87832415d778cad6658da5496001f14518d74e95,
0x6c52815800138962b552572c9af6ca15a23138002b55e3f0ebb26bdb285688cad001dd31c7c85404,
0x60e0e10442538ad00152572c9af6ca38623396cc011c16c8e215a2c2620f60e0e1044253896001b0,
0x86e1e2f17b9fd751899e46c62002c9af6ca394e50000482ac9af6ca384e5b31c16c8e215a2c2620f,
0x43de254ceb00062644b33ad1f26d8d6669426c0049c62188002ceee3ac004758d6668ca543485432,
0x8b2286c2412a4d95e095000ad6a99b395593ac6226d912ce158b11f43c342558da5462001f06a5f1,
0x4a110718b3001c1b0573b0ca90002f0965726c009e00c9d89504c151068e90420bd22e5e0ce25400,
0xa4358a24e04c151068e460208ba2abdcfc2cef433978254003f14b4c8ef3f00071901499403f000,
0x7943d4a2e972c9500217ae06c61a474a0005ad0c414002ccfc499405ad01001c03a8a9584fc00095,
0xadc46776158260ba764d0d1bf60c281b68fa55a26611b254f0405b26faf756d618b5b6b5505719ba,
0x94eea6f2789b02f40400718ea40561b05b2b0d325d0ef319433bc006f932274ef5d1421dd0100191,
0x295743e0003bd6b491de4c943404f83bc006caf75ba2d6d9320013250cc15d2c361ac18196e71db6,
0x18d6049549c7c132df856900a8710ca8fa569e6899846c8a3bd05719ba3e10e6c9be58495000c6,
0xb56956610185ea7ae128305866c2344a000ba5cb404006a5a747d0f6961a878953ae310aadf8ccef,
0x8828c2f1a266127aa591855bf52c0047d1d309320016156dba796df49d91adc468560b934346fc3d,
0x29da78324a0004c98d52d2849cfd31cbc4509525400645dd855110d1bf7028f4a1a22a5280021a,
0xf64e404aa85d5200214834fd60d8f2fa0b839220340e1ea78a3c2e85690950b87a8220700b9cd4b,
0x254754a18d54a143f54b876840849500191118c28560b93621488346fdc0b55cca3da22a5616e9e5,
0xd02ea76951d59847d1b4ccf9548004760d3f47560d8f839221ea8fa79a20ba90950f824d1354800,
0x24da244cf825400645858560b934346fdc0b568f688a95cd616e85a796170f6e972d5c0015264615,
0x615478347c1318f95095001c62561b87952634bc57214834fd49c2160d8f83875a78341ea9095285,
0x341f1271d69e6342e86a1e52c7c00215970b8791bc6da6c861db751792f000255057ae0b61192,
0x856909525c2f0b80f1ea08c4c248106f1c63a89312d279ad61920be6c6748b18804d7415da2a3c4c,
0xaf6be3bc042544c645dd6161582c346fd83a3da23f16b5012410000851e38358363e0883a4c73c7c,
0x77e30760fa8844e0000100803771e0b66dab6edc16470101f97f602671f86cdf5138961895e25ec9,
0x8b228045e47a8ab139c0166d537dee649792a9d085c4e001b16d961164004156b6c5b6492cc5b992,
0x18961b01b47ed9a671f9188006e9e50f4df406172a86c939cc884c25f1923e9f7439b47edb218800,
0x67aab25c00585b1141e6649795f0ab2e6628a4c425800700ea586c06d1fb6699c7e495002d5415c0,
0x67915461303ecbc001a8671f62ac00b00501c19c799f9649794c4ab79d8c93ade4a1046f57baccd9,
0x8d4be00096b456e6f19296ddf799d833e248b82e4a0390be7e2f8007dae1b02c2b82cea1acf10ec3,
0x704ef25897188006d86c79e2d5f17a2a9b864948910d63bc00b32ceb3ed02f9b61b1e7ba9722a992,
0x2c9af6ca6160982ebe9341560c28468db13814188955ad24501dd2d8ab7e4bc1c19a7d0be14099,
0x798b9651722f00022d847b5df799d6749ea7b03d0ae529180725c007e1fb255b3491455ae0b0f896,
0x6f262311cb5fd7aae8ec3b000a1e290b8b94a17f5e9bd41ce8aacbe001616f25b0d43d7a81133e29,
0x7fd9a3bc002549a3b03f584976f0ef00209934db4698f2f2c06c5c1264501c1e665cbe0a43593a5b,
0x8243f585c06f097144003bda82adf87da8f8b19a689b17f5bf3c60936c512f11a63c51001f93bdf8,
0x699a01817441000b32ceb3ed0b45565656e3b4fd000ea6d9e94982a6e22d3bc005ad242f00014415,
0x7049641c00b26cb555587012449a166f9d2751eaa782e0e2753f5b27d1f87ee8d2f4ab059f98b9c5,
0x1f65b4691104a48c690013b2adf971496669f65b4691104a48c96001f4259a67d896001b2b0296,
0x7f4ab6fe8f68931aa869001c5711f97f4f4249083d00064d8b4d952001a36851f4c40061d9f01130,
0x72dc7965d403a9e7982e8698e6327896e4c4843d7a8bf9bcb841d5d25a96a3930548043d069669f9,
0x669f87ec952adb32f20b83ad751469001f97f4ab6fe8f2a5a225800701bc49126858bc8220b839be,
0x3f2be4100000402782d9b69f57f0f46a1a67e4f4001f6811b33d0000d0ef412bdaf869586c070496,
0x8b9d233e0c77d07640f15780047d6482a7b69c207c27f62d5c000a368e1f45e0a75507000ef49904,
0x661780015e47e2148964829599ed3169dd17c1ec640f162d8a0820c45eb673dd499975001a382865,
0x8302033e2e61c00561e66118a826805d0206027b4784767000155ec9998a752b661c008682ea56a9,
0x126410f84399c0018b45dcf61d10439442ccc65cdb528976470e76197c7a05561c00411b667187,
0x5d88f561e65dd84824d723c00154cf8257523c8f001ea8b82277400700fc556be3f0004410e3e19f,
0x4c5a7745e7aa9f061e1ba72b06719f6d8fc7748fa2e7b071e5036096e4155da8e5b08f00022795b9,
0xb22c5415266f1756dac67a5b923c00b1db9795ed0f590612099481571e8ead98b4c4045d40082959,
0x56090f80746e5e939982a827a565a0b8259e0aa0011f885225908fb25cc83abe72ac125917b0dc0,
0xbd0965cd76afac96e85b7960a0f4658ba2a2a91c50586815e87597a33a098303e41e922a80028a92,
0x62d178458325800b25588295e8246533e2e5780025955af896001e989c2a5d4004410e2cd9f700c6,
0x8a7325800819e674987000346fd784c08f68c0425ac857abeb06c3b16c76e5ed641848260b0568e,
0x6415586263af9848260b749c971db92a4370f0b85de53948831500f1091b4f598230af202959b87e,
0x2be21489648299273179939d15e400298af84660644af0018345d0d309c8890af000968569077587,
0x61c9600155afac12a6c36fe155d29012cc67751e61cbb86a1e6120982d300dc3c33e5371eb64c404,
0x7559c0022148964a2d59089e57445e54e66435cf5e400af6bf58ec1b0d63000965e5c085690641dd,
0x63e6a28c005e5a30120a670bb5d09d8758b41e0c87d170f1d774d8f9a1790021e57d288902fa1a75,
0xabca37d5e26558b50de3685790019c82959685cd43df5001d774d146700068ca628c04829e3835d3,
0x4c12871c2fada784c4313242b0124e1040e4f4af23a2148a81730af002c956055331794c21da3198,
0x8257720d79001ca731179d80c9e2863153d001bc6325c63979af980b06c35d0bb12e1a87a4f94c8a,
0x113d87e24308af001f57293d4693d0020a57e6075d9184a878440e7d400885225913d9ea813300d,
0x23c008569067ddd6d9872591c499413e0af556be602c12a6c35d0bb12e1a87a4f229306e57968ca6,
0x8b8b0475d35599b8ec5e1a1e52a80087d8b011e16a496001a258caf0d1bf5e13023da32a9b641096,
0x6e9104f400156627b266638550005510958154007964f0700b9e8af001f075d1a754ba8303b15c63,
0x55a7473d4193c2b938556d9ba440550000f02c109d941001599fdcf0f057084309d0af0ae4e155b6,
0x9a1cd2a8006a5af2a98b45d89156c9af5ca83842105cc5399276206108004f5d58303c15c212c030,
0x1560a31c7a301d583260084109d0550022125896000ba73122108042b58b8503c0ec578b8b00dd62,
0x7c24e62c3c9fc7a0005547d2259098730af5660a179cd69e3b4358b6253d154001080462d172a989,
0x86e1e25855838981080462d1772a0a849d71080047d225907a7291762c047c1a7260008295969dd1,
0xa083c085a369c0b93a72a3c0c0d24f0adf29d18915400705b215a2c04d7523e20a3d300d215a4032,
0xa20560009845d1d1547a82a8268da702e8f9fdf00d03c0858993e4e9c82b032741540075dd583212,
0x21e155308805675e1268da5a0df103288625d583277084560020a68da59fdf0084209de7b6240c,
0x1788f002834500c73689ba88f001d7849a3672837c514791ea036097342155a77625251a088a407a,
0x4f400bcd9f6d987585906311c2a8004948f745539390f0f2096840dabe7b661ada317b0b8dc79690,
0xa402a6e45e8a054420aa5e5614f5be70eaa23c006d9ba4bdeb431965e400585beaa9bb94c89af565,
0x1ea0a565a3695f023d899dc218260c036769ee8302dd154de743da1abd986b68c5ec2e370d4795ea,
0x2a8fdb2cb56096b8c1c63e0b5002662d5d62f116718f8602002d400561e660182641162a8004c21a,
0xf5e57aaaa2c5086d9ba51110431713ccb500161700aa6f944499d2641df42000089e50a85e5e561,
0x4c18b1587a1e80082a1275d080016448a0a565d154de74c59b69dcf939f00f209036769ecb5a41bf,
0x62c9800220a3d300ca1e1549862da97c055001d71ea20a3d300ca1e468557560c18c7a001a3591f1,
0x1e8006e9b64150c441445a0f3158001e855689a326130869a57c18b1588f1540047c982d5a745df0,
0x4987a23c988240d610459ede68c15d1905500021082749ec0c26000b2d583f48f0027f5702103274,
0x156150d1bfa3da268d784c1314891f592aa69d597c1d179d8b939170d43d2c5e56242a15961701be,
0x1e8004c21a3f58b6060d9da716940c08609a200d4f400011f0694fd0011f45d8b011f069c7a00108,
0xb26ca72acc1e9d74690a83d30881d3791ea68dcd7c56262d251a088a40550013d45c7a62c047c1a9,
0x7967b088b500215a39bf0f5e5540f18242a056284f40075d64469a372a121e8000d0328543200055,
0x8568e934150a04e138000f191939627453d00108565a34c52247e9c745539393d2d43c8250d0345e,
0x2153c5bf154008385586e1d4c032a3da21e8b5b26ca72acc46917138047c13269c4e001858253d,
0x5c5361ccf50007c0ba871f00046c904e5183d4b5000c01f2785882eb445c1a92839e2d5c5b65107c,
0x8de5b441b6e9e739db64bdcd1f000a1cf55898f2e2547a80b070229ccf5002d173ce79317263c45,
0xb26bdb29ccb32ce46922b3dca82da3282d00380d0118547614154b5662951f290298f53014b9d162,
0x64c648c0f70011e485383dcf5002089308a02c8c9f6784602f3529eaa9c35dc811fe664589135000,
0xe036819ec227942a6e45e8a17901d6123ebda3890350aa3dc452f1c63e2303d580350005c95d,
0x586304618c6629511c00088d7795ea0a9b917a285e4155868e5b0bc7189d2ed77a8a7d331d6b54d7,
0x574e764dec7ddcb35c0011d72574e7275932f1e67b0da11c0035e7ba2c8e11c1c7942a17a285e441,
0x3520982c47b2eceb3ed0b44e76d9725a92b304c6192659ec0f11c00af4473d4d7304c62f04700172,
0x21b874324c28f6887c8295968d314891fac29c7455379d9b69df011d0d179e507022a2c47001cf,
0x18a619524ac002b59b3dc001f0d4799ec77dd63d40060184a00d4002162f124821d4931e66387c,
0xb456e570007194b4e4ea586d16f1c058a5c63d4b001926292b54a1a5c8bb52c007a1cb8160031939,
0x2ca731cab3acfb414b5718a4ad529c18052c007addf71dd872e595c93a24810a1cb7905b05d5b6,
0x4591c3cdad000d46118a8260b5755b60990855190d049a3c9868d8700216490bc76e4c63d8e5c55c,
0x2209dda23e023796300a98700187571ad6028076e1e2ed7257593570000c80da3e8168ddb00136,
0xd0b2854b2001ad7d616490bc7ae083bdd4799f5001c64e4ef585c0a41872755d12cc693e300a9f5,
0x2c8002c9b6765e479eea5d572749d1a1db02ddef48a416bcde5ecb2001613d5ed7442a48a3068e8f,
0x3a961799bc702159716c8260c9fc8b2448176e534648d234007addf72dc72c9195ae08941d46d9e6,
0x860c432167508d000b27addf6d9e4748b2000ea6e9e57a0df2c800af54b8295973d5c7d4b271939,
0x6218a9de160860c750f500117475893dc8db26cb566ceb3ed0b44e75c96a2c92b6295286a773bcbb,
0x570006295b6f9908569d0b952000f55755b2f5be3ddd4859908569d0b94b0020c9f821626773dc00,
0x6fd785d4004311052d52859ce571889dc219fe6f0c823a41bf5e152002cf56d8e93105b26cbb32ce,
0x1264914b2f58e3de5c6f152561059500f0400b9c18907a0da25a37327b548006299056d7800034,
0x6213c7f000084a7851212ed725fdaa29c00b3d5d56d522ed16639dbb26cbb32ce548006084b951db,
0x9115200161799d48216bb248f52c005e15264dfc9dc2108ca74992452e6f29c00718a529ca700189,
0x8c02a0681896818001eb77d527b54b0a9248c0a2548003bdb62c9e77a4a27bdd00aa3c08a2d04db8,
0x23400718c64e4183aa06002c9b2e04002ccb3a0000152718a5800183a8b24e6c95a9597658700187,
0x62c8d4c21a881a25d615a40a761ecf5755b80204b2a0a565a3819eb77dbc71dcb92db6735ec451d1,
0xe21ea2a7a119000014b7b5240a8a28c14b002cf56e00811bcb29c78295992da369dcd43ca7001f0,
0x2c8ef6d9e77a5ef289d00aa3c4862d04db8910203720992500b256a565d929c004091b66100a542e,
0xaf58bb284cb396271d17b3ed073dcab46506d8a7001a969d1f37000688a754a900d1bf5d5504c14b,
0x834216267752c00371a5408004c0dc0120a2b6c94aecab3acf400007addf29e204c0dc0120a2b6c9,
0x1300011c8d52d30400dc29c04828adb26bd7198bb29398004c3aacfb4162b44470021a4080462e14,
0x975c01d4e75a0750016123c8d0004c4ad826115d491162ec4c001f5245e86d9615b1ec8542b701ed,
0x29ca48614ee2e23c0062c21846774c164474c031d5f9d2ea5044c81200b3d2b235b67adba93eae,
0x83cba625d58220c1d61b874324c28f59132194c030a1103a7423c237a93b74e8e0f0372e26863c75,
0x718f823c59701bc9825c63c8f0019f44cdf9b5ee609962f6045cacc23c001d4dc40a1a4c07500004,
0x1e47aa2e08c1c04e749ce2c02db023ca78108db32006dacf2cdeb431932f57223c00918bc29c00,
0x85660645000000e036872b4f8a40a623cad001bf0b950a54b5660f80013b74e8e0f0372e26863cad,
0xae418e0de1c80074d4ba38150462c61c000f1910de6852c004156b2f26e33d3b00028090721c800,
0x5911a68865281a32e9d58220c010ad84587791ea8b8138b0726c24d0f191559cf7345c96a688a02d,
0x801b6b3d2b2c9ee61c005848d6f1052b4000c80e0368fa1da2194f8a40a623c8f0021b874324c28f,
0x679396d9616f19f0d0f823c008565c5b02f0c1ad7d69e6319f00105b55c637d399b5824e4008108d,
0x6d9616f19f5b2746b5f513180a004c0020f21e11625d58220c086774c1644748f87987af44c2d674,
0x23c4c4c22068975a406808d259dd89130005911a475a3880ba625d58220ca3d874e4210d0328561e,
0x4b0413795723c00791ea130047c5f268e200428f4c0348551a93dd58302a0ac3b8a22e04c4c0018b,
0x9d2ea0424f0ad795848d5b0d72f1ad2ecb5000047c9a36bd9b0428f0d29093c680a9b90ae3b8a1b0,
0x8f624b523c000d28f689a3844f887a87038f800215a40372e03c1a0a363e8f55a680c8308799b,
0x6bd9b23de50a9b9178b57ca3b0adb08a12c1045455c8f001899d2ea0ad795848d5b13b35dad2ecb5,
0x1319c74d0a2e9d58220c0846323d3088277280470011d3e215a40372e03c28e8f0c8302c21e55a68,
0x7a84c43d271784e60d819c04e001595598f1f65c138006859babea86618da304c0004e11dd71d472,
0x2424123c0082c8a03890252890be5c0b5bb904750000478d8b1c8007858b625e38967768c3208de5,
0x803720c2a6e45e0ae538a01310636462f723a733357b3f8b36d8ff5b88e002890be5c2e2090b5bb,
0xb3d8da329e662a946c752388f2524f178a0719ba2956e0619323800548bc5e0a0002ea0400e8264f,
0x9ecb300159558687958da319923dba2f1782c9ef28c005856e650ed7988f002c9af6ca39581802a8,
0x46c8f6e8b581200b3d525e0ef49a696f88e002bd28e0882c8a0340b9ce70078b5001e593c680880f,
0xabc75074a04e5c6294ea16418b456e65018000b35645e2d400238b317959558cd1f58da329e66199,
0x7884e62d25894321310f239e47a9dd1a02304e778b0b5b26bdb28e5802a8b3d8db428ca7998aa51b,
0x5c971188bc701ba12e4f188001dc6c93462001918568e1881d0013086a1d881a25d615a407268d02,
0xae533644821568e8262e054118b05500215a419129a191b000b26ca6160bb3200b3ed007562b44e7,
0x549783bd269a5be1b00087e2125a1b874c20ca247868f689a318a0a1946c6fc2e54295a799846cf9,
0xa418b13a25494321310f1b1819da710360908418000b32d45e1a1ea28d568107d2358d801baa7acf,
0x771e0b66dab6edc100f47e5fd6a0ab7e1f6809b310847155300621a8762083872689a340975855e2,
0x454476357058874735e49703613000a7ab36f44700001782d9b68187e19a7d9ff6a0420000100803,
0x669f68044a130001319a7d04e735626368c11d98130007a6500a8258b44e001f6b09a4b0d206ac90,
0x72e0713000a3047691987d84e001cc451c89640f04273a244c0c83097213791ea735626368c049fb
]

private def ch_4_1 : List Nat := [
0x9640f9cc127a9ef7484c002cc802cfb404c894321398d58ad139d725c4451ccef4f1fc4709f7a1c5,
0x1cc7613e1b0000340ca20550020882e0e9c1890784cb01c166ad77edb36d14590184a6deb77c8b,
0x135ea7bc3764a534f894134006103f22ddfa6d98480559d8911046c8940e8a42c94c944513e77875,
0x4644da45a0686c35d2a61cdbd5cc4d00198480411367303e4f94c2d6f037792296d82b9884d00012,
0x135b338c4d002769c455824211d40072c6c894321398d1d6090803c1344d001df8619022c0071dcb,
0x2f1055ac8b72c6c894321398d136cc80162b3ed0b45b639de77a53e2b04d002c0706c16c470669fb,
0x1b2d524dcb93dbab45615b962651f72ecc647a077146c000eab4561589bc6365c138320c2881b000,
0x86771340068c4c87d1748983839cc13000605a513183494751346cb01b47ed9a13000b3200b3ed0,
0x3c0dcb863c2f58a689d1cdba84d0021a8762062c4d130340b84e130008544c130008348785189,
0x48c1431ca6272003cab1b3d7b4ac2134e2e0444d1b1447a1cb246171b000256e877d04748a29106c,
0x241154d4f221c008780ea1e78300750002e11e9e6919e6f5f6ab19a662d77d1fb68e9b6ce14b9a40,
0x238148b89f0d06c1b000854b863c8058aad179e593e3e02c9f002149fda368432ab2996f48e00120,
0x21f45d1d2e98960e0882e0e731221d4876919e7d99ab5d987ee9b6cc06902e648ecc31cf25ecd3,
0x3894d5fcc127c005893d745e7a3a4d93815090358a49f0022130a241882eb004766998a6ea52688e,
0x5893d1b64d23800b86cc386cdb0537b3d9eb0ca000062b01c11c19a7edb4414bc5adb15009f270e1,
0x71ca3251cb94e4f0ddbc790ac989b61880093a522b1e96f2636d8a3001cc4f49f0008e7309f308a0,
0x23a150f062b86cc384e22819a7edc1271b36d14f074005889f884c218ac0669fb6d1052f16b22d40,
0x4aa9c4dda6371f65ed98a6c14a2ccb071ea13000b26bdb2abe131301b18b6161b8260b0c9830751a,
0x3702a6f59e7d97bb79506c0cb150899f40b94c2d8a40e0c64e0c40036e0a6762147d53685ae66df4,
0x6760a75e19270e079690178620022147d64a0553745e782a7b685ae66df47ec16795eaa35374a9a6,
0x662ada6c310528b32c1c7a831002099fc0d0c431001e3829d71b00062d9186e1d559301320903431,
0x685bdad08e001d75655343da16b99b7d1fba352a699a76f5f65edb30c691665984dc31001304dd9e,
0x188001886c6743187d306661aa31a5636250c88e7d9a6691f4a7d9b6aeb4aedbd0c400669aaa46bb,
0x635a0559cd7a42a17a2da69b76f5602380078d996968c8958d0c88e7d9a6691f4a7d9b6aeb4aedbd,
0x9ec2007a0c078000180c82c06001f6699a47d08e238008360a625d583277084940019966e8ca7d27,
0x1224513086a1d8818b18894665a5a318d559cd791e77a6ea74c2a8b48e66a91a6c199dd89a2406,
0x19a7edb327072b5ebd812ccb35c158ecf6792036569418e95f48e00123b60720021d62c941c862,
0x794a0001d583094791eab95cd4449c1a29027c003414b2500078e11475d583075239f6b89a421c8e,
0x799d82a0f8485318930239912695628219401d527e0c7ec0fa6c947a8120167301400272901a05e,
0x316edb3580310011290cd614c00ac6ad6ec8390c31001004440f04061a1e9c02c1c9cc1e00031,
0x290a71a01841f0c65c9a1cd8909fac6ad6f476a99f666831001b37d95a6907648115320749d09f,
0xac6ad6f476a99f6668a0001d575d1a0c4000f0db250d8791ea46a128b98914db50c4688641e7341e,
0x6e11033400af604afec0b0a00b0ecf304008dd570a84a93cb3002f46ee5c2023755c2a12a4f28c00,
0xa840728cc112a4f0a9b98f637358808aa5c9502d8a4cd385b47196d28c002b5b26c510384006d9ba,
0xaf604968269d0e123600b3ce75a1721cc774e91c284e200163704e1001b37d95a699a47d07648115,
0x7964f374e050612388dd00068179e538c00a429c680a3ac6ad281bd1d861161287da2a6682a0a2d7,
0xaf604540c16f59a38528a988d80061162cf39d685c8731dd164709e3742a6ea2a858167526f38800,
0x10e743949e29dba7196d278008108d801ba6dacf4410c2789e002c06d1b2af91049a617488b39400,
0x2b09e000611622a1600005865355ea46a102b06779ede9c80e242b16cdb9249f6a85a6691f401d15,
0xc619890e3a429c680e2279e5374e06251a078000a89e160a06cdb97d95a8dda4480c8218a393a12,
0x20d9a73e5a0a0248ddb76d62a90c1f9c810a1e2902c119ce9b048a0001b3129f62780007a098300d,
0xac4e70c60c5a17220dc355db54a52d318a0002b5445cd28c00a40170589eac4a01d9d70c60c7d91a,
0x481675c092669fbaf23e75c0ba1c92001a0686ac6f4a338e90282bd810c13848d8019a6cdb6b3ea6,
0x281a0686aca99bd28000a7299179bdab2bc6aca0001e57a64f03ca0a72991a0236f672ab010679ab,
0x94d2971e076318e458e2001725757a3a4e0001c170d61374006d9ba7092d35400444a3791d329c00,
0x8b5b590c372e0d5374e26d12d1f1558616b74a643a4005b07c859587487c0008d5856c1f0e012cc6,
0x2edd6a1dec0acf80014f3b56c6f9263b400556185adda990ed001a0686ac6f52829ce3ac4838ddb7,
0x1be441b66f1e7baa5c06e740bcf8000f83b5c5705265856c3b4006d1615b1be4709d6315da81e6,
0x70669b37d0a075c318220c468d8625cf3a69ca645e6f6ac679ab11ced6e8f8861d953d71704ed,
0x490ef7ad8c63934971a46ee24449d7322873f80097ebeb02c256ec33e400ad4a729c00ab1706acf8,
0x27c003e5c35b5b249990266453f8006e8f970cfe641eb6d9bc79eea8b65c064ac46a876249f27c00,
0xa419a178f86f69929da129c003b5f6699f43e1bd1d928a65a0686a129ce3ac44a6e49f3f9b47196d,
0x18005856d70ca70019e681aba653768c9f001643081e68c920a8a73b49f3e0c16f5a0a641e001fb,
0x19e507022a2c060002a5e6de29ec06cabe555c301a016d12664099914060004a322539e08901a81,
0x28d53baa873f8007964f12ab12bc1c9f4ed0029ca65a348a2147cb554dd179dae4352a4ddbb6d5a4,
0xb7904058de8dd00001ea3943629e5c6e9b63e5eb4318e410003202bb7900001e7ba8aca1cff00111,
0x6e5047a8e529dba6d8f97adc36418c4d0e50001637a37410008927d3f85ea42b1129b93fd00a1cac,
0x19a14c8ed0a90069120454e579eea8b4196de3d6ee5c1d2746251a2b1d1ad406000a317a90ac44a,
0x79eea8b5d16dd1aa1e3d625b09d2290bc2c970e5001f6699f40195a5c1ab018006f4764a09fa84c1,
0x5d96c1cc005848d35dbe5b07347073000f92f10571c8b40000556655b0f9002748a42f0b25c3b400,
0x9381003a0982e53401b45848d35dbe5b049471ec63073000ed504330ae4e03a0982c736d1c13e4bc,
0x5eda3150661cde52bc1c9f4730002a178a0395cd4352e5e5896d5b01ce7d071ea0da5c0be780cc2b,
0x8248902d790fa5994ee76f1be2a910438646d0c65743e0001c32dea07000679a06ac9f480474de9c,
0x10557190001ceac542ad68d3148a2147cb5a35d154de76b90d4b97b4dd98a6c1ca2e7a9f416051e5,
0x1f000af5651cc0002c098a4648260b0540c4029b9c9b46608daf520104090000d9c807a6d9848054,
0x20d34274bb574b5002375ed77050f01fe9b4d1982d4002f10522dc728000235556d16c1f1247ad8e,
0x79eea8b553065b746a3d625cf6c1bb9d25c92c099e8b5028648a4090020982c7c281b45856c2d41c,
0x2f1b4584aa1fd16639c981df7318640020982c832f1776d1611fd16639c981df7318640005e28d11,
0x7add235c00af8642d60920d6c5dd6133db49a46400184116455d0fab0d72b04b500064036d783a76,
0x394002f12485955561d4831d22e1eb638d7000369706423555561b435d248598e749eb190006408b,
0xdc64000aa5b1901de0c815d4759d2424aa000d76d161234aa3964531a05759d2b54ed0018c60916,
0x749c76c6c379974612092e43794e52504088a48a000731927a02c8a3b4aa585556d2be280b582653,
0x318b50012d7a129758c6814b50008a5b1901de0c79a05751d6749092280058555af5b4af88b4b6c1,
0xb5d040012d4a5b4319745c9933b40074a166d1612358c6f0e5821169708120400798b5749df81e05,
0x5a1c76120992c371900037409ac4646de2d6d5122d08a2d4ed20558af50435ce56d1610240082e0e,
0x1160992c3722800795ea0a8096e8647bcb22040019110431c53b5bb9726963864000ef6d99065c8b,
0x7ac8a7b4dd7982a749e48b85328db507c5e8dc73ac4838240db5e7228c002c9d93bdb67916a5f1c7,
0x24e045aa0039ecf41800375e65848d37de87b1bc3b64f94c2b71e3581cc6418005044b8d4ed001df,
0x37ecf44d933197224c00af493b550424c008116a800e7b3d0a000a36d1066e8b23aa4f7a00f02e76,
0x1b424d61236bd6418c3960b459040358eac6548f80b24c006e8ea93caf03c0bac67624e0442a00,
0x63918000dd2bd976418482d7198d05281b1b042ab0c095d22e14cb96ee2994d41024002f145410af,
0x37409561556412485945639d483083970b890dbb02400af6be02409000647922e14db66ed0c97269,
0x164007aa38059b58dc930015855590492165158e7520c20e5c2e02d6ee3820400204170590624d18,
0x81af6be2bd97641848260b5c6630f105282c10a85e3fc59b0eb15d0832e4930da5294c1002229,
0x428df204005757264c640005920518191ea05859001df7ac8a204003745928de677deb059ea74859,
0x639db018007987f229d6465c9752081fc00816073188a001ba3a9e593c815757239c81000c612d13,
0x7a0a01870669f47ecdc6cc3e6f52827e8d6853147ea60267d3f8596d081375612347f1919063116,
0xa00476f40d67aacab6819d8a6b5c720f800639db07800630e545a54638090018b6461b875560c930,
0x6d161236bd6403e5746464c594c1864d83e0021a189021640012c09079162ed8086a1e4c0324a117,
0x2284b0780945add2ec090015d191931fe1a88062691a3695ac4dc8a00130619361fc00669f47edb3,
0x6f00c4267237dea21e090dc930002106e099389006c0088062a5da14c5426541e002bdafac058590,
0x6e740c25c951bb6f00c4a67214887824b320ca3001966515617a606b9354dcb468c1b9d03097254,
0x4751762493599cf3f8b406ca39d030972576edbc745294885241e0c2cc8302400531153c8fe000b4,
0x7d9a67d00923558555b4b01b264290806bf4704a7198c93edd6e5a45812011dbd3203286c1e4c21f,
0xafec00f8000795d22864619f6165f46681e0004b2ee0486a0061acf078007ed9a7da011281b0003e,
0x24c00af604afcc1802c2b3ec464ec67097e399ab564621b0e84c1865a53a37c6c001b47ec1baf59a,
0x9ec129dcd2a7d251c8a424c004c12b1fe1b87d1764171b4d8fb4a5c5642d7560c2e22b14dbb6d560,
0x5748a192c3611788759e845306b1a94dc6c002cfb419324e1a876201880b6917868e734801e7f136,
0x4c07f87d1d45d905c58f961cf565d5830b88b8821868d228007d9a61b01b1281624e00812be12ec2,
0x669f47ec1607acf576008104b0240064c8a86a1d1640b5e0649cc1e7f11c318129dd13a44a107800,
0xb3d5d56e00810c612e4f6e9e6079d67a1bc71e531b00081dfa7141e000096e8ea795e993c0f0f86c,
0x749c77a8173b63587833042522840093dba235617988a228007dc1e31893001d67a1bc71e5322800,
0xaf44b06ca1799ba3a9e57a01672d019d83c8300b8693087d080c5599ec816a44b000b2759617a1bc,
0x81b4ed2564a14c18d86a201884e68da50c99c894a30021f45dd58318f2e0a1001565a0e720400,
0x86c4b0013086a20189a3694a4670a400159428b4002250c84e6355639d723190e715be536b46b8a4,
0xb41e87b9d028cb42921f47517590a175dd574e0c5583c0dce773e4e9a25a041a9a1d722edad1dc5a,
0x6c5ea0ae538b8de04c5348229690893461e9e27302a0b030090006c24c8a03c4b8108d801ba3a8b2,
0xf8000244b6d03e7ee4f669b20a9ba7dac0805e6699c66e473916be31852556032cdd67a1ec6f1d2,
0x63d5612ddf7b5d6749e47b1cd0add145278a1cc00f8006418e4904b001eb4410c641be659364a18c,
0x6f9704999a7ec84830160e62e0e40082a687560c0f073001a931e6a1b00086a1e4c21f45c3e6f25c,
0x624239dca3001cd7451424c0087d1d45d8963d56735d14507368dae68439a6a9908c309d084001bd,
0x2b29005a2e14db58dcd6481493b83900127495ae685890e677a68230e40043d146b9a12b0394969a,
0x1eb77ded6f1d6749e47a82a971ec0ac844c220189a3694396358f138320c2880e400558a30e45e,
0x7d1fb6f0d77a83c44e8d69817059a07da2e385b314c60515b05d079a782c8a54193cf90aed793860,
0x60af6beb019a705fb6ccaf641e60e43e180005603e0e59012d2485926971d48220c759b2715be,
0x6297f5d1ab0200075879211d27aed582d8428c00791ea05a2e14cd66d637210004814866099a6c79,
0x8260b8443c5ad05281b10203779084449b56ed760200094a5372c08041198a4d44c19586a1d164b7,
0x111a4878080019a2bc3e001e60e43e0e4001815586263af42aafac01c19a705f47edb32bca379984,
0x2c0b095cb0d931fd7e189ab0e4000208d586bd0e59012d262f20b839c59501b27945241200f9f6,
0x1936207f876209dc62164f568c218260c5aad719e831540d756250f800af6be0e59a0f9fb6cc39,
0x4103e5458e6fa5c9628d6eda0ab45578e11422d70f8006851d49d308805e68d595590f1a1ea1f455,
0x9bdbd6ec68a6929a401f16c168a81f0019a7d1fb6cd454b43e6c1bb899546d43e0025c9a44b15400,
0xe40049216498ef739c56e1eb0e4550f9f6699f46c95c64d8851c7f5fa1d88277189ab3d4215696a,
0x97c8164d8a86e1d4c11d45d8f970396d9e4748a15a83900110715b25bd7e6ec763c92d4544a678c1,
0x2e0a18316a75060001f6698397d039001b6791d22856a128006120982d05281b67924b0dc3e00151,
0x62a1b8753045d8f9726c0b5ce9602a12910715b88b439669fb6cd2d6c0607a88405ede8a42b0e400,
0x672252e57f6b9ab50d74288120002d6f21e5465f2040b0b00f286734c012a300b001900f95120593,
0x87dd9565562842c0016a02c124c21f475171296475dd31cdae1b13a5fe872dc120021d88062165a3,
0x2600c48cf717c0b0000b6724b894322e40a8244e0858d9dd56624e7495741a1a06ae9aaedbd02c00,
0x70669b07d1fb6cc1705a298dc120b13086a1d88062165a302d599edd939e252e40d8260b5d0ce,
0x496776242c0020a5656a7642c4c21a87620691a568e250c8764a11563474ad0f768480a6a3708812,
0x2856475dd31cda1625a3a6a9908c309d00b0013086a20189a568d9c894324a18d55ab46869a17823,
0x8782c82a7f40805000124c2201885968e256702c0021f0c4120000b7d9606f5bb970120b21f47517,
0x7c8b0e5eb2c9b6791e77a5efba9d00aa2d6ddb88f5c402dc792c376ee0c5819a6c1f47ec178a42d,
0x11dbd679a456aac669987d1a3a6d024897b54d2a32e8ba2814020008684e0b806002150140602408,
0x1d94617a9c024a7b01b26d2be49910555581dd9074a0302c006d9ba7ad104312b6c95c024000ba9e,
0x4a9b532d575ec70699f4581bd1ee9e804387942a8dc0ba600929ec06c9b4af910560cc1491e02400,
0x2c706697b198d98240d9cad71d567744b163e57024007d8f830d8fa1e5b2c40b001224ddd154de7,
0x519231c4ca796780f47495c1f00209a28440e1e55187102c009f40968d9da65bdab19e482b34d436,
0x25a9371f448937669d154de7679f64a95a305b56f47ba7a9902c1f1107633a98934200a23702000,
0xb782a06a5a0680068da9a65bdab19eacc2e0e27d0b0004dd9e569bd1ee9e8043805a8b024000221e,
0x21e47a9cd0b13724d2a679b5069bda359a7d80902000ab1601c19a7d1fb69c165ee8b8b81c35a9c,
0x3d0e0169d4c0032879cc1a4813530c1a0019e3044348d0b1d9bb226e39481a0020a565a16b9cf,
0xf81a7942a0ae4eb7848068006b8f2845231103e0012030d3548cf20e4006a55f0c0009e2873002d,
0x23dc112800845080383e001bd6fe9e0ba1e0b6ea0d41a7d99aa35a1845080381a0007080439678c1,
0x1584e51069710cf5dc4a00176585c11380096e572e2d673e8eb9156129ba416657ad516284a00176,
0xac4a1645f1a4cf562bdaf93b2544a0014455561415b417c006d9ba4412d71459001b58dc141298f,
0x73c825584a00110431c53ccbd5fc620005f13955584696d5b4706435accf9ad7a12460001e57a82a,
0xa5e596838059cf9d55609a9322030000750404a0e0169d42f96ed6181b6189ba944280a49b95e2a,
0x5105f189b46e9e556c885597139c600002d0c2ea0d43e685ae68d9da36ac67920acd353644a9382b,
0x96c3d0e9ea4ed5e028006d9e47a4b80442a8a626029b70964b8f656b59c416973028003f0ea19800,
0x300ba9e11d9e662ac5429b68c7a056112383eb5c7248cc7298f2ac4219d02f180691980ab9ed6,
0xbdb70963d95a557105ab59730c000b9ed66f9260c25b63d569a1d3735e40c0000f43a7a93b57830,
0xc14417c3a6d1ba7955b221565c4e702800415eb5452b0e800198306d8ef791e9ba8111342a9d226,
0x482b30ba1e0b43932008001f6669f47edb302a1b878210ba9e11d9e662ac5429b68c7a8448eb5c72,
0xb1e57455379db9179b54b8300011f489373d80a0021f47517624080496475e088301a028705699e,
0x67a9c482b30b80a30a240c11a0b6ea320351b9b593848af6bfb008d7096f4b5c00e40075e0a565ab,
0x2109b74e2a444d61284a001057ad1054593619c55283e0020a5642c795cd179790e8007d95a581a0,
0x8dc3a001e5944381a0299d65d0bdcf95c4d001a3675ab0f9ba7943808c689d40c9c875042510a029,
0x1862a128006819ea728d482b35105f0ba240b6ea0d43a0c60c3604a420750404d0a8cd1662a6d4d6,
0x5105f6e9057ad105448164dc56454f4bd2daacf012800ba82bb7884251d3aad115e4d917e37a35b7,
0x1645a701b45844a001104b5c516800a784717d986ea9b4404f715b88dd2d8b5b5134001282d0ba9e,
0xb475042510a029b7884252ab366376d45a701b45844d0002a128a6ac44d0b82dba82bb78d98ddb5,
0x17028559913c64d170004486716d0e4a5c516c0021094aae8e3649a8ddc24a4e0318670005fa782e,
0x2949d11c8144d98406a416c0016db58dc6748198a6c9a13eab645565c4e716c00210d9252ab19c00,
0x19c4faad45641915448116c008260cb5cd348c67001c06e9b4795e956c3d16e09b5c753c6b10b991,
0x68e0a848651705b17e9e0ba241d609129e91343a0005b415eb4405a715b88aa2d6d637359206629b,
0x8902e11d9e66150a6cf126991a943a0020a68eac6819e6ac9f0b1e55105f6e83e0f8004683aab150,
0x591228860a565d154de769da16b92aa728d4dd7b17c1ca2c167945e435790e8003083a0f9d736e09,
0x6d59e71176581541c19a661f4a6da75ec1c9ea8b058147aa092a8f1070000e470669f47edb30e91f,
0x7101c000307455379d606d9b31392e701c453d973ea450f80047d22885a16b9d154de7a71374a9b6,
0xa85e0ba249f4360f91a0b6ea0d42b6d9cd93a5b4440e8258f33cf859de6561b365ebe6092e2553f,
0xc00082959071fb6695a582016819e6adb9795370b01c0001c309a3676ac6819e6ae9c0b1e57aab3,
0x5b050a384a001f65806e93848af6bf236c00f8007ed9a7d95a582016819ea7120accc80ba8789030,
0xba2475c318311aa1eea6d84aaf6be2556b135cf559911468e1380099e640a8cf2104d001555608d,
0x14e68044358a424000a97043f141b15b0ec935e6559972faea0d4a89a03f001bc2b4a916c00482b3,
0x209830f10c591892a50b83f000db12815af85b0fd6125d6c3b24daad5613e376de2d8a9b5090a8,
0xe86907164308301399eab15a54066171a31947066998a6c9a0fcdb091b67922d251b7aae3713c1c,
0x415eb6d6b133a370528e644b812c815443a001e7ba8248295937224a1dd10b400590db0b51a09000,
0x161714449c0fc00169057ad0c6ed9696d6812c3f0020a564dc686249f5cd0e1e57a9110a9ba1645e,
0x1382509a2a21061341110940096a570a44e001565c4e712c006455673dcd0fdc06e9b49695b0a0e7,
0xd6240c43fa389a0945a415eb431bb65a5b6398f5a025001c06e9b47955b0e27512d8f2225b6ed12,
0xb02c256ec312d9e27c4c4820a848241203f000815443a001f47ee8d6802d6d83a590db360243091a,
0x10d2342c441da4da38281ac6d052379f4ce7a8380fc00ba8356d85a7ad0c6ed8e96c4c0003aaf6be,
0x7004c130009e024030439ed2342cc21127d934387a8281acce8dc0c001560fdc0132780920a27cc1,
0xb42d25656436cc2b8e4e979d0325f71900c0010516910811516edb296e0063ed046ad236d5914000,
0x5903130a24094000959a7da010fd91a3a98051a03040cba8356d84cb4c506d15bb0ec2afa04b3200,
0x93ab1240c138450000dc4c9f46859aa61f63047610d23130000d40e9382b794389f5a91bd220fc00,
0x432046d45063a5b2195714d7b1104348c0c001ae3ed11ac45e14c000e951b4ce7b492fb40b617a00,
0x77def748430000c8260c0960a5649f0fe7813224a1e7d745e754c38795ea6d82a6e8590dade415eb,
0x1ac5900155586bdaf8bc61209b00d91c17b160003096448a0a3149f13278130008862430850001eb,
0x16df65ece1364868264e2405900070699f4305b2112094984a16c00414bc61209640d933e4d5ed77,
0x46a6b5398f1355673c580027d5ec581f9201600070155586bdaf9b47eec06685b00043161c31648d,
0x3eede0900046a8773cc40ae66134000903175c353111a9ac7963c4d559cf09000160240c5d70d4c4,
0xb0070668ddb05f47ee8d682c35d0458242d0920a5667d685cd0e1e57a91110c2a17997ac458134ac,
0xa3851559cf99e640acda998240027d0e1ea10d8465d8c642094668e33c150457c2e4c48a44500161,
0xe1e57aa8710c2a7455379d97b785353c5917ab10fc00af6be414bc5ac24115640c5d78311aa1d6c,
0x1a5d475a0c6c9f4169eb44c2d6edb56385296c3d795ea0a8ce8dc0c0004a8260c0960a5667d0fc9f,
0x72d132fd7c64d5d6cac07ecaf6cc1c0001c6f5bfa782e030501305b091585548d70c3f4921649945,
0xf4000e18c795386e430581b30f40077dec7582d00184245ec090004921649869751c57ad58af6be,
0xa9a3715be6c9f4b789f69853ab14a5ec7e07000a78476f59e569503c43f001bf0f4476795a540f1,
0x8d648704070005009678a1e0a5667d7455379c1c091585548d0b5976428e2643d0fc38631e54e11e,
0x73e4c01c000ba9e11c3f6f59e6915a5419a661fb4129b6cee701d441a5901dded77de60a9d275884,
0x700001c50096780720a56532308dc7d1a16b9224dd9aa7153679f630409569e5111bf1792343474,
0x7d8c1698447d1456c99761204b317e090004c8c2371f4685ae4899aa71d154de77d8097945e43579,
0x96788295927c1ca1e7d7455379c38795ea6d82a10d10432de7145309070669f42f57f5d19309000,
0xa6c3d886a52683d00031829a3489d154de7435790f400142877455379d0d5e42d001bd6fe9e0b850,
0x282e30825829590b1e51782d02800541043c5910fd26515c50fc00611900e83f0005e0b42e11d98,
0x70900a56950ab19a7d1fb410f16ceb16443f559eb6d9e90a83d8b5321a807001a067a9c482b3,
0x967d090000e550ab19a7ed043c5b46ceb16455b274a50e91e485c572eba07000309648860a0700a,
0x4c00862e1b0320882e0e038077005b3a9ba7941c0b8240940a564050029e11dbd6781c070000b838,
0x79df6025e56d85e6e90d4410c4bcf301c000040200ddc782d9b6adbb70403d018108ab074050d006,
0xe951220e74bc0a0002a0aede8a8d68ddb56e4d5020004c8c269df4685ae789644899aa715974553,
0x176d59780c001eb4410c415c56e0087940a558888ce3f685ae3ce9953dbd6cc3902800735cf1398e,
0x37cc96fd7aac4d901c00686996f4ae0c1b456c4b07000558852228e8cc156d23256c299340d03a72,
0x68d1a7c8d8ba8356d80a701ba7940c735cf9684e0a029b7a4e071111a088a703aaf5a0b5448ab103,
0x4899a7455379df6025e56d9ba1c5104312f434f301c000c4638300a00007785f0391640c5d78220c,
0x96029f011932309a7825f4685ae7cd370819a67a99569bd0300001c96029f0564eb309a77d1ae,
0x601c0c05164309e12e9d746807001f011932309a7825f46b9f34dc146699ea868e7d95a1d814,
0x795ba155eb07000590c268d9d7843175e0c7c8d8216ea55892334080700005164309e12e9d746814,
0x155eb01c0087414071f0564eb309a77d1a16b9e2489f34dd9aa7153745e76795a4a9b66f5bba6422,
0xc8078541c2580a7c132309a71e1f4685ae489f36699b5c1626f553745e7a669a4a9b6089e56edba,
0xa79b529db2b02be561551491e6301e7b1d60280086e1e2580a7c1a9371f447d9a6b9f64dda407000,
0x149c39151e6300c00096029f06a4dc4c9f4489f36b99a4ddf66921a0319e564c156953745e76f52a,
0x6a4dc4c9f4789227cda16b99a54dd179e9c4dd2a679b53055a29dbd6cac0a7a99af822795585542a,
0x795621482a3a2e055d30463a09000734e34b9b56c23a05c54796370a81e000350ce15074007c159,
0x618150001513e3a6c01190c11001568bc8509e8e8c81509400685aea72996f6ac679200f99a7edb3,
0xc02a3a4848dc5b1f1b55acb5990150440093c5b99cf95ac300002b0a65a0b40093a663684945974,
0x6f4c127c1500070669f47edb3095cf7351138e9c682acac4dd0468ea6c8520d984802d93a5703810,
0x8564d2200d03a3f9c8230669c01c009380e0425193c2816ede122bd12a65094000a82bb7a4e0f848,
0x703201c0a8741403164309a3675e10c5d78220c469f2362ea07424045f6055e5094290b5cf55885,
0x1d774559729cc8380e0021a5064f0d0060180000ddc100050113086a20694fd68de17c5d702800,
0x5000039f1a8da30b299048ba6f6ac67920acc3e0b8388799a7d1fb9d42d09c16099cf8a96220811,
0xb0dc7d19a7d809044007c6a368c2ca64122e9bdab19e482b30f82e0e19a7d1fb9d4170be3295dcf,
0x60464f03d410421e8381d72a4e0382d7c5cf68d599c8128302108e9c018000d0350441475df0,
0x7320e0540079406051d77c1a9371f44ddf3668167d9a486a1e678323040906e4f018007c5f26a414,
0x7cd9a7d9a486a1e67832568c16f69905559031cd1c4208252a034446ee811c889231bf94c0c001ca,
0x365d30dcb894cae5896773c901047c4023a6d1b0584e25b103395ec0340075c0e79df06a4dc7d137,
0x79bd0dc7caf6ad94ca0679b421d61a01be5b11c601fe22817002996f6ac0f99e1c19a7eeb34d484,
0x938100343b05e32588b02e057211fb04c0d001cf95c177d8c8122bd8047c210170019a7ee8d6cc84,
0x31f1a8c146a5a3882ea0adf0b78122ea088300d0d05b045eaa653b561556f944498cf018008543c,
0x2ba75159e50e00c0000100803771e0b66dab6edc100f4060422ac050100a01e1f47517685ae0182a,
0x3642e878c37d99a7d1fb0325b0342a6e884188369d40c001e5138160e1cf9d56218026a4c0d0002f,
0x93c0f0427208423a7008001ba3342b441050224e0ec10a665f6f808000340d41aa66ac679204d6b3,
0x3d018108ab014040280787d1d45da16b8067c6a3051a968e20ba9f06d8122ea088300c8543c021e5,
0x4ddf34a99a6d5f6581a4879bd6ec32a6615a6822795ba7ac55018000040200ddc782d9b6adbb7040,
0x782d9b6adbb70403d018108ab014040280787d1d45da16b806021d70381579df0565b66a4dc7d1cd,
0x73dcd4dd2a669b57d9606921a879bd67832a78c1018096fde57a80b07c7133a4a004000040200ddc,
0x40200ddc782d9b6adbb70403d018108ab014040280787d1d45dae021d70381579df0565a9371f4,
0x0
]

private def chunks_4 : List Nat := List.flatten [ch_4_0, ch_4_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_4_ok :
    checkRef 4 10 1023 31 1046 60 0x78000000000006d00000000002dfe00000000006ffc00000000830000c20000400000000000000001100440400400400000080000044444000001811c00c84384039003e083e000000000000000000000000000000000088008880088008000800888000888800000800880000128050049200000000000000000000000000000044000040440c8004400004000000000404400040000c4000800001c401c804d041f0800010000400010000c000000000000200110000100144001020044020000100110020024464020c024024300000000011110114d1800000c4500000000011111114d180008208020626439a7400000001101040000000002022202c92a0200890080448004004104333332333002082082099999999180410410412aaaaaaaa81041041043333333330080008965821824164944944c2fceefe111110100cb20824924a28a2c328b08b0406776777766770000000000000000000010000000000000000000000000000000000000000000000000000000000040001000018008008251010459419401451540051411453aba8a8abbbb3b033333201b22a0022038000020130b13110002232002223818808198a283a19a2833a0922a83a08022b2b0802131a00023b3a01039938080019180005dfffff5fe4e1f37af6227
      ((0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 124, 0) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_4 = true := by
  decide +kernel

private def ch_5_0 : List Nat := [
0xe0eddeb30000065dcfe84be610d978025710abc36235db04f2250893a52580095cb24f2b,
0xe49d99ad51ba814262eb80375bce36f78fd60040a1fb0ea8031d8d03f5000fd76d7fa600,
0x8dc5a3333d184bb4005dcea4d2d3ec6e2d52a291a2a90ec801773a1949a89d80071b8fc8,
0xeaf59ffd7ddef56ac57c769773a934b63716a95143cf18aea131d8ecd231007628022f39,
0xe9a3522c5a4d3e4e94a8023258130b1401118444e0c9493af315239af51bdb75a6e786ee,
0xa191e04918980257497dbce4e8da7a52a008c9604c313004b1ef5786d76c1097dd56b530,
0x44a651e94644969704a19aa653881484928a960022711893061ebd7ccf24e8f4a4969704,
0xa7822580060e48101ac6dd062249c6b22a894c9aa600088c49830f5ebb9f3ae9e46a4e7a,
0x55e1b5d84c4ea51b964ae92f97dc9cf4bd5a23d2950643fdbd257852e457398184c781,
0x5ec45f33c5b80183cce6f396ec2639e4f200a46108e31d0f4c00fb894ae240086c26bb30,
0x45c0353563c6d84895dc5e58005aae2ec3663802372c44c5d8400a4c3f75b96f609cd57,
0x964aea0f9042f7a770a7bfc34c79a8c637ac8ab0912bb8bb080104a1c56049118e842d86,
0x6c5ad8898a30801125bc9d1e9492d2d84e6ace3c2cb70055e135a89d498592c09858400,
0xab41ec30e31cc612005bc9eb75d75d5a0fd371ee7750f81d0e9da28ac96961ea96843f41,
0x474f1010e852518400ac425cd55accc1d7649600e62fb31d7ac2008742abd2c0056ebaeb,
0xa050c0f48a543206d9dd1bb728e70f3001615bb0ab75da4bae1b0fb16eb72e3a5611c2fd,
0xa0a6a2c995620f9a00e641287a28ac083d5248e843e5da0c5932ac41f30009449e164f02,
0x73215cdc281e914ae9e1278d9799bb428e17b8775b9e60020943d1456041ea96843e5d,
0xadd75d75686c1ec5cca4c9fa74e71c9697b9dd40e87a28a87aa5a10fd041b16b622629cc,
0xdd6e5bd7e0381a9f8b798c6a5aeb86c98e489c46e35244ca25186a31aef13179a86b9a00,
0x3e0d400590e505149a8b26512ac3e738012ba4c9e9d25a3d2c2c15c063dd2ef4ae81fe2e,
0x773be79279ecfa09438ac0b9d520f6ce02a823d22960892e1909249c05f47161aa6512ac,
0xe748f1e8f07bc24573ea8026b175c2ec66749d369f5ce0049f1e8f0b52e4a7c0042a01a0,
0xcb055373fcabcea42133ce32a0087412873c8ac0a02914c219e7520e5062c349c2245b6c,
0xb398d8400e639aab59ae4c1d707b27346b826f6e774ffd01f178cceaa532f239a81e9121,
0x18e4b422a0b6679800ac596220398becc75e7d8018595ac425cd55acd72612c75c1e6364,
0xeb8039bd3a7858c799c48abaa0071822bf810b18713cd00253994f0464b0261e6000c6f3,
0xe63bfaaae460aa4938c081baf4f71d7c2b6dbf1ad3445d76bc3dcc003cc63a1d38545d7e,
0x49d5c8cc30aa4938c0e27aa9a35df80e06a5760010286503aa00a4cae4f4ea84968f4b,
0x8150e8bac8b016f2305db362f39763e96ab5002bb0c2aed803aaaa4426a174690cdc81d9,
0x9cf242ef4440a81a62d876e922cc60dc21d000582bd85e6227e07a501b03db91cd64288,
0xbb9602200a06b216044306c3600cc60dc243005cee41b21da57a2d0d8024ebcc47664735,
0xcf76643329acdc27890784486f0915cedf7270a549a1b8ac09550b80d197a42d1c593289,
0x80162bf847196000b5a452c0ee3bf823021d574f51811924967097219ac277e2c0017988,
0x2485c276d22aaa1740a34057a42d8ab389c3dc6f37ac0671c892008ac59589941ab001d4,
0x4f518ef79d4b5da70213ed260c485a96495e62243350983c86f0915cc9200924967043,
0xba2b0000771e3aff5f8002093275e62247350ad2e42134410e05d5914f1def0d35d0b649,
0x9dcdc01178cce50ae27d00152a72a33800be604685272548a401bcdeb019c725a80244f0,
0x6e04bbadd9c37adc54ab4fc7e0071387b85a8bd2a3499ce052fa6246e34ce4ca25e86a,
0x4180200efd6698185bc467ee20602e045483e24df875fdc2d45e8300458fd791820d9a83,
0x601b10830048e6b214426e05d5a050e8b3c85bcea483c761c0d9156090b738d499c199f,
0xa4529c283938c48e949ec01dfa72480178834a4f5190077bce43329ae9ee0090686ad981,
0x815028745d669a165bb8ab054a517af5e3529b960fc580057f08e3568002c15ec20c0049,
0x812aa027ee1847880f006e16bba3f0002c1541cfd7988cfbbc0f4a7081b03db91cd64288,
0xbf823021d574f5180f9249670434b84cd77e078017988cf76643329a84f124307c89e01b,
0x8f3854a1b0003f83b7e16e0fdc4dd9c0e3bd6e04400b66337b9849ea4015a58a452c0ee3,
0xb493b4e1ed79624845b5898019fce84cb0000da629b20572309b1cba924010b80d003a00,
0x125c65fa452a3ce146d312f98865184d20335ff0206248015d3d461b8c8efc081afe26,
0x2c0940006c08a83535b889266fa331c22a255489400d27b4a0e742330024065bfe040c4e,
0xb8479c23fcc13928ae9ea329cef304328146d3eb84c1f06a635025bf8aad2099c5acde45,
0xa6e041049000457ec167bfc3a865509b83b76f0944a00e572cf2260070492411454a914a,
0x95ba0b08da718dcb4a90646fe062c0023d4aa68224181c9184b00012b04c70ea6478c34a,
0x73580fc4e24f10e270ddb737a4900160c09490536ff1e03237224e27001d105959800108,
0x254d894009f62736e51da95b3252c0023ce10d98d839ae21c77470583744e4e004c2ab5a,
0x3cafde0efb7e8244ffdd344cc7359340ea4a003da5073a11cc01c438ee8e0b23c80098e4,
0x74ab9189526c72ea4d0013a8f4aa6df0112074a54b06387296572530d47261626e3eea4a,
0x27000944d8f384362860e6b8871dd1c160dd139280028a405afb204a53a142800536f920,
0x24d5dcd55acd71d76425162104d2747836280d80256ed0dd32f8ea2c0009a1b76cf27b27,
0xa95c3423f06b60ad35b88604938b48243000e21c774705840e86e28e92e2b4424802bade,
0x47278dc6012428314c0c00334c1e21c77470583744e240042a574e7049e4065bf9257e41,
0xaad64501b003ad01594739848008942ac41b0006e1b5783d71cd5bb13adc756a452a3ce1,
0x618af59589d830e9ec829b1e7086c3000e243f7427004461d579e86d1a24add91bce6,
0xaf1240158b34c2ab63744140641003d4061bac442af30aad8e0a28004465955abd89cc1b,
0x874b2ab5e82d9612e60c000073124d9612e6aad66b93075c1ec9673192400edab564c6e8,
0x86904004124c3a5955af416cb09730a00001014aa5dcfe8747a52fe0edf85b80c0a08249,
0xcb3c45fa724803a98e3281e95810312400b613755270aaad6882e6abc34236008802bb62,
0x18cc34fc0820940087044c09449c9faa496f6dd69b9cbb3386ee03d2295d6033ff0265,
0x37e2c0d97bf3789200303aab3800b1040155ad105cd5786d80934993d3aa04a12a50c025,
0x994e242b9779044c497356ebaebab41fa785039040159ae681d6160ac1c5d5bc02b9d295,
0xb68e08baa228037503a1e8a2a1ea96843f4106c5ad8898a13400b6136578849002511924,
0x3b368ac0022c0cac75e4938ac006db2cf056002e190bb3d13801a20f54b420db60267023,
0xdbf0c92410039ab75d75d5a0e63a7b8f6fb9e1924c0a2489b9744de271b8fc82b2e79275,
0x46958014995c9e9d25a3d2c8256acd71d6160ad6ec98031baa9eb6131f00eefd00bafcde,
0x6d19401222d5d0b400d56ac3c58003aeb6e6ae41cad4803e3b2ede2b0002c15c04fdd4ed,
0xe49da2f194e16c005b2d16801b7dcf0cca65000783f520f80375bce371f91bee4f00ea76,
0xdd312371a4ca24d53b7c389be9d1f80387c68a99a2f19449bc00b85dc6c6099330038fc8,
0xadd760e580fe8a066571d2294e14f238dd9c094ce70402d34de352d0dc07fd42d9bf70fa,
0xb209400259855c830e08c2927064a7561940a349d79239ac847f56b23ac22002b5675ae6,
0x49c828492baa97800b160012490cc8820095cf211279e90000ea76a947e00ab569d730,
0xa0e8c383400312345b7a4ea3e4c96a40fa4c006d36a1e328019ca953b00c45b003a47e3f,
0x360c94d6c199b001178ca24e2002670f8dc7e47262f193b225951a3780098fa260006817,
0x70ab916074ac8e6b88bfc851106d2404ca3499ce05a6f8a9c4d8bb9a1c1c8a716800e8a9,
0x64cf39c34003aeb6e6aad7261076a3ff40ee2016292d984159dec96f0ff017c0b0ee914b,
0x11801b4755d0bcef4b66c9e4a8f290022b1644a662882b62aca40da417144e3dbc9e46cc,
0x4fe846823dbf0f8dc7e4724ec520f801c748a50bc1ae16cdb13c099c4944794b684871ad,
0xcbc229327c9540102d005c2ec3e118004a2dacb98c15baec360ed481d0f45010f07ea541,
0xb8535a58005c046198d5ab54141f0036fb95a70de2eeeb3ff4e2da45c05e3d5d0d00007,
0x9ac5c47181f5a9ab6e0a3fb55768d08c008943c6c47766a9fc460023888417a10002716d,
0x42eb5f8554e140008943c6ca1762800314cd1b8f801274a23e10eac81624820a95c0321a,
0x7315401274a23f25081d3a8c9902c4904152b8684321a9a836d117284563145b54582939,
0x94ce7119389a67285cfbf19a5c814578dc7738e5426c00502870b066c358ff2e002b960,
0xe242074ea3264116582fc904023d08241200a4af315084a24f1d239ac180d218beb7229b,
0x1199a2a30a2c6af3534b6b80b2694df94644028038dc7e41e392d211800d927282511f92,
0xe3a1f8c32028001a0cb403001274a23f25081d3a8c9902c4904152b868636190d0346368,
0x8425127239ac1a43ad4d84a6738081a73e5c81033421e789197aff0eed63490220dcd1a8,
0xff278bc7e402400b92708c01c411824015d6f634aa4076d65cd579802570bb02d25798a,
0x118c7421e7891f44b981c1082766188264ca3af695ee71b801234f814128623002ec1223,
0x86d5dd707acb993c8e373664f254a6501245e20dc0a006a07e07435cc048a9f228038bc7,
0x23ad172e120e40405823000515eb186cc7310d800c1057400c6e00aad6660ebab8240005,
0x46dd8db9a870c4e27000dc372762a511e11840ea4b47a5e488150323a8102318bb742f1,
0x13800c88b1388fa66d2385ae1990c8f434fd95c121f43b402eda695d1fb86b7e209c00e3,
0xc3667122a150008cb67dc9c4f1208b19c748e985b0d99c48a84e004a23e4b4b13e072461,
0x98004f27af8a82d48a581e4b7f4210c11249c04e7d6dbf3bc166bd45b12e1e27e9c2600,
0xa0ecc840a00448220f6337b99048050e04139e3bf501ea969cba8a4d13ed80da401c097f,
0x21f0f891538ae1771b19911333a491fdd8626b010004c8a9c14eb1549fc860010ea1fe0a,
0x350cc000771dfebe08c948e6b2145174bcacc63852a0a9995ed0530250484bd0ebff6ba7,
0x162f43bb519be886c48dc6912992d9a9e934050022a7053ac5527f218018f1b8d2253378,
0x409fd32210046e34894c9a8f6d716002be950b05455239ada2420b455b4ba53a082a6642,
0xb697443c363f12371544a662e6a5d82c007e0ebfd0da733bb84333dabe858c48a9c162a9,
0x9e2f30ef3a9012914ab8384320a1e82f420db448c3592020002c151548e6b689082c1a8a,
0xa147e75368b82c01c35bf1014000883d8cdee64128702488104f27af8a91e16a5c940800,
0xc9386e0230d4d463ac0682cb71a622f86ca4aa47408008a9c152a7671fcc4d606800e4f4,
0xabc366155ad576c0fb09812260adb9fa1e1d7fd26562793be6be654a23ea1252551e97cd,
0xe9b86ba8e869b9b20d00584155b71bae95d3c238692fd124f27b0e05001ccde896081400,
0xbf4940d8b244ce70fa6246e34894c9aa697b7104c01499e401dfa00780012e375d2294e6,
0x77c9741aeebbfc0db2c592267387d312371a44a64d534bdb884200a1eb353047f8ba9db2,
0xe19242600dc0386bba95bfddfa00700026218041205a0b41643941074e1152407002574e,
0x80681dcef9ec1287025426a0259a96cc3c0e000c48f52b80643535070867b0077e801c00,
0x1aeea56ff77e801400a452c0f25bfd3811009f681de15000582b80bee25d208a52541d4f,
0x978616c260209415b7e1b0b880400028501106d6dccdeaad66b9829841c1f2709ee02a0e,
0xace002c0d00182ab59ae0266040abbbc7fa0c04002d4ba749414000080a552ee7f43a3d2,
0xad575cc551384c015b07422b85573436ae0e004aea0ea06b9aaf5f98569db92118201c00,
0x3d21fe2fd603801270523d2925a3d2c1c0909d5c4ae675d760e4ddcb85c605050021b30,
0x755db2253bb69c748a5015c20e00436615aae8f9cc558424d430283502863285e233fb0,
0x3b3341d5b07c3661552a8ddcd081f57d42ed2a2801400abd91cd59ae03e1056078001237,
0x4366155ad1546ee62057ddbd4c6c200f49bfc9c11920700387c4e2f1f900aa4af279c9,
0x733ad1c6e6cc9d28231891f42150056dbc0eabb9ab35c203b47e0dbe52dc2a592d241e0f,
0x4b8e914a1bb842b0d9804eba55a4af278de846352893c73cddb238301b55912d0280157,
0x4052a9773fa12f020a00757985541e370180220f70180c015a0d83c00c50882b6e0f,
0x54ed8971f53058002905b1234a91ccd1cef24805801402e42f3fb017bff58150038c5a0f,
0x7681b5b81094ce7064081a73e0cd0879e2225edc43bb50b70c0a06006e1f416dd9c22bbd,
0x6b7541799be858c40600386050280292bcc5421289391cd60d214d85604346f3871b8e,
0xb50422f1843a26361515c7dab543f82c00b39b299f8150035c213a533882000158f18010,
0xa9686e0190d0f66a05dc1f817bb386f77fc06b8c0191f8ea980a00a9d52360c0002c1814,
0x757dbced16e580a0007d2294069384d1e94c90d1d5081d191c34fa822f20ed2c490d220,
0xd201c0149a64940c000080a552ee7f43a3d297860080362846af0d98556b55d2a8dc8005,
0x2041c7eed06e02914b0381a11976f752f97f708214b255e3643e3b8066e473590a220d02,
0x70a38dcd9939152823040000202954bb9fd0e8f4a5e180200d8a1102896b6e6aad66b930,
0xaec360e91468236fb9e181a964de21143ebc030000d255e07e05c4a1eea06060038e914a,
0x86c1c3ebc93916968f928200001014aa5dcfe8747a52f0c01006c5088144a0704bac6ee6,
0xca5b425add28e0a28a030000202954bb9fd0e8f4a5e180200d8a11028940e09758ddcd5d,
0x1281c12eb1bb9abb070302014b9939051e94514968f4b369b863a10f3c744c9823844138,
0x4019b26e4702f6fb9e193788060038dc34a058000202954bb9fd0e8f4a5e180200d8a05,
0xd0eeb8fc8e49d8a40100004052a9773fa1d1e94bc300401b1422051281c12eb735761b07,
0x4052a9773fa1d1e94bc300401b140a0704bac6e08052e40d4871edf72c9e1bc789c5
]

private def chunks_5 : List Nat := List.flatten [ch_5_0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_5_ok :
    checkRef 3 9 511 31 292 57 0x3c0000000000036800000000002ff000000000007fe000000000000000000002000000000000000000220000000000000000000000000000000002200200201c200c001f041d00208208200008008000200008200000004010104004010400000004440001440000040044444409400002090000000000000000000000000000000200000000004000000002000000000000000020000202000000000200640000007000000000000000000000000000000000000000000000000000000000000000000000000100000102012012000400010402aa20a8eac000000228000000000808808a68c000000000000000c92a00000000880820000000001000101649501001180402240020000021911111990000000000088088888800082082095555115540a2022c22dd15d5dcdc040044420c020028228b2ca2233e776f008088880601218600219441010640010003ba332a2b392000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000002022080000490088002490492440500810cd0158100141140101108010400000001008000001500800014040800800814019008440100001001c00000d81008000080001489c01044c9008000480000386538c2bd380b98d06013
      ((0, Nat.shiftLeft 1 124) :: (0, Nat.shiftLeft 1 132) :: F_0) chunks_5 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 132 (fun hT_132_0 => (split_var 124 (fun hT_124_0 => (split_var 126 (fun hT_126_0 => checkRef_sound leaf_0_ok a hT_126_0) (fun hF_126_1 => checkRef_sound leaf_1_ok a hF_126_1) hT_124_0)) (fun hF_124_2 => checkRef_sound leaf_2_ok a hF_124_2) hT_132_0)) (fun hF_132_3 => (split_var 124 (fun hT_124_3 => (split_var 122 (fun hT_122_3 => checkRef_sound leaf_3_ok a hT_122_3) (fun hF_122_4 => checkRef_sound leaf_4_ok a hF_122_4) hT_124_3)) (fun hF_124_5 => checkRef_sound leaf_5_ok a hF_124_5) hF_132_3)) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
