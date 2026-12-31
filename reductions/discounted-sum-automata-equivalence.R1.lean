import OMAStatements.S_discounted_sum_automata_equivalence

-- Reduction discounted-sum-automata-equivalence.R1 of Equivalence of nondeterministic discounted-sum automata
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_discounted_sum_automata_equivalence_R1

open OMA.S_discounted_sum_automata_equivalence

-- H1 is finite table compilation. At each B state enumerate all outgoing edges,
-- padding by repetitions to a common alphabet size (zero for an empty alphabet).
-- A letter selects one B edge. Keep all matching A edges and subtract the selected cost.
-- Invalid input tables can map to a zero-state table.
def H1 : Prop :=
  ∃ build : (ℕ × Aut × Aut) → ℕ × Aut, Computable build ∧
    ∀ (k : ℕ) (A B : Aut),
      let l := (build (k, A, B)).1
      let C := (build (k, A, B)).2
      (Valid l C ↔ Valid k A ∧ Valid k B) ∧
      (Valid k A → Valid k B →
        ∃ (p : ℕ → ℕ → ℕ) (s : ℕ → ℕ → ℕ) (r : ℕ → ℕ → ℚ) (d : ℕ → ℕ → ℕ),
        p 0 0 = 0 ∧
        (∀ b < B.1, ∀ z < l, (b, s b z, r b z, d b z) ∈ B.2) ∧
        (∀ b t u b', (b, t, u, b') ∈ B.2 →
          ∃ z < l, s b z = t ∧ r b z = u ∧ d b z = b') ∧
        ∀ a < A.1, ∀ b < B.1, ∀ z < l, ∀ q u,
          (p a b, z, u, q) ∈ C.2 ↔
            ∃ a' v, (a, s b z, v, a') ∈ A.2 ∧ q = p a' (d b z) ∧ u = v - r b z)

-- H2 only tests a finite tree, including the word of length zero.
def H2 : Prop :=
  ∃ test : ((ℚ × ℕ × Aut) × ℕ) → Bool, Computable test ∧
    ∀ (lam : ℚ) (l : ℕ) (C : Aut) (n : ℕ),
      test ((lam, l, C), n) = true ↔
        1 < lam ∧ Valid l C ∧
          ∀ w : List ℕ, (∀ z ∈ w, z < l) → w.length ≤ n →
            ∃ y, RunVal C.2 lam 0 w y ∧ y ≤ 0

-- H3 is the open effective height bound. A bad word must make EVERY run positive.
-- Only require it for products as above. All bounds are uniform in the discount.
def H3 : Prop :=
  ∃ cut : (ℚ × ℕ × Aut) → ℕ, Computable cut ∧
    ∀ (lam : ℚ) (k : ℕ) (A B : Aut) (l : ℕ) (C : Aut),
      1 < lam → Valid k A → Valid k B → Valid l C →
      (∃ (p : ℕ → ℕ → ℕ) (s : ℕ → ℕ → ℕ) (r : ℕ → ℕ → ℚ) (d : ℕ → ℕ → ℕ),
        p 0 0 = 0 ∧
        (∀ b < B.1, ∀ z < l, (b, s b z, r b z, d b z) ∈ B.2) ∧
        (∀ b t u b', (b, t, u, b') ∈ B.2 →
          ∃ z < l, s b z = t ∧ r b z = u ∧ d b z = b') ∧
        ∀ a < A.1, ∀ b < B.1, ∀ z < l, ∀ q u,
          (p a b, z, u, q) ∈ C.2 ↔
            ∃ a' v, (a, s b z, v, a') ∈ A.2 ∧ q = p a' (d b z) ∧ u = v - r b z) →
      (∃ w : List ℕ, (∀ z ∈ w, z < l) ∧ ∀ y, RunVal C.2 lam 0 w y → 0 < y) →
      ∃ w : List ℕ, (∀ z ∈ w, z < l) ∧ w.length ≤ cut (lam, l, C) ∧
        ∀ y, RunVal C.2 lam 0 w y → 0 < y

lemma run_finite (A : Aut) (lam : ℚ) (q : ℕ) (w : List ℕ) :
    {v | RunVal A.2 lam q w v}.Finite := by
  induction w generalizing q with
  | nil =>
    apply (Set.finite_singleton (0 : ℚ)).subset
    intro v hv
    cases hv
    rfl
  | cons t w ih =>
    let costs := fun e : ℕ × ℕ × ℚ × ℕ =>
      (fun v => e.2.2.1 + v / lam) '' {v | RunVal A.2 lam e.2.2.2 w v}
    have fin : (⋃ e ∈ A.2, costs e).Finite :=
      A.2.finite_toSet.biUnion fun e _ => (ih e.2.2.2).image _
    apply fin.subset
    intro v hv
    cases hv with
    | cons edge tail => exact Set.mem_iUnion₂.mpr ⟨_, edge, _, tail, rfl⟩

lemma minimum {k : ℕ} {A : Aut} (lam : ℚ) (ha : Valid k A)
    (w : List ℕ) (ok : ∀ t ∈ w, t < k) : ∃ v, HasValue lam A w v := by
  apply (run_finite A lam 0 w).isCompact.exists_isLeast
  suffices h : ∀ q < A.1, ∃ v, RunVal A.2 lam q w v from h 0 ha.1
  induction w with
  | nil => exact fun q _ => ⟨0, .nil q⟩
  | cons t w ih =>
    intro q hq
    obtain ⟨⟨i, j, u, a'⟩, he, hi, hj⟩ := ha.2.2 q hq t (ok t (by simp))
    change i = q at hi
    change j = t at hj
    subst i j
    obtain ⟨v, hv⟩ := ih (fun x hx => ok x (by simp [hx])) a' (ha.2.1 _ he).2.2
    exact ⟨_, .cons he hv⟩

-- The two inductions need opposite inclusions of cost sets. In particular no
-- minimization or determinization of A is used to translate runs.
lemma comparison {k l : ℕ} {A B C : Aut} (lam : ℚ) (ha : Valid k A) (hb : Valid k B)
    (prod : ∃ (p : ℕ → ℕ → ℕ) (s : ℕ → ℕ → ℕ) (r : ℕ → ℕ → ℚ) (d : ℕ → ℕ → ℕ),
        p 0 0 = 0 ∧
        (∀ b < B.1, ∀ z < l, (b, s b z, r b z, d b z) ∈ B.2) ∧
        (∀ b t u b', (b, t, u, b') ∈ B.2 →
          ∃ z < l, s b z = t ∧ r b z = u ∧ d b z = b') ∧
        ∀ a < A.1, ∀ b < B.1, ∀ z < l, ∀ q u,
          (p a b, z, u, q) ∈ C.2 ↔
            ∃ a' v, (a, s b z, v, a') ∈ A.2 ∧ q = p a' (d b z) ∧ u = v - r b z) :
    (∀ zs : List ℕ, (∀ z ∈ zs, z < l) → ∃ y, RunVal C.2 lam 0 zs y ∧ y ≤ 0) ↔
    (∀ w : List ℕ, (∀ t ∈ w, t < k) → ∀ v, RunVal B.2 lam 0 w v →
      ∃ x, RunVal A.2 lam 0 w x ∧ x ≤ v) := by
  obtain ⟨p, s, r, d, start, edgeB, covers, step⟩ := prod
  constructor
  · intro accept w _ v run
    have encode : ∀ b w v, RunVal B.2 lam b w v →
        ∃ zs : List ℕ, (∀ z ∈ zs, z < l) ∧
          ∀ a < A.1, ∀ y, RunVal C.2 lam (p a b) zs y → RunVal A.2 lam a w (y + v) := by
      intro b u x h
      induction h with
      | nil b =>
        refine ⟨[], by simp, ?_⟩
        intro a _ y h
        cases h
        rw [add_zero]
        exact .nil a
      | @cons b t b' wt v' u e _ ih =>
        obtain ⟨z, hz, hsym, hw, hd⟩ := covers b t wt b' e
        subst t wt b'
        obtain ⟨zs, good, back⟩ := ih
        refine ⟨z :: zs, ?_, ?_⟩
        · exact List.forall_mem_cons.mpr ⟨hz, good⟩
        intro a hq y h
        cases h with
        | cons edge tail =>
          obtain ⟨a', f, ef, rfl, rfl⟩ :=
            (step a hq b (hb.2.1 _ e).1 z hz _ _).mp edge
          have rt := back a' (ha.2.1 _ ef).2.2 _ tail
          convert RunVal.cons ef rt using 1 <;> ring
    obtain ⟨zs, good, back⟩ := encode 0 w v run
    obtain ⟨y, hy, le⟩ := accept zs good
    exact ⟨y + v, back 0 ha.1 y (by rw [start]; exact hy), by linarith⟩
  · intro dominates zs good
    have decode : ∀ b < B.1, ∃ w : List ℕ, ∃ v, (∀ t ∈ w, t < k) ∧
        RunVal B.2 lam b w v ∧
        ∀ a < A.1, ∀ x, RunVal A.2 lam a w x → RunVal C.2 lam (p a b) zs (x - v) := by
      induction zs with
      | nil =>
        intro b _
        refine ⟨[], 0, by simp, .nil _, ?_⟩
        intro a _ x h
        cases h
        rw [sub_zero]
        exact .nil _
      | cons z zs ih =>
        intro b hq
        have hz := good z (by simp)
        have eb := edgeB b hq z hz
        obtain ⟨w, v, hw, run, liftTail⟩ :=
          ih (fun t ht => good t (by simp [ht])) (d b z) (hb.2.1 _ eb).2.2
        refine ⟨s b z :: w, _, ?_, .cons eb run, ?_⟩
        · exact List.forall_mem_cons.mpr ⟨(hb.2.1 _ eb).2.1, hw⟩
        intro a hq' x h
        cases h with
        | cons edge tail =>
          have rt := liftTail _ (ha.2.1 _ edge).2.2 _ tail
          have ec := (step a hq' b hq z hz _ _).mpr ⟨_, _, edge, rfl, rfl⟩
          convert RunVal.cons ec rt using 1 <;> ring
    obtain ⟨w, v, hw, run, liftA⟩ := decode 0 hb.1
    obtain ⟨x, hx, le⟩ := dominates w hw v run
    have h := liftA 0 ha.1 x hx
    rw [start] at h
    exact ⟨_, h, sub_nonpos.mpr le⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_discounted_sum_automata_equivalence.main := by
  rintro ⟨build, cb, builds⟩ ⟨test, ct, tests⟩ ⟨cut, cc, short⟩
  let machine := fun x : ℚ × ℕ × Aut × Aut => (x.1, build x.2)
  let one := fun x => test (machine x, cut (machine x))
  let swap := fun x : ℚ × ℕ × Aut × Aut => (x.1, x.2.1, x.2.2.2, x.2.2.1)
  have cm : Computable machine := Computable.fst.pair (cb.comp Computable.snd)
  have co : Computable one := ct.comp (cm.pair (cc.comp cm))
  have cs : Computable swap :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      ((Computable.snd.comp (Computable.snd.comp Computable.snd)).pair
       (Computable.fst.comp (Computable.snd.comp Computable.snd))))
  have spec (lam : ℚ) (k : ℕ) (A B : Aut) :
      one (lam, k, A, B) = true ↔ 1 < lam ∧ Valid k A ∧ Valid k B ∧
        ∀ w : List ℕ, (∀ t ∈ w, t < k) → ∀ v, RunVal B.2 lam 0 w v →
          ∃ x, RunVal A.2 lam 0 w x ∧ x ≤ v := by
    let l := (build (k, A, B)).1
    let C := (build (k, A, B)).2
    change test ((lam, l, C), cut (lam, l, C)) = true ↔ _
    rw [tests]
    obtain ⟨valid, pack⟩ := builds k A B
    constructor
    · rintro ⟨hl, hc, small⟩
      obtain ⟨ha, hb⟩ := valid.mp hc
      refine ⟨hl, ha, hb, (comparison lam ha hb (pack ha hb)).mp ?_⟩
      intro w hw
      by_contra bad
      have pos : ∀ y, RunVal C.2 lam 0 w y → 0 < y := by
        intro y hy
        exact lt_of_not_ge fun le => bad ⟨y, hy, le⟩
      obtain ⟨u, hu, le, allpos⟩ :=
        short lam k A B l C hl ha hb hc (pack ha hb) ⟨w, hw, pos⟩
      obtain ⟨y, hy, hy0⟩ := small u hu le
      exact (not_lt_of_ge hy0) (allpos y hy)
    · rintro ⟨hl, ha, hb, dom⟩
      exact ⟨hl, valid.mpr ⟨ha, hb⟩, fun w hw _ =>
        (comparison lam ha hb (pack ha hb)).mpr dom w hw⟩
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun x => one x && one (swap x), Primrec.and.to_comp.comp co (co.comp cs), ?_⟩
  funext ⟨lam, k, A, B⟩
  apply propext
  change OMA.S_discounted_sum_automata_equivalence.Equiv (lam, k, A, B) ↔
    (one (lam, k, A, B) && one (lam, k, B, A)) = true
  rw [Bool.and_eq_true, spec, spec]
  constructor
  · rintro ⟨hl, ha, hb, eq⟩
    refine ⟨⟨hl, ha, hb, ?_⟩, ⟨hl, hb, ha, ?_⟩⟩
    · intro w hw v hv
      obtain ⟨u, hu⟩ := minimum lam hb w hw
      exact ⟨u, ((eq w hw u).mpr hu).1, hu.2 hv⟩
    · intro w hw v hv
      obtain ⟨u, hu⟩ := minimum lam ha w hw
      exact ⟨u, ((eq w hw u).mp hu).1, hu.2 hv⟩
  · rintro ⟨⟨hl, ha, hb, ab⟩, ⟨_, _, _, ba⟩⟩
    refine ⟨hl, ha, hb, ?_⟩
    intro w hw v
    constructor
    · intro hv
      obtain ⟨u, hu, le⟩ := ba w hw v hv.1
      have low : ∀ y, RunVal B.2 lam 0 w y → v ≤ y := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := ab w hw y hy
        exact (hv.2 hx).trans hxy
      exact ⟨(le_antisymm le (low u hu)) ▸ hu, fun {y} => low y⟩
    · intro hv
      obtain ⟨u, hu, le⟩ := ab w hw v hv.1
      have low : ∀ y, RunVal A.2 lam 0 w y → v ≤ y := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := ba w hw y hy
        exact (hv.2 hx).trans hxy
      exact ⟨(le_antisymm le (low u hu)) ▸ hu, fun {y} => low y⟩

end OMA.R_discounted_sum_automata_equivalence_R1
