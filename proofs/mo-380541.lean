import OMAStatements.S_mo_380541

-- Source: https://mathoverflow.net/questions/380541 (abx's frame construction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f92b19a7ac77136f1604dbafca5be7ac37629161/proofs/mo-380541.lean

open OMA.S_mo_380541
open Set
open scoped BigOperators LinearAlgebra.Projectivization

private theorem indep_coord {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → Quad r) (f : ι → Monomial r)
    (h : ∀ i j, q i (f j) = if i = j then 1 else 0) : LinearIndependent ℂ q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hh := congrFun ha (f i)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, mul_ite] using hh

/-- Differences from a common anchor have independent nonanchor coordinates. -/
private theorem indep_diff {r : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Monomial r) (hf : Function.Injective f) (p : Monomial r) (hp : ∀ i, f i ≠ p) :
    LinearIndependent ℂ (fun i => mono (f i) - mono p) := by
  classical
  apply indep_coord _ f
  intro i j
  simp [mono, Pi.single_apply, hf.eq_iff, hp j, (hp j).symm, eq_comm]

@[simp] private theorem eval_mono {r : ℕ} (p : Monomial r) (x : Vec r) :
    evalQuad (mono p) x = x p.val.1 * x p.val.2 := by
  classical
  simp [evalQuad, mono, Pi.single_apply, ite_mul]

@[simp] private theorem eval_sub {r : ℕ} (q q' : Quad r) (x : Vec r) :
    evalQuad (q-q') x = evalQuad q x - evalQuad q' x := by
  simp [evalQuad, sub_mul, Finset.sum_sub_distrib]

private noncomputable def axis {r : ℕ} (i : Fin r) : Vec r := Pi.single i 1

private theorem axis_mul {r : ℕ} (i a b : Fin r) (h : ¬ (a = i ∧ b = i)) :
    axis i a * axis i b = 0 := by
  by_cases ha : a = i
  · have hb : b ≠ i := fun hb => h ⟨ha,hb⟩
    simp [axis, Pi.single_apply, hb, ne_comm]
  · simp [axis, Pi.single_apply, ha, ne_comm]

private theorem axis_ne_zero {r : ℕ} (i : Fin r) : axis i ≠ 0 := by
  intro hi
  have hh := congrFun hi i
  simp [axis] at hh

private noncomputable def axisPoint {r : ℕ} (i : Fin r) : ℙ ℂ (Vec r) :=
  Projectivization.mk ℂ (axis i) (axis_ne_zero i)

private theorem axis_inj (r : ℕ) : Function.Injective (axisPoint (r := r)) := by
  classical
  intro i j h
  by_contra hij
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have he := congrFun hc i
  simp [axis, Pi.single_apply, hij, ne_comm] at he

private theorem exists_coord_ne_zero {r : ℕ} {x : Vec r} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private theorem axis_of_sparse {r : ℕ} {x : Vec r} (hx : x ≠ 0) {i : Fin r}
    (hzero : ∀ j, j ≠ i → x j = 0) :
    Projectivization.mk ℂ x hx = axisPoint i := by
  classical
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨x i, ?_⟩
  ext j
  by_cases h : j=i
  · subst j
    simp [axis]
  · simp [axis, Pi.single_apply, h, ne_comm, hzero j h]

private theorem axes_result (r k : ℕ) (hk : k ≤ r) :
    LinearIndependent ℂ (axisQuad (r := r) (k := k)) ∧
      (baseLocus (axisQuad (r := r) (k := k))).Finite ∧
      (baseLocus (axisQuad (r := r) (k := k))).ncard = k := by
  classical
  let f (i : Fin k) := axisPoint (Fin.castLE hk i)
  have he : baseLocus (axisQuad (r := r) (k := k)) = range f := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl, hvan⟩
      obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
      have hi' : i.val < k := by
        by_contra hbad
        let t : AxisIndex r k := ⟨squarePos i, fun h => hbad h.2⟩
        have h := hvan t
        exact (mul_ne_zero hi hi) (by simpa [axisQuad, t, squarePos] using h)
      have hz (j : Fin r) (hj : j ≠ i) : x j = 0 := by
        rcases lt_or_gt_of_ne hj with h | h
        · let t : AxisIndex r k := ⟨⟨(j,i),h.le⟩, fun hh => h.ne hh.1⟩
          have hp : x j * x i = 0 := by simpa [axisQuad, t] using hvan t
          grind
        · let t : AxisIndex r k := ⟨⟨(i,j),h.le⟩, fun hh => h.ne hh.1⟩
          have hp : x i * x j = 0 := by simpa [axisQuad, t] using hvan t
          grind
      exact ⟨⟨i.val,hi'⟩, (axis_of_sparse hx hz).symm⟩
    · rintro ⟨i, rfl⟩
      let j := Fin.castLE hk i
      refine ⟨axis j, axis_ne_zero j, rfl, fun t => ?_⟩
      rw [axisQuad, eval_mono]
      have hbad : ¬ (t.val.val.1 = j ∧ t.val.val.2 = j) := by grind
      exact axis_mul j _ _ hbad
  have hfi : Function.Injective f := (axis_inj r).comp (Fin.castLE_injective hk)
  refine ⟨?_, he ▸ finite_range f, ?_⟩
  · apply indep_coord _ Subtype.val
    intro i j
    simp [axisQuad, mono, Pi.single_apply, Subtype.val_inj, eq_comm]
  · rw [he, ncard_range_of_injective hfi]
    simp

private theorem spare (n : ℕ) (i j : Fin (n+3)) :
    ∃ k : Fin (n+3), k ≠ i ∧ k ≠ j :=
  Fin.exists_ne_and_ne_of_two_lt i j (by omega)

private theorem frame_products (n : ℕ) (x : Vec (n+3))
    (h : ∀ p : FrameIndex n, evalQuad (frameQuad p) x = 0) :
    ∀ i j : Fin (n+3), i ≠ j → x i * x j = x 0 * x 1 := by
  have hsorted (i j : Fin (n+3)) (hij : i < j) : x i * x j = x 0 * x 1 := by
    let p : Monomial (n+3) := ⟨(i,j),hij.le⟩
    by_cases hp : p = anchor n
    · have he := congrArg Subtype.val hp
      change (i,j) = (0,1) at he
      rw [Prod.mk.injEq] at he
      rw [he.1, he.2]
    · exact sub_eq_zero.mp (by simpa [frameQuad, p, anchor] using h ⟨p,hij,hp⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hh | hh
  · exact hsorted i j hh
  · grind

private theorem ones_ne_zero (n : ℕ) : (1 : Vec (n+3)) ≠ 0 := by simp

private noncomputable def framePoint (n : ℕ) : Option (Fin (n+3)) → ℙ ℂ (Vec (n+3))
  | none => Projectivization.mk ℂ 1 (ones_ne_zero n)
  | some i => axisPoint i

private theorem framePoint_inj (n : ℕ) : Function.Injective (framePoint n) := by
  have hne (i : Fin (n+3)) : framePoint n none ≠ framePoint n (some i) := by
    intro h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    obtain ⟨j,hji,_⟩ := spare n i i
    have hh := congrFun hc j
    simp [axis, Pi.single_apply, hji, ne_comm] at hh
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (hne _ h)
  · exact False.elim (hne _ h.symm)
  · congr 1
    exact axis_inj _ h

private theorem frame_result (n : ℕ) :
    LinearIndependent ℂ (frameQuad (n := n)) ∧
      (baseLocus (frameQuad (n := n))).Finite ∧
      (baseLocus (frameQuad (n := n))).ncard = n+4 := by
  classical
  have he : baseLocus (frameQuad (n := n)) = range (framePoint n) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl,hxQ⟩
      have hh := frame_products n x hxQ
      by_cases hz : x 0 * x 1 = 0
      · obtain ⟨i,hi⟩ := exists_coord_ne_zero hx
        have hz' (j : Fin (n+3)) (hj : j ≠ i) : x j = 0 :=
          (mul_eq_zero.mp ((hh j i hj).trans hz)).resolve_right hi
        exact ⟨some i, (axis_of_sparse hx hz').symm⟩
      · have hnz (i : Fin (n+3)) : x i ≠ 0 := by
          obtain ⟨j,hj,_⟩ := spare n i i
          intro H
          exact hz ((hh j i hj).symm.trans (by simp [H]))
        have hall (i : Fin (n+3)) : x i = x 0 := by
          obtain ⟨j,hji,hj0⟩ := spare n i 0
          exact mul_right_cancel₀ (hnz j)
            ((hh i j (Ne.symm hji)).trans (hh 0 j (Ne.symm hj0)).symm)
        refine ⟨none, ?_⟩
        symm
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨x 0, by ext i; simp [hall i]⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | none => exact ⟨1,ones_ne_zero n,rfl,by simp [frameQuad, anchor]⟩
      | some i =>
        refine ⟨axis i,axis_ne_zero i,rfl, fun q => ?_⟩
        have hz (a b : Fin (n+3)) (hab : a ≠ b) : axis i a * axis i b = 0 :=
          axis_mul i a b fun h => hab (h.1.trans h.2.symm)
        simp only [frameQuad, eval_sub, eval_mono]
        rw [hz _ _ q.property.1.ne]
        change 0 - (axis i 0 * axis i 1) = 0
        rw [hz 0 1 (by intro h; have hv := congrArg Fin.val h; change 0 = 1 at hv; omega), sub_zero]
  refine ⟨?_, he ▸ finite_range (framePoint n), ?_⟩
  · exact indep_diff (ι := FrameIndex n) Subtype.val Subtype.val_injective (anchor n)
      fun i => i.property.2
  · rw [he, ncard_range_of_injective (framePoint_inj n)]
    simp [Nat.card_eq_fintype_card, add_comm]
    omega

private def signVec (s : Fin 2 → Bool) : Vec 3 :=
  Fin.cases 1 (fun i => if s i then 1 else -1)

private theorem signVec_ne (s : Fin 2 → Bool) : signVec s ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [signVec] at hh

private noncomputable def signPoint (s : Fin 2 → Bool) : ℙ ℂ (Vec 3) :=
  Projectivization.mk ℂ (signVec s) (signVec_ne s)

private theorem signPoint_inj : Function.Injective signPoint := by
  intro s t h
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h₀ := congrFun hc 0
  have h₁ : c = 1 := by simpa [signVec] using h₀
  funext i
  have hh := congrFun hc i.succ
  cases hs : s i <;> cases ht : t i
  · rfl
  · have he : (1 : ℂ) = -1 := by simpa [signVec, h₁, hs, ht] using hh
    grind
  · have he : (-1 : ℂ) = 1 := by simpa [signVec, h₁, hs, ht] using hh
    grind
  · rfl

private theorem sign_result :
    LinearIndependent ℂ signQuad ∧ (baseLocus signQuad).Finite ∧ (baseLocus signQuad).ncard = 4 := by
  classical
  have he : baseLocus signQuad = range signPoint := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl,hvan⟩
      have h (i : Fin 2) : x i.succ * x i.succ = x 0 * x 0 :=
        sub_eq_zero.mp (by simpa [signQuad, squarePos] using hvan i)
      have hsign (i : Fin 2) : x i.succ = x 0 ∨ x i.succ = -(x 0) := by grind
      let s (i : Fin 2) := decide (x i.succ = x 0)
      refine ⟨s, ?_⟩
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨x 0, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [signVec]
      · by_cases hj : x j.succ = x 0
        · simp [signVec,s,hj]
        · have hh := (hsign j).resolve_left hj
          have hs : s j = false := by simp [s,hj]
          simp [signVec,hs,hh]
    · rintro ⟨s,rfl⟩
      refine ⟨signVec s,signVec_ne s,rfl, fun i => ?_⟩
      cases hs : s i <;> norm_num [signQuad, squarePos, signVec, hs]
  refine ⟨?_, he ▸ finite_range signPoint, ?_⟩
  · refine indep_diff (fun i : Fin 2 => squarePos i.succ) ?_ (squarePos 0) ?_
    · intro i j e
      exact Fin.succ_injective _ (congrArg (fun p : Monomial 3 => p.val.1) e)
    · intro j e
      exact Fin.succ_ne_zero j (congrArg (fun p : Monomial 3 => p.val.1) e)
  · rw [he, ncard_range_of_injective signPoint_inj]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_380541.main := by
  exact ⟨axes_result, frame_result, sign_result⟩
