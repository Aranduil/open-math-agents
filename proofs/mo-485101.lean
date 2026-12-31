import OMAStatements.S_mo_485101

namespace OMA.S_mo_485101.Counterexample

universe u

private structure V (k : ℚ) : Type u where
  c0 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  lift : PUnit.{u + 1}

private theorem V.ext {k : ℚ} {a b : V.{u} k}
    (h0 : a.c0 = b.c0) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  obtain ⟨a0, a2, a3, a4, ⟨⟩⟩ := a
  obtain ⟨b0, b2, b3, b4, ⟨⟩⟩ := b
  congr

private instance {k : ℚ} : Zero (V.{u} k) := ⟨⟨0, 0, 0, 0, PUnit.unit⟩⟩
private instance {k : ℚ} : One (V.{u} k) := ⟨⟨1, 0, 0, 0, PUnit.unit⟩⟩
private instance {k : ℚ} : Add (V.{u} k) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, PUnit.unit⟩⟩
private instance {k : ℚ} : Neg (V.{u} k) :=
  ⟨fun a => ⟨-a.c0, -a.c2, -a.c3, -a.c4, PUnit.unit⟩⟩
private instance {k : ℚ} : Mul (V.{u} k) :=
  ⟨fun a b => ⟨a.c0 * b.c0, a.c0 * b.c2 + a.c2 * b.c0, a.c0 * b.c3 + a.c3 * b.c0,
    a.c0 * b.c4 + a.c4 * b.c0 + k * a.c2 * b.c2, PUnit.unit⟩⟩
private instance {k : ℚ} : SMul ℚ (V.{u} k) :=
  ⟨fun q a => ⟨q * a.c0, q * a.c2, q * a.c3, q * a.c4, PUnit.unit⟩⟩

private theorem zeroCoord {k : ℚ} :
    (0 : V.{u} k).c0 = 0 ∧ (0 : V.{u} k).c2 = 0 ∧
    (0 : V.{u} k).c3 = 0 ∧ (0 : V.{u} k).c4 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem oneCoord {k : ℚ} :
    (1 : V.{u} k).c0 = 1 ∧ (1 : V.{u} k).c2 = 0 ∧
    (1 : V.{u} k).c3 = 0 ∧ (1 : V.{u} k).c4 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem addCoord {k : ℚ} (a b : V.{u} k) :
    (a + b).c0 = a.c0 + b.c0 ∧ (a + b).c2 = a.c2 + b.c2 ∧
    (a + b).c3 = a.c3 + b.c3 ∧ (a + b).c4 = a.c4 + b.c4 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem negCoord {k : ℚ} (a : V.{u} k) :
    (-a).c0 = -a.c0 ∧ (-a).c2 = -a.c2 ∧
    (-a).c3 = -a.c3 ∧ (-a).c4 = -a.c4 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem mulCoord {k : ℚ} (a b : V.{u} k) :
    (a * b).c0 = a.c0 * b.c0 ∧
    (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 ∧
    (a * b).c3 = a.c0 * b.c3 + a.c3 * b.c0 ∧
    (a * b).c4 = a.c0 * b.c4 + a.c4 * b.c0 + k * a.c2 * b.c2 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem smulCoord {k : ℚ} (q : ℚ) (a : V.{u} k) :
    (q • a).c0 = q * a.c0 ∧ (q • a).c2 = q * a.c2 ∧
    (q • a).c3 = q * a.c3 ∧ (q • a).c4 = q * a.c4 :=
  ⟨rfl, rfl, rfl, rfl⟩

private instance {k : ℚ} : CommRing (V.{u} k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub a b := a + -b
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := by apply V.ext <;> simp only [addCoord] <;> ring
  zero_add a := by apply V.ext <;> simp only [addCoord, zeroCoord] <;> ring
  add_zero a := by apply V.ext <;> simp only [addCoord, zeroCoord] <;> ring
  neg_add_cancel a := by
    apply V.ext <;> simp only [addCoord, zeroCoord, negCoord] <;> ring
  add_comm a b := by apply V.ext <;> simp only [addCoord] <;> ring
  left_distrib a b c := by
    apply V.ext <;> simp only [addCoord, mulCoord] <;> ring
  right_distrib a b c := by
    apply V.ext <;> simp only [addCoord, mulCoord] <;> ring
  zero_mul a := by apply V.ext <;> simp only [mulCoord, zeroCoord] <;> ring
  mul_zero a := by apply V.ext <;> simp only [mulCoord, zeroCoord] <;> ring
  mul_assoc a b c := by apply V.ext <;> simp only [mulCoord] <;> ring
  one_mul a := by apply V.ext <;> simp only [mulCoord, oneCoord] <;> ring
  mul_one a := by apply V.ext <;> simp only [mulCoord, oneCoord] <;> ring
  mul_comm a b := by apply V.ext <;> simp only [mulCoord] <;> ring

private def scalar {k : ℚ} (q : ℚ) : V.{u} k := ⟨q, 0, 0, 0, PUnit.unit⟩

private instance {k : ℚ} : Algebra ℚ (V.{u} k) where
  algebraMap :=
    { toFun := scalar
      map_one' := rfl
      map_mul' := fun a b => by
        change scalar (a * b) = (scalar a : V k) * scalar b
        apply V.ext <;> simp [mulCoord, scalar]
      map_zero' := rfl
      map_add' := fun a b => by
        change scalar (a + b) = (scalar a : V k) + scalar b
        apply V.ext <;> simp [addCoord, scalar] }
  commutes' _ _ := mul_comm _ _
  smul_def' q a := by
    change q • a = scalar q * a
    apply V.ext <;> simp [mulCoord, smulCoord, scalar]

private def grade (k : ℚ) (n : ℕ) : Submodule ℚ (V.{u} k) where
  carrier := {a | (n ≠ 0 → a.c0 = 0) ∧ (n ≠ 2 → a.c2 = 0) ∧
    (n ≠ 3 → a.c3 = 0) ∧ (n ≠ 4 → a.c4 = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨a0, a2, a3, a4⟩ ⟨b0, b2, b3, b4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [addCoord]
    · rw [a0 h, b0 h, add_zero]
    · rw [a2 h, b2 h, add_zero]
    · rw [a3 h, b3 h, add_zero]
    · rw [a4 h, b4 h, add_zero]
  smul_mem' := by
    rintro q a ⟨a0, a2, a3, a4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [smulCoord]
    · rw [a0 h, mul_zero]
    · rw [a2 h, mul_zero]
    · rw [a3 h, mul_zero]
    · rw [a4 h, mul_zero]

private theorem mem_grade {k : ℚ} {n : ℕ} {a : V.{u} k} :
    a ∈ grade k n ↔ (n ≠ 0 → a.c0 = 0) ∧ (n ≠ 2 → a.c2 = 0) ∧
    (n ≠ 3 → a.c3 = 0) ∧ (n ≠ 4 → a.c4 = 0) := Iff.rfl

private def partVal {k : ℚ} (n : ℕ) (a : V.{u} k) : V.{u} k :=
  ⟨if n = 0 then a.c0 else 0, if n = 2 then a.c2 else 0,
    if n = 3 then a.c3 else 0, if n = 4 then a.c4 else 0, PUnit.unit⟩

private def part (k : ℚ) (n : ℕ) : V.{u} k →ₗ[ℚ] grade k n where
  toFun a := ⟨partVal n a, by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact if_neg h⟩
  map_add' a b := by
    apply Subtype.ext
    change partVal n (a + b) = partVal n a + partVal n b
    apply V.ext <;> simp only [addCoord, partVal] <;> split_ifs <;> simp
  map_smul' q a := by
    apply Subtype.ext
    change partVal n (q • a) = q • partVal n a
    apply V.ext <;> simp only [smulCoord, partVal] <;> split_ifs <;> simp

private theorem part_coe {k : ℚ} (n : ℕ) (a : V.{u} k) :
    (part k n a : V.{u} k) = partVal n a := rfl

private theorem part_self {k : ℚ} {n : ℕ} (a : grade.{u} k n) :
    part k n a = a := by
  obtain ⟨h0, h2, h3, h4⟩ := mem_grade.mp a.property
  apply Subtype.ext
  apply V.ext <;> simp only [part_coe, partVal] <;> split_ifs with h
  all_goals first | rfl | exact (h0 h).symm | exact (h2 h).symm |
    exact (h3 h).symm | exact (h4 h).symm

private theorem part_other {k : ℚ} {n m : ℕ} (a : grade.{u} k n) (h : n ≠ m) :
    part k m a = 0 := by
  obtain ⟨h0, h2, h3, h4⟩ := mem_grade.mp a.property
  apply Subtype.ext
  apply V.ext <;> simp only [part_coe, partVal, Submodule.coe_zero, zeroCoord] <;>
    split_ifs with hm
  all_goals first | rfl | exact h0 (by omega) | exact h2 (by omega) |
    exact h3 (by omega) | exact h4 (by omega)

private theorem grade_zero {k : ℚ} {n : ℕ} {a : V.{u} k}
    (h : a ∈ grade k n) (h0 : n ≠ 0) (h2 : n ≠ 2) (h3 : n ≠ 3) (h4 : n ≠ 4) :
    a = 0 := by
  obtain ⟨a0, a2, a3, a4⟩ := mem_grade.mp h
  exact V.ext (a0 h0) (a2 h2) (a3 h3) (a4 h4)

private def decomp (k : ℚ) : V.{u} k →ₗ[ℚ] DirectSum ℕ (fun n => grade.{u} k n) :=
  (DirectSum.lof ℚ ℕ (fun n => grade k n) 0).comp (part k 0) +
  (DirectSum.lof ℚ ℕ (fun n => grade k n) 2).comp (part k 2) +
  (DirectSum.lof ℚ ℕ (fun n => grade k n) 3).comp (part k 3) +
  (DirectSum.lof ℚ ℕ (fun n => grade k n) 4).comp (part k 4)

private theorem internal (k : ℚ) : DirectSum.IsInternal (grade.{u} k) := by
  classical
  rw [DirectSum.IsInternal, Function.bijective_iff_has_inverse]
  refine ⟨decomp k, ?_, ?_⟩
  · intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of n a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases n with _ | _ | _ | _ | _ | n
      all_goals
        simp (disch := omega) only [decomp, LinearMap.add_apply, LinearMap.comp_apply, part_self,
          part_other, map_zero, zero_add, add_zero, DirectSum.lof_eq_of]
      all_goals
        have h : (a : V k) = 0 := grade_zero a.property (by omega) (by omega) (by omega) (by omega)
        have ha : a = 0 := Subtype.ext h
        rw [ha, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  · intro a
    simp only [decomp, LinearMap.add_apply, LinearMap.comp_apply, map_add,
      DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
    apply V.ext <;> norm_num [addCoord, part_coe, partVal]

private def diffVal {k : ℚ} (a : V.{u} k) : V.{u} k := ⟨0, 0, 0, a.c3, PUnit.unit⟩

private def diff (k : ℚ) : V.{u} k →ₗ[ℚ] V.{u} k where
  toFun := diffVal
  map_add' a b := by
    change diffVal (a + b) = diffVal a + diffVal b
    apply V.ext <;> simp [diffVal, addCoord]
  map_smul' q a := by
    change diffVal (q • a) = q • diffVal a
    apply V.ext <;> simp [diffVal, smulCoord]

private theorem diff_apply {k : ℚ} (a : V.{u} k) : diff k a = diffVal a := rfl

private abbrev cdga (k : ℚ) : CDGA.{u} where
  carrier := V.{u} k
  grade := grade k
  directSum := internal k
  one_mem := by norm_num [mem_grade, oneCoord]
  mul_mem := by
    intro i j a b ha hb
    rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j
    all_goals
      first
      | rw [grade_zero ha (by omega) (by omega) (by omega) (by omega), zero_mul]
        exact Submodule.zero_mem _
      | rw [grade_zero hb (by omega) (by omega) (by omega) (by omega), mul_zero]
        exact Submodule.zero_mem _
      | norm_num [mem_grade] at ha hb ⊢
        simp_all [mulCoord]
  graded_comm := by
    intro i j a b ha hb
    rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j
    all_goals
      first
      | rw [grade_zero ha (by omega) (by omega) (by omega) (by omega), zero_mul, mul_zero, smul_zero]
      | rw [grade_zero hb (by omega) (by omega) (by omega) (by omega), mul_zero, zero_mul, smul_zero]
      | (norm_num [mul_comm a b]; done)
      | norm_num [mem_grade] at ha hb
        apply V.ext <;> norm_num [mulCoord, smulCoord, negCoord] <;> simp_all
  d := diff k
  d_mem := by
    intro i a ha
    rw [mem_grade] at ha ⊢
    obtain ⟨_, _, h3, _⟩ := ha
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => ?_⟩
    exact h3 (by omega)
  d_sq := fun _ => rfl
  leibniz := by
    intro i a ha b
    rcases i with _ | _ | _ | _ | _ | i
    all_goals
      first
      | rw [grade_zero ha (by omega) (by omega) (by omega) (by omega)]
        simp
      | norm_num [mem_grade] at ha
        apply V.ext <;> norm_num [diff_apply, diffVal, addCoord, mulCoord, smulCoord, negCoord]
        all_goals simp_all

private def forget {k l : ℚ} (a : V.{u} k) : V.{u} l :=
  ⟨a.c0, a.c2, 0, 0, PUnit.unit⟩

private theorem forget_graded {k l : ℚ} {n : ℕ} {a : V.{u} k} (h : a ∈ grade k n) :
    forget (l := l) a ∈ grade l n := by
  obtain ⟨h0, h2, _, _⟩ := mem_grade.mp h
  exact ⟨h0, h2, fun _ => rfl, fun _ => rfl⟩

private def f : Hom (cdga.{u} 1) (cdga.{u} 0) where
  alg :=
    { toFun := forget
      map_one' := rfl
      map_mul' := fun a b => by
        change forget (a * b) = (forget a : V 0) * forget b
        apply V.ext <;> simp [forget, mulCoord]
      map_zero' := rfl
      map_add' := fun a b => by
        change forget (a + b) = (forget a : V 0) + forget b
        apply V.ext <;> simp [forget, addCoord]
      commutes' := fun _ => rfl }
  graded := fun _ _ h => forget_graded h
  comm_d := fun _ => rfl

private theorem boundary {k : ℚ} {n : ℕ} {a : (cdga.{u} k).carrier}
    (ha : a ∈ (cdga k).grade n) (h0 : a.c0 = 0) (h2 : a.c2 = 0) (h3 : a.c3 = 0) :
    IsBoundary (cdga k) n a := by
  by_cases hn : n = 4
  · subst n
    refine Or.inr ⟨3, ⟨0, 0, a.c4, 0, PUnit.unit⟩, rfl, ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl⟩
    · exact V.ext h0.symm h2.symm h3.symm rfl
  · exact Or.inl (V.ext h0 h2 h3 ((mem_grade.mp ha).2.2.2 hn))

private theorem boundary_coords {k : ℚ} {n : ℕ} {a : (cdga.{u} k).carrier}
    (ha : IsBoundary (cdga k) n a) : a.c0 = 0 ∧ a.c2 = 0 := by
  rcases ha with h | ⟨m, b, _, _, h⟩
  · rw [h]
    exact ⟨rfl, rfl⟩
  · rw [← h]
    exact ⟨rfl, rfl⟩

private theorem quasi : QuasiIso f.{u} := by
  constructor
  · intro n a ha hda hb
    obtain ⟨h0, h2⟩ := boundary_coords hb
    exact boundary ha h0 h2 (congrArg V.c4 hda)
  · intro n b hb hdb
    have h3 : b.c3 = 0 := congrArg V.c4 hdb
    refine ⟨forget b, forget_graded hb, rfl, ?_⟩
    have hh := Submodule.sub_mem _ hb (f.graded n _ (forget_graded hb))
    apply boundary hh
    · change b.c0 + -b.c0 = 0
      exact add_neg_cancel _
    · change b.c2 + -b.c2 = 0
      exact add_neg_cancel _
    · change b.c3 + -0 = 0
      simp [h3]

private def identity (A : CDGA.{u}) : Hom A A where
  alg := AlgHom.id ℚ A.carrier
  graded := fun _ _ h => h
  comm_d := fun _ => rfl

private theorem identity_extension (A : CDGA.{u}) : IsSullivanExtension (identity A) := by
  refine ⟨PEmpty.{u + 1}, emptyRelation, PEmpty.elim, PEmpty.elim, inferInstance,
    fun j => PEmpty.elim j, fun j => PEmpty.elim j, ?_⟩
  intro C g w hg hw
  refine ⟨g, ⟨hg, AlgHom.comp_id g, fun j => PEmpty.elim j⟩, ?_⟩
  rintro h ⟨_, hh, _⟩
  exact (AlgHom.comp_id h).symm.trans hh

private theorem model : HasModelRetraction f.{u} :=
  ⟨cdga 1, identity _, f, identity _, identity_extension _, quasi,
    AlgHom.comp_id _, AlgHom.comp_id _⟩

private theorem no_path : ¬ HasPathRetraction f.{u} := by
  rintro ⟨r, ⟨H⟩⟩
  let x : V.{u} 1 := ⟨0, 1, 0, 0, PUnit.unit⟩
  have hx : x ∈ (cdga 1).grade 2 :=
    ⟨fun _ => rfl, fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl⟩
  let a : V.{u} 1 := r.alg (f.alg x)
  obtain ⟨h0, _, h3, h4⟩ := mem_grade.mp (r.graded 2 (f.alg x) (f.graded 2 x hx))
  have hsq : f.alg x * f.alg x = 0 := by
    change forget (l := 0) x * forget x = 0
    apply V.ext
    · change (0 : ℚ) * 0 = 0
      norm_num
    · change (0 : ℚ) * 1 + 1 * 0 = 0
      norm_num
    · change (0 : ℚ) * 0 + 0 * 0 = 0
      norm_num
    · change (0 : ℚ) * 0 + 0 * 0 + 0 * 1 * 1 = 0
      norm_num
  have ha : a * a = 0 := by
    change r.alg (f.alg x) * r.alg (f.alg x) = 0
    rw [← map_mul, hsq, map_zero]
  have h2 : a.c2 = 0 := by
    have h := congrArg V.c4 ha
    change a.c0 * a.c4 + a.c4 * a.c0 + 1 * a.c2 * a.c2 = 0 at h
    exact mul_self_eq_zero.mp (by simpa [show a.c0 = 0 from h0 (by decide)] using h)
  have ha0 : a = 0 := V.ext (h0 (by decide)) h2 (h3 (by decide)) (h4 (by decide))
  have hp0 : H.p x 0 = 0 := (H.at_zero x).trans ha0
  have hpS (n : ℕ) : H.p x (n + 1) = 0 := by
    have hq := H.q_grade 1 n x hx
    have hq0 := grade_zero hq (by decide) (by decide) (by decide) (by decide)
    have h := H.q_d 2 n x hx
    have hdx : (cdga 1).d x = 0 := rfl
    rw [hdx, map_zero, Finsupp.coe_zero, Pi.zero_apply, hq0, map_zero, zero_add] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hp : H.p x = 0 := by
    ext n
    rw [Finsupp.coe_zero, Pi.zero_apply]
    cases n with
    | zero => exact hp0
    | succ n => exact hpS n
  have he : (0 : (cdga 1).carrier) = x := by simpa [hp] using H.at_one x
  have h : (0 : ℚ) = 1 := congrArg V.c2 he
  exact zero_ne_one h

end OMA.S_mo_485101.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485101.main) := by
  intro h
  exact OMA.S_mo_485101.Counterexample.no_path
    ((h OMA.S_mo_485101.Counterexample.f).mp OMA.S_mo_485101.Counterexample.model)
