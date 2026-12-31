import OMAStatements.S_mo_20814_c2

open OMA.S_mo_20814_c2

theorem OMA.solution : type_of% @OMA.S_mo_20814_c2.main := by
  classical
  intro S T R R' N H iN hc q hq hH hpres p hp
  let G := PresentedGroup (relators R R')
  let W := List ((S ⊕ T) × Bool)
  let B : Set (FreeGroup (S × H)) := {x | ∃ h : H, ∃ r ∈ R, x = rewrite p q h r}
  let K := PresentedGroup B
  let j : FreeGroup (S × H) →* K := PresentedGroup.mk B
  let n : S × H → N := fun (s,h) =>
    ⟨(h : G) * (PresentedGroup.of (Sum.inl s) * (p s : G)⁻¹) * (h : G)⁻¹,
      iN.conj_mem _ (hp s) _⟩
  let f := FreeGroup.lift n
  let m : FreeGroup (S ⊕ T) →* G := PresentedGroup.mk _
  let d : (S ⊕ T) → H := Sum.elim p q
  let endH (h : H) (w : W) := h * FreeGroup.lift d (FreeGroup.mk w)
  have cons_mk (a : S ⊕ T) (b : Bool) (w : W) :
      FreeGroup.mk ((a,b)::w) =
        (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk w := by
    cases b <;> rfl
  have endCons (a : S ⊕ T) (b : Bool) (w : W) (h : H) :
      endH h ((a,b)::w) = endH (h * (if b then d a else (d a)⁻¹)) w := by
    cases b <;> simp only [endH, cons_mk, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv,
      FreeGroup.lift_apply_of, mul_assoc]
  have gen_m (a : S ⊕ T) : m (FreeGroup.of a) = PresentedGroup.of a := rfl
  have tel (h : H) (w : W) :
      (f (rewrite p q h w) : G) * (endH h w : G) = (h : G) * m (FreeGroup.mk w) := by
    induction w generalizing h with
    | nil =>
      simp [rewrite, endH]
      exact map_one m
    | cons a w ih =>
      rcases a with ⟨s,b⟩
      rcases s with s | t <;> cases b <;>
        simp only [rewrite, endCons, cons_mk, Bool.false_eq_true, ↓reduceIte, d,
          Sum.elim_inl, Sum.elim_inr, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
          gen_m]
      · rw [mul_assoc, ih]
        simp only [f, FreeGroup.lift_apply_of, n, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      · rw [mul_assoc, ih]
        simp only [f, FreeGroup.lift_apply_of, n, Subgroup.coe_mul]
        group
      · rw [ih, Subgroup.coe_mul, Subgroup.coe_inv, hq, mul_assoc]
      · rw [ih, Subgroup.coe_mul, hq, mul_assoc]
  have split (h : H) (w : W) (hw : m (FreeGroup.mk w) ∈ N) : endH h w = h := by
    have hh : ((endH h w * h⁻¹ : H) : G) ∈ N := by
      have he := tel h w
      change (endH h w : G) * (h : G)⁻¹ ∈ N
      have eq : (endH h w : G) * (h : G)⁻¹ =
          (f (rewrite p q h w) : G)⁻¹ * ((h : G) * m (FreeGroup.mk w) * (h : G)⁻¹) := by
        rw [← he]
        group
      rw [eq]
      exact N.mul_mem (N.inv_mem (f _).property) (iN.conj_mem _ hw _)
    have ht : ((endH h w * h⁻¹ : H) : G) = 1 :=
      Subgroup.disjoint_def.mp hc.disjoint hh (endH h w * h⁻¹).property
    exact mul_inv_eq_one.mp (Subtype.ext ht)
  have rel (r : W) (hr : r ∈ R) : m (FreeGroup.mk r) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_union_left _ ⟨r, hr, rfl⟩)
  let F : K →* N := PresentedGroup.toGroup (f := n) (by
    rintro _ ⟨h,r,hr,rfl⟩
    have ht := tel h r
    rw [split h r (by rw [rel r hr]; exact N.one_mem), rel r hr, mul_one] at ht
    exact Subtype.ext (mul_right_cancel (ht.trans (one_mul _).symm)))
  let step (s : S ⊕ T) (h : H) : K :=
    match s with
    | Sum.inl a => j (FreeGroup.of (a,h))
    | Sum.inr _ => 1
  let E (a : S ⊕ T) : Equiv.Perm (K × H) :=
    { toFun := fun x => (x.1 * step a x.2, x.2 * d a)
      invFun := fun x => (x.1 * (step a (x.2 * (d a)⁻¹))⁻¹, x.2 * (d a)⁻¹)
      left_inv := by rintro ⟨x,h⟩; simp
      right_inv := by rintro ⟨x,h⟩; simp }
  let g := FreeGroup.lift (fun a => MulOpposite.op (E a))
  have gOf (a : S ⊕ T) : MulOpposite.unop (g (FreeGroup.of a)) = E a :=
    congrArg MulOpposite.unop FreeGroup.lift_apply_of
  have run (w : W) (x : K) (h : H) :
      (MulOpposite.unop (g (FreeGroup.mk w))) (x,h) =
        (x * j (rewrite p q h w), endH h w) := by
    induction w generalizing x h with
    | nil => simp [g, rewrite, endH]
    | cons a w ih =>
      rcases a with ⟨a,b⟩
      cases b <;>
        simp only [cons_mk, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv,
          MulOpposite.unop_mul, Equiv.Perm.mul_apply, MulOpposite.unop_inv, gOf]
      · change (MulOpposite.unop (g (FreeGroup.mk w)))
          (x * (step a (h * (d a)⁻¹))⁻¹, h * (d a)⁻¹) = _
        rw [ih]
        cases a <;> simp [step, d, rewrite, endH, cons_mk, mul_assoc]
      · change (MulOpposite.unop (g (FreeGroup.mk w)))
          (x * step a h, h * d a) = _
        rw [ih]
        cases a <;> simp [step, d, rewrite, endH, cons_mk, mul_assoc]
  have run' (w : List (T × Bool)) (x : K) (h : H) :
      (MulOpposite.unop (g (FreeGroup.map Sum.inr (FreeGroup.mk w)))) (x,h) =
        (x, h * FreeGroup.lift q (FreeGroup.mk w)) := by
    induction w generalizing x h with
    | nil => simp [g]
    | cons a w ih =>
      rcases a with ⟨a,b⟩
      have hc' : FreeGroup.mk ((a,b)::w) =
          (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk w := by
        cases b <;> rfl
      cases b <;>
        simp only [hc', Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, FreeGroup.map.of,
          FreeGroup.lift_apply_of, MulOpposite.unop_mul, Equiv.Perm.mul_apply,
          MulOpposite.unop_inv, gOf] <;>
        first
        | change (MulOpposite.unop (g (FreeGroup.map Sum.inr (FreeGroup.mk w))))
            (x * 1, h * q a) = _
          rw [mul_one, ih, mul_assoc]
        | change (MulOpposite.unop (g (FreeGroup.map Sum.inr (FreeGroup.mk w))))
            (x * (1 : K)⁻¹, h * (q a)⁻¹) = _
          rw [inv_one, mul_one, ih, mul_assoc]
  let A : G →* (Equiv.Perm (K × H))ᵐᵒᵖ := PresentedGroup.toGroup (f := fun a => MulOpposite.op (E a)) (by
    intro r hr
    apply MulOpposite.unop_injective
    apply Equiv.ext
    rintro ⟨x,h⟩
    change (MulOpposite.unop (g r)) (x,h) = (x,h)
    rcases hr with ⟨r,hr,rfl⟩ | ⟨w,hw,rfl⟩
    · rw [run, split h r (by rw [rel r hr]; exact N.one_mem)]
      have re : j (rewrite p q h r) = 1 := PresentedGroup.one_of_mem ⟨h,r,hr,rfl⟩
      simp [re]
    · rw [run']
      have he : FreeGroup.lift q (FreeGroup.mk w) = 1 := by
        change FreeGroup.mk w ∈ (FreeGroup.lift q).ker
        rw [hpres]
        exact Subgroup.subset_normalClosure ⟨w,hw,rfl⟩
      simp [he])
  have hact (u : H) (x : K) (h : H) :
      (MulOpposite.unop (A (u : G))) (x,h) = (x, h*u) := by
    have eq : A.comp (H.subtype.comp (FreeGroup.lift q)) = g.comp (FreeGroup.map Sum.inr) := by
      apply FreeGroup.ext_hom
      intro t
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.map.of]
      change A (q t : G) = _
      rw [hq]
      exact PresentedGroup.toGroup.of _
    obtain ⟨v,rfl⟩ := (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hH) u
    obtain ⟨w,rfl⟩ := Quot.exists_rep v
    exact (congrArg (fun z => (MulOpposite.unop z) (x,h)) (DFunLike.congr_fun eq (FreeGroup.mk w))).trans
      (run' w x h)
  have Fgen (s : S) (h : H) : F (j (FreeGroup.of (s,h))) = n (s,h) := by
    change F (PresentedGroup.of (s,h)) = _
    exact PresentedGroup.toGroup.of _
  have actGen (s : S) :
      MulOpposite.unop (A (PresentedGroup.of (Sum.inl s))) = E (Sum.inl s) := by
    change MulOpposite.unop (A (PresentedGroup.of (Sum.inl s))) = _
    rw [show A (PresentedGroup.of (Sum.inl s)) = MulOpposite.op (E (Sum.inl s)) from
      PresentedGroup.toGroup.of _]
    rfl
  have eval (k : K) (x : K) :
      (MulOpposite.unop (A (F k : G))) (x,1) = (x*k,1) := by
    obtain ⟨z,rfl⟩ := PresentedGroup.mk_surjective B k
    change (MulOpposite.unop (A (F (j z) : G))) (x,1) = (x*j z,1)
    induction z using FreeGroup.induction_on generalizing x with
    | C1 => simp
    | of a =>
      obtain ⟨s,u⟩ := a
      rw [Fgen]
      change (MulOpposite.unop (A
        ((u : G) * (PresentedGroup.of (Sum.inl s) * (p s : G)⁻¹) * (u : G)⁻¹))) _ = _
      simp only [map_mul, ← Subgroup.coe_inv, MulOpposite.unop_mul, Equiv.Perm.mul_apply,
        hact, one_mul, actGen]
      simp [E, step, d]
    | inv_of a ih =>
      have he := ih (x * (j (FreeGroup.of a))⁻¹)
      simp only [inv_mul_cancel_right] at he
      simp only [map_inv, Subgroup.coe_inv, MulOpposite.unop_inv]
      exact (Equiv.symm_apply_eq _).2 he.symm
    | mul a b ia ib =>
      simp only [map_mul, Subgroup.coe_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
      rw [ia,ib,mul_assoc]
  have surj : Function.Surjective F := by
    intro u
    obtain ⟨z,hz⟩ := PresentedGroup.mk_surjective (relators R R') (u : G)
    obtain ⟨w,rfl⟩ := Quot.exists_rep z
    refine ⟨j (rewrite p q 1 w), Subtype.ext ?_⟩
    change m (FreeGroup.mk w) = (u : G) at hz
    have he := tel 1 w
    rw [split 1 w (hz.symm ▸ u.property), hz] at he
    change (f (rewrite p q 1 w) : G) = (u : G)
    simpa using he
  have inj : Function.Injective F := by
    intro a b he
    simpa using congrArg Prod.fst ((eval a 1).symm.trans
      ((congrArg (fun y : N => (MulOpposite.unop (A (y : G))) (1,1)) he).trans (eval b 1)))
  refine ⟨MulEquiv.ofBijective F ⟨inj,surj⟩, ?_⟩
  intro s h
  exact congrArg Subtype.val (Fgen s h)
