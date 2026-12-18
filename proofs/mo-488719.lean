import OMAStatements.S_mo_488719

open CategoryTheory BigOperators
namespace Work488719
section
variable {R : Type} [Ring R]
abbrev pd (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] := HasProjectiveDimensionLE (ModuleCat.of R M) n
lemma pd_equiv {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) (n : ℕ) [pd (R := R) n X] : pd (R := R) n Y :=
  ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R X) (N := ModuleCat.of R Y) e n
lemma shortEx {L M N : Type} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : L →ₗ[R] M) (f : M →ₗ[R] N) (hg : Function.Injective g) (hf : Function.Surjective f)
    (he : Function.Exact g f) : (ShortComplex.moduleCatMk g f (LinearMap.ext fun x => he.apply_apply_eq_zero x)).ShortExact := by
  refine { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 (LinearMap.exact_iff.mp he).symm
           mono_f := (ModuleCat.mono_iff_injective (ModuleCat.ofHom g)).2 hg
           epi_g := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom f)).2 hf }
lemma kerEx {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    (ShortComplex.moduleCatMk f.ker.subtype f (LinearMap.ext fun x : f.ker => x.property)).ShortExact :=
  shortEx _ _ Subtype.val_injective hf (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm)
set_option maxHeartbeats 1000000 in
lemma dpd {ι : Type} (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (n : Nat) (h : ∀ i, pd (R := R) n (M i)) : pd (R := R) n (Π₀ i, M i) := by
  classical
  induction n generalizing M with
  | zero =>
    have (i : ι) : Module.Projective R (M i) :=
      (IsProjective.iff_projective (M i)).2 ((projective_iff_hasProjectiveDimensionLE_zero _).2 (h i))
    infer_instance
  | succ n ih =>
    let f (i : ι) : (M i →₀ R) →ₗ[R] M i := Finsupp.linearCombination R id
    letI (i : ι) : AddCommGroup (f i).ker := (f i).ker.addCommGroup
    letI (i : ι) : Module R (f i).ker := (f i).ker.module
    have hf i : Function.Surjective (f i) := fun x => ⟨Finsupp.single x 1, by simp [f]⟩
    have hk i : pd (R := R) n (f i).ker :=
      (kerEx (f i) (hf i)).hasProjectiveDimensionLT_X₁ (n+1)
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R (M i →₀ R)) 1 (n+1) (by omega)) (h i)
    let F := DFinsupp.mapRange.linearMap f
    have hF : Function.Surjective F := (DFinsupp.mapRange_surjective (fun i => f i) (fun i => (f i).map_zero)).2 hf
    let g := DFinsupp.mapRange.linearMap (fun i => (f i).ker.subtype)
    have he : Function.Exact g F := by
      intro x
      constructor
      · intro hx
        have H (i : ι) : f i (x i) = 0 := by simpa [F] using DFunLike.congr_fun hx i
        refine ⟨DFinsupp.mk x.support (fun i => ⟨x i, H i⟩), ?_⟩
        ext i
        by_cases hi : i ∈ x.support
        · simp [g, DFinsupp.mk_of_mem hi]
        · simp [g, DFinsupp.mk_of_notMem hi, DFinsupp.notMem_support_iff.mp hi]
      · rintro ⟨y, rfl⟩
        ext i
        simpa [F,g] using (y i).property
    have hg : Function.Injective g := by
      intro x y hxy
      apply DFinsupp.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun t : Π₀ j, M j →₀ R => t i) hxy
    have hs := shortEx (L := Π₀ i, (f i).ker) (M := Π₀ i, M i →₀ R) (N := Π₀ i, M i) g F hg hF he
    exact hs.hasProjectiveDimensionLT_X₃ (n+1) (ih (fun i => (f i).ker) hk)
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of R (Π₀ i, M i →₀ R)) 1 _ (by omega))
lemma pipd {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (n : Nat) (h : ∀ i, pd (R := R) n (M i)) : pd (R := R) n (∀ i, M i) := by
  have := dpd M n h
  exact pd_equiv DFinsupp.linearEquivFunOnFintype n
end

abbrev I := Fin 36
abbrev V := Fin 3
abbrev B := V → ℂ
-- The first three words encode stationary paths; the others are nonzero arrow words.
def words : Array (List Nat) := #[[9],[10],[11], [0],[1],[2],[3],[4],[5],[6],[7],[8], [0,6],[1,6],[4,7],[4,8],[5,7],[5,8],[7,0],[7,2],[7,3],[8,2],[8,3], [4,7,0],[4,7,2],[4,7,3],[4,8,2],[4,8,3],[5,7,0],[5,7,2],[5,7,3],[5,8,2],[5,8,3],[7,0,6],[4,7,0,6],[5,7,0,6]]
def w (p : I) : List Nat := words[p.val]!
def vertex (i : V) : I := ⟨i.val, by omega⟩
def src (p : I) : V := if p.val < 3 then Fin.ofNat 3 p.val else if (w p).headD 9 < 4 then 0 else if (w p).headD 9 < 7 then 1 else 2
def dst (p : I) : V := if p.val < 3 then Fin.ofNat 3 p.val else if (w p).getLastD 9 < 4 then 1 else if (w p).getLastD 9 < 7 then 2 else 0
def len (p : I) : Nat := if p.val < 3 then 0 else (w p).length
def pp (p q : I) : Option I :=
  if dst p != src q then none else if p.val < 3 then some q else if q.val < 3 then some p else
    (List.finRange 36).find? (fun r => w r == w p ++ w q)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma pp_assoc : ∀ p q r : I, (pp p q).bind (pp · r) = (pp q r).bind (pp p) := by decide +kernel
lemma vertex_left : ∀ (i : V) (p : I), pp (vertex i) p = if src p = i then some p else none := by decide
lemma vertex_right : ∀ (i : V) (p : I), pp p (vertex i) = if dst p = i then some p else none := by decide
set_option maxHeartbeats 0 in
lemma pp_data : ∀ p q r : I, pp p q = some r → dst p = src q ∧ src r = src p ∧ dst r = dst q ∧ len r = len p + len q := by decide +kernel
lemma verts : ∀ i : V, src (vertex i) = i ∧ dst (vertex i) = i ∧ len (vertex i) = 0 := by decide
lemma len_bound : ∀ p : I, len p < 5 := by decide
lemma zero_vert : ∀ p : I, len p = 0 → vertex (src p) = p := by decide
set_option maxHeartbeats 0 in
lemma pp_cancel' : ∀ a b c : I, (pp a c).isSome → pp a c = pp b c → a = b := by decide +kernel
lemma pp_cancel {a b c d : I} (h : pp a c = some d) (g : pp b c = some d) : a = b :=
  pp_cancel' a b c (by simp [h]) (h.trans g.symm)
set_option maxHeartbeats 0 in
lemma pp_vertex : ∀ (a b : I) (i : V), pp a b = some (vertex i) ↔ a = vertex i ∧ b = vertex i := by decide +kernel
lemma vertex_inj : Function.Injective vertex := fun _ _ h => Fin.ext (congrArg (fun x : I => x.val) h)
def A := I → ℂ
noncomputable instance : AddCommGroup A := inferInstanceAs (AddCommGroup (I → ℂ))
noncomputable instance : Module ℂ A := inferInstanceAs (Module ℂ (I → ℂ))
noncomputable def bas : Module.Basis I ℂ A := Pi.basisFun ℂ I
noncomputable def v (p : I) : A := bas p
noncomputable def ov (p : Option I) : A := p.elim 0 v
noncomputable def bm : A →ₗ[ℂ] A →ₗ[ℂ] A := bas.constr ℂ fun p => bas.constr ℂ fun q => ov (pp p q)
lemma bm_v (p q : I) : bm (v p) (v q) = ov (pp p q) := by simp [bm, v]
noncomputable instance : Mul A := ⟨fun x y => bm x y⟩
noncomputable instance : One A := ⟨∑ i : V, v (vertex i)⟩
lemma one_def : (1 : A) = ∑ i : V, v (vertex i) := rfl
lemma vv (p q : I) : v p * v q = ov (pp p q) := bm_v p q
lemma ext_lin {N : Type} [AddCommMonoid N] [Module ℂ N] {f g : A →ₗ[ℂ] N}
    (h : ∀ p, f (v p) = g (v p)) : f = g := bas.ext h
lemma bm_assoc (x y z : A) : bm (bm x y) z = bm x (bm y z) := by
  have h (p q r : I) : bm (bm (v p) (v q)) (v r) = bm (v p) (bm (v q) (v r)) := by
    rw [bm_v, bm_v]
    have g (s : Option I) : bm (ov s) (v r) = ov (s.bind (pp · r)) := by cases s <;> simp [ov, bm_v]
    have g' (s : Option I) : bm (v p) (ov s) = ov (s.bind (pp p)) := by cases s <;> simp [ov, bm_v]
    rw [g, g', pp_assoc]
  have h₁ (p q : I) : (bm (bm (v p) (v q))) = (bm (v p)).comp (bm (v q)) := ext_lin (h p q)
  have h₂ (p : I) (z : A) : ((bm.flip z).comp (bm (v p))) = (bm (v p)).comp (bm.flip z) :=
    ext_lin (fun q => LinearMap.congr_fun (h₁ p q) z)
  have h₃ : ((bm.flip z).comp (bm.flip y)) = bm.flip (bm y z) :=
    ext_lin (fun p => LinearMap.congr_fun (h₂ p z) y)
  exact LinearMap.congr_fun h₃ x
lemma ov_ite (P : Prop) [Decidable P] (p : I) : ov (if P then some p else none) = if P then v p else 0 := by split <;> simp_all [ov]
lemma bm_one_v (p : I) : bm 1 (v p) = v p := by
  change bm.flip (v p) 1 = v p
  rw [one_def, map_sum]
  simp [bm_v, vertex_left, ov_ite]
lemma bm_v_one (p : I) : bm (v p) 1 = v p := by
  rw [one_def, map_sum]
  simp [bm_v, vertex_right, ov_ite]
noncomputable instance : Ring A where
  mul_assoc := bm_assoc
  one_mul x := LinearMap.congr_fun (ext_lin (g := LinearMap.id) bm_one_v) x
  mul_one x := LinearMap.congr_fun (ext_lin (f := bm.flip 1) (g := LinearMap.id) bm_v_one) x
  left_distrib x := (bm x).map_add
  right_distrib x y z := LinearMap.congr_fun (bm.map_add x y) z
  zero_mul x := LinearMap.congr_fun bm.map_zero x
  mul_zero x := (bm x).map_zero
noncomputable instance : Algebra ℂ A := Algebra.ofModule
  (fun r x y => by change bm (r • x) y = _; rw [map_smul]; rfl)
  (fun r x y => (bm x).map_smul r y)
noncomputable instance : FiniteDimensional ℂ A := Module.Finite.of_basis bas
lemma v_apply (p q : I) : v p q = if p = q then 1 else 0 := by
  change Pi.basisFun ℂ I p q = _
  rw [Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> first | rfl | contradiction | exact False.elim (by solve_by_elim [Eq.symm])
lemma expand (x : A) : ∑ p, x p • v p = x := by
  funext q
  change ∑ p, x p * v p q = x q
  rw [Finset.sum_eq_single q]
  · simp [v_apply]
  · intro b _ hb; simp [v_apply, hb]
  · simp
lemma ov_apply (o : Option I) (q : I) : ov o q = if o = some q then 1 else 0 := by
  cases o with
  | none => change (0 : ℂ) = _; simp
  | some p => simp [ov, v_apply]
lemma mv (x : A) (p q : I) : (x * v p) q = ∑ a : I, if pp a p = some q then x a else 0 := by
  conv_lhs => rw [← expand x]
  change (bm.flip (v p) (∑ a, x a • v a)) q = _
  rw [map_sum]
  simp only [map_smul, LinearMap.flip_apply, bm_v]
  change ∑ a, x a * ov (pp a p) q = _
  simp [ov_apply, mul_ite]
lemma mv_at (x : A) {a p q : I} (h : pp a p = some q) : (x * v p) q = x a := by
  rw [mv, Finset.sum_eq_single a]
  · simp [h]
  · intro b _ hb; rw [if_neg (fun h' => hb (pp_cancel h' h))]
  · simp
lemma vmv (x y : A) (q : I) : (x * y) q = ∑ a : I, ∑ b : I, if pp a b = some q then x a * y b else 0 := by
  conv_lhs => rw [← expand y]
  change (bm x (∑ b, y b • v b)) q = _
  rw [map_sum]
  simp only [map_smul]
  change (∑ b, y b * (x * v b) q) = _
  simp only [mv, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [mul_comm (y _) (x _)]
abbrev Holds (S : I → Prop) (x : A) := ∀ q, ¬ S q → x q = 0
lemma hold_mul {S T U : I → Prop} {x y : A} (hx : Holds S x) (hy : Holds T y)
    (h : ∀ a b q, pp a b = some q → S a → T b → U q) : Holds U (x * y) := by
  intro q hq
  rw [vmv]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hab
  · by_cases ha : S a
    · simp [hy b (fun hb => hq (h a b q hab ha hb))]
    · simp [hx a ha]
  · rfl
def Stable (S : I → Prop) := ∀ a b q, pp a b = some q → S b → S q
noncomputable def space (S : I → Prop) (h : Stable S) : Submodule A A where
  carrier := { x | Holds S x }
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy q hq
    change x q + y q = 0
    rw [hx q hq, hy q hq, add_zero]
  smul_mem' := fun a _ hx => hold_mul (S := fun _ => True) (x := a) (fun _ h => False.elim (h trivial)) hx (fun a b q hp _ hb => h a b q hp hb)
lemma basis_support (p : I) {S : I → Prop} (h : S p) : Holds S (v p) := by
  intro q hq
  have hn : p ≠ q := fun he => hq (he ▸ h)
  rw [v_apply, if_neg hn]
noncomputable def mask (S : I → Prop) [DecidablePred S] (x : A) : A := fun q => if S q then x q else 0
lemma mask_hold (S : I → Prop) [DecidablePred S] (x : A) : Holds S (mask S x) := fun _ h => if_neg h
noncomputable def incl {S T : I → Prop} {hS : Stable S} {hT : Stable T} (h : ∀ q, S q → T q) :
    space S hS →ₗ[A] space T hT := Submodule.inclusion (fun {_} hx q hq => hx q (fun hs => hq (h q hs)))
noncomputable def coord (q : I) : A →ₗ[ℂ] ℂ where
  toFun x := x q
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
set_option maxHeartbeats 1000000 in
noncomputable def splitSpace {ι : Type} [Fintype ι] (S : I → Prop) (hS : Stable S)
    (T : ι → I → Prop) (hT : ∀ i, Stable (T i))
    (hsub : ∀ i q, T i q → S q) (hcover : ∀ q, S q → ∃! i, T i q) :
    (∀ i, space (T i) (hT i)) ≃ₗ[A] space S hS := by
  classical
  let f : (∀ i, space (T i) (hT i)) →ₗ[A] space S hS :=
    ∑ i, (incl (hS := hT i) (hT := hS) (hsub i)).comp (LinearMap.proj i)
  have hsum (x : ∀ i, space (T i) (hT i)) (q : I) : (f x).val q = ∑ i, (x i).val q := by
    simp only [f, LinearMap.sum_apply, Submodule.coe_sum]
    exact map_sum (coord q) (fun i => (x i).val) Finset.univ
  have hsupp (x : ∀ i, space (T i) (hT i)) (i : ι) (q : I) (hi : T i q) : (f x).val q = (x i).val q := by
    rw [hsum, Finset.sum_eq_single i]
    · intro j _ hj
      obtain ⟨k, hk, hun⟩ := hcover q (hsub i q hi)
      exact (x j).property q (fun h => hj ((hun j h).trans (hun i hi).symm))
    · simp
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y H
    funext i
    apply Subtype.ext
    funext q
    by_cases hi : T i q
    · rw [← hsupp x i q hi, ← hsupp y i q hi, H]
    · rw [(x i).property q hi, (y i).property q hi]
  · intro x
    let y (i : ι) : space (T i) (hT i) := ⟨mask (T i) x.val, mask_hold _ _⟩
    refine ⟨y, Subtype.ext (funext fun q => ?_)⟩
    by_cases hq : S q
    · obtain ⟨i, hi, _⟩ := hcover q hq
      rw [hsupp y i q hi]
      exact if_pos hi
    · rw [hsum, x.property q hq]
      exact Finset.sum_eq_zero fun i _ => if_neg (fun h => hq (hsub i q h))
abbrev ends (i : V) (q : I) : Prop := dst q = i
lemma ends_stable (i : V) : Stable (ends i) := fun a b q h hb => (pp_data a b q h).2.2.1.trans hb
noncomputable abbrev E (i : V) := space (ends i) (ends_stable i)
noncomputable def rm (p : I) : A →ₗ[A] A where
  toFun x := x * v p
  map_add' := fun x y => add_mul x y _
  map_smul' := fun a x => mul_assoc a x _
lemma rm_e (i : V) (x : A) (q : I) : rm (vertex i) x q = if ends i q then x q else 0 := by
  change (x * v (vertex i)) q = _
  by_cases h : ends i q
  · rw [if_pos h, mv_at x (a := q) (by rw [vertex_right, if_pos h])]
  · rw [if_neg h, mv]
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun h' => h ((pp_data a (vertex i) q h').2.2.1.trans (verts i).2.1))
noncomputable instance (i : V) : Module.Projective A (E i) := by
  let f := (rm (vertex i)).codRestrict (E i) (fun x q hq => (rm_e i x q).trans (if_neg hq))
  apply Module.Projective.of_split (E i).subtype f
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext q
  change rm (vertex i) x.val q = x.val q
  rw [rm_e]
  split_ifs with h
  · rfl
  · exact (x.property q h).symm
def img (p q : I) : Prop := ∃ a, pp a p = some q
lemma img_stable (p : I) : Stable (img p) := by
  intro a b q h ⟨t, ht⟩
  have hh := pp_assoc a t p
  rw [ht, Option.bind_some, h] at hh
  cases ha : pp a t with
  | none => simp [ha] at hh
  | some u => exact ⟨u, by simpa [ha] using hh⟩
noncomputable abbrev Img (p : I) := space (img p) (img_stable p)
abbrev kills (p q : I) : Prop := dst q = src p ∧ pp q p = none
lemma kills_stable (p : I) : Stable (kills p) := by
  intro a b q h hb
  have hh := pp_assoc a b p
  rw [h, hb.2] at hh
  exact ⟨(pp_data a b q h).2.2.1.trans hb.1, hh⟩
noncomputable abbrev Kill (p : I) := space (kills p) (kills_stable p)
noncomputable def rmImg (p : I) : E (src p) →ₗ[A] Img p :=
  ((rm p).comp (E (src p)).subtype).codRestrict _ (by
    intro x q hq
    change (x.val * v p) q = 0
    rw [mv]
    exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hq ⟨a,h⟩))
lemma rmImg_surj (p : I) : Function.Surjective (rmImg p) := by
  let x (y : Img p) : A := fun a => (pp a p).elim 0 y.val
  intro y
  refine ⟨⟨x y, fun q hq => ?_⟩, ?_⟩
  · cases h : pp q p with
    | none => simp only [x,h]; rfl
    | some r => exact False.elim (hq (pp_data q p r h).1)
  · apply Subtype.ext
    funext q
    change (x y * v p) q = y.val q
    by_cases hq : img p q
    · obtain ⟨a,ha⟩ := hq
      rw [mv_at (x y) ha]
      simp only [x,ha]; rfl
    · rw [y.property q hq, mv]
      exact Finset.sum_eq_zero fun a _ => if_neg (fun ha => hq ⟨a,ha⟩)
noncomputable def killInc (p : I) : Kill p →ₗ[A] E (src p) := incl (fun _ h => h.1)
set_option maxHeartbeats 1000000 in
lemma rmImg_ex (p : I) : Function.Exact (killInc p) (rmImg p) := by
  intro x
  constructor
  · intro h
    refine ⟨⟨x.val, fun q hq => ?_⟩, rfl⟩
    by_cases he : dst q = src p
    · cases ha : pp q p with
      | none => exact False.elim (hq ⟨he,ha⟩)
      | some r =>
        have hh : (x.val * v p) r = 0 := congrArg (fun t : Img p => t.val r) h
        rwa [mv_at x.val ha] at hh
    · exact x.property q he
  · rintro ⟨x,rfl⟩
    apply Subtype.ext
    funext q
    change (x.val * v p) q = 0
    rw [mv]
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with ha
    · exact x.property a (fun h => by have := h.2; rw [ha] at this; contradiction)
    · rfl
abbrev Ar := Fin 9
def ar (a : Ar) : I := ⟨a.val + 3, by omega⟩
def lastAr (q : I) : Ar := Fin.ofNat 9 (w q).getLast!
def height (a : Ar) : Nat := if a.val = 2 ∨ a.val = 3 then 0 else if a.val = 6 then 1 else if a.val ≥ 7 then 2 else if a.val < 2 then 3 else 4
lemma height_bound : ∀ a : Ar, height a ≤ 4 := by decide
lemma step_height : ∀ a b : Ar, kills (ar a) (ar b) → height b < height a := by decide
lemma ends_img : ∀ (a : Ar) (q : I), (∃ t, pp t (ar a) = some q) ↔ len q > 0 ∧ lastAr q = a := by decide +kernel
lemma killed : ∀ (p : Ar) (q : I), kills (ar p) q ↔ len q > 0 ∧ kills (ar p) (ar (lastAr q)) := by decide +kernel
lemma kill_pd (p : Ar) (n : Nat) (h : ∀ a : Ar, kills (ar p) (ar a) → pd (R := A) n (Img (ar a))) :
    pd (R := A) n (Kill (ar p)) := by
  classical
  let D := {a : Ar // kills (ar p) (ar a)}
  letI : Fintype D := Fintype.ofFinite _
  let b := splitSpace (ι := D) (kills (ar p)) (kills_stable _) (fun i => img (ar i.val))
    (fun _ => img_stable _) (by
      intro a q ha
      obtain ⟨h₁,h₂⟩ := (ends_img a.val q).1 ha
      exact (killed p q).2 ⟨h₁, h₂.symm ▸ a.property⟩) (by
      intro q hq
      obtain ⟨hl, hlast⟩ := (killed p q).1 hq
      refine ⟨⟨lastAr q, hlast⟩, (ends_img _ q).2 ⟨hl,rfl⟩, ?_⟩
      intro a ha
      exact Subtype.ext ((ends_img _ q).1 ha).2.symm)
  have : pd (R := A) n (∀ i : D, Img (ar i.val)) := pipd _ _ (fun i => h i.val i.property)
  exact pd_equiv b n
lemma arrow_pd (n : Nat) : ∀ p : Ar, height p < n → pd (R := A) n (Img (ar p)) := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp
    have hx := shortEx (killInc (ar p)) (rmImg (ar p)) (fun x y h => Subtype.ext (congrArg (fun z : E (src (ar p)) => z.val) h)) (rmImg_surj (ar p)) (rmImg_ex (ar p))
    apply hx.hasProjectiveDimensionLT_X₃ (n+1) _ (hasProjectiveDimensionLT_of_ge (ModuleCat.of A (E (src (ar p)))) 1 _ (by omega))
    apply kill_pd
    intro a ha
    exact ih a (by have ht := step_height p a ha; omega)
def grade (n : ℕ) (p : I) : Prop := n ≤ len p
lemma grade_stable (n : ℕ) : Stable (grade n) := by
  intro a b q h hb
  have hh := (pp_data a b q h).2.2.2
  dsimp [grade] at *
  omega
noncomputable abbrev J := space (grade 1) (grade_stable 1)
lemma jpd : pd (R := A) 5 J := by
  let s := splitSpace (grade 1) (grade_stable 1) (fun a : Ar => img (ar a)) (fun _ => img_stable _)
    (fun a q h => (ends_img a q).1 h |>.1) (fun q hq =>
      ⟨lastAr q, (ends_img _ q).2 ⟨hq,rfl⟩, fun a h => ((ends_img a q).1 h).2.symm⟩)
  have : pd (R := A) 5 (∀ a : Ar, Img (ar a)) := pipd _ _ (fun a => arrow_pd 5 a (by have := height_bound a; omega))
  exact pd_equiv s 5
noncomputable def e (i : V) : A := v (vertex i)
lemma ev (i j : V) : e i (vertex j) = if i = j then 1 else 0 := by simp [e,v_apply,vertex_inj.eq_iff]
lemma ed (i j : V) : e i * e j = if i = j then e j else 0 := by simp [e, vv, vertex_left, verts, ov_ite, eq_comm]
noncomputable def diag : A →+* B where
  toFun x i := x (vertex i)
  map_add' := fun x y => rfl
  map_zero' := rfl
  map_one' := by
    funext i
    change ∑ j, e j (vertex i) = 1
    simp [ev, Finset.sum_ite_eq']
  map_mul' := by
    intro x y
    funext i
    change (x * y) (vertex i) = x (vertex i) * y (vertex i)
    rw [vmv]
    simp only [pp_vertex, ite_and]
    simp [Finset.sum_ite_eq']
noncomputable def emb (c : B) : A := ∑ i, c i • e i
lemma diag_emb (c : B) : diag (emb c) = c := by
  funext i
  change ∑ j, c j * e j (vertex i) = c i
  simp [ev, mul_ite, Finset.sum_ite_eq']
lemma emb_hold (c : B) : Holds (fun p => len p = 0) (emb c) := by
  intro q hq
  change ∑ i, c i * v (vertex i) q = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [basis_support (S := fun p => len p = 0) (vertex i) (verts i).2.2 q hq, mul_zero]
lemma emb_unique {x y : A} (hx : Holds (fun p => len p = 0) x) (hy : Holds (fun p => len p = 0) y)
    (h : diag x = diag y) : x = y := by
  funext q
  by_cases hq : len q = 0
  · have h' : x (vertex (src q)) = y (vertex (src q)) := congrFun h (src q)
    rwa [zero_vert q hq] at h'
  · rw [hx q hq, hy q hq]
noncomputable def sectionDiag : B →+* A where
  toFun := emb
  map_zero' := by simp [emb]
  map_one' := by simp [emb,one_def,e]
  map_add' := by intro x y; simp [emb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_mul' := by
    intro x y
    apply emb_unique (emb_hold _) (hold_mul (emb_hold _) (emb_hold _) (fun a b q h ha hb => by rw [(pp_data a b q h).2.2.2,ha,hb]))
    rw [diag_emb, map_mul, diag_emb, diag_emb]
lemma j_iff (x : A) : x ∈ J ↔ diag x = 0 := by
  constructor
  · intro h; funext i; exact h (vertex i) (by simp [grade, (verts i).2.2])
  · intro h q hq
    have hh := congrFun h (src q)
    change x (vertex (src q)) = 0 at hh
    rw [zero_vert q (by dsimp [grade] at hq; omega)] at hh
    exact hh
noncomputable instance : Module A B := Module.compHom B diag
noncomputable def diagL : A →ₗ[A] B where
  toFun := diag
  map_add' := diag.map_add
  map_smul' := diag.map_mul
lemma bpd : pd (R := A) 6 B := by
  have he : Function.Exact J.subtype diagL := by
    intro x
    exact (j_iff x).symm.trans ⟨fun h => ⟨⟨x,h⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
  exact (shortEx _ _ Subtype.val_injective (fun c => ⟨emb c, diag_emb c⟩) he).hasProjectiveDimensionLT_X₃ 6 jpd
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A A) 1 7 (by omega))
lemma layer_pd (M : Type) [AddCommGroup M] [Module A M] (hm : ∀ (a : A), diag a = 0 → ∀ x : M, a • x = 0) :
    pd (R := A) 6 M := by
  classical
  letI : Module B M := Module.compHom M sectionDiag
  let : IsScalarTower A B B := ⟨fun a x y => mul_assoc (diag a) x y⟩
  have eqact (a : A) (x : M) : sectionDiag (diag a) • x = a • x := by
    have h := hm (a - sectionDiag (diag a)) (by rw [map_sub]; change diag a - diag (emb (diag a)) = 0; rw [diag_emb,sub_self]) x
    have hh : a • x - sectionDiag (diag a) • x = 0 := by simpa only [sub_smul] using h
    exact (sub_eq_zero.mp hh).symm
  let : IsScalarTower A B M := ⟨fun a b x => by
    change sectionDiag (diag a * b) • x = a • (sectionDiag b • x)
    rw [map_mul, mul_smul, eqact]⟩
  let f : (M →₀ B) →ₗ[B] M := Finsupp.linearCombination B id
  have hf : Function.Surjective f := fun x => ⟨Finsupp.single x 1, by simp [f]⟩
  obtain ⟨p,hp⟩ := exists_isCompl f.ker
  let F := f.comp p.subtype
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply sub_eq_zero.mp
      have hb : x.val-y.val ∈ f.ker ⊓ p := ⟨LinearMap.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr hxy), p.sub_mem x.property y.property⟩
      exact (Submodule.mem_bot B).1 (hp.disjoint.le_bot hb)
    · intro x
      obtain ⟨y, rfl⟩ := hf x
      have hm' : y ∈ f.ker ⊔ p := hp.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hm'
      refine ⟨⟨b,hb⟩, ?_⟩
      change f b = f y
      rw [← hab, map_add, LinearMap.mem_ker.mp ha, zero_add]
  let g := p.subtype.comp ((LinearEquiv.ofBijective F hF).symm.toLinearMap)
  have fg (x : M) : f (g x) = x := (LinearEquiv.ofBijective F hF).apply_symm_apply x
  have re : Retract (ModuleCat.of A M) (ModuleCat.of A (M →₀ B)) :=
    ⟨ModuleCat.ofHom (g.restrictScalars A), ModuleCat.ofHom (f.restrictScalars A), ModuleCat.hom_ext (LinearMap.ext fg)⟩
  have : pd (R := A) 6 (Π₀ (_ : M), B) := dpd _ _ (fun _ => bpd)
  have : pd (R := A) 6 (M →₀ B) := pd_equiv (finsuppLequivDFinsupp A).symm 6
  exact re.hasProjectiveDimensionLT 7
lemma grade_mul {i j : ℕ} {x y : A} (hx : Holds (grade i) x) (hy : Holds (grade j) y) : Holds (grade (i+j)) (x*y) := by
  apply hold_mul hx hy
  intro a b q h ha hb
  have hh := (pp_data a b q h).2.2.2
  dsimp [grade] at *
  omega
section
variable (M : Type) [AddCommGroup M] [Module A M]
noncomputable def filt (n : ℕ) : Submodule A M where
  carrier := { m | ∀ a : A, Holds (grade n) a → a • m = 0 }
  zero_mem' := fun a _ => smul_zero a
  add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
  smul_mem' := fun r m hm a ha => by
    rw [← mul_smul]
    exact hm _ (by simpa using grade_mul ha (i := n) (j := 0) (y := r) (fun _ h => False.elim (h (Nat.zero_le _))))
lemma filt_inc (n : ℕ) : filt M n ≤ filt M (n+1) := by
  intro m hm a ha
  exact hm a (fun q hq => ha q (fun h => hq (by dsimp [grade] at *; omega)))
lemma filt_pd (n : ℕ) : pd (R := A) 6 (filt M n) := by
  induction n with
  | zero =>
    have : Subsingleton (filt M 0) := ⟨fun x y => by
      have hh (t : filt M 0) : t.val = 0 := by
        have h := t.property 1 (fun _ h => False.elim (h (Nat.zero_le _)))
        simpa only [one_smul] using h
      exact Subtype.ext ((hh x).trans (hh y).symm)⟩
    have : Module.Projective A (filt M 0) := Module.Projective.of_split (0 : filt M 0 →ₗ[A] A) 0 (Subsingleton.elim _ _)
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of A (filt M 0)) 1 7 (by omega)
  | succ n ih =>
    let inc := Submodule.inclusion (filt_inc M n)
    let T := (filt M n).comap (filt M (n+1)).subtype
    have he : Function.Exact inc T.mkQ := by
      intro x
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun h => ⟨⟨x.val,h⟩,rfl⟩, fun ⟨y,hy⟩ => hy ▸ y.property⟩
    have hn : pd (R := A) 6 (filt M (n+1) ⧸ T) := by
      apply layer_pd
      intro a ha x
      obtain ⟨y,rfl⟩ := T.mkQ_surjective x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro r hr
      change r • (a • y.val) = 0
      rw [← mul_smul]
      exact y.property _ (grade_mul hr ((j_iff a).2 ha))
    exact (shortEx inc T.mkQ (fun x y h => Subtype.ext (congrArg (fun z : filt M (n+1) => z.val) h)) T.mkQ_surjective he).hasProjectiveDimensionLT_X₂ 7 ih hn
lemma filt_top : filt M 5 = ⊤ := by
  apply top_unique
  intro x _ a ha
  have h : a = 0 := funext fun q => ha q (by have := len_bound q; dsimp [grade]; omega)
  rw [h, zero_smul]
end
lemma glob : OMA.S_mo_488719.HasFiniteGlobalDimension A := by
  refine ⟨6, fun M => ?_⟩
  have := filt_pd (M : Type) 5
  let b : filt (M : Type) 5 ≃ₗ[A] (M : Type) :=
    (LinearEquiv.ofEq _ _ (filt_top (M : Type))).trans Submodule.topEquiv
  exact pd_equiv b 6
lemma j_nil (x : A) (hx : diag x = 0) : x ^ 5 = 0 := by
  have h (n : ℕ) : Holds (grade n) (x ^ n) := by
    induction n with
    | zero => exact fun _ hn => False.elim (hn (Nat.zero_le _))
    | succ n ih => simpa only [pow_succ] using grade_mul ih ((j_iff x).2 hx)
  exact funext fun q => h 5 q (by have := len_bound q; dsimp [grade]; omega)
lemma id_nil (x : A) (hx : IsIdempotentElem x) (h : diag x = 0) : x = 0 := by
  have he (n : ℕ) : x ^ (n+1) = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih]; exact hx
  rw [← he 4, j_nil x h]
lemma basic : OMA.S_mo_488719.IsBasicPrimitiveFamily e := by
  have hdiag (i j : V) : diag (e i) j = if i=j then 1 else 0 := ev i j
  have hid (i : V) : IsIdempotentElem (e i) := by unfold IsIdempotentElem; rw [ed,if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨hid, fun i j h => by change e i * e j = 0; rw [ed, if_neg h]⟩, one_def.symm⟩
  · intro i
    refine ⟨fun h => ?_, fun f hf hfi hif => ?_⟩
    · have hh := congrArg (fun x => diag x i) h
      simpa [hdiag] using hh
    · have hv (j : V) (hj : i ≠ j) : diag f j = 0 := by
        have hh := congrArg (fun x => diag x j) hif
        simpa [map_mul, hdiag, hj] using hh.symm
      have hf' := congrArg (fun x => diag x i) hf.eq
      have he : diag f i * diag f i = diag f i := by simpa only [map_mul, Pi.mul_apply] using hf'
      rcases mul_eq_zero.mp (show diag f i * (diag f i - 1) = 0 by rw [mul_sub,he,mul_one,sub_self]) with h | h
      · left
        apply id_nil f hf
        funext j
        by_cases hj : i=j
        · subst j; exact h
        · exact hv j hj
      · right
        have hdiff : IsIdempotentElem (e i - f) := by
          unfold IsIdempotentElem
          rw [sub_mul, mul_sub, mul_sub, (hid i).eq, hf.eq, hfi, hif, sub_self, sub_zero]
        have hzero : diag (e i-f) = 0 := by
          funext j
          rw [map_sub]
          change diag (e i) j - diag f j = 0
          rw [hdiag]
          split_ifs with hj
          · subst j; exact (sub_eq_zero.2 (sub_eq_zero.mp h).symm)
          · rw [hv j hj, sub_zero]
        exact (sub_eq_zero.mp (id_nil _ hdiff hzero)).symm
  · rintro i j hij ⟨x,y,hx,hy,hxy,hyx⟩
    have hz := congrArg (fun a => diag a i) hx
    have hz' : diag x i = 0 := by
      have hji : j ≠ i := Ne.symm hij
      simpa [map_mul,hdiag,hji] using hz.symm
    have hh := congrArg (fun a => diag a i) hxy
    simpa [map_mul,hz',hdiag] using hh
abbrev corner (i j : V) (p : I) : Prop := src p = i ∧ dst p = j
noncomputable def projC (i j : V) : A →ₗ[ℂ] A where
  toFun := mask (corner i j)
  map_add' := by
    intro x y; funext q
    change (if corner i j q then x q + y q else 0) = _
    change _ = (if corner i j q then x q else 0) + (if corner i j q then y q else 0)
    split_ifs <;> simp
  map_smul' := by
    intro a x; funext q
    change (if corner i j q then a * x q else 0) = a * (if corner i j q then x q else 0)
    split_ifs <;> simp
lemma sand (i j : V) : (LinearMap.mulLeft ℂ (e i)).comp (LinearMap.mulRight ℂ (e j)) = projC i j := by
  apply ext_lin
  intro p
  change e i * (v p * e j) = mask (corner i j) (v p)
  have hl : e i * v p = if src p = i then v p else 0 := by rw [e,vv,vertex_left,ov_ite]
  have hr : v p * e j = if dst p = j then v p else 0 := by rw [e,vv,vertex_right,ov_ite]
  rw [hr]
  funext q
  change _ = if corner i j q then v p q else 0
  by_cases hp : p = q
  · subst q
    by_cases h : dst p = j
    · rw [if_pos h, hl]
      by_cases hs : src p = i
      · rw [if_pos hs, if_pos ⟨hs,h⟩]
      · rw [if_neg hs, if_neg (fun hc : corner i j p => hs hc.1)]; rfl
    · rw [if_neg h, mul_zero, if_neg (fun hc : corner i j p => h hc.2)]; rfl
  · have hz : v p q = 0 := by rw [v_apply,if_neg hp]
    rw [hz, ite_self]
    by_cases h : dst p = j
    · rw [if_pos h,hl]; split_ifs <;> first | exact hz | rfl
    · rw [if_neg h,mul_zero]; rfl
noncomputable def cornerEquiv (i j : V) : LinearMap.range (projC i j) ≃ₗ[ℂ] ({p : I // corner i j p} → ℂ) where
  toFun x p := x.val p.val
  invFun f := ⟨fun p => if h : corner i j p then f ⟨p,h⟩ else 0, by
    refine ⟨fun p => if h : corner i j p then f ⟨p,h⟩ else 0, ?_⟩
    funext p
    change (if corner i j p then (if h : corner i j p then f ⟨p,h⟩ else 0) else 0) = _
    by_cases h : corner i j p <;> simp [h]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext p
    change (if h : corner i j p then x.val p else 0) = x.val p
    by_cases h : corner i j p
    · rw [dif_pos h]
    · rw [dif_neg h]
      obtain ⟨y, hy⟩ := x.property
      rw [← hy]; exact (if_neg h).symm
  right_inv := by intro f; funext p; exact dif_pos p.property
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
open Matrix in
def C : Matrix V V ℤ := !![1,4,2;4,11,5;2,5,2]
lemma cartan : OMA.S_mo_488719.cartanMatrix ℂ e = C := by
  ext i j
  unfold OMA.S_mo_488719.cartanMatrix
  rw [sand, (cornerEquiv i j).finrank_eq, Module.finrank_fintype_fun_eq_card]
  fin_cases i <;> fin_cases j <;> decide +kernel
open Matrix in
lemma nc : ¬ ∃ P : Matrix V V ℤ, P.transpose * C * P = 1 := by
  rintro ⟨P,hP⟩
  have hd := congrArg Matrix.det hP
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, mul_assoc] at hd
  have hu : IsUnit P.det := IsUnit.of_mul_eq_one _ hd
  have hPunit := (Matrix.isUnit_iff_isUnit_det P).2 hu
  obtain ⟨U,rfl⟩ := hPunit
  let Q : Matrix V V ℤ := ↑(U⁻¹)
  have hr : (↑U : Matrix V V ℤ) * Q = 1 := Units.mul_inv U
  have hh : Q.transpose * 1 * Q = C := by
    calc
      _ = (Q.transpose * (↑U : Matrix V V ℤ).transpose) * C * ((↑U : Matrix V V ℤ) * Q) := by rw [← hP]; simp only [mul_assoc]
      _ = C := by rw [hr,mul_one,← Matrix.transpose_mul,hr,Matrix.transpose_one,one_mul]
  let x : V → ℤ := ![2,0,-1]
  have hx : dotProduct x (C *ᵥ x) = -2 := by decide
  rw [← hh, mul_one, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hx
  have hn : 0 ≤ dotProduct (Q *ᵥ x) (Q *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  omega
end Work488719
open Work488719 in
theorem OMA.solution : type_of% @OMA.S_mo_488719.main := by
  refine ⟨ℂ, inferInstance, inferInstance, A, inferInstance, inferInstance, inferInstance, 3, e, glob, basic, ?_⟩
  rw [cartan]
  exact ⟨by decide, nc⟩
