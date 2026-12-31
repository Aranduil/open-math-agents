import OMAStatements.S_mo_319337_c2

namespace W319337

open Module

abbrev F := ZMod 2

/-- `T a = (a + 1).choose 2`, the bound. -/
abbrev T (a : ℕ) : ℕ := (a + 1).choose 2

lemma T_succ (a : ℕ) : T (a + 1) = (a + 1) + T a := by
  simp only [T, Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right]

lemma two_mul_T (a : ℕ) : 2 * T a = (a + 1) * a := by
  induction a with
  | zero => simp [T]
  | succ a ih => rw [T_succ, mul_add, ih]; ring

lemma T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b := Nat.choose_le_choose 2 (by omega)

lemma high {m r t : ℕ} (hr : m < r) (ht : r + 1 + t = 2 * m) : r + T t ≤ T m := by
  have h1 := two_mul_T t
  have h2 := two_mul_T m
  obtain ⟨s, rfl⟩ : ∃ s, m = t + 2 + s := ⟨m - t - 2, by omega⟩
  have hr' : r = t + 3 + 2 * s := by omega
  subst hr'
  have : 2 * (t + 3 + 2 * s + T t) ≤ 2 * T (t + 2 + s) := by
    rw [mul_add, h1, h2]
    nlinarith [Nat.zero_le (t * s), Nat.zero_le (s * s)]
  omega

lemma zmod2 (x : F) : x = 0 ∨ x = 1 := by revert x; decide

lemma add_self' (x : F) : x + x = 0 := by revert x; decide

lemma mul_self' (x : F) : x * x = x := by revert x; decide

section General

variable {E : Type} [AddCommGroup E] [Module F E]

lemma vadd_self (e : E) : e + e = 0 := by
  rw [← two_smul F e, show (2 : F) = 0 from rfl, zero_smul]

lemma vneg (e : E) : -e = e := by
  rw [neg_eq_iff_add_eq_zero, vadd_self]

lemma veq_of_add {u w : E} (h : u + w = 0) : u = w := by
  rw [← vneg w]; exact eq_neg_of_add_eq_zero_left h

/-- `I + X` keeps `B` for every `X` in `L`. -/
def Good (B : LinearMap.BilinForm F E) (L : Submodule F (Module.End F E)) : Prop :=
  ∀ X ∈ L, ∀ v w, B (v + X v) (w + X w) = B v w

/-- Every map in `L` vanishes on `S`. -/
def Kills (L : Submodule F (Module.End F E)) (S : Submodule F E) : Prop :=
  ∀ X ∈ L, ∀ v ∈ S, X v = 0

lemma nondeg_of {C : LinearMap.BilinForm F E}
    (hs : ∀ x y, C x y = C y x) (h : ∀ x, (∀ y, C x y = 0) → x = 0) : C.Nondegenerate :=
  ⟨h, fun y hy => h y (fun x => (hs y x).trans (hy x))⟩

variable {B : LinearMap.BilinForm F E} {L : Submodule F (Module.End F E)}

lemma eq1 (hL : Good B L) {X : Module.End F E} (hX : X ∈ L) (v w : E) :
    B v (X w) + B (X v) w + B (X v) (X w) = 0 := by
  have h := hL X hX v w
  simp only [map_add, LinearMap.add_apply] at h
  linear_combination h

lemma eq2 (hL : Good B L) {X Y : Module.End F E} (hX : X ∈ L) (hY : Y ∈ L) (v w : E) :
    B (X v) (Y w) + B (Y v) (X w) = 0 := by
  have h := eq1 hL (L.add_mem hX hY) v w
  have hx := eq1 hL hX v w
  have hy := eq1 hL hY v w
  simp only [LinearMap.add_apply, map_add] at h
  linear_combination h - hx - hy

lemma selfpair (hs : ∀ x y, B x y = B y x) (hL : Good B L) {X : Module.End F E} (hX : X ∈ L)
    (v : E) : B (X v) (X v) = 0 := by
  have h := eq1 hL hX v v
  rw [hs v (X v)] at h
  linear_combination h - add_self' (B (X v) v)

lemma inj (hB : B.Nondegenerate) (hL : Good B L) {X : Module.End F E} (hX : X ∈ L) :
    Function.Injective ((LinearMap.id : Module.End F E) + X) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  simp only [LinearMap.add_apply, LinearMap.id_apply] at hv
  apply hB.1 v
  intro w
  rw [← hL X hX v w, hv, map_zero, LinearMap.zero_apply]

lemma orth_of_kill (hL : Good B L) {X : Module.End F E} (hX : X ∈ L) {s : E} (hs0 : X s = 0)
    (v : E) : B s (X v) = 0 := by
  have h := hL X hX s v
  rw [hs0, add_zero, map_add] at h
  linear_combination h

lemma not_fixed (hB : B.Nondegenerate) (hL : Good B L) {X : Module.End F E} (hX : X ∈ L) {e : E}
    (h : X e = e) : e = 0 := by
  apply inj hB hL hX
  simp only [LinearMap.add_apply, LinearMap.id_apply, h, map_zero, vadd_self]

variable [FiniteDimensional F E]

lemma surj (hB : B.Nondegenerate) (hL : Good B L) {X : Module.End F E} (hX : X ∈ L) :
    Function.Surjective ((LinearMap.id : Module.End F E) + X) :=
  LinearMap.injective_iff_surjective.mp (inj hB hL hX)

lemma kill_of_orth (hB : B.Nondegenerate) (hL : Good B L) {Y : Module.End F E} (hY : Y ∈ L)
    {u : E} (hu : ∀ w, B u (Y w) = 0) : Y u = 0 := by
  apply hB.1 (Y u)
  intro x
  obtain ⟨w, rfl⟩ := surj hB hL hY x
  have h := eq1 hL hY u w
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add]
  rw [hu w] at h
  linear_combination h

lemma charVec (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) :
    ∃ z : E, ∀ v, B z v = B v v := by
  let q : Module.Dual F E :=
    { toFun := fun v => B v v
      map_add' := fun v w => by
        simp only [map_add, LinearMap.add_apply]
        rw [hs w v]
        linear_combination add_self' (B v w)
      map_smul' := fun c v => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← mul_assoc, mul_self'] }
  exact ⟨(B.toDual hB).symm q, fun v => by simp [q]⟩

lemma kills_z (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) (hL : Good B L) {z : E}
    (hz : ∀ v, B z v = B v v) {X : Module.End F E} (hX : X ∈ L) : X z = 0 :=
  kill_of_orth hB hL hX (fun w => by rw [hz]; exact selfpair hs hL hX w)

lemma kills_R (hB : B.Nondegenerate) (hL : Good B L) {X Y : Module.End F E} (hX : X ∈ L)
    (hY : Y ∈ L) {e : E} (he : Y e = 0) : Y (X e) = 0 :=
  kill_of_orth hB hL hY (fun w => by
    have := eq2 hL hX hY e w
    rw [he, map_zero, LinearMap.zero_apply, add_zero] at this
    exact this)


/-- Evaluation at `e` on `L`. -/
def ev (L : Submodule F (Module.End F E)) (e : E) : L →ₗ[F] E where
  toFun X := (X : Module.End F E) e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The maps of `L` that vanish at `e`. -/
def K (L : Submodule F (Module.End F E)) (e : E) : Submodule F (Module.End F E) :=
  (LinearMap.ker (ev L e)).map L.subtype

omit [FiniteDimensional F E] in
lemma mem_K {e : E} {Y : Module.End F E} : Y ∈ K L e ↔ Y ∈ L ∧ Y e = 0 := by
  constructor
  · rintro ⟨⟨Y, hY⟩, h, rfl⟩
    exact ⟨hY, LinearMap.mem_ker.mp h⟩
  · rintro ⟨hY, h⟩
    exact ⟨⟨Y, hY⟩, LinearMap.mem_ker.mpr h, rfl⟩

omit [FiniteDimensional F E] in
lemma good_K (hL : Good B L) (e : E) : Good B (K L e) :=
  fun Y hY => hL Y (mem_K.mp hY).1

lemma finrank_K (e : E) :
    finrank F L = finrank F (LinearMap.range (ev L e)) + finrank F (K L e) := by
  rw [K, Submodule.finrank_map_subtype_eq, LinearMap.finrank_range_add_finrank_ker]

omit [FiniteDimensional F E] in
lemma kills_sup {S : Submodule F E} {e : E} (hS : Kills L S) (he : ∀ X ∈ L, X e = 0) :
    Kills L (S ⊔ Submodule.span F {e}) := by
  intro X hX v hv
  obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_add, map_smul, hS X hX s hs, he X hX, smul_zero, add_zero]

lemma finrank_sup_line {S : Submodule F E} {e : E} (he : e ∉ S) :
    finrank F ↥(S ⊔ Submodule.span F {e}) = finrank F S + 1 := by
  have h0 : e ≠ 0 := fun h => he (h ▸ S.zero_mem)
  have hd : S ⊓ Submodule.span F {e} = ⊥ := by
    rw [← disjoint_iff]; exact (Submodule.disjoint_span_singleton' h0).mpr he
  have := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F {e})
  rw [hd, finrank_bot, add_zero, finrank_span_singleton h0] at this
  exact this

lemma codim (hB : B.Nondegenerate) : ∀ t : ℕ, ∀ (L : Submodule F (Module.End F E))
    (S : Submodule F E), Good B L → Kills L S → finrank F S + t = finrank F E →
    finrank F L ≤ T t := by
  intro t
  induction t with
  | zero =>
    intro L S hL hk ht
    have hS : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have : L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro X hX
      ext v
      exact hk X hX v (hS ▸ Submodule.mem_top)
    rw [this, finrank_bot]; exact Nat.zero_le _
  | succ t ih =>
    intro L S hL hk ht
    have hlt : S ≠ ⊤ := by
      intro h; rw [h, finrank_top] at ht; omega
    obtain ⟨e, -, he⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hlt)
    have hR : LinearMap.range (ev L e) ≤ B.orthogonal S := by
      rintro _ ⟨X, rfl⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro s hs
      exact orth_of_kill hL X.2 (hk X X.2 s hs) e
    have hRd : finrank F (LinearMap.range (ev L e)) ≤ t + 1 := by
      have := Submodule.finrank_mono hR
      rw [LinearMap.BilinForm.finrank_orthogonal hB] at this
      omega
    have hK : finrank F (K L e) ≤ T t := by
      apply ih (K L e) (S ⊔ Submodule.span F {e}) (good_K hL e)
      · exact kills_sup (fun Y hY => hk Y (mem_K.mp hY).1) (fun Y hY => (mem_K.mp hY).2)
      · rw [finrank_sup_line he]; omega
    rw [finrank_K e, T_succ]
    omega

lemma compl_facts (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) {S : Submodule F E}
    (hS : (B.restrict S).Nondegenerate) :
    (B.restrict (B.orthogonal S)).Nondegenerate ∧
    finrank F (B.orthogonal S) + finrank F S = finrank F E := by
  have hrefl : B.IsRefl := fun x y h => (hs x y) ▸ h
  have hc : IsCompl S (B.orthogonal S) :=
    (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).mp hS
  refine ⟨nondeg_of (fun x y => hs _ _) fun u hu => ?_, ?_⟩
  · apply Subtype.ext
    apply hB.1
    intro x
    have hx : x ∈ S ⊔ B.orthogonal S := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨s, hsS, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : B u s = 0 := by rw [hs]; exact u.2 s hsS
    have h2 : B u w = 0 := hu ⟨w, hw⟩
    rw [map_add, h1, h2, add_zero]
  · have := LinearMap.BilinForm.finrank_orthogonal hB S
    have := Submodule.finrank_le S
    omega

lemma cut (hs : ∀ x y, B x y = B y x) (hL : Good B L)
    {S : Submodule F E} (hk : Kills L S) (hS : (B.restrict S).Nondegenerate) :
    ∃ L' : Submodule F (Module.End F (B.orthogonal S)), Good (B.restrict (B.orthogonal S)) L' ∧
      finrank F L' = finrank F L := by
  have hrefl : B.IsRefl := fun x y h => (hs x y) ▸ h
  have hc : IsCompl S (B.orthogonal S) :=
    (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).mp hS
  have hmap : ∀ X ∈ L, ∀ v, X v ∈ B.orthogonal S := fun X hX v =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun s hsS => orth_of_kill hL hX (hk X hX s hsS) v
  let ρ : L →ₗ[F] Module.End F (B.orthogonal S) :=
    { toFun := fun X => (X : Module.End F E).restrict (fun v _ => hmap X X.2 v)
      map_add' := fun X Y => by
        ext u
        simp [LinearMap.restrict_apply]
      map_smul' := fun c X => by
        ext u
        simp [LinearMap.restrict_apply] }
  have hinj : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero _).mpr fun X hX => ?_
    apply Subtype.ext
    show (X : Module.End F E) = 0
    ext v
    have hv : v ∈ S ⊔ B.orthogonal S := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨s, hsS, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
    have h1 := hk X X.2 s hsS
    have h2 : (X : Module.End F E) u = 0 := by
      have := congrArg (fun f => ((f ⟨u, hu⟩ : B.orthogonal S) : E)) hX
      simpa [ρ, LinearMap.restrict_apply] using this
    simp [h1, h2]
  refine ⟨LinearMap.range ρ, ?_, LinearMap.finrank_range_of_inj hinj⟩
  rintro _ ⟨X, rfl⟩ u u'
  show B (↑(u + ρ X u)) (↑(u' + ρ X u')) = B ↑u ↑u'
  rw [Submodule.coe_add, Submodule.coe_add]
  exact hL X X.2 u u'

lemma plane (hs : ∀ x y, B x y = B y x) {a b : E} (ha : B a a = 0) (hab : B a b = 1) :
    (B.restrict (Submodule.span F {a} ⊔ Submodule.span F {b})).Nondegenerate ∧
    finrank F ↥(Submodule.span F {a} ⊔ Submodule.span F {b}) = 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab
  have hb : b ∉ Submodule.span F {a} := by
    intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul, ha, smul_zero] at hab
    exact zero_ne_one hab
  constructor
  · refine nondeg_of (fun x y => hs _ _) ?_
    rintro ⟨x, hx⟩ hx0
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy2
    have h1 := hx0 ⟨a, Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)⟩
    have h2 := hx0 ⟨b, Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)⟩
    change B (c • a + d • b) a = 0 at h1
    change B (c • a + d • b) b = 0 at h2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ha, hs b a, hab] at h1 h2
    have hd : d = 0 := by simpa using h1
    subst hd
    have hc : c = 0 := by simpa using h2
    subst hc
    apply Subtype.ext
    simp
  · rw [finrank_sup_line hb, finrank_span_singleton ha0]

omit [FiniteDimensional F E] in
lemma line {z : E} (hz : B z z ≠ 0) :
    (B.restrict (Submodule.span F {z})).Nondegenerate ∧
    finrank F ↥(Submodule.span F {z}) = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨⟨?_, ?_⟩, finrank_span_singleton hz0⟩
  · rintro ⟨x, hx⟩ hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h1 := hx0 ⟨z, Submodule.mem_span_singleton_self z⟩
    change B (c • z) z = 0 at h1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have : c = 0 := (mul_eq_zero.mp h1).resolve_right hz
    subst this
    apply Subtype.ext; simp
  · rintro ⟨x, hx⟩ hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h1 := hx0 ⟨z, Submodule.mem_span_singleton_self z⟩
    change B z (c • z) = 0 at h1
    rw [map_smul, smul_eq_mul] at h1
    have : c = 0 := (mul_eq_zero.mp h1).resolve_right hz
    subst this
    apply Subtype.ext; simp

omit [FiniteDimensional F E] in
lemma exists_one (hB : B.Nondegenerate) {a : E} (ha : a ≠ 0) : ∃ e, B a e = 1 := by
  by_contra h
  simp only [not_exists] at h
  exact ha (hB.1 a fun e => (zmod2 _).resolve_right (h e))


omit [FiniteDimensional F E] in
lemma kills_span {a : E} (ha : ∀ X ∈ L, X a = 0) : Kills L (Submodule.span F {a}) := by
  intro X hX v hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, ha X hX, smul_zero]

lemma common (L : Submodule F (Module.End F E))
    (hcomm : ∀ X ∈ L, ∀ Y ∈ L, ∀ v, X (Y v) = Y (X v)) (hsq : ∀ X ∈ L, ∀ v, X (X v) = 0)
    {v : E} (hv : v ≠ 0) : ∃ a : E, a ≠ 0 ∧ ∀ X ∈ L, X a = 0 := by
  classical
  have key : ∀ T : Finset (Module.End F E), (∀ X ∈ T, X ∈ L) →
      ∃ a : E, a ≠ 0 ∧ ∀ X ∈ T, X a = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨v, hv, by simp⟩
    | insert Y T hY ih =>
      intro hT
      obtain ⟨a, ha, haT⟩ := ih (fun X hX => hT X (Finset.mem_insert_of_mem hX))
      have hYL := hT Y (Finset.mem_insert_self _ _)
      by_cases hYa : Y a = 0
      · refine ⟨a, ha, fun X hX => ?_⟩
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact hYa
        · exact haT X hX
      · refine ⟨Y a, hYa, fun X hX => ?_⟩
        rcases Finset.mem_insert.mp hX with rfl | hX
        · exact hsq _ hYL a
        · rw [hcomm X (hT X (Finset.mem_insert_of_mem hX)) Y hYL, haT X hX, map_zero]
  have : Finite (Module.End F E) := Module.finite_of_finite F
  obtain ⟨a, ha, haT⟩ := key (Set.toFinite (L : Set (Module.End F E))).toFinset
    (fun X hX => by simpa using hX)
  exact ⟨a, ha, fun X hX => haT X (by simpa using hX)⟩

lemma fixedPair (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) (hL : Good B L) {z : E}
    (hz : ∀ v, B z v = B v v) (hzz : B z z = 0) (hd : 0 < finrank F E) :
    ∃ a e : E, B a a = 0 ∧ B a e = 1 ∧ ∀ Y ∈ L, Y e = 0 → Y a = 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    have hq : ∀ v, B v v = 0 := fun v => by rw [← hz]; simp
    by_cases hex : ∃ X ∈ L, ∃ e, B e (X e) ≠ 0
    · obtain ⟨X, hX, e, he⟩ := hex
      refine ⟨X e, e, selfpair hs hL hX e, ?_, fun Y hY hYe => kills_R hB hL hX hY hYe⟩
      rw [hs]; exact (zmod2 _).resolve_left he
    · simp only [not_exists, not_and, not_not] at hex
      have hadj : ∀ X ∈ L, ∀ v w, B v (X w) = B (X v) w := by
        intro X hX v w
        have h := hex X hX (v + w)
        simp only [map_add, LinearMap.add_apply, hex X hX v, hex X hX w, zero_add,
          add_zero] at h
        rw [hs w (X v)] at h
        linear_combination h - add_self' (B (X v) w)
      have hsq : ∀ X ∈ L, ∀ v, X (X v) = 0 := by
        intro X hX w
        apply hB.2
        intro v
        have h := eq1 hL hX v w
        rw [hadj X hX v w] at h
        rw [hadj X hX v (X w)]
        linear_combination h - add_self' (B (X v) w)
      have hcomm : ∀ X ∈ L, ∀ Y ∈ L, ∀ v, X (Y v) = Y (X v) := by
        intro X hX Y hY v
        have h := hsq (X + Y) (L.add_mem hX hY) v
        simp only [LinearMap.add_apply, map_add, hsq X hX v, hsq Y hY v, zero_add,
          add_zero] at h
        exact (veq_of_add h).symm
      have : Nontrivial E := Module.finrank_pos_iff.mp hd
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      obtain ⟨a, ha, haL⟩ := common L hcomm hsq hv
      obtain ⟨e, he⟩ := exists_one hB ha
      exact ⟨a, e, hq a, he, fun Y hY _ => haL Y hY⟩
  · obtain ⟨e, he⟩ := exists_one hB hz0
    exact ⟨z, e, hzz, he, fun Y hY _ => kills_z hB hs hL hz hY⟩

end General

lemma even_alt : ∀ d : ℕ, ∀ (E : Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E],
    finrank F E = d → ∀ B : LinearMap.BilinForm F E, B.Nondegenerate →
    (∀ x y, B x y = B y x) → (∀ v, B v v = 0) → Even d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro E _ _ _ hd B hB hs halt
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0; exact ⟨0, rfl⟩
  · have : Nontrivial E := Module.finrank_pos_iff.mp (hd ▸ hpos)
    obtain ⟨a, ha⟩ := exists_ne (0 : E)
    obtain ⟨b, hab⟩ := exists_one hB ha
    obtain ⟨hpn, hp2⟩ := plane hs (halt a) hab
    obtain ⟨hUn, hUd⟩ := compl_facts hB hs hpn
    obtain ⟨k, hk⟩ := ih (d - 2) (by omega) _ (by omega) _ hUn (fun x y => hs _ _)
      (fun v => halt _)
    exact ⟨k + 1, by omega⟩

section General2

variable {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {B : LinearMap.BilinForm F E} {L : Submodule F (Module.End F E)}

lemma even_char (hB : B.Nondegenerate) (hs : ∀ x y, B x y = B y x) {z : E}
    (hz : ∀ v, B z v = B v v) (hzz : B z z = 0) : Even (finrank F E) := by
  by_cases hz0 : z = 0
  · subst hz0
    exact even_alt _ E rfl B hB hs (fun v => by rw [← hz]; simp)
  · obtain ⟨e, he⟩ := exists_one hB hz0
    obtain ⟨hpn, hp2⟩ := plane hs hzz he
    obtain ⟨hUn, hUd⟩ := compl_facts hB hs hpn
    obtain ⟨k, hk⟩ := even_alt _ _ rfl _ hUn (fun x y => hs _ _) (fun u => by
      show B u u = 0
      rw [← hz]
      exact u.2 z (Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)))
    exact ⟨k + 1, by omega⟩

end General2



theorem upper : ∀ d : ℕ, ∀ (E : Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E],
    finrank F E = d → ∀ B : LinearMap.BilinForm F E, B.Nondegenerate →
    (∀ x y, B x y = B y x) →
    ∀ L : Submodule F (Module.End F E), Good B L → finrank F L ≤ T (d / 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro E _ _ _ hd B hB hs L hL
  obtain ⟨z, hz⟩ := charVec hB hs
  rcases zmod2 (B z z) with hzz | hzz
  · rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0
      have := codim hB 0 L ⊥ hL (fun _ _ v hv => by rw [(Submodule.mem_bot F).mp hv, map_zero])
        (by simp [hd])
      simpa using this
    · obtain ⟨m, hm⟩ := even_char hB hs hz hzz
      rw [hd] at hm
      have hd2 : d / 2 = m := by omega
      rw [hd2]
      obtain ⟨a, e, haa, hae, hK⟩ := fixedPair hB hs hL hz hzz (hd ▸ hpos)
      have he0 : e ≠ 0 := by rintro rfl; simp at hae
      have hdim := finrank_K (L := L) e
      by_cases hr : finrank F (LinearMap.range (ev L e)) ≤ m
      · obtain ⟨hpn, hp2⟩ := plane hs haa hae
        have hkill : Kills (K L e) (Submodule.span F {a} ⊔ Submodule.span F {e}) :=
          kills_sup (kills_span fun Y hY => hK Y (mem_K.mp hY).1 (mem_K.mp hY).2)
            (fun Y hY => (mem_K.mp hY).2)
        obtain ⟨hUn, hUd⟩ := compl_facts hB hs hpn
        obtain ⟨L', hL', hL'd⟩ := cut hs (good_K hL e) hkill hpn
        have h1 := ih (d - 2) (by omega) _ (by omega) _ hUn (fun x y => hs _ _) L' hL'
        have h2 : (d - 2) / 2 = m - 1 := by omega
        rw [h2, hL'd] at h1
        have h3 := T_succ (m - 1)
        rw [show m - 1 + 1 = m by omega] at h3
        omega
      · rw [not_le] at hr
        have heR : e ∉ LinearMap.range (ev L e) := by
          rintro ⟨X, hX⟩
          exact he0 (not_fixed hB hL X.2 hX)
        have hkill : Kills (K L e) (LinearMap.range (ev L e) ⊔ Submodule.span F {e}) := by
          refine kills_sup ?_ (fun Y hY => (mem_K.mp hY).2)
          rintro Y hY _ ⟨X, rfl⟩
          exact kills_R hB hL X.2 (mem_K.mp hY).1 (mem_K.mp hY).2
        have hsd := finrank_sup_line heR
        have hle := Submodule.finrank_le (LinearMap.range (ev L e) ⊔ Submodule.span F {e})
        obtain ⟨t, ht⟩ : ∃ t, finrank F (LinearMap.range (ev L e)) + 1 + t = 2 * m :=
          ⟨d - finrank F (LinearMap.range (ev L e)) - 1, by omega⟩
        have h1 := codim hB t (K L e) _ (good_K hL e) hkill (by omega)
        have h2 := high hr ht
        omega
  · obtain ⟨hln, hl1⟩ := line (B := B) (z := z) (by rw [hzz]; exact one_ne_zero)
    have hkill : Kills L (Submodule.span F {z}) :=
      kills_span fun X hX => kills_z hB hs hL hz hX
    obtain ⟨hUn, hUd⟩ := compl_facts hB hs hln
    obtain ⟨L', hL', hL'd⟩ := cut hs hL hkill hln
    have h1 := ih (d - 1) (by omega) _ (by omega) _ hUn (fun x y => hs _ _) L' hL'
    rw [← hL'd]
    exact h1.trans (T_mono (by omega))

section Mat

/-- The dot product as a bilinear form. -/
noncomputable def dot (n : ℕ) : LinearMap.BilinForm F (Fin n → F) := Matrix.toBilin' 1

lemma dot_apply {n : ℕ} (v w : Fin n → F) : dot n v w = v ⬝ᵥ w := by
  simp [dot, Matrix.toBilin'_apply']

lemma dot_symm {n : ℕ} (x y : Fin n → F) : dot n x y = dot n y x := by
  rw [dot_apply, dot_apply, dotProduct_comm]

lemma dot_nondeg {n : ℕ} : (dot n).Nondegenerate := by
  refine nondeg_of dot_symm fun v hv => ?_
  ext i
  have := hv (Pi.single i 1)
  rw [dot_apply, dotProduct_single, mul_one] at this
  exact this

lemma upper_mat {n : ℕ} (W : AffineSubspace F (Matrix (Fin n) (Fin n) F))
    (hne : (W : Set (Matrix (Fin n) (Fin n) F)).Nonempty)
    (hW : ∀ A ∈ W, A * A.transpose = 1) :
    finrank F W.direction ≤ T (n / 2) := by
  obtain ⟨A, hA⟩ := hne
  have hAA : A.transpose * A = 1 := mul_eq_one_comm.mp (hW A hA)
  let Φ : W.direction →ₗ[F] Module.End F (Fin n → F) :=
    (Matrix.toLin' : Matrix (Fin n) (Fin n) F ≃ₗ[F] _).toLinearMap ∘ₗ
      LinearMap.mulLeft F A.transpose ∘ₗ W.direction.subtype
  have hΦ : Function.Injective Φ := by
    intro M N h
    have h1 : A.transpose * (M : Matrix (Fin n) (Fin n) F) = A.transpose * N :=
      Matrix.toLin'.injective h
    have h2 := congrArg (A * ·) h1
    simp only [← Matrix.mul_assoc, hW A hA, Matrix.one_mul] at h2
    exact Subtype.ext h2
  have hgood : Good (dot n) (LinearMap.range Φ) := by
    rintro _ ⟨M, rfl⟩ v w
    have hM : (M : Matrix (Fin n) (Fin n) F) + A ∈ W := by
      have := AffineSubspace.vadd_mem_of_mem_direction M.2 hA
      simpa [vadd_eq_add] using this
    have hMM : ((M : Matrix (Fin n) (Fin n) F) + A).transpose * (M + A) = 1 :=
      mul_eq_one_comm.mp (hW _ hM)
    have hG : (1 + A.transpose * (M : Matrix (Fin n) (Fin n) F)).transpose *
        (1 + A.transpose * M) = 1 := by
      have : (1 + A.transpose * (M : Matrix (Fin n) (Fin n) F)) = A.transpose * (M + A) := by
        rw [Matrix.mul_add, hAA, add_comm]
      rw [this, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc A, hW A hA, Matrix.one_mul, hMM]
    have hv : ∀ u, u + Φ M u = (1 + A.transpose * (M : Matrix (Fin n) (Fin n) F)).mulVec u :=
      fun u => by
        simp [Φ, Matrix.add_mulVec, Matrix.toLin'_apply, LinearMap.mulLeft_apply]
    rw [hv, hv, dot_apply, dot_apply, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
  have := upper n (Fin n → F) (Module.finrank_fin_fun F) (dot n) dot_nondeg dot_symm _ hgood
  rwa [LinearMap.finrank_range_of_inj hΦ] at this

-- Credit: the attaining half below (P, PtP, Psi, Psi_inj, orth_of, attain) follows chalu72's
-- Lean (p451_P, p451_PtP, p451_L, p451_inj, p451_orth, p451_lower in proofs/mo-319337.lean,
-- branch mo-319337-corrected of chalu72/open-math-agents, commit 0b05a8a785, issue 386294),
-- licensed under Apache-2.0, adapted: PtP by a two-term split, injectivity via Psi_entry.
-- The construction is ckpxgfnksd-max's (issue 243863).

/-- The `n × m` matrix with a one at `(a, k)` when `a / 2 = k`. -/
def P (m n : ℕ) : Matrix (Fin n) (Fin m) F := Matrix.of fun a k => if (a : ℕ) / 2 = k then 1 else 0

lemma PtP {m n : ℕ} (h : 2 * m ≤ n) : (P m n).transpose * P m n = 0 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.zero_apply,
    mul_ite, mul_one, mul_zero]
  by_cases hkl : k = l
  · subst hkl
    rw [Fintype.sum_eq_add (⟨2 * k, by omega⟩ : Fin n) ⟨2 * k + 1, by omega⟩
      (by simp [Fin.ext_iff])]
    · simp only [if_true, show (2 * (k : ℕ)) / 2 = k by omega,
        show (2 * (k : ℕ) + 1) / 2 = k by omega]
      exact add_self' 1
    · rintro x ⟨hx1, hx2⟩
      have : (x : ℕ) / 2 ≠ k := by
        intro h'
        rcases Nat.even_or_odd' (x : ℕ) with ⟨j, hj | hj⟩
        · exact hx1 (Fin.ext (by simp; omega))
        · exact hx2 (Fin.ext (by simp; omega))
      simp [this]
  · refine Finset.sum_eq_zero fun x _ => ?_
    have : ¬ ((x : ℕ) / 2 = l ∧ (x : ℕ) / 2 = k) := by
      rintro ⟨h1, h2⟩; exact hkl (Fin.ext (by omega))
    by_cases h1 : (x : ℕ) / 2 = l <;> by_cases h2 : (x : ℕ) / 2 = k <;> simp_all

/-- The linear map `c ↦ P C Pᵀ`, with `C i j = c s(i, j)`. -/
def Psi (m n : ℕ) : (Sym2 (Fin m) → F) →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun c := P m n * Matrix.of (fun i j => c s(i, j)) * (P m n).transpose
  map_add' c d := by
    have : Matrix.of (fun i j => (c + d) s(i, j)) =
        Matrix.of (fun i j => c s(i, j)) + Matrix.of (fun i j => d s(i, j)) := by
      ext; simp
    rw [this, Matrix.mul_add, Matrix.add_mul]
  map_smul' r c := by
    have : Matrix.of (fun i j => (r • c) s(i, j)) = r • Matrix.of (fun i j => c s(i, j)) := by
      ext; simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma P_two {m n : ℕ} (i : Fin m) (h : 2 * (i : ℕ) < n) (k : Fin m) :
    P m n ⟨2 * i, h⟩ k = if i = k then 1 else 0 := by
  simp only [P, Matrix.of_apply, Fin.ext_iff]
  congr 1
  simp

lemma Psi_entry {m n : ℕ} (hm : 2 * m ≤ n) (c : Sym2 (Fin m) → F) (i j : Fin m) :
    Psi m n c ⟨2 * i, by omega⟩ ⟨2 * j, by omega⟩ = c s(i, j) := by
  simp only [Psi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.transpose_apply,
    P_two, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma Psi_inj {m n : ℕ} (hm : 2 * m ≤ n) : Function.Injective (Psi m n) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  funext s
  induction s using Sym2.ind with
  | _ i j =>
    have := Psi_entry hm c i j
    rw [hc] at this
    simpa using this.symm

lemma orth_of {m n : ℕ} (h : 2 * m ≤ n) (C : Matrix (Fin m) (Fin m) F) (hC : C.transpose = C) :
    (1 + P m n * C * (P m n).transpose) * (1 + P m n * C * (P m n).transpose).transpose = 1 := by
  set X := P m n * C * (P m n).transpose with hXdef
  have hX : X.transpose = X := by
    simp [X, Matrix.transpose_mul, hC, Matrix.mul_assoc]
  have hXX : X * X = 0 := by
    simp only [hXdef, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P m n).transpose (P m n), PtP h, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero]
  rw [Matrix.transpose_add, Matrix.transpose_one, hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hXX, add_zero]
  rw [add_assoc, vadd_self, add_zero]

lemma attain (n : ℕ) : ∃ W : AffineSubspace F (Matrix (Fin n) (Fin n) F),
    (W : Set (Matrix (Fin n) (Fin n) F)).Nonempty ∧ (∀ A ∈ W, A * A.transpose = 1) ∧
    finrank F W.direction = T (n / 2) := by
  have hm : 2 * (n / 2) ≤ n := by omega
  refine ⟨AffineSubspace.mk' 1 (LinearMap.range (Psi (n / 2) n)),
    AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · intro A hA
    rw [AffineSubspace.mem_mk'] at hA
    obtain ⟨c, hc⟩ := hA
    have : A = 1 + Psi (n / 2) n c := by rw [hc, vsub_eq_sub]; abel
    rw [this]
    refine orth_of hm _ ?_
    ext i j
    simp [Sym2.eq_swap]
  · rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj (Psi_inj hm),
      Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin]

theorem final : ∀ n : ℕ,
    IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      (W : Set (Matrix (Fin n) (Fin n) (ZMod 2))).Nonempty ∧
      (∀ A ∈ W, A * A.transpose = 1) ∧ Module.finrank (ZMod 2) W.direction = k}
      ((n / 2 + 1).choose 2) := by
  intro n
  refine ⟨attain n, ?_⟩
  rintro k ⟨W, hne, hW, rfl⟩
  exact upper_mat W hne hW

end Mat

end W319337

theorem OMA.solution : type_of% @OMA.S_mo_319337_c2.main := W319337.final
