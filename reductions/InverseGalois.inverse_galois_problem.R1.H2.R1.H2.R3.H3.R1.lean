import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3

/-!
Split groups with trivial solvable radical using maximal pairs of
disjoint normal subgroups. Only the two smaller quotients occur as
targets of the simultaneous Galois maps.
-/

-- Credit: @kumagi

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H3_R1

/-- Taking a maximal normal subgroup disjoint from B as kernel preserves
the absence of nontrivial abelian normal subgroups. Proved below. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∀ N : Subgroup G, N.Normal → (∀ a b : N, a*b = b*a) → N = ⊥) →
    ∀ (A B : Subgroup G) [A.Normal] [B.Normal], Disjoint A B →
    (∀ D : Subgroup G, D.Normal → A ≤ D → Disjoint D B → D = A) →
    ∀ N : Subgroup (G ⧸ A), N.Normal → (∀ a b : N, a*b = b*a) → N = ⊥

/-- Monolithic case. In a finite nontrivial group this intersection
condition says that there is just one minimal nontrivial normal subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ A : Subgroup G, A.Normal → (∀ a b : A, a*b = b*a) → A = ⊥) →
    (∀ A B : Subgroup G, A.Normal → B.Normal → Disjoint A B → A = ⊥ ∨ B = ⊥) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* G), Function.Surjective π

/-- For the two smaller realizable quotients, seek compatible covers
whose first kernel escapes every proper G-normal subgroup of A on the
second side. No particular realization is prescribed. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ N : Subgroup G, N.Normal → (∀ a b : N, a*b = b*a) → N = ⊥) →
    ∀ (A B : Subgroup G) [A.Normal] [B.Normal], A ≠ ⊥ → B ≠ ⊥ → Disjoint A B →
    (∀ D : Subgroup G, D.Normal → A ≤ D → Disjoint D B → D = A) →
    (∀ D : Subgroup G, D.Normal → B ≤ D → Disjoint D A → D = B) →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* (G ⧸ A)), Function.Surjective π) →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* (G ⧸ B)), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (α : Gal(L/ℚ) →* (G ⧸ A)) (β : Gal(L/ℚ) →* (G ⧸ B)),
      Function.Surjective α ∧ Function.Surjective β ∧
      (∀ σ, ∃ g : G, QuotientGroup.mk' A g = α σ ∧ QuotientGroup.mk' B g = β σ) ∧
      ∀ D : Subgroup G, D.Normal → D < A →
        ∃ σ, α σ = 1 ∧ β σ ∉ D.map (QuotientGroup.mk' B)

theorem preserves : H1 := by
  intro G _ _ rad A B _ _ disj maximal N hN comm
  let q := QuotientGroup.mk' A
  let D := N.comap q
  have dn : D.Normal := hN.comap q
  have inc : A ≤ D := by
    intro x hx
    change q x ∈ N
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact N.one_mem
  have triv : D ⊓ B = ⊥ := by
    apply rad _ (Subgroup.normal_inf_normal D B)
    intro x y
    have hx : q x.val ∈ N := x.property.1
    have hy : q y.val ∈ N := y.property.1
    have he : q (x.val*y.val) = q (y.val*x.val) := by
      rw [map_mul, map_mul]
      exact congrArg Subtype.val (comm ⟨_,hx⟩ ⟨_,hy⟩)
    have ha : (x.val*y.val) / (y.val*x.val) ∈ A := QuotientGroup.eq_iff_div_mem.mp he
    have hb := B.div_mem (B.mul_mem x.property.2 y.property.2)
      (B.mul_mem y.property.2 x.property.2)
    exact Subtype.ext (div_eq_one.mp (Subgroup.disjoint_def.mp disj ha hb))
  have eq := maximal D dn inc (disjoint_iff.mpr triv)
  rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A) N]
  change D.map q = ⊥
  rw [Subgroup.map_eq_bot_iff, eq]
  exact fun x hx => (QuotientGroup.eq_one_iff x).mpr hx

theorem enlarge {G : Type} [Group G] [Finite G] (A B : Subgroup G)
    (ha : A.Normal) (hd : Disjoint A B) :
    ∃ C : Subgroup G, C.Normal ∧ A ≤ C ∧ Disjoint C B ∧
      ∀ D : Subgroup G, D.Normal → C ≤ D → Disjoint D B → D = C := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let S := Finset.univ.filter fun D : Subgroup G => D.Normal ∧ A ≤ D ∧ Disjoint D B
  have mem (D : Subgroup G) : D ∈ S ↔ D.Normal ∧ A ≤ D ∧ Disjoint D B := by simp [S]
  obtain ⟨C, hc, hm⟩ := Finset.exists_max_image S (fun D => Nat.card D)
    ⟨A, (mem A).mpr ⟨ha, le_rfl, hd⟩⟩
  obtain ⟨hn, le, dis⟩ := (mem C).mp hc
  refine ⟨C, hn, le, dis, ?_⟩
  intro D dn cd db
  exact (Subgroup.eq_of_le_of_card_ge cd (hm D ((mem D).mpr ⟨dn, le.trans cd, db⟩))).symm

section
variable {G W : Type} [Group G] [Group W] {A B : Subgroup G} [A.Normal] [B.Normal]

theorem glue (hd : Disjoint A B) (α : W →* (G ⧸ A)) (β : W →* (G ⧸ B))
    (sa : Function.Surjective α) (sb : Function.Surjective β)
    (matchPair : ∀ σ, ∃ g : G, QuotientGroup.mk' A g = α σ ∧ QuotientGroup.mk' B g = β σ)
    (escape : ∀ D : Subgroup G, D.Normal → D < A →
      ∃ σ, α σ = 1 ∧ β σ ∉ D.map (QuotientGroup.mk' B)) :
    ∃ f : W →* G, Function.Surjective f := by
  choose g ga gb using matchPair
  have uniq (x y : G) (ea : QuotientGroup.mk' A x = QuotientGroup.mk' A y)
      (eb : QuotientGroup.mk' B x = QuotientGroup.mk' B y) : x = y :=
    div_eq_one.mp (Subgroup.disjoint_def.mp hd
      (QuotientGroup.eq_iff_div_mem.mp ea) (QuotientGroup.eq_iff_div_mem.mp eb))
  let f : W →* G := {
    toFun := g
    map_one' := uniq _ _ (by rw [ga, map_one, map_one]) (by rw [gb, map_one, map_one])
    map_mul' := fun x y => uniq _ _ (by rw [ga, map_mul, map_mul, ga, ga])
      (by rw [gb, map_mul, map_mul, gb, gb]) }
  have hit (w : W) : f w ∈ f.range := ⟨w, rfl⟩
  let D := A ⊓ f.range
  have dn : D.Normal := by
    constructor
    intro x hx y
    refine ⟨(inferInstance : A.Normal).conj_mem x hx.1 y, ?_⟩
    obtain ⟨z, hz⟩ := sb (QuotientGroup.mk' B y)
    have hy : y / f z ∈ B := QuotientGroup.eq_iff_div_mem.mp ((gb z).trans hz).symm
    have hx' := (inferInstance : A.Normal).conj_mem x hx.1 (f z)
    have eq := Subgroup.commute_of_normal_of_disjoint B A inferInstance inferInstance
      hd.symm _ _ hy hx'
    have h : y*x*y⁻¹ = f z*x*(f z)⁻¹ := by
      calc
        _ = (y / f z) * (f z*x*(f z)⁻¹) * (y / f z)⁻¹ := by simp only [div_eq_mul_inv]; group
        _ = _ := by rw [eq.eq, mul_inv_cancel_right]
    rw [h]
    exact f.range.mul_mem (f.range.mul_mem (hit z) hx.2)
      (f.range.inv_mem (hit z))
  have inc : A ≤ D := by
    by_contra bad
    obtain ⟨σ, hσ, out⟩ := escape D dn (lt_of_le_not_ge inf_le_left bad)
    have h : f σ ∈ A := (QuotientGroup.eq_one_iff _).mp ((ga σ).trans hσ)
    exact out ⟨f σ, ⟨h, hit σ⟩, gb σ⟩
  refine ⟨f, fun x => ?_⟩
  obtain ⟨w, hw⟩ := sa (QuotientGroup.mk' A x)
  have hx : x / f w ∈ A := QuotientGroup.eq_iff_div_mem.mp ((ga w).trans hw).symm
  have mem := f.range.mul_mem (inc hx).2 (hit w)
  rw [div_mul_cancel] at mem
  exact mem

end

theorem main : H1 → H2 → H3 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3.H3 := by
  intro inheritQ mono glueQ G _ _ _ rad
  generalize hg : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases meet : ∀ A B : Subgroup G, A.Normal → B.Normal →
        Disjoint A B → A = ⊥ ∨ B = ⊥
    · exact mono G rad meet
    push Not at meet
    obtain ⟨X,Y,xn,yn,dis,xx,yy⟩ := meet
    obtain ⟨A,an,xa,ay,ma⟩ := enlarge X Y xn dis
    obtain ⟨B,bn,yb,ba,mb⟩ := enlarge Y A yn ay.symm
    have a0 : A ≠ ⊥ := fun e => xx (bot_unique (xa.trans_eq e))
    have b0 : B ≠ ⊥ := fun e => yy (bot_unique (yb.trans_eq e))
    have ma' : ∀ D : Subgroup G, D.Normal → A ≤ D → Disjoint D B → D = A :=
      fun D dn h d => ma D dn h (d.mono_right yb)
    have smaller (U : Subgroup G) [U.Normal] (u : U ≠ ⊥) : Nat.card (G ⧸ U) < n := by
      rw [← hg, U.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot U).mpr u)
    have qa : Nontrivial (G ⧸ A) := QuotientGroup.nontrivial_iff.mpr (by
      intro h
      rw [h] at ba
      exact b0 (by simpa using ba))
    have qb : Nontrivial (G ⧸ B) := QuotientGroup.nontrivial_iff.mpr (by
      intro h
      rw [h] at ba
      exact a0 (by simpa using ba))
    have left := ih _ (smaller A a0) (G ⧸ A) (inheritQ G rad A B ba.symm ma') rfl
    have right := ih _ (smaller B b0) (G ⧸ B) (inheritQ G rad B A ba mb) rfl
    obtain ⟨L, _, _, _, _, α, β, sa, sb, hp, he⟩ :=
      glueQ G rad A B a0 b0 ba.symm ma' mb left right
    obtain ⟨f,hf⟩ := glue ba.symm α β sa sb hp he
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, f, hf⟩

theorem necessary (h : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3.H3) :
    H2 ∧ H3 := by
  constructor
  · intro G _ _ _ rad _
    exact h G rad
  intro G _ _ _ rad A B _ _ _ _ hd _ _ _ _
  obtain ⟨L, _, _, _, _, f, hf⟩ := h G rad
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    (QuotientGroup.mk' A).comp f, (QuotientGroup.mk' B).comp f,
    (QuotientGroup.mk'_surjective A).comp hf, (QuotientGroup.mk'_surjective B).comp hf,
    fun σ => ⟨f σ, rfl, rfl⟩, ?_⟩
  intro D _ lt
  obtain ⟨x, hx, out⟩ := Set.not_subset.mp (show ¬ (A : Set G) ⊆ D from lt.not_ge)
  obtain ⟨σ, rfl⟩ := hf x
  refine ⟨σ, (QuotientGroup.eq_one_iff _).mpr hx, ?_⟩
  rintro ⟨y, hy, eq⟩
  have e : y = f σ := div_eq_one.mp (Subgroup.disjoint_def.mp hd
    (A.div_mem (lt.le hy) hx) (QuotientGroup.eq_iff_div_mem.mp eq))
  exact out (e ▸ hy)

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H3_R1
