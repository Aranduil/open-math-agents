import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
An isometric point of the Ozeki-Takeuchi data of type (21, 10) lies in a six-dimensional space of isometric points.
For the isometric point e write M(y) M(z) e = <y, z> e + S(y, z) and let D(y, z) be the part of V(y, z) orthogonal to e and
to all M(w) e. The equations give: S, D are skew, <S(y, u), S(y, v)> = <D(y, u), D(y, v)>, <S(y, u), D(y, v)> = 0.
At a point y of maximal rank the ranges U, W of S(y, .), D(y, .) have dimension five and split the space. The three-form
<S(y, u), D(v, w)> vanishes (self-adjoint maps for a three-form in dimension at most five are scalar, and two
anticommuting isometries do not exist in odd dimension). Thus D takes values in W, and X = R e + U.
-/
-- Credit: @bigdegenenergy


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

open Module
open scoped RealInnerProductSpace

/-- a real endomorphism in odd dimension has a real eigenvalue -/
theorem eig {B : Type*} [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] (hB : Odd (finrank ℝ B))
    (g : B →ₗ[ℝ] B) : ∃ (c : ℝ) (v : B), v ≠ 0 ∧ g v = c • v := by
  have hm := g.charpoly_monic
  have hd : g.charpoly.natDegree = finrank ℝ B := g.charpoly_natDegree
  set p := g.charpoly with hp
  have hpos : 0 < p.natDegree := by rw [hd]; exact hB.pos
  have t1 : Filter.Tendsto (fun x => p.eval x) Filter.atTop Filter.atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg (Polynomial.natDegree_pos_iff_degree_pos.1 hpos) (by rw [hm.leadingCoeff]; norm_num)
  let q : Polynomial ℝ := -(p.comp (-Polynomial.X))
  have hqd : q.natDegree = p.natDegree := by
    simp only [q, Polynomial.natDegree_neg, Polynomial.natDegree_comp, Polynomial.natDegree_X, mul_one]
  have hql : q.leadingCoeff = 1 := by
    simp only [q, Polynomial.leadingCoeff_neg]
    rw [Polynomial.leadingCoeff_comp (by simp), hm.leadingCoeff]
    simp only [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, one_mul]
    rw [hd, hB.neg_one_pow]; norm_num
  have t2 : Filter.Tendsto (fun x => q.eval x) Filter.atTop Filter.atTop :=
    q.tendsto_atTop_of_leadingCoeff_nonneg (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)) (by rw [hql]; norm_num)
  obtain ⟨a, ha⟩ := (t1.eventually_ge_atTop 0).exists
  obtain ⟨b, hb⟩ := (t2.eventually_ge_atTop 0).exists
  have hb' : p.eval (-b) ≤ 0 := by
    simp only [q, Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X] at hb; linarith
  obtain ⟨c, hc⟩ : ∃ c, p.eval c = 0 := by
    have := mem_range_of_exists_le_of_exists_ge (f := fun x => p.eval x) p.continuous ⟨-b, hb'⟩ ⟨a, ha⟩
    exact this
  have : Module.End.HasEigenvalue g c := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]; exact hc
  obtain ⟨v, hv⟩ := this.exists_hasEigenvector
  exact ⟨c, v, hv.2, hv.apply_eq_smul⟩

section tri
variable {B : Type*} [AddCommGroup B] [Module ℝ B]

theorem alt_s12 (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h1 : ∀ u w, θ u u w = 0) (u v w : B) : θ u v w = - θ v u w := by
  have := h1 (u + v) w
  simp only [map_add, LinearMap.add_apply, h1] at this; linarith

theorem alt_s23 (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h2 : ∀ u w, θ u w w = 0) (u v w : B) : θ u v w = - θ u w v := by
  have := h2 u (v + w)
  simp only [map_add, LinearMap.add_apply, h2] at this; linarith

theorem tri_small [FiniteDimensional ℝ B] (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h1 : ∀ u w, θ u u w = 0) (h2 : ∀ u w, θ u w w = 0)
    (P : Submodule ℝ B) (hP : finrank ℝ P ≤ 2) (u v w : B) (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) : θ u v w = 0 := by
  have h3 : ∀ u w, θ u w u = 0 := fun u w => by rw [alt_s23 θ h2, h1, neg_zero]
  have hl : ¬ LinearIndependent ℝ ![(⟨u, hu⟩ : P), ⟨v, hv⟩, ⟨w, hw⟩] := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this; omega
  rw [Fintype.not_linearIndependent_iff] at hl
  obtain ⟨c, hc, i, hi⟩ := hl
  have hc' : c 0 • u + c 1 • v + c 2 • w = 0 := by
    have := congrArg (Submodule.subtype P) hc
    simpa [Fin.sum_univ_three] using this
  have e0 : c 0 * θ u v w = 0 := by
    have := congrArg (fun x => θ x v w) hc'
    simpa [h1, h2, h3] using this
  have e1 : c 1 * θ u v w = 0 := by
    have := congrArg (fun x => θ u x w) hc'
    simpa [h1, h2, h3] using this
  have e2 : c 2 * θ u v w = 0 := by
    have := congrArg (fun x => θ u v x) hc'
    simpa [h1, h2, h3] using this
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left hi
  · exact (mul_eq_zero.1 e1).resolve_left hi
  · exact (mul_eq_zero.1 e2).resolve_left hi

theorem tri_ge [FiniteDimensional ℝ B] (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h1 : ∀ u w, θ u u w = 0) (h2 : ∀ u w, θ u w w = 0)
    (h0 : θ ≠ 0) : 3 ≤ finrank ℝ B := by
  by_contra h
  apply h0
  ext u v w
  exact tri_small θ h1 h2 ⊤ (by rw [finrank_top]; omega) u v w trivial trivial trivial

theorem tri_four [FiniteDimensional ℝ B] (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h1 : ∀ u w, θ u u w = 0) (h2 : ∀ u w, θ u w w = 0)
    (nd : ∀ u, (∀ v w, θ u v w = 0) → u = 0) : finrank ℝ B ≠ 4 := by
  intro h4
  have h3 : ∀ u w, θ u w u = 0 := fun u w => by rw [alt_s23 θ h2, h1, neg_zero]
  let e := Module.finBasisOfFinrankEq ℝ B h4
  have key : (θ (e 1) (e 2) (e 3)) • e 0 - (θ (e 0) (e 2) (e 3)) • e 1 + (θ (e 0) (e 1) (e 3)) • e 2 - (θ (e 0) (e 1) (e 2)) • e 3 = 0 := by
    apply nd
    have : θ ((θ (e 1) (e 2) (e 3)) • e 0 - (θ (e 0) (e 2) (e 3)) • e 1 + (θ (e 0) (e 1) (e 3)) • e 2 - (θ (e 0) (e 1) (e 2)) • e 3) = 0 := by
      refine e.ext fun i => e.ext fun j => ?_
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      have a1 := alt_s12 θ h1
      have a2 := alt_s23 θ h2
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3, Fin.isValue] <;>
      (try simp only [a1 (e 1) (e 0), a1 (e 2) (e 0), a1 (e 3) (e 0), a1 (e 2) (e 1), a1 (e 3) (e 1), a1 (e 3) (e 2),
        a2 _ (e 1) (e 0), a2 _ (e 2) (e 0), a2 _ (e 3) (e 0), a2 _ (e 2) (e 1), a2 _ (e 3) (e 1), a2 _ (e 3) (e 2)]) <;> ring
    intro v w; rw [this]; rfl
  have li := Fintype.linearIndependent_iff.1 e.linearIndependent
    ![θ (e 1) (e 2) (e 3), -θ (e 0) (e 2) (e 3), θ (e 0) (e 1) (e 3), -θ (e 0) (e 1) (e 2)]
    (by rw [← key]; simp [Fin.sum_univ_four, sub_eq_add_neg])
  have c0 : θ (e 1) (e 2) (e 3) = 0 := by simpa using li 0
  have c1 : θ (e 0) (e 2) (e 3) = 0 := by simpa using li 1
  have c2 : θ (e 0) (e 1) (e 3) = 0 := by simpa using li 2
  have c3 : θ (e 0) (e 1) (e 2) = 0 := by simpa using li 3
  have : e 0 = 0 := by
    apply nd
    have : θ (e 0) = 0 := by
      refine e.ext fun i => e.ext fun j => ?_
      have a1 := alt_s12 θ h1
      have a2 := alt_s23 θ h2
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h1, h2, h3, Fin.isValue, LinearMap.zero_apply, c0, c1, c2, c3] <;>
      simp only [a2 _ (e 2) (e 1), a2 _ (e 3) (e 1), a2 _ (e 3) (e 2), c0, c1, c2, c3, neg_zero]
    intro v w; rw [this]; rfl
  exact e.ne_zero 0 this

/-- a self adjoint endomorphism with a kernel vanishes -/
theorem tri_ker [FiniteDimensional ℝ B] (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h1 : ∀ u w, θ u u w = 0) (h2 : ∀ u w, θ u w w = 0)
    (nd : ∀ u, (∀ v w, θ u v w = 0) → u = 0) (hB : finrank ℝ B ≤ 5) (h : B →ₗ[ℝ] B)
    (sa : ∀ u v w, θ (h u) v w = θ u (h v) w) (z : B) (hz : z ≠ 0) (hz' : h z = 0) : h = 0 := by
  have h3 : ∀ u w, θ u w u = 0 := fun u w => by rw [alt_s23 θ h2, h1, neg_zero]
  have sap : ∀ (n : ℕ) u v w, θ ((h ^ n) u) v w = θ u ((h ^ n) v) w := by
    intro n
    induction n with
    | zero => intro u v w; simp
    | succ n ih => intro u v w; rw [pow_succ, Module.End.mul_apply, ih, sa, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 h.eventually_isCompl_ker_pow_range_pow
  have hc := hm (m + 1) (by omega)
  set P := LinearMap.ker (h ^ (m + 1)) with hP
  set R := LinearMap.range (h ^ (m + 1)) with hR
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  have PR : ∀ u ∈ P, ∀ v ∈ R, ∀ w, θ u v w = 0 := by
    rintro u hu _ ⟨v, rfl⟩ w
    rw [← sap, LinearMap.mem_ker.1 hu]; simp
  have dec : ∀ x, ∃ p ∈ P, ∃ r ∈ R, x = p + r := by
    intro x
    have : x ∈ P ⊔ R := by rw [hc.sup_eq_top]; trivial
    obtain ⟨p, hp, r, hr, e⟩ := Submodule.mem_sup.1 this
    exact ⟨p, hp, r, hr, e.symm⟩
  have zP : z ∈ P := by rw [hP, LinearMap.mem_ker, pow_succ, Module.End.mul_apply, hz', map_zero]
  have hP3 : 3 ≤ finrank ℝ P := by
    by_contra hlt
    apply hz; apply nd; intro v w
    obtain ⟨p, hp, r, hr, rfl⟩ := dec v
    obtain ⟨p', hp', r', hr', rfl⟩ := dec w
    simp only [map_add, LinearMap.add_apply, PR z zP r hr]
    rw [alt_s23 θ h2 z p r', PR z zP r' hr', tri_small θ h1 h2 P (by omega) z p p' zP hp hp']; simp
  have hR0 : R = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply nd; intro v w
    have PR' : ∀ p ∈ P, ∀ w, θ x p w = 0 := fun p hp w => by rw [alt_s12 θ h1, PR p hp x hx, neg_zero]
    obtain ⟨p, hp, r, hr, rfl⟩ := dec v
    obtain ⟨p', hp', r', hr', rfl⟩ := dec w
    simp only [map_add, LinearMap.add_apply, PR' p hp]
    rw [alt_s23 θ h2 x r p', PR' p' hp', tri_small θ h1 h2 R (by omega) x r r' hx hr hr']; simp
  have nil : h ^ (m + 1) = 0 := LinearMap.range_eq_bot.1 hR0
  by_contra hne
  obtain ⟨k, hk1, hk2⟩ : ∃ k, h ^ k ≠ 0 ∧ h ^ (2 * k) = 0 := by
    have ex : ∃ n, h ^ n = 0 := ⟨_, nil⟩
    classical
    let n := Nat.find ex
    have hn : h ^ n = 0 := Nat.find_spec ex
    have n2 : 2 ≤ n := by
      by_contra hh
      have : n = 0 ∨ n = 1 := by omega
      rcases this with h0 | h0
      · rw [h0, pow_zero] at hn
        apply hne; ext x; have := LinearMap.congr_fun hn (h x); simpa using this
      · rw [h0, pow_one] at hn; exact hne hn
    refine ⟨n - 1, Nat.find_min ex (by omega), ?_⟩
    have : 2 * (n - 1) = n + (n - 2) := by omega
    rw [this, pow_add, hn, zero_mul]
  set h' := h ^ k with hh'
  have sq : ∀ x, h' (h' x) = 0 := by
    intro x; rw [← Module.End.mul_apply, hh', ← pow_add, ← two_mul, hk2]; rfl
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker h')
  have d1 := Submodule.finrank_add_eq_of_isCompl hC
  have d2 := h'.finrank_range_add_finrank_ker
  have d3 : finrank ℝ (LinearMap.range h') ≤ finrank ℝ (LinearMap.ker h') := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩; exact sq x
  let τ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ := θ ∘ₗ h'
  have t0 : ∀ u v w, τ u v w = θ (h' u) v w := fun u v w => rfl
  have t2 : ∀ u w, τ u w w = 0 := fun u w => h2 _ _
  have t1 : ∀ u w, τ u u w = 0 := by
    intro u w
    have a := sap k u u w
    have b := alt_s12 θ h1 (h' u) u w
    rw [t0]; rw [← hh'] at a; linarith
  have tk : ∀ u ∈ LinearMap.ker h', ∀ v w, τ u v w = 0 := by
    intro u hu v w; rw [t0, LinearMap.mem_ker.1 hu]; simp
  apply hk1
  ext x
  apply nd
  intro v w
  rw [← t0]
  have dec : ∀ x, ∃ p ∈ LinearMap.ker h', ∃ r ∈ C, x = p + r := by
    intro x
    have : x ∈ LinearMap.ker h' ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨p, hp, r, hr, e⟩ := Submodule.mem_sup.1 this
    exact ⟨p, hp, r, hr, e.symm⟩
  obtain ⟨p, hp, r, hr, rfl⟩ := dec x
  obtain ⟨p', hp', r', hr', rfl⟩ := dec v
  obtain ⟨p'', hp'', r'', hr'', rfl⟩ := dec w
  have tk2 : ∀ u, ∀ v ∈ LinearMap.ker h', ∀ w, τ u v w = 0 := fun u v hv w => by rw [alt_s12 τ t1, tk v hv, neg_zero]
  have tk3 : ∀ u v, ∀ w ∈ LinearMap.ker h', τ u v w = 0 := fun u v w hw => by rw [alt_s23 τ t2, tk2 u w hw, neg_zero]
  rw [map_add τ, LinearMap.add_apply, LinearMap.add_apply, tk p hp, map_add (τ r), LinearMap.add_apply, tk2 r p' hp', map_add (τ r r'),
    tk3 r r' p'' hp'', tri_small τ t1 t2 C (by omega) r r' r'' hr hr' hr'']
  simp

theorem tri_scalar [FiniteDimensional ℝ B] (θ : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ) (h1 : ∀ u w, θ u u w = 0) (h2 : ∀ u w, θ u w w = 0)
    (nd : ∀ u, (∀ v w, θ u v w = 0) → u = 0) (hB : finrank ℝ B ≤ 5) (hB' : Odd (finrank ℝ B)) (g : B →ₗ[ℝ] B)
    (sa : ∀ u v w, θ (g u) v w = θ u (g v) w) : ∃ c : ℝ, ∀ u, g u = c • u := by
  obtain ⟨c, z, hz, hc⟩ := eig hB' g
  refine ⟨c, fun u => ?_⟩
  have := tri_ker θ h1 h2 nd hB (g - c • LinearMap.id) (by
    intro u v w; simp [sa]) z hz (by simp [hc])
  have := LinearMap.congr_fun this u
  simpa [sub_eq_zero] using this
end tri

section pert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem li_near {ι : Type*} [Finite ι] (a b : ι → F) (h : LinearIndependent ℝ a) :
    ∃ t : ℝ, t ≠ 0 ∧ LinearIndependent ℝ (fun i => a i + t • b i) := by
  have ho := isOpen_setOf_linearIndependent (𝕜 := ℝ) (E := F) (ι := ι)
  have hc : Continuous fun t : ℝ => (fun i => a i + t • b i) := by fun_prop
  have h1 := (ho.preimage hc).mem_nhds (x := (0 : ℝ)) (by simpa using h)
  obtain ⟨t, ht, ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) h1).and self_mem_nhdsWithin).exists
  exact ⟨t, ht', ht⟩

/-- at a point of maximal rank the first variation maps the kernel to the range -/
theorem pert (f g : E →ₗ[ℝ] F) (h : ∀ t : ℝ, finrank ℝ (LinearMap.range (f + t • g)) ≤ finrank ℝ (LinearMap.range f))
    (x : E) (hx : f x = 0) : g x ∈ LinearMap.range f := by
  by_contra hn
  let b := Module.finBasis ℝ (LinearMap.range f)
  have hb : ∀ i, ∃ u, f u = b i := fun i => (b i).2
  choose u hu using hb
  have li : LinearIndependent ℝ (fun o : Option (Fin (finrank ℝ (LinearMap.range f))) => o.elim (g x) (fun i => f (u i))) := by
    rw [linearIndependent_option]
    constructor
    · have : (fun i => f (u i)) = (LinearMap.range f).subtype ∘ b := by ext i; simp [hu]
      simp only [Function.comp_def, Option.elim]
      rw [this]
      exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
    · simp only [Function.comp_def, Option.elim]
      intro hm
      apply hn
      refine Submodule.span_le.2 ?_ hm
      rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  obtain ⟨t, ht, hl⟩ := li_near _ (fun o => o.elim 0 (fun i => g (u i))) li
  have hmem : ∀ o : Option (Fin (finrank ℝ (LinearMap.range f))),
      (o.elim (g x) (fun i => f (u i)) + t • o.elim 0 (fun i => g (u i)) : F) ∈ LinearMap.range (f + t • g) := by
    intro o
    cases o with
    | none => exact ⟨t⁻¹ • x, by simp [hx, ht]⟩
    | some i => exact ⟨u i, by simp⟩
  have hl' : LinearIndependent ℝ (fun o => (⟨_, hmem o⟩ : LinearMap.range (f + t • g))) :=
    LinearIndependent.of_comp (LinearMap.range (f + t • g)).subtype hl
  have := hl'.fintype_card_le_finrank
  have := h t
  simp at *
  omega

theorem pert_range (f g : E →ₗ[ℝ] F) (h : LinearMap.range g ≤ LinearMap.range f) :
    ∃ t : ℝ, t ≠ 0 ∧ LinearMap.range (f + t • g) = LinearMap.range f := by
  let b := Module.finBasis ℝ (LinearMap.range f)
  have hb : ∀ i, ∃ u, f u = b i := fun i => (b i).2
  choose u hu using hb
  have li : LinearIndependent ℝ (fun i => f (u i)) := by
    have : (fun i => f (u i)) = (LinearMap.range f).subtype ∘ b := by ext i; simp [hu]
    rw [this]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  obtain ⟨t, ht, hl⟩ := li_near _ (fun i => g (u i)) li
  refine ⟨t, ht, ?_⟩
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x, rfl⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem _ ⟨x, rfl⟩ (Submodule.smul_mem _ _ (h ⟨x, rfl⟩))
  · have hl' : LinearIndependent ℝ (fun i => (⟨f (u i) + t • g (u i), ⟨u i, by simp⟩⟩ : LinearMap.range (f + t • g))) :=
      LinearIndependent.of_comp (LinearMap.range (f + t • g)).subtype hl
    have := hl'.fintype_card_le_finrank
    simpa using this
end pert

section cl
variable {Y N : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

theorem skew_ker {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hV : Odd (finrank ℝ V))
    (A : V →ₗ[ℝ] V) (h : ∀ v, ⟪A v, v⟫ = 0) : ∃ v, v ≠ 0 ∧ A v = 0 := by
  obtain ⟨c, v, hv, hc⟩ := eig hV A
  refine ⟨v, hv, ?_⟩
  have := h v
  rw [hc, inner_smul_left] at this
  have hc0 : c = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · simpa using h
    · exact absurd (inner_self_eq_zero.1 h) hv
  rw [hc, hc0, zero_smul]

/-- two anticommuting isometries between spaces of the same odd dimension do not exist -/
theorem odd_pair (T : Y →ₗ[ℝ] N →ₗ[ℝ] N) (V V' : Submodule ℝ N) (hd : finrank ℝ V = finrank ℝ V') (ho : Odd (finrank ℝ V))
    (Q : Submodule ℝ Y) (hQ : 2 ≤ finrank ℝ Q) (hm : ∀ q ∈ Q, ∀ n ∈ V, T q n ∈ V')
    (hn : ∀ q ∈ Q, ∀ n ∈ V, ⟪T q n, T q n⟫ = ⟪q, q⟫ * ⟪n, n⟫) : False := by
  let e := stdOrthonormalBasis ℝ Q
  let q1 := e ⟨0, by omega⟩
  let q2 := e ⟨1, by omega⟩
  have o1 : ⟪(q1 : Y), (q1 : Y)⟫ = 1 := by
    have := e.orthonormal.1 ⟨0, by omega⟩
    rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq, this]; norm_num
  have o2 : ⟪(q2 : Y), (q2 : Y)⟫ = 1 := by
    have := e.orthonormal.1 ⟨1, by omega⟩
    rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq, this]; norm_num
  have o12 : ⟪(q1 : Y), (q2 : Y)⟫ = 0 := by
    have := e.orthonormal.2 (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
    rw [← Submodule.coe_inner]; exact this
  have cr : ∀ n ∈ V, ⟪T q1 n, T q2 n⟫ = 0 := by
    intro n hnV
    have a := hn _ (Q.add_mem q1.2 q2.2) n hnV
    have b := hn _ q1.2 n hnV
    have c := hn _ q2.2 n hnV
    have s := real_inner_comm (T q1 n) (T q2 n)
    have s' := real_inner_comm (q1 : Y) (q2 : Y)
    rw [o12] at s'
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, o1, o2, o12, s'] at a b c
    linarith
  let φ : V →ₗ[ℝ] V' := (T q1).restrict (hm _ q1.2)
  let ψ : V →ₗ[ℝ] V' := (T q2).restrict (hm _ q2.2)
  have iφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have : T q1 v = 0 := congrArg Subtype.val hv
    have h := hn _ q1.2 v v.2
    rw [this, o1, one_mul, inner_zero_left] at h
    exact Subtype.ext (inner_self_eq_zero.1 h.symm)
  have iψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have : T q2 v = 0 := congrArg Subtype.val hv
    have h := hn _ q2.2 v v.2
    rw [this, o2, one_mul, inner_zero_left] at h
    exact Subtype.ext (inner_self_eq_zero.1 h.symm)
  have sφ : Function.Surjective φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 iφ
  obtain ⟨v, hv, hv'⟩ := skew_ker ho (LinearMap.adjoint φ ∘ₗ ψ) (by
    intro v
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_comm]
    exact cr v v.2)
  apply hv
  apply iψ
  rw [map_zero]
  obtain ⟨x, hx⟩ := sφ (ψ v)
  have : ⟪ψ v, ψ v⟫ = 0 := by
    nth_rw 2 [← hx]
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hv', inner_zero_left]
  exact inner_self_eq_zero.1 this

/-- ten anticommuting symmetric involutions on a space of dimension ten do not exist -/
theorem no_ten (T : Y →ₗ[ℝ] N →ₗ[ℝ] N) (hs : ∀ y n m, ⟪T y n, m⟫ = ⟪n, T y m⟫) (hY : finrank ℝ Y = 10) (hN : finrank ℝ N = 10)
    (hn : ∀ y n, ⟪T y n, T y n⟫ = ⟪y, y⟫ * ⟪n, n⟫) : False := by
  have p1 : ∀ y z n, ⟪T y n, T z n⟫ = ⟪y, z⟫ * ⟪n, n⟫ := by
    intro y z n
    have a := hn (y + z) n
    have b := hn y n
    have c := hn z n
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at a
    rw [real_inner_comm (T y n) (T z n), real_inner_comm y z] at a
    linarith
  have p2 : ∀ y z n m, ⟪T y n, T z m⟫ + ⟪T y m, T z n⟫ = 2 * (⟪y, z⟫ * ⟪n, m⟫) := by
    intro y z n m
    have a := p1 y z (n + m)
    simp only [map_add, inner_add_left, inner_add_right, p1, real_inner_comm n m] at a
    linarith
  have ac : ∀ y z n, T y (T z n) + T z (T y n) = (2 * ⟪y, z⟫) • n := by
    intro y z n
    apply ext_inner_right ℝ
    intro m
    rw [inner_add_left, hs y (T z n) m, hs z (T y n) m, inner_smul_left]
    have := p2 y z n m
    simp only [conj_trivial]
    linarith [real_inner_comm (T z n) (T y m)]
  have sq : ∀ y n, T y (T y n) = ⟪y, y⟫ • n := by
    intro y n
    have := ac y y n
    rw [← two_smul ℝ, mul_smul] at this
    exact smul_right_injective _ (two_ne_zero) this
  haveI : Nontrivial N := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨n, hn0⟩ := exists_ne (0 : N)
  have nn : ⟪n, n⟫ ≠ 0 := fun h => hn0 (inner_self_eq_zero.1 h)
  have inj : Function.Injective (T.flip n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h := hn y n
    rw [show T y n = 0 from hy, inner_zero_left] at h
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_right nn)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hY.trans hN.symm)).1 inj
  obtain ⟨y, hy⟩ := sur n
  replace hy : T y n = n := hy
  have yy : ⟪y, y⟫ = 1 := by
    have h := hn y n
    rw [hy] at h
    have : (⟪y, y⟫ - 1) * ⟪n, n⟫ = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right nn
    linarith
  -- two unit vectors orthogonal to y
  have hK : 2 ≤ finrank ℝ ((ℝ ∙ y)ᗮ : Submodule ℝ Y) := by
    have a := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y)
    have b := finrank_span_le_card (R := ℝ) ({y} : Set Y)
    simp at b
    omega
  let e := stdOrthonormalBasis ℝ ((ℝ ∙ y)ᗮ : Submodule ℝ Y)
  let q1 := e ⟨0, by omega⟩
  let q2 := e ⟨1, by omega⟩
  have o1 : ⟪(q1 : Y), (q1 : Y)⟫ = 1 := by
    have := e.orthonormal.1 ⟨0, by omega⟩
    rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq, this]; norm_num
  have o2 : ⟪(q2 : Y), (q2 : Y)⟫ = 1 := by
    have := e.orthonormal.1 ⟨1, by omega⟩
    rw [← Submodule.coe_inner, real_inner_self_eq_norm_sq, this]; norm_num
  have o12 : ⟪(q1 : Y), (q2 : Y)⟫ = 0 := by
    have := e.orthonormal.2 (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp)
    rw [← Submodule.coe_inner]; exact this
  have yq : ∀ q : ((ℝ ∙ y)ᗮ : Submodule ℝ Y), ⟪y, (q : Y)⟫ = 0 := fun q =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 q.2
  have neg : ∀ z, ⟪y, z⟫ = 0 → ∀ m, T y (T z m) = - T z (T y m) := by
    intro z hz m
    have := ac y z m
    rw [hz, mul_zero, zero_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  set p := T q2 (T q1 n) with hp
  have Tp : T y p = p := by rw [hp, neg _ (yq q2), neg _ (yq q1), hy]; simp
  obtain ⟨x, hx⟩ := sur p
  replace hx : T x n = p := hx
  let x' := x - ⟪y, x⟫ • y
  have hx' : ⟪y, x'⟫ = 0 := by simp only [x', inner_sub_right, inner_smul_right, yy]; ring
  have e1 : T x' n = p - ⟪y, x⟫ • n := by simp only [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hx, hy]
  have e2 : T y (T x' n) = T x' n := by rw [e1, map_sub, Tp, map_smul, hy]
  have e3 : T y (T x' n) = - T x' n := by rw [neg _ hx', hy]
  have e4 : T x' n = 0 := by
    have : (2 : ℝ) • T x' n = 0 := by rw [two_smul]; nth_rw 1 [← e2]; rw [e3]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have e5 : p = ⟪y, x⟫ • n := by rw [e4] at e1; exact (sub_eq_zero.1 e1.symm)
  have e6 : T q1 n = ⟪y, x⟫ • T q2 n := by
    have := sq q2 (T q1 n)
    rw [← hp, e5, map_smul, o2, one_smul] at this
    exact this.symm
  have e7 := p1 q1 q1 n
  nth_rw 2 [e6] at e7
  rw [inner_smul_right, p1, o12, o1] at e7
  apply nn; linarith
end cl

section absm
variable {Y N : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

theorem two_span {I J : Submodule ℝ N} (hI : finrank ℝ I = 2) {p x : N} (hp : p ∈ I) (hx : x ∈ I) (hp0 : p ≠ 0)
    (hn : x ∉ (ℝ ∙ p)) (hpJ : p ∈ J) (hxJ : x ∈ J) : I ≤ J := by
  have li : LinearIndependent ℝ ![(⟨p, hp⟩ : I), ⟨x, hx⟩] := by
    rw [LinearIndependent.pair_iff' (by simpa [Subtype.ext_iff] using hp0)]
    intro a ha
    apply hn
    rw [Submodule.mem_span_singleton]
    exact ⟨a, by simpa using congrArg Subtype.val ha⟩
  have sp := li.span_eq_top_of_card_eq_finrank (by simp [hI])
  intro z hz
  have hm : (⟨z, hz⟩ : I) ∈ Submodule.span ℝ (Set.range ![(⟨p, hp⟩ : I), ⟨x, hx⟩]) := by rw [sp]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hm
  obtain ⟨a, b, hab⟩ := hm
  have : a • p + b • x = z := by simpa using congrArg Subtype.val hab
  rw [← this]
  exact J.add_mem (J.smul_mem _ hpJ) (J.smul_mem _ hxJ)

theorem abs_main (S D : Y →ₗ[ℝ] Y →ₗ[ℝ] N) (T : Y →ₗ[ℝ] N →ₗ[ℝ] N) (hY : finrank ℝ Y = 10) (hN : finrank ℝ N = 10)
    (sS : ∀ y, S y y = 0) (sD : ∀ y, D y y = 0)
    (b1 : ∀ y u, ⟪S y u, S y u⟫ = ⟪D y u, D y u⟫) (b2 : ∀ y u v, ⟪S y u, D y v⟫ = 0)
    (hT : ∀ y n m, ⟪T y n, m⟫ = ⟪n, T y m⟫)
    (ha : ∀ y n, (∀ u, ⟪S y u, n⟫ = 0) → (∀ u, ⟪D y u, n⟫ = 0) → ⟪T y n, T y n⟫ = ⟪y, y⟫ * ⟪n, n⟫)
    (F1 : ∀ y n, (∀ u, ⟪D y u, n⟫ = 0) → ∀ u, ⟪S y u, T y n⟫ = 0)
    (F2 : ∀ y n, (∀ u, ⟪S y u, n⟫ = 0) → ∀ u, ⟪D y u, T y n⟫ = 0) :
    ∃ U : Submodule ℝ N, finrank ℝ U = 5 ∧ (∀ y z, ∀ u ∈ U, ⟪D y z, u⟫ = 0) ∧ ∀ y, ∀ u ∈ U, ∀ u' ∈ U, ⟪T y u, u'⟫ = 0 := by
  have sS' : ∀ u v, S u v = - S v u := by
    intro u v
    have := sS (u + v)
    simp only [map_add, LinearMap.add_apply, sS, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have sD' : ∀ u v, D u v = - D v u := by
    intro u v
    have := sD (u + v)
    simp only [map_add, LinearMap.add_apply, sD, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have e12 : ∀ a b c d, ⟪S a b, D c d⟫ = - ⟪S b a, D c d⟫ := fun a b c d => by rw [sS' a b, inner_neg_left]
  have e34 : ∀ a b c d, ⟪S a b, D c d⟫ = - ⟪S a b, D d c⟫ := fun a b c d => by rw [sD' c d, inner_neg_right]
  have e13 : ∀ a b c d, ⟪S a b, D c d⟫ = - ⟪S c b, D a d⟫ := by
    intro a b c d
    have := b2 (a + c) b d
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, b2] at this
    linarith
  have e23 : ∀ a b c d, ⟪S a b, D c d⟫ = - ⟪S a c, D b d⟫ := by
    intro a b c d
    rw [e12 a b, e13 b a, e12 c a, neg_neg]
  have epair : ∀ a b c d, ⟪S a b, D c d⟫ = ⟪S c d, D a b⟫ := by
    intro a b c d
    rw [e13 a b c d, e23 c b a d, e34 c a b d, e23 c a d b]; ring
  have k0 : ∀ y u, S y u = 0 ↔ D y u = 0 := by
    intro y u
    rw [← inner_self_eq_zero (𝕜 := ℝ), b1, inner_self_eq_zero]
  have kk : ∀ y, LinearMap.ker (S y) = LinearMap.ker (D y) := by
    intro y; ext u; simp only [LinearMap.mem_ker]; exact k0 y u
  have rD : ∀ y, finrank ℝ (LinearMap.range (D y)) = finrank ℝ (LinearMap.range (S y)) := by
    intro y
    have a := (S y).finrank_range_add_finrank_ker
    have b := (D y).finrank_range_add_finrank_ker
    rw [kk y] at a; omega
  obtain ⟨y, hmax⟩ : ∃ y, ∀ y', finrank ℝ (LinearMap.range (S y')) ≤ finrank ℝ (LinearMap.range (S y)) := by
    have hb : BddAbove (Set.range fun y => finrank ℝ (LinearMap.range (S y))) :=
      ⟨10, by rintro _ ⟨y, rfl⟩; exact (Submodule.finrank_le _).trans hN.le⟩
    obtain ⟨y, hy⟩ := Nat.sSup_mem (Set.range_nonempty fun y => finrank ℝ (LinearMap.range (S y))) hb
    refine ⟨y, fun y' => ?_⟩
    have := le_csSup hb ⟨y', rfl⟩
    rw [← hy] at this; exact this
  obtain ⟨K, hK⟩ : ∃ K, K = LinearMap.ker (S y) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = LinearMap.range (S y) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = LinearMap.range (D y) := ⟨_, rfl⟩
  have kS : ∀ z ∈ K, ∀ w, S z w ∈ U := by
    intro z hz w
    rw [sS', hU]
    refine Submodule.neg_mem _ (pert (S y) (S w) (fun t => ?_) z (by simpa [hK] using hz))
    rw [← map_smul, ← map_add]; exact hmax _
  have kD : ∀ z ∈ K, ∀ w, D z w ∈ W := by
    intro z hz w
    rw [sD', hW]
    refine Submodule.neg_mem _ (pert (D y) (D w) (fun t => ?_) z ((k0 _ _).1 (by simpa [hK] using hz)))
    rw [← map_smul, ← map_add, rD, rD]; exact hmax _
  have UW : ∀ u ∈ U, ∀ w ∈ W, ⟪u, w⟫ = 0 := by
    rw [hU, hW]; rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩; exact b2 y u w
  have rW : finrank ℝ W = finrank ℝ U := by rw [hU, hW, rD]
  have rK := (S y).finrank_range_add_finrank_ker
  rw [← hU, ← hK, hY] at rK
  have near : ∀ z, (∀ w, S z w ∈ U) → (∀ w, D z w ∈ W) → ∃ t : ℝ, t ≠ 0 ∧ LinearMap.range (S (y + t • z)) = U ∧
      LinearMap.range (D (y + t • z)) = W := by
    intro z h1 h2
    obtain ⟨t, ht, h⟩ := pert_range (S y) (S z) (by rintro _ ⟨w, rfl⟩; rw [← hU]; exact h1 w)
    rw [← map_smul, ← map_add, ← hU] at h
    refine ⟨t, ht, h, ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      exact W.add_mem (by rw [hW]; exact ⟨x, rfl⟩) (W.smul_mem _ (h2 x))
    · rw [rD, h, rW]
  have sw1 : ∀ z, (∀ w, S z w ∈ U) → (∀ w, D z w ∈ W) → ∀ n, (∀ w ∈ W, ⟪w, n⟫ = 0) → ∀ u ∈ U, ⟪u, T z n⟫ = 0 := by
    intro z h1 h2 n hn u hu
    obtain ⟨t, ht, a, b⟩ := near z h1 h2
    have c0 : ⟪u, T y n⟫ = 0 := by
      rw [hU] at hu; obtain ⟨x, rfl⟩ := hu
      exact F1 y n (fun v => hn _ (by rw [hW]; exact ⟨v, rfl⟩)) x
    have c1 : ⟪u, T (y + t • z) n⟫ = 0 := by
      rw [← a] at hu; obtain ⟨x, rfl⟩ := hu
      exact F1 _ n (fun v => hn _ (by rw [← b]; exact ⟨v, rfl⟩)) x
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right, c0, zero_add] at c1
    exact (mul_eq_zero.1 c1).resolve_left ht
  have sw2 : ∀ z, (∀ w, S z w ∈ U) → (∀ w, D z w ∈ W) → ∀ n, (∀ w ∈ U, ⟪w, n⟫ = 0) → ∀ u ∈ W, ⟪u, T z n⟫ = 0 := by
    intro z h1 h2 n hn u hu
    obtain ⟨t, ht, a, b⟩ := near z h1 h2
    have c0 : ⟪u, T y n⟫ = 0 := by
      rw [hW] at hu; obtain ⟨x, rfl⟩ := hu
      exact F2 y n (fun v => hn _ (by rw [hU]; exact ⟨v, rfl⟩)) x
    have c1 : ⟪u, T (y + t • z) n⟫ = 0 := by
      rw [← b] at hu; obtain ⟨x, rfl⟩ := hu
      exact F2 _ n (fun v => hn _ (by rw [← a]; exact ⟨v, rfl⟩)) x
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right, c0, zero_add] at c1
    exact (mul_eq_zero.1 c1).resolve_left ht
  -- the rank is five
  have disj : U ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro x ⟨h1, h2⟩
    exact inner_self_eq_zero.1 (UW x h1 x h2)
  have dsup := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [disj, finrank_bot, add_zero, rW] at dsup
  have dC := Submodule.finrank_add_finrank_orthogonal (U ⊔ W)
  rw [hN] at dC
  have r5 : finrank ℝ U = 5 := by
    by_contra h5
    have hCpos : 0 < finrank ℝ ((U ⊔ W)ᗮ : Submodule ℝ N) := by omega
    haveI := Module.nontrivial_of_finrank_pos hCpos
    obtain ⟨⟨n, hnC⟩, hn0⟩ := exists_ne (0 : ((U ⊔ W)ᗮ : Submodule ℝ N))
    have hn0' : n ≠ 0 := fun h => hn0 (Subtype.ext h)
    have nU : ∀ u ∈ U, ⟪u, n⟫ = 0 := fun u hu => (Submodule.mem_orthogonal _ _).1 hnC u (Submodule.mem_sup_left hu)
    have nW : ∀ u ∈ W, ⟪u, n⟫ = 0 := fun u hu => (Submodule.mem_orthogonal _ _).1 hnC u (Submodule.mem_sup_right hu)
    have mC : ∀ z : K, T z n ∈ ((U ⊔ W)ᗮ : Submodule ℝ N) := by
      intro z
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hu
      rw [inner_add_left, sw1 z (kS z z.2) (kD z z.2) n nW p hp, sw2 z (kS z z.2) (kD z z.2) n nU q hq, add_zero]
    let φ : K →ₗ[ℝ] ((U ⊔ W)ᗮ : Submodule ℝ N) := ((T.flip n).domRestrict K).codRestrict _ mC
    have iφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h0 : T z n = 0 := congrArg Subtype.val hz
      have := ha z n (fun u => nU _ (kS z z.2 u)) (fun u => nW _ (kD z z.2 u))
      rw [h0, inner_zero_left] at this
      have h1 := (mul_eq_zero.1 this.symm).resolve_right (fun h => hn0' (inner_self_eq_zero.1 h))
      exact Subtype.ext (inner_self_eq_zero.1 h1)
    have := LinearMap.finrank_le_finrank_of_injective iφ
    have r0 : finrank ℝ U = 0 := by omega
    have S0 : ∀ z u, S z u = 0 := by
      intro z u
      have h1 := hmax z
      rw [← hU, r0] at h1
      have h2 : LinearMap.range (S z) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
      have : S z u ∈ LinearMap.range (S z) := ⟨u, rfl⟩
      rw [h2] at this; exact this
    exact no_ten T hT hY hN fun z m => ha z m (fun u => by rw [S0, inner_zero_left]) (fun u => by rw [(k0 z u).1 (S0 z u), inner_zero_left])
  have rW5 : finrank ℝ W = 5 := by omega
  have rK5 : finrank ℝ K = 5 := by omega
  have inW : ∀ x, (∀ u ∈ U, ⟪u, x⟫ = 0) → x ∈ W := by
    have : W = Uᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro w hw; rw [Submodule.mem_orthogonal]; exact fun u hu => UW u hu w hw
      · have := Submodule.finrank_add_finrank_orthogonal U; omega
    intro x hx; rw [this, Submodule.mem_orthogonal]; exact hx
  have inU : ∀ x, (∀ u ∈ W, ⟪u, x⟫ = 0) → x ∈ U := by
    have : U = Wᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro w hw; rw [Submodule.mem_orthogonal]; exact fun u hu => by rw [real_inner_comm]; exact UW w hw u hu
      · have := Submodule.finrank_add_finrank_orthogonal W; omega
    intro x hx; rw [this, Submodule.mem_orthogonal]; exact hx
  have claim : ∀ u v w, ⟪S y u, D v w⟫ = 0 := by
    by_contra hθ0
    let θ : Y →ₗ[ℝ] Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ :=
      { toFun := fun u => D.compr₂ (innerₗ N (S y u))
        map_add' := by intro a b; ext v w; simp [inner_add_left]
        map_smul' := by intro a b; ext v w; simp [inner_smul_left] }
    have θa : ∀ u v w, θ u v w = ⟪S y u, D v w⟫ := fun u v w => rfl
    have t1 : ∀ u w, θ u u w = 0 := by
      intro u w; rw [θa]; have := e23 y u u w; linarith
    have t2 : ∀ u w, θ u w w = 0 := by intro u w; rw [θa, sD, inner_zero_right]
    obtain ⟨A, hA⟩ : ∃ A, A = LinearMap.ker θ := ⟨_, rfl⟩
    have mA : ∀ a, a ∈ A ↔ ∀ v w, ⟪S y a, D v w⟫ = 0 := by
      intro a; rw [hA, LinearMap.mem_ker]
      constructor
      · intro h v w; rw [← θa, h]; rfl
      · intro h; ext v w; rw [θa]; exact h v w
    have KA : K ≤ A := by
      intro z hz; rw [mA]; intro v w
      rw [hK, LinearMap.mem_ker] at hz; rw [hz, inner_zero_left]
    have yA : y ∈ A := by rw [mA]; intro v w; rw [sS, inner_zero_left]
    have aS : ∀ a ∈ A, ∀ w, S a w ∈ U := by
      intro a haA w
      apply inU; rw [hW]; rintro _ ⟨v, rfl⟩
      rw [real_inner_comm, e13, e23, (mA a).1 haA]; simp
    have aD : ∀ a ∈ A, ∀ w, D a w ∈ W := by
      intro a haA w
      apply inW; rw [hU]; rintro _ ⟨v, rfl⟩
      rw [e23, (mA a).1 haA]; simp
    obtain ⟨B, hAB⟩ := Submodule.exists_isCompl A
    have dAB := Submodule.finrank_add_eq_of_isCompl hAB
    have dec : ∀ x, ∃ a ∈ A, ∃ b ∈ B, x = a + b := by
      intro x
      have : x ∈ A ⊔ B := by rw [hAB.sup_eq_top]; trivial
      obtain ⟨p, hp, r, hr, e⟩ := Submodule.mem_sup.1 this
      exact ⟨p, hp, r, hr, e.symm⟩
    let θB : B →ₗ[ℝ] B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
      { toFun := fun u => (θ u).domRestrict₁₂ B B
        map_add' := by intro a b; ext v w; exact congrArg (fun f : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ => f v w) (map_add θ (a : Y) b)
        map_smul' := by intro c a; ext v w; exact congrArg (fun f : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ => f v w) (map_smul θ c (a : Y)) }
    have θBa : ∀ u v w : B, θB u v w = θ u v w := fun u v w => rfl
    have s1 : ∀ u w, θB u u w = 0 := fun u w => t1 _ _
    have s2 : ∀ u w, θB u w w = 0 := fun u w => t2 _ _
    have θA1 : ∀ a ∈ A, ∀ v w, θ a v w = 0 := fun a haA v w => (mA a).1 haA v w
    have θA2 : ∀ u, ∀ a ∈ A, ∀ w, θ u a w = 0 := fun u a haA w => by rw [alt_s12 θ t1, θA1 a haA, neg_zero]
    have θA3 : ∀ u v, ∀ a ∈ A, θ u v a = 0 := fun u v a haA => by rw [alt_s23 θ t2, θA2 u a haA, neg_zero]
    have nd : ∀ u, (∀ v w, θB u v w = 0) → u = 0 := by
      intro u h
      have : (u : Y) ∈ A := by
        rw [mA]; intro v w
        obtain ⟨a, haA, b, hb, rfl⟩ := dec v
        obtain ⟨a', ha', b', hb', rfl⟩ := dec w
        rw [← θa, map_add (θ (u : Y)), LinearMap.add_apply, θA2 _ a haA, zero_add, map_add, θA3 _ _ a' ha', zero_add]
        exact h ⟨b, hb⟩ ⟨b', hb'⟩
      have h0 : (u : Y) ∈ A ⊓ B := ⟨this, u.2⟩
      rw [hAB.inf_eq_bot] at h0
      exact Subtype.ext h0
    have nz : θB ≠ 0 := by
      intro h0
      apply hθ0
      intro u v w
      obtain ⟨a, haA, b, hb, rfl⟩ := dec u
      have hb0 : (⟨b, hb⟩ : B) = 0 := nd _ (by intro v w; rw [h0]; rfl)
      have hb1 : b = 0 := congrArg Subtype.val hb0
      rw [hb1, add_zero]; exact (mA a).1 haA v w
    have g3 := tri_ge θB s1 s2 nz
    have g4 := tri_four θB s1 s2 nd
    have dKA := Submodule.finrank_mono KA
    rw [hY] at dAB
    have oB : Odd (finrank ℝ B) := by
      have : finrank ℝ B = 3 ∨ finrank ℝ B = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    -- each a in A acts as a scalar
    have scal : ∀ a ∈ A, ∃ c : ℝ, ∀ u v w, ⟪S a u, D v w⟫ = c * ⟪S y u, D v w⟫ := by
      intro a haA
      obtain ⟨σ, hσ⟩ := (S y).rangeRestrict.exists_rightInverse_of_surjective (S y).range_rangeRestrict
      have hσ' : ∀ p : LinearMap.range (S y), S y (σ p) = p := by
        intro p; have := LinearMap.congr_fun hσ p; exact congrArg Subtype.val this
      obtain ⟨π, hπ⟩ : ∃ π : Y →ₗ[ℝ] B, ∀ x, x - π x ∈ A := by
        refine ⟨B.projectionOnto A hAB.symm, fun x => ?_⟩
        obtain ⟨a, haA, b, hb, rfl⟩ := dec x
        rw [map_add, (Submodule.projectionOnto_apply_eq_zero_iff hAB.symm).2 haA, zero_add,
          show (B.projectionOnto A hAB.symm) b = ⟨b, hb⟩ from Submodule.projectionOnto_apply_left hAB.symm ⟨b, hb⟩]
        simpa using haA
      let g : B →ₗ[ℝ] B := π ∘ₗ σ ∘ₗ ((S a).codRestrict (LinearMap.range (S y)) (fun w => by rw [← hU]; exact aS a haA w)) ∘ₗ B.subtype
      have hg : ∀ (u : B) v w, θ (g u) v w = ⟪S a u, D v w⟫ := by
        intro u v w
        set x := σ ((S a).codRestrict (LinearMap.range (S y)) (fun w => by rw [← hU]; exact aS a haA w) u) with hx
        have h1 : S y x = S a u := by rw [hx, hσ']; rfl
        have h2 := θA1 _ (hπ x) v w
        rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, θa x, h1] at h2
        have h3 : (g u : Y) = π x := rfl
        rw [h3]; linarith
      obtain ⟨c, hc⟩ := tri_scalar θB s1 s2 nd (by omega) oB g (by
        intro u v w
        rw [θBa, hg, θBa, alt_s12 θ t1, hg, e23])
      refine ⟨c, fun u v w => ?_⟩
      obtain ⟨a', ha', b, hb, rfl⟩ := dec u
      have h1 : ⟪S a a', D v w⟫ = 0 := by
        rw [e23, UW _ (aS a haA v) _ (aD a' ha' w), neg_zero]
      have h2 := hg ⟨b, hb⟩ v w
      rw [hc] at h2
      rw [map_add, map_add, inner_add_left, inner_add_left, h1, (mA a').1 ha' v w, zero_add, zero_add, ← h2]
      simp [θa]
    let R : Submodule ℝ Y :=
      { carrier := {r | r ∈ A ∧ ∀ u v w, ⟪S r u, D v w⟫ = 0}
        add_mem' := by
          rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
          exact ⟨A.add_mem h1 h3, fun u v w => by rw [map_add, LinearMap.add_apply, inner_add_left, h2, h4, add_zero]⟩
        zero_mem' := ⟨A.zero_mem, fun u v w => by simp⟩
        smul_mem' := by
          rintro c b ⟨h1, h2⟩
          exact ⟨A.smul_mem c h1, fun u v w => by rw [map_smul, LinearMap.smul_apply, inner_smul_left, h2, mul_zero]⟩ }
    have mR : ∀ r, r ∈ R ↔ (r ∈ A ∧ ∀ u v w, ⟪S r u, D v w⟫ = 0) := fun r => Iff.rfl
    have shift : ∀ a ∈ A, ∃ c : ℝ, a - c • y ∈ R := by
      intro a haA
      obtain ⟨c, hc⟩ := scal a haA
      refine ⟨c, A.sub_mem haA (A.smul_mem c yA), fun u v w => ?_⟩
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left, inner_smul_left, hc]; simp
    have RA : R ≤ A := fun r hr => hr.1
    have dR : finrank ℝ A ≤ finrank ℝ R + 1 := by
      have h1 : A ≤ R ⊔ (ℝ ∙ y) := by
        intro a haA
        obtain ⟨c, hc⟩ := shift a haA
        have := Submodule.add_mem_sup hc (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (R := ℝ) y))
        simpa using this
      have h2 := Submodule.finrank_mono h1
      have h3 := Submodule.finrank_add_le_finrank_add_finrank R (ℝ ∙ y)
      have h4 := finrank_span_le_card (R := ℝ) ({y} : Set Y)
      simp at h4
      omega
    have dQ : 4 ≤ finrank ℝ (R ⊓ K : Submodule ℝ Y) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq R K
      have h2 := Submodule.finrank_mono (sup_le RA KA)
      omega
    have mapdim : ∀ f : Y →ₗ[ℝ] N, LinearMap.ker f = K → finrank ℝ (A.map f) + 5 = finrank ℝ A := by
      intro f hf
      have h1 := (f.domRestrict A).finrank_range_add_finrank_ker
      have h2 : LinearMap.range (f.domRestrict A) = A.map f := by
        ext x; simp [LinearMap.mem_range, Submodule.mem_map]
      have h3 : LinearMap.ker (f.domRestrict A) = K.comap A.subtype := by
        ext x; rw [← hf]; simp
      have h4 := (Submodule.comapSubtypeEquivOfLe KA).finrank_eq
      rw [h2, h3, h4, rK5] at h1; exact h1
    obtain ⟨I, hI⟩ : ∃ I, I = A.map (S y) := ⟨_, rfl⟩
    obtain ⟨I', hI'⟩ : ∃ I', I' = A.map (D y) := ⟨_, rfl⟩
    have dI := mapdim (S y) hK.symm
    have dI' := mapdim (D y) (by rw [hK, kk])
    rw [← hI] at dI; rw [← hI'] at dI'
    have IU : I ≤ U := by rw [hI, hU]; rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
    have IW : I' ≤ W := by rw [hI', hW]; rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
    have RI : ∀ r ∈ R, ∀ w, S r w ∈ I := by
      intro r hr w
      have h1 := aS r hr.1 w
      rw [hU] at h1; obtain ⟨a, haa⟩ := h1
      rw [hI]; refine ⟨a, ?_, haa⟩
      show a ∈ A
      rw [mA]; intro v x; rw [haa]; exact hr.2 w v x
    have RI' : ∀ r ∈ R, ∀ w, D r w ∈ I' := by
      intro r hr w
      have h1 := aD r hr.1 w
      rw [hW] at h1; obtain ⟨a, haa⟩ := h1
      rw [hI']; refine ⟨a, ?_, haa⟩
      show a ∈ A
      rw [mA]; intro v x; rw [epair, haa, epair]; exact hr.2 w v x
    have Tq : ∀ q ∈ (R ⊓ K : Submodule ℝ Y), ∀ n ∈ U, T q n ∈ W := by
      intro q hq n hn
      exact inW _ (sw1 q (kS q hq.2) (kD q hq.2) n (fun w hw => by rw [real_inner_comm]; exact UW n hn w hw))
    have fin0 : ¬ ∀ q ∈ (R ⊓ K : Submodule ℝ Y), ∀ w, S q w = 0 := by
      intro h0
      refine odd_pair T U W (by omega) (by rw [r5]; decide) (R ⊓ K) (by omega) Tq (fun q hq n hn => ?_)
      exact ha q n (fun u => by rw [h0 q hq, inner_zero_left]) (fun u => by rw [(k0 q u).1 (h0 q hq u), inner_zero_left])
    have cases : finrank ℝ B = 3 ∨ finrank ℝ B = 5 := by omega
    rcases cases with hB3 | hB5
    · have dI2 : finrank ℝ I = 2 := by omega
      by_cases hα : ∃ r ∈ R, I ≤ LinearMap.range (S r)
      · obtain ⟨r, hr, hIr⟩ := hα
        have rI : LinearMap.range (S r) = I := le_antisymm (by rintro _ ⟨w, rfl⟩; exact RI r hr w) hIr
        have rI' : ∀ r' ∈ R, LinearMap.range (S r') = I → LinearMap.range (D r') = I' := by
          intro r' hr' h
          apply Submodule.eq_of_le_of_finrank_eq
          · rintro _ ⟨w, rfl⟩; exact RI' r' hr' w
          · rw [rD, h]; omega
        have dV := Submodule.finrank_add_inf_finrank_orthogonal IU
        have dV' := Submodule.finrank_add_inf_finrank_orthogonal IW
        refine odd_pair T (Iᗮ ⊓ U) (I'ᗮ ⊓ W) (by omega) (by rw [show finrank ℝ (Iᗮ ⊓ U : Submodule ℝ N) = 3 by omega]; decide)
          (R ⊓ K) (by omega) (fun q hq n hn => ⟨?_, Tq q hq n hn.2⟩) (fun q hq n hn => ?_)
        · have nI : ∀ p ∈ I, ⟪p, n⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hn.1
          have T1 : ∀ r' ∈ R, LinearMap.range (S r') = I → ∀ p ∈ I', ⟪p, T r' n⟫ = 0 := by
            intro r' hr' h p hp
            rw [← rI' r' hr' h] at hp; obtain ⟨x, rfl⟩ := hp
            exact F2 r' n (fun u => nI _ (RI r' hr' u)) x
          obtain ⟨t, ht, h⟩ := pert_range (S r) (S q) (by rintro _ ⟨w, rfl⟩; rw [rI]; exact RI q hq.1 w)
          rw [← map_smul, ← map_add, rI] at h
          show T q n ∈ (I'ᗮ : Submodule ℝ N)
          rw [Submodule.mem_orthogonal]
          intro p hp
          have c0 := T1 r hr rI p hp
          have c1 := T1 _ (R.add_mem hr (R.smul_mem t hq.1)) h p hp
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right, c0, zero_add] at c1
          exact (mul_eq_zero.1 c1).resolve_left ht
        · exact ha q n (fun u => (Submodule.mem_orthogonal _ _).1 hn.1 _ (RI q hq.1 u))
            (fun u => by rw [real_inner_comm]; exact UW n hn.2 _ (kD q hq.2 u))
      · push Not at hα
        apply fin0
        intro q hq w
        by_contra hp
        obtain ⟨p1, hp1, hp1n⟩ : ∃ p1 ∈ I, p1 ∉ (ℝ ∙ (S q w)) := by
          by_contra hh
          push Not at hh
          have h1 := Submodule.finrank_mono (show I ≤ (ℝ ∙ (S q w)) from hh)
          have h4 := finrank_span_le_card (R := ℝ) ({S q w} : Set N)
          simp at h4
          omega
        have p10 : p1 ≠ 0 := fun h => hp1n (by rw [h]; exact Submodule.zero_mem _)
        have hp1' := hp1
        rw [hI] at hp1'
        obtain ⟨a, haA, hap⟩ := hp1'
        obtain ⟨c, hc⟩ := shift a haA
        have r1y : S (a - c • y) y = - p1 := by
          rw [sS', map_sub, map_smul, sS, smul_zero, sub_zero, hap]
        have qy : S q y = 0 := by
          have h : q ∈ K := hq.2
          rw [hK, LinearMap.mem_ker] at h
          rw [sS', h, neg_zero]
        have key : ∀ r ∈ R, S r y = - p1 → S r w ∈ (ℝ ∙ p1) := by
          intro r hr h
          by_contra hn
          refine hα r hr (two_span dI2 hp1 (RI r hr w) p10 hn ?_ ⟨w, rfl⟩)
          have : S r (-y) = p1 := by rw [map_neg, h, neg_neg]
          exact ⟨-y, this⟩
        have k1 := key _ hc r1y
        have k2 := key _ (R.add_mem hc hq.1) (by rw [map_add, LinearMap.add_apply, r1y, qy, add_zero])
        rw [map_add, LinearMap.add_apply] at k2
        have k3 := (Submodule.add_mem_iff_right _ k1).1 k2
        obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 k3
        have s0 : s ≠ 0 := by rintro rfl; apply hp; rw [← hs, zero_smul]
        apply hp1n
        rw [← hs, Submodule.mem_span_singleton]
        exact ⟨s⁻¹, by rw [smul_smul, inv_mul_cancel₀ s0, one_smul]⟩
    · have : finrank ℝ I = 0 := by omega
      have I0 : I = ⊥ := Submodule.finrank_eq_zero.1 this
      apply fin0
      intro q hq w
      have := RI q hq.1 w
      rw [I0] at this; exact this
  have allD : ∀ v w, D v w ∈ W := by
    intro v w; apply inW; rw [hU]; rintro _ ⟨x, rfl⟩; exact claim x v w
  have allS : ∀ v w, S v w ∈ U := by
    intro v w; apply inU; rw [hW]; rintro _ ⟨x, rfl⟩; rw [real_inner_comm, epair]; exact claim x v w
  refine ⟨U, r5, fun a b u hu => ?_, fun z u hu u' hu' => ?_⟩
  · rw [real_inner_comm]; exact UW u hu _ (allD a b)
  · rw [real_inner_comm]
    exact sw1 z (allS z) (allD z) u (fun w hw => by rw [real_inner_comm]; exact UW u hu w hw) u' hu'
end absm

section midm
variable {Y E : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem quad_e (M : Y →ₗ[ℝ] E →ₗ[ℝ] E) (hM : ∀ y a c, ⟪M y a, c⟫ = ⟪a, M y c⟫)
    (M3 : ∀ y x, M y (M y (M y x)) = ⟪y, y⟫ • M y x)
    (e : E) (ee : ⟪e, e⟫ = 1) (hi : ∀ y z, ⟪M y e, M z e⟫ = ⟪y, z⟫) (y z : Y) :
    M y (M z e) + M z (M y e) = (2 * ⟪y, z⟫) • e := by
  have h1 : ∀ y, M y (M y e) = ⟪y, y⟫ • e := by
    intro y
    have a1 : ⟪M y (M y e), M y (M y e)⟫ = ⟪y, y⟫ * ⟪y, y⟫ := by
      rw [← hM, M3, inner_smul_left, hi]; simp
    have a2 : ⟪M y (M y e), e⟫ = ⟪y, y⟫ := by rw [hM, hi]
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, a1, a2, ee, real_inner_comm (M y (M y e)) e, conj_trivial]
    ring
  have := h1 (y + z)
  simp only [map_add, LinearMap.add_apply, h1, inner_add_left, inner_add_right, real_inner_comm y z] at this
  have h2 : M y (M z e) + M z (M y e) = (⟪y, y⟫ + ⟪y, z⟫ + (⟪y, z⟫ + ⟪z, z⟫)) • e - ⟪y, y⟫ • e - ⟪z, z⟫ • e := by
    rw [← this]; abel
  rw [h2]; module

theorem mid (hY : finrank ℝ Y = 10) (hE : finrank ℝ E = 21) (b : OrthonormalBasis (Fin 10) ℝ Y)
    (M : Y →ₗ[ℝ] E →ₗ[ℝ] E) (V : Y →ₗ[ℝ] Y →ₗ[ℝ] E) (hM : ∀ y a c, ⟪M y a, c⟫ = ⟪a, M y c⟫)
    (M3 : ∀ y x, M y (M y (M y x)) = ⟪y, y⟫ • M y x) (hV : ∀ a z, M z (V a z) = 0)
    (big : ∀ y x, ⟪M y x, x⟫ ^ 2 +
      ⟪∑ s, (⟪M (b s) x, x⟫ • V y (b s) + (2 * ⟪V y (b s), x⟫) • M (b s) x),
        ∑ s, (⟪M (b s) x, x⟫ • V y (b s) + (2 * ⟪V y (b s), x⟫) • M (b s) x)⟫ +
      3 * ⟪y, y⟫ * (∑ s, ⟪M (b s) x, x⟫ ^ 2) - 4 * (∑ s, ⟪M (b s) x, x⟫ * ⟪M (b s) x, M y (M y x)⟫) -
      4 * ⟪x, x⟫ * ⟪M y x, M y x⟫ + 4 * (∑ s, ⟪M (b s) x, M y x⟫ ^ 2) = 0)
    (e : E) (ee : ⟪e, e⟫ = 1) (he : ∀ y, ⟪M y e, e⟫ = 0) (hi : ∀ y z, ⟪M y e, M z e⟫ = ⟪y, z⟫) :
    ∃ X : Fin 6 → E, (∀ i j, ⟪X i, X j⟫ = if i = j then 1 else 0) ∧ (∀ y i j, ⟪M y (X i), X j⟫ = 0) ∧
      ∀ y i j, ⟪M y (X i), M y (X j)⟫ = if i = j then ⟪y, y⟫ else 0 := by
  have he' : ∀ y, ⟪e, M y e⟫ = 0 := fun y => by rw [real_inner_comm, he]
  have qe := quad_e M hM M3 e ee hi
  have qq : ∀ y, M y (M y e) = ⟪y, y⟫ • e := by
    intro y
    have := qe y y
    rw [← two_smul ℝ, mul_smul] at this
    exact smul_right_injective _ two_ne_zero this
  have sumM : ∀ y x, ∑ s, ⟪b s, y⟫ • M (b s) x = M y x := by
    intro y x
    conv_rhs => rw [← b.sum_repr' y]
    simp [map_sum]
  have pars : ∀ y z, ∑ s, ⟪b s, y⟫ * ⟪b s, z⟫ = ⟪y, z⟫ := by
    intro y z
    rw [← b.sum_inner_mul_inner y z]
    exact Finset.sum_congr rfl fun s _ => by rw [real_inner_comm]
  have Ve : ∀ a z, ⟪V a z, e⟫ = 0 := by
    intro a z
    by_cases hz : z = 0
    · simp [hz]
    have h1 : ⟪V a z, M z (M z e)⟫ = 0 := by rw [← hM, hV, inner_zero_left]
    rw [qq, inner_smul_right] at h1
    exact (mul_eq_zero.1 h1).resolve_left (fun h => hz (inner_self_eq_zero.1 h))
  have hV2 : ∀ a z w, M z (V a w) + M w (V a z) = 0 := by
    intro a z w
    have := hV a (z + w)
    simpa only [map_add, LinearMap.add_apply, hV, zero_add, add_zero, add_comm] using this
  have ff3 : ∀ y z w, ⟪M y (M z e), M w e⟫ = 0 := by
    have s1 : ∀ y z w, ⟪M y (M z e), M w e⟫ = ⟪M y (M w e), M z e⟫ := by
      intro y z w; rw [hM, real_inner_comm]
    have s2 : ∀ y z w, ⟪M y (M z e), M w e⟫ = - ⟪M z (M y e), M w e⟫ := by
      intro y z w
      have : ⟪M y (M z e) + M z (M y e), M w e⟫ = 0 := by rw [qe, inner_smul_left, he', mul_zero]
      rw [inner_add_left] at this; linarith
    intro y z w
    have a1 := s1 y z w
    have a2 := s2 y w z
    have a3 := s1 w y z
    have a4 := s2 w z y
    have a5 := s1 z w y
    have a6 := s2 z y w
    linarith
  -- common expansions for x = r e + h, h orthogonal to e
  have c1 : ∀ y h, ⟪e, h⟫ = 0 → ⟪M y e, M y h⟫ = 0 := by
    intro y h hh; rw [← hM, qq, inner_smul_left, hh, mul_zero]
  have c2 : ∀ y u h, ⟪e, h⟫ = 0 → ⟪M u e, M y h⟫ + ⟪M u h, M y e⟫ = 0 := by
    intro y u h hh
    have : ⟪M y (M u e) + M u (M y e), h⟫ = 0 := by rw [qe, inner_smul_left, hh, mul_zero]
    rw [inner_add_left, hM, hM u] at this
    rw [hM u h, real_inner_comm (M u (M y e)) h] at *
    rw [real_inner_comm, ← hM u, real_inner_comm] at *
    linarith
  have x1 : ∀ (r : ℝ) h, ⟪e, h⟫ = 0 → ⟪r • e + h, r • e + h⟫ = r ^ 2 + ⟪h, h⟫ := by
    intro r h hh
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hh, real_inner_comm e h, ee, conj_trivial]
    ring
  have x2 : ∀ (r : ℝ) y h, ⟪e, h⟫ = 0 → ⟪M y (r • e + h), M y (r • e + h)⟫ = r ^ 2 * ⟪y, y⟫ + ⟪M y h, M y h⟫ := by
    intro r y h hh
    have := c1 y h hh
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, this,
      real_inner_comm (M y e) (M y h), hi, conj_trivial]
    ring
  have x3 : ∀ (r : ℝ) y h, ⟪e, h⟫ = 0 → ∑ s, ⟪M (b s) (r • e + h), M y (r • e + h)⟫ ^ 2 =
      r ^ 4 * ⟪y, y⟫ + 2 * r ^ 2 * ⟪M y h, M y h⟫ + ∑ s, ⟪M (b s) h, M y h⟫ ^ 2 := by
    intro r y h hh
    have a : ∀ s, ⟪M (b s) (r • e + h), M y (r • e + h)⟫ = r ^ 2 * ⟪b s, y⟫ + ⟪M (b s) h, M y h⟫ := by
      intro s
      have := c2 y (b s) h hh
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hi, conj_trivial]
      linear_combination r * this
    have b1 : ⟪M y h, M y h⟫ = ∑ s, ⟪b s, y⟫ * ⟪M (b s) h, M y h⟫ := by
      conv_lhs => rw [← sumM y h, sum_inner]
      rw [sumM]
      exact Finset.sum_congr rfl fun s _ => by rw [inner_smul_left]; simp
    rw [b1, ← pars y y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [a]; ring
  have II : ∀ y n, ⟪e, n⟫ = 0 → (∀ w, ⟪M w e, n⟫ = 0) →
      ∑ s, ⟪V y (b s), n⟫ ^ 2 + ⟪M y n, M y n⟫ = ⟪n, n⟫ * ⟪y, y⟫ := by
    intro y n h1 h2
    have q : ∀ (r : ℝ) u, ⟪M u (r • e + n), r • e + n⟫ = ⟪M u n, n⟫ := by
      intro r u
      have : ⟪M u n, e⟫ = 0 := by rw [hM, real_inner_comm, h2]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he, h2, this]
      ring
    have v : ∀ (r : ℝ) u, ⟪V y u, r • e + n⟫ = ⟪V y u, n⟫ := by
      intro r u; rw [inner_add_right, inner_smul_right, Ve]; ring
    obtain ⟨G0, hG0⟩ : ∃ G0, G0 = ∑ s, (⟪M (b s) n, n⟫ • V y (b s) + (2 * ⟪V y (b s), n⟫) • M (b s) n) := ⟨_, rfl⟩
    obtain ⟨G1, hG1⟩ : ∃ G1, G1 = ∑ s, (2 * ⟪V y (b s), n⟫) • M (b s) e := ⟨_, rfl⟩
    have g : ∀ r : ℝ, ∑ s, (⟪M (b s) (r • e + n), r • e + n⟫ • V y (b s) + (2 * ⟪V y (b s), r • e + n⟫) • M (b s) (r • e + n)) =
        G0 + r • G1 := by
      intro r
      rw [hG0, hG1, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [q, v, map_add, map_smul]; module
    have g1 : ⟪G1, G1⟫ = 4 * ∑ s, ⟪V y (b s), n⟫ ^ 2 := by
      have : G1 = M (∑ s, (2 * ⟪V y (b s), n⟫) • b s) e := by rw [hG1]; simp [map_sum]
      rw [this, hi, b.orthonormal.inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by simp only [conj_trivial]; ring
    have l : ∀ (r : ℝ), ∑ s, ⟪M (b s) (r • e + n), r • e + n⟫ * ⟪M (b s) (r • e + n), M y (M y (r • e + n))⟫ =
        (∑ s, ⟪M (b s) n, n⟫ * ⟪M (b s) n, M y (M y n)⟫) +
        r * ∑ s, ⟪M (b s) n, n⟫ * (⟪M (b s) e, M y (M y n)⟫ + ⟪M (b s) n, ⟪y, y⟫ • e⟫) := by
      intro r
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [q]
      simp only [map_add, map_smul, qq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he, conj_trivial]
      ring
    have E : ∀ r : ℝ, ⟪M y n, n⟫ ^ 2 + (⟪G0, G0⟫ + 2 * r * ⟪G0, G1⟫ + r ^ 2 * (4 * ∑ s, ⟪V y (b s), n⟫ ^ 2)) +
        3 * ⟪y, y⟫ * (∑ s, ⟪M (b s) n, n⟫ ^ 2) - 4 * ((∑ s, ⟪M (b s) n, n⟫ * ⟪M (b s) n, M y (M y n)⟫) +
        r * ∑ s, ⟪M (b s) n, n⟫ * (⟪M (b s) e, M y (M y n)⟫ + ⟪M (b s) n, ⟪y, y⟫ • e⟫)) -
        4 * (r ^ 2 + ⟪n, n⟫) * (r ^ 2 * ⟪y, y⟫ + ⟪M y n, M y n⟫) +
        4 * (r ^ 4 * ⟪y, y⟫ + 2 * r ^ 2 * ⟪M y n, M y n⟫ + ∑ s, ⟪M (b s) n, M y n⟫ ^ 2) = 0 := by
      intro r
      have := big y (r • e + n)
      rw [g, l, x1 r n h1, x2 r y n h1, x3 r y n h1] at this
      simp only [q] at this
      rw [← this, ← g1]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, real_inner_comm G0 G1, conj_trivial]
      ring
    linear_combination (E 1 + E (-1) - 2 * E 0) / 8
  obtain ⟨Dv, hDv⟩ : ∃ Dv : Y → Y → E, ∀ y z, Dv y z = V y z + ∑ s, ⟪V y (b s), M z e⟫ • M (b s) e := ⟨_, fun _ _ => rfl⟩
  have III : ∀ y z, ⟪M y (M z e), M y (M z e)⟫ = ⟪y, z⟫ ^ 2 + ⟪Dv y z, Dv y z⟫ := by
    intro y z
    have h1 : ⟪e, M z e⟫ = 0 := he' z
    have q : ∀ (r : ℝ) u, ⟪M u (r • e + M z e), r • e + M z e⟫ = 2 * r * ⟪u, z⟫ := by
      intro r u
      have : ⟪M u (M z e), e⟫ = ⟪u, z⟫ := by rw [hM, real_inner_comm, hi]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he, hi, this, ff3, conj_trivial]
      ring
    have v : ∀ (r : ℝ) u, ⟪V y u, r • e + M z e⟫ = ⟪V y u, M z e⟫ := by
      intro r u; rw [inner_add_right, inner_smul_right, Ve]; ring
    have sV : V y z = ∑ s, ⟪b s, z⟫ • V y (b s) := by
      conv_lhs => rw [← b.sum_repr' z]
      simp [map_sum]
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ s, ⟪V y (b s), M z e⟫ • M (b s) (M z e) := ⟨_, rfl⟩
    have g : ∀ r : ℝ, ∑ s, (⟪M (b s) (r • e + M z e), r • e + M z e⟫ • V y (b s) +
        (2 * ⟪V y (b s), r • e + M z e⟫) • M (b s) (r • e + M z e)) = (2 * r) • Dv y z + (2 : ℝ) • H := by
      intro r
      rw [hH, hDv, sV, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [q, v, map_add, map_smul]; module
    have l : ∀ (r : ℝ), ∑ s, ⟪M (b s) (r • e + M z e), r • e + M z e⟫ * ⟪M (b s) (r • e + M z e), M y (M y (r • e + M z e))⟫ =
        2 * r ^ 2 * (⟪M y (M z e), M y (M z e)⟫ + ⟪y, y⟫ * ⟪z, z⟫) := by
      intro r
      have a1 : ∑ s, ⟪M (b s) (r • e + M z e), r • e + M z e⟫ * ⟪M (b s) (r • e + M z e), M y (M y (r • e + M z e))⟫ =
          2 * r * ⟪M z (r • e + M z e), M y (M y (r • e + M z e))⟫ := by
        rw [← sumM z (r • e + M z e), sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [q, inner_smul_left, conj_trivial]; ring
      have a2 : ⟪M z e, M y (M y (M z e))⟫ = ⟪M y (M z e), M y (M z e)⟫ := by rw [← hM]
      have a3 : ⟪e, M y (M y (M z e))⟫ = 0 := by rw [← hM, ← hM, qq, inner_smul_left, he', mul_zero]
      rw [a1]
      simp only [map_add, map_smul, qq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he, a2, a3, ee, conj_trivial]
      ring
    have p2 : ∀ r : ℝ, ∑ s, ⟪M (b s) (r • e + M z e), r • e + M z e⟫ ^ 2 = 4 * r ^ 2 * ⟪z, z⟫ := by
      intro r
      rw [← pars z z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [q]; ring
    have E : ∀ r : ℝ, (2 * r * ⟪y, z⟫) ^ 2 + (4 * r ^ 2 * ⟪Dv y z, Dv y z⟫ + 8 * r * ⟪Dv y z, H⟫ + 4 * ⟪H, H⟫) +
        3 * ⟪y, y⟫ * (4 * r ^ 2 * ⟪z, z⟫) - 4 * (2 * r ^ 2 * (⟪M y (M z e), M y (M z e)⟫ + ⟪y, y⟫ * ⟪z, z⟫)) -
        4 * (r ^ 2 + ⟪z, z⟫) * (r ^ 2 * ⟪y, y⟫ + ⟪M y (M z e), M y (M z e)⟫) +
        4 * (r ^ 4 * ⟪y, y⟫ + 2 * r ^ 2 * ⟪M y (M z e), M y (M z e)⟫ + ∑ s, ⟪M (b s) (M z e), M y (M z e)⟫ ^ 2) = 0 := by
      intro r
      have := big y (r • e + M z e)
      rw [g, l, p2, x1 r _ h1, x2 r y _ h1, x3 r y _ h1, q, hi] at this
      rw [← this]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, real_inner_comm (Dv y z) H, conj_trivial]
      ring
    linear_combination -(E 1 + E (-1) - 2 * E 0) / 8
  -- the space N
  obtain ⟨F, hF⟩ : ∃ F : Y →ₗ[ℝ] E, ∀ y, F y = M y e := ⟨M.flip e, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℝ E, N = ((ℝ ∙ e) ⊔ LinearMap.range F)ᗮ := ⟨_, rfl⟩
  have mN : ∀ n, n ∈ N ↔ ⟪e, n⟫ = 0 ∧ ∀ y, ⟪M y e, n⟫ = 0 := by
    intro n
    rw [hN, Submodule.mem_orthogonal]
    constructor
    · intro h
      exact ⟨h e (Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)),
        fun y => h _ (Submodule.mem_sup_right ⟨y, hF y⟩)⟩
    · rintro ⟨h1, h2⟩ u hu
      obtain ⟨p, hp, q, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
      rw [inner_add_left, inner_smul_left, h1, hF, h2]; simp
  have e0 : e ≠ 0 := by rintro rfl; simp at ee
  have dN : finrank ℝ N = 10 := by
    have iF : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      have := hi y y
      rw [← hF, hy, inner_zero_left] at this
      exact inner_self_eq_zero.1 this.symm
    have h1 := LinearMap.finrank_range_of_inj iF
    have h2 : finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton e0
    have h3 : (ℝ ∙ e) ⊓ LinearMap.range F = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hx, ⟨y, hy⟩⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have : ⟪c • e, c • e⟫ = 0 := by
        nth_rw 1 [← hy]
        rw [hF, inner_smul_right, he, mul_zero]
      exact inner_self_eq_zero.1 this
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ e) (LinearMap.range F)
    have h5 := Submodule.finrank_add_finrank_orthogonal ((ℝ ∙ e) ⊔ LinearMap.range F)
    rw [h3, finrank_bot] at h4
    rw [← hN] at h5
    omega
  obtain ⟨P, hP⟩ : ∃ P : E →ₗ[ℝ] N, ∀ x (n : N), ⟪P x, n⟫ = ⟪x, (n : E)⟫ :=
    ⟨LinearMap.adjoint N.subtype, fun x n => by rw [LinearMap.adjoint_inner_left]; rfl⟩
  have Pval : ∀ x x', x' ∈ N → (∀ n ∈ N, ⟪x, n⟫ = ⟪x', n⟫) → (P x : E) = x' := by
    intro x x' hx' h
    have : P x = ⟨x', hx'⟩ := by
      apply ext_inner_right ℝ
      intro n
      rw [hP, h n n.2]; rfl
    rw [this]
  let S : Y →ₗ[ℝ] Y →ₗ[ℝ] N := (M.compl₂ F).compr₂ P
  let D : Y →ₗ[ℝ] Y →ₗ[ℝ] N := V.compr₂ P
  let T : Y →ₗ[ℝ] N →ₗ[ℝ] N := (M.compl₂ N.subtype).compr₂ P
  have Sdef : ∀ y z, S y z = P (M y (M z e)) := fun y z => by rw [← hF]; rfl
  have Ddef : ∀ y z, D y z = P (V y z) := fun y z => rfl
  have Tdef : ∀ y n, T y n = P (M y (n : E)) := fun y n => rfl
  have Sval : ∀ y z, (S y z : E) = M y (M z e) - ⟪y, z⟫ • e := by
    intro y z
    rw [Sdef]
    refine Pval _ _ ((mN _).2 ⟨?_, fun w => ?_⟩) (fun n hn => ?_)
    · rw [inner_sub_right, inner_smul_right, ee, ← hM, hi]; ring
    · rw [inner_sub_right, inner_smul_right, he, real_inner_comm, ff3]; ring
    · rw [inner_sub_left, inner_smul_left, ((mN n).1 hn).1]; simp
  have Dval : ∀ y z, (D y z : E) = Dv y z := by
    intro y z
    rw [Ddef]
    refine Pval _ _ ((mN _).2 ⟨?_, fun w => ?_⟩) (fun n hn => ?_)
    · rw [hDv, inner_add_right, inner_sum, real_inner_comm, Ve, zero_add]
      exact Finset.sum_eq_zero fun s _ => by rw [inner_smul_right, he', mul_zero]
    · have h1 : V y w = ∑ s, ⟪b s, w⟫ • V y (b s) := by
        conv_lhs => rw [← b.sum_repr' w]
        simp [map_sum]
      have h2 : ⟪M w (V y z) + M z (V y w), e⟫ = 0 := by rw [hV2, inner_zero_left]
      rw [inner_add_left, hM, hM] at h2
      rw [hDv, inner_add_right, inner_sum, real_inner_comm (V y z)]
      have h3 : ∑ s, ⟪M w e, ⟪V y (b s), M z e⟫ • M (b s) e⟫ = ⟪V y w, M z e⟫ := by
        rw [h1, sum_inner]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inner_smul_right, hi, inner_smul_left, conj_trivial, real_inner_comm w]; ring
      rw [h3]; exact h2
    · rw [hDv, inner_add_left, sum_inner]
      rw [Finset.sum_eq_zero fun s _ => by rw [inner_smul_left, ((mN n).1 hn).2, mul_zero], add_zero]
  have sS : ∀ y, S y y = 0 := by
    intro y; apply Subtype.ext; rw [Sval, qq, sub_self]; rfl
  have b1 : ∀ y u, ⟪S y u, S y u⟫ = ⟪D y u, D y u⟫ := by
    intro y u
    rw [Submodule.coe_inner, Submodule.coe_inner, Dval, Sval]
    have h1 := III y u
    have h2 : ⟪M y (M u e), e⟫ = ⟪y, u⟫ := by rw [hM, real_inner_comm, hi]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2, real_inner_comm (M y (M u e)) e, ee, conj_trivial]
    ring
  have sD : ∀ y, D y y = 0 := by
    intro y; rw [← inner_self_eq_zero (𝕜 := ℝ), ← b1, sS, inner_zero_left]
  have sD' : ∀ u v, D u v = - D v u := by
    intro u v
    have := sD (u + v)
    simp only [map_add, LinearMap.add_apply, sD, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have Dn : ∀ y u (n : N), ⟪D y u, n⟫ = ⟪V y u, (n : E)⟫ := fun y u n => by rw [Ddef, hP]
  have Tval : ∀ y (n : N), (∀ u, ⟪S y u, n⟫ = 0) → (T y n : E) = M y n := by
    intro y n h
    rw [Tdef]
    refine Pval _ _ ((mN _).2 ⟨?_, fun w => ?_⟩) (fun _ _ => rfl)
    · rw [← hM, ((mN n).1 n.2).2]
    · have := h w
      rw [Submodule.coe_inner, Sval, inner_sub_left, inner_smul_left, ((mN n).1 n.2).1, mul_zero, sub_zero, hM] at this
      exact this
  have iso : ∀ y (n : N), (∀ u, ⟪D y u, n⟫ = 0) → ⟪M y (n : E), M y (n : E)⟫ = ⟪y, y⟫ * ⟪(n : E), (n : E)⟫ := by
    intro y n h
    have h1 := II y n ((mN n).1 n.2).1 ((mN n).1 n.2).2
    rw [Finset.sum_eq_zero fun s _ => by rw [← Dn, h]; norm_num] at h1
    linarith
  obtain ⟨U, dU, U1, U2⟩ := abs_main S D T hY dN sS sD b1
    (by
      intro y u v
      rw [sD', inner_neg_right, real_inner_comm, Dn, Sval, inner_sub_right, inner_smul_right, Ve, ← hM, hV]; simp)
    (by
      intro y n m
      rw [Tdef, Tdef, hP, hM]
      exact (real_inner_comm _ _).trans ((hP _ n).symm.trans (real_inner_comm _ _)))
    (by
      intro y n h1 h2
      rw [Submodule.coe_inner, Submodule.coe_inner, Tval y n h1]; exact iso y n h2)
    (by
      intro y n h u
      have a1 := iso y n h
      have a2 : M y (M y (n : E)) = ⟪y, y⟫ • (n : E) := by
        have a3 : ⟪M y (M y (n : E)), M y (M y (n : E))⟫ = ⟪y, y⟫ * (⟪y, y⟫ * ⟪(n : E), (n : E)⟫) := by
          rw [← hM, M3, inner_smul_left, a1]; simp
        have a4 : ⟪M y (M y (n : E)), (n : E)⟫ = ⟪y, y⟫ * ⟪(n : E), (n : E)⟫ := by rw [hM, a1]
        rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, a3, a4,
          real_inner_comm (M y (M y (n : E))) (n : E), conj_trivial]
        ring
      rw [real_inner_comm, Tdef, hP, Sval, inner_sub_right, inner_smul_right, real_inner_comm, hM, a2, inner_smul_right,
        ((mN n).1 n.2).2, hM, real_inner_comm (M y e) (n : E), ((mN n).1 n.2).2]
      ring)
    (by
      intro y n h u
      rw [sD', inner_neg_left, Dn, Tval y n h, ← hM, hV, inner_zero_left, neg_zero])
  let o := stdOrthonormalBasis ℝ U
  let w : Fin 5 → N := fun i => (o (Fin.cast dU.symm i) : N)
  have wU : ∀ i, w i ∈ U := fun i => (o _).2
  have wo : ∀ i j, ⟪(w i : E), (w j : E)⟫ = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.1 o.orthonormal (Fin.cast dU.symm i) (Fin.cast dU.symm j)
    simp only [Fin.cast_inj] at this
    exact this
  have wT : ∀ y i j, ⟪M y (w i), (w j : E)⟫ = 0 := by
    intro y i j
    have := U2 y _ (wU i) _ (wU j)
    rwa [Tdef, hP] at this
  have wM : ∀ y i j, ⟪M y (w i), M y (w j)⟫ = if i = j then ⟪y, y⟫ else 0 := by
    intro y i j
    have q : ∀ n ∈ U, ⟪M y (n : E), M y (n : E)⟫ = ⟪y, y⟫ * ⟪(n : E), (n : E)⟫ := fun n hn => iso y n (fun u => U1 y u n hn)
    have h1 := q _ (U.add_mem (wU i) (wU j))
    have h2 := q _ (wU i)
    have h3 := q _ (wU j)
    have h4 := real_inner_comm (M y (w i : E)) (M y (w j))
    have h5 := real_inner_comm (w i : E) (w j)
    simp only [Submodule.coe_add, map_add, inner_add_left, inner_add_right] at h1
    have h6 : ⟪M y (w i), M y (w j)⟫ = ⟪y, y⟫ * ⟪(w i : E), (w j : E)⟫ := by
      rw [h4, h5] at h1; linarith
    rw [h6, wo]; split_ifs <;> simp
  have we : ∀ i, ⟪e, (w i : E)⟫ = 0 := fun i => ((mN _).1 (w i).2).1
  have wf : ∀ y i, ⟪M y e, (w i : E)⟫ = 0 := fun y i => ((mN _).1 (w i).2).2 y
  refine ⟨Fin.cons e (fun i => (w i : E)), fun i j => ?_, fun y i j => ?_, fun y i j => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero, ee, if_true]
    · simp only [Fin.cons_zero, Fin.cons_succ, we]; rw [if_neg (Fin.succ_ne_zero j).symm]
    · simp only [Fin.cons_zero, Fin.cons_succ]; rw [real_inner_comm, we, if_neg (Fin.succ_ne_zero i)]
    · simp only [Fin.cons_succ, wo, Fin.succ_inj]
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]; exact he y
    · simp only [Fin.cons_zero, Fin.cons_succ]; exact wf y j
    · simp only [Fin.cons_zero, Fin.cons_succ]; rw [hM, real_inner_comm, wf]
    · simp only [Fin.cons_succ]; exact wT y i j
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero, hi, if_true]
    · simp only [Fin.cons_zero, Fin.cons_succ]; rw [c1 y _ (we j), if_neg (Fin.succ_ne_zero j).symm]
    · simp only [Fin.cons_zero, Fin.cons_succ]; rw [real_inner_comm, c1 y _ (we i), if_neg (Fin.succ_ne_zero i)]
    · simp only [Fin.cons_succ, wM, Fin.succ_inj]
end midm

section fin
open scoped Matrix
theorem ip {n : ℕ} (x y : Fin n → ℝ) : ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 y⟫ = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem conn (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (v : Fin 10 → Fin 10 → Fin 21 → ℝ)
    (g : (Fin 10 → ℝ) → (Fin 21 → ℝ) → Fin 21 → ℝ)
    (M : (Fin 10 → ℝ) → Matrix (Fin 21) (Fin 21) ℝ) (hM : ∀ y, M y = ∑ s, y s • A s)
    (hA : ∀ s, (A s).transpose = A s)
    (hg : ∀ y x, g y x = ∑ s, ((x ⬝ᵥ A s *ᵥ x) • (∑ a, y a • v a s) + (2 * ((∑ a, y a • v a s) ⬝ᵥ x)) • A s *ᵥ x))
    (M3 : ∀ y, M y * M y * M y = (y ⬝ᵥ y) • M y)
    (g8 : ∀ y x, (∑ s, y s * (x ⬝ᵥ A s *ᵥ x)) ^ 2 + (∑ i, g y x i ^ 2) + 3 * (y ⬝ᵥ y) * (∑ s, (x ⬝ᵥ A s *ᵥ x) ^ 2) -
      4 * (∑ s, (x ⬝ᵥ A s *ᵥ x) * ((A s *ᵥ x) ⬝ᵥ ((M y * M y) *ᵥ x))) - 4 * (x ⬝ᵥ x) * (∑ i, (M y *ᵥ x) i ^ 2) +
      4 * (∑ s, ((A s *ᵥ x) ⬝ᵥ (M y *ᵥ x)) ^ 2) = 0)
    (hv : ∀ a s t, A s *ᵥ v a t + A t *ᵥ v a s = 0)
    (x : Fin 21 → ℝ) (x1 : x ⬝ᵥ x = 1) (x2 : ∀ s, (A s *ᵥ x) ⬝ᵥ x = 0)
    (x3 : ∀ s t, (A s *ᵥ x) ⬝ᵥ (A t *ᵥ x) = if s = t then 1 else 0) :
    ∃ X : Fin 6 → Fin 21 → ℝ, (∀ i j, X i ⬝ᵥ X j = if i = j then 1 else 0) ∧ (∀ s i j, (A s *ᵥ X i) ⬝ᵥ X j = 0) ∧
      ∀ y i j, (M y *ᵥ X i) ⬝ᵥ (M y *ᵥ X j) = if i = j then y ⬝ᵥ y else 0 := by
  have sq : ∀ {m : ℕ} (w : Fin m → ℝ), ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => Finset.sum_congr rfl fun i _ => by ring
  have single : ∀ s, M (Pi.single s 1) = A s := by
    intro s; rw [hM, Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have Madd : ∀ y z, M (y + z) = M y + M z := by
    intro y z; simp only [hM, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have Msm : ∀ (c : ℝ) y, M (c • y) = c • M y := by
    intro c y; simp only [hM, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have MT : ∀ y, (M y).transpose = M y := by
    intro y; rw [hM, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun s _ => by rw [Matrix.transpose_smul, hA]
  let Me : EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) :=
    LinearMap.mk₂ ℝ (fun y x => WithLp.toLp 2 (M y.ofLp *ᵥ x.ofLp))
      (fun a b c => by rw [WithLp.ofLp_add, Madd, Matrix.add_mulVec, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, Msm, Matrix.smul_mulVec, WithLp.toLp_smul])
      (fun a b c => by rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul])
  let w : (Fin 10 → ℝ) → (Fin 10 → ℝ) → Fin 21 → ℝ := fun y z => ∑ s, z s • ∑ a, y a • v a s
  have w1 : ∀ a b c, w (a + b) c = w a c + w b c := by
    intro a b c
    simp only [w, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  have w2 : ∀ (c : ℝ) a b, w (c • a) b = c • w a b := by
    intro c a b
    simp only [w, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by congr 1; ring
  have w3 : ∀ a b c, w a (b + c) = w a b + w a c := by
    intro a b c
    simp only [w, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have w4 : ∀ (c : ℝ) a b, w a (c • b) = c • w a b := by
    intro c a b
    simp only [w, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by congr 1; ring
  let Ve : EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 21) :=
    LinearMap.mk₂ ℝ (fun y z => WithLp.toLp 2 (w y.ofLp z.ofLp))
      (fun a b c => by rw [WithLp.ofLp_add, w1, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, w2, WithLp.toLp_smul])
      (fun a b c => by rw [WithLp.ofLp_add, w3, WithLp.toLp_add])
      (fun c a b => by rw [WithLp.ofLp_smul, w4, WithLp.toLp_smul])
  have Med : ∀ y x, Me y x = WithLp.toLp 2 (M y.ofLp *ᵥ x.ofLp) := fun _ _ => rfl
  have Ved : ∀ y x, Ve y x = WithLp.toLp 2 (w y.ofLp x.ofLp) := fun _ _ => rfl
  let b := EuclideanSpace.basisFun (Fin 10) ℝ
  have bd : ∀ s, (b s).ofLp = Pi.single s 1 := by intro s; simp [b]
  have ip' : ∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)), ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := fun x y => ip x.ofLp y.ofLp
  have ws : ∀ y s, w y (Pi.single s 1) = ∑ a, y a • v a s := by
    intro y s
    show ∑ t, (Pi.single s 1 : Fin 10 → ℝ) t • ∑ a, y a • v a t = _
    rw [Finset.sum_eq_single s] <;> simp +contextual [Pi.single_apply]
  have symm : ∀ y (a c : Fin 21 → ℝ), (M y *ᵥ a) ⬝ᵥ c = a ⬝ᵥ (M y *ᵥ c) := by
    intro y a c
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, MT, dotProduct_comm]
  have x4 : ∀ y, (M y *ᵥ x) ⬝ᵥ x = 0 := by
    intro y
    rw [hM, Matrix.sum_mulVec, sum_dotProduct]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.smul_mulVec, smul_dotProduct, x2, smul_zero]
  have x5 : ∀ y z, (M y *ᵥ x) ⬝ᵥ (M z *ᵥ x) = y ⬝ᵥ z := by
    intro y z
    rw [hM, hM, Matrix.sum_mulVec, Matrix.sum_mulVec, sum_dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_sum, Finset.sum_eq_single s]
    · rw [Matrix.smul_mulVec, dotProduct_smul, x3]; simp
    · intro t _ hts; rw [Matrix.smul_mulVec, dotProduct_smul, x3, if_neg hts.symm, smul_zero]
    · simp
  obtain ⟨X, X1, X2, X3⟩ := mid (by simp) (by simp) b Me Ve
    (by intro y a c; rw [ip', ip']; exact symm _ _ _)
    (by
      intro y z
      simp only [Med, ip', Matrix.mulVec_mulVec]
      rw [← mul_assoc, M3, Matrix.smul_mulVec, WithLp.toLp_smul])
    (by
      intro a z
      rw [Med, Ved]
      have h : M z.ofLp *ᵥ w a.ofLp z.ofLp = 0 := by
        have h1 : ∀ c, ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) = 0 := by
          intro c
          have h2 : ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) = - ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [eq_neg_of_add_eq_zero_left (hv c t s), smul_neg, mul_comm]
          funext i
          have := congrFun h2 i
          simp only [Pi.neg_apply] at this
          simp only [Pi.zero_apply]; linarith
        have h3 : M z.ofLp *ᵥ w a.ofLp z.ofLp = ∑ c, a.ofLp c • ∑ s, ∑ t, (z.ofLp s * z.ofLp t) • (A s *ᵥ v c t) := by
          have h4 : M z.ofLp *ᵥ w a.ofLp z.ofLp = ∑ t, z.ofLp t • ∑ c, a.ofLp c • ∑ s, z.ofLp s • (A s *ᵥ v c t) := by
            simp only [w, Matrix.mulVec_sum, Matrix.mulVec_smul]
            refine Finset.sum_congr rfl fun t _ => ?_
            refine congrArg _ (Finset.sum_congr rfl fun c _ => congrArg _ ?_)
            rw [hM, Matrix.sum_mulVec]
            exact Finset.sum_congr rfl fun s _ => Matrix.smul_mulVec _ _ _
          rw [h4]
          simp only [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by congr 1; ring
        rw [h3]
        exact Finset.sum_eq_zero fun c _ => by rw [h1, smul_zero]
      show WithLp.toLp 2 (M z.ofLp *ᵥ w a.ofLp z.ofLp) = 0
      rw [h]; rfl)
    (by
      intro y z
      have h := g8 y.ofLp z.ofLp
      rw [sq (g y.ofLp z.ofLp), sq (M y.ofLp *ᵥ z.ofLp)] at h
      have e1 : ∑ s, y.ofLp s * (z.ofLp ⬝ᵥ A s *ᵥ z.ofLp) = (M y.ofLp *ᵥ z.ofLp) ⬝ᵥ z.ofLp := by
        rw [hM, Matrix.sum_mulVec, sum_dotProduct]
        exact Finset.sum_congr rfl fun s _ => by rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_comm]; rfl
      have e2 : ∑ s, (⟪Me (b s) z, z⟫ • Ve y (b s) + (2 * ⟪Ve y (b s), z⟫) • Me (b s) z) = WithLp.toLp 2 (g y.ofLp z.ofLp) := by
        rw [hg, WithLp.toLp_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ip', ip', Med, Ved, bd, single, ws, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul, dotProduct_comm z.ofLp]
      have e3 : ∀ s, ⟪Me (b s) z, z⟫ = z.ofLp ⬝ᵥ A s *ᵥ z.ofLp := by
        intro s; rw [ip', Med, bd, single, dotProduct_comm]
      have e4 : ∀ s u, ⟪Me (b s) z, u⟫ = (A s *ᵥ z.ofLp) ⬝ᵥ u.ofLp := by
        intro s u; rw [ip', Med, bd, single]
      rw [e2, ip]
      simp only [e3]
      simp only [e4]
      simp only [ip', Med, Matrix.mulVec_mulVec]
      rw [e1] at h
      linarith)
    (WithLp.toLp 2 x) (by rw [ip, x1]) (by intro y; rw [Med, ip]; exact x4 _) (by intro y z; rw [Med, Med, ip, ip']; exact x5 _ _)
  refine ⟨fun i => (X i).ofLp, fun i j => ?_, fun s i j => ?_, fun y i j => ?_⟩
  · rw [← ip', X1]
  · have := X2 (b s) i j
    rw [ip', Med, bd, single] at this; exact this
  · have := X3 (WithLp.toLp 2 y) i j
    rw [ip', Med, Med, ip'] at this; exact this
end fin


end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1

open scoped Matrix
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A Q v p q g M dy dp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hx
  obtain ⟨x, x1, x2, x3⟩ := hx
  have pp : ∀ s (x : Fin 21 → ℝ), p s x = x ⬝ᵥ A s *ᵥ x := by
    intro s x
    simp only [p, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1.conn
    A v g M (fun _ => rfl) a1 (fun y x => ?_) a3 (fun y x => ?_) a12 x x1 x2 x3
  · refine OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.grad A Q v a1 a2
      (fun a x => ?_) y x
    have := a11 a x
    simp only [pp] at this
    exact this
  · have := a8 y x
    simp only [pp] at this
    exact this
