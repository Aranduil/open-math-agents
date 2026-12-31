import OMAStatements.S_mo_394639_c2
import Mathlib

namespace Q1Wilson

open Polynomial

variable {K : Type*} [Field K] [Fintype K]

/-- The polynomials of degree below `n` form a finite set. -/
theorem finite_degree_lt (n : ℕ) : {g : K[X] | g.degree < n}.Finite := by
  have : Finite (degreeLT K n) := Finite.of_equiv _ (degreeLTEquiv K n).toEquiv.symm
  have h : {g : K[X] | g.degree < n} = Set.range (fun v : degreeLT K n => (v : K[X])) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop, exists_eq_right]
    exact mem_degreeLT.symm
  rw [h]
  exact Set.finite_range _

theorem finite_S (f : K[X]) :
    {g : K[X] | g ≠ 0 ∧ g.degree < f.degree}.Finite := by
  apply (finite_degree_lt f.natDegree).subset
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg ⊢
  exact lt_of_lt_of_le hg.2 degree_le_natDegree

theorem prod_eq (f : K[X]) :
    (∏ᶠ (g : K[X]) (_ : g ≠ 0 ∧ g.degree < f.degree), g) =
      ∏ g ∈ (finite_S f).toFinset, g := by
  exact finprod_mem_eq_finite_toFinset_prod (fun g : K[X] => g)
    (s := {g : K[X] | g ≠ 0 ∧ g.degree < f.degree}) (finite_S f)

theorem dvd_prod (f a : K[X]) (ha : a ≠ 0) (hdeg : a.degree < f.degree) :
    a ∣ ∏ g ∈ (finite_S f).toFinset, g := by
  apply Finset.dvd_prod_of_mem
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨ha, hdeg⟩

/-- Reverse direction: the Wilson congruence forces irreducibility. -/
theorem irreducible_of_dvd (f : K[X]) (hf : 0 < f.natDegree)
    (h : f ∣ (∏ g ∈ (finite_S f).toFinset, g) + 1) : Irreducible f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hfdeg : f.degree ≠ 0 := by
    rw [degree_eq_natDegree hf0]
    exact_mod_cast hf.ne'
  refine ⟨fun hu => hfdeg (isUnit_iff_degree_eq_zero.mp hu), ?_⟩
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨hua, hub⟩ := hcon
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hab
    exact hf0 hab
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hab
    exact hf0 hab
  have hbpos : 0 < b.degree := by
    rcases lt_or_ge 0 b.degree with h1 | h1
    · exact h1
    · exfalso
      apply hub
      rw [isUnit_iff_degree_eq_zero]
      apply le_antisymm h1
      rw [degree_eq_natDegree hb0]
      exact_mod_cast Nat.zero_le _
  have hadeg : a.degree < f.degree := by
    rw [hab, degree_mul, degree_eq_natDegree ha0, degree_eq_natDegree hb0]
    rw [degree_eq_natDegree hb0] at hbpos
    have : 0 < b.natDegree := by exact_mod_cast hbpos
    exact_mod_cast (by omega : a.natDegree < a.natDegree + b.natDegree)
  have h1 : a ∣ (∏ g ∈ (finite_S f).toFinset, g) := dvd_prod f a ha0 hadeg
  have h2 : a ∣ (∏ g ∈ (finite_S f).toFinset, g) + 1 :=
    dvd_trans (Dvd.intro b hab.symm) h
  have h3 : a ∣ 1 := (dvd_add_right h1).mp h2
  exact hua (isUnit_of_dvd_one h3)

/-- Forward direction: Wilson's theorem in the finite field `K[X]/(f)`, transported to residues. -/
theorem dvd_of_irreducible (f : K[X]) (hirr : Irreducible f) :
    f ∣ (∏ g ∈ (finite_S f).toFinset, g) + 1 := by
  classical
  have hf0 : f ≠ 0 := hirr.ne_zero
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hsurj : ∀ x : AdjoinRoot f, ∃ g : K[X], g.degree < f.degree ∧ AdjoinRoot.mk f g = x := by
    intro x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    refine ⟨g % f, degree_mod_lt g hf0, ?_⟩
    rw [AdjoinRoot.mk_eq_mk, EuclideanDomain.mod_eq_sub_mul_div]
    exact ⟨-(g / f), by ring⟩
  have hinj : ∀ g h : K[X], g.degree < f.degree → h.degree < f.degree →
      AdjoinRoot.mk f g = AdjoinRoot.mk f h → g = h := by
    intro g h hg hh e
    rw [AdjoinRoot.mk_eq_mk] at e
    have := eq_zero_of_dvd_of_degree_lt e (lt_of_le_of_lt (degree_sub_le g h) (max_lt hg hh))
    exact sub_eq_zero.mp this
  have hsF := finite_degree_lt (K := K) f.natDegree
  have := hsF.to_subtype
  have hfin : Finite (AdjoinRoot f) := by
    refine Finite.of_surjective
      (fun g : {g : K[X] | g.degree < f.natDegree} => AdjoinRoot.mk f g.1) ?_
    intro x
    obtain ⟨g, hg, rfl⟩ := hsurj x
    exact ⟨⟨g, lt_of_lt_of_le hg degree_le_natDegree⟩, rfl⟩
  let := Fintype.ofFinite (AdjoinRoot f)
  have hmem : ∀ g, g ∈ (finite_S f).toFinset ↔ g ≠ 0 ∧ g.degree < f.degree := by
    intro g
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hne : ∀ g ∈ (finite_S f).toFinset, AdjoinRoot.mk f g ≠ 0 := by
    intro g hg e
    rw [hmem] at hg
    have h0 : (0 : K[X]).degree < f.degree := by
      rw [degree_zero]
      exact bot_lt_iff_ne_bot.mpr (fun h => hf0 (degree_eq_bot.mp h))
    exact hg.1 (hinj g 0 hg.2 h0 (by rw [e, map_zero]))
  have key : AdjoinRoot.mk f (∏ g ∈ (finite_S f).toFinset, g) = -1 := by
    rw [map_prod]
    have h2 : ((∏ x : (AdjoinRoot f)ˣ, x : (AdjoinRoot f)ˣ) : AdjoinRoot f) = -1 := by
      rw [FiniteField.prod_univ_units_id_eq_neg_one]
      simp
    rw [← h2, Units.coe_prod]
    apply Finset.prod_bij (fun g hg => Units.mk0 (AdjoinRoot.mk f g) (hne g hg))
    · intro g hg
      exact Finset.mem_univ _
    · intro g₁ h₁ g₂ h₂ e
      have e' := congrArg (fun u : (AdjoinRoot f)ˣ => (u : AdjoinRoot f)) e
      simp only [Units.val_mk0] at e'
      exact hinj g₁ g₂ ((hmem g₁).mp h₁).2 ((hmem g₂).mp h₂).2 e'
    · intro u _
      obtain ⟨g, hg, hgu⟩ := hsurj (u : AdjoinRoot f)
      have hg0 : g ≠ 0 := by
        rintro rfl
        rw [map_zero] at hgu
        exact u.ne_zero hgu.symm
      refine ⟨g, (hmem g).mpr ⟨hg0, hg⟩, ?_⟩
      ext
      simp [hgu]
    · intro g hg
      rfl
  rw [← AdjoinRoot.mk_eq_zero, map_add, key, map_one]
  ring

end Q1Wilson

theorem OMA.solution : type_of% @OMA.S_mo_394639_c2.main := by
  intro p hp f hf
  have : Fact p.Prime := ⟨hp⟩
  rw [Q1Wilson.prod_eq]
  exact ⟨fun h => Q1Wilson.dvd_of_irreducible f h, fun h => Q1Wilson.irreducible_of_dvd f hf h⟩
