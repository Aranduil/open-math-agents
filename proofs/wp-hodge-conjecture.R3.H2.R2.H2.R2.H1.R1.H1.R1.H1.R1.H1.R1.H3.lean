import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @drdedge. Finite rows adapted from #410345.
open Set Module
open scoped Classical
/-- Finite-dimensional extraction inside an arbitrary set of indices. -/
private lemma finite_closure {m : ℕ} (d : ℕ) (v : ℕ → Fin m → ℂ) (T : Set ℕ) :
    ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ T ∧
      ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous d →
        (∀ a ∈ S, MvPolynomial.eval (v a) P = 0) →
        ∀ a ∈ T, MvPolynomial.eval (v a) P = 0 := by
  classical
  let V := MvPolynomial.homogeneousSubmodule (Fin m) ℂ d
  have : Module.Finite ℂ V := Module.Finite.of_fg
    (MvPolynomial.homogeneousSubmodule_fg (Fin m) ℂ d)
  let K (S : Finset ℕ) : Submodule ℂ V :=
    { carrier := {P | ∀ a ∈ S, MvPolynomial.eval (v a) P.val = 0}
      zero_mem' := by intro a _; exact map_zero _
      add_mem' := by
        intro P Q hP hQ a ha
        change MvPolynomial.eval (v a) (P.val + Q.val) = 0
        rw [map_add, hP a ha, hQ a ha, add_zero]
      smul_mem' := by
        intro r P hP a ha
        change MvPolynomial.eval (v a) (r • P.val) = 0
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hP a ha, mul_zero] }
  have ex : ∃ t : ℕ, ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ T ∧ finrank ℂ (K S) = t :=
    ⟨_, ∅, by simp, rfl⟩
  obtain ⟨S,hS,hmin⟩ := Nat.find_spec ex
  refine ⟨S,hS,?_⟩
  intro P hp hv a ha
  have hins : (↑(insert a S) : Set ℕ) ⊆ T := by
    rw [Finset.coe_insert]
    exact insert_subset ha hS
  have le : K (insert a S) ≤ K S := fun _ hQ b hb => hQ b (Finset.mem_insert_of_mem hb)
  have eq : K (insert a S) = K S := Submodule.eq_of_le_of_finrank_le le (by
    rw [hmin]
    exact Nat.find_min' ex ⟨insert a S, hins, rfl⟩)
  have mem : (⟨P,hp⟩ : V) ∈ K (insert a S) := by rw [eq]; exact hv
  exact mem a (Finset.mem_insert_self _ _)

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro m U rich
  let V := Fin m → ℂ
  let M := MvPolynomial (Fin m) ℂ
  let good (v : ℕ → V) (d : ℕ) (S : Finset ℕ) (P : M) :=
    P ≠ 0 ∧ P.IsHomogeneous d ∧ ∀ i ∈ S, MvPolynomial.eval (v i) P = 0
  have step (n : ℕ) (v : ℕ → V) : ∃ x ∈ U n, ∀ d ≤ n, ∀ S ⊆ Finset.range n,
      (∃ P, good v d S P) → ∃ P, good v d S P ∧ MvPolynomial.eval x P ≠ 0 := by
    let B := ((Finset.range (n+1)).product (Finset.range n).powerset).filter
      (fun p => ∃ P, good v p.1 p.2 P)
    have wit (b : B) : ∃ P, good v b.val.1 b.val.2 P :=
      (Finset.mem_filter.mp b.property).2
    choose Q hQ using wit
    obtain ⟨x,hx,avoid⟩ := rich n (Finset.univ.image Q) (by
      intro P hP
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hP
      exact ⟨(hQ b).1,_,(hQ b).2.1⟩)
    refine ⟨x,hx,?_⟩
    intro d hd S hS h
    let b : B := ⟨(d,S), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd),Finset.mem_powerset.mpr hS⟩,h⟩⟩
    exact ⟨Q b,hQ b,avoid _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)⟩
  choose pick ins test using step
  let f : ℕ → ℕ → V := Nat.rec (fun _ => 0) (fun n g => Function.update g n (pick n g))
  let v (n : ℕ) := pick n (f n)
  have agree (n i : ℕ) (h : i < n) : f n i = v i := by
    induction n with
    | zero => omega
    | succ n ih =>
      change Function.update (f n) n (v n) i = _
      by_cases e : i = n
      · subst i; exact Function.update_self _ _ _
      rw [Function.update_of_ne e]
      exact ih (by omega)
  refine ⟨v,fun n => ins n (f n),?_⟩
  intro d P np hp hits
  let T := {i | MvPolynomial.eval (v i) P = 0}
  obtain ⟨S,hS,close⟩ := finite_closure d v T
  obtain ⟨n,hn,lt⟩ := hits.exists_gt (d + S.sup id)
  have sub : S ⊆ Finset.range n := by
    intro i hi
    have h : i ≤ S.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨Q,hQ,avoid⟩ := test n (f n) d (by omega) S sub (by
    refine ⟨P,np,hp,?_⟩
    intro i hi
    rw [agree n i (Finset.mem_range.mp (sub hi))]
    exact hS hi)
  exact avoid (close Q hQ.2.1 (by
    intro i hi
    rw [← agree n i (Finset.mem_range.mp (sub hi))]
    exact hQ.2.2 i hi) n hn)
