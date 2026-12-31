import OMAStatements.S_mo_281958

/-!
# MO 281958 via a free involution on the complex fibre

Source: https://mathoverflow.net/questions/281958
Credit: @winsid96

This is a sufficient criterion for the Hodge question. H1 asks for
an arithmetic example with a connected complex fibre and a complex
involution without fixed points. No cohomology appears in H1.

H2 is a comparison problem entirely over the complex numbers.
Here is the intended mathematical argument for it, not formalized
below. The holomorphic Lefschetz formula gives alternating trace zero
on coherent cohomology of the structure sheaf. An involution has
trace congruent to the dimension modulo two in each degree. Thus the
total dimension is even. The degree-zero space has dimension one by
properness, smoothness and connectedness.

Choose cocycle representatives of a basis in each degree on a finite
affine cover. With zero differential they give the cohomology model.
Starting in degree zero, whenever a term is odd-dimensional add a
contractible pair of lines in that degree and the next, mapping both
lines to zero in the ordered Cech complex. The last term then has
even dimension by total parity. H2 only needs the resulting comparison
to detect boundaries in positive degrees.

The Lean argument proves the parity obstruction by rank-nullity,
extracts a cycle outside the preceding image, and transports it to
a nonzero class of bidegree (0,q) with q positive. The arithmetic
existence problem and the comparison remain hypotheses.
-/

namespace OMA.R_mo_281958_R1

open Module LinearMap
open scoped Classical

section

/-- In a bounded complex with even term dimensions and a one-dimensional
initial kernel, some positive-degree cohomology has odd dimension. -/
lemma oddJump {K : Type} [Field K] {N : ℕ} {d : ℕ → ℕ}
    (D : ∀ j, (Fin (d j) → K) →ₗ[K] (Fin (d (j+1)) → K))
    (stop : d (N+1) = 0)
    (even : ∀ j ≤ N, Even (d j))
    (first : finrank K (ker (D 0)) = 1)
    (chain : ∀ j < N, LinearMap.range (D j) ≤ ker (D (j+1))) :
    ∃ j < N, (finrank K (ker (D (j+1))) - finrank K (LinearMap.range (D j))) % 2 = 1 := by
  have endRank : finrank K (LinearMap.range (D N)) = 0 := by
    have le := (LinearMap.range (D N)).finrank_le
    rw [finrank_fin_fun] at le
    omega
  have ranks (i : ℕ) :
      finrank K (LinearMap.range (D i)) + finrank K (ker (D i)) = d i := by
    simpa only [finrank_fin_fun] using (D i).finrank_range_add_finrank_ker
  by_contra! h
  have odd (i : ℕ) (hi : i ≤ N) : finrank K (LinearMap.range (D i)) % 2 = 1 := by
    have he := Nat.even_iff.mp (even i hi)
    have hr := ranks i
    induction i with
    | zero => omega
    | succ i ih =>
      have lt : i < N := hi
      have ne := h i lt
      have le := Submodule.finrank_mono (chain i lt)
      have ih' := ih lt.le (Nat.even_iff.mp (even i lt.le)) (ranks i)
      omega
  have := odd N le_rfl
  omega

lemma survivingCycle {K : Type} [Field K] {N : ℕ} {d : ℕ → ℕ}
    (D : ∀ j, (Fin (d j) → K) →ₗ[K] (Fin (d (j+1)) → K))
    (stop : d (N+1) = 0)
    (even : ∀ j ≤ N, Even (d j))
    (first : finrank K (ker (D 0)) = 1)
    (chain : ∀ j < N, LinearMap.range (D j) ≤ ker (D (j+1))) :
    ∃ j < N, ∃ x, D (j+1) x = 0 ∧ x ∉ LinearMap.range (D j) := by
  obtain ⟨j,hj,odd⟩ := oddJump D stop even first chain
  refine ⟨j,hj,?_⟩
  by_contra! h
  have sub : ker (D (j+1)) ≤ LinearMap.range (D j) := by
    intro x hx
    exact h x (LinearMap.mem_ker.mp hx)
  rw [le_antisymm sub (chain j hj),Nat.sub_self] at odd
  contradiction

end

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_281958
open scoped AlgebraicGeometry

noncomputable section

/-- A geometric existence problem. Only the complex fibre has to
carry the involution. No action over the integers is required. -/
def H1 : Prop :=
  ∃ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)),
    Smooth f ∧ IsProper f ∧
    let g := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
    let Y := pullback f (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
    ConnectedSpace Y ∧ ∃ τ : Y ⟶ Y, τ ≫ g = g ∧ τ ≫ τ = 𝟙 Y ∧
      ∀ x : ComplexSpec ⟶ Y, x ≫ g = 𝟙 _ → x ≫ τ ≠ x

/-- The geometric comparison with a bounded even-dimensional complex
over the complex numbers. Only injectivity on positive-degree
cohomology is needed. The initial kernel models the constants. -/
def H2 : Prop :=
  ∀ (Y : Scheme) (g : Y ⟶ ComplexSpec), Smooth g → IsProper g → ConnectedSpace Y →
    (∃ τ : Y ⟶ Y, τ ≫ g = g ∧ τ ≫ τ = 𝟙 Y ∧
      ∀ x : ComplexSpec ⟶ Y, x ≫ g = 𝟙 _ → x ≫ τ ≠ x) →
    ∃ (U : AffineCover Y) (N : ℕ) (d : ℕ → ℕ)
      (D : ∀ j, (Fin (d j) → ℂ) →ₗ[ℂ] (Fin (d (j+1)) → ℂ))
      (F : ∀ j, (Fin (d j) → ℂ) →+ Cochain g U 0 j),
      d (N+1) = 0 ∧ (∀ j ≤ N, Even (d j)) ∧ finrank ℂ (ker (D 0)) = 1 ∧
      (∀ j < N, LinearMap.range (D j) ≤ ker (D (j+1))) ∧
      (∀ j ≤ N, ∀ x, cechDifferential g U 0 j (F j x) = F (j+1) (D j x)) ∧
      (∀ j < N, ∀ x, D (j+1) x = 0 →
        IsCoboundary g U 0 (j+1) (F (j+1) x) → x ∈ LinearMap.range (D j))

lemma detectsClass (compare : H2) {Y : Scheme} (g : Y ⟶ ComplexSpec)
    (sm : Smooth g) (pr : IsProper g) (conn : ConnectedSpace Y)
    (free : ∃ τ : Y ⟶ Y, τ ≫ g = g ∧ τ ≫ τ = 𝟙 Y ∧
      ∀ x : ComplexSpec ⟶ Y, x ≫ g = 𝟙 _ → x ≫ τ ≠ x) :
    ∃ j : ℕ, NonzeroHodgeGroup g 0 (j+1) := by
  obtain ⟨U,N,d,D,F,stop,even,first,chain,commute,detect⟩ :=
    compare Y g sm pr conn free
  obtain ⟨j,lt,x,closed,outside⟩ := survivingCycle D stop even first chain
  refine ⟨j,U,F (j+1) x,?_,?_⟩
  · rw [commute (j+1) lt x,closed,map_zero]
  · exact fun h => outside (detect j lt x closed h)

theorem main : H1 → H2 → type_of% @OMA.S_mo_281958.main := by
  intro arithmetic compare
  obtain ⟨X,f,sm,pr,conn,free⟩ := arithmetic
  let g := pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℂ)))
  obtain ⟨j,hj⟩ := detectsClass compare g (by unfold g; infer_instance)
    (by unfold g; infer_instance) conn free
  exact ⟨X,f,sm,pr,0,j+1,by omega,hj⟩

end

end OMA.R_mo_281958_R1
