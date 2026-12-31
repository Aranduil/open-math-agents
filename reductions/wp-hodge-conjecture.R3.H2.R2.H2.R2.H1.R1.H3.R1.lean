import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

-- Credit: @drdedge
/-!
# Reflection from complementary algebraic ranks

Use the ordered cap from @William7743 (PR 399991).
For d = 2k + t + 1, a single cut of a cycle of dimension k+t+1
need not land below the middle. Continue for t further cuts to get
to dimension k. H1 is ordinary injectivity at complementary degrees,
H2 is forward preservation of supports, and H3 is the outstanding rank
bound on algebraic homology. No inverse correspondence is assumed.

We use the map on chains modulo boundaries only on the image of the
supported span. The rank bound makes that restriction surjective.
A lift of the final cut therefore differs from the original cycle by
a boundary. When t = 0 there is no further cut.
-/

open OMA.S_wp_hodge_conjecture Module

namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let V := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | (∃ e, ChainIn X e ∧ boundary (2*j) e = v) ∨ (ChainIn X v ∧ IsCycle v)}
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  ∀ k t, d = 2*k+(t+1) →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
    (∀ v ∈ B (k+(t+1)), cut k α (t+1) v ∈ B k) ∧
    ∀ v ∈ V (k+(t+1)), cut k α (t+1) v ∈ B k → v ∈ B (k+(t+1))

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  ∀ j α, Z α → ∀ v ∈ A X (j+1), cap j α v ∈ A X j

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let A := fun (T : Set E) (j : ℕ) =>
    Submodule.span ℚ {c : Chain (2*j) E |
      (∃ b, ChainIn T b ∧ boundary (2*j) b = c) ∨
      ∃ Y, Y ⊆ T ∧ SmallSupport n j Y ∧ ChainIn Y c ∧ IsCycle c}
  let S := fun j => (A X j).map (B j).mkQ
  ∀ k t, d = 2*k+(t+1) →
    FiniteDimensional ℚ (S k) ∧ finrank ℚ (S k) ≤ finrank ℚ (S (k+(t+1)))

lemma reflect_of_rank {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N]
    (A B V : Submodule ℚ M) (C D : Submodule ℚ N) (f : M →ₗ[ℚ] N)
    (ba : B ≤ A) (av : A ≤ V)
    (well : ∀ v ∈ B, f v ∈ D) (inj : ∀ v ∈ V, f v ∈ D → v ∈ B)
    (forward : ∀ v ∈ A, f v ∈ C)
    (finite : FiniteDimensional ℚ (C.map D.mkQ))
    (bound : finrank ℚ (C.map D.mkQ) ≤ finrank ℚ (A.map B.mkQ))
    (x : M) (hx : x ∈ V) (hfx : f x ∈ C) : x ∈ A := by
  let q := B.mapQ D f (show B ≤ D.comap f from fun {_} h => well _ h)
  let g := q.domRestrict (A.map B.mkQ)
  have ev (y : M) : q (B.mkQ y) = D.mkQ (f y) := rfl
  have incl : g.range ≤ C.map D.mkQ := by
    rintro _ ⟨⟨u,hu⟩,rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨f y, forward y hy, rfl⟩
  have mono : Function.Injective g := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ h
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hv
    change D.mkQ (f y) = D.mkQ (f z) at h
    apply Subtype.ext
    apply (Submodule.Quotient.eq B).mpr
    apply inj _ (V.sub_mem (av hy) (av hz))
    rw [map_sub]
    exact (Submodule.Quotient.eq D).mp h
  have onto : g.range = C.map D.mkQ := by
    apply Submodule.eq_of_le_of_finrank_le incl
    rwa [LinearMap.finrank_range_of_inj mono]
  have hit : D.mkQ (f x) ∈ g.range := by
    rw [onto]
    exact Submodule.mem_map.mpr ⟨_, hfx, rfl⟩
  obtain ⟨⟨u, hu⟩, he⟩ := hit
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hu
  have diff : x - y ∈ B := by
    apply inj _ (V.sub_mem hx (av hy))
    rw [map_sub]
    exact (Submodule.Quotient.eq D).mp he.symm
  simpa only [sub_add_cancel] using A.add_mem (ba diff) hy

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1.H3 := by
  intro hard preserve ranks n d X smooth E Z cap A j above le α hα nonzero a ha _ cyc lower
  let B := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | ∃ e, ChainIn X e ∧ boundary (2*j) e = v}
  let V := fun (j : ℕ) => Submodule.span ℚ
    {v : Chain (2*j) E | (∃ e, ChainIn X e ∧ boundary (2*j) e = v) ∨ (ChainIn X v ∧ IsCycle v)}
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  have step : ∀ k t, d = 2*k+(t+1) → ∀ v ∈ V (k+t+1),
      cap (k+t) α v ∈ A X (k+t) → v ∈ A X (k+t+1) := by
    intro k t hd v hv hcap
    have carry : ∀ r, ∀ u ∈ A X (k+r), cut k α r u ∈ A X k := by
      intro r
      induction r with
      | zero => exact fun _ h => h
      | succ r ih =>
        intro u hu
        exact ih _ (preserve n d X smooth (k+r) α hα u hu)
    obtain ⟨well, inj⟩ := hard n d X smooth k t hd α hα nonzero
    obtain ⟨fin, bound⟩ := ranks n d X smooth k t hd
    have ba : B (k+t+1) ≤ A X (k+t+1) := by
      apply Submodule.span_le.mpr
      exact fun _ h => Submodule.subset_span (Or.inl h)
    have av : A X (k+t+1) ≤ V (k+t+1) := by
      apply Submodule.span_le.mpr
      rintro u (h | ⟨Y, sub, _, hu, hc⟩)
      · exact Submodule.subset_span (Or.inl h)
      · exact Submodule.subset_span (Or.inr ⟨fun s hs x => sub (hu s hs x), hc⟩)
    exact reflect_of_rank _ _ _ _ _ (cut k α (t+1)) ba av well inj (carry (t+1))
      fin bound v hv (carry t _ hcap)
  obtain ⟨k, t, hd, hj⟩ : ∃ k t : ℕ, d = 2*k+(t+1) ∧ j = k+t :=
    ⟨d-(j+1), j-(d-(j+1)), by omega, by omega⟩
  subst j
  exact step k t hd a (Submodule.subset_span (Or.inr ⟨ha, cyc⟩)) lower

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1
