import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root formalization by @Hennyrick.
-- Primitive test and projective scaling lemmas from #405784, after @William7743.
/-!
# Simultaneous specialization for primitive detection

H1 permits a countable menu of detected simplices. Give each member
its own convergent test sequence. On a nonmeagre set of REAL matrices,
some member must answer its test. The winning member, degree, equation
and infinite set of hits may all depend on the matrix.

H2 is a finite interpolation statement independent of the geometry.
When a finite list separates homogeneous forms after even one complex
projection, the real matrices where separation fails form a meagre set.

If every candidate fails, assign its bad complex projection and sequence.
Each infinite subsequence separates every fixed degree there. Extract
a finite separating sublist. There are only countably many such finite
tests, across all candidates and degrees together, so a real matrix
answering H1 can preserve them all. This rules out any winner.

The geometric existence of the menu is open.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1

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
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  ∀ k : ℕ, d = 2*k+2 →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a, I (k+1) a → (∃ b, ChainIn X b ∧ boundary (2*k) b = cap k α a) →
  ∀ F : Chain (2*(k+1)) E →ₗ[ℚ] ℚ,
    (∀ e, ChainIn X e → F (boundary (2*(k+1)) e) = 0) →
    F a ≠ 0 →
    ∀ ψ : Chain (2*(k+1)) E →ₗ[ℚ] ℚ, (∀ c, IsCycle c → ψ c = F c) →
      ∃ s : ℕ → Simplex (2*(k+1)) E,
        (∀ i, (∀ t, s i t ∈ X) ∧ ψ (Finsupp.single (s i) 1) ≠ 0) ∧
        ∀ (t : ℕ → ℕ → BarySimplex (2*(k+1))) (x : ℕ → BarySimplex (2*(k+1))),
          (∀ i, Tendsto (t i) atTop (𝓝 (x i))) →
          ∀ z : ℕ → ℕ → Fin (n+1) → ℂ,
            (∀ i a, z i a ≠ 0 ∧ projPt (z i a) = s i (t i a)) →
            ¬ IsMeagre {A : Fin ((k+1)+2) × Fin (n+1) → ℝ |
              ∃ (i d : ℕ) (P : MvPolynomial (Fin ((k+1)+2)) ℂ),
                P ≠ 0 ∧ P.IsHomogeneous d ∧ Set.Infinite {a |
                  MvPolynomial.eval (fun j => ∑ l, (A (j,l) : ℂ) * z i a l) P = 0}}

def H2 : Prop :=
  ∀ (n m d : ℕ) (z : ℕ → Fin n → ℂ) (S : Finset ℕ)
    (L : Fin m → Fin n → ℂ),
    (∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous d →
      (∀ a ∈ S, MvPolynomial.eval (fun j => ∑ l, L j l * z a l) P = 0) → P = 0) →
    IsMeagre {A : Fin m × Fin n → ℝ | ∃ P : MvPolynomial (Fin m) ℂ,
      P ≠ 0 ∧ P.IsHomogeneous d ∧
        ∀ a ∈ S, MvPolynomial.eval (fun j => ∑ l, (A (j,l) : ℂ) * z a l) P = 0}

/-- Finite-dimensional extraction inside an arbitrary set of indices. -/
lemma finite_rows {m : ℕ} (d : ℕ) (v : ℕ → Fin m → ℂ) (T : Set ℕ)
    (h : ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous d →
      (∀ a ∈ T, MvPolynomial.eval (v a) P = 0) → P = 0) :
    ∃ S : Finset ℕ, (↑S : Set ℕ) ⊆ T ∧
      ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous d →
        (∀ a ∈ S, MvPolynomial.eval (v a) P = 0) → P = 0 := by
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
  intro P hp hv
  apply h P hp
  intro a ha
  have hins : (↑(insert a S) : Set ℕ) ⊆ T := by
    rw [Finset.coe_insert]
    exact insert_subset ha hS
  have le : K (insert a S) ≤ K S := fun _ hQ b hb => hQ b (Finset.mem_insert_of_mem hb)
  have eq : K (insert a S) = K S := Submodule.eq_of_le_of_finrank_le le (by
    rw [hmin]
    exact Nat.find_min' ex ⟨insert a S, hins, rfl⟩)
  have mem : (⟨P,hp⟩ : V) ∈ K (insert a S) := by rw [eq]; exact hv
  exact mem a (Finset.mem_insert_self _ _)

/-- A sequence in general position at one complex projection remains
in general position at all real projections outside a meagre set. -/
lemma exceptional (spec : H2) {n m : ℕ} (z : ℕ → Fin n → ℂ)
    (L : Fin m → Fin n → ℂ)
    (bad : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ), P ≠ 0 → P.IsHomogeneous d →
      ¬ Set.Infinite {a | MvPolynomial.eval (fun j => ∑ l, L j l * z a l) P = 0}) :
    IsMeagre {A : Fin m × Fin n → ℝ | ∃ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 ∧ P.IsHomogeneous d ∧ Set.Infinite {a |
        MvPolynomial.eval (fun j => ∑ l, (A (j,l) : ℂ) * z a l) P = 0}} := by
  let v := fun a j => ∑ l, L j l * z a l
  let test (d : ℕ) (S : Finset ℕ) := ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous d →
    (∀ a ∈ S, MvPolynomial.eval (v a) P = 0) → P = 0
  let E (d : ℕ) (S : Finset ℕ) := {A : Fin m × Fin n → ℝ | test d S ∧
    ∃ P : MvPolynomial (Fin m) ℂ, P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ a ∈ S, MvPolynomial.eval (fun j => ∑ l, (A (j,l) : ℂ) * z a l) P = 0}
  have small (d : ℕ) (S : Finset ℕ) : IsMeagre (E d S) := by
    by_cases ht : test d S
    · exact (spec n m d z S L ht).mono fun _ h => h.2
    · have empty : E d S = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => ht h.1)
      rw [empty]
      simp [IsMeagre]
  refine (isMeagre_iUnion fun d => isMeagre_iUnion (small d)).mono ?_
  rintro A ⟨d,P,np,hp,hits⟩
  let T := {a | MvPolynomial.eval (fun j => ∑ l, (A (j,l) : ℂ) * z a l) P = 0}
  have separates (Q : MvPolynomial (Fin m) ℂ) (hq : Q.IsHomogeneous d)
      (hv : ∀ a ∈ T, MvPolynomial.eval (v a) Q = 0) : Q = 0 := by
    by_contra nq
    exact bad d Q nq hq (hits.mono fun a ha => hv a ha)
  obtain ⟨S,hS,hsep⟩ := finite_rows d v T separates
  exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨S,hsep,P,np,hp,fun _ ha => hS ha⟩⟩

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro menu spec n d X hX E Z cap I cut k hk α hz hα a ha hc F hb hn ψ hψ
  obtain ⟨s,hs,rich⟩ := menu n d X hX k hk α hz hα a ha hc F hb hn ψ hψ
  by_contra fail
  have challenge (i : ℕ) :
      ∃ (L : Fin ((k+1)+2) → Fin (n+1) → ℂ)
        (t : ℕ → BarySimplex (2*(k+1))) (x : BarySimplex (2*(k+1))),
      Tendsto t atTop (𝓝 x) ∧
      ¬ ∃ (e : ℕ) (P : MvPolynomial (Fin ((k+1)+2)) ℂ),
          P ≠ 0 ∧ P.IsHomogeneous e ∧ Set.Infinite {a |
            ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w = s i (t a) →
              MvPolynomial.eval (fun j => ∑ l, L j l * w l) P = 0} := by
    by_contra none
    apply fail
    refine ⟨s i, (hs i).1, (hs i).2, ?_⟩
    intro L t x ht
    by_contra no
    exact none ⟨L,t,x,ht,no⟩
  choose L t x ht bad using challenge
  have lifts (i a : ℕ) : ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = s i (t i a) := by
    obtain ⟨_,_,he⟩ := hX.1
    obtain ⟨z,nz,eq,_⟩ := (he _).mp ((hs i).1 (t i a))
    exact ⟨z,nz,eq⟩
  choose z lz using lifts
  apply rich t x ht z lz
  have avoid (i e : ℕ) (P : MvPolynomial (Fin ((k+1)+2)) ℂ) (np : P ≠ 0)
      (hp : P.IsHomogeneous e) :
      ¬ Set.Infinite {a | MvPolynomial.eval (fun j => ∑ l, L i j l * z i a l) P = 0} := by
    intro hit
    apply bad i
    refine ⟨e,P,np,hp,hit.mono ?_⟩
    intro b he w nw ew
    obtain ⟨r,_,hr⟩ := OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1.same_line nw (lz i b).1 (ew.trans (lz i b).2.symm)
    have eq : (fun j => ∑ l, L i j l * w l) =
        r • (fun j => ∑ l, L i j l * z i b l) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by rw [hr l]; ring)
    change MvPolynomial.eval (fun j => ∑ l, L i j l * z i b l) P = 0 at he
    rw [eq, OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1.eval_smul hp, he, mul_zero]
  exact (isMeagre_iUnion fun i => exceptional spec (z i) (L i) (avoid i)).mono
    (fun _ h => mem_iUnion.mpr h)

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
