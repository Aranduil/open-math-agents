import OMAStatements.S_arxiv_1807_02627
import Mathlib

namespace OMA.P_arxiv_1807_02627
open OMA.S_arxiv_1807_02627

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def comp0 (G : Globular A) : Composition G :=
  fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

theorem cc (G : Globular A) (i : ℕ) (x y z : A) :
    Composes G (comp0 G) i x y z ↔ Matching G i x y ∧ z = x + y - G.boundary true i x :=
  ⟨fun ⟨h, e⟩ => ⟨h, e.symm⟩, fun ⟨h, e⟩ => ⟨h, e.symm⟩⟩

theorem idem (G : Globular A) (ε δ : Bool) (i : ℕ) (x : A) :
    G.boundary ε i (G.boundary δ i x) = G.boundary δ i x := G.above ε δ le_rfl x

theorem bl (G : Globular A) {i j : ℕ} (h : i < j) (ε δ : Bool) (x : A) :
    G.boundary ε i (G.boundary δ j x) = G.boundary ε i x := G.below ε δ h x

theorem ab (G : Globular A) {i j : ℕ} (h : j ≤ i) (ε δ : Bool) (x : A) :
    G.boundary ε i (G.boundary δ j x) = G.boundary δ j x := G.above ε δ h x

theorem composes_unique {G : Globular A} {c : Composition G} {i : ℕ} {x y z z' : A}
    (h1 : Composes G c i x y z) (h2 : Composes G c i x y z') : z = z' := by
  obtain ⟨_, rfl⟩ := h1
  obtain ⟨_, rfl⟩ := h2
  rfl

theorem strict_comp0 (G : Globular A) : Strict G (comp0 G) := by
  refine ⟨fun i x => ?_, fun i x => ?_, fun i x y z hc => ?_, fun i x y z hc => ?_,
    fun ε i j x y z hij hc => ?_, fun i x y z u v h1 h2 => ?_,
    fun i j x y z w a b d hij h1 h2 h3 => ?_, fun i x y z x' y' z' h1 h2 => ?_⟩
  · simp [cc, Matching, idem]
  · simp [cc, Matching, idem]
  · simp only [cc, Matching] at hc
    obtain ⟨h, rfl⟩ := hc
    simp [idem, ← h]
  · simp only [cc] at hc
    obtain ⟨-, rfl⟩ := hc
    simp [idem]
  · simp only [cc, Matching] at hc ⊢
    obtain ⟨h, rfl⟩ := hc
    simp [bl G hij, ab G hij.le, h]
  · simp only [cc, Matching] at h1 h2 ⊢
    obtain ⟨m1, rfl⟩ := h1
    obtain ⟨m2, rfl⟩ := h2
    have hxy : G.boundary true i x = G.boundary false i y := by
      simpa [idem, ← m1] using m2
    refine ⟨x + y - G.boundary true i x, ⟨hxy, rfl⟩, ?_, ?_⟩ <;> simp [idem, m1] <;> abel
  · simp only [cc, Matching] at h1 h2 h3 ⊢
    obtain ⟨m1, rfl⟩ := h1
    obtain ⟨m2, rfl⟩ := h2
    obtain ⟨m3, rfl⟩ := h3
    have hxy : G.boundary true i x = G.boundary true i y := by
      simpa [bl G hij] using congrArg (G.boundary true i) m1
    have hzw : G.boundary false i z = G.boundary false i w := by
      simpa [bl G hij] using congrArg (G.boundary false i) m2
    simp [bl G hij] at m3
    refine ⟨_, _, ⟨?_, rfl⟩, ⟨m3, rfl⟩, ?_, ?_⟩
    · rw [hxy, hzw]; exact m3
    · simp [ab G hij.le, m1, m2, hxy]
    · simp [bl G hij, ab G hij.le, hxy]
      abel
  · simp only [cc, Matching] at h1 h2 ⊢
    obtain ⟨m1, rfl⟩ := h1
    obtain ⟨m2, rfl⟩ := h2
    constructor <;> simp [m1, m2] <;> abel

theorem formula (G : Globular A) (c : Composition G) (hc : Strict G c) :
    ∀ i p, c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  intro i p
  obtain ⟨⟨x, y⟩, h⟩ := p
  have hm := h
  unfold Matching at hm
  dsimp only
  have h0 : Composes G c i x y (c i ⟨(x, y), h⟩) := ⟨h, rfl⟩
  have h3 := hc.add _ _ _ _ _ _ _ (hc.rightUnit i x) (hc.leftUnit i y)
  have h4 := hc.add _ _ _ _ _ _ _ h0 (hc.leftUnit i (G.boundary true i x))
  rw [← hm] at h3
  rw [idem, add_comm y] at h4
  have := composes_unique h4 h3
  exact eq_sub_of_add_eq this

theorem solution_main : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨comp0 G, strict_comp0 G, ?_⟩, fun c hc => formula G c hc, ?_⟩
  · intro c hc
    funext i p
    rw [formula G c hc]
    rfl
  · intro c d hc hd f hf i x y z hcomp
    obtain ⟨h, rfl⟩ := hcomp
    have hm : Matching H i (f x) (f y) := by
      unfold Matching at h ⊢
      rw [← hf, ← hf, h]
    rw [formula G c hc]
    refine ⟨hm, ?_⟩
    rw [formula H d hd]
    dsimp only
    rw [map_sub, map_add, hf]

end OMA.P_arxiv_1807_02627

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main :=
  OMA.P_arxiv_1807_02627.solution_main
