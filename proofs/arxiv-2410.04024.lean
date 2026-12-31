import OMAStatements.S_arxiv_2410_04024
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace PaleyCounter
open OMA.S_arxiv_2410_04024
instance : Fact (Nat.Prime 31) := ⟨by decide⟩
instance : Fact (∀ r : ZMod 31, r ^ 2 ≠ (-1 : ZMod 31) + 0 * r) :=
  ⟨by decide +kernel⟩
abbrev F := QuadraticAlgebra (ZMod 31) (-1) 0
instance : Fintype F :=
  Fintype.ofEquiv (ZMod 31 × ZMod 31) (QuadraticAlgebra.equivProd (-1) 0).symm
def vertex : Fin 17 → F := ![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨10, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨24, 0⟩, ⟨28, 0⟩, ⟨29, 0⟩, ⟨30, 0⟩, ⟨0, 1⟩, ⟨0, 30⟩]
def C : Finset F := Finset.univ.image vertex
def root (i j : Fin 17) : F :=
  let k : ℕ := ![![0, 930, 713, 20, 651, 868, 527, 27, 837, 17, 28, 21, 620, 23, 30, 151, 864],
    ![30, 0, 930, 713, 26, 496, 868, 558, 27, 589, 17, 16, 29, 620, 23, 701, 298],
    ![23, 30, 0, 930, 775, 651, 496, 24, 558, 682, 589, 28, 25, 29, 620, 277, 742],
    ![620, 23, 30, 0, 899, 26, 651, 22, 24, 744, 682, 17, 806, 25, 29, 327, 668],
    ![21, 806, 25, 29, 0, 713, 20, 496, 868, 558, 27, 18, 17, 28, 16, 946, 47],
    ![28, 16, 21, 806, 23, 0, 930, 26, 651, 22, 24, 27, 682, 589, 17, 204, 793],
    ![17, 28, 16, 21, 620, 30, 0, 775, 26, 19, 22, 558, 744, 682, 589, 764, 237],
    ![837, 18, 744, 682, 16, 806, 25, 0, 930, 26, 651, 868, 24, 558, 27, 834, 183],
    ![27, 837, 18, 744, 28, 21, 806, 30, 0, 775, 26, 496, 22, 24, 558, 894, 119],
    ![527, 19, 22, 24, 18, 682, 589, 806, 25, 0, 930, 20, 651, 496, 868, 644, 365],
    ![868, 527, 19, 22, 837, 744, 682, 21, 806, 30, 0, 713, 26, 651, 496, 428, 583],
    ![651, 496, 868, 527, 558, 837, 18, 28, 16, 620, 23, 0, 899, 775, 26, 526, 495],
    ![20, 899, 775, 26, 527, 22, 24, 744, 682, 21, 806, 29, 0, 930, 713, 455, 548],
    ![713, 20, 899, 775, 868, 19, 22, 18, 744, 16, 21, 25, 30, 0, 930, 85, 922],
    ![930, 713, 20, 899, 496, 527, 19, 837, 18, 28, 16, 806, 23, 30, 0, 611, 394],
    ![864, 394, 922, 548, 495, 583, 365, 119, 183, 237, 793, 47, 668, 742, 298, 0, 960],
    ![151, 611, 85, 455, 526, 428, 644, 894, 834, 764, 204, 946, 327, 277, 701, 61, 0]] i j
  ⟨(k % 31 : ℕ), (k / 31 : ℕ)⟩
set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma root_spec (i j : Fin 17) : vertex i - vertex j = root i j * root i j := by
  revert j
  fin_cases i <;> decide +kernel
lemma vertex_injective : Function.Injective vertex := by decide +kernel
lemma C_card : C.card = 17 := by
  rw [C, Finset.card_image_of_injective _ vertex_injective]
  decide
lemma F_card : Fintype.card F = 31 ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 31) 0)]
  norm_num
lemma C_clique : (paley F).IsClique (C : Set F) := by
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨hxy, Or.inl ⟨root i j, root_spec i j⟩⟩

def blocker (a b : ZMod 31) : Fin 17 :=
  ![![0, 0, 3, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 3, 0],
    ![0, 4, 5, 3, 0, 0, 0, 3, 0, 3, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 3, 5, 4],
    ![0, 4, 4, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 4, 4],
    ![0, 4, 0, 1, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0, 4],
    ![15, 0, 1, 2, 3, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 3, 2, 1, 0],
    ![15, 0, 0, 0, 7, 2, 0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 0, 0, 0, 2, 7, 0, 0, 0],
    ![15, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 3, 2, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 5, 3, 1, 0, 0, 1, 3, 5, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1],
    ![15, 0, 0, 0, 1, 0, 1, 2, 3, 0, 2, 0, 0, 4, 0, 1, 1, 0, 4, 0, 0, 2, 0, 3, 2, 1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 0, 1, 1, 6, 0, 0, 0, 0, 6, 1, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 1],
    ![0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 1, 0, 2, 0, 2],
    ![15, 0, 1, 0, 0, 0, 1, 0, 0, 1, 2, 3, 0, 0, 1, 1, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 1, 0],
    ![15, 0, 0, 0, 1, 1, 2, 1, 0, 2, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0],
    ![15, 0, 1, 0, 0, 2, 3, 2, 1, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 3, 1, 2, 3, 2, 0, 0, 1, 0],
    ![15, 0, 2, 1, 0, 3, 0, 3, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 3, 0, 3, 0, 1, 2, 0],
    ![0, 1, 0, 0, 0, 4, 0, 0, 1, 0, 0, 2, 1, 0, 2, 2, 2, 2, 0, 1, 2, 0, 0, 1, 0, 0, 4, 0, 0, 0, 1],
    ![0, 2, 0, 0, 0, 4, 0, 0, 2, 0, 0, 3, 2, 0, 3, 3, 3, 3, 0, 2, 3, 0, 0, 2, 0, 0, 4, 0, 0, 0, 2],
    ![15, 0, 1, 1, 0, 5, 0, 1, 0, 0, 0, 5, 0, 0, 4, 4, 4, 4, 0, 0, 5, 0, 0, 0, 1, 0, 5, 0, 1, 1, 0],
    ![15, 0, 2, 0, 0, 4, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 4, 0, 0, 2, 0],
    ![15, 0, 0, 0, 1, 6, 2, 3, 0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 2, 0, 3, 2, 6, 1, 0, 0, 0],
    ![15, 0, 1, 0, 0, 0, 3, 0, 0, 3, 1, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 1, 3, 0, 0, 3, 0, 0, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 1, 0, 1, 0, 1, 0, 1],
    ![0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 0, 0, 0, 1, 2, 0, 2],
    ![15, 0, 0, 0, 2, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 1, 0, 1, 1, 1, 0, 2, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 1, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1],
    ![15, 0, 1, 1, 0, 0, 1, 0, 3, 0, 0, 1, 2, 5, 0, 0, 0, 0, 5, 2, 1, 0, 0, 3, 0, 1, 0, 0, 1, 1, 0],
    ![15, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 3, 4, 1, 1, 1, 1, 4, 3, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![15, 0, 1, 1, 2, 2, 0, 0, 1, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0],
    ![0, 1, 0, 2, 3, 0, 1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 1, 0, 3, 2, 0, 1],
    ![0, 2, 1, 0, 5, 0, 2, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 2, 0, 5, 0, 1, 2],
    ![0, 3, 2, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 2, 3]] a b
def baseSquares : Finset (ZMod 31) := {0, 1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28}
lemma base_square_mem : ∀ a : ZMod 31, a * a ∈ baseSquares := by
  decide +kernel
lemma not_square_of_not_mem {a : ZMod 31} (ha : a ∉ baseSquares) : ¬ IsSquare a := by
  rintro ⟨r,hr⟩
  apply ha
  rw [hr]
  exact base_square_mem r
set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 16000000 in
lemma exclusion (a b : ZMod 31) :
    (⟨a,b⟩ : F) ∈ C ∨
      ¬ IsSquare (QuadraticAlgebra.norm ((⟨a,b⟩ : F) - vertex (blocker a b))) := by
  have hb : ∀ a b : ZMod 31,
      (⟨a,b⟩ : F) ∈ C ∨
        QuadraticAlgebra.norm ((⟨a,b⟩ : F) - vertex (blocker a b)) ∉ baseSquares := by
    intro a
    revert b
    fin_cases a <;> decide +kernel
  exact (hb a b).imp id not_square_of_not_mem
def scalarRoot (a : ZMod 31) : F :=
  let k : ℕ := ![0, 30, 23, 620, 29, 25, 806, 21, 16, 28, 17, 589, 682, 744, 18, 837, 27, 558, 24, 22, 19, 527, 868, 496, 651, 26, 775, 899, 20, 713, 930] a
  ⟨(k % 31 : ℕ), (k / 31 : ℕ)⟩
lemma scalarRoot_spec : ∀ a : ZMod 31, (⟨a,0⟩ : F) = scalarRoot a * scalarRoot a := by
  decide +kernel
lemma scalar_square (a : ZMod 31) : IsSquare (⟨a,0⟩ : F) :=
  ⟨scalarRoot a, scalarRoot_spec a⟩
lemma square_norm {z : F} (h : IsSquare z) : IsSquare (QuadraticAlgebra.norm z) :=
  IsSquare.map (QuadraticAlgebra.norm : F →* ZMod 31) h
lemma norm_reverse (x y : F) :
    QuadraticAlgebra.norm (y-x) = QuadraticAlgebra.norm (x-y) := by
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub]
  ring
lemma nonadj (x y : F) (h : ¬ IsSquare (QuadraticAlgebra.norm (x-y))) :
    ¬ (paley F).Adj x y := by
  rintro ⟨_, hxy | hyx⟩
  · exact h (square_norm hxy)
  · exact h (by simpa only [norm_reverse] using square_norm hyx)
lemma C_maximal : IsMaxlClique (paley F) C := by
  refine ⟨C_clique, ?_⟩
  intro D hD hCD
  apply Finset.Subset.antisymm hCD
  intro z hzD
  by_contra hzC
  obtain ⟨a,b⟩ := z
  have hc := (exclusion a b).resolve_left hzC
  have hv : vertex (blocker a b) ∈ C := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hne : (⟨a,b⟩ : F) ≠ vertex (blocker a b) := by
    intro heq
    exact hzC (heq.symm ▸ hv)
  exact nonadj _ _ hc (hD hzD (hCD hv) hne)
def line : Finset F := Finset.univ.image (fun a : ZMod 31 => (⟨a,0⟩ : F))
lemma line_card : line.card = 31 := by
  rw [line, Finset.card_image_of_injective _]
  · simp
  · intro a b h
    exact congrArg QuadraticAlgebra.re h
lemma line_clique : (paley F).IsClique (line : Set F) := by
  intro x hx y hy hxy
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨hxy, Or.inl ?_⟩
  convert scalar_square (a-b) using 1 <;> congr 1
lemma second_lower : 17 ≤ secondMaxlSize (paley F) := by
  classical
  obtain ⟨D,hD⟩ := (paley F).maximumClique_exists
  have hbig : 31 ≤ D.card := by simpa only [line_card] using hD.maximum line line_clique
  have hmax : IsMaxlClique (paley F) D := by
    refine ⟨hD.isClique, ?_⟩
    intro E hE hDE
    exact Finset.eq_of_subset_of_card_le hDE (hD.maximum E hE)
  apply le_csSup
  · refine ⟨Fintype.card F, ?_⟩
    rintro s ⟨E,_,rfl,_⟩
    exact Finset.card_le_univ E
  · exact ⟨C,C_maximal,C_card,D,hmax,by omega⟩
end PaleyCounter
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04024.main) := by
  intro h
  have hs := (h 31 PaleyCounter.F PaleyCounter.F_card (by decide) (by decide)).1
  have hle := PaleyCounter.second_lower
  norm_num [OMA.S_arxiv_2410_04024.conjSize] at hs
  omega
