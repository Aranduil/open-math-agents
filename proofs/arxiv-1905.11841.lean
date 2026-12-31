import OMAStatements.S_arxiv_1905_11841

/-!
# Counterexample to Reineke's total linear-slope stability conjecture on E7

Disproves `OMA.S_arxiv_1905_11841.main` using an orientation of the Dynkin quiver `E_7`
(following Marczinzik's refutation of Reineke's linear-slope conjecture) and five finite-dimensional
indecomposable brick representations over `ℂ`, each conjugated so that a critical subrepresentation
is spanned by standard basis prefixes:
1. `(0, 0, 0, 1, 0, 0, 0) ⊆ (0, 0, 1, 1, 0, 0, 0)` (weight `10`)
2. `(0, 0, 0, 0, 1, 1, 0) ⊆ (0, 0, 0, 1, 1, 1, 0)` (weight `10`)
3. `(0, 0, 1, 1, 0, 0, 1) ⊆ (0, 1, 2, 1, 0, 0, 1)` (weight `10`)
4. `(0, 1, 1, 0, 0, 0, 0) ⊆ (1, 2, 2, 1, 1, 0, 1)` (weight `5`)
5. `(1, 1, 1, 1, 1, 0, 0) ⊆ (1, 1, 2, 2, 2, 1, 1)` (weight `2`)

Every endomorphism of each representation is a scalar multiple of the identity, hence each
is indecomposable. The stability inequalities for these five subrepresentations yield a positive
Farkas combination summing identically to `0 < 0`.
-/

open OMA.S_arxiv_1905_11841

private abbrev s0 : Fin 6 → Fin 7 := ![0, 1, 2, 3, 5, 6]
private abbrev t0 : Fin 6 → Fin 7 := ![1, 2, 3, 4, 4, 2]
private abbrev d1 : Fin 7 → ℕ := ![0, 0, 1, 1, 0, 0, 0]
private abbrev b1 : Fin 7 → ℕ := ![0, 0, 0, 1, 0, 0, 0]
private def R1 : Arrows ℂ s0 t0 d1
  | 0 => 0
  | 1 => 0
  | 2 => !![1]
  | 3 => 0
  | 4 => 0
  | 5 => 0

private abbrev d2 : Fin 7 → ℕ := ![0, 0, 0, 1, 1, 1, 0]
private abbrev b2 : Fin 7 → ℕ := ![0, 0, 0, 0, 1, 1, 0]
private def R2 : Arrows ℂ s0 t0 d2
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => !![-1]
  | 4 => !![1]
  | 5 => 0

private abbrev d3 : Fin 7 → ℕ := ![0, 1, 2, 1, 0, 0, 1]
private abbrev b3 : Fin 7 → ℕ := ![0, 0, 1, 1, 0, 0, 1]
private def R3 : Arrows ℂ s0 t0 d3
  | 0 => 0
  | 1 => !![-1; -1]
  | 2 => !![1, 0]
  | 3 => 0
  | 4 => 0
  | 5 => !![1; 0]

private abbrev d4 : Fin 7 → ℕ := ![1, 2, 2, 1, 1, 0, 1]
private abbrev b4 : Fin 7 → ℕ := ![0, 1, 1, 0, 0, 0, 0]
private def R4 : Arrows ℂ s0 t0 d4
  | 0 => !![1; 1]
  | 1 => !![-1, 0; 0, -1]
  | 2 => !![0, 1]
  | 3 => !![1]
  | 4 => 0
  | 5 => !![0; 1]

private abbrev d5 : Fin 7 → ℕ := ![1, 1, 2, 2, 2, 1, 1]
private abbrev b5 : Fin 7 → ℕ := ![1, 1, 1, 1, 1, 0, 0]
private def R5 : Arrows ℂ s0 t0 d5
  | 0 => !![-1]
  | 1 => !![-1; 0]
  | 2 => !![1, 1; 0, -1]
  | 3 => !![1, 0; 0, 1]
  | 4 => !![1; -1]
  | 5 => !![1; -1]

private def rowSum (n : ℕ) (f : Fin n → ℂ) := ∑ i,f i

private lemma singleSum (f : Fin 1 → ℂ) : rowSum 1 f = f 0 := Fin.sum_univ_one f
private lemma pairSum (f : Fin 2 → ℂ) : rowSum 2 f = f 0+f 1 := Fin.sum_univ_two f


private def Gap (w : Fin 7 → ℤ) (d b : Fin 7 → ℕ) :=
  (∑ v, w v * (b v : ℤ)) * (∑ v, (d v : ℤ)) <
    (∑ v, w v * (d v : ℤ)) * (∑ v, (b v : ℤ))

private lemma gap {w : Fin 7 → ℤ} {d : Fin 7 → ℕ} {R : Arrows ℂ s0 t0 d}
    (h : stable R w ↔ indecomposable R) (b : Fin 7 → ℕ) (v : Fin 7) (i : Fin (d v))
    (hb : ∀ u, b u ≤ d u) (h1 : 0 < ∑ u, b u) (h2 : (∑ u, b u) < ∑ u,d u)
    (block : ∀ e (i : Fin (d (t0 e))) (j : Fin (d (s0 e))),
      b (t0 e) ≤ i.val → j.val < b (s0 e) → R e i j = 0)
    (scalar : ∀ E : (u : Fin 7) → Square ℂ (d u),
      (∀ e a j, (rowSum (d (t0 e)) fun k => E (t0 e) a k*R e k j) = rowSum (d (s0 e)) fun k => R e a k*E (s0 e) k j) →
      ∀ u (j k : Fin (d u)), E u j k = if j=k then E v i i else 0) :
    Gap w d b := by
  suffices k : indecomposable R by
    exact (h.mpr k) b hb h1 h2 (fun _ => 1) fun e i j a c => by simp [block e i j a c]
  intro E m l
  have a (u) : E u = E v i i • 1 := by
    ext j k
    rw [scalar E (fun e a l => by simpa only [rowSum,Matrix.mul_apply] using congr_fun (congr_fun (m e) a) l)]
    simp [Matrix.one_apply]
  have r := congr_fun (congr_fun (l v) i) i
  rw [a v] at r
  simp at r
  have e : E v i i*(E v i i-1) = 0 := by linear_combination r
  rw [mul_eq_zero,sub_eq_zero] at e
  exact e.imp (fun u j => by rw [a j,u,zero_smul]) (fun u j => by rw [a j,u,one_smul])

set_option maxHeartbeats 7000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_11841.main) := by
  intro h
  obtain ⟨w,hw⟩ := h ℂ 6 s0 t0 (by unfold dynkin;decide)
  suffices Gap w d1 b1 ∧ Gap w d2 b2 ∧ Gap w d3 b3 ∧ Gap w d4 b4 ∧ Gap w d5 b5 by
    simp [Gap,Fin.sum_univ_succ,d1,d2,d3,d4,d5,b1,b2,b3,b4,b5] at this
    linarith
  refine ⟨gap (hw _ R1 (by decide)) _ 2 ⟨0,by decide⟩ (by decide) (by decide) (by decide) ?_ ?_,
    gap (hw _ R2 (by decide)) _ 3 ⟨0,by decide⟩ (by decide) (by decide) (by decide) ?_ ?_,
    gap (hw _ R3 (by decide)) _ 1 ⟨0,by decide⟩ (by decide) (by decide) (by decide) ?_ ?_,
    gap (hw _ R4 (by decide)) _ 0 ⟨0,by decide⟩ (by decide) (by decide) (by decide) ?_ ?_,
    gap (hw _ R5 (by decide)) _ 0 ⟨0,by decide⟩ (by decide) (by decide) (by decide) ?_ ?_⟩
  all_goals first
    | (intro e i j a b
       fin_cases e <;> fin_cases i <;> fin_cases j <;>
         simp [s0,t0,b1,b2,b3,b4,b5,R3,R4,R5] at a b ⊢)
    | (intro E m
       simp [singleSum,pairSum,Fin.forall_fin_succ,
         s0,t0,d1,d2,d3,d4,d5,R1,R2,R3,R4,R5] at m ⊢
       clear h hw
       grind)
