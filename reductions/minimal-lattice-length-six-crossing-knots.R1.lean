import OMAStatements.S_minimal_lattice_length_six_crossing_knots

/-!
# Reduction of `minimal-lattice-length-six-crossing-knots` to a single length

`main` quantifies over every `n ≤ 38`. Lattice polygons have even length, so the odd lengths are empty, and the
remaining lengths collapse to one: if every lattice polygon can be lengthened by two steps without changing its knot
type, then a polygon of length `n ≤ 38` with the knot type of `6_1`, `6_2` or `6_3` would give one of length exactly
`38`. `H1` below is that lengthening statement, `H2` is the case `n = 38`; each becomes its own step once this file
is accepted.

The parity fact used here is proved, not assumed: a lattice step flips the parity of the sum of the coordinates, and
summing around the closed polygon gives `Even n`.
-/


namespace OMA.R_minimal_lattice_length_six_crossing_knots_R1

open OMA.S_minimal_lattice_length_six_crossing_knots

lemma chi_abs (a : ℤ) : ((|a| : ℤ) : ZMod 2) = (a : ZMod 2) := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, Int.cast_neg]
    exact CharTwo.neg_eq _

/-- A lattice step flips the parity of the sum of the coordinates. -/
lemma chi_step {x y : Fin 3 → ℤ} (h : Adjacent x y) : (∑ k, (y k : ZMod 2)) = (∑ k, (x k : ZMod 2)) + 1 := by
  have h1 : ((∑ k, |x k - y k| : ℤ) : ZMod 2) = 1 := by rw [h]; norm_num
  rw [Int.cast_sum] at h1
  simp only [chi_abs] at h1
  have h2 : ((∑ k, (x k - y k) : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_sum] at ⊢
    simpa using h1
  rw [Int.cast_sum] at h2
  simp only [Int.cast_sub] at h2
  have h5 : (∑ k, (x k : ZMod 2)) + (∑ k, (y k : ZMod 2)) = 1 := by
    rw [← Finset.sum_add_distrib, ← h2]
    exact Finset.sum_congr rfl (fun k _ => (CharTwo.sub_eq_add _ _).symm)
  have h6 : (∑ k, (y k : ZMod 2)) = 1 - ∑ k, (x k : ZMod 2) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact h5
  rw [h6, CharTwo.sub_eq_add, add_comm]

/-- The length of a lattice polygon is even. -/
lemma even_of_mem_polygons {n : ℕ} {w : Fin n → Fin 3 → ℤ} (hw : w ∈ polygons n) : Even n := by
  have hstep : ∀ i : Fin n, (∑ k, (w (finRotate n i) k : ZMod 2)) = (∑ k, (w i k : ZMod 2)) + 1 := fun i => chi_step (hw.2.2.2 i)
  have hone : ∀ i : Fin n, ((∑ k, (w (finRotate n i) k : ZMod 2)) - (∑ k, (w i k : ZMod 2))) = 1 := fun i => by
    rw [hstep i]; abel
  have hsum1 : (∑ i : Fin n, ((∑ k, (w (finRotate n i) k : ZMod 2)) - (∑ k, (w i k : ZMod 2)))) = ∑ _i : Fin n, (1 : ZMod 2) :=
    Finset.sum_congr rfl (fun i _ => hone i)
  have hsum2 : (∑ _i : Fin n, (1 : ZMod 2)) = ((n : ℕ) : ZMod 2) := by simp
  have hzero : (∑ i : Fin n, ((∑ k, (w (finRotate n i) k : ZMod 2)) - (∑ k, (w i k : ZMod 2)))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate n) (fun i => (∑ k, (w i k : ZMod 2))), sub_self]
  have hn0 : ((n : ℕ) : ZMod 2) = 0 := by
    rw [← hsum2, ← hsum1]
    exact hzero
  have hdvd : (2 : ℤ) ∣ (n : ℤ) := by
    have h : ((n : ℤ) : ZMod 2) = 0 := by simpa using hn0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 2).mp h
  exact even_iff_two_dvd.mpr (by exact_mod_cast hdvd)

/-! ### The reduction -/

/-- Every lattice polygon can be lengthened by two steps without changing its knot type. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin 3 → ℤ), w ∈ polygons n →
    ∀ (m : ℕ) (K : Fin m → Fin 3 → ℤ), HasType w K →
      ∃ w' : Fin (n + 2) → Fin 3 → ℤ, w' ∈ polygons (n + 2) ∧ HasType w' K

/-- No polygon of length `38` is a six-crossing knot. -/
def H2 : Prop :=
  ∀ (w : Fin 38 → Fin 3 → ℤ), w ∈ polygons 38 →
    ¬ HasType w knot61 ∧ ¬ HasType w knot62 ∧ ¬ HasType w knot63

lemma iterate (h1 : H1) :
    ∀ (k n : ℕ) (w : Fin n → Fin 3 → ℤ) (m : ℕ) (K : Fin m → Fin 3 → ℤ),
      w ∈ polygons n → HasType w K → n + 2 * k = 38 →
      ∃ w' : Fin 38 → Fin 3 → ℤ, w' ∈ polygons 38 ∧ HasType w' K := by
  intro k
  induction k with
  | zero =>
    intro n w m K hw hK hEq
    have hn : n = 38 := by omega
    subst hn
    exact ⟨w, hw, hK⟩
  | succ k ih =>
    intro n w m K hw hK hEq
    obtain ⟨w2, hw2, hK2⟩ := h1 n w hw m K hK
    exact ih (n + 2) w2 m K hw2 hK2 (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_minimal_lattice_length_six_crossing_knots.main := by
  intro h1 h2 n w hw hn
  have hEven : Even n := even_of_mem_polygons hw
  have hk : n + 2 * ((38 - n) / 2) = 38 := by
    have hsub : Even (38 - n) := by
      rcases hEven with ⟨t, ht⟩
      exact ⟨19 - t, by omega⟩
    have hdvd : 2 ∣ 38 - n := even_iff_two_dvd.mp hsub
    have hmul : 2 * ((38 - n) / 2) = 38 - n := Nat.mul_div_cancel' hdvd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hH
    obtain ⟨w', hw', hK'⟩ := iterate h1 ((38 - n) / 2) n w 49 knot61 hw hH hk
    exact (h2 w' hw').1 hK'
  · intro hH
    obtain ⟨w', hw', hK'⟩ := iterate h1 ((38 - n) / 2) n w 38 knot62 hw hH hk
    exact (h2 w' hw').2.1 hK'
  · intro hH
    obtain ⟨w', hw', hK'⟩ := iterate h1 ((38 - n) / 2) n w 38 knot63 hw hH hk
    exact (h2 w' hw').2.2 hK'

end OMA.R_minimal_lattice_length_six_crossing_knots_R1
