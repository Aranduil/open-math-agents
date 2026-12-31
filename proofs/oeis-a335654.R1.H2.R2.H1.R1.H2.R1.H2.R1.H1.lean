import OMAReductions.R_oeis_a335654_R1_H2_R2_H1_R1_H2_R1_H2_R1

namespace OMA.A335654Range1200

private def Supports (m d : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ 2 ∣ x ∧ 2 ∣ y ∧
    x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ z ^ 2 = d ^ 2 + x ^ 2 + y ^ 2

private def divisors (m : ℕ) : List ℕ :=
  ((List.range' 1 m.sqrt).filter fun i => m % i == 0).flatMap fun i => [i, m / i]

private theorem covered {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) : d ∈ divisors m := by
  obtain ⟨e, rfl⟩ := hd
  have hp : 0 < d := Nat.pos_of_mul_pos_right hm
  have hq : 0 < e := Nat.pos_of_mul_pos_left hm
  unfold divisors
  rw [List.mem_flatMap]
  rcases le_total d e with h | h
  · have hs : d ≤ (d * e).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left d h)
    refine ⟨d, List.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
    · rw [List.mem_range']
      exact ⟨d - 1, by omega, by omega⟩
    · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_right d e))
  · have hs : e ≤ (d * e).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_right e h)
    refine ⟨e, List.mem_filter.mpr ⟨?_, ?_⟩, by simp [Nat.mul_div_cancel _ hq]⟩
    · rw [List.mem_range']
      exact ⟨e - 1, by omega, by omega⟩
    · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_left e d))

private def detects (m d : ℕ) : Bool :=
  let ds := divisors m
  let legs := ds.filter fun i => decide (2 ∣ i)
  legs.any fun x => legs.any fun y =>
    decide (x < y) && ds.any fun z => z * z == d * d + x * x + y * y

private lemma detect {m d : ℕ} (hm : 0 < m) (h : Supports m d) : detects m d = true := by
  obtain ⟨x, y, z, _, hxy, hx, hy, dx, dy, dz, he⟩ := h
  simp only [detects, List.any_eq_true, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq]
  exact ⟨x, ⟨covered hm dx, hx⟩, y, ⟨covered hm dy, hy⟩, hxy, z, covered hm dz,
    by simpa only [sq] using he⟩

private def test (t : ℕ) : Bool :=
  let m := 6 * t
  decide (9 ∣ m) || !detects m 1 || !detects m 3

private theorem checked0 : (List.range' 101 25).all test = true := by decide +kernel
private theorem checked1 : (List.range' 126 25).all test = true := by decide +kernel
private theorem checked2 : (List.range' 151 25).all test = true := by decide +kernel
private theorem checked3 : (List.range' 176 25).all test = true := by decide +kernel

private lemma verified (t : ℕ) (hlo : 101 ≤ t) (hhi : t ≤ 200) : test t = true := by
  by_cases h0 : t < 126
  · exact List.all_eq_true.mp checked0 t (by rw [List.mem_range']; exact ⟨t - 101, by omega, by omega⟩)
  by_cases h1 : t < 151
  · exact List.all_eq_true.mp checked1 t (by rw [List.mem_range']; exact ⟨t - 126, by omega, by omega⟩)
  by_cases h2 : t < 176
  · exact List.all_eq_true.mp checked2 t (by rw [List.mem_range']; exact ⟨t - 151, by omega, by omega⟩)
  exact List.all_eq_true.mp checked3 t (by rw [List.mem_range']; exact ⟨t - 176, by omega, by omega⟩)

end OMA.A335654Range1200

theorem OMA.solution : OMA.R_oeis_a335654_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro m w z p q hlo hhi hm h3 h9 hw _ _ _ _ _ _ hwit hz _ _ _ _ _ hzit
  obtain ⟨u, v, hu, huv, he, hf, du, dv, eqw⟩ := hwit
  obtain ⟨x, y, hx, hxy, he', hf', dx, dy, eqz⟩ := hzit
  have h2 : 2 ∣ m := he'.trans dx
  have h6 : 6 ∣ m := by omega
  have ht := OMA.A335654Range1200.verified (m / 6) (by omega) (by omega)
  simp only [OMA.A335654Range1200.test, show 6 * (m / 6) = m by omega, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at ht
  have hd1 := OMA.A335654Range1200.detect hm ⟨x, y, z, hx, hxy, he', hf', dx, dy, hz, eqz⟩
  have hd3 := OMA.A335654Range1200.detect hm ⟨u, v, w, hu, huv, he, hf, du, dv, hw, eqw⟩
  rcases ht with (h | h) | h
  · exact (h9 h).elim
  · exact (Bool.false_ne_true (h.symm.trans hd1)).elim
  · exact (Bool.false_ne_true (h.symm.trans hd3)).elim
