import OMAReductions.R_oeis_a335654_R1_H2_R2_H1_R1_H2_R1

/-!
OEIS A335654 (https://oeis.org/A335654), the branch with exactly
one factor of three. Consider quadruples with specified leg 1 or 3,
the two remaining legs distinct and even, and all entries dividing m.

Below 2730, only four multiples of 3 not divisible by 9 support the
first configuration. None of these supports the second. At 2730
both occur. This argument needs no conditions on prime divisors
of the two hypotenuses or their residue classes.
-/

namespace QuadrupleBound

/-- The specified leg is d. The other legs are x and y. -/
def Supports (m d : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ 2 ∣ x ∧ 2 ∣ y ∧
    x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ z^2 = d^2+x^2+y^2

private def divisors (m : ℕ) : List ℕ :=
  ((List.range' 1 m.sqrt).filter fun i => m % i == 0).flatMap fun i => [i, m/i]

private theorem covered {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) : d ∈ divisors m := by
  obtain ⟨e, rfl⟩ := hd
  have hp : 0 < d := Nat.pos_of_mul_pos_right hm
  have hq : 0 < e := Nat.pos_of_mul_pos_left hm
  unfold divisors
  rw [List.mem_flatMap]
  rcases le_total d e with h | h
  · have hs : d ≤ (d*e).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left d h)
    refine ⟨d, List.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
    · rw [List.mem_range']
      exact ⟨d-1, by omega, by omega⟩
    · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_right d e))
  · have hs : e ≤ (d*e).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_right e h)
    refine ⟨e, List.mem_filter.mpr ⟨?_, ?_⟩, by simp [Nat.mul_div_cancel _ hq]⟩
    · rw [List.mem_range']
      exact ⟨e-1, by omega, by omega⟩
    · exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (dvd_mul_left e d))

private def detects (m d : ℕ) : Bool :=
  let ds := divisors m
  let legs := ds.filter fun i => decide (2 ∣ i)
  legs.any fun x => legs.any fun y =>
    decide (x < y) && ds.any fun z => z*z == d*d+x*x+y*y

private lemma detect {m d : ℕ} (hm : 0 < m) (h : Supports m d) : detects m d = true := by
  obtain ⟨x,y,z,_,hxy,hx,hy,dx,dy,dz,he⟩ := h
  simp only [detects, List.any_eq_true, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq]
  exact ⟨x, ⟨covered hm dx,hx⟩, y, ⟨covered hm dy,hy⟩, hxy, z, covered hm dz,
    by simpa only [sq] using he⟩

private def test (i : ℕ) : Bool :=
  let m := 6*(i+1)
  decide (9 ∣ m) || !detects m 1 ||
    (decide (m = 1056 ∨ m = 1938 ∨ m = 2112 ∨ m = 2550) && !detects m 3)

private theorem checked0 : (List.range' 0 32).all test = true := by decide +kernel

private theorem checked32 : (List.range' 32 32).all test = true := by decide +kernel

private theorem checked64 : (List.range' 64 32).all test = true := by decide +kernel

private theorem checked96 : (List.range' 96 32).all test = true := by decide +kernel

private theorem checked128 : (List.range' 128 32).all test = true := by decide +kernel

private theorem checked160 : (List.range' 160 32).all test = true := by decide +kernel

private theorem checked192 : (List.range' 192 32).all test = true := by decide +kernel

private theorem checked224 : (List.range' 224 32).all test = true := by decide +kernel

private theorem checked256 : (List.range' 256 32).all test = true := by decide +kernel

private theorem checked288 : (List.range' 288 32).all test = true := by decide +kernel

private theorem checked320 : (List.range' 320 32).all test = true := by decide +kernel

private theorem checked352 : (List.range' 352 32).all test = true := by decide +kernel

private theorem checked384 : (List.range' 384 32).all test = true := by decide +kernel

private theorem checked416 : (List.range' 416 32).all test = true := by decide +kernel

private theorem checked448 : (List.range' 448 6).all test = true := by decide +kernel

private lemma verified (i : ℕ) (hi : i < 454) : test i = true := by
  by_cases h0 : i < 32
  · exact List.all_eq_true.mp checked0 i (by rw [List.mem_range']; exact ⟨i-0, by omega, by omega⟩)
  by_cases h32 : i < 64
  · exact List.all_eq_true.mp checked32 i (by rw [List.mem_range']; exact ⟨i-32, by omega, by omega⟩)
  by_cases h64 : i < 96
  · exact List.all_eq_true.mp checked64 i (by rw [List.mem_range']; exact ⟨i-64, by omega, by omega⟩)
  by_cases h96 : i < 128
  · exact List.all_eq_true.mp checked96 i (by rw [List.mem_range']; exact ⟨i-96, by omega, by omega⟩)
  by_cases h128 : i < 160
  · exact List.all_eq_true.mp checked128 i (by rw [List.mem_range']; exact ⟨i-128, by omega, by omega⟩)
  by_cases h160 : i < 192
  · exact List.all_eq_true.mp checked160 i (by rw [List.mem_range']; exact ⟨i-160, by omega, by omega⟩)
  by_cases h192 : i < 224
  · exact List.all_eq_true.mp checked192 i (by rw [List.mem_range']; exact ⟨i-192, by omega, by omega⟩)
  by_cases h224 : i < 256
  · exact List.all_eq_true.mp checked224 i (by rw [List.mem_range']; exact ⟨i-224, by omega, by omega⟩)
  by_cases h256 : i < 288
  · exact List.all_eq_true.mp checked256 i (by rw [List.mem_range']; exact ⟨i-256, by omega, by omega⟩)
  by_cases h288 : i < 320
  · exact List.all_eq_true.mp checked288 i (by rw [List.mem_range']; exact ⟨i-288, by omega, by omega⟩)
  by_cases h320 : i < 352
  · exact List.all_eq_true.mp checked320 i (by rw [List.mem_range']; exact ⟨i-320, by omega, by omega⟩)
  by_cases h352 : i < 384
  · exact List.all_eq_true.mp checked352 i (by rw [List.mem_range']; exact ⟨i-352, by omega, by omega⟩)
  by_cases h384 : i < 416
  · exact List.all_eq_true.mp checked384 i (by rw [List.mem_range']; exact ⟨i-384, by omega, by omega⟩)
  by_cases h416 : i < 448
  · exact List.all_eq_true.mp checked416 i (by rw [List.mem_range']; exact ⟨i-416, by omega, by omega⟩)
  exact List.all_eq_true.mp checked448 i (by rw [List.mem_range']; exact ⟨i-448, by omega, by omega⟩)

theorem classify {m : ℕ} (hm : 0 < m) (small : m < 2730)
    (h3 : 3 ∣ m) (h9 : ¬ 9 ∣ m) (h : Supports m 1) :
    (m = 1056 ∨ m = 1938 ∨ m = 2112 ∨ m = 2550) ∧ ¬ Supports m 3 := by
  have h2 : 2 ∣ m := by
    obtain ⟨_,_,_,_,_,he,_,hd,_⟩ := h
    exact he.trans hd
  have h6 : 6 ∣ m := by omega
  have ht := verified (m/6 - 1) (by omega)
  simp only [test, show 6*(m/6 - 1 + 1) = m by omega, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at ht
  have hf := ht.resolve_left (by simp [h9, detect hm h])
  exact ⟨hf.1, fun h' => Bool.false_ne_true (hf.2.symm.trans (detect hm h'))⟩

theorem minimum {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) (h9 : ¬ 9 ∣ m)
    (ha : Supports m 1) (hb : Supports m 3) : 2730 ≤ m := by
  by_contra! small
  exact (classify hm small h3 h9 ha).2 hb

theorem sharp : 3 ∣ (2730 : ℕ) ∧ ¬ 9 ∣ (2730 : ℕ) ∧
    Supports 2730 1 ∧ Supports 2730 3 :=
  ⟨by decide, by decide, ⟨70,182,195,by decide⟩, ⟨2,6,7,by decide⟩⟩

end QuadrupleBound

theorem OMA.solution : OMA.R_oeis_a335654_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro m w z p q _ hi hm h3 h9 hw _ _ _ _ _ _ hwit hz _ _ _ _ _ hzit
  obtain ⟨u,v,hu,huv,he,hf,du,dv,eqw⟩ := hwit
  obtain ⟨x,y,hx,hxy,he',hf',dx,dy,eqz⟩ := hzit
  have := QuadrupleBound.minimum hm h3 h9
    ⟨x,y,z,hx,hxy,he',hf',dx,dy,hz,eqz⟩
    ⟨u,v,w,hu,huv,he,hf,du,dv,hw,eqw⟩
  omega
