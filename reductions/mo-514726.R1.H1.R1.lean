import OMAReductions.R_mo_514726_R1

-- Reduction mo-514726.R1.H1.R1 of step mo-514726.R1.H1
-- Credit: @PythonProgrammer77

/-!
The double coset condition and a second generating pair imply the Jacobian
condition in R1 over *every* coefficient ring. This removes the modular
representation theory from the two remaining construction problems.

By Thompson's classification, the first problem concerns PSL₂ and PSL₃(3),
the second one the Suzuki groups. For proposed constructions in all cases
see https://github.com/PythonProgrammer77/conjugate-commutators .
-/

namespace OMA.R_mo_514726_R1_H1_R1

/-- Construct the double coset witnesses in the linear families. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    (IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧ ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
    3 ∣ Nat.card S →
    ∃ x y z g : S, x ≠ 1 ∧ IsConj x z ∧ x * y * x⁻¹ * y⁻¹ = z ∧
      g ∈ Subgroup.closure ({z} : Set S) ∧ y = g⁻¹ * z⁻¹ * x * g ∧
      Subgroup.closure ({y, g * x * g⁻¹} : Set S) = ⊤

/-- Construct the double coset witnesses in the Suzuki family. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    (IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧ ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
    ¬ 3 ∣ Nat.card S →
    ∃ x y z g : S, x ≠ 1 ∧ IsConj x z ∧ x * y * x⁻¹ * y⁻¹ = z ∧
      g ∈ Subgroup.closure ({z} : Set S) ∧ y = g⁻¹ * z⁻¹ * x * g ∧
      Subgroup.closure ({y, g * x * g⁻¹} : Set S) = ⊤

/-- The stabilizer of a class modulo a right ideal is a subgroup. -/
lemma fixed_closure {S R : Type} [Group S] [Ring R] (f : S →* R)
    (I : AddSubgroup R) (hr : ∀ {a : R}, a ∈ I → ∀ b, a * b ∈ I)
    (U : R) (T : Set S) (ht : ∀ s ∈ T, U * f s - U ∈ I)
    {g : S} (hg : g ∈ Subgroup.closure T) : U * f g - U ∈ I := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact ht s hs
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, ← mul_assoc]
    simpa only [sub_mul, sub_add_sub_cancel] using I.add_mem (hr ha (f b)) hb
  | inv a _ ha =>
    simpa only [sub_mul, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
      neg_sub] using I.neg_mem (hr ha (f a⁻¹))

/-- Work in the cyclic right module modulo the three Fox coefficients.
The class of x - 1 is fixed by y and g x g⁻¹ and hence by the whole group. -/
lemma fox_mem {S R : Type} [Group S] [Ring R] (f : S →* R)
    (x y z g h k : S) (hz : x * y * x⁻¹ * y⁻¹ = z)
    (hg : g ∈ Subgroup.closure ({z} : Set S)) (hy : y = g⁻¹ * z⁻¹ * x * g)
    (hgen : Subgroup.closure ({y, g * x * g⁻¹} : Set S) = ⊤)
    (I : AddSubgroup R) (hr : ∀ {a : R}, a ∈ I → ∀ b, a * b ∈ I)
    (ha : 1 - f (x * y * x⁻¹) + (f x - f z) * f h - f k ∈ I)
    (hb : (f x - f z) * (1 - f y) ∈ I) (hc : 1 - f z ∈ I) : (1 : R) ∈ I := by
  have hzy : x * y * x⁻¹ = z * y := by rw [← hz]; group
  have hxy : f x * f y = f z * (f y * f x) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← hz]
    congr 1
    group
  have hcyc : ∀ s ∈ Subgroup.closure ({z} : Set S), f s - 1 ∈ I := by
    intro s hs
    simpa only [one_mul] using fixed_closure f I hr 1 {z} (by
      intro t ht
      obtain rfl : t = z := ht
      simpa only [one_mul, neg_sub] using I.neg_mem hc) hs
  let V := f x - 1
  let W := f y - 1
  have hVy : V * f y - V ∈ I := by
    convert I.sub_mem (I.neg_mem hb) (hr hc (f y - 1)) using 1
    dsimp [V]
    noncomm_ring
  have hWx : W * f x - W ∈ I := by
    have e : W * f x - W = V * f y - V + (1 - f z) * (f y * f x) := by
      dsimp [W, V]
      rw [sub_mul, sub_mul, sub_mul, hxy]
      noncomm_ring
    rw [e]
    exact I.add_mem hVy (hr hc _)
  have hWVg : W - V * f g ∈ I := by
    have hu := hcyc (g⁻¹ * z⁻¹) (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg)
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_singleton z))))
    convert I.add_mem (hr hu (f x * f g)) (hcyc _ hg) using 1
    dsimp [W, V]
    rw [hy, map_mul, map_mul]
    noncomm_ring
  have hVx : V * f (g * x * g⁻¹) - V ∈ I := by
    have e : V * f (g * x * g⁻¹) - V =
        (W * f x - W - (W - V * f g) * f x + (W - V * f g)) * f g⁻¹ := by
      rw [map_mul, map_mul]
      have he : V * f g * f g⁻¹ = V := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      calc
        _ = V * (f g * f x * f g⁻¹) - V * f g * f g⁻¹ := by rw [he]
        _ = _ := by noncomm_ring
    rw [e]
    exact hr (I.add_mem (I.sub_mem hWx (hr hWVg _)) hWVg) _
  have hfix (s : S) : V * f s - V ∈ I := by
    apply fixed_closure f I hr V {y, g * x * g⁻¹} _ (hgen.symm ▸ Subgroup.mem_top s)
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hVy
    · exact hVx
  have hWV := I.add_mem hWVg (hfix g)
  have hk : f k ∈ I := by
    rw [hzy, map_mul] at ha
    convert I.sub_mem (I.add_mem (I.sub_mem (hfix h) hWV) (hr hc (f y + f h))) ha using 1
    dsimp [W, V]
    noncomm_ring
  simpa only [← map_mul, mul_inv_cancel, map_one] using hr hk (f k⁻¹)

/-- The three coefficients generate the unit right ideal. -/
lemma unit_ideal {S R : Type} [Group S] [Ring R] (f : S →* R)
    (x y z g h k : S) (hz : x * y * x⁻¹ * y⁻¹ = z)
    (hg : g ∈ Subgroup.closure ({z} : Set S)) (hy : y = g⁻¹ * z⁻¹ * x * g)
    (hgen : Subgroup.closure ({y, g * x * g⁻¹} : Set S) = ⊤) :
    ∃ a b c : R, (1 - f (x * y * x⁻¹) + (f x - f z) * f h - f k) * a +
      ((f x - f z) * (1 - f y)) * b + (1 - f z) * c = 1 := by
  let A := 1 - f (x * y * x⁻¹) + (f x - f z) * f h - f k
  let B := (f x - f z) * (1 - f y)
  let C := 1 - f z
  let I : AddSubgroup R := {
    carrier := {r | ∃ a b c : R, A * a + B * b + C * c = r}
    zero_mem' := ⟨0, 0, 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, b, c, rfl⟩ ⟨u, v, w, rfl⟩
      exact ⟨a + u, b + v, c + w, by simp only [mul_add]; abel⟩
    neg_mem' := by
      rintro _ ⟨a, b, c, rfl⟩
      exact ⟨-a, -b, -c, by simp only [mul_neg]; abel⟩ }
  apply fox_mem f x y z g h k hz hg hy hgen I
  · rintro _ ⟨a, b, c, rfl⟩ d
    exact ⟨a * d, b * d, c * d, by simp only [add_mul, mul_assoc]⟩
  · exact ⟨1, 0, 0, by simp [A]⟩
  · exact ⟨0, 1, 0, by simp [B]⟩
  · exact ⟨0, 0, 1, by simp [C]⟩

theorem main : H1 → H2 → OMA.R_mo_514726_R1.H1 := by
  intro lin suz S _ _ hs
  obtain ⟨x, y, z, g, hx, hc, hz, hg, hy, hgen⟩ :=
    (em (3 ∣ Nat.card S)).elim (lin S hs) (suz S hs)
  obtain ⟨k, hk⟩ := isConj_iff.mp hc
  have hh : (g⁻¹ * y) * x * (g⁻¹ * y)⁻¹ = y := by
    calc
      _ = g⁻¹ * z⁻¹ * x * g := by rw [← hz]; group
      _ = y := hy.symm
  refine ⟨x, g⁻¹ * y, k, hx, by rw [hh, hz, hk], ?_⟩
  intro p _ _
  dsimp only
  rw [hh, hz]
  exact unit_ideal (MonoidAlgebra.of (ZMod p) S) x y z g (g⁻¹ * y) k hz hg hy hgen

end OMA.R_mo_514726_R1_H1_R1
