import OMAStatements.S_mo_435493
open OMA.S_mo_435493

open OMA.S_mo_435493 renaming velocity → velV, reflectionAngle → angle
open Function renaming Injective → Inj

namespace Laser
abbrev Vec := EuclideanSpace ℝ (Fin 3)

noncomputable def t : ℝ := (1 + Real.sqrt 5) / 2

lemma t_sq : t ^ 2 = t + 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold t
  linear_combination (1/4 : ℝ) * h

lemma t_lo : (1.618 : ℝ) < t := by
  have h : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold t; linarith

lemma t_hi : t < (1.6181 : ℝ) := by
  have h : Real.sqrt 5 < (2.2362 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold t; linarith

lemma sub2 (a b c d e f : ℝ) :
    (!₂[a, b, c] : Vec) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
  ext i; fin_cases i <;> simp

lemma smul2 (r a b c : ℝ) :
    r • (!₂[a, b, c] : Vec) = !₂[r * a, r * b, r * c] := by
  ext i; fin_cases i <;> simp

lemma nsq (a b c : ℝ) : ‖(!₂[a, b, c] : Vec)‖ ^ 2 = a^2 + b^2 + c^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma inn (a b c d e f : ℝ) :
    inner ℝ (!₂[a, b, c] : Vec) (!₂[d, e, f]) = a * d + b * e + c * f := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring

lemma eq2 {a b c d e f : ℝ} (h1 : a = d) (h2 : b = e) (h3 : c = f) :
    (!₂[a, b, c] : Vec) = !₂[d, e, f] := by
  subst h1 h2 h3; rfl

lemma inj2 {a b c d e f : ℝ} (h : (!₂[a, b, c] : Vec) = !₂[d, e, f]) :
    a = d ∧ b = e ∧ c = f := by
  have h1 := congrArg (λ v : Vec => v 0) h
  have h2 := congrArg (λ v : Vec => v 1) h
  have h3 := congrArg (λ v : Vec => v 2) h
  simp at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma norm2 (a b c : ℝ) :
    ‖(!₂[a, b, c] : Vec)‖ = Real.sqrt (a^2 + b^2 + c^2) := by
  rw [← nsq, Real.sqrt_sq (norm_nonneg _)]

noncomputable def X : Fin 10 → Vec :=
  ![!₂[1, -t, 0], !₂[t, 0, 1], !₂[0, 1, -t], !₂[-1, t, 0], !₂[-1, -t, 0],
    !₂[0, -1, t], !₂[t, 0, -1], !₂[1, t, 0], !₂[-t, 0, -1], !₂[-t, 0, 1]]

def sg : Equiv.Perm (Fin 10) := Equiv.swap 1 5 * Equiv.swap 2 8 * Equiv.swap 4 6 * Equiv.swap 7 9

lemma hX0 : X 0 = !₂[1, -t, 0] := rfl
lemma hX1 : X 1 = !₂[t, 0, 1] := rfl
lemma hX2 : X 2 = !₂[0, 1, -t] := rfl
lemma hX3 : X 3 = !₂[-1, t, 0] := rfl
lemma hX4 : X 4 = !₂[-1, -t, 0] := rfl
lemma hX5 : X 5 = !₂[0, -1, t] := rfl
lemma hX6 : X 6 = !₂[t, 0, -1] := rfl
lemma hX7 : X 7 = !₂[1, t, 0] := rfl
lemma hX8 : X 8 = !₂[-t, 0, -1] := rfl
lemma hX9 : X 9 = !₂[-t, 0, 1] := rfl

lemma vel {k : ℕ} (Z : Fin k → Vec) (j : Fin k) (c : ℝ) (hc : 0 < c)
    (hn : ‖Z (next j) - Z j‖ ^ 2 * c ^ 2 = 1) :
    velV Z j = c • (Z (next j) - Z j) := by
  unfold velV
  congr 1
  have h0 : 0 ≤ ‖Z (next j) - Z j‖ * c := mul_nonneg (norm_nonneg _) hc.le
  have h1 : (‖Z (next j) - Z j‖ * c) ^ 2 = 1 := by rw [mul_pow]; exact hn
  have h2 : ‖Z (next j) - Z j‖ * c = 1 := by
    rwa [pow_eq_one_iff_of_nonneg h0 two_ne_zero] at h1
  exact inv_eq_of_mul_eq_one_right h2

lemma seg (Z : Fin 10 → Vec) (hZ : Inj Z) (R : ℝ)
    (hR : ∀ m, ‖Z m‖ = R) :
    ∀ j m : Fin 10, Z m ∉ openSegment ℝ (Z j) (Z (next j)) := by
  have hj : ∀ j : Fin 10, j ≠ next j := by decide
  intro j m hm
  obtain ⟨a, b, ha, hb, hab, h⟩ := hm
  have hne : Z j ≠ Z (next j) := λ h' => hj j (hZ h')
  have := norm_combo_lt_of_ne (le_of_eq (hR j)) (le_of_eq (hR (next j))) hne ha hb hab
  rw [h, hR m] at this
  exact lt_irrefl _ this

-- Both cycles use the same ten points. Certify a velocity from the two
-- endpoints, the inverse length, and three scalar equalities.
lemma edgeVelocity (Z : Fin 10 → Vec) (j : Fin 10)
    (a b c d e f r : ℝ) {x y z : ℝ} (hp : 0 < r)
    (hn : ((a-d)^2 + (b-e)^2 + (c-f)^2) * r^2 = 1)
    (hu : Z (next j) = !₂[a,b,c] := by rfl)
    (hv : Z j = !₂[d,e,f] := by rfl)
    (hx : r * (a-d) = x := by nlinarith [t_sq])
    (hy : r * (b-e) = y := by nlinarith [t_sq])
    (hz : r * (c-f) = z := by nlinarith [t_sq]) :
    velV Z j = !₂[x,y,z] := by
  rw [vel Z j r hp (by rw [hu,hv,sub2,nsq]; exact hn),
    hu,hv,sub2,smul2]
  exact eq2 hx hy hz

lemma vX0 : velV X 0 = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * t, (1/2 : ℝ) * t, (1/2 : ℝ)] :=
  edgeVelocity X 0 t 0 1 1 (-t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vX1 : velV X 1 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (-1/2 : ℝ) * t] :=
  edgeVelocity X 1 0 1 (-t) t 0 1 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vX2 : velV X 2 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (1/2 : ℝ) * t] :=
  edgeVelocity X 2 (-1) t 0 0 1 (-t) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vX3 : velV X 3 = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] :=
  edgeVelocity X 3 (-1) (-t) 0 (-1) t 0 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination (1 - t + t^2) * t_sq)

lemma vX4 : velV X 4 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (1/2 : ℝ) * t] :=
  edgeVelocity X 4 0 (-1) t (-1) (-t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vX5 : velV X 5 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (-1/2 : ℝ) * t] :=
  edgeVelocity X 5 t 0 (-1) 0 (-1) t ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vX6 : velV X 6 = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * t, (1/2 : ℝ) * t, (1/2 : ℝ)] :=
  edgeVelocity X 6 1 t 0 t 0 (-1) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vX7 : velV X 7 = !₂[(-1/2 : ℝ) * t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * t] :=
  edgeVelocity X 7 (-t) 0 (-1) 1 t 0 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vX8 : velV X 8 = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] :=
  edgeVelocity X 8 (-t) 0 1 (-t) 0 (-1) (1/2 : ℝ)
    (by norm_num) (by ring)

lemma vX9 : velV X 9 = !₂[(1/2 : ℝ) * t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * t] :=
  edgeVelocity X 9 1 (-t) 0 (-t) 0 1 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vY0 : velV (X ∘ sg) 0 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (1/2 : ℝ) * t] :=
  edgeVelocity (X ∘ sg) 0 0 (-1) t 1 (-t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vY1 : velV (X ∘ sg) 1 = !₂[(-1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (-1/2 : ℝ) * t] :=
  edgeVelocity (X ∘ sg) 1 (-t) 0 (-1) 0 (-1) t ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vY2 : velV (X ∘ sg) 2 = !₂[(-1/2 : ℝ) + (1/2 : ℝ) * t, (1/2 : ℝ) * t, (1/2 : ℝ)] :=
  edgeVelocity (X ∘ sg) 2 (-1) t 0 (-t) 0 (-1) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vY3 : velV (X ∘ sg) 3 = !₂[(1/2 : ℝ) * t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * t] :=
  edgeVelocity (X ∘ sg) 3 t 0 (-1) (-1) t 0 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vY4 : velV (X ∘ sg) 4 = !₂[(0 : ℝ), (0 : ℝ), (1 : ℝ)] :=
  edgeVelocity (X ∘ sg) 4 t 0 1 t 0 (-1) (1/2 : ℝ)
    (by norm_num) (by ring)

lemma vY5 : velV (X ∘ sg) 5 = !₂[(-1/2 : ℝ) * t, (-1/2 : ℝ), (1/2 : ℝ) + (-1/2 : ℝ) * t] :=
  edgeVelocity (X ∘ sg) 5 (-1) (-t) 0 t 0 1 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vY6 : velV (X ∘ sg) 6 = !₂[(1/2 : ℝ) + (-1/2 : ℝ) * t, (1/2 : ℝ) * t, (1/2 : ℝ)] :=
  edgeVelocity (X ∘ sg) 6 (-t) 0 1 (-1) (-t) 0 (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vY7 : velV (X ∘ sg) 7 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (-1/2 : ℝ) * t] :=
  edgeVelocity (X ∘ sg) 7 0 1 (-t) (-t) 0 1 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination ((1 + t^2)/2) * t_sq)

lemma vY8 : velV (X ∘ sg) 8 = !₂[(1/2 : ℝ), (-1/2 : ℝ) + (1/2 : ℝ) * t, (1/2 : ℝ) * t] :=
  edgeVelocity (X ∘ sg) 8 1 t 0 0 1 (-t) (1/2 : ℝ)
    (by norm_num) (by linear_combination (1/2 : ℝ) * t_sq)

lemma vY9 : velV (X ∘ sg) 9 = !₂[(0 : ℝ), (-1 : ℝ), (0 : ℝ)] :=
  edgeVelocity (X ∘ sg) 9 1 (-t) 0 1 t 0 ((t - 1)/2)
    (by linarith [t_lo]) (by linear_combination (1 - t + t^2) * t_sq)

lemma ten : ∀ m : Fin 10, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by decide

lemma nXall : ∀ m : Fin 10, ‖X m‖ = Real.sqrt (1 + t ^ 2) := by
  intro m
  rcases ten m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hX0, hX1, hX2, hX3, hX4, hX5, hX6, hX7, hX8, hX9, norm2] <;> congr 1 <;> ring

lemma injX : Inj X := by
  let digit (x : ℝ) : ℕ := if 0 < x then 1 else if x < 0 then 2 else 0
  let tag (p : Vec) := digit (p 0) + 3 * digit (p 1) + 9 * digit (p 2)
  let codes : Fin 10 → ℕ := ![7,10,21,5,8,15,19,4,20,11]
  have distinct : Inj codes := by unfold Inj; decide
  have key (m) : tag (X m) = codes m := by
    have ht : 0 < t := by linarith [t_lo]
    have hu : ¬ t < 0 := not_lt.mpr ht.le
    have third (a b c : ℝ) : ![a,b,c] 2 = c := rfl
    fin_cases m <;> norm_num [tag,digit,codes,X,third,ht,hu]
  intro i j h
  apply distinct
  rw [← key, ← key, h]

set_option maxHeartbeats 3400000 in
lemma turns (i : Fin 10) :
    velV X i ≠ velV X (prev i) ∧
    velV (X ∘ sg) i ≠ velV (X ∘ sg) (prev i) ∧
    normal (X ∘ sg) i = normal X (sg i) ∧
    angle (X ∘ sg) i = angle X (sg i) := by
  unfold normal angle
  rcases ten i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [
    show prev (0 : Fin 10) = 9 by decide,
    show prev (1 : Fin 10) = 0 by decide,
    show prev (2 : Fin 10) = 1 by decide,
    show prev (3 : Fin 10) = 2 by decide,
    show prev (4 : Fin 10) = 3 by decide,
    show prev (5 : Fin 10) = 4 by decide,
    show prev (6 : Fin 10) = 5 by decide,
    show prev (7 : Fin 10) = 6 by decide,
    show prev (8 : Fin 10) = 7 by decide,
    show prev (9 : Fin 10) = 8 by decide,
    show sg 0 = 0 by decide,
    show sg 1 = 5 by decide,
    show sg 2 = 8 by decide,
    show sg 3 = 3 by decide,
    show sg 4 = 6 by decide,
    show sg 5 = 1 by decide,
    show sg 6 = 4 by decide,
    show sg 7 = 9 by decide,
    show sg 8 = 2 by decide,
    show sg 9 = 7 by decide,
    vX0, vX1, vX2, vX3, vX4, vX5, vX6, vX7, vX8, vX9,
    vY0, vY1, vY2, vY3, vY4, vY5, vY6, vY7, vY8, vY9]
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    · intro h; obtain ⟨ha,hb,hc⟩ := inj2 h; linarith [t_lo,t_hi]
    · intro h; obtain ⟨ha,hb,hc⟩ := inj2 h; linarith [t_lo,t_hi]
    · apply congrArg (λ v : Vec => ‖v‖⁻¹ • v)
      rw [sub2,sub2]
      refine eq2 ?_ ?_ ?_ <;> ring
    · rw [inn,inn]; congr 1; nlinarith [t_sq]

lemma ntriv : ¬ IsTrivialPerm sg := by
  unfold IsTrivialPerm; decide
end Laser

open Laser in
theorem OMA.solution : type_of% @OMA.S_mo_435493.main := by
  refine ⟨10, X, sg, ⟨injX, λ i ↦ (turns i).1, seg X injX _ nXall⟩,
    ⟨injX.comp sg.injective, λ i ↦ (turns i).2.1,
      seg (X ∘ sg) (injX.comp sg.injective) _ (λ m ↦ nXall (sg m))⟩,
    ntriv, λ i ↦ (turns i).2.2.1, λ i ↦ (turns i).2.2.2⟩
