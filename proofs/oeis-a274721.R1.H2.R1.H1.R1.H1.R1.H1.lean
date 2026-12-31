import OMAReductions.R_oeis_a274721_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a274721.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a274721.R1.H2.R1.H1.R1.H1.R1
-- Credit: @OriRune
-- H1 := ∀ D u v : ℕ, D ≤ 150 → Squarefree D → 1 < D → ¬ 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →     (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →       ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 25 ^ h ≤ u

/-!
For the 17 branch of OEIS A274721, following reduction oeis-a274721.R1.H2.R1.
A small unit of norm one bounds the least positive solution of norm minus one.
The table gives one such unit per nonsquare D. It need not be fundamental.
-/

namespace PellBound

-- Pairs (x,y) from continued fractions of √D. Square entries use (√D,0).
private def units : List (ℕ × ℕ) :=
  [ (0, 0), (1, 0), (3, 2), (2, 1), (2, 0), (9, 4),
    (5, 2), (8, 3), (3, 1), (3, 0), (19, 6), (10, 3),
    (7, 2), (649, 180), (15, 4), (4, 1), (4, 0), (33, 8),
    (17, 4), (170, 39), (9, 2), (55, 12), (197, 42), (24, 5),
    (5, 1), (5, 0), (51, 10), (26, 5), (127, 24), (9801, 1820),
    (11, 2), (1520, 273), (17, 3), (23, 4), (35, 6), (6, 1),
    (6, 0), (73, 12), (37, 6), (25, 4), (19, 3), (2049, 320),
    (13, 2), (3482, 531), (199, 30), (161, 24), (24335, 3588), (48, 7),
    (7, 1), (7, 0), (99, 14), (50, 7), (649, 90), (66249, 9100),
    (485, 66), (89, 12), (15, 2), (151, 20), (19603, 2574), (530, 69),
    (31, 4), (1766319049, 226153980), (63, 8), (8, 1), (8, 0), (129, 16),
    (65, 8), (48842, 5967), (33, 4), (7775, 936), (251, 30), (3480, 413),
    (17, 2), (2281249, 267000), (3699, 430), (26, 3), (57799, 6630), (351, 40),
    (53, 6), (80, 9), (9, 1), (9, 0), (163, 18), (82, 9),
    (55, 6), (285769, 30996), (10405, 1122), (28, 3), (197, 21), (500001, 53000),
    (19, 2), (1574, 165), (1151, 120), (12151, 1260), (2143295, 221064), (39, 4),
    (49, 5), (62809633, 6377352), (99, 10), (10, 1), (10, 0), (201, 20),
    (101, 10), (227528, 22419), (51, 5), (41, 4), (32080051, 3115890), (962, 93),
    (1351, 130), (158070671986249, 15140424455100), (21, 2), (295, 28), (127, 12), (1204353, 113296),
    (1025, 96), (1126, 105), (9801, 910), (649, 60), (306917, 28254), (120, 11),
    (11, 1), (11, 0), (243, 22), (122, 11), (4620799, 414960), (930249, 83204),
    (449, 40), (4730624, 419775), (577, 51), (16855, 1484), (6499, 570), (10610, 927),
    (23, 2), (2588599, 224460), (145925, 12606), (244, 21), (35, 3), (6083073, 519712),
    (47, 4), (77563250, 6578829), (71, 6), (95, 8), (143, 12), (12, 1),
    (12, 0), (289, 24), (145, 12), (97, 8), (73, 6), (25801741449, 2113761020),
    (49, 4) ]

private lemma small_unit {D : ℕ} (hD : 1 < D) (hle : D ≤ 150) (hs : Squarefree D) :
    ∃ x y : ℕ, 1 < x ∧ x < 17 ^ 14 ∧ x ^ 2 = D * y ^ 2 + 1 := by
  have cert : ∀ i : Fin 151, let w := units.getD i.val (0, 0)
      w.1 * w.1 = i.val ∨
      (1 < w.1 ∧ w.1 < 17 ^ 14 ∧ w.1 ^ 2 = i.val * w.2 ^ 2 + 1) := by
    decide +kernel
  let w := units.getD D (0, 0)
  have h : w.1 * w.1 = D ∨ (1 < w.1 ∧ w.1 < 17 ^ 14 ∧ w.1 ^ 2 = D * w.2 ^ 2 + 1) :=
    cert ⟨D, by omega⟩
  rcases h with he | he
  · have hi : IsUnit w.1 := hs w.1 (dvd_of_eq he)
    rw [Nat.isUnit_iff] at hi
    rw [hi, one_mul] at he
    omega
  · exact ⟨_, _, he⟩

-- Multiply u + v√D by x - y√D. Both signs of the new coordinate are allowed.
private lemma descent {D u v x y : ℤ} (hd : 1 < D) (hu : 0 < u)
    (hn : u ^ 2 + 1 = D * v ^ 2) (hx : 1 < x) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hp : x ^ 2 = D * y ^ 2 + 1) (hlt : x < 2 * u ^ 2 + 1) :
    ∃ a b : ℤ, 0 < |a| ∧ |a| < u ∧ a ^ 2 + 1 = D * b ^ 2 := by
  have norm : (x*u - D*y*v)^2 + 1 = D * (x*v - y*u)^2 := by
    linear_combination (x^2 - D*y^2) * hn - hp
  have prod : (D*y*v)^2 = (x^2 - 1) * (u^2 + 1) := by
    rw [hn, hp]
    ring
  have lo : ((x-1)*u)^2 < (D*y*v)^2 := by
    rw [prod]
    nlinarith only [mul_pos (show 0 < x-1 by omega) (show 0 < 2*u^2 + x + 1 by positivity)]
  have hi : (D*y*v)^2 < ((x+1)*u)^2 := by
    rw [prod]
    nlinarith only [mul_pos (show 0 < x+1 by omega) (sub_pos.mpr hlt)]
  have low : (x-1)*u < D*y*v := by
    by_contra! h
    exact (not_le.mpr lo) (pow_le_pow_left₀ (by positivity) h 2)
  have high : D*y*v < (x+1)*u := by
    by_contra! h
    exact (not_le.mpr hi) (pow_le_pow_left₀ (by positivity) h 2)
  refine ⟨_, _, abs_pos.mpr ?_, abs_lt.mpr ⟨by linarith only [high], by linarith only [low]⟩, norm⟩
  intro he
  rw [he, zero_pow (by decide), zero_add] at norm
  have hb : (x*v-y*u)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at norm
    contradiction
  have hpos : 1 ≤ (x*v-y*u)^2 := by have := sq_nonneg (x*v-y*u); omega
  nlinarith

/-- Classical Pell theorem. The square of the least positive solution of the
negative Pell equation is the fundamental solution of the positive one.
This descent argument uses no restriction on the size of D or on divisibility.
The coordinate formula also occurs in the imported 17-adic reduction. -/
theorem fundamental_of_least_negative {D u v : ℕ}
    (hd : 1 < D) (hu : 0 < u) (hn : u ^ 2 + 1 = D * v ^ 2)
    (hmin : ∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) :
    ∃ f : Pell.Solution₁ (D : ℤ), Pell.IsFundamental f ∧
      f.x = 2 * (u : ℤ)^2 + 1 ∧ f.y = 2 * (u : ℤ) * v := by
  have hv : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega] at hn
    simp at hn
  have hn' : (u : ℤ)^2 + 1 = D * (v : ℤ)^2 := by exact_mod_cast hn
  have hsq : (2 * (u : ℤ)^2 + 1)^2 - D * (2 * (u : ℤ) * v)^2 = 1 := by
    linear_combination 4 * (u : ℤ)^2 * hn'
  refine ⟨Pell.Solution₁.mk _ _ hsq, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · change 1 < 2 * (u : ℤ)^2 + 1
    exact lt_add_of_pos_left _ (by positivity)
  · change 0 < 2 * (u : ℤ) * v
    positivity
  intro w hw
  change 2 * (u : ℤ)^2 + 1 ≤ w.x
  by_contra! hlt
  obtain ⟨a,b,ha,hsml,he⟩ := descent (D := D) (u := u) (v := v) (x := w.x) (y := |w.y|)
    (by exact_mod_cast hd) (by exact_mod_cast hu) hn' hw (abs_nonneg _) (by positivity)
    (by rw [sq_abs, w.prop_x, add_comm]) hlt
  have hnat : a.natAbs ^ 2 + 1 = D * b.natAbs ^ 2 := by
    zify
    simpa only [Int.natCast_natAbs, sq_abs] using he
  rw [← Int.natCast_natAbs] at ha hsml
  have ha' : 0 < a.natAbs := by exact_mod_cast ha
  have hsml' : a.natAbs < u := by exact_mod_cast hsml
  exact (not_lt.mpr (hmin _ _ ha' hnat) hsml').elim

end PellBound

theorem OMA.solution : OMA.R_oeis_a274721_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro D u v hle hs hd _ hu hn hmin h hh hdiv
  obtain ⟨x,y,hx,hb,hp⟩ := PellBound.small_unit hd hle hs
  have hv : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega] at hn
    simp at hn
  have hv' : 17^7 ≤ v :=
    Nat.le_of_dvd hv (dvd_trans (pow_dvd_pow 17 hh) hdiv)
  have hsq : 17^14 ≤ v^2 := by
    rw [show 14 = 7 * 2 by rfl, pow_mul]
    exact Nat.pow_le_pow_left hv' 2
  have hlt : x < 2*u^2 + 1 := by
    have := Nat.mul_le_mul_right (v^2) (show 1 ≤ D by omega)
    nlinarith
  obtain ⟨f,hf,hfx,_⟩ := PellBound.fundamental_of_least_negative hd hu hn hmin
  have eq : (x : ℤ)^2 - D * (y : ℤ)^2 = 1 := by
    have hp' : (x : ℤ)^2 = D * (y : ℤ)^2 + 1 := by exact_mod_cast hp
    omega
  let w : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk _ _ eq
  have hbound : f.x ≤ (x : ℤ) := hf.x_le_x (a := w) (show 1 < (x : ℤ) by exact_mod_cast hx)
  rw [hfx] at hbound
  exact (not_lt.mpr hbound (by exact_mod_cast hlt)).elim
