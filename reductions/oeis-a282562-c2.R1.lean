import OMAStatements.S_oeis_a282562_c2
import Mathlib

-- Reduction oeis-a282562-c2.R1 of Zhi-Wei Sun's OEIS A282562.
-- Credit: @thatoneguy006
-- Thanks to @wzwzwz9394 for the completed square and scaling argument,
-- @perturbedmuffin and @mattdax for the convolution tests, and @Nocitule for the review.
-- The strong induction follows the scaling argument of our A282933-c2 reduction.

namespace OMA.R_oeis_a282562_c2_R1

open OMA.S_oeis_a282562_c2 (Listed Represents)

-- A coefficient c is a squared length of a direction (a,b) in the last two coordinates.
-- Either use a direction with two orientations, or avoid a prescribed squared length R.
-- The extra excluded inputs have two explicit witnesses in the lemma exceptions.
-- These finite choices of c make the hypotheses stronger than the conjecture.

/-- The residues where z = 0 and w = 0 are individually impossible.
Three squares miss 7 mod 8. At 12 mod 16 each of the three squares would be
4 mod 16, making 2x−y equal to 2 mod 4. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬16 ∣ n → ¬ Listed n →
    n ∉ ({2, 15, 26, 619, 831, 1963, 3596, 3635,
      7563, 11707, 11851, 12331, 13947, 18523, 22683, 26635, 31867, 35416} : Finset ℕ) →
    n % 16 ∈ ({7, 12, 15} : Finset ℕ) →
    ∀ R : ℕ, ∃ c d t u : ℕ, c ∈ ({82, 2, 5, 26, 29, 106, 170, 250,
      290, 442, 458, 2962} : Finset ℕ) ∧
      0 < d ∧ 5 * n = t^4 + u^2 + 5 * c * d^2 ∧
      5 ∣ u + 2 * t^2 ∧ t^2 ≤ 2 * u ∧ (c = 1 ∨ c = 82 ∨ c * d^2 ≠ R)

/-- For the other residues the two coordinate axes are also available. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬16 ∣ n → ¬ Listed n →
    n ∉ ({2, 15, 26, 619, 831, 1963, 3596, 3635,
      7563, 11707, 11851, 12331, 13947, 18523, 22683, 26635, 31867, 35416} : Finset ℕ) →
    n % 16 ∉ ({7, 12, 15} : Finset ℕ) →
    ∀ R : ℕ, ∃ c d t u : ℕ, c ∈ ({1, 82, 2, 5, 17, 26, 29, 73,
      106, 170, 250, 290, 442, 458, 689, 809} : Finset ℕ) ∧
      0 < d ∧ 5 * n = t^4 + u^2 + 5 * c * d^2 ∧
      5 ∣ u + 2 * t^2 ∧ t^2 ≤ 2 * u ∧ (c = 1 ∨ c = 82 ∨ c * d^2 ≠ R)

lemma reconstruct (n t u c d : ℕ) (hn : 5 * n = t^4 + u^2 + 5 * c * d^2)
    (hc : 5 ∣ u + 2 * t^2) (hu : t^2 ≤ 2 * u) :
    ∃ x y : ℕ, n = x^2 + y^2 + c * d^2 ∧ IsSquare (2 * x - y : ℤ) := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show t^2 ≤ 2 * x by omega)
  have eu : u = x + 2 * y := by omega
  refine ⟨x, y, ?_, (t : ℤ), ?_⟩
  · have eq : t^4 + (x + 2 * y)^2 = 5 * (x^2 + y^2) := by
      nlinarith only [congrArg (fun k : ℕ => k^2) hy, congrArg (fun k : ℕ => k*y) hy]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 by decide)
    rw [hn, eu, eq]
    ring
  · have hi : (2 : ℤ) * x = (t : ℤ)^2 + y := by exact_mod_cast hy
    rw [hi]
    ring

lemma directions (c : ℕ) (h : c ∈ ({1, 82, 2, 5, 17, 26, 29, 73,
      106, 170, 250, 290, 442, 458, 689, 809, 2962} : Finset ℕ)) :
    ∃ a b s : ℕ, c = a^2 + b^2 ∧ 9 * a^2 + 666 * a * b + b^2 = s^2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, 1, by decide, by decide⟩
  · exact ⟨1, 9, 78, by decide, by decide⟩
  · exact ⟨1, 1, 26, by decide, by decide⟩
  · exact ⟨2, 1, 37, by decide, by decide⟩
  · exact ⟨4, 1, 53, by decide, by decide⟩
  · exact ⟨1, 5, 58, by decide, by decide⟩
  · exact ⟨5, 2, 83, by decide, by decide⟩
  · exact ⟨3, 8, 127, by decide, by decide⟩
  · exact ⟨5, 9, 174, by decide, by decide⟩
  · exact ⟨1, 13, 94, by decide, by decide⟩
  · exact ⟨13, 9, 282, by decide, by decide⟩
  · exact ⟨17, 1, 118, by decide, by decide⟩
  · exact ⟨21, 1, 134, by decide, by decide⟩
  · exact ⟨13, 17, 386, by decide, by decide⟩
  · exact ⟨17, 20, 479, by decide, by decide⟩
  · exact ⟨5, 28, 307, by decide, by decide⟩
  · exact ⟨51, 19, 818, by decide, by decide⟩

lemma scale_ray {n x y c d : ℕ} (hn : n = x^2 + y^2 + c * d^2)
    (hxy : IsSquare (2 * x - y : ℤ)) (a b s : ℕ) (hc : c = a^2 + b^2)
    (hs : 9 * a^2 + 666 * a * b + b^2 = s^2) :
    Represents n (x,y,a*d,b*d) := by
  refine ⟨by rw [hn, hc]; ring, hxy, s * d, ?_⟩
  calc
    _ = (9 * a^2 + 666 * a * b + b^2) * d^2 := by ring
    _ = _ := by rw [hs]; ring

lemma avoid (v : ℕ × ℕ × ℕ × ℕ) {n c d t u : ℕ}
    (hc : c ∈ ({1, 82, 2, 5, 17, 26, 29, 73,
      106, 170, 250, 290, 442, 458, 689, 809, 2962} : Finset ℕ))
    (hd : 0 < d) (hn : 5 * n = t^4 + u^2 + 5 * c * d^2)
    (h5 : 5 ∣ u + 2 * t^2) (hu : t^2 ≤ 2 * u)
    (hr : c = 1 ∨ c = 82 ∨ c * d^2 ≠ v.2.2.1^2 + v.2.2.2^2) :
    ∃ w, Represents n w ∧ w ≠ v := by
  obtain ⟨x, y, he, hxy⟩ := reconstruct n t u c d hn h5 hu
  by_cases symm : c = 1 ∨ c = 82
  · have both : ∃ a b s r : ℕ, a ≠ b ∧ c = a^2 + b^2 ∧
        9 * a^2 + 666 * a * b + b^2 = s^2 ∧
        9 * b^2 + 666 * b * a + a^2 = r^2 := by
      rcases symm with rfl | rfl
      · exact ⟨0, 1, 1, 3, by decide⟩
      · exact ⟨1, 9, 78, 82, by decide⟩
    obtain ⟨a,b,s,r,hab,hc',hs,hr'⟩ := both
    by_cases eq : (x,y,a*d,b*d) = v
    · refine ⟨(x,y,b*d,a*d), scale_ray he hxy b a r (hc'.trans (add_comm _ _)) hr', ?_⟩
      intro eq'
      have h : a*d = b*d :=
        congrArg (fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1) (eq.trans eq'.symm)
      exact hab (mul_right_cancel₀ hd.ne' h)
    · exact ⟨_, scale_ray he hxy a b s hc' hs, eq⟩
  · obtain ⟨a,b,s,hc',hs⟩ := directions c hc
    refine ⟨_, scale_ray he hxy a b s hc' hs, ?_⟩
    intro eq
    have hh : c*d^2 = v.2.2.1^2 + v.2.2.2^2 := by
      rw [← eq]
      change c*d^2 = (a*d)^2 + (b*d)^2
      rw [hc']
      ring
    exact hr.elim (fun h => symm (.inl h)) (fun h => h.elim (fun e => symm (.inr e))
      (fun ne => ne hh))

lemma listed_base (m : ℕ) (hm : m ∈ ({12, 19, 23, 44, 60, 67, 139, 140,
      248, 264, 347, 427, 499, 636, 1388, 1867, 1964, 4843} : Finset ℕ)) :
    ∃ v, Represents m v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(2,0,2,2), ⟨by decide, ⟨(2 : ℤ), by decide⟩, ⟨52, by decide⟩⟩⟩
  · exact ⟨(1,1,4,1), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨53, by decide⟩⟩⟩
  · exact ⟨(1,2,3,3), ⟨by decide, ⟨(0 : ℤ), by decide⟩, ⟨78, by decide⟩⟩⟩
  · exact ⟨(5,1,3,3), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨78, by decide⟩⟩⟩
  · exact ⟨(3,5,1,5), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨58, by decide⟩⟩⟩
  · exact ⟨(4,7,1,1), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨26, by decide⟩⟩⟩
  · exact ⟨(8,7,1,5), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨58, by decide⟩⟩⟩
  · exact ⟨(3,5,5,9), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨174, by decide⟩⟩⟩
  · exact ⟨(6,12,8,2), ⟨by decide, ⟨(0 : ℤ), by decide⟩, ⟨106, by decide⟩⟩⟩
  · exact ⟨(8,0,10,10), ⟨by decide, ⟨(4 : ℤ), by decide⟩, ⟨260, by decide⟩⟩⟩
  · exact ⟨(8,7,3,15), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨174, by decide⟩⟩⟩
  · exact ⟨(1,1,20,5), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨265, by decide⟩⟩⟩
  · exact ⟨(7,5,20,5), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨265, by decide⟩⟩⟩
  · exact ⟨(19,13,5,9), ⟨by decide, ⟨(5 : ℤ), by decide⟩, ⟨174, by decide⟩⟩⟩
  · exact ⟨(15,21,19,19), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨494, by decide⟩⟩⟩
  · exact ⟨(16,31,5,25), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨290, by decide⟩⟩⟩
  · exact ⟨(19,37,3,15), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨174, by decide⟩⟩⟩
  · exact ⟨(11,13,52,43), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨1231, by decide⟩⟩⟩

lemma exceptions (m : ℕ) (hm : m ∈ ({2, 15, 26, 619, 831, 1963, 3596, 3635,
      7563, 11707, 11851, 12331, 13947, 18523, 22683, 26635, 31867, 35416} : Finset ℕ)) :
    ∃ v w, Represents m v ∧ Represents m w ∧ v ≠ w := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1,1,0,0), (0,0,1,1), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨0, by decide⟩⟩,
      ⟨by decide, ⟨(0 : ℤ), by decide⟩, ⟨26, by decide⟩⟩, by decide⟩
  · exact ⟨(2,3,1,1), (3,2,1,1), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨26, by decide⟩⟩,
      ⟨by decide, ⟨(2 : ℤ), by decide⟩, ⟨26, by decide⟩⟩, by decide⟩
  · exact ⟨(5,1,0,0), (0,0,1,5), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨0, by decide⟩⟩,
      ⟨by decide, ⟨(0 : ℤ), by decide⟩, ⟨58, by decide⟩⟩, by decide⟩
  · exact ⟨(12,15,13,9), (7,5,23,4), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨282, by decide⟩⟩,
      ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨257, by decide⟩⟩, by decide⟩
  · exact ⟨(5,9,25,10), (25,1,6,13), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨415, by decide⟩⟩,
      ⟨by decide, ⟨(7 : ℤ), by decide⟩, ⟨229, by decide⟩⟩, by decide⟩
  · exact ⟨(31,13,28,7), (15,21,1,36), ⟨by decide, ⟨(7 : ℤ), by decide⟩, ⟨371, by decide⟩⟩,
      ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨159, by decide⟩⟩, by decide⟩
  · exact ⟨(53,25,9,9), (27,45,1,29), ⟨by decide, ⟨(9 : ℤ), by decide⟩, ⟨234, by decide⟩⟩,
      ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨142, by decide⟩⟩, by decide⟩
  · exact ⟨(12,23,51,19), (3,5,60,1), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨818, by decide⟩⟩,
      ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨269, by decide⟩⟩, by decide⟩
  · exact ⟨(56,63,13,17), (77,33,23,4), ⟨by decide, ⟨(7 : ℤ), by decide⟩, ⟨386, by decide⟩⟩,
      ⟨by decide, ⟨(11 : ℤ), by decide⟩, ⟨257, by decide⟩⟩, by decide⟩
  · exact ⟨(43,61,76,19), (3,5,3,108), ⟨by decide, ⟨(5 : ℤ), by decide⟩, ⟨1007, by decide⟩⟩,
      ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨477, by decide⟩⟩, by decide⟩
  · exact ⟨(96,23,9,45), (36,23,99,15), ⟨by decide, ⟨(13 : ℤ), by decide⟩, ⟨522, by decide⟩⟩,
      ⟨by decide, ⟨(7 : ℤ), by decide⟩, ⟨1038, by decide⟩⟩, by decide⟩
  · exact ⟨(69,17,15,84), (52,79,19,55), ⟨by decide, ⟨(11 : ℤ), by decide⟩, ⟨921, by decide⟩⟩,
      ⟨by decide, ⟨(5 : ℤ), by decide⟩, ⟨838, by decide⟩⟩, by decide⟩
  · exact ⟨(116,7,21,1), (33,41,104,19), ⟨by decide, ⟨(15 : ℤ), by decide⟩, ⟨134, by decide⟩⟩,
      ⟨by decide, ⟨(5 : ℤ), by decide⟩, ⟨1189, by decide⟩⟩, by decide⟩
  · exact ⟨(103,85,17,20), (129,33,8,27), ⟨by decide, ⟨(11 : ℤ), by decide⟩, ⟨479, by decide⟩⟩,
      ⟨by decide, ⟨(15 : ℤ), by decide⟩, ⟨381, by decide⟩⟩, by decide⟩
  · exact ⟨(71,93,92,23), (93,17,17,116), ⟨by decide, ⟨(7 : ℤ), by decide⟩, ⟨1219, by decide⟩⟩,
      ⟨by decide, ⟨(13 : ℤ), by decide⟩, ⟨1153, by decide⟩⟩, by decide⟩
  · exact ⟨(24,47,75,135), (27,29,72,141), ⟨by decide, ⟨(1 : ℤ), by decide⟩, ⟨2610, by decide⟩⟩,
      ⟨by decide, ⟨(5 : ℤ), by decide⟩, ⟨2613, by decide⟩⟩, by decide⟩
  · exact ⟨(77,145,68,17), (76,71,5,145), ⟨by decide, ⟨(3 : ℤ), by decide⟩, ⟨901, by decide⟩⟩,
      ⟨by decide, ⟨(9 : ℤ), by decide⟩, ⟨710, by decide⟩⟩, by decide⟩
  · exact ⟨(108,152,18,18), (152,108,18,18), ⟨by decide, ⟨(8 : ℤ), by decide⟩, ⟨468, by decide⟩⟩,
      ⟨by decide, ⟨(14 : ℤ), by decide⟩, ⟨468, by decide⟩⟩, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282562_c2.main := by
  intro h1 h2
  let scale (v : ℕ × ℕ × ℕ × ℕ) := (4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2)
  have injective : Function.Injective scale := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eqn
    simp only [scale, Prod.mk.injEq] at eqn ⊢
    omega
  have liftRep : ∀ m v, Represents m v → Represents (16*m) (scale v) := by
    rintro m ⟨x,y,z,w⟩ ⟨hn, ⟨t,ht⟩, ⟨s,hs⟩⟩
    change Represents (16*m) (4*x,4*y,4*z,4*w)
    refine ⟨by rw [hn]; ring, ⟨2*t, ?_⟩, ⟨4*s, ?_⟩⟩
    · push_cast
      linear_combination 4 * ht
    · calc
        _ = 16 * (9*z^2 + 666*z*w + w^2) := by ring
        _ = _ := by rw [hs]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨⟨(0,0,0,0), by decide, ⟨(0 : ℤ), by decide⟩, ⟨0, by decide⟩⟩,
        fun _ => Or.inl (by decide)⟩
    by_cases div : 16 ∣ n
    · obtain ⟨m,rfl⟩ := div
      obtain ⟨⟨v,hv⟩, classify⟩ := ih m (by omega)
      refine ⟨⟨scale v, liftRep m v hv⟩, ?_⟩
      rintro ⟨u, _, hu⟩
      have unique : ∃! w, Represents m w := by
        refine ⟨v, hv, fun w hw => injective ?_⟩
        exact (hu _ (liftRep m w hw)).trans (hu _ (liftRep m v hv)).symm
      rcases classify unique with h | ⟨k,a,ha,hm⟩
      · simp only [Finset.mem_singleton] at h
        exact (zero (by rw [h, mul_zero])).elim
      · exact Or.inr ⟨k+1, a, ha, by rw [hm, pow_succ', mul_assoc]⟩
    by_cases listed : Listed n
    · refine ⟨?_, fun _ => listed⟩
      rcases listed with h | ⟨k,m,hm,hn⟩
      · exact (zero (Finset.mem_singleton.mp h)).elim
      cases k with
      | zero =>
        rw [hn, pow_zero, one_mul]
        exact listed_base m hm
      | succ k =>
        exact (div ⟨16^k*m, by rw [hn, pow_succ', mul_assoc]⟩).elim
    suffices two : ∃ u v, Represents n u ∧ Represents n v ∧ u ≠ v by
      obtain ⟨u,v,hu,hv,diff⟩ := two
      refine ⟨⟨u,hu⟩, ?_⟩
      rintro ⟨w, _, unique⟩
      exact (diff ((unique u hu).trans (unique v hv).symm)).elim
    by_cases extra : n ∈ ({2, 15, 26, 619, 831, 1963, 3596, 3635,
        7563, 11707, 11851, 12331, 13947, 18523, 22683, 26635, 31867, 35416} : Finset ℕ)
    · exact exceptions n extra
    suffices many : ∀ v, ∃ w, Represents n w ∧ w ≠ v by
      obtain ⟨v,hv,_⟩ := many (0,0,0,0)
      obtain ⟨w,hw,diff⟩ := many v
      exact ⟨w,v,hw,hv,diff⟩
    intro v
    by_cases res : n % 16 ∈ ({7, 12, 15} : Finset ℕ)
    · obtain ⟨c,d,t,u,hc,hd,hn,h5,hu,hr⟩ := h1 n div listed extra res (v.2.2.1^2 + v.2.2.2^2)
      have sub : ({82, 2, 5, 26, 29, 106, 170, 250,
        290, 442, 458, 2962} : Finset ℕ) ⊆
        ({1, 82, 2, 5, 17, 26, 29, 73,
        106, 170, 250, 290, 442, 458, 689, 809, 2962} : Finset ℕ) := by decide
      exact avoid v (sub hc) hd hn h5 hu hr
    · obtain ⟨c,d,t,u,hc,hd,hn,h5,hu,hr⟩ := h2 n div listed extra res (v.2.2.1^2 + v.2.2.2^2)
      have sub : ({1, 82, 2, 5, 17, 26, 29, 73,
        106, 170, 250, 290, 442, 458, 689, 809} : Finset ℕ) ⊆
        ({1, 82, 2, 5, 17, 26, 29, 73,
        106, 170, 250, 290, 442, 458, 689, 809, 2962} : Finset ℕ) := by decide
      exact avoid v (sub hc) hd hn h5 hu hr

end OMA.R_oeis_a282562_c2_R1
