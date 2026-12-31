import OMAReductions.R_oeis_a080200_R1

-- Step oeis-a080200.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A080200
-- Parent reduction by @adavidzh

namespace MianChowla080200
open OMA.S_oeis_a080200

theorem growth {a : ℕ → ℕ} (ha : MC a) : StrictMono a :=
  strictMono_nat_of_lt_succ fun n => (ha.2 n).1.1

/-- The Sidon property persists on every prefix of the actual sequence. -/
theorem sidonPrefix {a : ℕ → ℕ} (ha : MC a) (m : ℕ) : B2At a m := by
  intro i j k l hij hj hkl hl e
  apply (ha.2 m).1.2 i j k l hij (by omega) hkl (by omega)
  simpa only [if_pos hj, if_pos hl, if_pos (hij.trans hj), if_pos (hkl.trans hl)] using e

/-- Each positive difference has at most one witness pair. -/
theorem difference_unique {a : ℕ → ℕ} (ha : MC a) {i j k l : ℕ}
    (hij : i < j) (hkl : k < l) (e : a j - a i = a l - a k) :
    i = k ∧ j = l := by
  have u := growth ha hij
  have v := growth ha hkl
  have h := sidonPrefix ha (j+l)
  rcases le_total i l with il|li <;> rcases le_total k j with kj|jk
  · obtain ⟨x,y⟩ := h i l k j il (by omega) kj (by omega) (by omega)
    exact ⟨x,y.symm⟩
  · have := h i l j k il (by omega) jk (by omega) (by omega)
    omega
  · have := h l i k j li (by omega) kj (by omega) (by omega)
    omega
  · omega

end MianChowla080200

theorem OMA.solution : OMA.R_oeis_a080200_R1.H2 := by
  intro a hn ha
  exact (hn (MianChowla080200.growth ha).injective).elim
