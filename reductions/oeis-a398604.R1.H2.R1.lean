import OMAReductions.R_oeis_a398604_R1

/-! This reduction reuses the original project reduction and its classification of primitive axis squares. A verified positive progression of length 38 supplies the upper endpoint used below. -/

namespace SquareProgressionGaps

open OMA.S_oeis_a398604

/-- A consecutive window of any shorter positive length can retain a prescribed term. -/
theorem marked_window {S : ℕ → Prop} {m n L d j : ℕ} (hm : 0 < m) (hlen : m ≤ n)
    (hj : j < n) (ap : IsAP S n L d) :
    ∃ B i : ℕ, B ≤ L ∧ i < m ∧ B-i*d = L-j*d ∧ IsAP S m B d := by
  let offset := min j (n-m)
  have offj : offset ≤ j := min_le_left _ _
  have offn : offset ≤ n-m := min_le_right _ _
  have fits : j-offset < m := by dsimp [offset]; omega
  refine ⟨L-offset*d, j-offset, Nat.sub_le _ _, fits, ?_, ?_⟩
  · rw [Nat.sub_sub, ← Nat.add_mul, Nat.add_sub_of_le offj]
  · intro k hk
    have idx : offset+k < n := by omega
    obtain ⟨bound,hit⟩ := ap _ idx
    rw [Nat.add_mul] at bound hit
    exact ⟨by omega, by rwa [Nat.sub_sub]⟩

/-- A fixed-length exclusion below a cap applies to all longer progressions with the same
step constraint, including a coprimality condition depending on the marked value. -/
theorem propagate_exclusion {S : ℕ → Prop} {bad : ℕ → ℕ → Prop} {m cap : ℕ} (hm : 0 < m)
    (exclude : ∀ B d, B ≤ cap → IsAP S m B d → ∀ i < m, ¬bad d (B-i*d)) :
    ∀ n ≥ m, ∀ L d, L ≤ cap → IsAP S n L d → ∀ j < n, ¬bad d (L-j*d) := by
  intro n hlen L d hc ap j hj
  obtain ⟨B,i,le,lt,eq,sub⟩ := marked_window hm hlen hj ap
  rw [← eq]
  exact exclude B d (le_trans le hc) sub i lt



open OMA.S_oeis_a398604

/-- An explicit positive two-square progression at length 38. -/
theorem positive38 : IsAP SumTwoPosSq 38 35566202521 463144836 := by
  intro i hi
  interval_cases i
  · exact ⟨by decide, 113700, 150461, by decide, by decide, by decide⟩
  · exact ⟨by decide, 58054, 178137, by decide, by decide, by decide⟩
  · exact ⟨by decide, 18057, 185240, by decide, by decide, by decide⟩
  · exact ⟨by decide, 83933, 164718, by decide, by decide, by decide⟩
  · exact ⟨by decide, 77916, 166261, by decide, by decide, by decide⟩
  · exact ⟨by decide, 106410, 148079, by decide, by decide, by decide⟩
  · exact ⟨by decide, 10079, 180792, by decide, by decide, by decide⟩
  · exact ⟨by decide, 123637, 130530, by decide, by decide, by decide⟩
  · exact ⟨by decide, 37528, 174507, by decide, by decide, by decide⟩
  · exact ⟨by decide, 111654, 137591, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2831, 175860, by decide, by decide, by decide⟩
  · exact ⟨by decide, 5123, 174486, by decide, by decide, by decide⟩
  · exact ⟨by decide, 44965, 167292, by decide, by decide, by decide⟩
  · exact ⟨by decide, 89338, 146847, by decide, by decide, by decide⟩
  · exact ⟨by decide, 4169, 170484, by decide, by decide, by decide⟩
  · exact ⟨by decide, 85509, 145970, by decide, by decide, by decide⟩
  · exact ⟨by decide, 28003, 165444, by decide, by decide, by decide⟩
  · exact ⟨by decide, 6222, 166295, by decide, by decide, by decide⟩
  · exact ⟨by decide, 103713, 128348, by decide, by decide, by decide⟩
  · exact ⟨by decide, 93299, 134394, by decide, by decide, by decide⟩
  · exact ⟨by decide, 111765, 117524, by decide, by decide, by decide⟩
  · exact ⟨by decide, 59121, 149482, by decide, by decide, by decide⟩
  · exact ⟨by decide, 70727, 142740, by decide, by decide, by decide⟩
  · exact ⟨by decide, 97002, 124517, by decide, by decide, by decide⟩
  · exact ⟨by decide, 86859, 130024, by decide, by decide, by decide⟩
  · exact ⟨by decide, 33961, 151110, by decide, by decide, by decide⟩
  · exact ⟨by decide, 10644, 153007, by decide, by decide, by decide⟩
  · exact ⟨by decide, 48275, 143982, by decide, by decide, by decide⟩
  · exact ⟨by decide, 38277, 145372, by decide, by decide, by decide⟩
  · exact ⟨by decide, 75009, 128486, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2904, 147185, by decide, by decide, by decide⟩
  · exact ⟨by decide, 34906, 141387, by decide, by decide, by decide⟩
  · exact ⟨by decide, 26363, 141600, by decide, by decide, by decide⟩
  · exact ⟨by decide, 98622, 102743, by decide, by decide, by decide⟩
  · exact ⟨by decide, 57471, 128516, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2131, 139110, by decide, by decide, by decide⟩
  · exact ⟨by decide, 2955, 137420, by decide, by decide, by decide⟩
  · exact ⟨by decide, 64170, 119633, by decide, by decide, by decide⟩

end SquareProgressionGaps

namespace OMA.R_oeis_a398604_R1_H2_R1

open OMA.S_oeis_a398604

/-- These lengths admit explicit positive competitors from the finite tables. -/
def H1 : Prop := ∀ n L d t j : ℕ, 22 ≤ n → n ≤ 37 → 0 < d → 4 ∣ d →
    IsAP SumTwoSq n L d → j < n → t % 2 = 1 → t.Coprime d →
    L-j*d=t^2 → ¬ SumTwoPosSq (t^2) →
    ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧ (M < L ∨ (M=L ∧ D<d))

/-- One bounded window controls every longer progression with endpoint below the cutoff. -/
def H2 : Prop := ∀ B d : ℕ, B ≤ 50000000000 → 0 < d → 4 ∣ d →
    IsAP SumTwoSq 38 B d → ∀ j < 38, ∀ t : ℕ, t % 2 = 1 → t.Coprime d →
    B-j*d=t^2 → SumTwoPosSq (t^2)

/-- The unbounded case has both a longer window and a larger endpoint. -/
def H3 : Prop := ∀ n L d t j : ℕ, 39 ≤ n → 50000000000 < L → 0 < d → 4 ∣ d →
    L%2=1 → IsAP SumTwoSq n L d → j < n → L-j*d=t^2 → 1 < t → ¬ SumTwoPosSq (t^2) →
    (∀ p : ℕ, p.Prime → p ∣ t → p%4=3 ∧ ¬ p ∣ d ∧ j < p ∧ n-p ≤ j) →
    (∀ r : ℕ, r.Prime → r%4=3 → r ≤ n → ¬ r ∣ d →
      ∃ i < r, n-r ≤ i ∧ r^2 ∣ L-i*d ∧ ∀ k < n, (r ∣ L-k*d ↔ k=i)) →
    ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧ (M < L ∨ (M=L ∧ D<d))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398604_R1.H2 := by
  intro finite bounded tail n L d t j hn hd four endOdd ap hj ht gtOne bad factors windows
  have odd : t%2=1 := by
    by_contra! h
    have dt : 2 ∣ t := by omega
    have f := (factors 2 Nat.prime_two dt).1
    omega
  have cop : t.Coprime d := Nat.coprime_of_dvd (fun q hq hqt => (factors q hq hqt).2.1)
  by_cases short : n ≤ 37
  · exact finite n L d t j hn short hd four ap hj odd cop ht bad
  by_cases low : L ≤ 50000000000
  · obtain ⟨B,i,le,hi,eq,sub⟩ := SquareProgressionGaps.marked_window
      (by decide : 0 < 38) (by omega) hj ap
    exact (bad (bounded B d (le_trans le low) hd four sub i hi t odd cop (eq.trans ht))).elim
  by_cases h : n = 38
  · subst n
    refine ⟨35566202521,463144836,by decide,?_,Or.inl (by omega)⟩
    intro i hi
    obtain ⟨bound,x,y,_,_,eq⟩ := SquareProgressionGaps.positive38 i hi
    exact ⟨bound,x,y,eq⟩
  · exact tail n L d t j (by omega) (by omega) hd four endOdd ap hj ht gtOne bad factors windows

end OMA.R_oeis_a398604_R1_H2_R1
