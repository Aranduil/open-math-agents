import OMAReductions.R_mo_268929_R2

-- Step mo-268929.R2.H1: hypothesis H1 of reduction mo-268929.R2
-- Credit: @PythonProgrammer77
-- H1 := ∀ m : ℕ, 1 < m → ∃ t, m < t ∧ t < 2*m ∧ omega t = omega m

-- The parent file already proves short_gap by Bertrand's postulate.
-- We use that lemma of @Aranduil to determine the full range of
-- prime-factor counts on every open doubling interval.

namespace OMA.PrimeCounts268929
open OMA.S_mo_268929 Finset

/-- Any count witnessed below the upper endpoint occurs in the open interval.
Take its last occurrence up to x, if the given witness is too small. -/
lemma move_into_interval {x y : ℕ} (hy : 1 < y) (h : y < 2*x) :
    ∃ t, x < t ∧ t < 2*x ∧ omega t = omega y := by
  by_cases hxy : x < y
  · exact ⟨y,hxy,h,rfl⟩
  let S := (Icc 2 x).filter fun d => omega d = omega y
  have hs : S.Nonempty := ⟨y, mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,le_of_not_gt hxy⟩,rfl⟩⟩
  let d := S.max' hs
  have hd : d ∈ S := S.max'_mem hs
  obtain ⟨hi,he⟩ := mem_filter.mp hd
  obtain ⟨hd2,hdx⟩ := mem_Icc.mp hi
  obtain ⟨t,ht,hu,het⟩ := OMA.R_mo_268929_R2.short_gap d hd2
  refine ⟨t,?_,by omega,het.trans he⟩
  by_contra! htx
  have htS : t ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,htx⟩,het.trans he⟩
  exact ht.not_ge (S.le_max' _ htS)

/-- There are no gaps, even when the bound on the count comes from
an arbitrary number below twice the left endpoint. -/
theorem no_gaps {x y k : ℕ} (hy : 1 < y) (h : y < 2*x)
    (hk : 0 < k) (hk' : k ≤ omega y) :
    ∃ t, x < t ∧ t < 2*x ∧ omega t = k := by
  obtain ⟨s,hs,hsz⟩ := exists_subset_card_eq (show k ≤ y.primeFactors.card from hk')
  let d := ∏ p ∈ s, p
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hmem => Nat.prime_of_mem_primeFactors (hs hmem)
  have hd : omega d = k := by
    unfold omega d
    rw [Nat.primeFactors_prod hp,hsz]
  have hd0 : 0 < d := prod_pos fun p hm => (hp p hm).pos
  have hd1 : 1 < d := by
    by_contra! hle
    rw [show d = 1 by omega] at hd
    simp [omega] at hd
    omega
  have hdv : d ∣ y :=
    dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs) (Nat.prod_primeFactors_dvd y)
  have hdy := Nat.le_of_dvd (by omega : 0 < y) hdv
  obtain ⟨t,ht,hu,he⟩ := move_into_interval hd1 (hdy.trans_lt h)
  exact ⟨t,ht,hu,he.trans hd⟩

end OMA.PrimeCounts268929

theorem OMA.solution : OMA.R_mo_268929_R2.H1 := by
  intro m hm
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hk : 0 < OMA.S_mo_268929.omega m :=
    Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  exact OMA.PrimeCounts268929.no_gaps hm (by omega) hk le_rfl
