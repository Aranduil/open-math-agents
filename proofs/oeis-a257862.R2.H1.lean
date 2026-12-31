import OMAReductions.R_oeis_a257862_R2

/-!
If the ratio of a term to the radical two places earlier were bounded, every new
prime factor would be bounded. All radicals and then all terms would be bounded.
At a sufficiently large jump, the prime support of the intervening term splits
the primes into two classes covering every monochromatic integer up to a fixed bound.
Compactness gives a single coloring for all bounds.
-/

namespace OMA.R_oeis_a257862_R2

open OMA.S_oeis_a257862

private def rad (x : ℕ) := ∏ p ∈ x.primeFactors, p

private lemma rad_pos (x : ℕ) : 0 < rad x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma comparable (n : ℕ) (hn : 1 ≤ n) :
    (a (n+2)).primeFactors ⊆ (a n).primeFactors ∨
    (a n).primeFactors ⊆ (a (n+2)).primeFactors := by
  have hpos := (local_invariants (n+2)).1
  rw [greedy_formula n hn] at hpos ⊢
  by_contra! h
  have hne : {m : ℕ | 0 < m ∧ m ∉ pre (n+2) ∧ m.Coprime (a (n+1)) ∧
      (m.primeFactors ⊆ (a n).primeFactors ∨ (a n).primeFactors ⊆ m.primeFactors)}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at hpos
    simp at hpos
  exact (Nat.sInf_mem hne).2.2.2.elim h.1 h.2

/-- The next value exceeds any prescribed multiple of the radical two steps back. -/
theorem large_jump (K : ℕ) : ∃ n, 1 ≤ n ∧ rad (a n) * K < a (n+2) := by
  by_contra! h
  let C := max K 3
  have hfac (i : ℕ) : ∀ p ∈ (a i).primeFactors, p ≤ C := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro p hp
      by_cases hi : i ≤ 2
      · have hsmall : a i ≤ 3 := by interval_cases i <;> norm_num [a, pre, next]
        exact (Nat.le_of_mem_primeFactors hp).trans (hsmall.trans (le_max_right ..))
      obtain ⟨n, rfl⟩ : ∃ n, i = n+2 := ⟨i-2, by omega⟩
      by_cases hold : p ∈ (a n).primeFactors
      · exact ih n (by omega) p hold
      have hsub := (comparable n (by omega)).resolve_left (fun hs => hold (hs hp))
      have hr : rad (a n) ∣ a (n+2) :=
        (Nat.prod_primeFactors_dvd_iff (local_invariants (n+2)).1.ne').mpr hsub
      have hnr : ¬ p ∣ rad (a n) := by
        intro hd
        apply hold
        rw [← Nat.primeFactors_prod_primeFactors (a n)]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,(rad_pos _).ne'⟩
      have hc := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hnr
      have hd := hc.symm.mul_dvd_of_dvd_of_dvd hr (Nat.dvd_of_mem_primeFactors hp)
      have hle := Nat.le_of_dvd (local_invariants (n+2)).1 hd
      exact (Nat.le_of_mul_le_mul_left (hle.trans (h n (by omega))) (rad_pos _)).trans (le_max_left ..)
  let L := (Finset.Icc 1 C).prod id
  have hrad (n : ℕ) : rad (a n) ≤ L := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, hfac _ p hp⟩
    · exact fun _ _ => Nat.zero_le _
    · intro p hp _
      exact (Finset.mem_Icc.mp hp).1
  obtain ⟨B,hB⟩ := bound_index (L*K)
  have hend := hB (B+1+2) ((h (B+1) (by omega)).trans (Nat.mul_le_mul_right K (hrad _)))
  omega

/-- One term divides the primes into two classes. Up to any requested bound, all numbers
whose prime factors lie entirely in either class occur in the sequence. -/
theorem finite_cover (M : ℕ) : ∃ j, ∀ m : ℕ, 0 < m → m ≤ M →
    (m.Coprime (a j) ∨ m.primeFactors ⊆ (a j).primeFactors) → ∃ i, a i = m := by
  obtain ⟨N,hN⟩ := bound_index M
  let H := (Finset.range (N+4)).sup a
  have hlate {i : ℕ} (hi : H < a i) : N+4 ≤ i := by
    by_contra! he
    exact hi.not_ge (Finset.le_sup (f := a) (Finset.mem_range.mpr he))
  let K := max H (M^(H+1))
  obtain ⟨n,hn,hjump⟩ := large_jump K
  have hr := rad_pos (a n)
  have hlarge : H < a (n+2) :=
    (le_max_left H _).trans_lt ((Nat.le_mul_of_pos_left K hr).trans_lt hjump)
  have hindex := hlate hlarge
  refine ⟨n+1, ?_⟩
  intro m hm hmM hcase
  have of_late (i : ℕ) (hi : N < i) (hs : m.primeFactors ⊆ (a i).primeFactors) :
      ∃ j, a j = m := by
    apply supported_occurrence (by omega) hm hs
    by_contra! he
    have := hN (i+2) (he.trans hmM)
    omega
  rcases hcase with hc | hs
  · by_cases hm1 : m = 1
    · exact ⟨0, by simp [a,pre,next,hm1]⟩
    let D := m^(H+1)
    have hD : 0 < D := pow_pos hm _
    have hDK : D ≤ K := (Nat.pow_le_pow_left hmM _).trans (le_max_right ..)
    have hHD : H < D := by
      have := Nat.lt_pow_self (n := H+1) (a := m) (by omega : 1 < m)
      omega
    let W := rad (a n) * D
    have hW : 0 < W := Nat.mul_pos hr hD
    have hWD : D ∣ W := dvd_mul_left _ _
    have hrW : rad (a n) ∣ W := dvd_mul_right _ _
    have hsub := (Nat.prod_primeFactors_dvd_iff hW.ne').mp hrW
    have hwcop : W.Coprime (a (n+1)) :=
      ((local_invariants n).2.2.coprime_dvd_left (Nat.prod_primeFactors_dvd _)).mul_left
        (hc.pow_left _)
    obtain ⟨i,hi⟩ := occurrence_below hn hW hwcop (Or.inr hsub)
      ((Nat.mul_le_mul_left _ hDK).trans_lt hjump)
    have hi' : H < a i := hi ▸ hHD.trans_le (Nat.le_of_dvd hW hWD)
    apply of_late i (by have := hlate hi'; omega)
    rw [hi]
    exact Nat.primeFactors_mono ((dvd_pow_self m (Nat.succ_ne_zero H)).trans hWD) hW.ne'
  · exact of_late (n+1) (by omega) hs

open Filter Topology

/-- A single partition of all primes covers every positive integer supported on either side. -/
theorem prime_partition : ∃ c : ℕ → Bool, ∀ m, 0 < m →
    (∃ b, ∀ p ∈ m.primeFactors, c p = b) → ∃ i, a i = m := by
  classical
  choose center hcenter using finite_cover
  let f (k p : ℕ) : Bool := decide (p ∈ (a (center k)).primeFactors)
  obtain ⟨c,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (X := ℕ → Bool) f
  refine ⟨c, ?_⟩
  intro m hm hmono
  obtain ⟨b,hb⟩ := hmono
  have hcoord (p : ℕ) : ∀ᶠ k in atTop, f (φ k) p = c p := by
    have ht := tendsto_pi_nhds.mp hlim p
    rwa [nhds_discrete, tendsto_pure] at ht
  have hagree : ∀ᶠ k in atTop, ∀ p ∈ m.primeFactors, f (φ k) p = c p :=
    (eventually_all_finset _).mpr fun p _ => hcoord p
  obtain ⟨k,hk,hkM⟩ := (hagree.and (eventually_ge_atTop m)).exists
  apply hcenter (φ k) m hm (hkM.trans (hφ.id_le k))
  cases b with
  | false =>
    left
    apply Nat.coprime_of_dvd
    intro p hp hpm hpd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩
    have hmem' := Nat.mem_primeFactors.mpr ⟨hp,hpd,(local_invariants _).1.ne'⟩
    have hf := (hk p hmem).trans (hb p hmem)
    exact (of_decide_eq_false hf) hmem'
  | true =>
    right
    intro p hp
    simpa [f] using (hk p hp).trans (hb p hp)

end OMA.R_oeis_a257862_R2

theorem OMA.solution : OMA.R_oeis_a257862_R2.H1 := OMA.R_oeis_a257862_R2.prime_partition
