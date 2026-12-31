import OMAStatements.S_oeis_a147300

open OMA.S_oeis_a147300 Finset

namespace OMA.P_oeis_a147300

private lemma rad_eq_iff (x y : ℕ) : rad x = rad y ↔ x.primeFactors = y.primeFactors :=
  ⟨fun h => by
    have := congrArg Nat.primeFactors h
    rwa [show rad x = ∏ p ∈ x.primeFactors, p from rfl, show rad y = ∏ p ∈ y.primeFactors, p from rfl,
      Nat.primeFactors_prod_primeFactors, Nat.primeFactors_prod_primeFactors] at this,
   fun h => by simp [rad, h]⟩

private lemma pf_triple (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    (m * n * (n - m)).primeFactors = m.primeFactors ∪ n.primeFactors ∪ (n - m).primeFactors := by
  rw [Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega), Nat.primeFactors_mul (by omega) (by omega)]

private lemma a_spec (n : ℕ) (hn : 2 ≤ n) : ∃ m0, 1 ≤ m0 ∧ m0 ≤ n - 1 ∧ a n = m0 ∧
    ∀ m, 1 ≤ m → m ≤ n - 1 → key n m0 ≤ key n m := by
  have hs : (Icc 1 (n - 1)).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have ha : a n = ((Icc 1 (n - 1)).image (key n)).min' (hs.image _) % n := by rw [a, dif_pos hn]
  obtain ⟨m0, hm0, hkey⟩ := mem_image.mp (min'_mem _ (hs.image (key n)))
  rw [mem_Icc] at hm0
  refine ⟨m0, hm0.1, hm0.2, ?_, fun m h1 h2 => hkey ▸ min'_le _ _ (mem_image_of_mem _ (mem_Icc.mpr ⟨h1, h2⟩))⟩
  rw [ha, ← hkey, key, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

end OMA.P_oeis_a147300

open OMA.P_oeis_a147300 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147300.main := fun n hn => by
  obtain ⟨m0, h1, h2, ha, hmin⟩ := a_spec n hn; rw [ha]
  have hlo : ∀ m, 0 < m → m < n → rad (m0 * n * (n - m0)) ≤ rad (m * n * (n - m)) ∧
      (rad (m * n * (n - m)) = rad (m0 * n * (n - m0)) → m0 ≤ m) := fun m hm hmn => by
    have hk := hmin m (by omega) (by omega); unfold key at hk
    refine ⟨?_, fun he => by rw [he] at hk; omega⟩
    by_contra hc; rw [Nat.not_le] at hc
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hc); rw [Nat.succ_mul] at this; omega
  have hhalf : m0 ≤ n / 2 := by
    by_contra hc
    have hsym : rad ((n - m0) * n * (n - (n - m0))) = rad (m0 * n * (n - m0)) := by
      rw [Nat.sub_sub_self (by omega)]; congr 1; ring
    have := (hlo (n - m0) (by omega) (by omega)).2 hsym; omega
  refine ⟨by omega, by omega, fun m hm hmn => (hlo m hm hmn).1, fun m hm hmn he => (hlo m hm hmn).2 he, hhalf, ?_⟩
  rintro ⟨k, hk⟩
  have hiff : ∀ m, 0 < m → m < n → (rad (m * n * (n - m)) = rad n ↔
      m.primeFactors ⊆ n.primeFactors ∧ (n - m).primeFactors ⊆ n.primeFactors) := fun m hm hmn => by
    rw [rad_eq_iff, pf_triple m n hm hmn]
    exact ⟨fun h => h ▸ ⟨fun x hx => by simp [hx], fun x hx => by simp [hx]⟩,
      fun ⟨ha, hb⟩ => Subset.antisymm (union_subset (union_subset ha le_rfl) hb) fun x hx => by simp [hx]⟩
  have hmid : rad (k * n * (n - k)) = rad n := by
    rw [hiff k (by omega) (by omega), show n - k = k by omega]
    have : k.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono ⟨2, by omega⟩ (by omega)
    exact ⟨this, this⟩
  have heq : rad (m0 * n * (n - m0)) = rad n := le_antisymm
    (hmid ▸ (hlo k (by omega) (by omega)).1)
    (prod_le_prod_of_subset_of_one_le'
      (Nat.primeFactors_mono ⟨m0 * (n - m0), by ring⟩ (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)))
      fun i hi _ => (Nat.prime_of_mem_primeFactors hi).one_lt.le)
  exact ⟨heq, fun m hm hmn => heq ▸ hiff m hm hmn⟩
