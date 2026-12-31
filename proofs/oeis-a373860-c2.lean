import OMAStatements.S_oeis_a373860_c2

open OMA.S_oeis_a373860_c2

namespace OMA.P_oeis_a373860_c2

noncomputable def b (k : ℕ) := next (terms k)

noncomputable def latest (k p : ℕ) :=
  ((terms k).find? fun x => x % 2 == p).getD 0

lemma latest_succ (k p : ℕ) :
    latest (k + 1) p = if b k % 2 = p then b k else latest k p := by
  change ((b k :: terms k).find? fun x => x % 2 == p).getD 0 = _
  by_cases h : b k % 2 = p <;> simp [latest, h]

lemma partner_succ (k : ℕ) : partner (terms (k + 1)) = latest k (b k % 2) := rfl

lemma bound_sum {l : List ℕ} {m : ℕ} (h : m ∈ l) : m ≤ l.sum :=
  List.single_le_sum (by simp) m h

lemma gcd_gt {d m p : ℕ} (hd : 1 < d) (hm : 0 < m) (h : d ∣ m) (hp : d ∣ p) :
    1 < m.gcd p :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd h hp))

lemma next_le {l : List ℕ} {m d : ℕ} (hm : 0 < m) (hn : m ∉ l)
    (hd : 1 < d) (h : d ∣ m) (hp : d ∣ partner l) : next l ≤ m :=
  Nat.sInf_le (show m ∈ {x | 0 < x ∧ x ∉ l ∧ 1 < x.gcd (partner l)} from
    ⟨hm, hn, gcd_gt hd hm h hp⟩)

lemma next_spec {l : List ℕ} (h : 1 < partner l) :
    0 < next l ∧ next l ∉ l ∧ 1 < (next l).gcd (partner l) := by
  let m := partner l * (l.sum + 1)
  have hm : l.sum < m := by
    have := Nat.le_mul_of_pos_left (l.sum + 1) (show 0 < partner l by omega)
    omega
  exact Nat.sInf_mem (s := {x | 0 < x ∧ x ∉ l ∧ 1 < x.gcd (partner l)})
    ⟨m, by omega, fun hx => (not_le_of_gt hm) (bound_sum hx),
     gcd_gt h (by omega) (Nat.dvd_mul_right _ _) dvd_rfl⟩

lemma invariants (k : ℕ) : (1 < partner (terms k)) ∧
    ∀ p < 2, 1 < latest k p ∧ latest k p % 2 = p := by
  induction k with
  | zero =>
    refine ⟨by decide, fun p hp => ?_⟩
    interval_cases p <;> decide
  | succ k ih =>
    refine ⟨?_, fun p hp => ?_⟩
    · rw [partner_succ]
      exact (ih.2 _ (Nat.mod_lt _ (by decide))).1
    · rw [latest_succ]
      split_ifs with he
      · have := (next_spec ih.1).2.2
        have := Nat.gcd_le_left (partner (terms k)) (next_spec ih.1).1
        exact ⟨by unfold b; omega, he⟩
      · exact ih.2 _ hp

lemma spec (k : ℕ) : 0 < b k ∧ b k ∉ terms k ∧ 1 < (b k).gcd (partner (terms k)) :=
  next_spec (invariants k).1

lemma mem_terms {m k : ℕ} : m ∈ terms k ↔ m ∈ terms 0 ∨ ∃ i < k, b i = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    change m ∈ b k :: terms k ↔ _
    simp only [List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k, by omega, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · by_cases h : i = k
        · exact Or.inl (by rw [h])
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

lemma b_inj : Function.Injective b := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((spec j).2.1 (mem_terms.mpr (Or.inr ⟨i, hij, h⟩))).elim
  · exact hij
  · exact ((spec i).2.1 (mem_terms.mpr (Or.inr ⟨j, hij, h.symm⟩))).elim

lemma eventually_gt (m : ℕ) : ∃ N : ℕ, ∀ k ≥ N, m < b k :=
  Filter.tendsto_atTop_atTop.mp b_inj.nat_tendsto_atTop (m + 1)

lemma prime_shared (k : ℕ) : ∃ p, p.Prime ∧ p ∣ b k ∧ p ∣ partner (terms k) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (spec k).2.2)
  exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left ..), hd.trans (Nat.gcd_dvd_right ..)⟩

lemma even_often (N : ℕ) : ∃ k ≥ N, b k % 2 = 0 := by
  by_contra! hn
  let B := (terms N).sum
  have absent {m : ℕ} (hm : B < m) (he : m % 2 = 0) (k : ℕ) : m ∉ terms k := by
    intro h
    have hN : m ∈ terms N := by
      rcases mem_terms.mp h with h0 | ⟨i, hi, rfl⟩
      · exact mem_terms.mpr (Or.inl h0)
      · exact mem_terms.mpr (Or.inr ⟨i, by by_contra! hi'; exact hn i hi' he, rfl⟩)
    exact (not_le_of_gt hm) (bound_sum hN)
  let M := 2 * (B + 1).factorial
  have hM : B < M := by
    have := Nat.self_le_factorial (B + 1)
    omega
  obtain ⟨K, hK⟩ := eventually_gt M
  have primes (k : ℕ) (hk : K ≤ k) (hk' : N ≤ k) : (b k).Prime := by
    obtain ⟨p, hp, hd, hpart⟩ := prime_shared k
    have hpB : B + 1 < p := by
      by_contra! hpB
      have hdiv : p ∣ M :=
        (hp.dvd_factorial.mpr hpB).trans (Nat.dvd_mul_left _ _)
      exact (not_le_of_gt (hK k hk))
        (next_le (by omega) (absent hM (by simp [M]) k) hp.one_lt hdiv hpart)
    have hle : b k ≤ 2 * p :=
      next_le (by omega) (absent (by omega) (by simp) k)
        hp.one_lt (Nat.dvd_mul_left _ _) hpart
    obtain ⟨r, hr⟩ := hd
    have hr1 : r = 1 := by
      rcases r with _ | _ | r
      · simp at hr
        exact (hn k hk' (by simp [hr])).elim
      · rfl
      · have hr2 : r = 0 := by nlinarith [hp.one_lt]
        exfalso
        exact hn k hk' (by simp [hr, hr2, Nat.mul_comm])
    simpa [hr, hr1] using hp
  let i := max N K
  have hi : N ≤ i := le_max_left _ _
  have hj : K ≤ i := le_max_right _ _
  have odd (j : ℕ) (hj : N ≤ j) : b j % 2 = 1 := by have := hn j hj; omega
  have hpart : partner (terms (i + 2)) = b i := by
    rw [show i + 2 = (i + 1) + 1 by omega, partner_succ, latest_succ, odd i hi,
      odd (i + 1) (by omega), if_pos rfl]
  obtain ⟨p, hp, hd, hq⟩ := prime_shared (i + 2)
  rw [hpart] at hq
  exact (by omega : i + 2 ≠ i) (b_inj
    (((Nat.prime_dvd_prime_iff_eq hp (primes _ (by omega) (by omega))).mp hd).symm.trans
      ((Nat.prime_dvd_prime_iff_eq hp (primes _ hj hi)).mp hq)))

lemma every_even {m : ℕ} (hm : 0 < m) (he : m % 2 = 0) : ∃ k, m ∈ terms k := by
  by_contra! hn
  obtain ⟨N, hN⟩ := eventually_gt m
  obtain ⟨i, hi, hp⟩ := even_often N
  have hpart : partner (terms (i + 1)) % 2 = 0 := by
    rw [partner_succ, hp]
    exact ((invariants i).2 0 (by decide)).2
  exact (not_le_of_gt (hN (i + 1) (by omega)))
    (next_le hm (hn _) (by decide : 1 < 2)
      (Nat.dvd_iff_mod_eq_zero.mpr he) (Nat.dvd_iff_mod_eq_zero.mpr hpart))

lemma latest_between {i j : ℕ} (hi : b i % 2 = 0) (hij : i < j)
    (h : ∀ t, i < t → t < j → b t % 2 ≠ 0) : latest j 0 = b i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [latest_succ]
    by_cases he : j = i
    · subst j
      simp [hi]
    · rw [if_neg (h j (by omega) (by omega))]
      exact ih (by omega) (fun t ht hlt => h t ht (by omega))

lemma every_pos {m : ℕ} (hm : 0 < m) : ∃ k, m ∈ terms k := by
  by_contra! hn
  have hm1 : 1 < m := by
    have h1 : 1 ∈ terms 0 := by decide
    have := hn 0
    by_contra! hh
    exact this (by rwa [show m = 1 by omega])
  obtain ⟨N, hN⟩ := eventually_gt m
  let e := (2 * m) * ((terms N).sum + 1)
  have heB : (terms N).sum < e := by
    have := Nat.le_mul_of_pos_left ((terms N).sum + 1) (show 0 < 2 * m by omega)
    omega
  have he : e % 2 = 0 := by simp [e, Nat.mul_assoc]
  obtain ⟨k, hk⟩ := every_even (show 0 < e by omega) he
  have hnot : e ∉ terms N := fun h => (not_le_of_gt heB) (bound_sum h)
  have hex : ∃ i ≥ N, b i = e := by
    rcases mem_terms.mp hk with h | ⟨i, hi, h⟩
    · exact (hnot (mem_terms.mpr (Or.inl h))).elim
    · exact ⟨i, by by_contra! hlt; exact hnot (mem_terms.mpr (Or.inr ⟨i, hlt, h⟩)), h⟩
  obtain ⟨i, hi, hie⟩ := hex
  let E : ∃ j, i + 1 ≤ j ∧ b j % 2 = 0 := even_often (i + 1)
  let j := Nat.find E
  have hj := Nat.find_spec E
  have hp : partner (terms (j + 1)) = e := by
    rw [partner_succ, hj.2, ← hie]
    exact latest_between (hie ▸ he) (by omega) (fun t ht hlt hEven =>
      Nat.find_min E hlt ⟨by omega, hEven⟩)
  exact (not_le_of_gt (hN (j + 1) (by omega)))
    (next_le hm (hn _) hm1 dvd_rfl (by rw [hp]; exact (show m ∣ 2 * m from Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _)))

lemma length_terms (k : ℕ) : (terms k).reverse.length = k + 4 := by
  induction k <;> simp [terms, *] <;> omega

lemma stable {i k l : ℕ} (h : k ≤ l) (hi : i < k + 4) :
    (terms l).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    rw [length_terms]
    omega

lemma a_small {n : ℕ} (hp : 1 ≤ n) (hn : n ≤ 4) : a n = n := by
  rw [a, stable (k := 0) (Nat.zero_le n) (by omega)]
  interval_cases n <;> rfl

lemma a_large (k : ℕ) : a (k + 5) = b k := by
  unfold a
  rw [stable (k := k + 1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · rw [length_terms]
    have : k + 5 - 1 - (k + 4) = 0 := by omega
    rw [this]
    rfl
  · rw [length_terms]
    omega

lemma b_large (k : ℕ) : 4 < b k := by
  have h := (spec k).1
  by_contra! hle
  exact (spec k).2.1 (mem_terms.mpr (Or.inl (by interval_cases b k <;> decide)))

end OMA.P_oeis_a373860_c2

open OMA.P_oeis_a373860_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a373860_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    by_cases hs : n ≤ 4
    · rwa [a_small hn hs]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [a_large]
      exact (spec k).1
  · intro n hn m hm h
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    by_cases hs : n ≤ 4 <;> by_cases ht : m ≤ 4
    · simpa [a_small hn hs, a_small hm ht] using h
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      rw [a_small hn hs, a_large] at h
      have := b_large k
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      rw [a_small hm ht, a_large] at h
      have := b_large k
      omega
    · obtain ⟨i, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      rw [a_large, a_large] at h
      rw [b_inj h]
  · intro m hm
    change 1 ≤ m at hm
    obtain ⟨k, hk⟩ := every_pos hm
    rcases mem_terms.mp hk with h | ⟨i, hi, rfl⟩
    · have hh : m ≤ 4 := by simp [terms] at h; omega
      exact ⟨m, hm, a_small hm hh⟩
    · exact ⟨i + 5, by change 1 ≤ i + 5; omega, a_large i⟩
