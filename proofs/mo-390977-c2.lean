import OMAStatements.S_mo_390977_c2
import Mathlib

open Finset PowerSeries
namespace DistinctMult
open OMA.S_mo_390977_c2

/-! ### the generating function -/

lemma coeff_series {w : ℕ} (hw : 0 < w) (d : ℕ) :
    coeff d (X ^ w * (1 - X ^ w)⁻¹ : ℚ⟦X⟧) = if 0 < d ∧ w ∣ d then 1 else 0 := by
  have h0 : constantCoeff (1 - X ^ w : ℚ⟦X⟧) ≠ 0 := by simp [hw.ne']
  have : (PowerSeries.mk fun d => if 0 < d ∧ w ∣ d then (1 : ℚ) else 0) = X ^ w * (1 - X ^ w)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq h0]
    ext d
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    by_cases h1 : w ≤ d
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp [hw]
      · have h3 : w + e ≠ w := by omega
        have h4 : 0 < w + e := by omega
        simp [h4, he.ne', show 0 < e from he]
    · have h3 : d ≠ w := by omega
      have h4 : ¬ (0 < d ∧ w ∣ d) := fun h => h1 (Nat.le_of_dvd h.1 h.2)
      simp [h1, h3, h4]
  rw [← this, coeff_mk]

variable {k : ℕ}

/-- vectors of parts, not necessarily distinct -/
def W (a : Fin k → ℕ) (n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => range (n + 1)).filter
    fun p => (∀ i, 0 < p i ∧ a i ∣ p i) ∧ ∑ i, p i = n

lemma mem_W {a : Fin k → ℕ} {n : ℕ} {p : Fin k → ℕ} :
    p ∈ W a n ↔ (∀ i, 0 < p i ∧ a i ∣ p i) ∧ ∑ i, p i = n := by
  simp only [W, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  rintro ⟨-, h⟩ i
  have := single_le_sum (f := p) (fun i _ => Nat.zero_le _) (mem_univ i)
  omega

lemma ways_image (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    (fun m i => a i * m i) '' ways a n = ↑((W a n).filter Function.Injective) := by
  ext p
  simp only [Set.mem_image, coe_filter, Set.mem_ofPred_eq, mem_W, ways]
  constructor
  · rintro ⟨m, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨⟨fun i => ⟨Nat.mul_pos (ha i) (h1 i), Dvd.intro _ rfl⟩, h2⟩, fun i j hij => ?_⟩
    by_contra h
    exact h3 i j h hij
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have e : ∀ i, a i * (p i / a i) = p i := fun i => Nat.mul_div_cancel' (h1 i).2
    refine ⟨fun i => p i / a i, ⟨fun i => Nat.div_pos (Nat.le_of_dvd (h1 i).1 (h1 i).2) (ha i),
      by simp_rw [e]; exact h2, fun i j hij => ?_⟩, funext e⟩
    rw [e, e]; exact fun h => hij (h3 h)

lemma mul_inj (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    Function.Injective (fun (m : Fin k → ℕ) i => a i * m i) := by
  intro m m' h
  funext i
  exact Nat.eq_of_mul_eq_mul_left (ha i) (congrFun h i)

lemma ways_finite (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) : (ways a n).Finite := by
  refine Set.Finite.of_finite_image ?_ (mul_inj a ha).injOn
  rw [ways_image a ha]; exact finite_toSet _

lemma count_eq (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    count a n = ((W a n).filter Function.Injective).card := by
  rw [count, ← Set.ncard_image_of_injective _ (mul_inj a ha), ways_image a ha, Set.ncard_coe_finset]

/-- signs cancel unless the vector is injective -/
lemma sign_sum (p : Fin k → ℕ) :
    ∑ σ : Equiv.Perm (Fin k), (if ∀ i, p (σ i) = p i then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0) =
      if Function.Injective p then 1 else 0 := by
  split_ifs with h
  · rw [sum_eq_single 1]
    · simp
    · intro σ _ hσ
      rw [if_neg]
      intro h2
      exact hσ (Equiv.ext fun i => h (h2 i))
    · simp
  · simp only [Function.Injective] at h
    push Not at h
    obtain ⟨i, j, hij, hne⟩ := h
    have hsw : ∀ x, p (Equiv.swap i j x) = p x := by
      intro x
      by_cases h1 : x = i
      · subst h1; simp [hij]
      · by_cases h2 : x = j
        · subst h2; simp [hij]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    set F : Equiv.Perm (Fin k) → ℚ := fun σ =>
      if ∀ i, p (σ i) = p i then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0
    have h1 : ∑ σ, F σ = ∑ σ, F (Equiv.swap i j * σ) :=
      (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j)) F).symm
    have h2 : ∀ σ, F (Equiv.swap i j * σ) = - F σ := by
      intro σ
      simp only [F, Equiv.Perm.mul_apply, hsw, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
      split_ifs <;> simp
    simp_rw [h2, sum_neg_distrib] at h1
    linarith

noncomputable def C (σ : Equiv.Perm (Fin k)) (i : Fin k) : Finset (Fin k) :=
  @Finset.filter _ (fun j => σ.SameCycle i j) (fun _ => Classical.propDecidable _) univ

lemma mem_C {σ : Equiv.Perm (Fin k)} {i j : Fin k} : j ∈ C σ i ↔ σ.SameCycle i j := by
  simp [C]

lemma C_eq {σ : Equiv.Perm (Fin k)} {i j : Fin k} : C σ j = C σ i ↔ j ∈ C σ i := by
  constructor
  · intro h; rw [← h, mem_C]
  · intro h
    rw [mem_C] at h
    ext x
    rw [mem_C, mem_C]
    exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

lemma mem_cycles {σ : Equiv.Perm (Fin k)} {S : Finset (Fin k)} :
    S ∈ cycles σ ↔ ∃ i, C σ i = S := by
  simp only [cycles, mem_image, mem_univ, true_and]
  refine exists_congr fun i => ?_
  constructor <;> rintro rfl <;> ext j <;> simp [mem_C]

lemma C_mem (σ : Equiv.Perm (Fin k)) (i : Fin k) : C σ i ∈ cycles σ := mem_cycles.2 ⟨i, rfl⟩

lemma C_pos (σ : Equiv.Perm (Fin k)) (i : Fin k) : 0 < (C σ i).card :=
  card_pos.2 ⟨i, mem_C.2 (Equiv.Perm.SameCycle.refl _ _)⟩

lemma sum_cycles (σ : Equiv.Perm (Fin k)) (f : Fin k → ℕ) :
    ∑ S ∈ cycles σ, ∑ i ∈ S, f i = ∑ i, f i := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := cycles σ) (g := C σ) (fun i _ => C_mem σ i) f]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨i, rfl⟩ := mem_cycles.1 hS
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp [C_eq]

lemma const_cycle {σ : Equiv.Perm (Fin k)} {p : Fin k → ℕ} (h : ∀ i, p (σ i) = p i) {i j : Fin k}
    (hij : j ∈ C σ i) : p j = p i := by
  obtain ⟨n, -, hn⟩ := (mem_C.1 hij).exists_pow_eq'
  have : ∀ n : ℕ, p ((σ ^ n) i) = p i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
  rw [← hn, this]

lemma weight_pos {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) {σ : Equiv.Perm (Fin k)}
    {S : Finset (Fin k)} (hS : S ∈ cycles σ) : 0 < weight a S := by
  obtain ⟨i, rfl⟩ := mem_cycles.1 hS
  refine Nat.mul_pos (C_pos σ i) (Nat.pos_of_ne_zero ?_)
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, -, hx⟩
  have := ha x; omega

lemma coeff_perm (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    coeff n (∏ S ∈ cycles σ, (X ^ weight a S * (1 - X ^ weight a S)⁻¹) : ℚ⟦X⟧) =
      (((W a n).filter fun p => ∀ i, p (σ i) = p i).card : ℚ) := by
  classical
  rw [PowerSeries.coeff_prod]
  have e1 : ∀ l ∈ finsuppAntidiag (cycles σ) n,
      ∏ S ∈ cycles σ, coeff (l S) (X ^ weight a S * (1 - X ^ weight a S)⁻¹ : ℚ⟦X⟧) =
        if ∀ S ∈ cycles σ, 0 < l S ∧ weight a S ∣ l S then 1 else 0 := by
    intro l _
    rw [prod_congr rfl fun S hS => coeff_series (weight_pos ha hS) (l S)]
    split_ifs with h
    · exact prod_eq_one fun S hS => if_pos (h S hS)
    · push Not at h
      obtain ⟨S, hS, h2⟩ := h
      exact prod_eq_zero hS (if_neg fun h3 => h2 h3.1 h3.2)
  rw [sum_congr rfl e1, sum_boole]
  congr 1
  refine card_bij' (fun l _ i => l (C σ i) / (C σ i).card)
    (fun p _ => Finsupp.onFinset (cycles σ) (fun S => if S ∈ cycles σ then ∑ i ∈ S, p i else 0)
      (fun S h => by by_contra h'; simp [h'] at h)) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter, mem_finsuppAntidiag] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    have hC : ∀ {i j}, j ∈ C σ i → C σ j = C σ i := fun h => C_eq.2 h
    rw [mem_filter, mem_W]
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · obtain ⟨h4, t, h5⟩ := h3 _ (C_mem σ i)
      have h6 : l (C σ i) / (C σ i).card = (C σ i).lcm a * t := by
        rw [h5, weight, mul_assoc, Nat.mul_div_cancel_left _ (C_pos σ i)]
      show 0 < l (C σ i) / (C σ i).card ∧ a i ∣ l (C σ i) / (C σ i).card
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd h4 ⟨(C σ i).lcm a * t, by rw [h5, weight, mul_assoc]⟩)
          (C_pos σ i)
      · rw [h6]
        exact Dvd.dvd.mul_right (dvd_lcm (mem_C.2 (Equiv.Perm.SameCycle.refl _ _))) _
    · rw [← sum_cycles σ, ← h1]
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨h4, t, h5⟩ := h3 _ hS
      obtain ⟨i, rfl⟩ := mem_cycles.1 hS
      rw [sum_congr rfl fun j hj => by rw [hC hj], sum_const, smul_eq_mul]
      exact Nat.mul_div_cancel' ⟨(C σ i).lcm a * t, by rw [h5, weight, mul_assoc]⟩
    · have : C σ (σ i) = C σ i := C_eq.2 (mem_C.2 ((Equiv.Perm.SameCycle.refl _ _).apply_right))
      simp only [this]
  · intro p hp
    rw [mem_filter, mem_W] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    rw [mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, fun S hS => ?_⟩
    · change ∑ S ∈ cycles σ, (if S ∈ cycles σ then ∑ i ∈ S, p i else 0) = n
      rw [sum_congr rfl fun S hS => if_pos hS, sum_cycles, h2]
    · simp only [Finsupp.onFinset_apply, if_pos hS]
      obtain ⟨i, rfl⟩ := mem_cycles.1 hS
      rw [sum_congr rfl fun j hj => const_cycle h3 hj, sum_const, smul_eq_mul]
      refine ⟨Nat.mul_pos (C_pos σ i) (h1 i).1, Nat.mul_dvd_mul_left _ (Finset.lcm_dvd fun j hj => ?_)⟩
      rw [← const_cycle h3 hj]; exact (h1 j).2
  · intro l hl
    simp only [mem_filter, mem_finsuppAntidiag] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    ext S
    simp only [Finsupp.onFinset_apply]
    split_ifs with hS
    · obtain ⟨h4, t, h5⟩ := h3 _ hS
      obtain ⟨i, rfl⟩ := mem_cycles.1 hS
      rw [sum_congr rfl fun j hj => by rw [C_eq.2 hj], sum_const, smul_eq_mul]
      exact Nat.mul_div_cancel' ⟨(C σ i).lcm a * t, by rw [h5, weight, mul_assoc]⟩
    · by_contra h
      exact hS (h2 (Finsupp.mem_support_iff.2 (Ne.symm h)))
  · intro p hp
    rw [mem_filter, mem_W] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    funext i
    simp only [Finsupp.onFinset_apply, if_pos (C_mem σ i)]
    rw [sum_congr rfl fun j hj => const_cycle h3 hj, sum_const, smul_eq_mul]
    exact Nat.mul_div_cancel_left _ (C_pos σ i)

theorem genfun (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (PowerSeries.mk fun n => (count a n : ℚ)) =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℚ⟦X⟧) *
        ∏ S ∈ cycles σ, (X ^ weight a S * (1 - X ^ weight a S)⁻¹) := by
  ext n
  rw [coeff_mk, map_sum, count_eq a ha]
  have e : ∀ σ : Equiv.Perm (Fin k), coeff n (((Equiv.Perm.sign σ : ℤ) : ℚ⟦X⟧) *
        ∏ S ∈ cycles σ, (X ^ weight a S * (1 - X ^ weight a S)⁻¹)) =
      ∑ p ∈ W a n, if ∀ i, p (σ i) = p i then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0 := by
    intro σ
    have hc : ((Equiv.Perm.sign σ : ℤ) : ℚ⟦X⟧) = PowerSeries.C ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
      simp
    rw [hc, coeff_C_mul, coeff_perm a ha, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [e]
  rw [sum_comm, sum_congr rfl fun p _ => sign_sum p, sum_boole]

lemma count_zero (a : Fin k → ℕ) (n : ℕ) (h : ¬ univ.gcd a ∣ n) : count a n = 0 := by
  have : ways a n = ∅ := by
    ext m
    simp only [ways, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, h2, -⟩
    exact h (h2 ▸ dvd_sum fun i _ => (gcd_dvd (mem_univ i)).mul_right _)
  rw [count, this, Set.ncard_empty]

/-! ### the asymptotic behaviour -/

/-- all positive solutions of `∑ a_i m_i = n` -/
def T (a : Fin k → ℕ) (n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => range (n + 1)).filter
    fun m => (∀ i, 0 < m i) ∧ ∑ i, a i * m i = n

lemma mem_T {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) {n : ℕ} {m : Fin k → ℕ} :
    m ∈ T a n ↔ (∀ i, 0 < m i) ∧ ∑ i, a i * m i = n := by
  simp only [T, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  rintro ⟨-, h⟩ i
  have h1 := single_le_sum (f := fun i => a i * m i) (fun i _ => Nat.zero_le _) (mem_univ i)
  have h2 : 1 * m i ≤ a i * m i := Nat.mul_le_mul_right _ (ha i)
  omega

lemma count_eqT (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    count a n = ((T a n).filter fun m => ∀ i j, i ≠ j → a i * m i ≠ a j * m j).card := by
  rw [count, ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [ways, coe_filter, mem_T ha, Set.mem_ofPred_eq, and_assoc]

lemma pair_bound (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) {i j : Fin k} (hij : i ≠ j) :
    ((T a n).filter fun m => a i * m i = a j * m j).card ≤ (n + 1) ^ (k - 2) := by
  classical
  have hcard : (Fintype.piFinset fun x : Fin k =>
      if x = i ∨ x = j then ({0} : Finset ℕ) else range (n + 1)).card = (n + 1) ^ (k - 2) := by
    rw [Fintype.card_piFinset]
    have : ∀ x : Fin k, (if x = i ∨ x = j then ({0} : Finset ℕ) else range (n + 1)).card =
        if x = i ∨ x = j then 1 else n + 1 := by
      intro x; split_ifs <;> simp
    simp_rw [this]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    have e : (univ.filter fun x : Fin k => ¬ (x = i ∨ x = j)) = univ \ {i, j} := by
      ext x; simp
    rw [e, card_sdiff_of_subset (subset_univ _), card_pair hij, card_univ, Fintype.card_fin]
  rw [← hcard]
  refine card_le_card_of_injOn (fun m x => if x = i ∨ x = j then 0 else m x) ?_ ?_
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, T, mem_filter, Fintype.mem_piFinset] at hm
    simp only [mem_coe, Fintype.mem_piFinset]
    intro x
    split_ifs with h
    · simp
    · exact hm.1.1 x
  · intro m hm m' hm' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_T ha] at hm hm'
    have hoff : ∀ x, x ≠ i → x ≠ j → m x = m' x := by
      intro x h1 h2
      have := congrFun h x
      simpa [h1, h2] using this
    have split : ∀ m : Fin k → ℕ, ∑ x, a x * m x =
        ∑ x ∈ univ \ {i, j}, a x * m x + (a i * m i + a j * m j) := by
      intro m
      rw [← sum_sdiff (subset_univ {i, j}), sum_pair hij]
    have hs : ∑ x ∈ univ \ {i, j}, a x * m x = ∑ x ∈ univ \ {i, j}, a x * m' x := by
      refine sum_congr rfl fun x hx => ?_
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hx
      rw [hoff x hx.1 hx.2]
    have e1 := hm.1.2
    have e2 := hm'.1.2
    rw [split] at e1 e2
    have e3 := hm.2
    have e4 := hm'.2
    have hi : a i * m i = a i * m' i := by omega
    have hj : a j * m j = a j * m' j := by omega
    funext x
    by_cases h1 : x = i
    · subst h1; exact Nat.eq_of_mul_eq_mul_left (ha _) hi
    · by_cases h2 : x = j
      · subst h2; exact Nat.eq_of_mul_eq_mul_left (ha _) hj
      · exact hoff x h1 h2

lemma T_le (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) :
    (T a n).card ≤ count a n + (k * k - k) * (n + 1) ^ (k - 2) := by
  classical
  have hsub : T a n ⊆ ((T a n).filter fun m => ∀ i j, i ≠ j → a i * m i ≠ a j * m j) ∪
      (univ : Finset (Fin k)).offDiag.biUnion
        fun ij => (T a n).filter fun m => a ij.1 * m ij.1 = a ij.2 * m ij.2 := by
    intro m hm
    by_cases h : ∀ i j, i ≠ j → a i * m i ≠ a j * m j
    · exact mem_union_left _ (mem_filter.2 ⟨hm, h⟩)
    · push Not at h
      obtain ⟨i, j, h1, h2⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨(i, j), by simp [h1], mem_filter.2 ⟨hm, h2⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [← count_eqT a ha]
  refine Nat.add_le_add_left ?_ _
  refine (card_biUnion_le_card_mul _ _ ((n + 1) ^ (k - 2)) fun ij hij => ?_).trans ?_
  · exact pair_bound a ha n (by simpa using hij)
  · rw [offDiag_card, card_univ, Fintype.card_fin]

section residues
variable (a : Fin k → ℕ)

def L : ℕ := ∏ i, a i
def b (i : Fin k) : ℕ := L a / a i

lemma ab (i : Fin k) : a i * b a i = L a :=
  Nat.mul_div_cancel' (dvd_prod_of_mem a (mem_univ i))

/-- the residue of `∑ a_i m_i` modulo `L` from the residues of `m_i` modulo `L / a_i` -/
noncomputable def φ : (∀ i, ZMod (b a i)) →+ ZMod (L a) :=
  ∑ i, (ZMod.lift (b a i) ⟨(AddMonoidHom.mulLeft (a i : ZMod (L a))).comp (Int.castAddHom _), by
    have := congrArg (Nat.cast : ℕ → ZMod (L a)) (ab a i)
    simpa using this⟩).comp (Pi.evalAddMonoidHom _ i)

lemma φ_cast (m : Fin k → ℕ) :
    φ a (fun i => (m i : ZMod (b a i))) = ((∑ i, a i * m i : ℕ) : ZMod (L a)) := by
  simp only [φ, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (m i : ZMod (b a i)) = ((m i : ℤ) : ZMod (b a i)) := (Int.cast_natCast _).symm
  exact (congrArg _ h).trans ((ZMod.lift_coe _ _ _).trans (by simp))

variable (ha : ∀ i, 1 ≤ a i)
include ha

lemma L_pos : 0 < L a := prod_pos fun i _ => ha i
lemma b_pos (i : Fin k) : 0 < b a i :=
  Nat.pos_of_ne_zero fun h => by have := ab a i; have := L_pos a ha; simp_all

/-- the least positive representative -/
def rep (z : ∀ i, ZMod (b a i)) (i : Fin k) : ℕ := (z i - 1).val + 1

omit ha in
lemma rep_pos (z : ∀ i, ZMod (b a i)) (i : Fin k) : 0 < rep a z i := Nat.succ_pos _

lemma rep_le (z : ∀ i, ZMod (b a i)) (i : Fin k) : rep a z i ≤ b a i := by
  have : NeZero (b a i) := ⟨(b_pos a ha i).ne'⟩
  exact ZMod.val_lt _

lemma rep_cast (z : ∀ i, ZMod (b a i)) (i : Fin k) : (rep a z i : ZMod (b a i)) = z i := by
  have : NeZero (b a i) := ⟨(b_pos a ha i).ne'⟩
  simp [rep]

lemma fiber_card (n : ℕ) (hn : k * L a ≤ n) (z : ∀ i, ZMod (b a i))
    (hz : φ a z = (n : ZMod (L a))) :
    ∃ s : ℕ, L a * s ≤ n ∧ n ≤ L a * s + k * L a ∧
      ((T a n).filter fun m => (fun i => (m i : ZMod (b a i))) = z).card = (k + s - 1).choose s := by
  classical
  have h1 : φ a z = ((∑ i, a i * rep a z i : ℕ) : ZMod (L a)) := by
    rw [← φ_cast]; congr 1; funext i; exact (rep_cast a ha z i).symm
  have h2 : ∑ i, a i * rep a z i ≤ k * L a := by
    calc ∑ i, a i * rep a z i ≤ ∑ _i : Fin k, L a :=
          sum_le_sum fun i _ => by rw [← ab a i]; exact Nat.mul_le_mul_left _ (rep_le a ha z i)
      _ = k * L a := by simp
  have h3 : ((∑ i, a i * rep a z i : ℕ) : ZMod (L a)) = (n : ℕ) := by rw [← h1, hz]
  rw [ZMod.natCast_eq_natCast_iff] at h3
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' (h2.trans hn)).1 h3
  have hs' : n = ∑ i, a i * rep a z i + L a * s := by omega
  refine ⟨s, by omega, by omega, ?_⟩
  have hc := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin k))) s
  rw [card_univ, Fintype.card_fin] at hc
  rw [← hc]
  have hsum : ∀ q : Fin k → ℕ, ∑ i, a i * (rep a z i + b a i * q i) =
      ∑ i, a i * rep a z i + L a * ∑ i, q i := by
    intro q
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_add, ← mul_assoc, ab]
  symm
  refine card_bij (fun q _ i => rep a z i + b a i * q i) ?_ ?_ ?_
  · intro q hq
    have hq' : ∑ i, q i = s := (mem_finsuppAntidiag.1 hq).1
    rw [mem_filter, mem_T ha]
    refine ⟨⟨fun i => Nat.add_pos_left (rep_pos a z i) _, by rw [hsum, hq', ← hs']⟩, ?_⟩
    funext i
    simp [rep_cast a ha z i]
  · intro q _ q' _ h
    ext i
    have := congrFun h i
    exact Nat.eq_of_mul_eq_mul_left (b_pos a ha i) (Nat.add_left_cancel this)
  · intro m hm
    rw [mem_filter, mem_T ha] at hm
    obtain ⟨⟨m1, m2⟩, m3⟩ := hm
    have hq : ∀ i, ∃ q, m i = rep a z i + b a i * q := by
      intro i
      have e : (m i : ZMod (b a i)) = (rep a z i : ℕ) := by
        rw [rep_cast a ha]; exact congrFun m3 i
      rw [ZMod.natCast_eq_natCast_iff] at e
      have hle : rep a z i ≤ m i := by
        by_contra hlt
        have h5 := (Nat.modEq_iff_dvd' (not_le.1 hlt).le).1 e
        have h6 := Nat.le_of_dvd (by omega) h5
        have h7 := rep_le a ha z i
        have h8 := m1 i
        omega
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 e.symm
      exact ⟨q, by omega⟩
    choose q hq using hq
    refine ⟨Finsupp.equivFunOnFinite.symm q, ?_, ?_⟩
    · rw [mem_finsuppAntidiag]
      refine ⟨?_, subset_univ _⟩
      change ∑ i, q i = s
      have h9 : ∑ i, a i * m i = ∑ i, a i * rep a z i + L a * ∑ i, q i := by
        rw [← hsum]; exact sum_congr rfl fun i _ => by rw [hq i]
      rw [m2] at h9
      exact Nat.eq_of_mul_eq_mul_left (L_pos a ha) (by omega)
    · funext i; exact (hq i).symm

end residues

lemma g_dvd_L (a : Fin k → ℕ) (hk : 1 ≤ k) : univ.gcd a ∣ L a :=
  (gcd_dvd (mem_univ (⟨0, hk⟩ : Fin k))).trans (dvd_prod_of_mem a (mem_univ _))

/-- the number of residue vectors over a multiple of the gcd -/
lemma residue_count (a : Fin k → ℕ) (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (n : ℕ)
    (hn : univ.gcd a ∣ n) [∀ i, NeZero (b a i)] [NeZero (L a)] :
    (univ.filter fun z => φ a z = (n : ZMod (L a))).card * L a = univ.gcd a * L a ^ (k - 1) := by
  classical
  set g := univ.gcd a with hg
  have hgL : g ∣ L a := g_dvd_L a hk
  have hL := L_pos a ha
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgL hL
  have hgH : ∀ s : Finset (Fin k), ((s.gcd a : ℕ) : ZMod (L a)) ∈ (φ a).range := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      have h1 : ((a i : ℕ) : ZMod (L a)) ∈ (φ a).range := by
        refine ⟨fun x => ((Pi.single i 1 : Fin k → ℕ) x : ZMod (b a x)), ?_⟩
        rw [φ_cast]
        congr 1
        simp [Pi.single_apply]
      rw [gcd_insert]
      change ((Nat.gcd (a i) (s.gcd a) : ℕ) : ZMod (L a)) ∈ _
      have h2 := congrArg (Int.cast : ℤ → ZMod (L a)) (Nat.gcd_eq_gcd_ab (a i) (s.gcd a))
      push_cast at h2
      rw [h2, mul_comm, mul_comm (((s.gcd a : ℕ) : ZMod (L a))), ← zsmul_eq_mul, ← zsmul_eq_mul]
      exact add_mem (zsmul_mem h1 _) (zsmul_mem ih _)
  have hrange : (φ a).range = AddSubgroup.zmultiples (g : ZMod (L a)) := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have h1 : φ a z = ((∑ i, a i * rep a z i : ℕ) : ZMod (L a)) := by
        rw [← φ_cast]; congr 1; funext i; exact (rep_cast a ha z i).symm
      obtain ⟨t, ht⟩ : g ∣ ∑ i, a i * rep a z i :=
        dvd_sum fun i _ => (gcd_dvd (mem_univ i)).mul_right _
      rw [h1, ht, AddSubgroup.mem_zmultiples_iff]
      exact ⟨t, by push_cast; rw [natCast_zsmul, nsmul_eq_mul, mul_comm]⟩
    · rw [AddSubgroup.zmultiples_le]; exact hgH univ
  have hnR : (n : ZMod (L a)) ∈ Set.range (φ a) := by
    obtain ⟨t, rfl⟩ := hn
    have : ((g * t : ℕ) : ZMod (L a)) ∈ (φ a).range := by
      rw [hrange, AddSubgroup.mem_zmultiples_iff]
      exact ⟨t, by push_cast; rw [natCast_zsmul, nsmul_eq_mul, mul_comm]⟩
    exact this
  have himg : (univ.image (φ a)).card = L a / g := by
    have h1 : Nat.card (φ a).range = L a / g := by
      rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe _ hL.ne', Nat.gcd_eq_right hgL]
    rw [← h1, ← Set.ncard_coe_finset]
    rw [coe_image, coe_univ, Set.image_univ]
    exact (Nat.card_coe_set_eq _).symm
  have htot : ∏ i, b a i = (univ.filter fun z => φ a z = (n : ZMod (L a))).card * (L a / g) := by
    have h1 := card_eq_sum_card_image (φ a) univ
    rw [sum_congr rfl fun y hy => AddMonoidHom.card_fiber_eq_of_mem_range (φ a)
      (x := y) (by obtain ⟨z, -, hz⟩ := mem_image.1 hy; exact ⟨z, hz⟩) hnR, sum_const, himg,
      smul_eq_mul, mul_comm, card_univ, Fintype.card_pi] at h1
    simpa [ZMod.card] using h1
  have hprod : L a * ∏ i, b a i = L a ^ k := by
    conv_lhs => rw [L]
    rw [← prod_mul_distrib, prod_congr rfl fun i _ => ab a i]
    simp
  have hk' : L a ^ k = L a * L a ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [htot, hk'] at hprod
  have h2 := Nat.eq_of_mul_eq_mul_left hL hprod
  rw [← h2, mul_left_comm, Nat.mul_div_cancel' hgL]

lemma T_bounds (a : Fin k → ℕ) (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) (n : ℕ) (hn : univ.gcd a ∣ n)
    (hL : k * L a ≤ n) (hn0 : 0 < n) :
    ((univ.gcd a : ℕ) : ℝ) / ((k - 1).factorial * L a) * (1 - k * L a * (1 / n : ℝ)) ^ (k - 1) ≤
        (T a n).card / (n : ℝ) ^ (k - 1) ∧
      (T a n).card / (n : ℝ) ^ (k - 1) ≤
        ((univ.gcd a : ℕ) : ℝ) / ((k - 1).factorial * L a) *
          (1 + k * L a * (1 / n : ℝ)) ^ (k - 1) := by
  classical
  have : ∀ i, NeZero (b a i) := fun i => ⟨(b_pos a ha i).ne'⟩
  have : NeZero (L a) := ⟨(L_pos a ha).ne'⟩
  have hc := residue_count a hk ha n hn
  set R := univ.filter fun z => φ a z = (n : ZMod (L a)) with hR
  set g := univ.gcd a
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hLp : (0 : ℝ) < L a := by exact_mod_cast L_pos a ha
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  have hF : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
  have hLn : ((K + 1 : ℕ) : ℝ) * L a ≤ n := by exact_mod_cast hL
  have hT : (T a n).card =
      ∑ z ∈ R, ((T a n).filter fun m => (fun i => (m i : ZMod (b a i))) = z).card := by
    refine card_eq_sum_card_fiberwise fun m hm => ?_
    rw [mem_coe, mem_T ha] at hm
    simp only [hR, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [φ_cast, hm.2]
  have hfib : ∀ z ∈ R,
      ((n - (K + 1 : ℕ) * L a) / L a : ℝ) ^ K / K.factorial ≤
        (((T a n).filter fun m => (fun i => (m i : ZMod (b a i))) = z).card : ℝ) ∧
      (((T a n).filter fun m => (fun i => (m i : ZMod (b a i))) = z).card : ℝ) ≤
        ((n + (K + 1 : ℕ) * L a) / L a : ℝ) ^ K / K.factorial := by
    intro z hz
    obtain ⟨s, s1, s2, s3⟩ := fiber_card a ha n hL z (mem_filter.1 hz).2
    have e : K + 1 + s - 1 = s + K := by omega
    rw [s3, e, Nat.choose_symm_add]
    have s1' : (L a : ℝ) * s ≤ n := by exact_mod_cast s1
    have s2' : (n : ℝ) ≤ L a * s + (K + 1 : ℕ) * L a := by exact_mod_cast s2
    constructor
    · refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) K (s + K))
      have e2 : s + K + 1 - K = s + 1 := by omega
      rw [e2]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (by linarith) hLp.le) ?_ K)
        hF.le
      rw [div_le_iff₀ hLp]; push_cast at *; nlinarith
    · refine le_trans (Nat.choose_le_pow_div (α := ℝ) K (s + K)) ?_
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ K) hF.le
      rw [le_div_iff₀ hLp]; push_cast at *; nlinarith
  have hc' : (R.card : ℝ) = g * (L a : ℝ) ^ K / L a := by
    rw [eq_div_iff hLp.ne']; exact_mod_cast hc
  have hTr : ((T a n).card : ℝ) =
      ∑ z ∈ R, (((T a n).filter fun m => (fun i => (m i : ZMod (b a i))) = z).card : ℝ) := by
    exact_mod_cast hT
  constructor
  · rw [le_div_iff₀ (by positivity), hTr]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun z hz => (hfib z hz).1)
    rw [sum_const, nsmul_eq_mul, hc', mul_assoc, ← mul_pow, div_pow]
    have : (1 - ((K + 1 : ℕ) : ℝ) * L a * (1 / n)) * n = n - (K + 1 : ℕ) * L a := by field_simp
    rw [this]; field_simp
  · rw [div_le_iff₀ (by positivity), hTr]
    refine le_trans (sum_le_sum fun z hz => (hfib z hz).2) (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, hc', mul_assoc, ← mul_pow, div_pow]
    have : (1 + ((K + 1 : ℕ) : ℝ) * L a * (1 / n)) * n = n + (K + 1 : ℕ) * L a := by field_simp
    rw [this]; field_simp

lemma overlap (k n : ℕ) (hk : 1 ≤ k) (hn : 0 < n) :
    (((k * k - k) * (n + 1) ^ (k - 2) : ℕ) : ℝ) / (n : ℝ) ^ (k - 1) ≤
      (k * k : ℝ) * (1 + 1 / n : ℝ) ^ (k - 2) * (1 / n) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 : 2 + j - 2 = j := by omega
    have e2 : 2 + j - 1 = j + 1 := by omega
    rw [e1, e2, div_le_iff₀ (by positivity)]
    have e3 : ((2 + j : ℕ) * (2 + j : ℕ) : ℝ) * (1 + 1 / n) ^ j * (1 / n) * (n : ℝ) ^ (j + 1) =
        ((2 + j : ℕ) * (2 + j : ℕ) : ℝ) * ((1 + 1 / n) * n) ^ j := by
      rw [mul_pow, pow_succ]; field_simp
    have e4 : (1 + 1 / n : ℝ) * n = n + 1 := by field_simp
    rw [e3, e4]
    have e5 : ((2 + j) * (2 + j) - (2 + j)) * (n + 1) ^ j ≤ (2 + j) * (2 + j) * (n + 1) ^ j :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact_mod_cast e5

theorem asymp (a : Fin k → ℕ) (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) :
    Filter.Tendsto
      (fun N : ℕ => (count a (univ.gcd a * N) : ℝ) / ((univ.gcd a * N : ℕ) : ℝ) ^ (k - 1))
      Filter.atTop
      (nhds (((univ.gcd a : ℕ) : ℝ) / ((k - 1).factorial * ∏ i, (a i : ℝ)))) := by
  have hLL : (∏ i, (a i : ℝ)) = (L a : ℝ) := by simp [L]
  rw [hLL]
  set g := univ.gcd a with hg
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (g_dvd_L a hk) (L_pos a ha)
  set D : ℝ := (g : ℝ) / ((k - 1).factorial * L a) with hD
  have ht : Filter.Tendsto (fun N : ℕ => (1 / ((g * N : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.comp ?_
    exact Filter.tendsto_id.const_mul_atTop' hgpos
  have lo : Filter.Tendsto (fun t : ℝ => D * (1 - k * L a * t) ^ (k - 1) -
      (k * k : ℝ) * (1 + t) ^ (k - 2) * t) (nhds 0) (nhds D) := by
    have : Continuous (fun t : ℝ => D * (1 - k * L a * t) ^ (k - 1) -
      (k * k : ℝ) * (1 + t) ^ (k - 2) * t) := by fun_prop
    simpa using this.tendsto 0
  have hi : Filter.Tendsto (fun t : ℝ => D * (1 + k * L a * t) ^ (k - 1)) (nhds 0) (nhds D) := by
    have : Continuous (fun t : ℝ => D * (1 + k * L a * t) ^ (k - 1)) := by fun_prop
    simpa using this.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lo.comp ht) (hi.comp ht) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k * L a + 1)] with N hN
    have h1 : N ≤ g * N := Nat.le_mul_of_pos_left _ hgpos
    have h2 := (T_bounds a hk ha (g * N) (Dvd.intro _ rfl) (by omega) (by omega)).1
    have h3 := overlap k (g * N) hk (by omega)
    have h4 : ((T a (g * N)).card : ℝ) ≤ count a (g * N) +
        (((k * k - k) * (g * N + 1) ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast T_le a ha (g * N)
    have h5 : ((T a (g * N)).card : ℝ) / ((g * N : ℕ) : ℝ) ^ (k - 1) ≤
        (count a (g * N) + (((k * k - k) * (g * N + 1) ^ (k - 2) : ℕ) : ℝ)) /
          ((g * N : ℕ) : ℝ) ^ (k - 1) := div_le_div_of_nonneg_right h4 (by positivity)
    rw [add_div] at h5
    simp only [Function.comp_apply]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (k * L a + 1)] with N hN
    have h1 : N ≤ g * N := Nat.le_mul_of_pos_left _ hgpos
    have h2 := (T_bounds a hk ha (g * N) (Dvd.intro _ rfl) (by omega) (by omega)).2
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h2
    have : count a (g * N) ≤ (T a (g * N)).card := by
      rw [count_eqT a ha]; exact card_filter_le _ _
    exact_mod_cast this

end DistinctMult

theorem OMA.solution : type_of% @OMA.S_mo_390977_c2.main := by
  intro k a hk ha
  exact ⟨DistinctMult.ways_finite a ha, DistinctMult.genfun a ha, DistinctMult.count_zero a,
    DistinctMult.asymp a hk ha⟩
