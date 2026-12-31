import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1

/-!
# ATSP without unit arcs, bounded integer instances

-- Credit: @iKzN
-- Source: TCS-6590, following the reductions by @winsid96 and @iKzN.

Approximate all entries simultaneously (H1). Each constraint that is
tight has integral right side. Its error after clearing denominators is
an integer strictly between -1 and 1, so it is zero. The other constraints
stay feasible for small perturbations in either direction. At an extreme
point this forces the entire error matrix to vanish.

Taking the first successful multiplier gives an integer test excluding
all smaller approximate denominators. H2 is finite at fixed order. The inequality
over all orders remains open.
-/
namespace OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1

open OMA.S_atsp_subtour_factor_two Set Filter Topology

private lemma small_int {e : ℝ} (h : |e| < 1) (z : ℤ) (he : (z : ℝ) = e) : e = 0 := by
  subst e
  obtain ⟨a,b⟩ := abs_lt.mp h
  have ha : -1 < z := by exact_mod_cast a
  have hb : z < 1 := by exact_mod_cast b
  exact_mod_cast (show z = 0 by omega)

private lemma stable {a e : ℝ} (ha : 0 ≤ a) (he : |e| < 1) (d : ℕ)
    (z : ℤ) (hz : (z : ℝ) = (d : ℝ) * a + e) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ a + t * e := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have := small_int he z (by simpa using hz)
    simp [this]
  · have hc : Continuous (fun t : ℝ => a + t * e) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).mono
      (fun _ ht => le_of_lt ht)

private lemma small_sum {ι : Type} (s : Finset ι) (L : ℕ) (hL : 0 < L)
    (hc : s.card ≤ L) (e : ι → ℝ) (he : ∀ i, |e i| < 1 / (L : ℝ)) :
    |∑ i ∈ s, e i| < 1 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    _ < ∑ _i ∈ s, 1 / (L : ℝ) := Finset.sum_lt_sum_of_nonempty h (fun i _ => he i)
    _ = (s.card : ℝ) / L := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hL').mpr (by exact_mod_cast hc)

private lemma rigid {n : ℕ} {S : Set (Fin n → Fin n → ℝ)}
    {x : Fin n → Fin n → ℝ} (hx : x ∈ extremePoints ℝ S) (e : Fin n → Fin n → ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (fun i j => x i j + t * e i j) ∈ S) :
    ∀ i j, e i j = 0 := by
  obtain ⟨δ, hd, hu⟩ := Metric.mem_nhds_iff.mp h
  have hpos : 0 < δ / 2 := half_pos hd
  have hp := hu (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith)
  have hm := hu (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos]
    linarith)
  have he : (fun i j => x i j + δ / 2 * e i j) = x := by
    apply hx.2 hp hm
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro i j
  have hf : x i j + δ / 2 * e i j = x i j := congrFun (congrFun he i) j
  exact (mul_eq_zero.mp (show δ / 2 * e i j = 0 by linarith)).resolve_left hpos.ne'

private lemma coord {n L d : ℕ} (hL : 0 < L)
    {x : Fin n → Fin n → ℝ} (nn : ∀ i j, 0 ≤ x i j)
    (diag : ∀ i, x i i = 0) (f : Fin n → Fin n → ℕ)
    (e : Fin n → Fin n → ℝ) (err : ∀ i j, e i j = f i j - (d : ℝ) * x i j)
    (close : ∀ i j, |e i j| < 1 / (L : ℝ)) :
    (∀ i, e i i = 0) ∧ (∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 ≤ x i j + t * e i j) := by
  have one (i j) : |e i j| < 1 :=
    (close i j).trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast hL : (1:ℝ) ≤ L) |>.trans (by norm_num))
  constructor
  · intro i
    apply small_int (one i i) (f i i)
    simp [err, diag]
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    apply stable (nn i j) (one i j) d (f i j)
    push_cast
    rw [err]
    ring

private lemma flow_grid {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Fin n → ℝ}
    (hx : x ∈ extremePoints ℝ {y | feasibleFlow y})
    (d : ℕ) (f : Fin n → Fin n → ℕ)
    (hc : ∀ i j, |(f i j : ℝ) - d * x i j| < 1 / ((max n (n*n/4) : ℕ) : ℝ)) :
    ∀ i j, (f i j : ℝ) = d * x i j := by
  let e := fun i j => (f i j : ℝ) - d * x i j
  let L := max n (n*n/4)
  have hL : 0 < L := by dsimp [L]; omega
  obtain ⟨he, hnneg⟩ := coord hL hx.1.1 hx.1.2.1 f e (d := d) (fun _ _ => rfl) hc
  have count : (Finset.univ : Finset (Fin n)).card ≤ L := by simp [L]
  have hr (i) : ∑ j, e i j = 0 := by
    apply small_int (small_sum _ _ hL count (e i) (hc i)) ((∑ j, (f i j : ℤ)) - d)
    simp [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1.2.2.1]
  have hs (j) : ∑ i, e i j = 0 := by
    apply small_int (small_sum _ _ hL count (fun i => e i j) (fun i => hc i j))
      ((∑ i, (f i j : ℤ)) - d)
    simp [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1.2.2.2.1]
  have cuts : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      1 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (x u v + t * e u v) := by
    refine eventually_all.mpr fun S => ?_
    by_cases valid : S.Nonempty ∧ S ≠ Finset.univ
    · let T := Finset.univ \ S
      have card : (S ×ˢ T).card ≤ L := by
        have hst : S.card + T.card = n := by
          dsimp [T]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have : S.card ≤ n := by simpa using S.card_le_univ
          omega
        rw [Finset.card_product]
        apply le_trans _ (le_max_right _ _)
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
        have amgm (a b : ℕ) : a*b*4 ≤ (a+b)*(a+b) := by
          zify
          nlinarith [sq_nonneg ((a : ℤ) - b)]
        simpa only [hst] using amgm S.card T.card
      have bound : |∑ u ∈ S, ∑ v ∈ T, e u v| < 1 := by
        rw [← Finset.sum_product']
        exact small_sum _ _ hL card (fun z => e z.1 z.2) (fun z => hc _ _)
      have cut : 1 ≤ ∑ u ∈ S, ∑ v ∈ T, x u v := hx.1.2.2.2.2 S valid.1 valid.2
      have good := stable (sub_nonneg.mpr cut) bound d
        ((∑ u ∈ S, ∑ v ∈ T, (f u v : ℤ)) - d) (by
          simp only [e, Int.cast_sub, Int.cast_sum, Int.cast_natCast, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
          ring)
      filter_upwards [good] with t ht _ _
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [T] at ht
      linarith
    · exact Eventually.of_forall fun _ h₁ h₂ => (valid ⟨h₁,h₂⟩).elim
  have fix := rigid hx e (by
    filter_upwards [hnneg, cuts] with t ht hs'
    refine ⟨ht, ?_, ?_, ?_, hs'⟩
    · intro u; simp [he, hx.1.2.1]
    · intro u; simp [Finset.sum_add_distrib, ← Finset.mul_sum, hr, hx.1.2.2.1]
    · intro v; simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hx.1.2.2.2.1])
  exact fun i j => sub_eq_zero.mp (fix i j)

private lemma cost_grid {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℝ}
    (hc : c ∈ extremePoints ℝ {y | directedCosts y ∧ (∀ i j, y i j ≤ 1) ∧
      ∀ p, 1 ≤ cycleCost (by omega : 0 < n) y p})
    (b : ℕ) (g : Fin n → Fin n → ℕ)
    (close : ∀ i j, |(g i j : ℝ) - b * c i j| < 1 / ((max 3 n : ℕ) : ℝ)) :
    ∀ i j, (g i j : ℝ) = b * c i j := by
  let e := fun i j => (g i j : ℝ) - b * c i j
  let L := max 3 n
  have hL : 0 < L := by dsimp [L]; omega
  have hl : 3 ≤ (L : ℝ) := by exact_mod_cast (show 3 ≤ L from le_max_left _ _)
  have he (i j) : |e i j| < 1/3 :=
    (close i j).trans_le (one_div_le_one_div_of_le (by norm_num) hl)
  obtain ⟨hd, nn⟩ := coord hL hc.1.1.2.1 hc.1.1.1 g e (d := b) (fun _ _ => rfl) close
  have top : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, c i j + t * e i j ≤ 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : |-e i j| < 1 := by rw [abs_neg]; linarith [he i j]
    have hs := stable (sub_nonneg.mpr (hc.1.2.1 i j)) h b ((b : ℤ) - g i j)
      (by dsimp [e]; push_cast; ring)
    filter_upwards [hs] with t ht
    linarith
  have triangle : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j k, c i k + t * e i k ≤
      c i j + t * e i j + (c j k + t * e j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    have h : |e i j + e j k - e i k| < 1 := by
      have h₁ := abs_lt.mp (he i j)
      have h₂ := abs_lt.mp (he j k)
      have h₃ := abs_lt.mp (he i k)
      rw [abs_lt]
      constructor <;> linarith
    have hs := stable (sub_nonneg.mpr (hc.1.1.2.2 i j k)) h b
      ((g i j : ℤ) + g j k - g i k) (by dsimp [e]; push_cast; ring)
    filter_upwards [hs] with t ht
    linarith
  have tours : ∀ᶠ t : ℝ in 𝓝 0, ∀ p, 1 ≤ cycleCost (by omega : 0 < n)
      (fun i j => c i j + t * e i j) p := by
    refine eventually_all.mpr fun p => ?_
    let q := fun i : Fin n => p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have h := small_sum Finset.univ L hL (by simp [L])
      (fun i => e (p i) (q i)) (fun i => close _ _)
    have hs := stable (sub_nonneg.mpr (hc.1.2.2 p)) h b
      ((∑ i, (g (p i) (q i) : ℤ)) - b) (by
        simp only [e, cycleCost, q, Int.cast_sub, Int.cast_sum, Int.cast_natCast,
          Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring)
    filter_upwards [hs] with t ht
    simp only [cycleCost, q, Finset.sum_add_distrib, ← Finset.mul_sum] at ht ⊢
    linarith
  have fix := rigid hc e (by
    filter_upwards [nn, top, triangle, tours] with t ht hu hv hw
    refine ⟨⟨?_, ht, hv⟩, hu, hw⟩
    intro i
    simp [hc.1.1.1, hd])
  exact fun i j => sub_eq_zero.mp (fix i j)

private lemma first_grid {n L : ℕ} (hL : 0 < L) (x : Fin n → Fin n → ℝ)
    (approx : ∃ d : ℕ, 0 < d ∧ d ≤ L ^ (n*n) ∧ ∃ f : Fin n → Fin n → ℕ,
      ∀ i j, |(f i j : ℝ) - d * x i j| < 1 / (L : ℝ))
    (exact_grid : ∀ (d : ℕ) (f : Fin n → Fin n → ℕ),
      (∀ i j, |(f i j : ℝ) - d * x i j| < 1 / (L : ℝ)) →
      ∀ i j, (f i j : ℝ) = d * x i j) :
    ∃ d : ℕ, 0 < d ∧ d ≤ L ^ (n*n) ∧ ∃ f : Fin n → Fin n → ℕ,
      (∀ i j, (f i j : ℝ) = d * x i j) ∧
      ∀ q : ℕ, 0 < q → q < d → ∃ i j, ∀ t : ℕ, t ≤ q →
        (d : ℤ) ≤ L * |(d : ℤ) * t - (q : ℤ) * f i j| := by
  classical
  let R := fun d : ℕ => 0 < d ∧ ∃ f : Fin n → Fin n → ℕ,
      ∀ i j, |(f i j : ℝ) - d * x i j| < 1 / (L : ℝ)
  obtain ⟨k, hk, hk', g, hg⟩ := approx
  have ex : ∃ d, R d := ⟨k,hk,g,hg⟩
  let d := Nat.find ex
  obtain ⟨hd,f,hf⟩ := show R d from Nat.find_spec ex
  have E := exact_grid d f hf
  refine ⟨d,hd,(Nat.find_min' ex (show R k from ⟨hk,g,hg⟩)).trans hk',f,E,?_⟩
  intro q hq hqd
  by_contra! h
  choose t _ ht using h
  apply Nat.find_min ex hqd
  refine ⟨hq,t,?_⟩
  intro i j
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl' : 0 < (L : ℝ) := by exact_mod_cast hL
  have lt : (L : ℝ) * |(d : ℝ) * t i j - (q : ℝ) * f i j| < d := by
    exact_mod_cast ht i j
  rw [E, show (d : ℝ) * t i j - (q : ℝ) * (d * x i j) =
    d * ((t i j : ℝ) - q * x i j) by ring, abs_mul, abs_of_pos hd'] at lt
  rw [lt_div_iff₀ hl']
  apply lt_of_mul_lt_mul_left _ hd'.le
  linarith

/-- Simultaneous approximation with a common bounded positive multiplier. -/
def H1 : Prop :=
  ∀ (n L : ℕ), 0 < L → ∀ x : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ x i j) →
    ∃ d : ℕ, 0 < d ∧ d ≤ L ^ (n*n) ∧ ∃ f : Fin n → Fin n → ℕ,
      ∀ i j, |(f i j : ℝ) - d * x i j| < 1 / (L : ℝ)

/-- The flow has degree d, each proper cut has capacity at least d,
and the directed costs give each tour length at least b. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (d b : ℕ),
    3 ≤ d → d ≤ (max n (n*n/4)) ^ (n*n) → 1 ≤ b → b ≤ (max 3 n) ^ (n*n) →
    ∀ x c : Fin n → Fin n → ℕ,
      let separated := fun (L k : ℕ) (a : Fin n → Fin n → ℕ) =>
        ∀ q : ℕ, 0 < q → q < k → ∃ i j, ∀ t : ℕ, t ≤ q →
          (k : ℤ) ≤ L * |(k : ℤ) * t - (q : ℤ) * a i j|
      separated (max n (n*n/4)) d x → separated (max 3 n) b c →
      (∀ u v, x u v < d) → (∃ u v, 2 * x u v ≠ d ∧ 0 < x u v) →
      (∀ u, x u u = 0) →
      (∀ u, (∑ v, x u v) = d) → (∀ v, (∑ u, x u v) = d) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) →
      (∀ u v, c u v ≤ b) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∀ p : Equiv.Perm (Fin n), b ≤ ∑ i : Fin n,
        c (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) →
      d * b ≤ 2 * ∑ u, ∑ v, c u v * x u v

theorem main : H1 → H2 → OMA.R_atsp_subtour_factor_two_R1_H2_R1.H3 := by
  intro approx compare n hn x hx frac small c hc
  have lpos : 0 < max n (n*n/4) := by omega
  have lpos' : 0 < max 3 n := by omega
  obtain ⟨d, hd, hd', f, E, sep⟩ := first_grid lpos x
    (approx n _ lpos x hx.1.1) (flow_grid hn hx)
  obtain ⟨b, hb, hb', g, F, sep'⟩ := first_grid lpos' c
    (approx n _ lpos' c hc.1.1.2.1) (cost_grid hn hc)
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  have less (u v) : f u v < d := by
    have := mul_lt_mul_of_pos_left (small u v) dp
    rw [← E, mul_one] at this
    exact_mod_cast this
  obtain ⟨u,v,huv⟩ := frac
  have diff : 2 * f u v ≠ d := by
    intro he
    have h : (2 : ℝ) * f u v = d := by exact_mod_cast he
    apply huv 1
    apply mul_left_cancel₀ dp.ne'
    rw [E] at h
    push_cast
    linarith
  have pos : 0 < f u v := by
    by_contra! h
    have h' := E u v
    rw [show f u v = 0 by omega, Nat.cast_zero] at h'
    have hz := (mul_eq_zero.mp h'.symm).resolve_left dp.ne'
    exact huv 0 (by simp [hz])
  have lower : 3 ≤ d := by have := less u v; omega
  have ii (i) : f i i = 0 := by
    have : (f i i : ℝ) = 0 := by rw [E, hx.1.2.1, mul_zero]
    exact_mod_cast this
  have row (i) : ∑ j, f i j = d := by
    have : ∑ j, (f i j : ℝ) = d := by simp [E, ← Finset.mul_sum, hx.1.2.2.1]
    exact_mod_cast this
  have col (j) : ∑ i, f i j = d := by
    have : ∑ i, (f i j : ℝ) = d := by simp [E, ← Finset.mul_sum, hx.1.2.2.2.1]
    exact_mod_cast this
  have cut (S : Finset (Fin n)) (h : S.Nonempty) (ne : S ≠ Finset.univ) :
      d ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, f i j := by
    have t := mul_le_mul_of_nonneg_left (hx.1.2.2.2.2 S h ne) dp.le
    simp only [mul_one, Finset.mul_sum, ← E] at t
    exact_mod_cast t
  have upper (i j) : g i j ≤ b := by
    have t := mul_le_mul_of_nonneg_left (hc.1.2.1 i j) bp.le
    rw [← F, mul_one] at t
    exact_mod_cast t
  have zero (i) : g i i = 0 := by
    have : (g i i : ℝ) = 0 := by rw [F, hc.1.1.1, mul_zero]
    exact_mod_cast this
  have tri (i j k) : g i k ≤ g i j + g j k := by
    have t := mul_le_mul_of_nonneg_left (hc.1.1.2.2 i j k) bp.le
    simp only [mul_add, ← F] at t
    exact_mod_cast t
  have tours (p : Equiv.Perm (Fin n)) : b ≤ ∑ i : Fin n,
      g (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    have t := mul_le_mul_of_nonneg_left (hc.1.2.2 p) bp.le
    simp only [cycleCost, mul_one, Finset.mul_sum, ← F] at t
    exact_mod_cast t
  have cmp := compare n hn d b lower hd' hb hb' f g sep sep' less ⟨u,v,diff,pos⟩ ii row col cut
    upper zero tri tours
  have scaled : (d : ℝ) * b ≤ 2 * ∑ i, ∑ j, (g i j : ℝ) * f i j := by
    exact_mod_cast cmp
  have value : (∑ i, ∑ j, (g i j : ℝ) * f i j) = d * (b : ℝ) * flowCost c x := by
    simp only [flowCost, Finset.mul_sum, E, F]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [value] at scaled
  apply le_of_mul_le_mul_left _ (mul_pos dp bp)
  linarith

end OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1
