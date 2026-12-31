import OMAReductions.R_oeis_a101036_R1

open scoped BigOperators

private noncomputable def weight (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m.primeFactors.card / ((m : ℝ) * ((m.primeFactors.sup id : ℕ) : ℝ))

private lemma weight_nonneg (m : ℕ) : 0 ≤ weight m := by
  unfold weight
  positivity

private lemma modEq_lcm {a b u v : ℕ} (hu : a ≡ b [MOD u]) (hv : a ≡ b [MOD v]) :
    a ≡ b [MOD Nat.lcm u v] := by
  rcases le_total a b with h | h
  · rw [Nat.modEq_iff_dvd' h] at hu hv ⊢
    exact Nat.lcm_dvd hu hv
  · exact ((Nat.modEq_iff_dvd' h).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' h).mp hu.symm) ((Nat.modEq_iff_dvd' h).mp hv.symm))).symm

private lemma sup_id_mem_of_nonempty {S : Finset ℕ} (hS : S.Nonempty) : S.sup id ∈ S := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S id hS
  have heq : S.sup id = m := le_antisymm (Finset.sup_le fun x hx => hmax x hx) (Finset.le_sup (f := id) hm)
  simpa [heq] using hm

private lemma primeFactors_mul_prime_pow_card {h q b : ℕ}
    (hh : h ≠ 0) (hq : q.Prime) (hb : 0 < b) (hnd : ¬ q ∣ h) :
    (h * q ^ b).primeFactors.card = h.primeFactors.card + 1 := by
  have hqb : q ^ b ≠ 0 := pow_ne_zero b hq.ne_zero
  rw [Nat.primeFactors_mul hh hqb, Nat.primeFactors_pow q hb.ne', hq.primeFactors]
  have hnotmem : q ∉ h.primeFactors := fun hm => hnd (Nat.dvd_of_mem_primeFactors hm)
  rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnotmem]

private lemma coprime_of_lt_prime {M q : ℕ} (hM : M ≠ 0) (hq : q.Prime)
    (hlt : ∀ p ∈ M.primeFactors, p < q) : Nat.Coprime M q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  exact (hlt q (Nat.mem_primeFactors.mpr ⟨hq, hd, hM⟩)).ne rfl

private lemma dvd_split_prime_pow {h M q e : ℕ} (hM : 0 < M) (hq : q.Prime)
    (hcop : Nat.Coprime M q) (hdvd : h ∣ M * q ^ e) :
    h = (h / q ^ h.factorization q) * q ^ h.factorization q ∧
    h.factorization q ≤ e ∧
    h / q ^ h.factorization q ∣ M ∧
    ¬ q ∣ (h / q ^ h.factorization q) ∧
    Nat.Coprime (h / q ^ h.factorization q) (q ^ h.factorization q) := by
  set b := h.factorization q
  set h' := h / q ^ b
  have hMq : M * q ^ e ≠ 0 := mul_ne_zero hM.ne' (pow_ne_zero e hq.ne_zero)
  have hh : h ≠ 0 := ne_zero_of_dvd_ne_zero hMq hdvd
  have hpow_dvd : q ^ b ∣ h := Nat.ordProj_dvd h q
  have hmul : h = h' * q ^ b := (Nat.div_mul_cancel hpow_dvd).symm
  have hle : b ≤ e := by
    have hf := (Nat.factorization_le_iff_dvd hh hMq).mpr hdvd q
    rw [Nat.factorization_mul hM.ne' (pow_ne_zero e hq.ne_zero), Finsupp.add_apply] at hf
    have hM0 : M.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hcop.symm)
    have hqpow : (q ^ e).factorization q = e := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization_self, smul_eq_mul, mul_one]
    omega
  have hnd : ¬ q ∣ h' := by
    intro hq'
    have h1 : q ^ (b + 1) ∣ h := by
      rw [hmul, pow_succ']
      exact mul_dvd_mul_right hq' (q ^ b)
    have h2 : b + 1 ≤ h.factorization q := by
      have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero) hh).mpr h1 q
      rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization_self, smul_eq_mul, mul_one] at hf
      exact hf
    omega
  have hcop_q : Nat.Coprime h' q := (hq.coprime_iff_not_dvd.mpr hnd).symm
  have hcop_qe : Nat.Coprime h' (q ^ e) := hcop_q.pow_right e
  have hh'_dvd_M : h' ∣ M := by
    have h1 : h' ∣ M * q ^ e := dvd_trans ⟨q ^ b, hmul⟩ hdvd
    exact hcop_qe.dvd_of_dvd_mul_right h1
  exact ⟨hmul, hle, hh'_dvd_M, hnd, hcop_q.pow_right b⟩

private def fibre (M Q x : ℕ) : Finset ℕ :=
  (Finset.range (M * Q)).filter (fun y => y % M = x)

private lemma fibre_eq_image {M Q x : ℕ} (hx : x < M) :
    fibre M Q x = (Finset.range Q).image (fun k => x + M * k) := by
  ext y
  simp only [fibre, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hy, rfl⟩
    exact ⟨y / M, Nat.div_lt_of_lt_mul hy, Nat.mod_add_div y M⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        x + M * k < M + M * k := Nat.add_lt_add_right hx _
        _ = M * (k + 1) := by ring
        _ ≤ M * Q := Nat.mul_le_mul_left M hk
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private lemma card_fibre {M Q x : ℕ} (hx : x < M) : (fibre M Q x).card = Q := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le x) hx
  rw [fibre_eq_image hx, Finset.card_image_of_injective]
  · exact Finset.card_range Q
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hab)

private lemma card_range_filter_linear_modEq {M n x a : ℕ} (hn : 0 < n) (hcop : Nat.Coprime M n) :
    ((Finset.range n).filter (fun k => x + M * k ≡ a [MOD n])).card = 1 := by
  let φ : Fin n → Fin n := fun k => ⟨(x + M * k.1) % n, Nat.mod_lt _ hn⟩
  have hinj : Function.Injective φ := by
    intro k₁ k₂ hEq
    have hmod : x + M * k₁.1 ≡ x + M * k₂.1 [MOD n] := congrArg Fin.val hEq
    have hmul : M * k₁.1 ≡ M * k₂.1 [MOD n] := Nat.ModEq.add_left_cancel' x hmod
    have hk : k₁.1 ≡ k₂.1 [MOD n] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
    apply Fin.ext
    rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hk
    exact hk
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hinj
  obtain ⟨k₀, hk₀⟩ := hbij.2 ⟨a % n, Nat.mod_lt _ hn⟩
  have hk₀_mod : (x + M * k₀.1) % n = a % n := congrArg Fin.val hk₀
  have hset : (Finset.range n).filter (fun k => x + M * k ≡ a [MOD n]) = {k₀.1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hmod⟩
      have hφ : φ ⟨k, hk⟩ = φ k₀ := by
        apply Fin.ext
        exact hmod.trans hk₀_mod.symm
      exact congrArg Fin.val (hinj hφ)
    · rintro rfl
      exact ⟨k₀.2, hk₀_mod⟩
  rw [hset, Finset.card_singleton]

private lemma card_fibre_filter_modEq {M q e b x a : ℕ}
    (hx : x < M) (hq : 0 < q) (hbe : b ≤ e) (hcop : Nat.Coprime M (q ^ b)) :
    ((fibre M (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b])).card = q ^ (e - b) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le x) hx
  have hqb : 0 < q ^ b := pow_pos hq b
  rw [fibre_eq_image hx]
  have hbij1 : ((Finset.range (q ^ e)).image (fun k => x + M * k)).filter (fun y => y ≡ a [MOD q ^ b]) =
      ((Finset.range (q ^ e)).filter (fun k => x + M * k ≡ a [MOD q ^ b])).image (fun k => x + M * k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hmod⟩
      exact ⟨k, ⟨hk, hmod⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hmod⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, hmod⟩
  rw [hbij1, Finset.card_image_of_injective]
  swap
  · intro u v huv
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel huv)
  set n := q ^ b
  set m := q ^ (e - b)
  have hqe : q ^ e = n * m := by
    rw [← pow_add, Nat.add_sub_of_le hbe]
  set S0 := (Finset.range n).filter (fun k => x + M * k ≡ a [MOD n])
  have hbij2 : (Finset.range (q ^ e)).filter (fun k => x + M * k ≡ a [MOD n]) =
      (S0 ×ˢ Finset.range m).image (fun p => p.1 + n * p.2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product, S0]
    constructor
    · rintro ⟨hk, hmod⟩
      refine ⟨(k % n, k / n), ⟨⟨Nat.mod_lt k hqb, ?_⟩, ?_⟩, Nat.mod_add_div k n⟩
      · have hkm : k % n ≡ k [MOD n] := Nat.mod_modEq k n
        exact ((hkm.mul_left M).add_left x).trans hmod
      · rw [hqe] at hk
        exact Nat.div_lt_of_lt_mul hk
    · rintro ⟨⟨k0, k1⟩, ⟨⟨hk0, hmod0⟩, hk1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hqe]
        calc
          k0 + n * k1 < n + n * k1 := Nat.add_lt_add_right hk0 _
          _ = n * (k1 + 1) := by ring
          _ ≤ n * m := Nat.mul_le_mul_left n hk1
      · have hkm : k0 + n * k1 ≡ k0 [MOD n] := by
          rw [Nat.ModEq, Nat.add_mul_mod_self_left]
        exact ((hkm.mul_left M).add_left x).trans hmod0
  rw [hbij2, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range, card_range_filter_linear_modEq hqb hcop, one_mul]
  · rintro ⟨u0, u1⟩ hu ⟨v0, v1⟩ hv huv
    have hu0 : u0 < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hu).1).1
    have hv0 : v0 < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hv).1).1
    have hmod_eq : (u0 + n * u1) % n = (v0 + n * v1) % n := congrArg (· % n) huv
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hv0] at hmod_eq
    subst hmod_eq
    have hu1 : u1 = v1 := Nat.eq_of_mul_eq_mul_left hqb (Nat.add_left_cancel huv)
    subst hu1
    rfl

private lemma sum_range_mul_eq_sum_fibre {M Q : ℕ} (hM : 0 < M) (f : ℕ → ℝ) :
    ∑ y ∈ Finset.range (M * Q), f y = ∑ x ∈ Finset.range M, ∑ y ∈ fibre M Q x, f y := by
  symm
  refine Finset.sum_fiberwise_of_maps_to (g := fun y => y % M) ?_ f
  intro y _
  exact Finset.mem_range.mpr (Nat.mod_lt y hM)

private lemma distortion_step_inv {M_prev q e : ℕ} {μ μ' : ℕ → ℝ}
    (hM : 0 < M_prev) (hq : q.Prime) (hcop : Nat.Coprime M_prev q)
    (hinv : ∀ h, h ∣ M_prev → ∀ a,
      ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h]), μ x ≤
        (2 : ℝ) ^ h.primeFactors.card / (h : ℝ))
    (hfibre_le : ∀ x < M_prev, ∑ y ∈ fibre M_prev (q ^ e) x, μ' y ≤ μ x)
    (hpointwise : ∀ x < M_prev, ∀ y ∈ fibre M_prev (q ^ e) x, μ' y ≤ 2 * μ x / ((q ^ e : ℕ) : ℝ)) :
    ∀ h, h ∣ M_prev * q ^ e → ∀ a,
      ∑ y ∈ (Finset.range (M_prev * q ^ e)).filter (fun y => y ≡ a [MOD h]), μ' y ≤
        (2 : ℝ) ^ h.primeFactors.card / (h : ℝ) := by
  intro h hdvd a
  have hq_pos : 0 < q := hq.pos
  have hQ_pos : 0 < q ^ e := pow_pos hq_pos e
  obtain ⟨hmul, hbe, hh'_dvd, hnd, hcop_h'⟩ := dvd_split_prime_pow hM hq hcop hdvd
  set b := h.factorization q
  set h' := h / q ^ b
  have hh_ne : h ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hM.ne' hQ_pos.ne') hdvd
  have hh'_ne : h' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hh_ne hmul
  by_cases hb0 : b = 0
  · have hh_eq : h = h' := by simpa [hb0] using hmul
    rw [hh_eq]
    have hsplit : ∑ y ∈ (Finset.range (M_prev * q ^ e)).filter (fun y => y ≡ a [MOD h']), μ' y =
        ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']),
          ∑ y ∈ fibre M_prev (q ^ e) x, μ' y := by
      rw [Finset.sum_filter, sum_range_mul_eq_sum_fibre hM, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx_mod
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hymod : y % M_prev = x := (Finset.mem_filter.mp hy).2
        have hy_mod : y ≡ a [MOD h'] := by
          have h1 : y ≡ y % M_prev [MOD h'] := (Nat.mod_modEq y M_prev).symm.of_dvd hh'_dvd
          rw [hymod] at h1
          exact h1.trans hx_mod
        simp [hy_mod]
      · refine Finset.sum_eq_zero fun y hy => ?_
        have hymod : y % M_prev = x := (Finset.mem_filter.mp hy).2
        have hnot : ¬ y ≡ a [MOD h'] := by
          intro hy_mod
          have h1 : x ≡ y [MOD h'] := by
            rw [← hymod]
            exact (Nat.mod_modEq y M_prev).of_dvd hh'_dvd
          exact hx_mod (h1.trans hy_mod)
        simp [hnot]
    rw [hsplit]
    calc
      ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']),
          ∑ y ∈ fibre M_prev (q ^ e) x, μ' y
        ≤ ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']), μ x :=
          Finset.sum_le_sum fun x hx => hfibre_le x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      _ ≤ (2 : ℝ) ^ h'.primeFactors.card / (h' : ℝ) := hinv h' hh'_dvd a
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    have hsplit : ∑ y ∈ (Finset.range (M_prev * q ^ e)).filter (fun y => y ≡ a [MOD h]), μ' y =
        ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']),
          ∑ y ∈ (fibre M_prev (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b]), μ' y := by
      rw [Finset.sum_filter, sum_range_mul_eq_sum_fibre hM, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx_mod
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hymod : y % M_prev = x := (Finset.mem_filter.mp hy).2
        have hy_h' : y ≡ a [MOD h'] := by
          have h1 : y ≡ y % M_prev [MOD h'] := (Nat.mod_modEq y M_prev).symm.of_dvd hh'_dvd
          rw [hymod] at h1
          exact h1.trans hx_mod
        have hiff : y ≡ a [MOD h] ↔ y ≡ a [MOD q ^ b] := by
          rw [hmul, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_h']
          exact ⟨fun h => h.2, fun h => ⟨hy_h', h⟩⟩
        simp [hiff]
      · refine Finset.sum_eq_zero fun y hy => ?_
        have hymod : y % M_prev = x := (Finset.mem_filter.mp hy).2
        have hnot : ¬ y ≡ a [MOD h] := by
          intro hy_mod
          rw [hmul, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_h'] at hy_mod
          have h1 : x ≡ y [MOD h'] := by
            rw [← hymod]
            exact (Nat.mod_modEq y M_prev).of_dvd hh'_dvd
          exact hx_mod (h1.trans hy_mod.1)
        simp [hnot]
    rw [hsplit]
    have hinner : ∀ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']),
        ∑ y ∈ (fibre M_prev (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b]), μ' y ≤
          (2 / ((q ^ b : ℕ) : ℝ)) * μ x := by
      intro x hx
      have hxlt : x < M_prev := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      calc
        ∑ y ∈ (fibre M_prev (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b]), μ' y
          ≤ ∑ _y ∈ (fibre M_prev (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b]),
              (2 * μ x / ((q ^ e : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun y hy => hpointwise x hxlt y (Finset.mem_filter.mp hy).1
        _ = (((fibre M_prev (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b])).card : ℝ) *
              (2 * μ x / ((q ^ e : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((q ^ (e - b) : ℕ) : ℝ) * (2 * μ x / ((q ^ e : ℕ) : ℝ)) := by
            rw [card_fibre_filter_modEq hxlt hq_pos hbe (hcop.pow_right b)]
        _ = (2 / ((q ^ b : ℕ) : ℝ)) * μ x := by
            have hqpow : ((q ^ e : ℕ) : ℝ) = ((q ^ (e - b) : ℕ) : ℝ) * ((q ^ b : ℕ) : ℝ) := by
              rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hbe]
            have h1 : ((q ^ (e - b) : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hq_pos _)).ne'
            have h2 : ((q ^ b : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hq_pos _)).ne'
            rw [hqpow]
            field_simp
    calc
      ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']),
          ∑ y ∈ (fibre M_prev (q ^ e) x).filter (fun y => y ≡ a [MOD q ^ b]), μ' y
        ≤ ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']),
            (2 / ((q ^ b : ℕ) : ℝ)) * μ x := Finset.sum_le_sum hinner
      _ = (2 / ((q ^ b : ℕ) : ℝ)) *
            ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h']), μ x := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / ((q ^ b : ℕ) : ℝ)) * ((2 : ℝ) ^ h'.primeFactors.card / (h' : ℝ)) := by
          gcongr
          exact hinv h' hh'_dvd a
      _ = (2 : ℝ) ^ h.primeFactors.card / (h : ℝ) := by
          have hcard : h.primeFactors.card = h'.primeFactors.card + 1 := by
            rw [hmul]
            exact primeFactors_mul_prime_pow_card hh'_ne hq hb_pos hnd
          have hhcast : (h : ℝ) = (h' : ℝ) * ((q ^ b : ℕ) : ℝ) := by
            rw [hmul, Nat.cast_mul]
          rw [hcard, pow_succ', hhcast]
          ring

private lemma distortion_step_pair_bound {M_prev q e di dj ri rj : ℕ} {μ : ℕ → ℝ}
    (hM : 0 < M_prev) (hq : q.Prime) (hlt : ∀ p ∈ M_prev.primeFactors, p < q)
    (hcop : Nat.Coprime M_prev q)
    (hnonneg : ∀ x < M_prev, 0 ≤ μ x)
    (hinv : ∀ h, h ∣ M_prev → ∀ a,
      ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h]), μ x ≤
        (2 : ℝ) ^ h.primeFactors.card / (h : ℝ))
    (hdi_gt : 1 < di) (hdi_dvd : di ∣ M_prev * q ^ e) (hq_di : q ∣ di)
    (hdj_gt : 1 < dj) (hdj_dvd : dj ∣ M_prev * q ^ e) (hq_dj : q ∣ dj) :
    let ai := di.factorization q
    let aj := dj.factorization q
    let ui := di / q ^ ai
    let uj := dj / q ^ aj
    let gi : ℕ → ℝ := fun x => if x ≡ ri [MOD ui] then (1 : ℝ) / ((q ^ ai : ℕ) : ℝ) else 0
    let gj : ℕ → ℝ := fun x => if x ≡ rj [MOD uj] then (1 : ℝ) / ((q ^ aj : ℕ) : ℝ) else 0
    4 * (∑ x ∈ Finset.range M_prev, μ x * (gi x * gj x)) ≤ 2 * weight (Nat.lcm di dj) := by
  intro ai aj ui uj gi gj
  have hq_pos : 0 < q := hq.pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  obtain ⟨hmul_i, _, hui_dvd, _, _⟩ := dvd_split_prime_pow hM hq hcop hdi_dvd
  obtain ⟨hmul_j, _, huj_dvd, _, _⟩ := dvd_split_prime_pow hM hq hcop hdj_dvd
  have ha_i_pos : 1 ≤ ai :=
    Nat.Prime.dvd_iff_one_le_factorization hq (by omega) |>.mp hq_di
  have ha_j_pos : 1 ≤ aj :=
    Nat.Prime.dvd_iff_one_le_factorization hq (by omega) |>.mp hq_dj
  set h := Nat.lcm ui uj
  have hh_dvd : h ∣ M_prev := Nat.lcm_dvd hui_dvd huj_dvd
  have hh_ne : h ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hh_dvd
  have hq_nd_h : ¬ q ∣ h := fun hqh => hq.coprime_iff_not_dvd.mp hcop.symm (dvd_trans hqh hh_dvd)
  set Sij := (Finset.range M_prev).filter (fun x => x ≡ ri [MOD ui] ∧ x ≡ rj [MOD uj])
  have hsum_eq : ∑ x ∈ Finset.range M_prev, μ x * (gi x * gj x) =
      (1 / (((q ^ ai : ℕ) : ℝ) * ((q ^ aj : ℕ) : ℝ))) * ∑ x ∈ Sij, μ x := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxi : x ≡ ri [MOD ui] <;> by_cases hxj : x ≡ rj [MOD uj]
    · simp only [gi, gj, if_pos hxi, if_pos hxj, if_pos (And.intro hxi hxj)]
      ring
    · simp only [gi, gj, if_pos hxi, if_neg hxj, mul_zero,
        if_neg (show ¬ (x ≡ ri [MOD ui] ∧ x ≡ rj [MOD uj]) from fun h => hxj h.2)]
    · simp only [gi, gj, if_neg hxi, zero_mul, mul_zero,
        if_neg (show ¬ (x ≡ ri [MOD ui] ∧ x ≡ rj [MOD uj]) from fun h => hxi h.1)]
    · simp only [gi, gj, if_neg hxi, zero_mul, mul_zero,
        if_neg (show ¬ (x ≡ ri [MOD ui] ∧ x ≡ rj [MOD uj]) from fun h => hxi h.1)]
  have hSij_bound : ∑ x ∈ Sij, μ x ≤ (2 : ℝ) ^ h.primeFactors.card / (h : ℝ) := by
    by_cases hne : Sij.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨_, hx0i, hx0j⟩ := Finset.mem_filter.mp hx0
      have hsub : Sij ⊆ (Finset.range M_prev).filter (fun x => x ≡ x0 [MOD h]) := by
        intro x hx
        obtain ⟨hxlt, hxi, hxj⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxlt, modEq_lcm (hxi.trans hx0i.symm) (hxj.trans hx0j.symm)⟩
      calc
        ∑ x ∈ Sij, μ x ≤ ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ x0 [MOD h]), μ x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
            hnonneg x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
        _ ≤ (2 : ℝ) ^ h.primeFactors.card / (h : ℝ) := hinv h hh_dvd x0
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  set m := Nat.lcm di dj
  set k := max ai aj
  have hk_pos : 0 < k := lt_of_lt_of_le (by omega : 0 < ai) (le_max_left _ _)
  have hm_eq : m = h * q ^ k := by
    apply Nat.dvd_antisymm
    · refine Nat.lcm_dvd ?_ ?_
      · rw [hmul_i]
        exact mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.pow_dvd_pow q (le_max_left _ _))
      · rw [hmul_j]
        exact mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.pow_dvd_pow q (le_max_right _ _))
    · have hcop_hk : Nat.Coprime h (q ^ k) := ((hq.coprime_iff_not_dvd.mpr hq_nd_h).symm).pow_right k
      refine hcop_hk.mul_dvd_of_dvd_of_dvd ?_ ?_
      · refine Nat.lcm_dvd ?_ ?_
        · exact dvd_trans ⟨q ^ ai, hmul_i⟩ (Nat.dvd_lcm_left _ _)
        · exact dvd_trans ⟨q ^ aj, hmul_j⟩ (Nat.dvd_lcm_right _ _)
      · rcases le_total ai aj with hij_le | hji_le
        · rw [show k = aj from max_eq_right hij_le]
          exact dvd_trans ⟨uj, by rw [hmul_j, mul_comm]⟩ (Nat.dvd_lcm_right _ _)
        · rw [show k = ai from max_eq_left hji_le]
          exact dvd_trans ⟨ui, by rw [hmul_i, mul_comm]⟩ (Nat.dvd_lcm_left _ _)
  have hm_card : m.primeFactors.card = h.primeFactors.card + 1 := by
    rw [hm_eq]
    exact primeFactors_mul_prime_pow_card hh_ne hq hk_pos hq_nd_h
  have hm_sup : m.primeFactors.sup id = q := by
    have hq_mem : q ∈ m.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul hh_ne (pow_ne_zero k hq.ne_zero),
          Nat.primeFactors_pow q hk_pos.ne', hq.primeFactors]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self q)
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      rw [hm_eq, Nat.primeFactors_mul hh_ne (pow_ne_zero k hq.ne_zero),
          Nat.primeFactors_pow q hk_pos.ne', hq.primeFactors, Finset.mem_union, Finset.mem_singleton] at hp
      rcases hp with hp_h | rfl
      · have hpM : p ∈ M_prev.primeFactors := Nat.primeFactors_mono hh_dvd hM.ne' hp_h
        exact (hlt p hpM).le
      · exact le_rfl
    · exact Finset.le_sup (f := id) hq_mem
  have hpow_le : q ^ k * q ≤ q ^ ai * q ^ aj := by
    rw [← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right hq_pos (by omega)
  have hden_le : (m : ℝ) * (q : ℝ) ≤ (h : ℝ) * (((q ^ ai : ℕ) : ℝ) * ((q ^ aj : ℕ) : ℝ)) := by
    have h1 : m * q ≤ h * (q ^ ai * q ^ aj) := by
      rw [hm_eq, mul_assoc]
      exact Nat.mul_le_mul_left h hpow_le
    exact_mod_cast h1
  have hden_pos : 0 < (m : ℝ) * (q : ℝ) := by
    have hm_pos : 0 < m := by
      rw [hm_eq]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hh_ne) (pow_pos hq_pos k)
    exact mul_pos (Nat.cast_pos.mpr hm_pos) hq_posR
  rw [hsum_eq]
  calc
    4 * ((1 / (((q ^ ai : ℕ) : ℝ) * ((q ^ aj : ℕ) : ℝ))) * ∑ x ∈ Sij, μ x)
      ≤ 4 * ((1 / (((q ^ ai : ℕ) : ℝ) * ((q ^ aj : ℕ) : ℝ))) *
          ((2 : ℝ) ^ h.primeFactors.card / (h : ℝ))) := by
        gcongr
    _ = 2 * ((2 : ℝ) ^ (h.primeFactors.card + 1) /
          ((h : ℝ) * (((q ^ ai : ℕ) : ℝ) * ((q ^ aj : ℕ) : ℝ)))) := by
        rw [pow_succ']
        ring
    _ ≤ 2 * ((2 : ℝ) ^ (h.primeFactors.card + 1) / ((m : ℝ) * (q : ℝ))) := by
        gcongr
    _ = 2 * weight m := by
        unfold weight
        rw [hm_card, hm_sup]

private lemma distortion_step {M_prev q e : ℕ} {μ : ℕ → ℝ}
    {T_q : Finset ℕ} {d r : ℕ → ℕ}
    (hM : 0 < M_prev) (hq : q.Prime)
    (hlt : ∀ p ∈ M_prev.primeFactors, p < q)
    (hnonneg : ∀ x < M_prev, 0 ≤ μ x)
    (hinv : ∀ h, h ∣ M_prev → ∀ a,
      ∑ x ∈ (Finset.range M_prev).filter (fun x => x ≡ a [MOD h]), μ x ≤
        (2 : ℝ) ^ h.primeFactors.card / (h : ℝ))
    (hTq : ∀ i ∈ T_q, 1 < d i ∧ d i ∣ M_prev * q ^ e ∧ q ∣ d i) :
    ∃ μ' : ℕ → ℝ,
      (∀ y < M_prev * q ^ e, 0 ≤ μ' y) ∧
      (∀ y < M_prev * q ^ e, μ (y % M_prev) = 0 → μ' y = 0) ∧
      (∀ y < M_prev * q ^ e, (∃ i ∈ T_q, y ≡ r i [MOD d i]) → μ' y = 0) ∧
      (∀ h, h ∣ M_prev * q ^ e → ∀ a,
        ∑ y ∈ (Finset.range (M_prev * q ^ e)).filter (fun y => y ≡ a [MOD h]), μ' y ≤
          (2 : ℝ) ^ h.primeFactors.card / (h : ℝ)) ∧
      (∑ x ∈ Finset.range M_prev, μ x) - (∑ y ∈ Finset.range (M_prev * q ^ e), μ' y) ≤
        2 * ∑ u ∈ T_q ×ˢ T_q, weight (Nat.lcm (d u.1) (d u.2)) := by
  classical
  set Q := q ^ e
  have hq_pos : 0 < q := hq.pos
  have hQ_pos : 0 < Q := pow_pos hq_pos e
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hcop : Nat.Coprime M_prev q := coprime_of_lt_prime hM.ne' hq hlt
  let B : ℕ → Finset ℕ := fun x =>
    (fibre M_prev Q x).filter (fun y => ∃ i ∈ T_q, y ≡ r i [MOD d i])
  let α : ℕ → ℝ := fun x => ((B x).card : ℝ) / (Q : ℝ)
  let μ' : ℕ → ℝ := fun y =>
    let x := y % M_prev
    if α x ≤ (1 / 2 : ℝ) ∧ y ∉ B x then
      μ x / ((Q : ℝ) - ((B x).card : ℝ))
    else 0
  have hB_le : ∀ x < M_prev, (B x).card ≤ Q := fun x hx => by
    calc
      (B x).card ≤ (fibre M_prev Q x).card := Finset.card_filter_le _ _
      _ = Q := card_fibre hx
  have hdenom_ge : ∀ x < M_prev, α x ≤ (1 / 2 : ℝ) → (Q : ℝ) / 2 ≤ (Q : ℝ) - ((B x).card : ℝ) := by
    intro x _ hα
    have h1 : ((B x).card : ℝ) ≤ (Q : ℝ) / 2 := by
      rw [div_le_iff₀ hQ_posR] at hα
      linarith
    linarith
  have hμ'_nonneg : ∀ y < M_prev * Q, 0 ≤ μ' y := by
    intro y _
    dsimp only [μ']
    split_ifs with hcond
    · have hx : y % M_prev < M_prev := Nat.mod_lt y hM
      have hden : 0 < (Q : ℝ) - ((B (y % M_prev)).card : ℝ) := by
        linarith [hdenom_ge (y % M_prev) hx hcond.1]
      exact div_nonneg (hnonneg _ hx) hden.le
    · exact le_rfl
  have hμ'_zero_old : ∀ y < M_prev * Q, μ (y % M_prev) = 0 → μ' y = 0 := by
    intro y _ h0
    dsimp only [μ']
    split_ifs
    · simp [h0]
    · rfl
  have hμ'_zero_new : ∀ y < M_prev * Q, (∃ i ∈ T_q, y ≡ r i [MOD d i]) → μ' y = 0 := by
    intro y hy hcov
    have hyB : y ∈ B (y % M_prev) := by
      simp only [B, fibre, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hy, trivial⟩, hcov⟩
    dsimp only [μ']
    simp [hyB]
  have hμ'_pointwise : ∀ x < M_prev, ∀ y ∈ fibre M_prev Q x,
      μ' y ≤ 2 * μ x / (Q : ℝ) := by
    intro x hx y hy
    have hymod : y % M_prev = x := (Finset.mem_filter.mp hy).2
    dsimp only [μ']
    rw [hymod]
    split_ifs with hcond
    · have hden : (Q : ℝ) / 2 ≤ (Q : ℝ) - ((B x).card : ℝ) := hdenom_ge x hx hcond.1
      have hden_pos : 0 < (Q : ℝ) - ((B x).card : ℝ) := by linarith
      rw [div_le_div_iff₀ hden_pos hQ_posR]
      have hμx : 0 ≤ μ x := hnonneg x hx
      nlinarith
    · positivity [hnonneg x hx]
  have hfibre_sum : ∀ x < M_prev,
      ∑ y ∈ fibre M_prev Q x, μ' y = if α x ≤ (1 / 2 : ℝ) then μ x else 0 := by
    intro x hx
    split_ifs with hα
    · have hsub : B x ⊆ fibre M_prev Q x := Finset.filter_subset _ _
      have hcard : ((fibre M_prev Q x \ B x).card : ℝ) = (Q : ℝ) - ((B x).card : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_fibre hx, Nat.cast_sub (hB_le x hx)]
      have hden_pos : 0 < (Q : ℝ) - ((B x).card : ℝ) := by
        linarith [hdenom_ge x hx hα]
      have hrew : ∑ y ∈ fibre M_prev Q x, μ' y =
          ∑ y ∈ fibre M_prev Q x \ B x, (μ x / ((Q : ℝ) - ((B x).card : ℝ))) := by
        rw [← Finset.sum_sdiff hsub]
        have hB0 : ∑ y ∈ B x, μ' y = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hymod : y % M_prev = x := (Finset.mem_filter.mp (hsub hy)).2
          dsimp only [μ']
          rw [hymod, if_neg (fun h => h.2 hy)]
        rw [hB0, add_zero]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyF : y ∈ fibre M_prev Q x := (Finset.mem_sdiff.mp hy).1
        have hyNB : y ∉ B x := (Finset.mem_sdiff.mp hy).2
        have hymod : y % M_prev = x := (Finset.mem_filter.mp hyF).2
        dsimp only [μ']
        rw [hymod, if_pos ⟨hα, hyNB⟩]
      rw [hrew, Finset.sum_const, nsmul_eq_mul, hcard]
      exact mul_div_cancel₀ _ hden_pos.ne'
    · refine Finset.sum_eq_zero fun y hy => ?_
      have hymod : y % M_prev = x := (Finset.mem_filter.mp hy).2
      dsimp only [μ']
      rw [hymod, if_neg (fun h => hα h.1)]
  have hfibre_le : ∀ x < M_prev, ∑ y ∈ fibre M_prev Q x, μ' y ≤ μ x := by
    intro x hx
    rw [hfibre_sum x hx]
    split_ifs
    · exact le_rfl
    · exact hnonneg x hx
  have hinv' := distortion_step_inv hM hq hcop hinv hfibre_le hμ'_pointwise
  let a_exp : ℕ → ℕ := fun i => (d i).factorization q
  let u_part : ℕ → ℕ := fun i => d i / q ^ a_exp i
  let g : ℕ → ℕ → ℝ := fun i x =>
    if x ≡ r i [MOD u_part i] then (1 : ℝ) / ((q ^ a_exp i : ℕ) : ℝ) else 0
  have hα_le : ∀ x < M_prev, α x ≤ ∑ i ∈ T_q, g i x := by
    intro x hx
    have hsub : B x ⊆ T_q.biUnion (fun i => (fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i])) := by
      intro y hy
      simp only [B, Finset.mem_filter, Finset.mem_biUnion] at hy ⊢
      obtain ⟨hyF, i, hi, hmod⟩ := hy
      exact ⟨i, hi, hyF, hmod⟩
    have hcard_le : (B x).card ≤ ∑ i ∈ T_q, ((fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i])).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_leR : ((B x).card : ℝ) ≤
        ∑ i ∈ T_q, (((fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i])).card : ℝ) := by
      exact_mod_cast hcard_le
    calc
      α x = ((B x).card : ℝ) / (Q : ℝ) := rfl
      _ ≤ (∑ i ∈ T_q, (((fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i])).card : ℝ)) / (Q : ℝ) := by
          gcongr
      _ = ∑ i ∈ T_q, (((fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i])).card : ℝ) / (Q : ℝ) := by
          rw [Finset.sum_div]
      _ = ∑ i ∈ T_q, g i x := by
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨_, hd_dvd, _⟩ := hTq i hi
          obtain ⟨hmul, ha_le, hu_dvd, _, hcop_u⟩ := dvd_split_prime_pow hM hq hcop hd_dvd
          dsimp only [g]
          split_ifs with hxu
          · have hfilt : (fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i]) =
                (fibre M_prev Q x).filter (fun y => y ≡ r i [MOD q ^ a_exp i]) := by
              ext y
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hyF, hmod⟩
                rw [hmul, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_u] at hmod
                exact ⟨hyF, hmod.2⟩
              · rintro ⟨hyF, hmod⟩
                refine ⟨hyF, ?_⟩
                rw [hmul, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_u]
                refine ⟨?_, hmod⟩
                have hymod : y % M_prev = x := (Finset.mem_filter.mp hyF).2
                have h1 : y ≡ y % M_prev [MOD u_part i] := (Nat.mod_modEq y M_prev).symm.of_dvd hu_dvd
                rw [hymod] at h1
                exact h1.trans hxu
            rw [hfilt, card_fibre_filter_modEq hx hq_pos ha_le (hcop.pow_right (a_exp i))]
            have hqpow : ((q ^ e : ℕ) : ℝ) = ((q ^ (e - a_exp i) : ℕ) : ℝ) * ((q ^ a_exp i : ℕ) : ℝ) := by
              rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel ha_le]
            have h1 : ((q ^ (e - a_exp i) : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hq_pos _)).ne'
            have h2 : ((q ^ a_exp i : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hq_pos _)).ne'
            change ((q ^ (e - a_exp i) : ℕ) : ℝ) / ((q ^ e : ℕ) : ℝ) = 1 / ((q ^ a_exp i : ℕ) : ℝ)
            rw [hqpow]
            field_simp
          · have hempty : (fibre M_prev Q x).filter (fun y => y ≡ r i [MOD d i]) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro y hyF hmod
              rw [hmul, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_u] at hmod
              have hymod : y % M_prev = x := (Finset.mem_filter.mp hyF).2
              have h1 : x ≡ y [MOD u_part i] := by
                rw [← hymod]
                exact (Nat.mod_modEq y M_prev).of_dvd hu_dvd
              exact hxu (h1.trans hmod.1)
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hloss : (∑ x ∈ Finset.range M_prev, μ x) - (∑ y ∈ Finset.range (M_prev * Q), μ' y) ≤
      2 * ∑ u ∈ T_q ×ˢ T_q, weight (Nat.lcm (d u.1) (d u.2)) := by
    rw [sum_range_mul_eq_sum_fibre hM, ← Finset.sum_sub_distrib]
    have hstep1 : ∑ x ∈ Finset.range M_prev, (μ x - ∑ y ∈ fibre M_prev Q x, μ' y) ≤
        4 * ∑ x ∈ Finset.range M_prev, μ x * (α x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hxlt : x < M_prev := Finset.mem_range.mp hx
      have hμx : 0 ≤ μ x := hnonneg x hxlt
      rw [hfibre_sum x hxlt]
      split_ifs with hα
      · rw [sub_self]
        positivity
      · rw [sub_zero]
        have hgt : (1 / 2 : ℝ) < α x := lt_of_not_ge hα
        have h4 : (1 : ℝ) ≤ 4 * (α x) ^ 2 := by nlinarith
        nlinarith
    have hstep2 : ∑ x ∈ Finset.range M_prev, μ x * (α x) ^ 2 ≤
        ∑ u ∈ T_q ×ˢ T_q, ∑ x ∈ Finset.range M_prev, μ x * (g u.1 x * g u.2 x) := by
      calc
        ∑ x ∈ Finset.range M_prev, μ x * (α x) ^ 2
          ≤ ∑ x ∈ Finset.range M_prev, μ x * (∑ i ∈ T_q, g i x) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxlt : x < M_prev := Finset.mem_range.mp hx
            have hα0 : 0 ≤ α x := by dsimp only [α]; positivity
            have hle := hα_le x hxlt
            gcongr
            exact hnonneg x hxlt
        _ = ∑ x ∈ Finset.range M_prev, ∑ u ∈ T_q ×ˢ T_q, μ x * (g u.1 x * g u.2 x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
        _ = ∑ u ∈ T_q ×ˢ T_q, ∑ x ∈ Finset.range M_prev, μ x * (g u.1 x * g u.2 x) := by
            rw [Finset.sum_comm]
    calc
      ∑ x ∈ Finset.range M_prev, (μ x - ∑ y ∈ fibre M_prev Q x, μ' y)
        ≤ 4 * ∑ x ∈ Finset.range M_prev, μ x * (α x) ^ 2 := hstep1
      _ ≤ 4 * ∑ u ∈ T_q ×ˢ T_q, ∑ x ∈ Finset.range M_prev, μ x * (g u.1 x * g u.2 x) := by
          gcongr
      _ = ∑ u ∈ T_q ×ˢ T_q, 4 * (∑ x ∈ Finset.range M_prev, μ x * (g u.1 x * g u.2 x)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ u ∈ T_q ×ˢ T_q, 2 * weight (Nat.lcm (d u.1) (d u.2)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hu
          obtain ⟨hdi_gt, hdi_dvd, hq_di⟩ := hTq u.1 hi
          obtain ⟨hdj_gt, hdj_dvd, hq_dj⟩ := hTq u.2 hj
          exact distortion_step_pair_bound hM hq hlt hcop hnonneg hinv
            hdi_gt hdi_dvd hq_di hdj_gt hdj_dvd hq_dj
      _ = 2 * ∑ u ∈ T_q ×ˢ T_q, weight (Nat.lcm (d u.1) (d u.2)) := by
          rw [← Finset.mul_sum]
  exact ⟨μ', hμ'_nonneg, hμ'_zero_old, hμ'_zero_new, hinv', hloss⟩

theorem OMA.solution : OMA.R_oeis_a101036_R1.H2 := by
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro T d r hd hcov
  classical
  set M := T.lcm d
  have hM_ne : M ≠ 0 := by
    intro h0
    have h0' : ∃ i ∈ T, d i = 0 := by
      have : M = 0 := h0
      rw [Finset.lcm_eq_zero_iff] at this
      exact this
    obtain ⟨i, hi, hdi0⟩ := h0'
    have := hd i hi
    omega
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  let P : ℕ → Finset ℕ := fun N => M.primeFactors.filter (· ≤ N)
  let M_part : ℕ → ℕ := fun N => ∏ p ∈ P N, p ^ (M.factorization p)
  let T_le : ℕ → Finset ℕ := fun N => T.filter (fun i => (d i).primeFactors.sup id ≤ N)
  let T_eq : ℕ → Finset ℕ := fun N => T.filter (fun i => (d i).primeFactors.sup id = N)
  have hM_part_pos : ∀ N, 0 < M_part N := fun N => by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_pos hp_prime.pos _
  have hM_part_primes : ∀ N p, p ∈ (M_part N).primeFactors → p ∈ P N := by
    intro N p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ ∏ q ∈ P N, q ^ (M.factorization q) := Nat.dvd_of_mem_primeFactors hp
    rw [hp_prime.prime.dvd_finsetProd_iff] at hp_dvd
    obtain ⟨q, hq_mem, hp_dvd_q⟩ := hp_dvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
    have hp_dvd_q' : p ∣ q := hp_prime.dvd_of_dvd_pow hp_dvd_q
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hp_dvd_q'
    rwa [hpq]
  have hd_dvd_M_part : ∀ N, ∀ i ∈ T_le N, d i ∣ M_part N := by
    intro N i hi
    obtain ⟨hiT, hsup⟩ := Finset.mem_filter.mp hi
    have hdi_ne : d i ≠ 0 := by have := hd i hiT; omega
    have hdi_dvd_M : d i ∣ M := Finset.dvd_lcm hiT
    rw [← Nat.prod_factorization_pow_eq_self hdi_ne]
    rw [Finsupp.prod, Nat.support_factorization]
    have hsub : (d i).primeFactors ⊆ P N := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hdi_dvd_M hM_ne hp, ?_⟩
      exact le_trans (Finset.le_sup (f := id) hp) hsup
    calc
      ∏ p ∈ (d i).primeFactors, p ^ ((d i).factorization p)
        ∣ ∏ p ∈ (d i).primeFactors, p ^ (M.factorization p) := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
          exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hdi_ne hM_ne).mpr hdi_dvd_M p)
      _ ∣ ∏ p ∈ P N, p ^ (M.factorization p) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hind : ∀ N : ℕ, ∃ μ : ℕ → ℝ,
      (∀ x < M_part N, 0 ≤ μ x) ∧
      (∀ x < M_part N, ∀ i ∈ T_le N, x ≡ r i [MOD d i] → μ x = 0) ∧
      (∀ h, h ∣ M_part N → ∀ a,
        ∑ x ∈ (Finset.range (M_part N)).filter (fun x => x ≡ a [MOD h]), μ x ≤
          (2 : ℝ) ^ h.primeFactors.card / (h : ℝ)) ∧
      1 - ∑ x ∈ Finset.range (M_part N), μ x ≤
        2 * ∑ q ∈ P N, ∑ u ∈ T_eq q ×ˢ T_eq q, weight (Nat.lcm (d u.1) (d u.2)) := by
    intro N
    induction N with
    | zero =>
      have hP0 : P 0 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      have hM0 : M_part 0 = 1 := by simp [M_part, hP0]
      have hT0 : T_le 0 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi
        have hdi_gt : 1 < d i := hd i hi
        have hne : (d i).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hdi_gt
        obtain ⟨p, hp⟩ := hne
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        have hple : p ≤ (d i).primeFactors.sup id := Finset.le_sup (f := id) hp
        omega
      refine ⟨fun _ => (1 : ℝ), ?_, ?_, ?_, ?_⟩
      · intro _ _; norm_num
      · intro _ _ i hi; rw [hT0] at hi; exact absurd hi (Finset.notMem_empty i)
      · intro h hdvd a
        rw [hM0, Nat.dvd_one] at hdvd
        subst hdvd
        rw [hM0]
        simp [Nat.ModEq, Nat.mod_one]
      · simp [hM0, hP0]
    | succ N ih =>
      obtain ⟨μ, hnonneg, havoid, hinv, hloss⟩ := ih
      set q := N + 1
      by_cases hq_mem : q ∈ M.primeFactors
      · have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hq_not_PN : q ∉ P N := by
          simp only [P, Finset.mem_filter, not_and]
          intro _; omega
        have hP_succ : P q = insert q (P N) := by
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hpM, hple⟩
            rcases lt_or_eq_of_le hple with hlt | rfl
            · exact Or.inr ⟨hpM, by omega⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hpM, hple⟩)
            · exact ⟨hq_mem, le_rfl⟩
            · exact ⟨hpM, by omega⟩
        have hM_succ : M_part q = M_part N * q ^ (M.factorization q) := by
          dsimp only [M_part]
          rw [hP_succ, Finset.prod_insert hq_not_PN, mul_comm]
        have hlt : ∀ p ∈ (M_part N).primeFactors, p < q := by
          intro p hp
          have hpP := hM_part_primes N p hp
          have hple : p ≤ N := (Finset.mem_filter.mp hpP).2
          omega
        have hTq : ∀ i ∈ T_eq q, 1 < d i ∧ d i ∣ M_part N * q ^ (M.factorization q) ∧ q ∣ d i := by
          intro i hi
          obtain ⟨hiT, hsup⟩ := Finset.mem_filter.mp hi
          have hdi_gt : 1 < d i := hd i hiT
          have hi_le : i ∈ T_le q := Finset.mem_filter.mpr ⟨hiT, by omega⟩
          have hd_dvd : d i ∣ M_part N * q ^ (M.factorization q) := by
            rw [← hM_succ]
            exact hd_dvd_M_part q i hi_le
          have hne : (d i).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hdi_gt
          have hq_in : q ∈ (d i).primeFactors := by
            rw [← hsup]
            exact sup_id_mem_of_nonempty hne
          exact ⟨hdi_gt, hd_dvd, Nat.dvd_of_mem_primeFactors hq_in⟩
        obtain ⟨μ', hnonneg', hzero_old, hzero_new, hinv', hstep_loss⟩ :=
          distortion_step (hM_part_pos N) hq hlt hnonneg hinv hTq
        refine ⟨μ', ?_, ?_, ?_, ?_⟩
        · simpa [hM_succ] using hnonneg'
        · intro y hy i hi hmod
          rw [hM_succ] at hy
          obtain ⟨hiT, hsup⟩ := Finset.mem_filter.mp hi
          rcases lt_or_eq_of_le hsup with hlt_sup | heq_sup
          · have hi_prev : i ∈ T_le N := Finset.mem_filter.mpr ⟨hiT, by omega⟩
            have hd_prev : d i ∣ M_part N := hd_dvd_M_part N i hi_prev
            have hmod_prev : y % M_part N ≡ r i [MOD d i] :=
              ((Nat.mod_modEq y (M_part N)).of_dvd hd_prev).trans hmod
            exact hzero_old y hy (havoid (y % M_part N) (Nat.mod_lt y (hM_part_pos N)) i hi_prev hmod_prev)
          · exact hzero_new y hy ⟨i, Finset.mem_filter.mpr ⟨hiT, heq_sup⟩, hmod⟩
        · simpa [hM_succ] using hinv'
        · rw [hM_succ, hP_succ, Finset.sum_insert hq_not_PN]
          linarith
      · have hP_eq : P q = P N := by
          ext p
          simp only [P, Finset.mem_filter]
          constructor
          · rintro ⟨hpM, hple⟩
            refine ⟨hpM, ?_⟩
            have hpne : p ≠ q := fun h => hq_mem (h ▸ hpM)
            omega
          · rintro ⟨hpM, hple⟩
            exact ⟨hpM, by omega⟩
        have hM_eq : M_part q = M_part N := by simp [M_part, hP_eq]
        have hT_eq : T_le q = T_le N := by
          ext i
          simp only [T_le, Finset.mem_filter]
          constructor
          · rintro ⟨hiT, hsup⟩
            refine ⟨hiT, ?_⟩
            have hne_q : (d i).primeFactors.sup id ≠ q := by
              intro hEq
              have hne : (d i).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (hd i hiT)
              have hq_in : q ∈ (d i).primeFactors := hEq ▸ sup_id_mem_of_nonempty hne
              exact hq_mem (Nat.primeFactors_mono (Finset.dvd_lcm hiT) hM_ne hq_in)
            omega
          · rintro ⟨hiT, hsup⟩
            exact ⟨hiT, by omega⟩
        refine ⟨μ, ?_, ?_, ?_, ?_⟩
        · simpa [hM_eq] using hnonneg
        · simpa [hM_eq, hT_eq] using havoid
        · simpa [hM_eq] using hinv
        · simpa [hM_eq, hP_eq] using hloss
  obtain ⟨μ, _, havoid, _, hloss⟩ := hind M
  have hPM : P M = M.primeFactors := by
    ext p
    simp only [P, Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    exact Nat.le_of_dvd hM_pos (Nat.dvd_of_mem_primeFactors hp)
  have hMM : M_part M = M := by
    dsimp only [M_part]
    rw [hPM, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hM_ne
  have hTM : T_le M = T := by
    ext i
    simp only [T_le, Finset.mem_filter, and_iff_left_iff_imp]
    intro hi
    refine Finset.sup_le fun p hp => ?_
    have hpM : p ∈ M.primeFactors := Nat.primeFactors_mono (Finset.dvd_lcm hi) hM_ne hp
    exact Nat.le_of_dvd hM_pos (Nat.dvd_of_mem_primeFactors hpM)
  have hsum0 : ∑ x ∈ Finset.range (M_part M), μ x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxlt : x < M_part M := Finset.mem_range.mp hx
    obtain ⟨i, hiT, hmod⟩ := hcov x
    have hi : i ∈ T_le M := by rwa [hTM]
    exact havoid x hxlt i hi hmod
  rw [hsum0, sub_zero, hPM] at hloss
  have hdisj : Set.PairwiseDisjoint (M.primeFactors : Set ℕ) (fun q => T_eq q ×ˢ T_eq q) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    have h1 : (d u.1).primeFactors.sup id = q₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hu1).1).2
    have h2 : (d u.1).primeFactors.sup id = q₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hu2).1).2
    exact hne (h1.symm.trans h2)
  have hsub : M.primeFactors.biUnion (fun q => T_eq q ×ˢ T_eq q) ⊆ T ×ˢ T := by
    intro u hu
    obtain ⟨q, _, huq⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp huq
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
  have hsum_le : ∑ q ∈ M.primeFactors, ∑ u ∈ T_eq q ×ˢ T_eq q, weight (Nat.lcm (d u.1) (d u.2)) ≤
      ∑ u ∈ T ×ˢ T, weight (Nat.lcm (d u.1) (d u.2)) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => weight_nonneg _
  change (1 / 2 : ℝ) ≤ ∑ u ∈ T ×ˢ T, weight (Nat.lcm (d u.1) (d u.2))
  linarith
