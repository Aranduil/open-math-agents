import OMAStatements.S_mo_65799_c2
import Mathlib

namespace OMA.P65799

lemma normG (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma normOne {α : GaussianInt} (hu : IsUnit α) : α.norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) α).2 hu

lemma split : ∀ (k : ℕ) (α β : GaussianInt) (B : ℤ), α.norm.natAbs = k → α ≠ 0 →
    β.norm = α.norm * B → ∃ z t : GaussianInt, β = z * t ∧ z.norm = α.norm ∧ t.norm = B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro α β B hk hα hβ
  by_cases hu : IsUnit α
  · refine ⟨1, β, by ring, ?_, ?_⟩
    · rw [normOne hu]; simp
    · rw [hβ, normOne hu, one_mul]
  · obtain ⟨π, hπi, hπα⟩ := WfDvdMonoid.exists_irreducible_factor hu hα
    have hπ : Prime π := hπi.prime
    obtain ⟨α', rfl⟩ := hπα
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hα'0 : α' ≠ 0 := right_ne_zero_of_mul hα
    have hNπ : 0 < π.norm := GaussianInt.norm_pos.2 hπ0
    have hNπ1 : π.norm ≠ 1 := fun h => hπ.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by norm_num) π).1 h)
    have hNα' : 0 < α'.norm := GaussianInt.norm_pos.2 hα'0
    have hlt : α'.norm.natAbs < k := by
      rw [← hk, Zsqrtd.norm_mul]
      have h1 : 1 < π.norm := by omega
      have h2 : α'.norm < π.norm * α'.norm := by nlinarith
      zify
      rw [abs_of_pos hNα', abs_of_pos (mul_pos hNπ hNα')]
      exact h2
    have hdiv : π ∣ β * star β := by
      rw [← Zsqrtd.norm_eq_mul_conj, hβ, Zsqrtd.norm_mul]
      push_cast
      rw [Zsqrtd.norm_eq_mul_conj π]
      exact ⟨star π * (α'.norm : GaussianInt) * (B : GaussianInt), by ring⟩
    rcases hπ.dvd_or_dvd hdiv with ⟨β', rfl⟩ | ⟨γ, hγ⟩
    · have h' : β'.norm = α'.norm * B := by
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, mul_assoc] at hβ
        exact mul_left_cancel₀ hNπ.ne' hβ
      obtain ⟨z, t, h1, h2, h3⟩ := ih _ hlt α' β' B rfl hα'0 h'
      refine ⟨π * z, t, by rw [h1]; ring, ?_, h3⟩
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, h2]
    · have hγn : γ.norm = α'.norm * B := by
        have e1 : (star β).norm = π.norm * γ.norm := by rw [hγ, Zsqrtd.norm_mul]
        rw [Zsqrtd.norm_conj, hβ, Zsqrtd.norm_mul, mul_assoc] at e1
        exact (mul_left_cancel₀ hNπ.ne' e1).symm
      have hγn' : (star γ).norm = α'.norm * B := by rw [Zsqrtd.norm_conj, hγn]
      obtain ⟨z, t, h1, h2, h3⟩ := ih _ hlt α' (star γ) B rfl hα'0 hγn'
      refine ⟨star π * z, t, ?_, ?_, h3⟩
      · have : β = star π * star γ := by
          rw [← star_star β, hγ, star_mul']
        rw [this, h1]; ring
      · rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, h2, Zsqrtd.norm_conj]

lemma part1 (a b c d : ℤ) : (∃ m n p q : ℤ, OMA.S_mo_65799_c2.param m n p q = (a, b, c, d)) ↔
      (a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2 ∧ 2 ∣ b ∧ 2 ∣ c ∧ 0 ≤ d ∧
        (∃ x y : ℤ, d + a = 2 * (x ^ 2 + y ^ 2)) ∧ (∃ u v : ℤ, d - a = 2 * (u ^ 2 + v ^ 2))) := by
  constructor
  · rintro ⟨m, n, p, q, h⟩
    simp only [OMA.S_mo_65799_c2.param, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨by ring, ⟨_, rfl⟩, ⟨_, rfl⟩, by positivity, ⟨m, n, by ring⟩, ⟨p, q, by ring⟩⟩
  · rintro ⟨h, ⟨b', rfl⟩, ⟨c', rfl⟩, -, ⟨x, y, hxy⟩, ⟨u, v, huv⟩⟩
    have ha : a = (x ^ 2 + y ^ 2) - (u ^ 2 + v ^ 2) := by linarith
    have hd' : d = (x ^ 2 + y ^ 2) + (u ^ 2 + v ^ 2) := by linarith
    have key : b' ^ 2 + c' ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by
      rw [ha, hd'] at h
      have h4 : 4 * (b' ^ 2 + c' ^ 2) = 4 * ((x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2)) := by
        linear_combination h
      linarith
    by_cases hA : x ^ 2 + y ^ 2 = 0
    · have hb : b' = 0 := by nlinarith
      have hc : c' = 0 := by nlinarith
      refine ⟨0, 0, u, v, ?_⟩
      simp only [OMA.S_mo_65799_c2.param, Prod.mk.injEq]
      refine ⟨by rw [ha, hA]; ring, by rw [hb]; ring, by rw [hc]; ring, by rw [hd', hA]; ring⟩
    · have hα : (⟨x, y⟩ : GaussianInt) ≠ 0 := by
        intro h0
        apply hA
        have h1 := congrArg Zsqrtd.re h0
        have h2 := congrArg Zsqrtd.im h0
        simp at h1 h2
        rw [h1, h2]; ring
      have hβ : (⟨b', c'⟩ : GaussianInt).norm = (⟨x, y⟩ : GaussianInt).norm * (u ^ 2 + v ^ 2) := by
        rw [normG, normG]; exact key
      obtain ⟨z, t, h1, h2, h3⟩ := split _ _ _ _ rfl hα hβ
      have hre := congrArg Zsqrtd.re h1
      have him := congrArg Zsqrtd.im h1
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
      rw [normG, normG] at h2
      rw [normG] at h3
      simp only at h2 hre him
      refine ⟨z.re, z.im, -t.im, t.re, ?_⟩
      simp only [OMA.S_mo_65799_c2.param, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ha]; linear_combination h2 - h3
      · linear_combination (-2) * hre
      · linear_combination (-2) * him
      · rw [hd']; linear_combination h2 + h3

lemma sq_mod4 (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have e : x ^ 2 = 4 * ((x / 2) ^ 2 + (x / 2) * (x % 2)) + (x % 2) ^ 2 := by
    conv_lhs => rw [hx]
    ring
  rw [e, Int.add_comm, Int.add_mul_emod_self_left]
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> rw [h] <;> norm_num

lemma notUnit2 : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]; omega

lemma part2 (a b c d : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2)
    (hp : OMA.S_mo_65799_c2.Primitive a b c d) :
    (Odd a ∧ Even b ∧ Even c) ∨ (Even a ∧ Odd b ∧ Even c) ∨ (Even a ∧ Even b ∧ Odd c) := by
  have ha := sq_mod4 a
  have hb := sq_mod4 b
  have hc := sq_mod4 c
  have hd := sq_mod4 d
  generalize a ^ 2 = A at h ha
  generalize b ^ 2 = B at h hb
  generalize c ^ 2 = C at h hc
  generalize d ^ 2 = D at h hd
  simp only [Int.odd_iff, Int.even_iff]
  by_cases h0 : d % 2 = 0
  · exfalso
    apply notUnit2
    apply hp 2 <;> apply Int.dvd_of_emod_eq_zero <;> omega
  · omega

lemma dvd_both (q : ℕ) (hq : q.Prime) (hq3 : q % 4 = 3) (b c : ℤ) (h : (q : ℤ) ∣ b ^ 2 + c ^ 2) :
    (q : ℤ) ∣ b ∧ (q : ℤ) ∣ c := by
  have := Fact.mk hq
  have hP := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq3
  have e : ((b ^ 2 + c ^ 2 : ℤ) : GaussianInt) = (⟨b, c⟩ : GaussianInt) * star ⟨b, c⟩ := by
    rw [← Zsqrtd.norm_eq_mul_conj, normG]
  have h' : (q : GaussianInt) ∣ (⟨b, c⟩ : GaussianInt) * star ⟨b, c⟩ := by
    rw [← e]
    obtain ⟨k, hk⟩ := h
    exact ⟨(k : GaussianInt), by rw [hk]; push_cast; ring⟩
  have hc : ((q : ℤ) : GaussianInt) = (q : GaussianInt) := by push_cast; rfl
  rcases hP.dvd_or_dvd h' with h1 | h1
  · rw [← hc, Zsqrtd.intCast_dvd] at h1
    exact h1
  · rw [← hc, Zsqrtd.intCast_dvd] at h1
    simp only [Zsqrtd.re_star, Zsqrtd.im_star] at h1
    exact ⟨h1.1, (dvd_neg).1 h1.2⟩

lemma sumsq (A B b c : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hk : b ^ 2 + c ^ 2 = A * B)
    (hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ A → (q : ℤ) ∣ B → (q : ℤ) ∣ b → (q : ℤ) ∣ c → False) :
    ∃ x y : ℤ, A = x ^ 2 + y ^ 2 := by
  have hM : (b.natAbs ^ 2 + c.natAbs ^ 2 : ℕ) = A.natAbs * B.natAbs := by
    zify
    rw [abs_of_nonneg hA, abs_of_nonneg hB, sq_abs, sq_abs]
    exact hk
  have hsq : ∃ x y : ℕ, A.natAbs = x ^ 2 + y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro q hqf hq3
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqf
    have := Fact.mk hq
    have hqA : q ∣ A.natAbs := Nat.dvd_of_mem_primeFactors hqf
    have hA0 : A.natAbs ≠ 0 := (Nat.mem_primeFactors.1 hqf).2.2
    have hqA' : (q : ℤ) ∣ A := Int.natCast_dvd.2 hqA
    have hbc : (q : ℤ) ∣ b ^ 2 + c ^ 2 := by rw [hk]; exact dvd_mul_of_dvd_left hqA' B
    obtain ⟨h1, h2⟩ := dvd_both q hq hq3 b c hbc
    have hqB : ¬ q ∣ B.natAbs := fun h => hcop q hq hqA' (Int.natCast_dvd.2 h) h1 h2
    have hB0 : B.natAbs ≠ 0 := by
      intro h0; apply hqB; rw [h0]; exact dvd_zero q
    have hM0 : (b.natAbs ^ 2 + c.natAbs ^ 2 : ℕ) ≠ 0 := by
      rw [hM]; exact mul_ne_zero hA0 hB0
    have hev := (Nat.eq_sq_add_sq_iff (n := b.natAbs ^ 2 + c.natAbs ^ 2)).1 ⟨_, _, rfl⟩ q
      (Nat.mem_primeFactors.2 ⟨hq, by rw [hM]; exact dvd_mul_of_dvd_left hqA _, hM0⟩) hq3
    rw [hM, padicValNat.mul hA0 hB0, padicValNat.eq_zero_of_not_dvd hqB, add_zero] at hev
    exact hev
  obtain ⟨x, y, hxy⟩ := hsq
  refine ⟨x, y, ?_⟩
  have : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA
  rw [← this, hxy]; push_cast; ring

lemma part3 (a b c d : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = d ^ 2)
    (hp : OMA.S_mo_65799_c2.Primitive a b c d) (hao : Odd a) (hd : 0 < d) :
    ∃ m n p q : ℤ, OMA.S_mo_65799_c2.param m n p q = (a, b, c, d) := by
  have hpar := part2 a b c d h hp
  have hbc : Even b ∧ Even c := by
    rcases hpar with h1 | h1 | h1
    · exact ⟨h1.2.1, h1.2.2⟩
    · exact absurd h1.1 (Int.not_even_iff_odd.2 hao)
    · exact absurd h1.1 (Int.not_even_iff_odd.2 hao)
  obtain ⟨⟨b', hb'⟩, ⟨c', hc'⟩⟩ := hbc
  have hb2 : b = 2 * b' := by rw [hb']; ring
  have hc2 : c = 2 * c' := by rw [hc']; ring
  have hdodd : d % 2 = 1 := by
    have ha := sq_mod4 a
    have hd4 := sq_mod4 d
    have hb4 : b ^ 2 = 4 * b' ^ 2 := by rw [hb2]; ring
    have hc4 : c ^ 2 = 4 * c' ^ 2 := by rw [hc2]; ring
    rw [hb4, hc4] at h
    have hao' := Int.odd_iff.1 hao
    generalize a ^ 2 = A at h ha
    generalize d ^ 2 = D at h hd4
    generalize b' ^ 2 = X at h
    generalize c' ^ 2 = Y at h
    omega
  have hao' := Int.odd_iff.1 hao
  obtain ⟨A, hA⟩ : ∃ A, d + a = 2 * A := ⟨(d + a) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, d - a = 2 * B := ⟨(d - a) / 2, by omega⟩
  have key : b' ^ 2 + c' ^ 2 = A * B := by
    have ha : a = A - B := by linarith
    have hd' : d = A + B := by linarith
    rw [ha, hd', hb2, hc2] at h
    have h4 : 4 * (b' ^ 2 + c' ^ 2) = 4 * (A * B) := by linear_combination h
    linarith
  have hAB : 0 ≤ A * B := by rw [← key]; positivity
  have hA0 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ A → (q : ℤ) ∣ B → (q : ℤ) ∣ b' → (q : ℤ) ∣ c' →
      False := by
    intro q hq h1 h2 h3 h4
    have hu := hp q (by have : a = A - B := by linarith
                        rw [this]; exact dvd_sub h1 h2)
      (by rw [hb2]; exact dvd_mul_of_dvd_right h3 2)
      (by rw [hc2]; exact dvd_mul_of_dvd_right h4 2)
      (by have : d = A + B := by linarith
          rw [this]; exact dvd_add h1 h2)
    rw [Int.isUnit_iff] at hu
    have := hq.two_le
    omega
  obtain ⟨x, y, hxy⟩ := sumsq A B b' c' hA0 hB0 key hcop
  obtain ⟨u, v, huv⟩ := sumsq B A b' c' hB0 hA0 (by rw [key]; ring)
    (fun q hq h1 h2 h3 h4 => hcop q hq h2 h1 h3 h4)
  refine (part1 a b c d).2 ⟨h, ⟨b', hb2⟩, ⟨c', hc2⟩, hd.le, ⟨x, y, ?_⟩, ⟨u, v, ?_⟩⟩
  · rw [hA, hxy]
  · rw [hB, huv]

end OMA.P65799

theorem OMA.solution : type_of% @OMA.S_mo_65799_c2.main :=
  ⟨OMA.P65799.part1, OMA.P65799.part2, OMA.P65799.part3⟩
