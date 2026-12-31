import OMAStatements.S_mo_172649_c2

namespace OMA.P_mo_172649_c2

universe u

variable {R : Type u} [CommRing R]

/-! ### Working with Cauchy sequences -/

lemma exists_elt (I : Ideal R) (f : ℕ → R) (hf : ∀ n, f (n + 1) - f n ∈ I ^ n) :
    ∃ x : AdicCompletion I R,
      ∀ n, AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) (f n) :=
  ⟨AdicCompletion.mk I R (AdicCompletion.AdicCauchySequence.mk I R f fun n => by
    simpa [SModEq.sub_mem] using neg_mem (hf n)), fun _ => AdicCompletion.evalₐ_mk _ _ _⟩

/-! ### Bezout domains -/

section bez
variable [IsDomain R] [IsBezout R]

lemma ex_gcd (x u : R) : ∃ d x' u', x = d * x' ∧ u = d * u' ∧ IsCoprime x' u' := by
  obtain ⟨x', hx⟩ := IsBezout.gcd_dvd_left x u
  obtain ⟨u', hu⟩ := IsBezout.gcd_dvd_right x u
  by_cases h0 : IsBezout.gcd x u = 0
  · exact ⟨0, 1, 0, by simpa [h0] using hx, by simpa [h0] using hu, isCoprime_one_left⟩
  obtain ⟨p, q, h⟩ := IsBezout.gcd_eq_sum x u
  refine ⟨_, x', u', hx, hu, p, q, mul_left_cancel₀ h0 ?_⟩
  linear_combination h - p * hx - q * hu

lemma mem_mul_ex {J K : Ideal R} {x : R} (hx : x ∈ J * K) : ∃ j ∈ J, ∃ k ∈ K, x = j * k := by
  obtain ⟨T, T', hT, hT', h⟩ := Submodule.mem_span_mul_finite_of_mem_mul hx
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span T.finite_toSet)).principal
  obtain ⟨e, he⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span T'.finite_toSet)).principal
  rw [← Submodule.span_mul_span, hd, he, Submodule.span_mul_span, Set.singleton_mul_singleton,
    Submodule.mem_span_singleton] at h
  obtain ⟨r, rfl⟩ := h
  exact ⟨r * d, J.mul_mem_left r (Submodule.span_le.2 hT (hd ▸ Submodule.mem_span_singleton_self d)),
    e, Submodule.span_le.2 hT' (he ▸ Submodule.mem_span_singleton_self e), (mul_assoc _ _ _).symm⟩

lemma comax {I : Ideal R} {s i : R} (h : IsCoprime s i) (hi : i ∈ I.radical) (L : ℕ) :
    ∃ α, ∃ β ∈ I ^ L, α * s + β = 1 := by
  obtain ⟨k, hk⟩ := hi
  obtain ⟨p, q, hpq⟩ := (h.pow_right (n := k * L))
  exact ⟨p, _, Ideal.mul_mem_left _ q (pow_mul i k L ▸ Ideal.pow_mem_pow hk L), hpq⟩

variable {I : Ideal R} (hP : I.radical.IsPrime)
include hP

lemma LA {s x : R} {n : ℕ} (hs : s ∉ I.radical) (h : s * x ∈ I ^ (n + 1)) : x ∈ I ^ n := by
  rw [pow_succ] at h
  obtain ⟨z, hz, i, hi, hzi⟩ := mem_mul_ex h
  obtain ⟨d, s', i', rfl, rfl, hc⟩ := ex_gcd s i
  have hd : d ∉ I.radical := fun hd => hs (Ideal.mul_mem_right _ _ hd)
  have hi' : i' ∈ I.radical := (hP.mem_or_mem (Ideal.le_radical hi)).resolve_left hd
  obtain ⟨α, β, hβ, hab⟩ := comax hc hi' n
  have e : s' * x = z * i' := mul_left_cancel₀ (a := d) (fun h => hd (h ▸ zero_mem _))
    (by linear_combination hzi)
  convert add_mem (Ideal.mul_mem_left _ (α * i') hz) (Ideal.mul_mem_left _ x hβ) using 1
  linear_combination (-x) * hab + α * e

lemma L3 {d x' u' : R} {n : ℕ} (hc : IsCoprime x' u') (hx : d * x' ∉ I ^ n)
    (hu : d * u' ∈ I ^ (n + 1)) : x' ∉ I.radical ∧ u' ∈ I.radical := by
  have hu' : u' ∈ I.radical := by_contra fun h =>
    hx (Ideal.mul_mem_right _ _ (LA hP h (by rwa [mul_comm])))
  refine ⟨fun h => hP.ne_top ?_, hu'⟩
  obtain ⟨p, q, hpq⟩ := hc
  rw [Ideal.eq_top_iff_one, ← hpq]
  exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hu')

lemma L4 {x y : R} {n m : ℕ} (h : x * y ∈ I ^ (n + 1 + (m + 1))) (hx : x ∉ I ^ n)
    (hy : y ∉ I ^ m) : False := by
  rw [pow_add] at h
  obtain ⟨u, hu, v, hv, huv⟩ := mem_mul_ex h
  obtain ⟨d, x', u', rfl, rfl, hc⟩ := ex_gcd x u
  obtain ⟨e, y', v', rfl, rfl, hc'⟩ := ex_gcd y v
  have h1 := L3 hP hc hx hu
  have h2 := L3 hP hc' hy hv
  have e1 : x' * y' = u' * v' := mul_left_cancel₀ (a := d * e)
    (mul_ne_zero (fun h => hx (by simp [h])) (fun h => hy (by simp [h])))
    (by linear_combination huv)
  exact (hP.mem_or_mem (e1 ▸ Ideal.mul_mem_right _ _ h1.2)).elim h1.1 h2.1

lemma L5 {x u : R} {n j : ℕ} (hx : x ∉ I ^ n) (hu : u ∈ I ^ (n + 1 + (j + 1))) (L : ℕ) :
    ∃ w ∈ I ^ j, u - x * w ∈ I ^ L := by
  rw [pow_add] at hu
  obtain ⟨a, ha, v, hv, rfl⟩ := mem_mul_ex hu
  obtain ⟨d, x', u', rfl, rfl, hc⟩ := ex_gcd x a
  have h1 := L3 hP hc hx ha
  obtain ⟨h, x'', v', rfl, rfl, hc'⟩ := ex_gcd x' v
  have hh : h ∉ I.radical := fun hd => h1.1 (Ideal.mul_mem_right _ _ hd)
  have hv' : v' ∈ I ^ j := LA hP hh hv
  have hv'' : v' ∈ I.radical :=
    (hP.mem_or_mem (Ideal.le_radical (Ideal.pow_le_self (Nat.succ_ne_zero j) hv))).resolve_left hh
  obtain ⟨α, β, hβ, hab⟩ := comax hc' hv'' L
  refine ⟨α * u' * v', Ideal.mul_mem_left _ _ hv', ?_⟩
  convert Ideal.mul_mem_left _ (d * u' * (h * v')) hβ using 1
  linear_combination (-(d * u' * (h * v'))) * hab

/-- Every nonzero element of the completion is associated to the image of an element of `R`. -/
lemma assoc_of (f : AdicCompletion I R) :
    ∃ x : R, ∃ V : AdicCompletion I R, IsUnit V ∧ f = algebraMap R _ x * V ∧
      (f ≠ 0 → ∃ n, x ∉ I ^ n) := by
  by_cases hf0 : f = 0
  · exact ⟨0, 1, isUnit_one, by simp [hf0], fun h => (h hf0).elim⟩
  obtain ⟨F, rfl⟩ := AdicCompletion.mk_surjective I R f
  have hF : ∀ m k, m ≤ k → F k - F m ∈ I ^ m := fun m k h => by
    simpa using neg_mem (SModEq.sub_mem.1 (F.2 h))
  obtain ⟨n, hn⟩ : ∃ n, F n ∉ I ^ n := by
    contrapose! hf0
    exact AdicCompletion.ext_evalₐ fun n => by
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hf0 n
  have hx : F (n + 3) ∉ I ^ n := fun h => hn (by simpa using sub_mem h (hF n (n + 3) (by omega)))
  have : ∀ k, ∃ V, 1 - V ∈ I ∧ F (n + 3 + k) - F (n + 3) * V ∈ I ^ (n + 3 + k) := fun k => by
    obtain ⟨w, hw, h⟩ := L5 (j := 1) hP hx (hF (n + 3) (n + 3 + k) (by omega)) (n + 3 + k)
    exact ⟨1 + w, by simpa using hw, by convert h using 1; ring⟩
  choose V hV1 hVi using this
  have hVc : ∀ k, V (k + 1) - V k ∈ I ^ k := fun k => by
    refine Ideal.pow_le_pow_right (Nat.le_succ k) ?_
    by_contra h
    refine L4 hP (m := k + 1) (Ideal.pow_le_pow_right (show _ ≤ n + 3 + k by omega) ?_) hx h
    convert add_mem (sub_mem (hF (n + 3 + k) (n + 3 + (k + 1)) (by omega))
      (Ideal.pow_le_pow_right (by omega) (hVi (k + 1)))) (hVi k) using 1
    ring
  obtain ⟨v, hv⟩ := exists_elt I V hVc
  choose U hU using fun k => show ∃ U, 1 - V k * U ∈ I ^ k by
    obtain ⟨U, hU⟩ := sub_dvd_pow_sub_pow 1 (1 - V k) k
    rw [one_pow, sub_sub_cancel] at hU
    exact ⟨U, by rw [← hU, sub_sub_cancel]; exact Ideal.pow_mem_pow (hV1 k) k⟩
  have hUc : ∀ k, U (k + 1) - U k ∈ I ^ k := fun k => by
    have h2 := Ideal.pow_le_pow_right (Nat.le_succ k) (hU (k + 1))
    convert sub_mem (sub_mem (Ideal.mul_mem_left _ (U (k+1)) (hU k)) (Ideal.mul_mem_left _ (U k) h2))
      (Ideal.mul_mem_left _ (U k * U (k+1)) (hVc k)) using 1
    ring
  obtain ⟨u, hu⟩ := exists_elt I U hUc
  refine ⟨F (n + 3), v, IsUnit.of_mul_eq_one u (AdicCompletion.ext_evalₐ fun k => ?_),
    AdicCompletion.ext_evalₐ fun k => ?_, fun _ => ⟨n, hx⟩⟩
  · rw [map_mul, hv, hu, map_one, ← map_mul]
    exact (Ideal.Quotient.eq.2 (hU k)).symm
  · rw [map_mul, hv, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, ← map_mul,
      AdicCompletion.evalₐ_mk, Ideal.Quotient.eq]
    convert sub_mem (Ideal.pow_le_pow_right (show k ≤ n + 3 + k by omega) (hVi k))
      (hF k (n + 3 + k) (by omega)) using 1
    ring

lemma isDomain_of : IsDomain (AdicCompletion I R) := by
  have : Nontrivial (R ⧸ I ^ 1) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    hP.ne_top (by rw [pow_one] at h; rw [h, Ideal.radical_top])
  have := (AdicCompletion.evalₐ I 1).toRingHom.domain_nontrivial
  have : NoZeroDivisors (AdicCompletion I R) := by
    refine ⟨fun {f g} hfg => ?_⟩
    obtain ⟨x, V, hV, rfl, hx⟩ := assoc_of hP f
    obtain ⟨y, W, hW, rfl, hy⟩ := assoc_of hP g
    rw [mul_mul_mul_comm, ← map_mul, (hV.mul hW).mul_left_eq_zero] at hfg
    by_contra! h
    obtain ⟨n, hn⟩ := hx h.1
    obtain ⟨m, hm⟩ := hy h.2
    have := congrArg (AdicCompletion.evalₐ I (n + 1 + (m + 1))) hfg
    rw [AlgHom.commutes, map_zero] at this
    exact L4 hP (Ideal.Quotient.eq_zero_iff_mem.1 this) hn hm
  exact NoZeroDivisors.to_isDomain _

lemma isBezout_of : IsBezout (AdicCompletion I R) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro f g
  obtain ⟨x, V, hV, rfl, -⟩ := assoc_of hP f
  obtain ⟨y, W, hW, rfl, -⟩ := assoc_of hP g
  have := (IsBezout.span_pair_isPrincipal x y).map_ringHom (algebraMap R (AdicCompletion I R))
  rw [Ideal.map_span, Set.image_pair] at this
  rwa [Ideal.span_insert, Ideal.span_singleton_mul_right_unit hV,
    Ideal.span_singleton_mul_right_unit hW, ← Ideal.span_insert]

end bez

/-! ### The converse -/

section conv
variable [IsDomain R] [IsBezout R]

lemma LC {I P : Ideal R} (hP : P.IsPrime) {x d y' : R} (haI : x * (d * y') ∈ I)
    (hIP : I ≤ P) (hx : x ∉ P) (hd : d ∉ P) (hy : y' ≠ 0) :
    ∃ g : AdicCompletion I R, g ≠ 0 ∧
      ∀ n, ∃ r K, AdicCompletion.evalₐ I n g = Ideal.Quotient.mk (I ^ n) r ∧
        (x * (d * y')) ^ (n + 1) ∣ r * y' ^ K := by
  set a := x * (d * y') with ha
  have ha0 : a ≠ 0 := mul_ne_zero (fun h => hx (h ▸ zero_mem _))
    (mul_ne_zero (fun h => hd (h ▸ zero_mem _)) hy)
  have hyP : y' ∈ P :=
    (hP.mem_or_mem ((hP.mem_or_mem (hIP haI)).resolve_left hx)).resolve_left hd
  have H : ∀ k : ℕ, ∃ e c w q : R, e = 1 - q * w ∧ a ∣ e * (y' ^ 3 ^ k * y') ∧
      a * w = c * (y' ^ 3 ^ k * y') ∧ e ∉ P := by
    intro k
    obtain ⟨g, c, w, hg, hw, p, q, hpq⟩ := ex_gcd (x * d) (y' ^ 3 ^ k)
    have hwP : w ∈ P :=
      (hP.mem_or_mem (hw ▸ P.pow_mem_of_mem hyP _ (by positivity) : g * w ∈ P)).resolve_left
        fun h => (hP.mem_or_mem (hg ▸ P.mul_mem_right _ h : x * d ∈ P)).elim hx hd
    refine ⟨p * c, c, w, q, by linear_combination hpq, ⟨p * w, ?_⟩, ?_, fun h => hP.ne_top ?_⟩
    · linear_combination p * c * y' * hw - p * w * y' * hg - p * w * ha
    · linear_combination w * ha + w * y' * hg - c * y' * hw
    · rw [Ideal.eq_top_iff_one, ← hpq]
      exact add_mem h (P.mul_mem_left _ hwP)
  choose e c w q he hae haw heP using H
  let f : ℕ → R := fun n => ∏ k ∈ Finset.range n, e k
  have hfs : ∀ n, f (n + 1) = f n * e n := fun n => Finset.prod_range_succ _ _
  have hfa : ∀ n, a ^ n ∣ f n * y' ^ 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ a, hfs]
      refine (mul_dvd_mul ih (hae n)).trans ?_
      rw [mul_mul_mul_comm, ← pow_succ, ← pow_add]
      exact mul_dvd_mul_left _ (pow_dvd_pow _ (by
        rw [pow_succ]; have := Nat.one_le_pow n 3 three_pos; omega))
  have hF : ∀ n, f (n + 1 + 1) - f (n + 1) ∈ I ^ n := fun n => by
    have h1 : a ^ n ∣ f (n + 1) * w (n + 1) := by
      obtain ⟨t, ht⟩ := hfa (n + 1)
      refine ⟨c (n + 1) * y' * t, mul_left_cancel₀ ha0 ?_⟩
      linear_combination f (n + 1) * haw (n + 1) + c (n + 1) * y' * ht
    convert Ideal.mul_mem_left _ (-q (n + 1)) (Ideal.mem_of_dvd _ h1 (Ideal.pow_mem_pow haI n))
      using 1
    rw [hfs (n + 1), he (n + 1)]; ring
  obtain ⟨g, hg⟩ := exists_elt I (fun n => f (n + 1)) hF
  refine ⟨g, fun h => ?_, fun n => ⟨_, _, hg n, hfa (n + 1)⟩⟩
  have := hg 1
  rw [h, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, pow_one] at this
  obtain ⟨k, -, hk⟩ := hP.prod_mem_iff.1 (hIP this)
  exact heP k hk

lemma ex_prime {I : Ideal R} {x : R} (hx : x ∉ I.radical) :
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ x ∉ P := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at hx
  push Not at hx
  obtain ⟨P, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨P, h2, h1, h3⟩

lemma radical_prime (I : Ideal R) (h : IsDomain (AdicCompletion I R)) : I.radical.IsPrime := by
  refine ⟨fun ht => one_ne_zero (α := AdicCompletion I R) (AdicCompletion.ext_evalₐ fun n => ?_),
    fun {x y} ⟨k, hk⟩ => ?_⟩
  · have : Subsingleton (R ⧸ I ^ n) := Ideal.Quotient.subsingleton_iff.2
      (by rw [Ideal.radical_eq_top.1 ht, Ideal.top_pow])
    exact Subsingleton.elim _ _
  · rw [mul_pow] at hk
    by_contra! hcon
    have hx := mt (Ideal.mem_radical_of_pow_mem (m := k)) hcon.1
    have hy := mt (Ideal.mem_radical_of_pow_mem (m := k)) hcon.2
    generalize x ^ k = x at hx hk
    generalize y ^ k = y at hy hk
    obtain ⟨P, hP, hIP, hxP⟩ := ex_prime hx
    obtain ⟨Q, hQ, hIQ, hyQ⟩ := ex_prime hy
    obtain ⟨d, x', y', rfl, rfl, hc⟩ := ex_gcd x y
    obtain ⟨f, hf0, hf⟩ := LC hP hk hIP hxP (fun h => hxP (Ideal.mul_mem_right _ _ h))
      (fun h => hyQ (by simp [h]))
    obtain ⟨g, hg0, hg⟩ := LC hQ (by rwa [mul_comm] : d * y' * (d * x') ∈ I) hIQ hyQ
      (fun h => hyQ (Ideal.mul_mem_right _ _ h)) (fun h => hxP (by simp [h]))
    refine mul_ne_zero hf0 hg0 (AdicCompletion.ext_evalₐ fun n => ?_)
    obtain ⟨r, K, hr, s, hs⟩ := hf n
    obtain ⟨t, L, ht, v, hv⟩ := hg n
    obtain ⟨p, q, hpq⟩ := hc.pow (m := L) (n := K)
    rw [map_mul, hr, ht, ← map_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_of_dvd _ (?_ : (d * x' * (d * y')) ^ (n + 1) ∣ r * t)
      (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow hk _))
    rw [mul_comm (d * y')] at hv
    exact ⟨p * r * v + q * t * s, by linear_combination (-(r * t)) * hpq + p * r * hv + q * t * hs⟩

end conv

lemma six : ¬ (Ideal.span {(6 : ℤ)}).radical.IsPrime := fun h => by
  rcases h.mem_or_mem (Ideal.le_radical (Ideal.mem_span_singleton.2 (by norm_num : (6 : ℤ) ∣ 2 * 3)))
    with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [Ideal.mem_span_singleton] at hk
  · have := Int.prime_three.dvd_of_dvd_pow (dvd_trans (by norm_num) hk); omega
  · have := Int.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) hk); omega

end OMA.P_mo_172649_c2

open OMA.P_mo_172649_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_172649_c2.main := by
  refine ⟨fun h => six (radical_prime _ h), ?_⟩
  intro R _ _ _ I
  exact ⟨fun h => radical_prime I h.1, fun h => ⟨isDomain_of h, isBezout_of h⟩⟩
