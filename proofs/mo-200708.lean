import OMAStatements.S_mo_200708

open OMA.S_mo_200708

namespace OMA.P_mo_200708

open MvPolynomial Finsupp
variable (k : Type) [Field k]

abbrev B := MvPolynomial (Fin 4) k
abbrev A := invRing k
noncomputable abbrev v (i : Fin 4) : B k := X i
noncomputable abbrev inc : A k →+* B k := (invRing k).val.toRingHom

lemma not_dvd_const {f : B k} (hf : constantCoeff f ≠ 0) (i : Fin 4) :
    ¬ v k i ∣ f := by
  rintro ⟨g, rfl⟩
  exact hf (by simp [v])

lemma not_dvd_other (i j : Fin 4) (h : i ≠ j) (n : ℕ) :
    ¬ v k i ∣ v k j ^ n := by
  intro hd
  exact h (X_dvd_X.mp ((X_prime (i := i)).dvd_of_dvd_pow hd))

noncomputable def P : Ideal (A k) := (Ideal.span {v k 0}).comap (inc k)

instance : (P k).IsPrime := by
  haveI : (Ideal.span {v k 0}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero _)).mpr X_prime
  exact Ideal.IsPrime.comap _

lemma memP {f : A k} : f ∈ P k ↔ v k 0 ∣ inc k f := Ideal.mem_span_singleton

noncomputable def a : A k := ⟨v k 0 * v k 2 ^ 2, by
  change IsWeightedHomogeneous wt _ 0
  convert (isWeightedHomogeneous_X k wt (0 : Fin 4)).mul
    ((isWeightedHomogeneous_X k wt (2 : Fin 4)).pow 2) using 1
  decide⟩

noncomputable def b : A k := ⟨v k 1 * v k 2 ^ 2, by
  change IsWeightedHomogeneous wt _ 0
  convert (isWeightedHomogeneous_X k wt (1 : Fin 4)).mul
    ((isWeightedHomogeneous_X k wt (2 : Fin 4)).pow 2) using 1
  decide⟩

noncomputable def c : A k := ⟨v k 0 ^ 3 * v k 3 ^ 2, by
  change IsWeightedHomogeneous wt _ 0
  convert ((isWeightedHomogeneous_X k wt (0 : Fin 4)).pow 3).mul
    ((isWeightedHomogeneous_X k wt (3 : Fin 4)).pow 2) using 1
  decide⟩

lemma amem : a k ∈ P k := (memP k).2 (dvd_mul_right _ _)
lemma cmem : c k ∈ P k := (memP k).2 ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans (dvd_mul_right _ _))
lemma bnot : b k ∉ P k := by
  intro h
  rcases (X_prime (i := (0 : Fin 4))).dvd_or_dvd ((memP k).1 h) with h | h
  · exact not_dvd_other k 0 1 (by decide) 1 (by simpa using h)
  · exact not_dvd_other k 0 2 (by decide) 2 h

lemma shift (f : A k) (n : ℕ) (h : B k) (e : inc k f = v k 0 ^ n * h) :
    ∃ g : A k, inc k g = v k 1 ^ n * h ∧ f * b k ^ n = a k ^ n * g := by
  have hh : IsWeightedHomogeneous wt (v k 1 ^ n * h) 0 := by
    intro d hd
    rw [X_pow_eq_monomial] at e
    have hc : coeff (Finsupp.single (0 : Fin 4) n + (d - Finsupp.single 1 n)) (inc k f)
        = coeff (d - Finsupp.single 1 n) h := by rw [e]; simp
    rw [X_pow_eq_monomial, coeff_monomial_mul'] at hd
    split_ifs at hd with he
    · have hw := f.property (show coeff _ (inc k f) ≠ 0 by rw [hc]; simpa using hd)
      change weight wt _ = 0 at hw
      have he' : Finsupp.single (1 : Fin 4) n + (d - Finsupp.single 1 n) = d :=
        add_tsub_cancel_of_le he
      rw [← he', map_add, weight_single] 
      rw [map_add, weight_single] at hw
      simpa [wt] using hw
    · simp at hd
  refine ⟨⟨_, hh⟩, rfl, ?_⟩
  apply Subtype.ext
  change inc k f * (v k 1 * v k 2 ^ 2)^n =
    (v k 0 * v k 2 ^ 2)^n * (v k 1 ^ n * h)
  rw [e, mul_pow, mul_pow]
  ring

lemma heightP : (P k).height = 1 := by
  have hbot : P k ≠ ⊥ := by
    intro he
    have ha : a k = 0 := by simpa [he] using amem k
    have := congrArg (inc k) ha
    exact (mul_ne_zero (X_ne_zero _) (pow_ne_zero _ (X_ne_zero _))) this
  apply le_antisymm
  · change (P k).height ≤ (1 : ℕ)
    apply Ideal.height_le_iff.mpr
    intro Q hQ hlt
    haveI := hQ
    have hqb : Q = ⊥ := by
      by_contra hne
      obtain ⟨f, hf, hf0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hne : (⊥ : Ideal (A k)) < Q)
      have hf' : inc k f ≠ 0 := by
        intro he
        exact hf0 (by simpa using (show f = 0 from Subtype.ext he))
      obtain ⟨n, h, hn, he⟩ := WfDvdMonoid.max_power_factor hf' (X_prime (i := (0 : Fin 4))).irreducible
      obtain ⟨g, hg, eq⟩ := shift k f n h he
      have hng : g ∉ P k := fun hmem => hn (((X_prime (i := (0 : Fin 4))).dvd_or_dvd
        (hg ▸ (memP k).1 hmem)).resolve_left (not_dvd_other k 0 1 (by decide) n))
      have haq : a k ∈ Q := hQ.mem_of_pow_mem n ((hQ.mem_or_mem (eq ▸ Q.mul_mem_right _ hf)).resolve_right (fun h => hng (hlt.le h)))
      apply hlt.not_ge
      intro x hx
      obtain ⟨h, he⟩ := (memP k).1 hx
      obtain ⟨g, _, eq⟩ := shift k x 1 h (by simpa using he)
      have hh : x * b k ∈ Q := by rw [← pow_one (b k), eq, pow_one]; exact Q.mul_mem_right _ haq
      exact (hQ.mem_or_mem hh).resolve_right (fun h => bnot k (hlt.le h))
    rw [Ideal.height_eq_zero_iff_eq_bot.mpr hqb]
    norm_num
  exact Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hbot)

lemma symbolic_dvd (m : ℕ) {g : A k} (hg : g ∈ symbolicPower (P k) m) :
    v k 0 ^ m ∣ inc k g := by
  obtain ⟨s, hs, hsg⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (P k).primeCompl (Localization.AtPrime (P k)) _ g).mp hg
  have hle : Ideal.map (inc k) (P k) ≤ Ideal.span {v k 0} := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hmem := Ideal.mem_map_of_mem (inc k) hsg
  rw [Ideal.map_pow] at hmem
  have hmem := (pow_le_pow_left' hle m) hmem
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, map_mul] at hmem
  exact (X_prime (i := (0 : Fin 4))).pow_dvd_of_dvd_mul_left m (fun h => hs ((memP k).2 h)) hmem

lemma ordinary_le (m : ℕ) : P k ^ m ≤ symbolicPower (P k) m :=
  fun _ h => Ideal.mem_map_of_mem _ h

lemma no_princ (M : Ideal (A k)) [M.IsPrime] (hM : M = RingHom.ker (evalVertex k))
    (m : ℕ) (hm : 0 < m) :
    ¬ (Ideal.map (algebraMap (A k) (Localization.AtPrime M)) (symbolicPower (P k) m)).IsPrincipal := by
  let S := Localization.AtPrime M
  let F := algebraMap (A k) S
  let I := symbolicPower (P k) m
  intro hp
  letI := hp
  let y := Submodule.IsPrincipal.generator (I.map F)
  obtain ⟨⟨g, s⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl S).mp
    (Submodule.IsPrincipal.generator_mem (I.map F))
  have hspan : I.map F = Ideal.span {F g} := by
    rw [← Submodule.IsPrincipal.span_singleton_generator (I.map F)]
    change Ideal.span {y} = Ideal.span {F g}
    rw [← he, ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr
      (IsLocalization.map_units S s), Ideal.mul_top]
  have divs (x : A k) (hx : x ∈ I) : ∃ t : B k, constantCoeff t ≠ 0 ∧ inc k g ∣ inc k x * t := by
    have h : F x ∈ (Ideal.span {g.val}).map F := by
      rw [Ideal.map_span, Set.image_singleton, ← hspan]
      exact Ideal.mem_map_of_mem F hx
    obtain ⟨t, ht, htx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl S _ x).mp h
    have hct : constantCoeff (inc k t) ≠ 0 := by
      intro hz
      apply ht
      rw [hM]
      exact hz
    exact ⟨inc k t, hct, by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp htx
      exact ⟨inc k u, by simpa [map_mul, mul_comm] using congrArg (inc k) hu⟩⟩
  obtain ⟨t, ht, hd⟩ := divs (a k ^ m) (ordinary_le k m (Ideal.pow_mem_pow (amem k) m))
  obtain ⟨t', ht', hd'⟩ := divs (c k ^ m) (ordinary_le k m (Ideal.pow_mem_pow (cmem k) m))
  change inc k g ∣ (v k 0 * v k 2 ^ 2)^m * t at hd
  change inc k g ∣ (v k 0 ^ 3 * v k 3 ^ 2)^m * t' at hd'
  have hnd : ¬ v k 2 ∣ inc k g := by
    intro h
    have hp : Prime (v k 2) := X_prime
    rcases hp.dvd_or_dvd (h.trans hd') with h | h
    · rcases hp.dvd_or_dvd (hp.dvd_of_dvd_pow h) with h | h
      · exact not_dvd_other k 2 0 (by decide) 3 h
      · exact not_dvd_other k 2 3 (by decide) 2 h
    · exact not_dvd_const k ht' 2 h
  obtain ⟨q, hq⟩ := symbolic_dvd k m g.property
  have hq0 : constantCoeff q = 0 := by
    by_contra hh
    have hw := g.val.property (show coeff (Finsupp.single (0 : Fin 4) m + 0) (inc k g) ≠ 0 by
      rw [hq, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      simpa [constantCoeff_eq] using hh)
    simp [weight_single, wt] at hw
    omega
  rw [mul_pow, ← pow_mul, mul_right_comm] at hd
  obtain ⟨r, hr⟩ := hd
  have hpow : v k 2 ^ (2*m) ∣ r :=
    (X_prime (i := (2 : Fin 4))).pow_dvd_of_dvd_mul_left _ hnd
      (hr ▸ dvd_mul_left _ _)
  obtain ⟨u, hu⟩ := hpow
  have heq : t = q * u := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (0 : Fin 4)))
    apply mul_right_cancel₀ (pow_ne_zero (2*m) (X_ne_zero (2 : Fin 4)))
    rw [hr, hu, hq]
    ring
  exact ht (by simp [heq, hq0])

end OMA.P_mo_200708

open OMA.P_mo_200708

theorem OMA.solution : type_of% @OMA.S_mo_200708.main := by
  intro k _
  exact ⟨P k, inferInstance, heightP k, fun M _ h m hm => no_princ k M h m hm⟩
