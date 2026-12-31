import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1

/-!
# Proof of `InverseGalois.inverse_galois_problem.R1.H2.R1.H2.R1.H1`

We prove that every finite abelian subgroup `H ≤ S_n` (with `4 ≤ n`, `4 ≤ |H|`) is realized over
`ℚ` by a monic irreducible integer polynomial. Using `exists_monic_int_realization` from the
reduction, it suffices to show `InverseGalois.IsRealizable ℚ H`:
1. Elementary Schur theorem via cyclotomic polynomials `Φ_m`: for every `m ≥ 1` and `B : ℕ`,
   there exists a prime `p > B` with `m ∣ p - 1`.
2. Every finite abelian group `G` is a quotient of `(ZMod N)ˣ` for a squarefree product `N` of
   distinct primes `p_i ≡ 1 (mod |G|)`, proved directly via binary Chinese Remainder Theorem.
3. Composing with the cyclotomic Galois isomorphism `Gal(CyclotomicField N ℚ / ℚ) ≃* (ZMod N)ˣ`
   and taking the fixed field of the kernel yields a finite Galois extension `E / ℚ` with
   `G ≃* (E ≃ₐ[ℚ] E)`.
-/

-- Credit: @ordinarybob

namespace P_IGP_Abelian

open Polynomial Finset IntermediateField

/- Part 1: Infinitely many primes `p ≡ 1 (mod m)` via `Polynomial.cyclotomic` -/

/-- For every `m ≥ 1` and `B : ℕ`, there exists a prime `p > B` such that `m ∣ p - 1`. -/
lemma exists_prime_gt_and_dvd_pred {m : ℕ} (hm : 0 < m) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ m ∣ p - 1 := by
  let M : ℕ := max (max B m) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hBM : B ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmM : m ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  let a : ℕ := 3 * m * M.factorial
  have ha3 : 3 ≤ a := by
    have hfac : 1 ≤ M.factorial := Nat.factorial_pos M
    have : 3 * 1 * 1 ≤ 3 * m * M.factorial := by nlinarith
    exact this
  let N : ℤ := (Polynomial.cyclotomic m ℤ).eval (a : ℤ)
  -- Show `2 ≤ N.natAbs` by factoring `cyclotomic m ℂ` over primitive roots of unity.
  have hN_ge : 2 ≤ N.natAbs := by
    have hmap : ((N : ℤ) : ℂ) = (Polynomial.cyclotomic m ℂ).eval (a : ℂ) := by
      dsimp only [N]
      have hc : (Polynomial.cyclotomic m ℤ).map (Int.castRingHom ℂ) = Polynomial.cyclotomic m ℂ :=
        Polynomial.map_cyclotomic_int m ℂ
      rw [← hc, Polynomial.eval_map]
      have h1 := Polynomial.hom_eval₂ (Polynomial.cyclotomic m ℤ) (RingHom.id ℤ)
        (Int.castRingHom ℂ) (a : ℤ)
      simp only [Polynomial.eval₂_id, RingHom.comp_id, map_natCast, eq_intCast] at h1
      exact h1
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
      (Complex.isPrimitiveRoot_exp m hm.ne')] at hmap
    rw [Polynomial.eval_prod] at hmap
    have hnorm : (N.natAbs : ℝ) = ∏ ζ ∈ primitiveRoots m ℂ, ‖(a : ℂ) - ζ‖ := by
      have h1 : (N.natAbs : ℝ) = ‖((N : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h1, hmap, norm_prod]
      refine prod_congr rfl fun ζ _ => ?_
      simp
    have hterm : ∀ ζ ∈ primitiveRoots m ℂ, (2 : ℝ) ≤ ‖(a : ℂ) - ζ‖ := by
      intro ζ hζ
      have hprim : IsPrimitiveRoot ζ m := (mem_primitiveRoots hm).mp hζ
      have hζ_norm : ‖ζ‖ = 1 := by
        have hpow : ‖ζ‖ ^ m = 1 := by
          rw [← norm_pow, hprim.pow_eq_one, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hm.ne').mp hpow
      have hsub := norm_sub_norm_le (a : ℂ) ζ
      have ha_norm : ‖(a : ℂ)‖ = (a : ℝ) := by simp
      have ha_real : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      linarith
    have hne : (primitiveRoots m ℂ).Nonempty :=
      ⟨Complex.exp (2 * Real.pi * Complex.I / m),
        (mem_primitiveRoots hm).mpr (Complex.isPrimitiveRoot_exp m hm.ne')⟩
    have hprod_ge : (2 : ℝ) ≤ ∏ ζ ∈ primitiveRoots m ℂ, ‖(a : ℂ) - ζ‖ := by
      obtain ⟨ζ₀, hζ₀⟩ := hne
      have h1 : (2 : ℝ) ≤ ∏ _ζ ∈ primitiveRoots m ℂ, (2 : ℝ) := by
        rw [prod_const]
        have hcard : 1 ≤ (primitiveRoots m ℂ).card := Finset.one_le_card.mpr ⟨ζ₀, hζ₀⟩
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (primitiveRoots m ℂ).card := pow_le_pow_right₀ (by norm_num) hcard
      exact h1.trans (prod_le_prod (fun _ _ => by norm_num) hterm)
    have hreal : (2 : ℝ) ≤ (N.natAbs : ℝ) := by linarith
    exact_mod_cast hreal
  -- Pick a prime divisor `p` of `N.natAbs`.
  obtain ⟨p, hp_prime, hp_dvd_nat⟩ := Nat.exists_prime_and_dvd (by omega : N.natAbs ≠ 1)
  have hp_dvd_N : (p : ℤ) ∣ N := Int.natCast_dvd.mpr hp_dvd_nat
  -- Show `M < p`: otherwise `p ∣ M! ∣ a`, forcing `p ∣ Φ_m(0) = ±1`.
  have hMp : M < p := by
    by_contra hle
    push Not at hle
    have hp_dvd_fac : p ∣ M.factorial := Nat.dvd_factorial hp_prime.pos hle
    have hp_dvd_a : (p : ℤ) ∣ (a : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right hp_dvd_fac (3 * m)
    have hcong : ((p : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval (a : ℤ) -
        (Polynomial.cyclotomic m ℤ).eval 0) := by
      have hsub := Polynomial.sub_dvd_eval_sub (a : ℤ) (0 : ℤ) (Polynomial.cyclotomic m ℤ)
      rw [sub_zero] at hsub
      exact hp_dvd_a.trans hsub
    have hp_dvd_0 : (p : ℤ) ∣ (Polynomial.cyclotomic m ℤ).eval 0 := by
      have hdiff := dvd_sub hp_dvd_N hcong
      simpa [N] using hdiff
    have h0_unit : IsUnit ((Polynomial.cyclotomic m ℤ).eval 0) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
      · simp [Polynomial.cyclotomic_one]
      · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero ℤ hm2]
        exact isUnit_one
    have hp_unit : IsUnit (p : ℤ) := isUnit_of_dvd_unit hp_dvd_0 h0_unit
    have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hp_unit
    exact hp_prime.ne_one hp1
  have hBp : B < p := lt_of_le_of_lt hBM hMp
  have hmp : m < p := lt_of_le_of_lt hmM hMp
  -- Work in `ZMod p`: `a` is a primitive `m`-th root of unity, so `m ∣ p - 1`.
  have : Fact p.Prime := ⟨hp_prime⟩
  have hne0_m : (m : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    exact absurd (Nat.le_of_dvd hm hdvd) (not_le.mpr hmp)
  have : NeZero (m : ZMod p) := ⟨hne0_m⟩
  have hroot : (Polynomial.cyclotomic m (ZMod p)).IsRoot (a : ZMod p) := by
    rw [Polynomial.IsRoot.def]
    have hmap : (Polynomial.cyclotomic m ℤ).map (Int.castRingHom (ZMod p)) =
        Polynomial.cyclotomic m (ZMod p) := Polynomial.map_cyclotomic_int m (ZMod p)
    rw [← hmap, Polynomial.eval_map]
    have hev : Polynomial.eval₂ (Int.castRingHom (ZMod p)) (a : ZMod p)
        (Polynomial.cyclotomic m ℤ) = ((N : ℤ) : ZMod p) := by
      dsimp only [N]
      have h1 := Polynomial.hom_eval₂ (Polynomial.cyclotomic m ℤ) (RingHom.id ℤ)
        (Int.castRingHom (ZMod p)) (a : ℤ)
      simp only [Polynomial.eval₂_id, RingHom.comp_id, map_natCast, eq_intCast] at h1
      exact h1.symm
    rw [hev]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hp_dvd_N
  have hprim : IsPrimitiveRoot (a : ZMod p) m :=
    (Polynomial.isRoot_cyclotomic_iff (n := m) (R := ZMod p)).mp hroot
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have h1 := hprim.pow_eq_one
    rw [h0, zero_pow hm.ne'] at h1
    exact zero_ne_one h1
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne0
  have hu_prim : IsPrimitiveRoot u m := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨Units.ext (by simpa [u] using hprim.pow_eq_one), fun l hl => ?_⟩
    exact hprim.dvd_of_pow_eq_one l (by simpa [u] using congrArg Units.val hl)
  have hord : orderOf u = m := hu_prim.eq_orderOf.symm
  have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime] at hdvd_card
  exact ⟨p, hp_prime, hBp, hdvd_card⟩

/-- Given `k : ℕ` and `d ≥ 1`, there exist `k` strictly increasing primes `p_i` with `d ∣ p_i - 1`. -/
lemma exists_strictMono_primes_dvd_pred {d : ℕ} (hd : 0 < d) :
    ∀ k : ℕ, ∃ p : Fin k → ℕ, StrictMono p ∧ (∀ i, (p i).Prime) ∧ (∀ i, d ∣ p i - 1) := by
  intro k
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ k ih =>
    obtain ⟨p, hmono, hprime, hdvd⟩ := ih
    let B : ℕ := if hk : 0 < k then p ⟨k - 1, by omega⟩ else 0
    obtain ⟨q, hq_prime, hBq, hq_dvd⟩ := exists_prime_gt_and_dvd_pred hd B
    let p' : Fin (k + 1) → ℕ := Fin.snoc p q
    have hlt_q : ∀ i : Fin k, p i < q := by
      intro i
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
      have hle : p i ≤ B := by
        simp only [B, dif_pos hk]
        exact hmono.monotone (by show i.1 ≤ k - 1; omega)
      exact lt_of_le_of_lt hle hBq
    refine ⟨p', ?_, ?_, ?_⟩
    · intro a
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · intro b hab; exact absurd hab (not_lt_of_ge (Fin.le_last b))
      · intro b
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; simp only [p', Fin.snoc_castSucc, Fin.snoc_last]; exact hlt_q a'
        · intro hab; simp only [p', Fin.snoc_castSucc]; exact hmono (Fin.castSucc_lt_castSucc_iff.mp hab)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [p'] using hq_prime
      · simpa [p'] using hprime i'
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [p'] using hq_dvd
      · simpa [p'] using hdvd i'

/- Part 2: Every finite abelian group is a quotient of `(ZMod N)ˣ` -/

/-- For a prime `p` with `d ∣ p - 1` and an element `x` of a group `G` with `x ^ d = 1`,
there is a group homomorphism `(ZMod p)ˣ →* G` whose image contains `x`. -/
lemma exists_hom_zmod_units_hitting {G : Type*} [Group G] {p d : ℕ}
    (hp : p.Prime) (hdvd : d ∣ p - 1) (x : G) (hx : x ^ d = 1) :
    ∃ (ψ : (ZMod p)ˣ →* G) (γ : (ZMod p)ˣ), ψ γ = x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let f : Multiplicative ℤ →* (ZMod p)ˣ := zpowersHom (ZMod p)ˣ γ
  let g : Multiplicative ℤ →* G := zpowersHom G x
  have hf_surj : Function.Surjective f := by
    intro u
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hγ u)
    exact ⟨Multiplicative.ofAdd n, by simp [f]⟩
  have hord_γ : orderOf γ = p - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hγ
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    exact h1
  have hker : ∀ z ∈ f.ker, g z = 1 := by
    intro z hz
    rw [MonoidHom.mem_ker] at hz
    have h1 : γ ^ (Multiplicative.toAdd z) = 1 := by simpa [f] using hz
    have h2 : (orderOf γ : ℤ) ∣ Multiplicative.toAdd z := orderOf_dvd_iff_zpow_eq_one.mpr h1
    have h3 : (orderOf x : ℤ) ∣ (d : ℤ) := by exact_mod_cast orderOf_dvd_of_pow_eq_one hx
    have h4 : (d : ℤ) ∣ (orderOf γ : ℤ) := by rw [hord_γ]; exact_mod_cast hdvd
    have h5 : (orderOf x : ℤ) ∣ Multiplicative.toAdd z := (h3.trans h4).trans h2
    have h6 : x ^ (Multiplicative.toAdd z) = 1 := orderOf_dvd_iff_zpow_eq_one.mp h5
    simpa [g] using h6
  let qhom : Multiplicative ℤ ⧸ f.ker →* G := QuotientGroup.lift f.ker g hker
  let e : Multiplicative ℤ ⧸ f.ker ≃* (ZMod p)ˣ :=
    QuotientGroup.quotientKerEquivOfSurjective f hf_surj
  let ψ : (ZMod p)ˣ →* G := qhom.comp e.symm.toMonoidHom
  refine ⟨ψ, γ, ?_⟩
  have he1 : e (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))) = γ := by
    change f (Multiplicative.ofAdd (1 : ℤ)) = γ
    simp [f]
  have hsymm : e.symm γ = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) :=
    e.injective (by simp [he1])
  change qhom (e.symm γ) = x
  rw [hsymm]
  change g (Multiplicative.ofAdd (1 : ℤ)) = x
  simp [g]

/-- Every finite commutative group is a quotient of `(ZMod N)ˣ` for some `N > 0`. -/
lemma exists_surj_from_zmod_units (G : Type) [CommGroup G] [Fintype G] :
    ∃ (N : ℕ) (_ : 0 < N) (φ : (ZMod N)ˣ →* G), Function.Surjective φ := by
  let k : ℕ := Fintype.card G
  have hk_pos : 0 < k := Fintype.card_pos
  obtain ⟨p, hmono, hprime, hdvd⟩ := exists_strictMono_primes_dvd_pred hk_pos k
  let eG : Fin k ≃ G := (Fintype.equivFin G).symm
  have hpow : ∀ i : Fin k, (eG i) ^ k = 1 := fun i => pow_card_eq_one
  have hex : ∀ i : Fin k, ∃ (ψ : (ZMod (p i))ˣ →* G) (γ : (ZMod (p i))ˣ), ψ γ = eG i :=
    fun i => exists_hom_zmod_units_hitting (hprime i) (hdvd i) (eG i) (hpow i)
  choose ψ γ hψγ using hex
  let N : ℕ := ∏ i : Fin k, p i
  have hN_pos : 0 < N := prod_pos fun i _ => (hprime i).pos
  have hp_dvd_N : ∀ i : Fin k, p i ∣ N := fun i => dvd_prod_of_mem p (mem_univ i)
  let π : ∀ i : Fin k, (ZMod N)ˣ →* (ZMod (p i))ˣ :=
    fun i => Units.map (ZMod.castHom (hp_dvd_N i) (ZMod (p i))).toMonoidHom
  let φ : (ZMod N)ˣ →* G :=
    { toFun := fun u => ∏ i : Fin k, ψ i (π i u)
      map_one' := by simp
      map_mul' := fun a b => by simp [Finset.prod_mul_distrib] }
  refine ⟨N, hN_pos, φ, ?_⟩
  intro x
  let i₀ : Fin k := eG.symm x
  let M : ℕ := ∏ i ∈ univ.erase i₀, p i
  have hN_eq : p i₀ * M = N := Finset.mul_prod_erase univ p (mem_univ i₀)
  have hcop : Nat.Coprime (p i₀) M := by
    refine Nat.Coprime.prod_right fun i hi => ?_
    have hne : i ≠ i₀ := (mem_erase.mp hi).1
    have hpne : p i₀ ≠ p i := fun h => hne (hmono.injective h.symm)
    exact (Nat.coprime_primes (hprime i₀) (hprime i)).mpr hpne
  -- Build `u : (ZMod N)ˣ` congruent to `γ i₀` mod `p i₀` and `1` mod `M` via binary CRT.
  let crt : ZMod (p i₀ * M) ≃+* ZMod (p i₀) × ZMod M := ZMod.chineseRemainder hcop
  let castN : ZMod (p i₀ * M) ≃+* ZMod N := ZMod.ringEquivCongr hN_eq
  let e : ZMod N ≃+* ZMod (p i₀) × ZMod M := castN.symm.trans crt
  let uVal : ZMod N := e.symm ((γ i₀ : ZMod (p i₀)), (1 : ZMod M))
  let uInv : ZMod N := e.symm (((γ i₀)⁻¹ : ZMod (p i₀)), (1 : ZMod M))
  have hu_mul : uVal * uInv = 1 := by
    apply e.injective
    simp [uVal, uInv, Prod.ext_iff]
  have hu_mul' : uInv * uVal = 1 := by rw [mul_comm]; exact hu_mul
  let u : (ZMod N)ˣ := ⟨uVal, uInv, hu_mul, hu_mul'⟩
  -- Verify `π i₀ u = γ i₀` and `π i u = 1` for `i ≠ i₀`.
  have hcast_eq : ∀ (m : ℕ) (hm : m ∣ N) (a : ZMod N),
      ZMod.castHom hm (ZMod m) a =
        ZMod.castHom (hN_eq ▸ hm : m ∣ p i₀ * M) (ZMod m) (castN.symm a) := by
    intro m hm a
    have hcomp : (ZMod.castHom (hN_eq ▸ hm : m ∣ p i₀ * M) (ZMod m)).comp castN.symm.toRingHom =
        ZMod.castHom hm (ZMod m) := Subsingleton.elim _ _
    exact (RingHom.congr_fun hcomp a).symm
  have hπ0 : π i₀ u = γ i₀ := by
    apply Units.ext
    change ZMod.castHom (hp_dvd_N i₀) (ZMod (p i₀)) uVal = (γ i₀ : ZMod (p i₀))
    rw [hcast_eq]
    have h1 : ZMod.castHom (hN_eq ▸ hp_dvd_N i₀) (ZMod (p i₀)) (castN.symm uVal) =
        (crt (castN.symm uVal)).1 := by
      have hcomp : (RingHom.fst (ZMod (p i₀)) (ZMod M)).comp crt.toRingHom =
          ZMod.castHom (hN_eq ▸ hp_dvd_N i₀) (ZMod (p i₀)) := Subsingleton.elim _ _
      exact (RingHom.congr_fun hcomp (castN.symm uVal)).symm
    rw [h1]
    have h2 : crt (castN.symm uVal) = ((γ i₀ : ZMod (p i₀)), (1 : ZMod M)) := by
      change e uVal = _
      simp [uVal]
    rw [h2]
  have hπ_ne : ∀ i : Fin k, i ≠ i₀ → π i u = 1 := by
    intro i hi
    apply Units.ext
    change ZMod.castHom (hp_dvd_N i) (ZMod (p i)) uVal = 1
    rw [hcast_eq]
    have hiM : p i ∣ M := dvd_prod_of_mem p (mem_erase.mpr ⟨hi, mem_univ i⟩)
    have h1 : ZMod.castHom (hN_eq ▸ hp_dvd_N i) (ZMod (p i)) (castN.symm uVal) =
        ZMod.castHom hiM (ZMod (p i)) (crt (castN.symm uVal)).2 := by
      have hcomp : ((ZMod.castHom hiM (ZMod (p i))).comp
          (RingHom.snd (ZMod (p i₀)) (ZMod M))).comp crt.toRingHom =
          ZMod.castHom (hN_eq ▸ hp_dvd_N i) (ZMod (p i)) := Subsingleton.elim _ _
      exact (RingHom.congr_fun hcomp (castN.symm uVal)).symm
    rw [h1]
    have h2 : crt (castN.symm uVal) = ((γ i₀ : ZMod (p i₀)), (1 : ZMod M)) := by
      change e uVal = _
      simp [uVal]
    rw [h2, map_one]
  refine ⟨u, ?_⟩
  change ∏ i : Fin k, ψ i (π i u) = x
  rw [Finset.prod_eq_single i₀]
  · rw [hπ0, hψγ i₀]
    simp [i₀]
  · intro i _ hi
    rw [hπ_ne i hi, map_one]
  · intro h; exact absurd (mem_univ i₀) h

/- Part 3: Cyclotomic Galois realization of every finite abelian group over `ℚ` -/

/-- Every finite abelian group is Galois-realizable over `ℚ`. -/
lemma abelian_isRealizable (G : Type) [Group G] [Fintype G]
    (hcomm : ∀ x y : G, x * y = y * x) :
    InverseGalois.IsRealizable ℚ G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  obtain ⟨N, hN_pos, φ, hφ_surj⟩ := exists_surj_from_zmod_units G
  have : NeZero N := ⟨hN_pos.ne'⟩
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {N} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  let eAut : (K ≃ₐ[ℚ] K) ≃* (ZMod N)ˣ :=
    IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat hN_pos)
  let Φ : (K ≃ₐ[ℚ] K) →* G := φ.comp eAut.toMonoidHom
  have hΦ_surj : Function.Surjective Φ := hφ_surj.comp eAut.surjective
  let S : Subgroup (K ≃ₐ[ℚ] K) := Φ.ker
  have : S.Normal := MonoidHom.normal_ker Φ
  let E : IntermediateField ℚ K := IntermediateField.fixedField S
  have : IsGalois ℚ E := IsGalois.of_fixedField_normal_subgroup S
  let e1 : (K ≃ₐ[ℚ] K) ⧸ S ≃* G := QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj
  let e2 : (K ≃ₐ[ℚ] K) ⧸ S ≃* (E ≃ₐ[ℚ] E) :=
    IsGalois.normalAutEquivQuotient S
  let eGal : G ≃* (E ≃ₐ[ℚ] E) := e1.symm.trans e2
  exact ⟨⟨{ L := ↥E
            to_field := inferInstance
            to_algebra := inferInstance
            to_isGalois := inferInstance
            iso := eGal }⟩⟩

end P_IGP_Abelian

open P_IGP_Abelian in
theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1.H1 := by
  intro n H _ _ hcomm
  let : Fintype H := Fintype.ofFinite H
  exact OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1.exists_monic_int_realization H
    (abelian_isRealizable H hcomm)
