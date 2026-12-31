import OMAStatements.S_mo_479462
open scoped NumberField
open NumberField

namespace OMA.Mo479462
open Module Polynomial
open scoped nonZeroDivisors

private noncomputable def intBasis (K : Type*) [Field K] [NumberField K]
    (hd : finrank ℚ K = 2) : Basis (Fin 2) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank, hd]
    simp))

private theorem noReal {K : Type*} [Field K] {p : ℕ} (hp : 0 < p)
    {x : K} (hx : x ^ 2 = -(p : K)) (f : K →+* ℝ) : False := by
  have he := congrArg f hx
  simp only [map_pow, map_neg, map_natCast] at he
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  nlinarith [sq_nonneg (f x)]

private theorem discrBound {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : 0 < p) (hm : p % 4 = 3) (hd : finrank ℚ K = 2)
    {x : K} (hx : x ^ 2 = -(p : K)) : |(discr K : ℝ)| ≤ p := by
  let n : ℕ := p / 4 + 1
  have hn : 4 * n = p + 1 := by dsimp [n]; omega
  have hnK : 4 * (n : K) = (p : K) + 1 := by exact_mod_cast hn
  let y : K := (1 + x) / 2
  have hy : y ^ 2 = y - (n : K) := by
    calc
      y ^ 2 = (1 + 2 * x + x ^ 2) / 4 := by dsimp [y]; ring
      _ = y - (n : K) := by rw [hx]; dsimp [y]; linear_combination hnK / 4
  have hyInt : IsIntegral ℤ y := by
    refine ⟨X ^ 2 + (-X + C (n : ℤ)), monic_X_pow_add ?_, ?_⟩
    · have hdeg : degree (-X + C (n : ℤ)) ≤ ((1 : ℕ) : WithBot ℕ) :=
        degree_add_le_of_degree_le (by rw [degree_neg, degree_X]; decide) (degree_C_le.trans (by decide))
      exact hdeg.trans_lt (by decide)
    · simp [hy, sub_eq_add_neg, add_assoc]
  let z : 𝓞 K := ⟨y, hyInt⟩
  have hz : algebraMap (𝓞 K) K z = y := rfl
  have hli : LinearIndependent ℚ (![1, y] : Fin 2 → K) := by
    rw [LinearIndependent.pair_iff' (one_ne_zero : (1 : K) ≠ 0)]
    intro a ha
    have ha' : algebraMap ℚ K a = y := by simpa [Algebra.smul_def] using ha
    have he : x = algebraMap ℚ K (2 * a - 1) := by
      rw [map_sub, map_mul, map_one, ha']
      norm_num
      dsimp [y]
      ring
    have hq : (2 * a - 1) ^ 2 = -(p : ℚ) := by
      apply (algebraMap ℚ K).injective
      simpa only [map_pow, map_neg, map_natCast, ← he] using hx
    have hpr : (0 : ℚ) < p := by exact_mod_cast hp
    nlinarith [sq_nonneg (2 * a - 1)]
  let c : Basis (Fin 2) ℚ K := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hd])
  have hc : (c : Fin 2 → K) = ![1, y] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  have hc0 : c 0 = 1 := by rw [show c 0 = (![1, y] : Fin 2 → K) 0 from congrFun hc 0]; rfl
  have hc1 : c 1 = y := by rw [show c 1 = (![1, y] : Fin 2 → K) 1 from congrFun hc 1]; rfl
  have ht1 : Algebra.trace ℚ K 1 = 2 := by
    simpa [hd] using (Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ))
  have hty : Algebra.trace ℚ K y = 1 := by
    rw [Algebra.trace_eq_matrix_trace c, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change c.repr (y * c 0) 0 + c.repr (y * c 1) 1 = 1
    have h0 : y * c 0 = c 1 := by rw [hc0, hc1, mul_one]
    have h1 : y * c 1 = c 1 - (n : ℚ) • c 0 := by
      rw [hc1, hc0, ← pow_two, hy]
      simp [Algebra.smul_def]
    rw [h0, h1]
    simp [Basis.repr_self, map_sub, map_smul]
  have htn : Algebra.trace ℚ K (n : K) = 2 * (n : ℚ) := by
    simpa [hd, two_smul, two_mul] using
      (Algebra.trace_algebraMap (R := ℚ) (S := K) (n : ℚ))
  have hloc (a : 𝓞 K) : (Algebra.trace ℤ (𝓞 K) a : ℚ) =
      Algebra.trace ℚ K (algebraMap (𝓞 K) K a) :=
    (Algebra.trace_localization ℤ (Rₘ := ℚ) (Sₘ := K) ℤ⁰ a).symm
  have htz0 : Algebra.trace ℤ (𝓞 K) 1 = 2 := by
    apply (Int.cast_injective (α := ℚ))
    rw [hloc]
    simpa using ht1
  have htz1 : Algebra.trace ℤ (𝓞 K) z = 1 := by
    apply (Int.cast_injective (α := ℚ))
    rw [hloc, hz]
    simpa using hty
  have htz2 : Algebra.trace ℤ (𝓞 K) (z * z) = 1 - 2 * (n : ℤ) := by
    apply (Int.cast_injective (α := ℚ))
    rw [hloc, map_mul, hz, ← pow_two, hy, map_sub, hty, htn]
    norm_num
  -- The pair (1, z) has discriminant -p, and its change of basis is integral.
  have hv : Algebra.discr ℤ (![1, z] : Fin 2 → 𝓞 K) = -(p : ℤ) := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one, htz0, htz1, htz2]
    have hh : (4 : ℤ) * n = (p : ℤ) + 1 := by exact_mod_cast hn
    linarith
  let b := intBasis K hd
  let P := b.toMatrix (![1, z] : Fin 2 → 𝓞 K)
  have heq : Matrix.vecMul (b : Fin 2 → 𝓞 K) (P.map (algebraMap ℤ (𝓞 K))) =
      (![1, z] : Fin 2 → 𝓞 K) := by
    funext j
    rw [Matrix.vecMul, dotProduct]
    convert b.sum_repr ((![1, z] : Fin 2 → 𝓞 K) j) using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [P, Basis.toMatrix_apply, Algebra.smul_def, mul_comm]
  have hprod := Algebra.discr_of_matrix_vecMul (b : Fin 2 → 𝓞 K) P
  rw [heq, hv, discr_eq_discr K b] at hprod
  have hdet : P.det ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hprod
    omega
  have hprodR : -(p : ℝ) = (P.det : ℝ) ^ 2 * (discr K : ℝ) := by exact_mod_cast hprod
  have hmR := congrArg abs hprodR
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg p), abs_mul, abs_of_nonneg (sq_nonneg _)] at hmR
  have hg : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    have hgz : (1 : ℤ) ≤ P.det ^ 2 := by
      have hh := sq_pos_of_ne_zero hdet
      omega
    exact_mod_cast hgz
  nlinarith [abs_nonneg (discr K : ℝ),
    mul_nonneg (sub_nonneg.mpr hg) (abs_nonneg (discr K : ℝ))]

private theorem cyclicNat (S : AddSubgroup ℤ) :
    ∃ a : ℕ, ∀ t : ℤ, t ∈ S ↔ (a : ℤ) ∣ t := by
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic S
  refine ⟨g.natAbs, fun t => ?_⟩
  rw [hg, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff, Int.natAbs_dvd]

private theorem latticeDescription (L : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (hm : 0 < m) (hm₁ : ((m : ℤ), 0) ∈ L) (hm₂ : (0, (m : ℤ)) ∈ L) :
    ∃ a d : ℕ, ∃ r : ℤ, 0 < a ∧ 0 < d ∧ 0 ≤ r ∧ r < (d : ℤ) ∧
      ∀ u : ℤ × ℤ, u ∈ L ↔ ∃ k l : ℤ, u = (k * (a : ℤ), k * r + l * (d : ℤ)) := by
  let f := AddMonoidHom.fst ℤ ℤ
  let g := AddMonoidHom.inr ℤ ℤ
  obtain ⟨a, ha⟩ := cyclicNat (L.map f)
  obtain ⟨d, hd⟩ := cyclicNat (L.comap g)
  have hma : (a : ℤ) ∣ (m : ℤ) := (ha m).mp (AddSubgroup.mem_map.mpr ⟨_, hm₁, rfl⟩)
  have hmd : (d : ℤ) ∣ (m : ℤ) := (hd m).mp hm₂
  have ha0 : 0 < a := by
    by_contra! h
    have hh : a = 0 := by omega
    simp [hh] at hma
    omega
  have hd0 : 0 < d := by
    by_contra! h
    have hh : d = 0 := by omega
    simp [hh] at hmd
    omega
  obtain ⟨⟨a', r'⟩, huv, hfirst⟩ := AddSubgroup.mem_map.mp ((ha a).mpr (dvd_refl _))
  change a' = (a : ℤ) at hfirst
  subst a'
  let r := r' % (d : ℤ)
  have hdmem : (0, (d : ℤ)) ∈ L := (hd d).mpr (dvd_refl _)
  have hrmem : ((a : ℤ), r) ∈ L := by
    have hh := L.sub_mem huv (L.zsmul_mem hdmem (r' / (d : ℤ)))
    convert hh using 1
    apply Prod.ext
    · simp
    · change r = r' - r' / (d : ℤ) * (d : ℤ)
      dsimp [r]
      rw [mul_comm (r' / (d : ℤ)) (d : ℤ)]
      have := Int.emod_add_mul_ediv r' (d : ℤ)
      omega
  refine ⟨a, d, r, ha0, hd0, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
  intro u
  constructor
  · intro hu
    obtain ⟨k, hk⟩ := (ha u.1).mp (AddSubgroup.mem_map.mpr ⟨u, hu, rfl⟩)
    have hsub := L.sub_mem hu (L.zsmul_mem hrmem k)
    have hzero : (0, u.2 - k * r) ∈ L := by
      convert hsub using 1
      apply Prod.ext
      · change 0 = u.1 - k * (a : ℤ)
        rw [hk, mul_comm, sub_self]
      · rfl
    obtain ⟨l, hl⟩ := (hd _).mp hzero
    exact ⟨k, l, Prod.ext (hk.trans (mul_comm ..)) (by linarith [mul_comm (d : ℤ) l])⟩
  · rintro ⟨k, l, rfl⟩
    convert L.add_mem (L.zsmul_mem hrmem k) (L.zsmul_mem hdmem l) using 1
    apply Prod.ext
    · simp
    · rfl

private theorem eqOfDvdSub {a : ℕ} {u v : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hua : u < (a : ℤ)) (hva : v < (a : ℤ))
    (hdiv : (a : ℤ) ∣ u - v) : u = v := by
  have hlt : (u - v).natAbs < (a : ℤ).natAbs := by omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hlt)

private theorem latticeIndexGe (L : AddSubgroup (ℤ × ℤ)) {a d : ℕ} {r : ℤ}
    (ha : 0 < a) (hindex : L.index ≠ 0)
    (hmem : ∀ u : ℤ × ℤ, u ∈ L ↔ ∃ k l : ℤ, u = (k * (a : ℤ), k * r + l * (d : ℤ))) :
    a * d ≤ L.index := by
  rw [AddSubgroup.index_eq_card] at hindex ⊢
  let : Finite ((ℤ × ℤ) ⧸ L) := Nat.finite_of_card_ne_zero hindex
  let f : Fin a × Fin d → (ℤ × ℤ) ⧸ L := fun uv =>
    QuotientAddGroup.mk ((uv.1.val : ℤ), (uv.2.val : ℤ))
  have hf : Function.Injective f := by
    intro u v huv
    have hsub := QuotientAddGroup.eq_iff_sub_mem.mp huv
    obtain ⟨k, l, h⟩ := (hmem _).mp hsub
    have h₁ : (u.1.val : ℤ) - v.1.val = k * (a : ℤ) := congrArg Prod.fst h
    have h₂ : (u.2.val : ℤ) - v.2.val = k * r + l * (d : ℤ) := congrArg Prod.snd h
    have hfirst : (u.1.val : ℤ) = v.1.val :=
      eqOfDvdSub (by omega) (by omega) (by exact_mod_cast u.1.isLt)
        (by exact_mod_cast v.1.isLt) ⟨k, h₁.trans (mul_comm ..)⟩
    have hk : k = 0 := by
      have hh : k * (a : ℤ) = 0 := by linarith only [hfirst, h₁]
      exact (mul_eq_zero.mp hh).resolve_right (by omega)
    simp only [hk, zero_mul, zero_add] at h₂
    have hsecond : (u.2.val : ℤ) = v.2.val :=
      eqOfDvdSub (by omega) (by omega) (by exact_mod_cast u.2.isLt)
        (by exact_mod_cast v.2.isLt) ⟨l, h₂.trans (mul_comm ..)⟩
    exact Prod.ext (Fin.ext (by exact_mod_cast hfirst)) (Fin.ext (by exact_mod_cast hsecond))
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hf

private theorem classBound {K : Type*} [Field K] [NumberField K]
    (hd : finrank ℚ K = 2) {B : ℕ}
    (hB : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 I = C ∧ (I : Ideal (𝓞 K)).absNorm ≤ B) :
    classNumber K ≤ B * B := by
  classical
  choose I hclass hnorm using hB
  let e : (𝓞 K) ≃+ ℤ × ℤ :=
    ((intBasis K hd).equivFun.trans (LinearEquiv.piFinTwo ℤ (fun _ => ℤ))).toAddEquiv
  let L (C : ClassGroup (𝓞 K)) :=
    (I C : Ideal (𝓞 K)).toAddSubgroup.map e.toAddMonoidHom
  have hidx (C) : (L C).index = (I C : Ideal (𝓞 K)).absNorm := by
    rw [Ideal.absNorm_eq_index]
    exact AddSubgroup.index_map_equiv _ e
  have hdesc (C : ClassGroup (𝓞 K)) :
      ∃ a d : ℕ, ∃ r : ℤ, 0 < a ∧ 0 < d ∧ 0 ≤ r ∧ r < (d : ℤ) ∧ a * d ≤ B ∧
        ∀ u : ℤ × ℤ, u ∈ L C ↔ ∃ k l : ℤ, u = (k * (a : ℤ), k * r + l * (d : ℤ)) := by
    let J : Ideal (𝓞 K) := I C
    let m := J.absNorm
    have hm : m ≠ 0 := by
      intro h
      have hz := Ideal.absNorm_eq_zero_iff.mp h
      exact (mem_nonZeroDivisors_iff_ne_zero.mp (I C).2) (by simpa using hz)
    have hmul (u : ℤ × ℤ) : (m : ℤ) • u ∈ L C := by
      apply AddSubgroup.mem_map.mpr
      refine ⟨(m : ℤ) • e.symm u, ?_, ?_⟩
      · change (m : ℤ) • e.symm u ∈ J
        rw [zsmul_eq_mul, mul_comm]
        apply J.mul_mem_left
        simpa [m] using Ideal.absNorm_mem J
      · change e ((m : ℤ) • e.symm u) = _
        rw [map_zsmul, e.apply_symm_apply]
    have hm₁ : ((m : ℤ), 0) ∈ L C := by simpa using hmul (1, 0)
    have hm₂ : (0, (m : ℤ)) ∈ L C := by simpa using hmul (0, 1)
    obtain ⟨a, d, r, ha, hd', hr, hrd, he⟩ :=
      latticeDescription (L C) (Nat.pos_of_ne_zero hm) hm₁ hm₂
    have hix : (L C).index ≠ 0 := by rw [hidx]; exact hm
    refine ⟨a, d, r, ha, hd', hr, hrd, ?_, he⟩
    exact (latticeIndexGe (L C) ha hix he).trans ((hidx C).trans_le (hnorm C))
  choose a d r ha hd' hr hrd hsize hmem using hdesc
  have hdB (C) : d C ≤ B := by
    exact (Nat.le_mul_of_pos_left _ (ha C)).trans (hsize C)
  have hrB (C) : (r C).toNat < d C := by
    have := hrd C
    have := hr C
    omega
  -- With d fixed, quotient and remainder modulo d recover a - 1 and r.
  let code (C) := (r C).toNat + d C * (a C - 1)
  have hcode (C) : code C < B := by
    have h := Nat.add_lt_add_right (hrB C) (d C * (a C - 1))
    have hs : (a C - 1).succ = a C := by have := ha C; omega
    rw [add_comm (d C), ← Nat.mul_succ, hs, Nat.mul_comm (d C) (a C)] at h
    exact h.trans_le (hsize C)
  let f (C : ClassGroup (𝓞 K)) : Fin B × Fin B :=
    (⟨d C - 1, by have := hdB C; have := hd' C; omega⟩, ⟨code C, hcode C⟩)
  have hf : Function.Injective f := by
    intro C D h
    have h₁ : d C - 1 = d D - 1 := congrArg (fun v => (v : Fin B × Fin B).1.val) h
    have h₂ : code C = code D := congrArg (fun v => (v : Fin B × Fin B).2.val) h
    have he : d C = d D := by have := hd' C; have := hd' D; omega
    have h₂' : (r C).toNat + d C * (a C - 1) = (r D).toNat + d C * (a D - 1) := by
      simpa only [code, ← he] using h₂
    have hra : (r C).toNat = (r D).toNat := by
      have hh := congrArg (fun n : ℕ => n % d C) h₂'
      have hlt : (r D).toNat < d C := he.symm ▸ hrB D
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hrB C), Nat.mod_eq_of_lt hlt] using hh
    have hre : r C = r D := by have := hr C; have := hr D; omega
    have hae : a C = a D := by
      have hh := congrArg (fun n : ℕ => n / d C) h₂'
      have hlt : (r D).toNat < d C := he.symm ▸ hrB D
      simp only [Nat.add_mul_div_left _ _ (hd' C), Nat.div_eq_of_lt (hrB C),
        Nat.div_eq_of_lt hlt, zero_add] at hh
      have := ha C
      have := ha D
      omega
    have hl : L C = L D := by
      ext u
      rw [hmem C, hmem D, hae, he, hre]
    have hI : I C = I D := by
      apply Subtype.ext
      ext u
      have hmap (E : ClassGroup (𝓞 K)) :
          u ∈ (I E : Ideal (𝓞 K)) ↔ e u ∈ L E := by
        change u ∈ (I E : Ideal (𝓞 K)) ↔ e u ∈
          (I E : Ideal (𝓞 K)).toAddSubgroup.map e.toAddMonoidHom
        rw [AddSubgroup.mem_map]
        constructor
        · intro hu
          exact ⟨u, hu, rfl⟩
        · rintro ⟨v, hv, heq⟩
          exact (e.injective heq) ▸ hv
      rw [hmap C, hmap D, hl]
    rw [← hclass C, ← hclass D, hI]
  simpa [classNumber] using Fintype.card_le_of_injective f hf

end OMA.Mo479462

open OMA.Mo479462

theorem OMA.solution : type_of% @OMA.S_mo_479462.main := by
  intro p hp hm K _ _ hd ⟨x, hx⟩
  have hr : InfinitePlace.nrRealPlaces K = 0 := by
    apply nrRealPlaces_eq_zero_iff.mpr
    apply (isTotallyComplex_iff K).mpr
    intro w
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hw
    exact noReal hp.pos hx (InfinitePlace.isReal_iff.mp hw).embedding
  have hc : InfinitePlace.nrComplexPlaces K = 1 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  let M : ℝ := (2 / Real.pi) * Real.sqrt |(discr K : ℝ)|
  let B : ℕ := ⌊M⌋₊
  have hB : classNumber K ≤ B * B := by
    apply classBound hd
    intro C
    obtain ⟨I, hI, hN⟩ := exists_ideal_in_class_of_norm_le C
    refine ⟨I, hI, Nat.le_floor ?_⟩
    rw [hd, hc] at hN
    norm_num [Nat.factorial] at hN
    have hM' : M = 4 / Real.pi * (1 / 2 * Real.sqrt |(discr K : ℝ)|) := by
      dsimp [M]
      ring
    rw [hM']
    exact hN
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  have hM : M < Real.sqrt (p : ℝ) := calc
    M ≤ (2 / Real.pi) * Real.sqrt (p : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (discrBound hp.pos hm hd hx)) (by positivity)
    _ < Real.sqrt (p : ℝ) := by
      apply mul_lt_of_lt_one_left hs
      exact (div_lt_one (by positivity : 0 < Real.pi)).2 (by linarith [Real.pi_gt_three])
  have hb : (B : ℝ) < Real.sqrt (p : ℝ) :=
    (Nat.floor_le (by dsimp [M]; positivity)).trans_lt hM
  have hbp : B * B < p := by
    have he : (B : ℝ) * B < p := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),
        mul_pos (sub_pos.mpr hb) (show 0 < Real.sqrt (p : ℝ) + B by positivity)]
    exact_mod_cast he
  intro h
  exact (not_lt_of_ge (Nat.le_of_dvd (classNumber_pos K) h)) (hB.trans_lt hbp)
