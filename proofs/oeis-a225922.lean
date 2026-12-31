import OMAStatements.S_oeis_a225922

/-! Kimberling A225922. The analytic argument and the packed-integer Schur exclusion below certify the disproof using the Lean kernel. Source derivation, historical attributions and independent checks are in research issue 123776. -/

-- HarmonicSpectrum
open Int renaming lt_ediv_add_one_mul_self → divUB, shiftRight_eq_div_pow → shrZ, coe_castRingHom → coeZ, toNat_of_nonneg → toN, cast_injective → injZ, castRingHom → ιZ
open List renaming length_eq_zero_iff → len0, mem_iff_getElem → memAt, length_cons → lenC, zipWith → zipW
open PowerSeries renaming coeff_zero_eq_constantCoeff_apply → c0PS, constantCoeff → ccPS, coeff → cfPS, map → mapPS, C → constPS, X → varPS
open Complex renaming ofReal_injective → injR, ofReal_ne_zero → neR, ofReal_mul → mulR, norm_real → normR
open Real renaming norm_eq_abs → normAbs
open Nat renaming exists_eq_succ_of_ne_zero → isSucc, testBit_two_pow_mul_add → testAdd, shiftLeft_eq → shlN, cast_ofNat → ofN, add_assoc → assocN, cast_add → addN
open Finset renaming prod_eq_multiset_prod → prodM, sum_congr → sumC
open Pi renaming zero_apply → zeroAt
open Rat renaming cast_injective → injQ
open minpoly renaming isIntegrallyClosed_eq_field_fractions' → closedMin
open Module.End renaming mul_apply → mulAt
open Multiset renaming dedup_eq_self → dedupSelf
open OMA.S_oeis_a225922 renaming a → seqA
private alias powTop := tendsto_pow_atTop_atTop_of_one_lt
private alias mulR₀ := mul_le_mul_of_nonneg_right
private alias negR := mul_le_mul_of_nonpos_right
private alias mulL := mul_le_mul_of_nonneg_left
private alias negL := mul_le_mul_of_nonpos_left
private alias mulIff := mul_le_mul_iff_right₀
private alias limEq := tendsto_nhds_unique
private alias powLe := pow_le_pow_left₀
private alias leMaxR := le_max_right
private alias normIff := norm_pos_iff
private alias divLe := div_le_iff₀
private alias leDiv := le_div_iff₀
private alias leMaxL := le_max_left
private alias invLt := inv_lt_one₀
private alias normPos := norm_nonneg
private alias invNZ := inv_ne_zero
private alias oneNZ := one_ne_zero
private alias subNZ := sub_ne_zero
private alias absPos := abs_nonneg
private alias prodPos := mul_nonneg
private alias triLe := abs_add_le
private alias sumLe := add_le_add
private alias absEq := abs_of_pos
private alias mulA := mul_assoc
private alias powAdd := zpow_add₀
private alias mulC := mul_comm
private alias normProd := norm_mul
private alias powS := pow_succ
private alias addC := add_comm
private alias congrA := congrArg
private alias mapProd := map_mul

private abbrev ZList := List ℤ
private abbrev RList := List ℝ
private abbrev NList := List ℕ

private abbrev SeriesC := PowerSeries ℂ
private abbrev SeriesZ := PowerSeries ℤ
private abbrev RatConj (x y : ℂ) := IsConjRoot ℚ x y
private noncomputable abbrev castQC := algebraMap ℚ ℂ

namespace HarmonicSpectral

def Eventual (a : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∃ c : Fin d → ℚ, ∃ N : ℕ, ∀ n ≥ N,
      (a (n+d) : ℚ) = ∑ i : Fin d, c i * a (n+i)

lemma source_seven (h : type_of% @OMA.S_oeis_a225922.main) :
    Eventual seqA := by
  have ⟨d,c,hc⟩ := h
  exact ⟨d,c,1,hc⟩


open Polynomial
open scoped BigOperators

def solves {d : ℕ} (c : Fin d → ℚ) (s : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (s (n+d) : ℚ) = ∑ j : Fin d, c j * s (n+j)

private def solutions {d : ℕ} (c : Fin d → ℚ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {s | solves c s}
  zero_mem' := by simp [solves]
  add_mem' := by
    intro a b ha hb n
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [ha n,hb n]
  smul_mem' := by
    intro a b hb n
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    rw [hb n, Finset.mul_sum]
    apply sumC rfl
    intro j _
    ring

private def initial {d : ℕ} (c : Fin d → ℚ) : solutions c →ₗ[ℤ] (Fin d → ℤ) where
  toFun s j := s.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma initial_injective {d : ℕ} (c : Fin d → ℚ) :
    Function.Injective (initial c) := by
  intro a b hab
  apply Subtype.ext
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact congrFun hab ⟨n,hn⟩
    · let k := n-d
      have hkd : k+d=n := by omega
      have hh : (a.val (k+d) : ℚ) = (b.val (k+d) : ℚ) := by
        rw [a.property k,b.property k]
        apply sumC rfl
        intro j _
        rw [ih (k+j) (by have := j.isLt; omega)]
      rw [hkd] at hh
      exact_mod_cast hh

private def shift {d : ℕ} (c : Fin d → ℚ) : Module.End ℤ (solutions c) where
  toFun s := ⟨λ n ↦ s.val (n+1),λ n ↦ by simpa [Nat.add_right_comm] using s.property (n+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow {d : ℕ} (c : Fin d → ℚ) (i : ℕ) (s : solutions c) (n : ℕ) :
    ((shift c ^ i) s).val n = s.val (n+i) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', mulAt]
    exact (ih (n+1)).trans (by rw [show n+1+i = n+(i+1) by omega])

private lemma apply_poly {d : ℕ} (c : Fin d → ℚ) (p : ℤ[X]) (s : solutions c) (n : ℕ) :
    ((aeval (shift c) p) s).val n = ∑ i ∈ p.support, p.coeff i * s.val (n+i) := by
  rw [aeval_def, eval₂_eq_sum]
  change ((p.sum λ i b ↦ (algebraMap ℤ (Module.End ℤ (solutions c))) b * shift c ^ i) s).val n = _
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  apply sumC rfl
  intro i _
  change (p.coeff i) * ((shift c ^ i) s).val n = _
  rw [shift_pow]

/-- The original cutoff is preserved even when the rational companion map itself
does not preserve the full integer lattice. -/
lemma integral_tail {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j)) :
    ∃ p : ℤ[X], p.Monic ∧ ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0 := by
  let : Module.Finite ℤ (solutions c) := Module.Finite.of_injective (initial c) (initial_injective c)
  have ⟨p,hp,hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ (shift c)
  refine ⟨p,hp,?_⟩
  let s : solutions c := ⟨λ k ↦ a (N+k),λ k ↦ by simpa [assocN] using ha (N+k) (by omega)⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [s, assocN, hz] using (apply_poly c p s k).symm


def forward : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def act (p : ℂ[X]) (s : ℕ → ℂ) := (aeval forward p) s

lemma act_apply (p : ℂ[X]) (s : ℕ → ℂ) (n : ℕ) :
    act p s n = ∑ i ∈ p.support, p.coeff i * s (n+i) := by
  have hp (i n : ℕ) : (forward^i) s n = s (n+i) := by
    induction i generalizing n with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',mulAt]
      exact (ih (n+1)).trans (by rw [show n+1+i = n+(i+1) by omega])
  rw [act, aeval_def, eval₂_eq_sum]
  unfold Polynomial.sum
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply sumC rfl
  intro i _
  change (p.coeff i) * ((forward ^ i) s n) = _
  rw [hp]

lemma act_product (p q : ℂ[X]) (s : ℕ → ℂ) : act (p*q) s = act p (act q s) := by
  simp [act, mapProd, mulAt]

lemma act_linear (z : ℂ) (s : ℕ → ℂ) (n : ℕ) :
    act (X-C z) s n = s (n+1)-z*s n := by
  simp [act,forward,LinearMap.sub_apply]

lemma exp_act (p : ℂ[X]) (A L : ℂ) (n : ℕ) :
    act p (λ i ↦ A*L^i) n = p.eval L*(A*L^n) := by
  simp only [act_apply, eval_eq_sum, Polynomial.sum, Finset.sum_mul, pow_add]
  apply sumC rfl
  intro i _
  ring

/-- If q kills the leading exponential, its action on any sequence within
bounded distance of that exponential is uniformly bounded. -/
lemma act_bounded (p : ℂ[X]) {A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) :
    ∃ B : ℝ, ∀ n, ‖act p s n‖ ≤ B := by
  refine ⟨∑ i ∈ p.support, ‖p.coeff i‖*K,λ n ↦ ?_⟩
  have he := exp_act p A L n
  rw [hp,zero_mul] at he
  have hh : act p s n = ∑ i ∈ p.support, p.coeff i * (s (n+i)-A*L^(n+i)) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← act_apply p s n, ← act_apply p (λ i ↦ A*L^i) n, he,sub_zero]
  rw [hh]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum λ i _ ↦ by
    rw [normProd]
    exact mulL (hs (n+i)) (normPos _))

/-- A factor (X-z) of an annihilator is removable if |z|>1, as soon as its
cofactor vanishes at the leading exponential. -/
lemma remove_factor {p : ℂ[X]} {z A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) (hz : 1 < ‖z‖)
    (ann : act ((X-C z)*p) s = 0) : act p s = 0 := by
  rw [act_product] at ann
  have hg (n : ℕ) : act p s n = z^n * act p s 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrFun ann n
      rw [act_linear] at h
      change act p s (n+1) - z*act p s n = 0 at h
      rw [sub_eq_zero.mp h, ih, powS]
      ring
  have ⟨B,hB⟩ := act_bounded p hs hp
  have h0 : act p s 0 = 0 := by
    by_contra hne
    have ho := (Filter.tendsto_atTop.mp (powTop hz)
      (B/‖act p s 0‖+1)).exists
    have ⟨n,hn⟩ := ho
    have hc := hB n
    rw [hg n,normProd,norm_pow] at hc
    have := (leDiv (normIff.mpr hne)).mpr hc
    linarith
  funext n
  simp [hg n,h0]


lemma leading_root {s : ℕ → ℂ} {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) {p : ℂ[X]} (ha : act p s = 0) :
    p.eval L = 0 := by
  let r n := s n-A*L^n
  have hr (n : ℕ) : ‖act p r n‖ ≤ ∑ i ∈ p.support, ‖p.coeff i‖*K := by
    rw [act_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum λ i _ ↦ by
      rw [normProd]
      exact mulL (hs (n+i)) (normPos _))
  have he (n : ℕ) : act p r n = -(p.eval L*(A*L^n)) := by
    change ((aeval forward p) (s-λ j ↦ A*L^j)) n = _
    rw [map_sub, Pi.sub_apply]
    change act p s n-act p (λ j ↦ A*L^j) n = _
    rw [ha,exp_act,zeroAt,zero_sub]
  by_contra hp
  have hpos : 0 < ‖p.eval L‖*‖A‖ := mul_pos (normIff.mpr hp) (normIff.mpr hA)
  have ⟨n,hn⟩ := (Filter.tendsto_atTop.mp (powTop hL)
    ((∑ i ∈ p.support, ‖p.coeff i‖*K)/(‖p.eval L‖*‖A‖)+1)).exists
  have hh := hr n
  rw [he, norm_neg, normProd, normProd, norm_pow, ← mulA] at hh
  have hdiv : ‖L‖^n ≤ (∑ i ∈ p.support, ‖p.coeff i‖*K)/(‖p.eval L‖*‖A‖) := (leDiv hpos).mpr (by rw [mulC]; exact hh)
  linarith


lemma act_range (p : ℂ[X]) (s : ℕ → ℂ) (n d : ℕ) (hd : p.natDegree ≤ d) :
    act p s n = ∑ i ∈ Finset.range (d+1), p.coeff i * s (n+i) := by
  rw [act_apply]
  apply Finset.sum_subset
  · intro i hi
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    simp only [Finset.mem_range]
    omega
  · intro i _ hi
    simp [notMem_support_iff.mp hi]

lemma rational_annihilator (a : ℕ → ℤ) (p : ℂ[X]) (hp : p.Monic)
    (ha : act p (λ n ↦ (a n : ℂ)) = 0) :
    ∃ q : ℚ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      act (q.map (castQC)) (λ n ↦ (a n : ℂ)) = 0 := by
  classical
  let inc : ℚ →ₗ[ℚ] ℂ := Algebra.linearMap ℚ ℂ
  have ⟨f,hf⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injQ)
  have h1 : f 1 = 1 := by simpa [inc] using LinearMap.congr_fun hf 1
  let q : ℚ[X] := ⟨⟨p.toFinsupp.coeff.mapRange f f.map_zero⟩⟩
  have hq (i) : q.coeff i = f (p.coeff i) := rfl
  have lead : q.coeff p.natDegree = 1 := by rw [hq,hp.coeff_natDegree,h1]
  have deg : q.natDegree = p.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [lead]; exact oneNZ)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hq,coeff_eq_zero_of_natDegree_lt hi,map_zero]
  refine ⟨q,?_,deg,?_⟩
  · change q.coeff q.natDegree = 1
    rwa [deg]
  · funext n
    rw [act_range _ _ n p.natDegree (by simp [deg])]
    simp only [coeff_map, eq_ratCast, zeroAt]
    have e := congrFun ha n
    rw [act_range _ _ n p.natDegree le_rfl] at e
    have ef := congrA f e
    simp only [map_sum, zeroAt, map_zero] at ef
    have ed : (∑ i ∈ Finset.range (p.natDegree+1), q.coeff i * (a (n+i) : ℚ)) = 0 := by
      convert ef using 1
      apply sumC rfl
      intro i _
      rw [hq, mulC (f _) _, ← smul_eq_mul, ← map_smul]
      congr 1
      simp [Algebra.smul_def, mulC]
    exact_mod_cast ed


lemma conjugate_bound (a : ℕ → ℤ) {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖(a n : ℂ)-A*L^n‖ ≤ K)
    (hann : ∃ p : ℂ[X], p.Monic ∧ act p (λ n ↦ (a n : ℂ)) = 0)
    {z : ℂ} (hconj : RatConj L z) (hne : z ≠ L) : ‖z‖ ≤ 1 := by
  classical
  let admiss (n : ℕ) := ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ act p (λ j ↦ (a j : ℂ)) = 0
  have hex : ∃ n, admiss n := by
    have ⟨p,hp,hh⟩ := hann
    exact ⟨_,p,hp,rfl,hh⟩
  have ⟨p,hp,hpd,hpa⟩ := Nat.find_spec hex
  have ⟨q,hq,hqd,hqa⟩ := rational_annihilator a p hp hpa
  let M := q.map (castQC)
  have hm : M.Monic := hq.map _
  have dM : M.natDegree = Nat.find hex := by simp [M,hqd,hpd]
  have hML : M.eval L = 0 := leading_root hA hL hs hqa
  have hqL : aeval L q = 0 := by simpa [M,eval_map,aeval_def] using hML
  have ⟨g,hg⟩ := minpoly.dvd ℚ L hqL
  have hqz : aeval z q = 0 := by rw [hg,mapProd,hconj.aeval_eq_zero,zero_mul]
  have hMz : M.eval z = 0 := by simpa [M,eval_map,aeval_def] using hqz
  have ⟨r,hr⟩ := dvd_iff_isRoot.mpr hMz
  have hrMonic : r.Monic := by
    have hh : M.leadingCoeff = 1 := hm
    change r.leadingCoeff = 1
    simpa [hr, leadingCoeff_mul] using hh
  have hrL : r.eval L = 0 := by
    rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hML
    exact (mul_eq_zero.mp hML).resolve_left (subNZ.mpr hne.symm)
  by_contra! hz
  have hkill := remove_factor hs hrL hz (by rw [← hr]; exact hqa)
  have hmin := Nat.find_min' hex (show admiss r.natDegree from ⟨r,hrMonic,rfl,hkill⟩)
  rw [hr,natDegree_mul (X_sub_C_ne_zero _) hrMonic.ne_zero,natDegree_X_sub_C] at dM
  omega

lemma conjugate_of_recurrence {d N : ℕ} (c : Fin d → ℚ) (a : ℕ → ℤ)
    (ha : ∀ n ≥ N, (a (n+d) : ℚ) = ∑ j : Fin d, c j * a (n+j))
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n ≥ N, ‖(a n : ℂ)-A*L^n‖ ≤ K)
    {z : ℂ} (hz : RatConj L z) (hne : z ≠ L) : ‖z‖ ≤ 1 := by
  let b n := a (N+n)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hb (n) : ‖(b n : ℂ)-(A*L^N)*L^n‖ ≤ K := by
    simpa [b,pow_add,mulA] using hs (N+n) (by omega)
  apply conjugate_bound b (mul_ne_zero hA (pow_ne_zero _ h0)) hL hb _ hz hne
  have ⟨p,hp,hann⟩ := integral_tail c a ha
  refine ⟨p.map (ιZ ℂ),hp.map _,?_⟩
  funext n
  rw [act_apply, support_map_of_injective _ injZ]
  simp only [coeff_map,coeZ,zeroAt]
  have hh := hann (N+n) (by omega)
  change (∑ i ∈ p.support, (p.coeff i : ℂ) * (a (N+(n+i)) : ℂ)) = 0
  simp only [← assocN]
  exact_mod_cast hh


lemma spectrum {a : ℕ → ℕ} (hr : Eventual a)
    {A L : ℂ} {K : ℝ} {start : ℕ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (happrox : ∀ n ≥ start, ‖(a n : ℂ)-A*L^n‖ ≤ K) :
    IsIntegral ℤ L ∧ ∀ z : ℂ, RatConj L z → z ≠ L → ‖z‖ ≤ 1 := by
  have ⟨d,c,M,hrec⟩ := hr
  let N := max start M
  let b n := (a n : ℤ)
  have hre (n : ℕ) (hn : N ≤ n) : (b (n+d) : ℚ) = ∑ j : Fin d, c j * b (n+j) := by
    simpa [b] using hrec n ((leMaxR start M).trans hn)
  have happ (n : ℕ) (hn : N ≤ n) : ‖(b n : ℂ)-A*L^n‖ ≤ K := by
    simpa [b] using happrox n ((leMaxL start M).trans hn)
  refine ⟨?_, λ z hz hne ↦ conjugate_of_recurrence c b hre hA hL happ hz hne⟩
  have ⟨p,hp,hann⟩ := integral_tail c b hre
  have hkill : act (p.map (ιZ ℂ)) (λ j ↦ (b (N+j) : ℂ)) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ injZ]
    simp only [coeff_map, coeZ, zeroAt, ← assocN]
    exact_mod_cast hann (N+n) (by omega)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have ha (n) : ‖(b (N+n) : ℂ)-(A*L^N)*L^n‖ ≤ K := by
    simpa [pow_add,mulA] using happ (N+n) (by omega)
  refine ⟨p,hp,?_⟩
  simpa [aeval_def,eval_map] using leading_root (mul_ne_zero hA (pow_ne_zero _ h0)) hL ha hkill


-- MinimalTail

def suffix (a : ℕ → ℤ) (N n : ℕ) : ℂ := a (N+n)

structure TailPolynomial (a : ℕ → ℤ) (N : ℕ) (q : ℚ[X]) : Prop where
  monic : q.Monic
  kills : act (q.map (castQC)) (suffix a N) = 0
  least : ∀ k ≥ N, ∀ p : ℂ[X], p.Monic → act p (suffix a k) = 0 → q.natDegree ≤ p.natDegree

lemma choose_tail {a : ℕ → ℤ} {M : ℕ} {p : ℤ[X]}
    (hp : p.Monic) (ha : ∀ n ≥ M, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    ∃ N ≥ M, ∃ q : ℚ[X], TailPolynomial a N q := by
  classical
  let good (d : ℕ) := ∃ N ≥ M, ∃ r : ℂ[X], r.Monic ∧ r.natDegree = d ∧ act r (suffix a N) = 0
  have hex : ∃ d, good d := by
    refine ⟨_,M,le_rfl,p.map (ιZ ℂ),hp.map _,rfl,?_⟩
    funext n
    rw [act_apply,support_map_of_injective _ injZ]
    simp only [coeff_map,coeZ,suffix,← assocN,zeroAt]
    exact_mod_cast ha (M+n) (by omega)
  have ⟨N,hN,r,hr,hd,hkills⟩ := Nat.find_spec hex
  have ⟨q,hq,hqd,hh⟩ := rational_annihilator (λ i ↦ a (N+i)) r hr hkills
  refine ⟨N,hN,q,hq,hh,?_⟩
  intro k hk f hf hann
  rw [hqd,hd]
  exact Nat.find_min' hex ⟨k,hN.trans hk,f,hf,rfl,hann⟩

namespace TailPolynomial
variable {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}

lemma divides (h : TailPolynomial a N q) {f : ℂ[X]} (hf : act f (suffix a N) = 0) :
    q.map (castQC) ∣ f := by
  classical
  let p := q.map (castQC)
  have hm : p.Monic := h.monic.map _
  have hmod : act (f %ₘ p) (suffix a N) = 0 := by
    rw [modByMonic_eq_sub_mul_div, mulC p]
    simp only [act,map_sub,LinearMap.sub_apply,mapProd,mulAt]
    change act f (suffix a N) - (aeval forward (f /ₘ p)) (act p (suffix a N)) = _
    rw [hf,h.kills,map_zero,sub_zero]
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  by_contra hn
  let r := f %ₘ p
  have hr : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hmon : (C (r.leadingCoeff)⁻¹*r).Monic := by
    change _ = 1
    simp [leadingCoeff_mul,hr]
  have hdeg := h.least N le_rfl _ hmon (by rw [act_product,hmod]; exact map_zero _)
  have dh : (C (r.leadingCoeff)⁻¹*r).natDegree = r.natDegree := by rw [natDegree_mul (C_ne_zero.mpr (invNZ hr)) hn, natDegree_C, zero_add]
  rw [dh,← natDegree_map_eq_of_injective (f := castQC) injQ q] at hdeg
  exact (not_lt_of_ge hdeg) (natDegree_lt_natDegree hn (degree_modByMonic_lt _ hm))

lemma zero_not_root (h : TailPolynomial a N q) : (q.map (castQC)).eval 0 ≠ 0 := by
  let p := q.map (castQC)
  have hm : p.Monic := h.monic.map _
  intro h₀
  have ⟨r,hr⟩ := dvd_iff_isRoot.mpr h₀
  have hmon : r.Monic := by
    have hl : p.leadingCoeff = 1 := hm
    change r.leadingCoeff=1
    simpa [p,hr,leadingCoeff_mul] using hl
  have hh : act r (suffix a (N+1)) = 0 := by
    funext n
    have hh := congrFun h.kills n
    rw [hr,act_product,act_linear] at hh
    simpa [act_apply,suffix,assocN,Nat.add_left_comm,Nat.add_comm] using hh
  have he := h.least (N+1) (by omega) r hmon hh
  have hd := congrA natDegree hr
  rw [natDegree_map_eq_of_injective injQ,natDegree_mul (X_sub_C_ne_zero _) hmon.ne_zero,natDegree_X_sub_C] at hd
  omega

end TailPolynomial
end HarmonicSpectral

-- UnitRoots
namespace HarmonicSpectral
open Polynomial

private lemma prod_norm_small (T : Multiset ℂ) (hT : ∀ u ∈ T, ‖u‖ ≤ 1) : ‖T.prod‖ ≤ 1 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons,normProd]
    exact mul_le_one₀ (hT _ (Multiset.mem_cons_self ..)) (normPos _) (ih (λ u hu ↦ hT u (Multiset.mem_cons_of_mem hu)))

/-- A nonzero algebraic integer cannot have all conjugates in the closed disk
and even one conjugate in the open disk. -/
lemma norm_one_of_integral (z : ℂ) (hz : IsIntegral ℤ z) (hne : z ≠ 0)
    (hb : ∀ u : ℂ, RatConj z u → ‖u‖ ≤ 1) : ‖z‖ = 1 := by
  classical
  have hq : IsIntegral ℚ z := hz.tower_top
  let p := (minpoly ℚ z).map (castQC)
  have hp : p.Monic := (minpoly.monic hq).map _
  have mem (u : ℂ) : u ∈ p.roots ↔ RatConj z u := (isConjRoot_iff_mem_minpoly_aroots hq).symm
  have hzmem := (mem z).mpr IsConjRoot.refl
  have hrest : ‖(p.roots.erase z).prod‖ ≤ 1 :=
    prod_norm_small _ λ u hu ↦ hb u ((mem u).mp (Multiset.mem_of_mem_erase hu))
  have heq := (IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp
  have hnorm : ‖p.coeff 0‖ = ‖p.roots.prod‖ := by rw [heq,normProd]; simp
  have hprod : ‖p.roots.prod‖ ≤ ‖z‖ := by
    conv_lhs => rw [← Multiset.cons_erase hzmem,Multiset.prod_cons,normProd]
    exact mul_le_of_le_one_right (normPos _) hrest
  have hval : p.coeff 0 = ((minpoly ℤ z).coeff 0 : ℤ) := by
    simp [p,closedMin ℚ hz]
  have hne' : (minpoly ℤ z).coeff 0 ≠ 0 := by
    intro hh
    have he := minpoly.coeff_zero_ne_zero hq hne
    apply he
    simp [closedMin ℚ hz, hh]
  have hint : (1 : ℝ) ≤ ‖p.coeff 0‖ := by
    rw [hval,Complex.norm_intCast]
    have hpos : 0 < |(minpoly ℤ z).coeff 0| := abs_pos.mpr hne'
    have hi : (1:ℤ) ≤ |(minpoly ℤ z).coeff 0| := by omega
    exact_mod_cast hi
  exact (hb z IsConjRoot.refl).antisymm (hint.trans (hnorm.le.trans hprod))


-- SimpleRoots
open scoped BigOperators

lemma remove_double_unit {p : ℂ[X]} {z A L : ℂ} {s : ℕ → ℂ} {K : ℝ}
    (hs : ∀ n, ‖s n-A*L^n‖ ≤ K) (hp : p.eval L = 0) (hz : ‖z‖ = 1)
    (h : act ((X-C z)*((X-C z)*p)) s = 0) : act ((X-C z)*p) s = 0 := by
  let u := act p s
  let v := act (X-C z) u
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have h1 (n : ℕ) : v (n+1) = z*v n := by
    have eqn := congrFun ((act_product _ _ _).symm.trans h) n
    rw [act_product,act_linear] at eqn
    exact sub_eq_zero.mp eqn
  have hv (n : ℕ) : v n = z^n * v 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [h1,ih,powS]; ring
  have hu (n : ℕ) : u n = z^n*(u 0+(n:ℂ)*(v 0/z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hv n
      change act (X-C z) u n = _ at hh
      rw [act_linear] at hh
      rw [sub_eq_iff_eq_add.mp hh, ih, powS, Nat.cast_succ]
      field_simp
      ring
  have ⟨B,hB⟩ := act_bounded p hs hp
  have bound (n : ℕ) : (n:ℝ)*‖v 0/z‖ ≤ B+‖u 0‖ := by
    have hn := hB n
    change ‖u n‖ ≤ B at hn
    rw [hu n,normProd,norm_pow,hz,one_pow,one_mul] at hn
    have hd := norm_sub_le (u 0+(n:ℂ)*(v 0/z)) (u 0)
    simpa only [add_sub_cancel_left, normProd, Complex.norm_natCast] using hd.trans (sumLe hn le_rfl)
  have hv0 : v 0 = 0 := by
    by_contra hn
    have hpos := normIff.mpr (div_ne_zero hn hz0)
    have ⟨n,hn'⟩ := exists_nat_gt ((B+‖u 0‖)/‖v 0/z‖)
    exact (not_lt_of_ge (bound n)) ((div_lt_iff₀ hpos).mp hn')
  rw [act_product]
  funext n
  change v n = 0
  rw [hv,hv0,mul_zero]


-- RootConstraints

namespace TailPolynomial
variable {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}


private lemma no_drop (h : TailPolynomial a N q) {z : ℂ} {r : ℂ[X]}
    (heq : (q.map (castQC)) = (X-C z)*r) : act r (suffix a N) ≠ 0 := by
  have hl : ((q.map (castQC))).leadingCoeff = 1 := h.monic.map _
  have hmon : r.Monic := by
    change r.leadingCoeff=1
    simpa [heq,leadingCoeff_mul] using hl
  intro hk
  have hmin := h.least N le_rfl r hmon hk
  have hd := congrA natDegree heq
  rw [natDegree_map_eq_of_injective injQ,natDegree_mul (X_sub_C_ne_zero _) hmon.ne_zero,natDegree_X_sub_C] at hd
  omega

lemma disk (h : TailPolynomial a N q) {A L : ℂ} {K : ℝ}
    (hA : A ≠ 0) (hL : 1 < ‖L‖) (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    {z : ℂ} (hz : ((q.map (castQC))).eval z = 0) (hn : z ≠ L) : ‖z‖ ≤ 1 := by
  have ⟨r,hr⟩ := dvd_iff_isRoot.mpr hz
  have hρ := leading_root hA hL hs h.kills
  rw [hr,eval_mul,eval_sub,eval_X,eval_C] at hρ
  have hrL := (mul_eq_zero.mp hρ).resolve_left (subNZ.mpr (Ne.symm hn))
  by_contra! hgt
  exact h.no_drop hr (remove_factor hs hrL hgt (hr ▸ h.kills))

lemma simple_outside (h : TailPolynomial a N q) {A L : ℂ} {K : ℝ} (hA : A ≠ 0)
    (hL : 1 < ‖L‖) (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : ¬ (X-C z)^2 ∣ (q.map (castQC)) := by
  rintro ⟨r,hr⟩
  rw [pow_two,mulA] at hr
  have hk := hr ▸ h.kills
  apply h.no_drop hr
  by_cases he : z=L
  · subst z
    exact remove_factor hs (by simp) hL hk
  · have hρ := leading_root hA hL hs h.kills
    rw [hr,eval_mul,eval_mul,eval_sub,eval_X,eval_C] at hρ
    have hrL := (mul_eq_zero.mp ((mul_eq_zero.mp hρ).resolve_left (subNZ.mpr (Ne.symm he)))).resolve_left (subNZ.mpr (Ne.symm he))
    rcases hz.eq_or_lt with hz|hz
    · exact remove_double_unit hs hrL hz.symm hk
    · exact remove_factor hs (by simp [hrL]) hz hk

lemma root_integral (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {z : ℂ} (hz : ((q.map (castQC))).eval z = 0) : IsIntegral ℤ z := by
  have hkill : act (p.map (ιZ ℂ)) (suffix a N) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ injZ]
    simp only [coeff_map,coeZ,suffix,← assocN,zeroAt]
    exact_mod_cast hann (N+n) (by omega)
  have ⟨g,hg⟩ := h.divides hkill
  refine ⟨p,hm,?_⟩
  have hh := congrA (eval z) hg
  simpa [eval_map,eval_mul,aeval_def,hz] using hh

private lemma conj_root {z y : ℂ} (hz : ((q.map (castQC))).eval z = 0) (hy : RatConj z y) :
    ((q.map (castQC))).eval y = 0 := by
  have hqz : aeval z q = 0 := by simpa [eval_map,aeval_def] using hz
  have ⟨g,hg⟩ := minpoly.dvd ℚ z hqz
  have hh : aeval y q = 0 := by rw [hg,mapProd,hy.aeval_eq_zero,zero_mul]
  simpa [eval_map,aeval_def] using hh

/-- Every extra nonzero stable root is excluded in the reciprocal branch,
even for factors having no conjugate equal to the leading root. -/
lemma only_reciprocal_inside (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K)
    (pair : ∀ w : ℂ, RatConj L w → w ≠ L → w ≠ L⁻¹ → ‖w‖ = 1)
    {z : ℂ} (hz : ((q.map (castQC))).eval z = 0) (hne : z ≠ L) (hinv : z ≠ L⁻¹) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; exact h.zero_not_root hz
  by_cases hc : RatConj L z
  · exact pair z hc hne hinv
  apply norm_one_of_integral z (h.root_integral hm hann hz) hz0
  intro w hw
  exact h.disk hA hL hs (conj_root hz hw) (by rintro rfl; exact hc hw.symm)

end TailPolynomial
end HarmonicSpectral

-- NoJordan
namespace HarmonicSpectral
open Polynomial

private lemma double_iff (f : ℂ[X]) (z : ℂ) :
    (X-C z)^2 ∣ f ↔ f.eval z = 0 ∧ f.derivative.eval z = 0 := by
  constructor
  · rintro ⟨p,hp⟩
    simp [hp,derivative_mul,derivative_pow]
  · rintro ⟨h,h'⟩
    have ⟨p,hp⟩ := dvd_iff_isRoot.mpr h
    have hp' : p.eval z = 0 := by simpa [hp,derivative_mul] using h'
    have ⟨r,hr⟩ := dvd_iff_isRoot.mpr hp'
    exact ⟨r,by rw [hp,hr,pow_two,mulA]⟩

private lemma pass_root (q : ℚ[X]) {z w : ℂ} (h : RatConj z w)
    (hz : (q.map (castQC)).eval z = 0) :
    (q.map (castQC)).eval w = 0 := by
  have hr : aeval z q = 0 := by simpa [eval_map,aeval_def] using hz
  have ⟨g,hg⟩ := minpoly.dvd ℚ z hr
  have hq : aeval w q = 0 := by rw [hg,mapProd,h.aeval_eq_zero,zero_mul]
  simpa [eval_map,aeval_def] using hq

lemma TailPolynomial.nodup {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]}
    (h : TailPolynomial a N q) {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0)
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (hs : ∀ n, ‖suffix a N n-A*L^n‖ ≤ K) (hrecip : RatConj L L⁻¹)
    (pair : ∀ w : ℂ, RatConj L w → w ≠ L → w ≠ L⁻¹ → ‖w‖ = 1) :
    (q.map (castQC)).roots.Nodup := by
  classical
  let M := q.map (castQC)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  change M.roots.count z ≤ 1
  rw [count_roots]
  by_contra! hm'
  have hd : (X-C z)^2 ∣ M :=
    (pow_dvd_pow (X-C z) (by omega : 2 ≤ rootMultiplicity z M)).trans (M.pow_rootMultiplicity_dvd z)
  by_cases hz : z=L⁻¹
  · have hh := (double_iff M z).mp hd
    subst z
    apply h.simple_outside hA hL hs hL.le
    rw [double_iff]
    refine ⟨pass_root q hrecip.symm hh.1,?_⟩
    simpa [M, derivative_map] using pass_root q.derivative hrecip.symm (by simpa [M,derivative_map] using hh.2)
  · by_cases he : z=L
    · exact h.simple_outside hA hL hs (he ▸ hL.le) hd
    · have hn := h.only_reciprocal_inside hm hann hA hL hs pair ((double_iff M z).mp hd).1 he hz
      exact h.simple_outside hA hL hs hn.ge hd


-- IntegerCharacteristic
namespace TailPolynomial

lemma integer_model {a : ℕ → ℤ} {N : ℕ} {q : ℚ[X]} (h : TailPolynomial a N q)
    {p : ℤ[X]} (hm : p.Monic)
    (hann : ∀ n ≥ N, ∑ i ∈ p.support, p.coeff i * a (n+i) = 0) :
    ∃ t : ℤ[X], t.Monic ∧ t.map (algebraMap ℤ ℚ) = q := by
  have hk : act (p.map (ιZ ℂ)) (suffix a N) = 0 := by
    funext n
    rw [act_apply, support_map_of_injective _ injZ]
    simp only [coeff_map,coeZ,suffix,← assocN,zeroAt]
    exact_mod_cast hann (N+n) (by omega)
  have hd : q ∣ p.map (algebraMap ℤ ℚ) := by
    apply (map_dvd_map' (castQC)).mp
    rw [Polynomial.map_map, show (castQC).comp (algebraMap ℤ ℚ) = ιZ ℂ from Subsingleton.elim _ _]
    exact h.divides hk
  have ⟨t,ht⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hm hd
  rw [h.monic.leadingCoeff,C_1,mul_one] at ht
  refine ⟨t,?_,ht⟩
  have hmon : (t.map (algebraMap ℤ ℚ)).Monic := ht ▸ h.monic
  exact (Function.Injective.monic_map_iff (injZ : Function.Injective (algebraMap ℤ ℚ))).mpr hmon

end TailPolynomial

private lemma norm_prod_paired {T : Finset ℂ} {L : ℂ}
    (hL : L ∈ T) (hi : L⁻¹ ∈ T) (hne : L ≠ L⁻¹) (h0 : L ≠ 0)
    (h : ∀ z ∈ T, z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) : (∏ z ∈ T, ‖z‖) = 1 := by
  classical
  have hsub : ∏ z ∈ (T.erase L).erase L⁻¹, ‖z‖ = 1 := by
    apply Finset.prod_eq_one
    intro z hz
    obtain ⟨hz1,hz2,hz3⟩ := by simpa [Finset.mem_erase,and_assoc] using hz
    exact h z hz3 hz2 hz1
  have hi' : L⁻¹ ∈ T.erase L := Finset.mem_erase.mpr ⟨Ne.symm hne,hi⟩
  rw [← Finset.prod_erase_mul _ _ hL, ← Finset.prod_erase_mul _ _ hi',hsub,one_mul,norm_inv]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)

lemma constant_pm_one (p : ℤ[X]) (hp : p.Monic)
    (hn : (p.map (ιZ ℂ)).roots.Nodup) {L : ℂ} (hL : 1 < ‖L‖)
    (hl : (p.map (ιZ ℂ)).eval L = 0)
    (hi : (p.map (ιZ ℂ)).eval L⁻¹ = 0)
    (hb : ∀ z : ℂ, (p.map (ιZ ℂ)).eval z = 0 → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) :
    p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
  classical
  let M := p.map (ιZ ℂ)
  have hm : M.Monic := hp.map _
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hneq : L ≠ L⁻¹ := by
    intro he
    have he' := congrA norm he
    rw [norm_inv] at he'
    have ho : ‖L‖⁻¹ < 1 := (invLt (normIff.mpr h0)).mpr hL
    linarith
  have mem (z : ℂ) : z ∈ M.roots.toFinset ↔ M.eval z = 0 := by simp [mem_roots hm.ne_zero,IsRoot]
  have hr := norm_prod_paired ((mem L).mpr hl) ((mem _).mpr hi) hneq h0
    (λ z hz ↦ hb z ((mem z).mp hz))
  have hprod : ‖M.roots.prod‖ = 1 := by
    have hd : (∏ z ∈ M.roots.toFinset, z) = M.roots.prod := by
      simp [prodM]
      rw [dedupSelf.mpr (show M.roots.Nodup from hn)]
    rw [← hd]
    simpa [norm_prod] using hr
  have hcoeff := (IsAlgClosed.splits M).coeff_zero_eq_prod_roots_of_monic hm
  have he := congrA norm hcoeff
  rw [normProd,hprod] at he
  have hv : ‖((p.coeff 0 : ℤ):ℂ)‖ = 1 := by simpa [M] using he
  rw [Complex.norm_intCast] at hv
  have hh : |p.coeff 0| = 1 := mod_cast hv
  exact eq_or_eq_neg_of_abs_eq hh


-- Expansion

private lemma expand_set (T : Finset ℂ) (s : ℕ → ℂ)
    (hh : act (∏ z ∈ T, (X-C z)) s = 0) :
    ∃ f : ℂ → ℂ, ∀ n, s n = ∑ z ∈ T, f z*z^n := by
  classical
  induction T using Finset.induction_on generalizing s with
  | empty =>
    have hz : s = 0 := by simpa [act] using hh
    exact ⟨λ _ ↦ 0,by simp [hz]⟩
  | @insert z T hz ih =>
    let r := act (X-C z) s
    have hr : act (∏ w ∈ T, (X-C w)) r = 0 := by
      simpa [Finset.prod_insert hz, mulC (X-C z),act_product,r] using hh
    have ⟨g,hg⟩ := ih r hr
    let g' (w : ℂ) := g w/(w-z)
    let S (n : ℕ) := ∑ w ∈ T, g' w*w^n
    have hd (n : ℕ) : S (n+1) - z*S n = r n := by
      rw [hg]
      dsimp only [S]
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply sumC rfl
      intro w hw
      have hne : w-z ≠ 0 := subNZ.mpr (λ he ↦ hz (he ▸ hw))
      dsimp only [g']
      rw [powS]
      field_simp
    have recn (n : ℕ) : s n-S n = z^n * (s 0-S 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hh := hd n
        change _ = act (X-C z) s n at hh
        rw [act_linear] at hh
        rw [pow_succ', mulA, ← ih]
        linear_combination -hh
    refine ⟨λ w ↦ if w=z then s 0-S 0 else g' w,?_⟩
    intro n
    rw [Finset.sum_insert hz]
    simp only [ite_true]
    have he : (∑ w ∈ T, (if w=z then s 0-S 0 else g' w)*w^n) = S n := by
      apply sumC rfl
      intro w hw
      rw [if_neg (λ eq : w = z => hz (eq ▸ hw))]
    rw [he,mulC]
    exact sub_eq_iff_eq_add.mp (recn n)

/-- Exact full exponential expansion; no polynomial-in-n coefficient is present. -/
lemma expand_roots (p : ℂ[X]) (hp : p.Monic) (hn : p.roots.Nodup) (s : ℕ → ℂ)
    (hh : act p s = 0) : ∃ f : ℂ → ℂ, ∀ n, s n = ∑ z ∈ p.roots.toFinset, f z*z^n := by
  apply expand_set _ s
  convert hh using 2
  have he := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  simpa [prodM, Multiset.toFinset_val, dedupSelf.mpr hn] using he.symm


-- BiExtension

lemma geometric_recurrence (p : ℤ[X]) (T : Finset ℂ) (f : ℂ → ℂ)
    (h : ∀ z ∈ T, z ≠ 0 ∧ (p.map (ιZ ℂ)).eval z = 0) (k : ℤ) :
    ∑ i ∈ p.support, (p.coeff i:ℂ) * (∑ z ∈ T, f z * z^(k+(i:ℤ))) = 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z hz
  have he := (h z hz).2
  rw [eval_eq_sum, Polynomial.sum_def, support_map_of_injective _ injZ] at he
  simp only [coeff_map,coeZ] at he
  calc
    _ = (f z*z^k) * ∑ i ∈ p.support, (p.coeff i:ℂ)*z^i := by
      rw [Finset.mul_sum]
      apply sumC rfl
      intro i _
      rw [powAdd (h z hz).1,zpow_natCast]
      ring
    _ = 0 := by rw [he,mul_zero]

lemma integer_past (p : ℤ[X]) (hp : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (s : ℤ → ℂ) (hrec : ∀ k : ℤ, ∑ i ∈ p.support, (p.coeff i:ℂ)*s (k+(i:ℤ)) = 0)
    (h : ∀ n : ℕ, ∃ j : ℤ, s (n:ℤ) = j) :
    ∀ k : ℤ, ∃ j : ℤ, s k = j := by
  classical
  let R := (ιZ ℂ).range
  have h0 : 0 ∈ p.support := mem_support_iff.mpr (by rcases hp with h|h <;> rw [h] <;> norm_num)
  have hpast : ∀ n : ℕ, ∀ k : ℤ, -(n:ℤ) ≤ k → s k ∈ R := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have ⟨j,hj⟩ := h k.toNat
      have he : (k.toNat:ℤ)=k := toN (by simpa using hk)
      exact ⟨j,by simpa [he] using hj.symm⟩
    | succ n ih =>
      intro k hk
      have hs : ∑ i ∈ p.support.erase 0, (p.coeff i:ℂ)*s (k+(i:ℤ)) ∈ R := by
        apply R.sum_mem
        intro i hi
        have hh : i ≠ 0 := (Finset.mem_erase.mp hi).1
        exact R.mul_mem ⟨p.coeff i,rfl⟩ (ih _ (by omega))
      have he := hrec k
      rw [← Finset.add_sum_erase _ _ h0] at he
      simp only [Nat.cast_zero,add_zero] at he
      rcases hp with h1|h1
      · rw [h1,Int.cast_one,one_mul] at he
        rw [eq_neg_of_add_eq_zero_left he]
        exact R.neg_mem hs
      · rw [h1,Int.cast_neg,Int.cast_one,neg_one_mul] at he
        have hval := eq_of_neg_add_eq_zero he
        rw [hval]
        exact hs
  intro k
  have ⟨j,hj⟩ := hpast (-k).toNat k (by omega)
  exact ⟨j,hj.symm⟩


-- TailForm

/-- Under the reciprocal conjugacy alternative an integral recurrent tail has a
two-sided integer extension with simple geometric modes. The index of the
extension is the original sequence index. -/
lemma two_sided {a : ℕ → ℤ} {m M : ℕ} (c : Fin m → ℚ)
    (hr : ∀ n ≥ M, (a (n+m):ℚ) = ∑ j : Fin m, c j * a (n+j))
    {A L : ℂ} {K : ℝ} (hA : A ≠ 0) (hL : 1 < ‖L‖)
    (err : ∀ n : ℕ, ‖(a n:ℂ) - A*L^n‖ ≤ K)
    (hrc : RatConj L L⁻¹)
    (pair : ∀ z : ℂ, RatConj L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) :
    ∃ N ≥ M, ∃ t : ℤ → ℤ, ∃ b d : ℂ, ∃ U : Finset ℂ, ∃ f : ℂ → ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧ (∀ n ≥ N, t (n:ℤ) = a n) ∧
      ∀ k : ℤ, (t k:ℂ)= b*L^k + d*(L⁻¹)^k + ∑ z ∈ U, f z * z^k := by
  classical
  have ⟨p,hm,hp⟩ := integral_tail c a hr
  have ⟨N,hN,q,hq⟩ := choose_tail hm hp
  have ann := λ n (hn : N ≤ n) => hp n (hN.trans hn)
  have h0 : L ≠ 0 := by intro he; norm_num [he] at hL
  have hneq : L ≠ L⁻¹ := by
    intro he
    have h' := congrA norm he
    rw [norm_inv] at h'
    have ho : ‖L‖⁻¹ < 1 := (invLt (normIff.mpr h0)).mpr hL
    linarith
  have hA' : A*L^N ≠ 0 := mul_ne_zero hA (pow_ne_zero _ h0)
  have err' (n : ℕ) : ‖suffix a N n - A*L^N*L^n‖ ≤ K := by
    simpa [suffix,pow_add,mulA] using err (N+n)
  let Q := q.map (castQC)
  have hnod : Q.roots.Nodup := hq.nodup hm ann hA' hL err' hrc pair
  have hρ : Q.eval L = 0 := leading_root hA' hL err' hq.kills
  have hroot' : Q.eval L⁻¹ = 0 := by
    have he : aeval L q = 0 := by simpa [Q,eval_map,aeval_def] using hρ
    have ⟨g,hg⟩ := minpoly.dvd ℚ L he
    have he' : aeval L⁻¹ q = 0 := by rw [hg,mapProd,hrc.aeval_eq_zero,zero_mul]
    simpa [Q,eval_map,aeval_def] using he'
  have units (z : ℂ) (hz : Q.eval z = 0) := hq.only_reciprocal_inside hm ann hA' hL err' pair hz
  have ⟨l,hl,hlq⟩ := hq.integer_model hm ann
  have hQ : Q = l.map (ιZ ℂ) := by
    dsimp [Q]
    rw [← hlq, Polynomial.map_map, show (castQC).comp (algebraMap ℤ ℚ) = ιZ ℂ from Subsingleton.elim _ _]
  have hc := constant_pm_one l hl (hQ ▸ hnod) hL (hQ ▸ hρ) (hQ ▸ hroot') (hQ ▸ units)
  let T := Q.roots.toFinset
  have hmem (z : ℂ) : z ∈ T ↔ Q.eval z = 0 := by
    simp [T,mem_roots (hq.monic.map (castQC)).ne_zero,IsRoot,Q]
  have hz0 (z : ℂ) (hz : z ∈ T) : z ≠ 0 := by
    rintro rfl
    exact hq.zero_not_root ((hmem _).mp hz)
  have ⟨g,hg⟩ := expand_roots Q (hq.monic.map _) hnod (suffix a N) hq.kills
  let S (k : ℤ) := ∑ z ∈ T, g z*z^k
  have hs (n : ℕ) : S (n:ℤ) = (a (N+n):ℂ) := by
    simpa [S,T,suffix] using (hg n).symm
  have hi := integer_past l hc S
    (geometric_recurrence l T g (λ z hz ↦ ⟨hz0 z hz,hQ ▸ (hmem z).mp hz⟩))
    (λ n ↦ ⟨a (N+n),hs n⟩)
  choose b hb using hi
  let f (z : ℂ) := g z*z^(-(N:ℤ))
  have hexp (k : ℤ) : S (k-(N:ℤ)) = ∑ z ∈ T, f z*z^k := by
    apply sumC rfl
    intro z hz
    dsimp [f]
    rw [show k-(N:ℤ) = -(N:ℤ)+k by omega,powAdd (hz0 z hz),mulA]
  have hlmem := (hmem L).mpr hρ
  have himem : L⁻¹ ∈ T.erase L := Finset.mem_erase.mpr ⟨Ne.symm hneq, (hmem _).mpr hroot'⟩
  refine ⟨N,hN,λ k ↦ b (k-(N:ℤ)),f L,f L⁻¹,(T.erase L).erase L⁻¹,f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hzi,hzl,hzt⟩ := by simpa [Finset.mem_erase,and_assoc] using hz
    exact units z ((hmem z).mp hzt) hzl hzi
  · intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := (hb (d:ℤ)).symm.trans (hs d)
    apply injZ (α:=ℂ)
    simpa using h
  · intro k
    rw [← hb, hexp, ← Finset.add_sum_erase _ _ hlmem, ← Finset.add_sum_erase _ _ himem,add_assoc]

end HarmonicSpectral

-- HarmonicBounds
namespace HarmonicBlocks

open Filter Finset Real

/-- A strict harmonic block, in absolute (already shifted) endpoint coordinates. -/
noncomputable def mass (u v : ℕ) : ℝ := ∑ j ∈ Ioc u v, (j : ℝ)⁻¹

private lemma integral_eq_log (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    (∫ x : ℝ in (u : ℝ)..v, x⁻¹) = log ((v : ℝ) / u) := by
  apply integral_inv
  rw [Set.uIcc_of_le (mod_cast huv)]
  simp only [Set.mem_Icc, not_and]
  intro h
  have : (0 : ℝ) < u := mod_cast hu
  linarith

lemma log_bounds (u v : ℕ) (hu : 0 < u) (h : u ≤ v) :
    log (((v : ℝ)+1)/(u+1)) ≤ mass u v ∧ mass u v ≤ log ((v : ℝ)/u) := by
  have huu : 0 < (u:ℝ) := mod_cast hu
  have hss := Nat.succ_le_succ h
  have lower := (inv_antitoneOn_Icc_right (show (0:ℝ) < ↑(u+1) by positivity)).integral_le_sum_Ico hss
  have ub := (inv_antitoneOn_Icc_right huu).sum_le_integral_Ico h
  rw [integral_eq_log (u+1) (v+1) (by omega) hss] at lower
  rw [integral_eq_log u v hu h] at ub
  constructor
  · simpa [mass, Ico_add_one_add_one_eq_Ioc, Nat.succ_eq_add_one] using lower
  · unfold mass
    rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' (λ j : ℕ => (j : ℝ)⁻¹) u v 1]
    exact ub

/-- The least endpoint exceeding any prescribed earlier mass always exists. -/
lemma exists_larger (u : ℕ) (hu : 0 < u) (b : ℝ) : ∃ v, u ≤ v ∧ b < mass u v := by
  have ⟨m, hm⟩ := exists_nat_gt (Real.exp b * ((u:ℝ)+1))
  let v := max u m
  have huv : u ≤ v := leMaxL _ _
  have hv : (m:ℝ) ≤ v := mod_cast (leMaxR u m)
  have hpos : (0:ℝ) < u+1 := by positivity
  have hb : Real.exp b < ((v:ℝ)+1)/(u+1) := (lt_div_iff₀ hpos).mpr (by linarith)
  exact ⟨v, huv, (Real.lt_log_iff_exp_lt (by positivity)).mpr hb |>.trans_le (log_bounds u v hu huv).1⟩

/-- Exact one-step overshoot for the least strict endpoint, uniformly in the threshold. -/
lemma overshoot (u : ℕ) (hu : 0 < u) (b : ℝ) (hb : 0 ≤ b) :
    let w := sInf {j : ℕ | b < mass u j}
    u < w ∧ b < mass u w ∧ mass u w ≤ b + (w : ℝ)⁻¹ := by
  let S : Set ℕ := {j | b < mass u j}
  have ⟨v, _, hv⟩ := exists_larger u hu b
  have hne : S.Nonempty := ⟨v,hv⟩
  let w := sInf S
  have hw : b < mass u w := Nat.sInf_mem hne
  have huw : u < w := by
    by_contra! h
    have hz : mass u w = 0 := by simp [mass, Finset.Ioc_eq_empty_of_le h]
    linarith
  change u < w ∧ b < mass u w ∧ mass u w ≤ b + (w:ℝ)⁻¹
  refine ⟨huw,hw,?_⟩
  have hprev : mass u (w-1) ≤ b := by
    by_contra! hprev
    have hs : w ≤ w-1 := Nat.sInf_le (show w-1 ∈ S from hprev)
    omega
  have hsplit : mass u w = mass u (w-1) + (w:ℝ)⁻¹ := by
    have ⟨j,hj⟩ := isSucc (show w ≠ 0 by omega)
    have huj : u ≤ j := by omega
    have hset : Ioc u (j+1) = insert (j+1) (Ioc u j) := by
      ext i
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hj]
    simp [mass, hset, addC]
  rw [hsplit]
  linarith

/-- Each block of mass above one more than doubles its shifted left endpoint. -/
lemma grows (u v : ℕ) (hu : 0 < u) (h : u ≤ v) (hb : 1 < mass u v) : 2*u < v := by
  have hlog := hb.trans_le (log_bounds u v hu h).2
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
  have hv : (0:ℝ) < v := mod_cast (show 0 < v by omega)
  have hr := he.trans ((Real.lt_log_iff_exp_lt (div_pos hv (mod_cast hu))).mp hlog)
  exact_mod_cast (lt_div_iff₀ (show (0:ℝ) < u by exact_mod_cast hu)).mp hr


-- ChainGrowth
open Filter Finset

noncomputable def block (u : ℕ → ℕ) (n : ℕ) : ℝ := mass (u n) (u (n+1))

structure Chain (u : ℕ → ℕ) : Prop where
  first_pos : 0 < u 0
  first_mass : 1 < block u 0
  next (n : ℕ) : u (n+2) = sInf {k : ℕ | block u n < mass (u (n+1)) k}

namespace Chain
variable {u : ℕ → ℕ} (h : Chain u)
include h

lemma positive_large (n : ℕ) : 0 < u n ∧ 1 < block u n := by
  induction n with
  | zero => exact ⟨h.first_pos,h.first_mass⟩
  | succ n ih =>
    have huv : u n < u (n+1) := by
      by_contra! hh
      have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh]
      linarith [ih.2]
    have hv := ih.1.trans huv
    have hs := overshoot (u (n+1)) hv (block u n) (by linarith [ih.2])
    change 0 < u (n+1) ∧ 1 < mass (u (n+1)) (u (n+2))
    rw [h.next n]
    exact ⟨hv,ih.2.trans hs.2.1⟩

lemma double_lt (n : ℕ) : 2*u n < u (n+1) := by
  have hb := h.positive_large n
  apply grows _ _ hb.1 _ hb.2
  by_contra! hh
  have hz : block u n = 0 := by simp [block,mass,Ioc_eq_empty_of_le hh.le]
  linarith [hb.2]

lemma increment (n : ℕ) : block u n < block u (n+1) ∧
    block u (n+1) ≤ block u n + (u (n+2) : ℝ)⁻¹ := by
  have hs := overshoot (u (n+1)) (h.positive_large _).1 (block u n)
    (by linarith [(h.positive_large n).2])
  change block u n < mass (u (n+1)) (u (n+2)) ∧
    mass (u (n+1)) (u (n+2)) ≤ block u n + (u (n+2) : ℝ)⁻¹
  rw [h.next n]
  exact hs.2

/-- A finite error bound, valid at every index, for the limiting block sum. -/
lemma mass_limit : ∃ B : ℝ, Tendsto (block u) atTop (nhds B) ∧
    ∀ n, block u n ≤ B ∧ B ≤ block u n + (u (n+1) : ℝ)⁻¹ := by
  let ub (n : ℕ) := block u n + (u (n+1) : ℝ)⁻¹
  have hm : Monotone (block u) := monotone_nat_of_le_succ λ n ↦ (h.increment n).1.le
  have ha : Antitone ub := by
    apply antitone_nat_of_succ_le
    intro n
    have h2 : (2:ℝ)*(u (n+1):ℝ) < u (n+2) := mod_cast h.double_lt (n+1)
    have hp : (0:ℝ) < u (n+1) := mod_cast (h.positive_large (n+1)).1
    have hq : (0:ℝ) < u (n+2) := mod_cast (h.positive_large (n+2)).1
    have hi : (2:ℝ) / (u (n+2):ℝ) ≤ 1 / (u (n+1):ℝ) :=
      (div_le_div_iff₀ hq hp).mpr (by linarith)
    dsimp [ub]
    simp only [div_eq_mul_inv,one_mul] at hi
    linarith [(h.increment n).2]
  have hlu (i j : ℕ) : block u i ≤ ub j := by
    calc
      _ ≤ block u (max i j) := hm (leMaxL _ _)
      _ ≤ ub (max i j) := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := ha (leMaxR _ _)
  have hb : BddAbove (Set.range (block u)) := ⟨ub 0, by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  exact ⟨_, tendsto_atTop_ciSup hm hb, λ n ↦ ⟨le_ciSup hb n,ciSup_le λ i ↦ hlu i n⟩⟩

end Chain
end HarmonicBlocks

-- ShiftedMass
namespace HarmonicBlocks
open Finset

def qmass (c lo hi : ℕ) : ℚ := ∑ j ∈ Ioc lo hi, 1 / ((j : ℚ) + c)

lemma cast_qmass (c lo hi : ℕ) : ((qmass c lo hi : ℚ) : ℝ) = mass (lo+c) (hi+c) := by
  unfold qmass mass
  rw [Rat.cast_sum]
  simp only [one_div]
  simp_rw [← Ico_add_one_add_one_eq_Ioc]
  convert sum_Ico_add' (λ j : ℕ => (j : ℝ)⁻¹) (lo+1) (hi+1) c using 1 <;>
    simp [addN, Nat.add_right_comm]

lemma shift_least (c lo : ℕ) (hpos : 0 < lo+c) (b : ℚ) (hb : 0 ≤ b) :
    sInf {k : ℕ | b < qmass c lo k} + c =
      sInf {j : ℕ | (b:ℝ) < mass (lo+c) j} := by
  let w := sInf {j : ℕ | (b:ℝ) < mass (lo+c) j}
  have hw := overshoot (lo+c) hpos (b:ℝ) (mod_cast hb)
  have hwc : c ≤ w := by have := hw.1; change lo+c < w at this; omega
  have hwlt : (b:ℝ) < mass (lo+c) w := hw.2.1
  have hm (k : ℕ) : b < qmass c lo k ↔ (b:ℝ) < mass (lo+c) (k+c) := by
    rw [← cast_qmass]
    exact_mod_cast Iff.rfl
  have hmem : w-c ∈ {k : ℕ | b < qmass c lo k} :=
    (hm _).mpr (by simpa [Nat.sub_add_cancel hwc] using hwlt)
  have hlow := Nat.sInf_le hmem
  have hab := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  have hup := Nat.sInf_le (s := {j : ℕ | (b:ℝ) < mass (lo+c) j}) ((hm _).mp hab)
  change _ = w
  change w ≤ _ at hup
  omega


-- RegisteredChains
private lemma qnonneg (c lo hi : ℕ) : 0 ≤ qmass c lo hi := by
  unfold qmass
  positivity

private lemma next_eq (c lo hi : ℕ) (hc : 0 < c) :
    sInf {k : ℕ | qmass c lo hi < qmass c hi k} + c =
      sInf {j : ℕ | mass (lo+c) (hi+c) < mass (hi+c) j} := by
  rw [shift_least c hi (by omega) _ (qnonneg ..),cast_qmass]

private lemma first (c : ℕ) :
    1 < mass (1+c) (sInf {k : ℕ | 1 < qmass c 1 k} + c) := by
  rw [shift_least c 1 (by omega) 1 (by norm_num)]
  simp only [Rat.cast_one]
  exact (overshoot (1+c) (by omega) 1 (by norm_num)).2.1

open OMA in
lemma registered_seven : Chain (λ n ↦ seqA (n+1)+7) := by
  let a := seqA
  refine ⟨by decide, ?_, ?_⟩
  · exact first 7
  · intro n
    exact next_eq 7 (a (n+1)) (a (n+2)) (by decide)

end HarmonicBlocks

-- ExponentialGrowth
namespace HarmonicBlocks.Chain
open Filter Real
variable {u : ℕ → ℕ} (h : HarmonicBlocks.Chain u)
include h

/-- Computable bounds on the single limiting growth factor from any consecutive endpoints. -/
lemma growth_interval : ∃ L : ℝ, 2 < L ∧ ∀ n,
    ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ) := by
  have ⟨B,_,hB⟩ := h.mass_limit
  refine ⟨exp B, ?_, ?_⟩
  · have h1 : 1 < B := (h.positive_large 0).2.trans_le (hB 0).1
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    linarith [Real.exp_lt_exp.mpr h1]
  · intro n
    let a : ℝ := u n
    let v : ℝ := u (n+1)
    have ha : 0 < a := by dsimp [a]; exact_mod_cast (h.positive_large n).1
    have hv2 : 2 < v := by
      have hd := h.double_lt n
      have hp := (h.positive_large n).1
      dsimp [v]
      exact_mod_cast (show 2 < u (n+1) by omega)
    have hv : 0 < v := by linarith
    have hn : u n ≤ u (n+1) := by have := h.double_lt n; omega
    have hlog := log_bounds _ _ (h.positive_large n).1 hn
    have hB₀ := hB n
    change log ((v+1)/(a+1)) ≤ block u n ∧ block u n ≤ log (v/a) at hlog
    change (v+1)/(a+1) ≤ exp B ∧ exp B ≤ (v+2)/a
    refine ⟨(Real.log_le_iff_le_exp (by positivity)).mp (hlog.1.trans hB₀.1),?_⟩
    have hb : B ≤ log (v/a) + v⁻¹ := hB₀.2.trans (sumLe hlog.2 (le_refl _))
    have hinv : v⁻¹ < 1 := by rw [invLt hv]; linarith
    have hx := Real.exp_bound_div_one_sub_of_interval (inv_nonneg.mpr hv.le) hinv
    have hs : 0 < 1-v⁻¹ := by linarith
    have hsq : 1/(1-v⁻¹) ≤ 1+2/v := by
      apply (divLe hs).mpr
      field_simp
      nlinarith
    calc
      exp B ≤ exp (log (v/a) + v⁻¹) := Real.exp_le_exp.mpr hb
      _ = (v/a)*exp v⁻¹ := by rw [Real.exp_add,Real.exp_log (div_pos hv ha)]
      _ ≤ (v/a)*(1+2/v) := mulL (hx.trans hsq) (by positivity)
      _ = (v+2)/a := by field_simp

/-- All endpoint values stay within two units of one positive exponential. -/
private lemma amplitude {L : ℝ} (hL : 2 < L) (hB₀ : ∀ n,
    ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ n, |(u n:ℝ) - C*L^n| ≤ 2 := by
  have hp : 0 < L := by linarith
  let lower (n : ℕ) := ((u n:ℝ)-2)/L^n
  let ub (n : ℕ) := ((u n:ℝ)+2)/L^n
  have hb (n : ℕ) : L*(u n:ℝ) ≤ (u (n+1):ℝ)+2 ∧
      (u (n+1):ℝ)+1 ≤ L*((u n:ℝ)+1) := by
    have hn : (0:ℝ) < u n := mod_cast (h.positive_large n).1
    exact ⟨(leDiv hn).mp (hB₀ n).2,
      (divLe (by positivity)).mp (hB₀ n).1⟩
  have step (n : ℕ) : lower n ≤ lower (n+1) ∧ ub (n+1) ≤ ub n := by
    dsimp [lower,ub]
    rw [powS]
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mulA, mul_right_comm _ (L^n) L]
      exact mulR₀ (by nlinarith [(hb n).1]) (by positivity)
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mulA, mul_right_comm _ (L^n) L]
      exact mulR₀ (by nlinarith [(hb n).2]) (by positivity)
  have hm := monotone_nat_of_le_succ λ n ↦ (step n).1
  have ha := antitone_nat_of_succ_le λ n ↦ (step n).2
  have hlu (i j : ℕ) : lower i ≤ ub j := calc
    _ ≤ lower (max i j) := hm (leMaxL _ _)
    _ ≤ ub (max i j) := by
      dsimp [lower,ub]; apply div_le_div_of_nonneg_right <;> first | linarith | positivity
    _ ≤ _ := ha (leMaxR _ _)
  have hbd : BddAbove (Set.range lower) := ⟨ub 0,by rintro _ ⟨i,rfl⟩; exact hlu i 0⟩
  let C := ⨆ i, lower i
  have hlo (n : ℕ) : lower n ≤ C := le_ciSup hbd n
  have hhi (n : ℕ) : C ≤ ub n := ciSup_le λ i ↦ hlu i n
  refine ⟨C,?_,?_⟩
  · have hu : 2 < u 1 := by have hd : 2*u 0 < u 1 := h.double_lt 0; have := h.first_pos; omega
    have hur : (2:ℝ) < u 1 := mod_cast hu
    exact (div_pos (sub_pos.mpr hur) (pow_pos hp 1)).trans_le (hlo 1)
  · intro n
    have hh := (divLe (pow_pos hp n)).mp (hlo n)
    have hl := (leDiv (pow_pos hp n)).mp (hhi n)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Both the certified intervals and the bounded-error model use the same growth factor. -/
lemma bounded_exponential : ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n, ((u (n+1) : ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ)) ∧
    ∀ n, |(u n:ℝ) - C*L^n| ≤ 2 := by
  have ⟨L,hL,hb⟩ := h.growth_interval
  have ⟨C,hC,herr⟩ := h.amplitude hL hb
  exact ⟨L,C,hL,hC,hb,herr⟩

end HarmonicBlocks.Chain

-- RegisteredGrowth
namespace HarmonicBlocks
open Filter

def Growth (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L C : ℝ, 2 < L ∧ 0 < C ∧
    (∀ n : ℕ, |(a (n+1):ℝ) + c - C*L^n| ≤ 2) ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (λ n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) ∧
    Tendsto (λ n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

lemma Chain.source_growth {a : ℕ → ℕ} {c : ℕ}
    (h : Chain (λ n ↦ a (n+1)+c)) : Growth a c := by
  have ⟨L,C,hL,hC,hB₀,herr⟩ := h.bounded_exponential
  simp only [addN] at hB₀ herr
  have hp : 0 < L := by linarith
  have hlim : Tendsto (λ n : ℕ => (a (n+1):ℝ)/L^n) atTop (nhds C) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (λ _ ↦ normPos _) (g := λ n : ℕ => (2+(c:ℝ))/L^n)
    · intro n
      have he := abs_le.mp (herr n)
      have hc : (0:ℝ) ≤ c := by positivity
      have ha : |(a (n+1):ℝ) - C*L^n| ≤ 2 + c := abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
      have heq : (a (n+1):ℝ)/L^n - C = ((a (n+1):ℝ)-C*L^n)/L^n := by field_simp
      rw [normAbs,heq,abs_div,absEq (pow_pos hp n)]
      exact div_le_div_of_nonneg_right ha (pow_pos hp n).le
    · exact tendsto_const_nhds.div_atTop (powTop (by linarith : 1 < L))
  refine ⟨L,C,hL,hC,herr,hB₀,hlim,?_⟩
  have hnext := (hlim.comp (tendsto_add_atTop_nat 1)).mul_const L
  have hr := hnext.div hlim hC.ne'
  have ht : C*L/C = L := by field_simp
  rw [ht] at hr
  apply hr.congr'
  filter_upwards with n
  change ((a (n+2):ℝ)/L^(n+1)*L)/((a (n+1):ℝ)/L^n) = _
  rw [powS]
  by_cases hz : (a (n+1):ℝ) = 0
  · simp [hz]
  · field_simp

end HarmonicBlocks

-- SourceExtension
namespace HarmonicSpectral
open Filter

/-- The expansion uses the source's unshifted index. In particular, its
integer continuation agrees with the original raw entries on a tail. -/
lemma two_sided_source {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a)
    (hg : HarmonicBlocks.Growth a c) {L : ℝ}
    (hlim : Tendsto (λ n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L))
    (hrc : RatConj (L:ℂ) (L:ℂ)⁻¹)
    (pair : ∀ z : ℂ, RatConj (L:ℂ) z → z ≠ (L:ℂ) → z ≠ (L:ℂ)⁻¹ → ‖z‖ = 1) :
    ∃ N : ℕ, ∃ t : ℤ → ℤ, ∃ b d : ℂ, ∃ U : Finset ℂ, ∃ f : ℂ → ℂ,
      (∀ z ∈ U, ‖z‖ = 1) ∧ (∀ n ≥ N, t (n:ℤ) = (a n:ℤ)) ∧
      ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + ∑ z ∈ U, f z*z^k := by
  have ⟨L',C,hL,hC,he,_,_,hq⟩ := hg
  have hLeq := limEq hq hlim
  subst L'
  have hpos : 0 < L := by linarith
  let A : ℂ := (C/L:ℝ)
  let K : ℝ := max (2+c:ℝ) ‖(a 0:ℂ)-A‖
  have err (n : ℕ) : ‖((a n:ℤ):ℂ)-A*(L:ℂ)^n‖ ≤ K := by
    cases n with
    | zero => simp [K]
    | succ j =>
      apply le_trans _ (leMaxL _ _)
      have hb := abs_le.mp (he j)
      have heq : (C/L)*L^(j+1)=C*L^j := by rw [powS]; field_simp
      simp only [Int.cast_natCast, A, ← Complex.ofReal_pow, ← mulR,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, normR, normAbs,heq]
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2,Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [normAbs,absEq hpos] using (show 1 < L by linarith)
  have hA : A ≠ 0 := neR.mpr (div_ne_zero hC.ne' hpos.ne')
  have ⟨d,g,M,hM⟩ := hr
  have hM' (n : ℕ) (hn : M ≤ n) :
      (((a (n+d):ℕ):ℤ):ℚ) = ∑ j : Fin d, g j * (((a (n+j):ℕ):ℤ):ℚ) := by
    simpa only [Int.cast_natCast] using hM n hn
  have ⟨N,_,hw⟩ := two_sided (a:=λ n ↦ (a n:ℤ)) g hM' hA hL' err hrc pair
  exact ⟨N,hw⟩


-- Reciprocal
open Polynomial
open scoped ComplexConjugate

private lemma reverse_at {p : ℚ[X]} {z : ℂ} (hz : z ≠ 0) :
    aeval z p.reverse = 0 ↔ aeval z⁻¹ p = 0 := by
  let : Invertible z⁻¹ := invertibleOfNonzero (invNZ hz)
  simpa [aeval_def, invOf_eq_inv] using eval₂_reverse_eq_zero_iff (castQC) z⁻¹ p

private lemma unit_conj_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hi : Complex.normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
  simp [Complex.inv_def,hi]

/-- A single unit-modulus conjugate makes the entire set of conjugates
invariant under inversion. -/
lemma paired {L w : ℂ} (hL : IsIntegral ℚ L) (hpos : L ≠ 0)
    (hw : RatConj L w) (hn : ‖w‖ = 1) :
    ∀ z : ℂ, RatConj L z → RatConj L z⁻¹ := by
  let p := minpoly ℚ L
  have hw0 : w ≠ 0 := by intro h; simp [h] at hn
  have hcon : RatConj w (conj w) :=
    isConjRoot_of_algEquiv w (Complex.conjAe.restrictScalars ℚ)
  have hw' : RatConj L w⁻¹ := by simpa only [unit_conj_inv hn] using hw.trans hcon
  have hwR : aeval w p.reverse = 0 := (reverse_at hw0).mpr hw'.aeval_eq_zero
  have ⟨q,hq⟩ := minpoly.dvd ℚ w hwR
  have hwp : minpoly ℚ w = p := hw.symm
  rw [hwp] at hq
  intro z hz
  have hz0 : z ≠ 0 := by intro hh; subst z; exact hpos (by simpa using hz)
  apply isConjRoot_of_aeval_eq_zero hL
  apply (reverse_at hz0).mp
  rw [show (minpoly ℚ L).reverse = p*q from hq, mapProd]
  exact mul_eq_zero_of_left hz.aeval_eq_zero _

/-- The actual Pisot/Salem alternatives, expressed by the moduli of every
conjugate. In the Salem case there is a unit-modulus conjugate, the reciprocal
is conjugate, and all conjugates off the two real candidates have modulus one. -/
lemma dichotomy {L : ℂ} (hi : IsIntegral ℚ L) (hL : 1 < ‖L‖)
    (bound : ∀ z : ℂ, RatConj L z → z ≠ L → ‖z‖ ≤ 1) :
    (∀ z : ℂ, RatConj L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, RatConj L w ∧ ‖w‖ = 1) ∧ RatConj L L⁻¹ ∧
      ∀ z : ℂ, RatConj L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1) := by
  by_cases h : ∃ w : ℂ, RatConj L w ∧ ‖w‖ = 1
  · have ⟨w,hw,hn⟩ := h
    have hL0 : L ≠ 0 := by intro hz; norm_num [hz] at hL
    have invs := paired hi hL0 hw hn
    refine Or.inr ⟨⟨w,hw,hn⟩,invs L IsConjRoot.refl,?_⟩
    intro z hz ha hb
    have hz0 : z ≠ 0 := by intro he; subst z; exact hL0 (by simpa using hz)
    have hneq : z⁻¹ ≠ L := by intro e; apply hb; rw [← e,inv_inv]
    have hbound := bound _ (invs z hz) hneq
    rw [norm_inv] at hbound
    exact (bound z hz ha).antisymm ((inv_le_one₀ (normIff.mpr hz0)).mp hbound)
  · exact Or.inl λ z hz hn ↦ lt_of_le_of_ne (bound z hz hn) (λ he ↦ h ⟨z,hz,he⟩)


-- CanonicalDichotomy

def Alternatives (L : ℂ) : Prop :=
  (∀ z : ℂ, RatConj L z → z ≠ L → ‖z‖ < 1) ∨
    ((∃ w : ℂ, RatConj L w ∧ ‖w‖ = 1) ∧ RatConj L L⁻¹ ∧
      ∀ z : ℂ, RatConj L z → z ≠ L → z ≠ L⁻¹ → ‖z‖ = 1)

/-- The ratio is the original consecutive-term limit. The same witness obeys all
finite shifted endpoint intervals, and the alternatives use actual Q-conjugacy. -/
def SourceAlternatives (a : ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ L : ℝ, 2 < L ∧
    (∀ n : ℕ, ((a (n+2):ℝ)+c+1)/((a (n+1):ℝ)+c+1) ≤ L ∧
      L ≤ ((a (n+2):ℝ)+c+2)/((a (n+1):ℝ)+c)) ∧
    Tendsto (λ n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L) ∧
    IsIntegral ℤ (L:ℂ) ∧ Alternatives L

lemma of_growth {a : ℕ → ℕ} {c : ℕ} (hr : Eventual a) (hg : HarmonicBlocks.Growth a c) :
    SourceAlternatives a c := by
  have ⟨L,C,hL,hC,he,hi,_,hq⟩ := hg
  have hpos : 0 < L := by linarith
  have hh (n : ℕ) (hn : 1 ≤ n) :
      ‖(a n : ℂ)-((C/L:ℝ):ℂ)*(L:ℂ)^n‖ ≤ 2+c := by
    obtain ⟨j,rfl⟩ := isSucc (show n ≠ 0 by omega)
    have hbound := abs_le.mp (he j)
    have heq : (C/L)*L^(j+1)=C*L^j := by rw [powS]; field_simp
    rw [← Complex.ofReal_pow, ← mulR, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, normR, normAbs,heq]
    exact abs_le.mpr ⟨by linarith [hbound.1], by linarith [hbound.2, Nat.cast_nonneg (α:=ℝ) c]⟩
  have hL' : 1 < ‖(L:ℂ)‖ := by simpa [normAbs,absEq hpos] using (show 1 < L by linarith)
  have hc' : ((C/L:ℝ):ℂ) ≠ 0 := neR.mpr (div_ne_zero hC.ne' hpos.ne')
  have ⟨hint,hb⟩ := spectrum hr hc' hL' hh
  exact ⟨L,hL,hi,hq,hint,dichotomy (hint.tower_top : IsIntegral ℚ (L:ℂ)) hL' hb⟩


-- UnitReturns
open Filter Topology

/-- The same unbounded times return all coordinates of a finite torus near one. -/
lemma torus_return {ι : Type*} [Fintype ι] (p : ι → Circle) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ i, Tendsto (λ k ↦ (p i)^d k) atTop (𝓝 1) := by
  have ⟨y,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (λ n : ℕ => λ i ↦ (p i)^n)
  let d (k : ℕ) := φ (k+k)-φ k
  have hd (k : ℕ) : k ≤ d k := by have := hφ.add_le_nat k k; dsimp [d]; omega
  refine ⟨d,tendsto_atTop_mono hd tendsto_id,?_⟩
  intro i
  have hi := tendsto_pi_nhds.mp ht i
  have h2 : Tendsto (λ k : ℕ => k+k) atTop atTop :=
    tendsto_atTop_mono (λ k ↦ Nat.le_add_right k k) tendsto_id
  have hz := (hi.comp h2).mul hi.inv
  simpa [d,pow_sub _ (hφ.monotone (Nat.le_add_right _ _)),Function.comp_def] using hz

noncomputable def unitSum (T : Finset ℂ) (f : ℂ → ℂ) (j : ℤ) : ℂ := ∑ z ∈ T, f z*z^j

/-- Every two-sided mode value is a subsequential limit at arbitrarily late times. -/
lemma unit_sum_return (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1) (j : ℤ) :
    ∃ m : ℕ → ℤ, Tendsto m atTop atTop ∧
      Tendsto (λ k ↦ unitSum T f (m k)) atTop (𝓝 (unitSum T f j)) := by
  classical
  let p (i : T) : Circle := ⟨i.1,by change dist i.1 0 = 1; simpa using hu i.1 i.2⟩
  have ⟨d,hd,hp⟩ := torus_return p
  let m (k : ℕ) := j+(d k:ℤ)
  refine ⟨m,tendsto_atTop_add_const_left _ j (tendsto_natCast_atTop_atTop.comp hd),?_⟩
  apply tendsto_finsetSum
  intro z hz
  have hc := (continuous_subtype_val.tendsto (1:Circle)).comp (hp ⟨z,hz⟩)
  change Tendsto (λ k ↦ ((p ⟨z,hz⟩ ^ d k : Circle) : ℂ)) atTop (𝓝 (1:ℂ)) at hc
  have hh : Tendsto (λ k ↦ z^(d k)) atTop (𝓝 (1:ℂ)) := by
    exact hc.congr' (Filter.Eventually.of_forall λ k ↦ Circle.coe_pow (p ⟨z,hz⟩) (d k))
  have hn : z ≠ 0 := by intro h; simpa [h] using hu z hz
  have hm := hh.const_mul (f z*z^j)
  simpa [m,powAdd hn,mulA] using hm

/-- If an error decays at +infinity, asymptotic real bounds constrain every unit-mode value,
including negative integer times. -/
lemma unit_sum_bounds (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (bias : ℝ) (e : ℤ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      -ε ≤ bias+(unitSum T f k).re+e k ∧ bias+(unitSum T f k).re+e k ≤ 1+ε)
    (j : ℤ) : 0 ≤ bias+(unitSum T f j).re ∧ bias+(unitSum T f j).re ≤ 1 := by
  have ⟨m,hm,hr⟩ := unit_sum_return T f hu j
  have hh : Tendsto (λ n ↦ bias+(unitSum T f (m n)).re+e (m n)) atTop
      (𝓝 (bias+(unitSum T f j).re)) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.continuousAt.tendsto.comp hr).const_add bias).add (he.comp hm)
  have hb (ε : ℝ) (hε : 0 < ε) : -ε ≤ bias+(unitSum T f j).re ∧ bias+(unitSum T f j).re ≤ 1+ε := by
    have ht := hm.eventually (h ε hε)
    exact ⟨ge_of_tendsto hh (ht.mono λ _ hv ↦ hv.1),le_of_tendsto hh (ht.mono λ _ hv ↦ hv.2)⟩
  constructor
  · by_contra! hn
    have h' := (hb (-(bias+(unitSum T f j).re)/2) (by linarith)).1
    linarith
  · by_contra! hn
    have h' := (hb ((bias+(unitSum T f j).re-1)/2) (by linarith)).2
    linarith

end HarmonicSpectral

-- CenteredBlocks
namespace HarmonicBlocks
open Finset Real

private lemma centered_step (s : ℝ) (hs : 1 ≤ s) :
    let j := s+1
    let d := log (2*j+1) - log (2*s+1) - 1/j
    0 ≤ d ∧ d ≤ 1/s^2 - 1/j^2 := by
  let j := s+1
  let x := 1/(2*j)
  have hj : 1 < j := by dsimp [j]; linarith
  have hjp : 0 < j := by linarith
  have hs' : 0 < s := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hh0 := Real.sum_range_le_log_div hx.le hx1 1
  have hh1 := Real.log_div_le_sum_range_add hx.le hx1 1
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero,
    div_one, Nat.reduceAdd, Nat.reduceMul] at hh0 hh1
  have hex : (1+x)/(1-x) = (2*j+1)/(2*s+1) := by
    apply (div_eq_div_iff (subNZ.mpr hx1.ne') (by positivity)).mpr
    dsimp [x,j]
    field_simp
    ring
  rw [hex,Real.log_div (by positivity) (by positivity)] at hh0 hh1
  change 0 ≤ log (2*j+1)-log (2*s+1)-1/j ∧ _ ≤ _
  have hxj : 2*x = 1/j := by dsimp [x]; ring
  have hRem : 2*(x^3/(1-x^2)) ≤ 1/s^2-1/j^2 := by
    dsimp [x,j]
    have hD : 0 < 1-(1/(2*(s+1)))^2 := by change 0 < 1-x^2; nlinarith [mul_pos hx (sub_pos.mpr hx1)]
    field_simp
    apply (divLe (by nlinarith [sq_nonneg s] : 0 < 2^2*(s+1)^2-1)).mpr
    nlinarith [sq_nonneg s, pow_nonneg hs'.le 3, pow_nonneg hs'.le 4]
  constructor <;> linarith

lemma centered_block (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    let d := log (2*(v:ℝ)+1)-log (2*(u:ℝ)+1)-mass u v
    0 ≤ d ∧ d ≤ 1/(u:ℝ)^2 - 1/(v:ℝ)^2 := by
  induction v, huv using Nat.le_induction with
  | base => simp [mass]
  | succ v huv ih =>
    have hv : 1 ≤ (v:ℝ) := mod_cast (show 1 ≤ v by omega)
    have hs := centered_step (v:ℝ) hv
    have hset : Ioc u (v+1) = insert (v+1) (Ioc u v) := by
      ext i
      simp only [mem_Ioc,mem_insert]; omega
    have hh : mass u (v+1) = mass u v + 1/((v:ℝ)+1) := by
      simp [mass,hset,one_div,addC]
    dsimp only at ih hs ⊢
    rw [hh,Nat.cast_add_one]
    constructor <;> linarith [hs.1,hs.2,ih.1,ih.2]


-- EndpointSigns
open Real Finset

private lemma log_separates {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hc : p < (p-q)*s) : 1/s < log (p/q) := by
  have hi : 1/s < 1-q/p := by
    apply (div_lt_iff₀ hs).mpr
    have he : (1-q/p)*s = ((p-q)*s)/p := by field_simp
    rw [he]
    apply (lt_div_iff₀ hp).mpr
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hh
  rw [Real.log_div hp.ne' hq.ne']
  linarith

def prodOuter (u w : ℕ) := (2*w+1)*(2*u+1)
def prodMiddle (v : ℕ) := (2*v+1)^2

/-- A true test implies strict increase; the opposite test implies strict decrease. -/
lemma compare_blocks (u v w : ℕ) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) :
    let p := prodOuter u w
    let q := prodMiddle v
    ((q*u^2+p < p*u^2) → mass u v < mass v w) ∧
      ((p*u^2+q < q*u^2) → mass v w < mass u v) := by
  dsimp only
  let p : ℝ := prodOuter u w
  let q : ℝ := prodMiddle v
  let s : ℝ := (u:ℝ)^2
  have hu' : (0:ℝ) < u := mod_cast hu
  have hv' : (0:ℝ) < v := mod_cast hu.trans_le huv
  have hp : 0 < p := by dsimp [p,prodOuter]; positivity
  have hq : 0 < q := by dsimp [q,prodMiddle]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hlog : log (p/q) =
      (log (2*(w:ℝ)+1)-log (2*(v:ℝ)+1)) -
      (log (2*(v:ℝ)+1)-log (2*(u:ℝ)+1)) := by
    dsimp [p,q,prodOuter,prodMiddle]
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have ha := centered_block u v hu huv
  have hb := centered_block v w (hu.trans_le huv) hvw
  dsimp only at ha hb
  have hrec : 1/(v:ℝ)^2 ≤ 1/(u:ℝ)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hw0 : 0 ≤ 1/(w:ℝ)^2 := by positivity
  constructor
  · intro h
    have hc : q*s+p < p*s := by dsimp [p,q,s]; exact_mod_cast h
    have hh := log_separates hp hq hs (by linarith)
    rw [hlog] at hh
    dsimp [s] at hh
    linarith [ha.1,hb.2]
  · intro h
    have hc : p*s+q < q*s := by dsimp [p,q,s]; exact_mod_cast h
    have hh := log_separates hq hp hs (by linarith)
    rw [show q/p = (p/q)⁻¹ by simp, Real.log_inv, hlog] at hh
    dsimp [s] at hh
    linarith [hb.1,ha.2,show 0 ≤ 1/(v:ℝ)^2 by positivity]


-- EndpointReplay
open Finset
private lemma mass_mono (v : ℕ) {j k : ℕ} (hj : j ≤ k) : mass v j ≤ mass v k := by
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ioc_subset_Ioc_right hj
  · intros; positivity

lemma Chain.next_of_test {u : ℕ → ℕ} (h : Chain u) (n v w z : ℕ)
    (huv : u n = v) (huw : u (n+1) = w) (hz : 0 < z)
    (hs : mass v w < mass w z) (hp : mass w (z-1) ≤ mass v w) : u (n+2) = z := by
  rw [h.next,block,huv,huw]
  let S := {k : ℕ | mass v w < mass w k}
  have hm : z ∈ S := hs
  have hle := Nat.sInf_le hm
  have hmem := Nat.sInf_mem (Set.nonempty_of_mem hm)
  change mass v w < mass w (sInf S) at hmem
  change sInf S = z
  by_contra! hne
  have hl := mass_mono w (show sInf S ≤ z-1 by omega)
  linarith

def checkStep (v w z : ℕ) : Bool :=
  decide (0 < v ∧ v ≤ w ∧ w < z ∧
    prodMiddle w*v^2+prodOuter v z < prodOuter v z*v^2 ∧
    prodOuter v (z-1)*v^2+prodMiddle w < prodMiddle w*v^2)

lemma Chain.checked_step {u : ℕ → ℕ} (h : Chain u) {n v w z : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) (hc : checkStep v w z = true) : u (n+2) = z := by
  simp only [checkStep,decide_eq_true_eq] at hc
  have ⟨hp,hle,hlt,hs,hh⟩ := hc
  apply h.next_of_test n v w z hv hw (by omega)
  · exact (compare_blocks v w z hp hle hlt.le).1 hs
  · exact ((compare_blocks v w (z-1) hp hle (by omega)).2 hh).le

lemma Chain.rational_step {u : ℕ → ℕ} (h : Chain u) {n v w z : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) (hz : 0 < z)
    (hi : qmass 0 v w < qmass 0 w z) (lo : qmass 0 w (z-1) ≤ qmass 0 v w) : u (n+2) = z := by
  apply h.next_of_test n v w z hv hw hz
  · change mass (v+0) (w+0) < mass (w+0) (z+0)
    rw [←cast_qmass,←cast_qmass]; exact_mod_cast hi
  · change mass (w+0) ((z-1)+0) ≤ mass (v+0) (w+0)
    rw [←cast_qmass,←cast_qmass]; exact_mod_cast lo

/-- The centered quadratic estimate proposes the next endpoint. Each accepted step
carries both harmonic comparisons, independently of how the candidate was selected. -/
def predict (v w : ℕ) : ℕ := ((2*w+1)^2-(2*v+1))/(2*(2*v+1))+1

def advance (v w : ℕ) : Option ℕ :=
  let z := predict v w
  if checkStep v w z then some z else
  if checkStep v w (z+1) then some (z+1) else
  if checkStep v w (z-1) then some (z-1) else none

def replayN : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, v, w => some (v,w)
  | k+1, v, w => (advance v w).bind (λ z ↦ replayN k w z)

private lemma advance_ok {v w z : ℕ} (ht : advance v w = some z) : checkStep v w z = true := by
  simp only [advance] at ht
  split at ht <;> rename_i h
  · simpa using Option.some.inj ht ▸ h
  · split at ht <;> rename_i h'
    · simpa using Option.some.inj ht ▸ h'
    · split at ht <;> rename_i h''
      · simpa using Option.some.inj ht ▸ h''
      · contradiction

lemma Chain.replayN_sound {u : ℕ → ℕ} (h : Chain u) (k : ℕ) {n v w : ℕ}
    (hv : u n = v) (hw : u (n+1) = w) {final : ℕ × ℕ} (hc : replayN k v w = some final) :
    (u (n+k),u (n+k+1)) = final := by
  induction k generalizing n v w with
  | zero => simpa [replayN,hv,hw] using hc
  | succ k ih =>
    cases he : advance v w with
    | none => simp [replayN,he] at hc
    | some z =>
      have hn := h.checked_step hv hw (advance_ok he)
      have ht : replayN k w z = some final := by simpa [replayN,he] using hc
      simpa [Nat.add_comm,Nat.add_left_comm,assocN] using ih (n:=n+1) hw hn ht

lemma first_least_eq (c k : ℕ) (hk : 0 < k) (hi : 1 < qmass c 1 k)
    (lo : qmass c 1 (k-1) ≤ 1) : sInf {j : ℕ | 1 < qmass c 1 j} = k := by
  let S := {j : ℕ | 1 < qmass c 1 j}
  have hmem : k ∈ S := hi
  have hs := Nat.sInf_le hmem
  have hspec := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  change sInf S = k
  by_contra! hne
  have hx : sInf S + c ≤ k-1+c := by omega
  have hh := mass_mono (1+c) hx
  rw [←cast_qmass,←cast_qmass] at hh
  have hq : qmass c 1 (sInf S) ≤ qmass c 1 (k-1) := mod_cast hh
  exact (not_lt_of_ge (hq.trans lo)) hspec


-- Backward

/-- The second difference with a root of multiplicity two at the growth ratio. -/
def delta (L : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  s (n+2) - 2*L*s (n+1) + L^2*s n

/-- Any unit-spaced extension with Boyd's asymptotic error equation agrees with the
original sequence back to its first index, as soon as it agrees on an infinite tail. -/
lemma extend_backwards (L : ℝ) (hL : 27/10 ≤ L)
    (s t r v : ℕ → ℝ)
    (hs : ∀ n, -(1/4) ≤ delta L s n ∧ delta L s n ≤ 5/4)
    (ht : ∀ n, delta L t n = r n + v n)
    (hr : ∀ n, r n = L * r (n+1))
    (hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (hgap : ∀ n, ∃ z : ℤ, t n - s n = z)
    (N : ℕ) (hN : ∀ n, N ≤ n → t n = s n) : ∀ n, t n = s n := by
  have hLp : 0 < L := by linarith
  have hsep : 5/4 * (1+L) < L^2 := by
    nlinarith [prodPos (show 0 ≤ L-27/10 by linarith) (show 0 ≤ L+1 by linarith)]
  have byDistance : ∀ k n : ℕ, N ≤ n+k → t n = s n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact hN n (by omega)
    | succ k ih =>
      intro n hn
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      have h3 := ih (n+3) (by omega)
      have hNext : delta L t (n+1) = delta L s (n+1) := by
        unfold delta
        simpa only [assocN] using congrArg₂ (· + ·)
          (congrArg₂ (· - ·) h3 (congrA (λ x ↦ 2*L*x) h2))
          (congrA (λ x ↦ L^2*x) h1)
      have hRel : delta L t n - delta L s n = L^2*(t n - s n) := by
        unfold delta
        rw [h1, h2]
        ring
      have Rlo : -(5/4) ≤ r (n+1) := by linarith [(hs (n+1)).1,(hv (n+1)).2,ht (n+1)]
      have Rhi : r (n+1) ≤ 5/4 := by linarith [(hs (n+1)).2,(hv (n+1)).1,ht (n+1)]
      have slo := mulL Rlo hLp.le
      have shi := mulL Rhi hLp.le
      have hi : L^2*(t n-s n) < L^2 := by linarith [(hr n),(ht n),(hv n).2,(hs n).1]
      have lo : -(L^2) < L^2*(t n-s n) := by linarith [(hr n),(ht n),(hv n).1,(hs n).2]
      have Lpos : 0 < L^2 := sq_pos_of_pos hLp
      have ⟨z,hz⟩ := hgap n
      rw [hz] at hi lo
      have zu : (z : ℝ) < 1 := by
        apply (mul_lt_mul_iff_right₀ Lpos).mp
        simpa using hi
      have zl : (-1 : ℝ) < z := by
        apply (mul_lt_mul_iff_right₀ Lpos).mp
        simpa using lo
      have zi : z < 1 := mod_cast zu
      have zj : -1 < z := mod_cast zl
      have : z = 0 := by omega
      rw [this] at hz
      simpa using sub_eq_zero.mp (by simpa using hz : t n - s n = 0)
  intro n
  exact byDistance N n (by omega)


-- Curvature

noncomputable def center (j : ℕ) : ℝ := j + 1/2

private lemma Chain.product_bounds {u : ℕ → ℕ} (h : Chain u) (n : ℕ) :
    let a := u n
    let b := u (n+1)
    let d := u (n+2)
    prodMiddle b*a^2 ≤ prodOuter a d*a^2+prodMiddle b ∧
    prodOuter a (d-1)*a^2 ≤ prodMiddle b*a^2+prodOuter a (d-1) := by
  dsimp only
  let a := u n
  let b := u (n+1)
  let d := u (n+2)
  have ha : 0 < a := (h.positive_large _).1
  have hab : a ≤ b := by have : 2*a < b := h.double_lt n; omega
  have hbd : b < d := by have : 2*b < d := h.double_lt (n+1); omega
  have hpos : mass a b < mass b d := (h.increment n).1
  have hlow : mass b (d-1) ≤ mass a b := by
    by_contra! hh
    have hx := Nat.sInf_le (s:={j : ℕ | block u n < mass b j}) hh
    have hd : d = sInf {j : ℕ | block u n < mass b j} := h.next n
    omega
  constructor
  · by_contra! hf
    exact (not_lt_of_ge hpos.le) ((compare_blocks a b d ha hab hbd.le).2 hf)
  · by_contra! hf
    exact (not_lt_of_ge hlow) ((compare_blocks a b (d-1) ha hab (by omega)).1 hf)

lemma Chain.curvature_bounds {u : ℕ → ℕ} (h : Chain u) (n : ℕ) (L : ℝ)
    (hL3 : L ≤ 3)
    (hband : ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    (hsize : 3 ≤ u n) :
    -(16/(u n:ℝ)) ≤ delta L (λ i ↦ center (u i)) n ∧
      delta L (λ i ↦ center (u i)) n ≤ 1 + 41/(u n:ℝ) := by
  let a : ℝ := u n
  let x := center (u n)
  let y := center (u (n+1))
  let z := center (u (n+2))
  have ha : 3 ≤ a := by dsimp [a]; exact_mod_cast hsize
  have hp : 0 < a := by linarith
  have hxx : x = a+1/2 := rfl
  have hx : 0 < x := by linarith
  have hy : 0 < y := by dsimp [y,center]; positivity
  have hd : 1 ≤ u (n+2) := (h.positive_large _).1
  have hp_bounds := h.product_bounds n
  dsimp only at hp_bounds
  have pp (k : ℕ) : (prodOuter (u n) k : ℝ) = 4*x*center k := by
    simp [prodOuter,x,center]; ring
  have pq : (prodMiddle (u (n+1)) : ℝ) = 4*y^2 := by
    simp [prodMiddle,y,center]; ring
  have pz : center (u (n+2)-1) = z-1 := by simp [z,center,Nat.cast_sub hd]; ring
  have hl0 : (prodMiddle (u (n+1)):ℝ)*a^2 ≤
      (prodOuter (u n) (u (n+2)):ℝ)*a^2 + (prodMiddle (u (n+1)):ℝ) := by
    dsimp [a]; exact_mod_cast hp_bounds.1
  have hu0 : (prodOuter (u n) (u (n+2)-1):ℝ)*a^2 ≤
      (prodMiddle (u (n+1)):ℝ)*a^2 + (prodOuter (u n) (u (n+2)-1):ℝ) := by
    dsimp [a]; exact_mod_cast hp_bounds.2
  rw [pq,pp] at hl0
  rw [pq,pp,pz] at hu0
  change _ ≤ 4*x*z*a^2 + _ at hl0
  have hab1 := (divLe (by positivity)).mp hband.1
  have hab2 := (leDiv (show (0:ℝ)<u n from hp)).mp hband.2
  have he1 : -(3:ℝ) ≤ y - L*x := by
    dsimp [x,y,center]
    linarith
  have he2 : y - L*x ≤ 3 := by
    dsimp [x,y,center]
    linarith
  have hy4 : y ≤ 4*a := by
    have h1 : y ≤ L*(a+1)+(-1/2) := by dsimp [a,y,center]; linarith
    have hh := mulR₀ hL3 (show 0 ≤ a+1 by linarith)
    linarith
  have hysq := mul_le_mul hy4 hy4 hy.le (by linarith : 0 ≤ 4*a)
  let Q := y^2/x
  have hQ : Q*x = y^2 := div_mul_cancel₀ _ hx.ne'
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ16 : Q ≤ 16*a := by
    apply (divLe hx).mpr
    nlinarith
  have hpos : 0 < a^2 := by positivity
  have hl : Q*(a^2-1) ≤ z*a^2 := by
    apply (mulIff hx).mp
    nlinarith only [hl0, congrA (λ t ↦ t*(a^2-1)) hQ,hQ]
  have hh : (z-1)*(a^2-1) ≤ Q*a^2 := by
    apply (mulIff hx).mp
    nlinarith only [hu0,congrA (λ t ↦ t*a^2) hQ]
  have hlz : -(16/a) ≤ z-Q := by
    apply (mulIff hpos).mp
    have heq : a^2 * -(16/a) = -16*a := by field_simp
    rw [heq]
    nlinarith only [hl,hQ16]
  have huz : z-Q ≤ 1+32/a := by
    have hP : 0 < a^2-1 := by nlinarith
    apply (mulIff hP).mp
    have heq : (a^2-1)*(1+32/a) = (a^2-1)+32*a-32/a := by field_simp; ring
    rw [heq]
    have hh32 : 32/a ≤ 16*a := by apply (divLe hp).mpr; nlinarith
    nlinarith only [hh,hQ16,hh32]
  have hdlt : delta L (λ i ↦ center (u i)) n = z-Q + (y-L*x)^2/x := by
    change z-2*L*y+L^2*x = z-y^2/x+(y-L*x)^2/x
    field_simp; ring
  have herr0 : 0 ≤ (y-L*x)^2/x := by positivity
  have herr : (y-L*x)^2/x ≤ 9/a := by
    apply (div_le_div_iff₀ hx hp).mpr
    have hsq : (y-L*x)^2 ≤ 9 := by nlinarith only [prodPos (by linarith : 0 ≤ 3+(y-L*x)) (by linarith : 0 ≤ 3-(y-L*x))]
    nlinarith [mulR₀ hsq hp.le]
  rw [hdlt]
  change -(16/a) ≤ _ ∧ _ ≤ 1+41/a
  constructor
  · linarith
  · have hs : 41/a = 32/a+9/a := by ring
    linarith

lemma Chain.grows_with_index {u : ℕ → ℕ} (h : Chain u) (n : ℕ) : n < u n := by
  induction n with
  | zero => exact h.first_pos
  | succ n ih => have hd := h.double_lt n; omega

/-- The tail errors tend to zero on both sides of the permitted interval. -/
lemma Chain.curvature_eventually {u : ℕ → ℕ} (h : Chain u) {L : ℝ} (hL3 : L ≤ 3)
    (hband : ∀ n, ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, -ε ≤ delta L (λ i ↦ center (u i)) n ∧
      delta L (λ i ↦ center (u i)) n ≤ 1 + ε := by
  have ⟨N,hN⟩ := exists_nat_gt (41/ε)
  filter_upwards [Filter.eventually_ge_atTop (max 3 N)] with n hn
  have hu := h.grows_with_index n
  have hx : (N:ℝ) ≤ u n := mod_cast (show N ≤ u n by omega)
  have hp : (0:ℝ) < u n := mod_cast (h.positive_large n).1
  have hh : 41/(u n:ℝ) ≤ ε := (divLe hp).mpr (by
    have := (div_lt_iff₀ hε).mp (hN.trans_le hx); linarith)
  have hd := h.curvature_bounds n L hL3 (hband n) (by omega)
  have he : 16/(u n:ℝ) ≤ 41/(u n:ℝ) := by gcongr; norm_num
  constructor <;> linarith [hd.1,hd.2]

lemma Chain.curvature_late {u : ℕ → ℕ} (h : Chain u) {L : ℝ} (hL3 : L ≤ 3)
    (hband : ∀ n, ((u (n+1):ℝ)+1)/((u n:ℝ)+1) ≤ L ∧ L ≤ ((u (n+1):ℝ)+2)/(u n:ℝ))
    {n : ℕ} (hs : 164 ≤ u n) :
    -(1/4) ≤ delta L (λ i ↦ center (u i)) n ∧ delta L (λ i ↦ center (u i)) n ≤ 5/4 := by
  have hd := h.curvature_bounds n L hL3 (hband n) (by omega)
  have hp : (0:ℝ) < u n := mod_cast (h.positive_large n).1
  have hs' : (164:ℝ) ≤ u n := mod_cast hs
  have he : 41/(u n:ℝ) ≤ 1/4 := (divLe hp).mpr (by linarith)
  have he' : 16/(u n:ℝ) ≤ 41/(u n:ℝ) := by gcongr; norm_num
  constructor <;> linarith [hd.1,hd.2]

lemma delta_window {x y z L lo hi : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlo : 0 ≤ lo)
    (h1 : lo ≤ L) (h2 : L ≤ hi) (hl : -(1/4) ≤ z-2*hi*y+lo^2*x)
    (hh : z-2*lo*y+hi^2*x ≤ 5/4) :
    -(1/4) ≤ z-2*L*y+L^2*x ∧ z-2*L*y+L^2*x ≤ 5/4 := by
  have hp : 0 ≤ L := hlo.trans h1
  have a := mulR₀ (powLe hlo h1 2) hx
  have b := mulR₀ (powLe hp h2 2) hx
  have c := mulR₀ h1 hy
  have d := mulR₀ h2 hy
  constructor <;> linarith


-- BackwardTest

def stencil (L a b c d : ℝ) : ℝ := (c-2*L*b+L^2*a) - L*(d-2*L*c+L^2*b)

lemma stencil_necessary {L a b c d r r' : ℝ} (hL : 0 ≤ L) (hr : r=L*r')
    (h0 : 0 ≤ c-2*L*b+L^2*a-r ∧ c-2*L*b+L^2*a-r ≤ 1)
    (h1 : 0 ≤ d-2*L*c+L^2*b-r' ∧ d-2*L*c+L^2*b-r' ≤ 1) :
    -L ≤ stencil L a b c d ∧ stencil L a b c d ≤ 1 := by
  have ha := prodPos hL h1.1
  have hb := mulL h1.2 hL
  unfold stencil
  constructor <;> nlinarith only [ha,hb,h0.1,h0.2,hr]

private lemma stencil_mono (L b c d : ℝ) : Monotone (λ a ↦ stencil L a b c d) := by
  intro a a' haa
  unfold stencil
  linarith [mulL haa (sq_nonneg L)]

lemma predecessor {L b c d : ℝ} {z low high : ℤ}
    (hg : -L ≤ stencil L ((z:ℝ)+1/2) b c d ∧ stencil L ((z:ℝ)+1/2) b c d ≤ 1)
    (hl : stencil L ((low:ℝ)-1+1/2) b c d < -L)
    (hh : 1 < stencil L ((high:ℝ)+1+1/2) b c d) : low ≤ z ∧ z ≤ high := by
  constructor
  · by_contra! he
    have hz : (z:ℝ) ≤ (low:ℝ)-1 := mod_cast (show z ≤ low-1 by omega)
    have h := stencil_mono L b c d (show (z:ℝ)+1/2 ≤ (low:ℝ)-1+1/2 by linarith)
    linarith [hg.1]
  · by_contra! he
    have hz : (high:ℝ)+1 ≤ (z:ℝ) := mod_cast (show high+1 ≤ z by omega)
    have h := stencil_mono L b c d (show (high:ℝ)+1+1/2 ≤ (z:ℝ)+1/2 by linarith)
    linarith [hg.2]

/-- A continuation matches the first three actual terms and obeys a necessary
inequality for the proposed backward model at every integer. -/
def Continuation (a : ℕ → ℕ) (c : ℕ) (L : ℝ) : Prop :=
  ∃ t : ℤ → ℝ, (∀ i, ∃ z : ℤ, t i = (z:ℝ)+1/2) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → t (i:ℤ) = center (a i+c)) ∧
    ∀ i : ℤ, -L ≤ stencil L (t i) (t (i+1)) (t (i+2)) (t (i+3)) ∧
      stencil L (t i) (t (i+1)) (t (i+2)) (t (i+3)) ≤ 1

end HarmonicBlocks

-- ModeFilter
namespace HarmonicSpectral
open Filter Topology Finset
open HarmonicBlocks

def dz (L : ℝ) (t : ℤ → ℝ) (k : ℤ) := t (k+2) - 2*L*t (k+1) + L^2*t k

private lemma unit_filter (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (L : ℂ) (k : ℤ) : unitSum T f (k+2) - 2*L*unitSum T f (k+1)+L^2*unitSum T f k =
      unitSum T (λ z ↦ f z*(z-L)^2) k := by
  unfold unitSum
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have h0 : z ≠ 0 := by intro h; simpa [h] using hu z hz
  rw [powAdd h0,powAdd h0]
  norm_num
  ring

lemma modes_filtered {t : ℤ → ℤ} {L : ℝ} (hL : 1 < L) (shift : ℝ)
    (b d : ℂ) (T : Finset ℂ) (f : ℂ → ℂ) (hu : ∀ z ∈ T, ‖z‖ = 1)
    (he : ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + unitSum T f k) :
    ∃ R B : ℝ, ∃ g : ℂ → ℂ, ∀ k : ℤ,
      dz L (λ i ↦ (t i:ℝ)+shift) k = R*(L⁻¹)^k + B + (unitSum T g k).re := by
  let l : ℂ := L
  have hp : 0 < L := by linarith
  have h0 : l ≠ 0 := neR.mpr hp.ne'
  let d' := d*(l⁻¹-l)^2
  let g (z : ℂ) := f z*(z-l)^2
  refine ⟨d'.re,shift*(1-L)^2,g,?_⟩
  intro k
  have ht : (t (k+2):ℂ) - 2*l*(t (k+1):ℂ) + l^2*(t k:ℂ) =
      d'*(l⁻¹)^k + unitSum T g k := by
    rw [he,he,he]
    have hs := unit_filter T f hu l k
    dsimp only [g,d']
    change b*l^(k+2)+ d*(l⁻¹)^(k+2) + _ - 2*l*(b*l^(k+1)+d*(l⁻¹)^(k+1)+_) +
      l^2*(b*l^k+d*(l⁻¹)^k+_) = _
    rw [powAdd h0,powAdd (invNZ h0),powAdd h0,powAdd (invNZ h0)]
    norm_num only [zpow_ofNat,zpow_one] at *
    linear_combination hs
  have rr := congrA Complex.re ht
  change ((t (k+2):ℝ)+shift) - 2*L*((t (k+1):ℝ)+shift) + L^2*((t k:ℝ)+shift) = _
  have hcast : (l⁻¹)^k = ((L⁻¹)^k : ℝ) := by simp [l]
  rw [hcast] at rr
  dsimp only [l] at rr
  simp only [Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im] at rr
  norm_num at rr
  simp only [inv_zpow]
  linear_combination rr


-- FromTail
open Filter Topology HarmonicBlocks

private lemma late_int {P : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, P ((n:ℤ)+1)) :
    ∀ᶠ k : ℤ in atTop, P k := by
  have ⟨N,hN⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨(N:ℤ)+1,λ k hk ↦ ?_⟩
  have he : ((k-1).toNat:ℤ)+1=k := by omega
  rw [← he]
  exact hN _ (by omega)

private lemma decay (R L : ℝ) (hL : 1 < L) :
    Tendsto (λ k : ℤ => R*(L⁻¹)^k) atTop (𝓝 0) := by
  have hp : 0 < L := by linarith
  have h0 : 0 < L⁻¹ := inv_pos.mpr hp
  have h1 : L⁻¹ < 1 := (invLt hp).mpr hL
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)
  have hn : Tendsto (λ n : ℕ => R*(L⁻¹)^((n:ℤ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,←Nat.cast_add_one,zpow_natCast,mul_zero] using ht.const_mul R
  intro U hU
  exact late_int (hn hU)

lemma continuation_of_expansion {a : ℕ → ℕ} {c : ℕ} {L : ℝ} (hL : 27/10 ≤ L)
    (s : ℕ → ℝ) (hs : ∀ n, s n = center (a (n+1)+c))
    (hD : ∀ n, -(1/4) ≤ delta L s n ∧ delta L s n ≤ 5/4)
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L s n ∧ delta L s n ≤ 1+ε)
    {N : ℕ} (t : ℤ → ℤ) (b d : ℂ) (T : Finset ℂ) (f : ℂ → ℂ)
    (hu : ∀ z ∈ T, ‖z‖=1) (hagree : ∀ n ≥ N, t (n:ℤ) = (a n:ℤ))
    (hex : ∀ k : ℤ, (t k:ℂ) = b*(L:ℂ)^k + d*((L:ℂ)⁻¹)^k + unitSum T f k) :
    Continuation a c L := by
  let t' (k : ℤ) : ℝ := (t k:ℝ)+((c:ℝ)+1/2)
  let tn (n : ℕ) := t' ((n:ℤ)+1)
  have hpos : 0 < L := by linarith
  have ⟨R,B,g,hfilter⟩ := modes_filtered (by linarith : 1<L) ((c:ℝ)+1/2) b d T f hu hex
  let e (k : ℤ) := R*(L⁻¹)^k
  let v (k : ℤ) := B+(unitSum T g k).re
  have hr (k : ℤ) : e k = L*e (k+1) := by
    dsimp [e]
    rw [powAdd (invNZ hpos.ne'),zpow_one]; field_simp
  have hde (k : ℤ) : dz L t' k = e k + v k := by
    dsimp [t',e,v]; rw [hfilter k]; ring
  have heq (n : ℕ) (hn : N ≤ n) : tn n = s n := by
    dsimp [tn,t']
    rw [←Nat.cast_add_one,hagree (n+1) (by omega),hs]
    simp [center]; ring
  have hdz (n : ℕ) : delta L tn n = dz L t' ((n:ℤ)+1) := by
    unfold delta dz tn
    simp only [addN,ofN,Nat.cast_one]
    have e2 : (n:ℤ)+2+1 = n+1+2 := by omega
    rw [e2]
  have hvt : ∀ k, 0 ≤ v k ∧ v k ≤ 1 := by
    apply unit_sum_bounds T g hu B e (decay R L (by linarith))
    intro ε hε
    apply late_int
    filter_upwards [hE ε hε,eventually_ge_atTop N] with n hn hN
    have hds : delta L tn n = delta L s n := by
      unfold delta; rw [heq n hN,heq (n+1) (by omega),heq (n+2) (by omega)]
    rw [←hds,hdz,hde] at hn
    change -ε ≤ v _+e _ ∧ v _+e _ ≤ 1+ε
    simpa [addC] using hn
  have hgap (n : ℕ) : ∃ z : ℤ, tn n - s n = z := by
    refine ⟨t ((n:ℤ)+1) - (a (n+1):ℤ),?_⟩
    rw [hs]; dsimp [tn,t',center]; push_cast; ring
  have hfull := extend_backwards L hL s tn (λ n ↦ e ((n:ℤ)+1)) (λ n ↦ v ((n:ℤ)+1))
    hD (λ n ↦ (hdz n).trans (hde _)) (λ n ↦ by simpa using hr ((n:ℤ)+1))
    (λ n ↦ hvt _) hgap N heq
  refine ⟨t',?_,?_,?_⟩
  · intro k
    refine ⟨t k + (c:ℤ),?_⟩
    dsimp [t']; push_cast; ring
  · intro i hi _
    obtain ⟨n,rfl⟩ := isSucc (show i≠0 by omega)
    simpa [tn] using (hfull n).trans (hs n)
  · intro k
    have h0 := hvt k
    have h1 := hvt (k+1)
    have hnew (k : ℤ) : 0 ≤ dz L t' k - e k ∧ dz L t' k - e k ≤ 1 := by
      rw [hde]; simpa using hvt k
    have hj := hnew (k+1)
    simp only [dz,show k+1+2 = k+3 by omega,show k+1+1 = k+2 by omega] at hj
    exact stencil_necessary hpos.le (hr k) (hnew k) hj

end HarmonicSpectral

-- IntervalSeven
namespace HarmonicBlocks
open OMA
private noncomputable abbrev u (n : ℕ) := seqA (n+1)+7
private lemma h0 : u 0 = 8 := by decide
private lemma h1 : u 1 = 23 := by
  change sInf {k : ℕ | 1 < qmass 7 1 k} + 7 = 23
  rw [first_least_eq 7 16 (by decide) (by decide +kernel) (by decide +kernel)]
private lemma h2 : u 2 = 65 :=
  registered_seven.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private lemma h3 : u 3 = 183 :=
  registered_seven.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)
def digitSeven : ℕ := 14761453639611956987177143382741393593794325707079352066237555309337595438911378822181631427374395005135656048431229087736616709530617010176246736210114498107159844040708784984478236438959112874321637392304702916
private def finalLeft : ℕ := 965560867936240702619423085954370230501218254646997626122451121747829748442155158742116453594103016714359652655897098804383607455248042647145872864555169461893096247114040669221427447173243757101282112970614022430179287384453
private def finalRight : ℕ := 2709641396160270974634278548837461999073610166211617322798678496062676135530769147711487654632592214944140453968505133002449261696883910726083582088936703541160450555313406401602628817668952654631125895033683216098141060757354

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma interval_seven : ∃ L : ℝ,
    Filter.Tendsto (λ n : ℕ => (seqA (n+2):ℝ)/(seqA (n+1):ℝ))
      Filter.atTop (nhds L) ∧ (digitSeven:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((digitSeven:ℝ)+1)/((2^175)^4) := by
  have ht : replayN 498 65 183 = some (finalLeft,finalRight) := by decide +kernel
  have he := registered_seven.replayN_sound 498 (n:=2) h2 h3 ht
  have ⟨L,C,hL,hC,he0,hb,hl,hr⟩ := registered_seven.source_growth
  have hb0 := hb 500
  have ha : u 500 = finalLeft := congrA Prod.fst he
  have hv : u 501 = finalRight := congrA Prod.snd he
  have ha' : (seqA 501:ℝ)+7 = finalLeft := mod_cast ha
  have hv' : (seqA 502:ℝ)+7 = finalRight := mod_cast hv
  norm_num only [Nat.reduceAdd,ofN] at hb0
  rw [ha',hv'] at hb0
  refine ⟨L,hr,?_,?_⟩
  · exact le_trans (by norm_num [digitSeven,finalLeft,finalRight]) hb0.1
  · exact le_trans hb0.2 (by norm_num [digitSeven,finalLeft,finalRight])
end HarmonicBlocks

-- CurveSeven
namespace HarmonicBlocks.CurveSeven
open OMA Filter HarmonicBlocks
noncomputable abbrev shiftedEndpoint (n : ℕ) := seqA (n+1)+7

private lemma h0 : shiftedEndpoint 0 = 8 := by decide
private lemma h1 : shiftedEndpoint 1 = 23 := by
  change sInf {k : ℕ | 1 < qmass 7 1 k} + 7 = 23
  rw [first_least_eq 7 16 (by decide) (by decide +kernel) (by decide +kernel)]
private lemma h2 : shiftedEndpoint 2 = 65 :=
  registered_seven.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)
private lemma h3 : shiftedEndpoint 3 = 183 :=
  registered_seven.rational_step (n:=1) h1 h2 (by decide) (by decide +kernel) (by decide +kernel)

private lemma h4 : shiftedEndpoint 4 = 514 :=
  registered_seven.checked_step (n:=2) h2 h3 (by decide +kernel)
private lemma h5 : shiftedEndpoint 5 = 1443 :=
  registered_seven.checked_step (n:=3) h3 h4 (by decide +kernel)
lemma curvature : ∃ L : ℝ,
    Tendsto (λ n : ℕ => (seqA (n+2):ℝ)/(seqA (n+1):ℝ)) atTop (nhds L) ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (λ i ↦ center (shiftedEndpoint i)) n ∧
      delta L (λ i ↦ center (shiftedEndpoint i)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (λ i ↦ center (shiftedEndpoint i)) n ∧
      delta L (λ i ↦ center (shiftedEndpoint i)) n ≤ 1+ε := by
  have ⟨L',C',_,_,_,hb',_,hr'⟩ := registered_seven.source_growth
  have ⟨T,ht,hi,hj⟩ := interval_seven
  have eq' := limEq hr' ht
  subst T
  have h1r : (280628750:ℝ)/100000000 ≤ L' := le_trans (by norm_num [digitSeven]) hi
  have h2r : L' ≤ (280628751:ℝ)/100000000 := le_trans hj (by norm_num [digitSeven])
  have h3r : L' ≤ 3 := by linarith
  have hb0 (n) : ((shiftedEndpoint (n+1):ℝ)+1)/((shiftedEndpoint n:ℝ)+1) ≤ L' ∧ L' ≤ ((shiftedEndpoint (n+1):ℝ)+2)/(shiftedEndpoint n:ℝ) := by
    simpa only [shiftedEndpoint,addN,ofN] using hb' n
  refine ⟨L',hr',by linarith,?_,λ ε hε ↦ registered_seven.curvature_eventually h3r hb0 ε hε⟩
  intro n
  by_cases hn : 4 ≤ n
  · have hm : Monotone shiftedEndpoint := monotone_nat_of_le_succ λ i ↦ by have hh : 2*shiftedEndpoint i < shiftedEndpoint (i+1) := registered_seven.double_lt i; omega
    have hg := hm hn
    rw [h4] at hg
    exact registered_seven.curvature_late (n:=n) h3r hb0 (by change 164 ≤ shiftedEndpoint n; omega)
  · have hn' : n ≤ 3 := by omega
    interval_cases n <;> unfold delta <;> norm_num only [Nat.reduceAdd] <;>
      simp only [h0,h1,h2,h3,h4,h5,center,ofN] <;>
      exact delta_window (by norm_num) (by norm_num) (by norm_num) h1r h2r (by norm_num) (by norm_num)
end HarmonicBlocks.CurveSeven

-- BackSeven
namespace HarmonicBlocks.BackSeven
open OMA Filter HarmonicBlocks
private noncomputable abbrev u (n : ℕ) := seqA (n+1)+7
private lemma h0 : u 0 = 8 := by decide
private lemma h1 : u 1 = 23 := by
  change sInf {k : ℕ | 1 < qmass 7 1 k} + 7 = 23
  rw [first_least_eq 7 16 (by decide) (by decide +kernel) (by decide +kernel)]
private lemma h2 : u 2 = 65 :=
  registered_seven.rational_step (n:=0) h0 h1 (by decide) (by decide +kernel) (by decide +kernel)

lemma obstruction (L : ℝ) (hr : Tendsto (λ n : ℕ => (seqA (n+2):ℝ)/(seqA (n+1):ℝ)) atTop (nhds L)) :
    ¬ Continuation seqA 7 L := by
  have ⟨T,ht,hi,hj⟩ := interval_seven
  have heq := limEq ht hr
  subst T
  have hl : (280628750:ℝ)/100000000 ≤ L := le_trans (by norm_num [digitSeven]) hi
  have hh : L ≤ (280628751:ℝ)/100000000 := le_trans hj (by norm_num [digitSeven])
  have hp : 0 ≤ L := by linarith
  have hl2 := powLe (by norm_num) hl 2
  have hh2 := powLe hp hh 2
  have hl3 := powLe (by norm_num) hl 3
  have hh3 := powLe hp hh 3
  rintro ⟨t,hgap,hinit,hst⟩
  have ht1 : t 1 = (17:ℝ)/2 := by
    have hx := hinit 1 (by decide) (by decide)
    change t 1 = center (u 0) at hx
    norm_num [h0,center] at hx ⊢
    exact hx
  have ht2 : t 2 = (47:ℝ)/2 := by
    have hx := hinit 2 (by decide) (by decide)
    change t 2 = center (u 1) at hx
    norm_num [h1,center] at hx ⊢
    exact hx
  have ht3 : t 3 = (131:ℝ)/2 := by
    have hx := hinit 3 (by decide) (by decide)
    change t 3 = center (u 2) at hx
    norm_num [h2,center] at hx ⊢
    exact hx
  have ⟨zg0,hzg0⟩ := hgap (0)
  have hg0 := hst (0)
  norm_num only [Int.reduceAdd] at hg0
  rw [hzg0,ht1,ht2,ht3] at hg0
  have cutg0 := predecessor (low:=(3:ℤ)) (high:=(2:ℤ)) hg0
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
    (by norm_num [stencil]; linarith only [hl,hh,hl2,hh2,hl3,hh3])
  omega
end HarmonicBlocks.BackSeven

-- RegisteredPisot
namespace HarmonicSpectral
open Filter HarmonicBlocks

def RawLimit (a : ℕ → ℕ) (L : ℝ) := Tendsto (λ n : ℕ => (a (n+2):ℝ)/(a (n+1):ℝ)) atTop (nhds L)

def ForwardCurvature (a : ℕ → ℕ) (c : ℕ) : Prop := ∃ L : ℝ, RawLimit a L ∧
    27/10 ≤ L ∧ (∀ n, -(1/4) ≤ delta L (λ i ↦ center (a (i+1)+c)) n ∧
      delta L (λ i ↦ center (a (i+1)+c)) n ≤ 5/4) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ delta L (λ i ↦ center (a (i+1)+c)) n ∧
      delta L (λ i ↦ center (a (i+1)+c)) n ≤ 1+ε

def EnclosedPisot (a : ℕ → ℕ) (digit : ℕ) : Prop := ∃ L : ℝ,
    2 < L ∧ RawLimit a L ∧ (digit:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((digit:ℝ)+1)/((2^175)^4) ∧
    IsIntegral ℤ (L:ℂ) ∧ ∀ z : ℂ, RatConj (L:ℂ) z → z ≠ (L:ℂ) → ‖z‖ < 1

private lemma only_pisot {a : ℕ → ℕ} {c digit : ℕ} (hr : Eventual a) (hg : Growth a c)
    (hc : ForwardCurvature a c)
    (hi : ∃ L : ℝ, RawLimit a L ∧ (digit:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((digit:ℝ)+1)/((2^175)^4))
    (hno : ∀ L : ℝ, RawLimit a L → ¬ Continuation a c L) : EnclosedPisot a digit := by
  have ⟨L,hL,_,hlim,halg,hconj⟩ := of_growth hr hg
  have ⟨L',hlim',h27,hD,hE⟩ := hc
  have ⟨T,ht,hlo,hhi⟩ := hi
  have heq := limEq hlim hlim'
  have heq' := limEq hlim ht
  subst L'
  subst T
  refine ⟨L,hL,hlim,hlo,hhi,halg,?_⟩
  rcases hconj with hstrict | ⟨_,hinv,hpair⟩
  · exact hstrict
  · have ⟨N,t,b,d,U,f,hu,ha,hex⟩ := two_sided_source hr hg hlim hinv hpair
    exact (hno L hlim (continuation_of_expansion h27 _ (λ _ ↦ rfl) hD hE
      t b d U f hu ha hex)).elim

lemma selected_pisot (h : type_of% @OMA.S_oeis_a225922.main) : EnclosedPisot seqA digitSeven :=
  only_pisot (source_seven h) registered_seven.source_growth CurveSeven.curvature interval_seven BackSeven.obstruction

end HarmonicSpectral

-- Disk
namespace HarmonicSchur
open Polynomial Metric
open scoped ComplexConjugate

noncomputable def ev (p : ℝ[X]) (z : ℂ) : ℂ := aeval z p

lemma reverse_nonzero {q : ℝ[X]} (hm : q.Monic)
    (hroots : ∀ w : ℂ, ev q w = 0 → ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ev q.reverse z ≠ 0 := by
  by_cases h0 : z=0
  · subst z
    simp [ev, aeval_def,eval₂_at_zero,coeff_zero_reverse,hm.leadingCoeff]
  · let : Invertible z⁻¹ := invertibleOfNonzero (invNZ h0)
    intro h
    have ht : ev q z⁻¹ = 0 :=
      (eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ q).mp (by simpa [ev,aeval_def,invOf_eq_inv] using h)
    have hu := hroots _ ht
    rw [norm_inv,invLt (normIff.mpr h0)] at hu
    linarith

lemma boundary_norm (q : ℝ[X]) {z : ℂ} (hz : ‖z‖=1) :
    ‖ev q.reverse z‖ = ‖ev q z‖ := by
  have h0 : z ≠ 0 := by intro hh; simp [hh] at hz
  let : Invertible z⁻¹ := invertibleOfNonzero (invNZ h0)
  have h := congrA norm (eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ q)
  have hc : conj z = z⁻¹ := by
    have hi : Complex.normSq z = 1 := by rw [← Complex.sq_norm,hz]; norm_num
    simp [Complex.inv_def,hi]
  have hn : ‖ev q z⁻¹‖ = ‖ev q z‖ := by rw [← hc]; simp [ev,aeval_conj]
  have he : ‖ev q.reverse z‖ = ‖ev q z⁻¹‖ := by
    simpa [ev,aeval_def,invOf_eq_inv,normProd,norm_pow,hz] using h
  exact he.trans hn

noncomputable def disk (q : ℝ[X]) (z : ℂ) : ℂ := -(ev q z / ev q.reverse z)

lemma disk_bounds {q : ℝ[X]} (hm : q.Monic)
    (hroots : ∀ w : ℂ, ev q w = 0 → ‖w‖ < 1) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ (disk q) z) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖disk q z‖ ≤ 1 := by
  have ha (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (disk q) z := by
    exact ((analyticAt_id.aeval_polynomial q).div (analyticAt_id.aeval_polynomial q.reverse)
      (reverse_nonzero hm hroots hz)).neg
  refine ⟨ha,λ z hz ↦ ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) 1) isBounded_ball
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (ha w (by simpa [closure_ball _ oneNZ,mem_closedBall,dist_zero_right] using hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    have hn : ‖w‖=1 := by simpa [frontier_ball _ oneNZ,mem_sphere,dist_zero_right] using hw
    simp only [disk,norm_neg,norm_div,boundary_norm q hn]
    exact div_self_le_one _
  · simpa [closure_ball _ oneNZ,mem_closedBall,dist_zero_right] using hz


-- PisotFactor
open Polynomial

lemma minpoly_factor {L : ℝ} (hi : IsIntegral ℤ (L:ℂ))
    (small : ∀ w : ℂ, RatConj (L:ℂ) w → w ≠ (L:ℂ) → ‖w‖ < 1) :
    ∃ p : ℤ[X], ∃ q : ℝ[X], p.Monic ∧ q.Monic ∧
      p.map (algebraMap ℤ ℝ) = q*(X-C L) ∧
      (∀ w : ℂ, ev q w = 0 → ‖w‖ < 1) ∧ p = minpoly ℤ L := by
  have hir : IsIntegral ℤ L :=
    (isIntegral_algebraMap_iff (R:=ℤ) (injR : Function.Injective (algebraMap ℝ ℂ))).mp hi
  have hqr : IsIntegral ℚ L := hir.tower_top
  have hqc : IsIntegral ℚ (L:ℂ) := hi.tower_top
  let q := minpolyDiv ℚ L
  have fac := minpolyDiv_spec ℚ L
  have heq := closedMin ℚ hir
  have hpq : (minpoly ℤ L).map (algebraMap ℤ ℝ) = q*(X-C L) := by
    rw [fac,heq,Polynomial.map_map]
    congr 1
  refine ⟨minpoly ℤ L,q,minpoly.monic hir,minpolyDiv_monic hqr,hpq,?_,rfl⟩
  intro w hw
  have hz : aeval w (minpoly ℚ L) = 0 := by
    rw [← aeval_map_algebraMap ℝ, ← fac, mapProd]
    exact mul_eq_zero_of_left hw _
  have hcx : minpoly ℚ (L:ℂ) = minpoly ℚ L := minpoly.algebraMap_eq injR L
  apply small _ (isConjRoot_of_aeval_eq_zero hqc (hcx ▸ hz))
  rintro rfl
  have d := (PerfectField.separable_of_irreducible (minpoly.irreducible hqr)).aeval_derivative_ne_zero
    (minpoly.aeval ℚ L)
  have hqL : q.eval L = 0 := by
    have hx := hw
    rw [ev,aeval_def,show (L:ℂ)=(algebraMap ℝ ℂ L) from rfl,eval₂_hom] at hx
    exact Complex.ofReal_eq_zero.mp hx
  exact d (eval_minpolyDiv_self.symm.trans hqL)

lemma reverse_map_int (p : ℤ[X]) :
    (p.map (algebraMap ℤ ℝ)).reverse = p.reverse.map (algebraMap ℤ ℝ) := by
  ext i
  simp only [coeff_reverse,coeff_map,natDegree_map_eq_of_injective (f:=algebraMap ℤ ℝ) injZ]

lemma reverse_linear (L : ℝ) : (X-C L).reverse = 1-C L*X := by
  rw [sub_eq_add_neg,← C_neg,reverse_add_C]
  have hX : (X:ℝ[X]).reverse = 1 := by
    calc X.reverse = (1:ℝ[X]).reverse := by simpa using (reverse_mul_X (1:ℝ[X]))
         _ = 1 := reverse_C (1:ℝ)
  simp [sub_eq_add_neg,hX]

/-- A polynomial identity at every complex argument, including the removable
pole, avoids applying division rules at a zero of the original denominator. -/
lemma disk_identity {p : ℤ[X]} {q : ℝ[X]} {L : ℝ} (fac : p.map (algebraMap ℤ ℝ)=q*(X-C L))
    (z : ℂ) (hn : ev q.reverse z ≠ 0) :
    (L-z) * aeval z p.reverse * disk q z = (1-(L:ℂ)*z)*aeval z p := by
  have pval : aeval z p = ev q z*(z-L) := by
    rw [← aeval_map_algebraMap ℝ,fac]
    simp [ev]
  have rval : aeval z p.reverse = ev q.reverse z*(1-L*z) := by
    rw [← aeval_map_algebraMap ℝ,← reverse_map_int,fac,reverse_mul_of_domain,reverse_linear]
    simp [ev]
  rw [pval,rval,disk]
  field_simp
  ring


-- Taylor
open scoped Topology

noncomputable def jet (f : ℂ → ℂ) : SeriesC :=
  .mk λ n ↦ (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0

lemma jet_congr {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) : jet f = jet g := by
  ext n
  simp [jet,h.iteratedDeriv_eq n]

lemma jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (λ z ↦ f z * g z) = jet f * jet g := by
  ext n
  simp only [jet,PowerSeries.coeff_mk,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one]
  apply sumC rfl
  intro j hj
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

lemma jet_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (λ z ↦ f z + g z) = jet f + jet g := by
  ext n
  simp [jet,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,mul_add]

lemma jet_const (c : ℂ) : jet (λ _ ↦ c) = constPS c := by
  ext n
  by_cases h : n=0 <;> simp [jet,h,iteratedDeriv_const,PowerSeries.coeff_C]

lemma jet_id : jet (λ z ↦ z) = varPS := by
  ext n
  by_cases h : n=1 <;> simp [jet,h,iteratedDeriv_fun_id_zero,PowerSeries.coeff_X]

lemma jet_eval (p : ℂ[X]) : jet (λ z ↦ p.eval z) = (p : SeriesC) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using jet_const a
  | add p q hp hq =>
    simp only [eval_add,Polynomial.coe_add]
    rw [jet_add, hp, hq] <;> exact analyticAt_id.aeval_polynomial _
  | monomial n a h =>
    simp only [powS,← mulA,eval_mul,eval_X]
    have h' := h
    simp only [eval_mul] at h'
    rw [jet_mul,jet_id,h'] <;> first | exact analyticAt_id | exact analyticAt_id.aeval_polynomial _ | simp
    exact analyticAt_const.mul (analyticAt_id.pow n)


-- IntegralJet
open Polynomial Filter
open scoped Topology

noncomputable def raw (p : ℤ[X]) (z : ℂ) : ℂ := aeval z p / aeval z p.reverse
noncomputable def integerSeries (p : ℤ[X]) : SeriesZ :=
  (p:SeriesZ)*PowerSeries.invOfUnit (p.reverse:SeriesZ) 1

private lemma constant_one {p : ℤ[X]} (hp : p.Monic) :
    ccPS (p.reverse:SeriesZ) = 1 := by
  rw [← c0PS,Polynomial.coeff_coe,coeff_zero_reverse,hp.leadingCoeff]

lemma integerSeries_mul {p : ℤ[X]} (hp : p.Monic) :
    integerSeries p*(p.reverse:SeriesZ) = p := by
  rw [integerSeries,mulA,PowerSeries.invOfUnit_mul _ _ (constant_one hp),mul_one]

lemma mod_zero {p : ℤ[X]} (hp : p.Monic) : aeval (0:ℂ) p.reverse = 1 := by
  simp [aeval_def,eval₂_at_zero,coeff_zero_reverse,hp.leadingCoeff]

private lemma analytic_poly (p : ℤ[X]) : AnalyticAt ℂ (λ z : ℂ => aeval z p) 0 :=
  analyticAt_id.aeval_polynomial p

lemma jet_int_poly (p : ℤ[X]) : jet (λ z : ℂ => aeval z p) =
    mapPS (ιZ ℂ) (p:SeriesZ) := by
  simpa [eval_map,aeval_def,Polynomial.polynomial_map_coe] using jet_eval (p.map (ιZ ℂ))

lemma raw_analytic {p : ℤ[X]} (hp : p.Monic) : AnalyticAt ℂ (raw p) 0 :=
  (analytic_poly p).div (analytic_poly p.reverse) (by rw [mod_zero hp]; exact oneNZ)

lemma integer_jet {p : ℤ[X]} (hp : p.Monic) :
    jet (raw p) = mapPS (ιZ ℂ) (integerSeries p) := by
  let B : SeriesC := mapPS (ιZ ℂ) (p.reverse:SeriesZ)
  have hv : aeval (0:ℂ) p.reverse ≠ 0 := by rw [mod_zero hp]; exact oneNZ
  have hprev := (analytic_poly p.reverse).continuousAt.eventually_ne hv
  have he : (λ z : ℂ => raw p z * aeval z p.reverse) =ᶠ[𝓝 0] (λ z ↦ aeval z p) := by
    filter_upwards [hprev] with z hz
    exact div_mul_cancel₀ _ hz
  have h1 := jet_congr he
  rw [jet_mul (raw_analytic hp) (analytic_poly _),jet_int_poly,jet_int_poly] at h1
  have h2 := congrA (mapPS (ιZ ℂ)) (integerSeries_mul hp)
  rw [mapProd] at h2
  have hB : B ≠ 0 := by
    intro hz
    have h := congrA (cfPS 0) hz
    simp [B,coeff_zero_reverse,hp.leadingCoeff] at h
  exact mul_right_cancel₀ hB (h1.trans h2.symm)

lemma reflected_jet {p : ℤ[X]} {q : ℝ[X]} {L : ℝ} (hp : p.Monic) (hq : q.Monic)
    (hroots : ∀ w : ℂ, ev q w = 0 → ‖w‖ < 1)
    (fac : p.map (algebraMap ℤ ℝ)=q*(X-C L)) :
    ((constPS (L:ℂ))-varPS) * jet (disk q) =
      (1-constPS (L:ℂ)*varPS) * mapPS (ιZ ℂ) (integerSeries p) := by
  let A : ℂ[X] := C (L:ℂ)-X
  let B : ℂ[X] := 1-C (L:ℂ)*X
  have hden := (analytic_poly p.reverse).continuousAt.eventually_ne
    (show aeval (0:ℂ) p.reverse ≠ 0 by rw [mod_zero hp]; exact oneNZ)
  have he : (λ z : ℂ => A.eval z*disk q z) =ᶠ[𝓝 0] (λ z ↦ B.eval z*raw p z) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos,hden] with z hz h0
    have hn := reverse_nonzero hq hroots (show ‖z‖ ≤ 1 from le_of_lt (by simpa using hz))
    have hc := disk_identity fac z hn
    simp only [A,B,raw,eval_sub,eval_C,eval_X,eval_mul,eval_one]
    field_simp
    linear_combination hc
  have h := jet_congr he
  have ha (P : ℂ[X]) : AnalyticAt ℂ (λ z ↦ P.eval z) 0 := analyticAt_id.aeval_polynomial P
  rw [jet_mul (ha A) ((disk_bounds hq hroots).1 0 (by simp)),
      jet_mul (ha B) (raw_analytic hp),
      jet_eval,jet_eval,integer_jet hp] at h
  simpa [A,B] using h


-- Nonreciprocal

/-- In this numerical window a monic integer Pisot polynomial cannot have its
root set closed under reciprocals: reciprocal pairs would give a quadratic
with an integer trace strictly between three and four. -/
lemma no_reciprocal {p : ℤ[X]} {L : ℝ} (lo : 27/10 ≤ L) (hi : L < 3)
    (hp : p.Monic) (hsep : (p.map (ιZ ℂ)).Separable)
    (hl : aeval (L:ℂ) p = 0) (hn : p.coeff 0 ≠ 0)
    (small : ∀ z : ℂ, aeval z p = 0 → z ≠ (L:ℂ) → ‖z‖ < 1) :
    ¬ (∀ z : ℂ, aeval z p = 0 → aeval z⁻¹ p = 0) := by
  classical
  intro hinv
  let M := p.map (ιZ ℂ)
  let T := M.roots.toFinset
  have hm : M.Monic := hp.map _
  have hL : 1 < L := by linarith
  have h0 : L ≠ 0 := by linarith
  have hne : (L:ℂ) ≠ (L:ℂ)⁻¹ := by
    intro h
    have h' : L=L⁻¹ := mod_cast h
    have hb := (invLt (by linarith : 0<L)).mpr hL
    linarith
  have mem (z : ℂ) : z ∈ T ↔ aeval z p = 0 := by simp [T,M,mem_roots hm.ne_zero,IsRoot,eval_map,aeval_def]
  have hT : T = {(L:ℂ),(L:ℂ)⁻¹} := by
    ext z
    simp only [mem,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hz
      by_cases he : z=(L:ℂ)
      · exact Or.inl he
      apply Or.inr
      by_contra hh
      have hz0 : z ≠ 0 := by rintro rfl; apply hn; simpa [aeval_def,eval₂_at_zero] using hz
      have hzsmall := small z hz he
      have hzbig := small z⁻¹ (hinv _ hz) (by intro hh'; apply hh; rw [← hh',inv_inv])
      rw [norm_inv,invLt (normIff.mpr hz0)] at hzbig
      linarith
    · rintro (rfl|rfl)
      · exact hl
      · exact hinv _ hl
  have hprod : M = (X-C (L:ℂ))*(X-C (L:ℂ)⁻¹) := by
    have h := (IsAlgClosed.splits M).eq_prod_roots_of_monic hm
    have hh : M = ∏ z ∈ T, (X-C z) := by
      simpa [T,prodM,dedupSelf.mpr (show M.roots.Nodup from nodup_roots hsep)] using h
    simpa [hT,hne] using hh
  have oneCoeff := congrA (λ r : ℂ[X] => r.coeff 1) hprod
  have hco : ((p.coeff 1:ℤ):ℂ) = -((L:ℂ)+(L:ℂ)⁻¹) := by
    have h1 : ((p.coeff 1:ℤ):ℂ) = -(L:ℂ) - (L:ℂ)⁻¹ := by
      simpa [M,sub_mul,mul_sub,coeff_X,addC,add_left_comm,add_assoc] using oneCoeff
    rw [h1]; ring
  have htrace : ((-(p.coeff 1):ℤ):ℝ) = L+L⁻¹ := by
    have h' : ((p.coeff 1:ℤ):ℝ) = -(L+L⁻¹) := mod_cast hco
    push_cast
    linarith
  have hin : 1/3 < L⁻¹ := by rw [one_div]; exact inv_lt_inv₀ (by norm_num) (by linarith) |>.2 hi
  have hlarge : ((3:ℤ):ℝ) < (-(p.coeff 1):ℤ) := by rw [htrace]; linarith
  have hless : ((-(p.coeff 1):ℤ):ℝ) < (4:ℤ) := by
    rw [htrace]
    have h1 := (invLt (by linarith : 0<L)).mpr hL
    linarith
  have ha : (3:ℤ) < -(p.coeff 1) := mod_cast hlarge
  have hb : -(p.coeff 1)<4 := mod_cast hless
  omega


-- SchurSeed

/-- Integer Taylor coefficients before cancellation and the actual bounded
analytic jet after cancellation in the Dufresnoy–Pisot–Boyd test. -/
def Seed (L : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, ∃ U : SeriesZ,
    (∀ z : ℂ, ‖z‖ ≤ 1 → AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 1) ∧
    (cfPS 0 U = 1 ∨ cfPS 0 U = 2) ∧ U ≠ 1 ∧
    (constPS (L:ℂ)-varPS)*jet F =
      (1-constPS (L:ℂ)*varPS)*mapPS (ιZ ℂ) U

lemma of_pisot {L : ℝ} (lo : 27/10 ≤ L) (hi : L < 3) (hint : IsIntegral ℤ (L:ℂ))
    (small : ∀ w : ℂ, RatConj (L:ℂ) w → w ≠ (L:ℂ) → ‖w‖ < 1) : Seed L := by
  classical
  have ⟨p,q,hp,hq,fac,hr,ep⟩ := minpoly_factor hint small
  have hir : IsIntegral ℤ L :=
    (isIntegral_algebraMap_iff (R:=ℤ) (injR : Function.Injective (algebraMap ℝ ℂ))).mp hint
  have hqc : IsIntegral ℚ (L:ℂ) := hint.tower_top
  have mpoly : p.map (ιZ ℂ) = (minpoly ℚ (L:ℂ)).map (castQC) := by
    have h : minpoly ℤ (L:ℂ)=minpoly ℤ L := minpoly.algebraMap_eq injR L
    rw [closedMin ℚ hint,Polynomial.map_map,h,ep]
    congr 1
  have hse : (p.map (ιZ ℂ)).Separable := by
    rw [mpoly]
    exact (PerfectField.separable_of_irreducible (minpoly.irreducible hqc)).map
  have ha (z : ℂ) : aeval z p = aeval z (minpoly ℚ (L:ℂ)) := by
    simpa [aeval_def,eval_map] using congrA (eval z) mpoly
  have h0 : p.coeff 0 ≠ 0 := by
    intro he
    have hh := (ha 0).symm
    have hz : (minpoly ℚ (L:ℂ)).coeff 0 = 0 := by
      simpa [aeval_def,eval₂_at_zero,he] using hh
    exact minpoly.coeff_zero_ne_zero hqc (neR.mpr (by linarith)) hz
  have hnr := no_reciprocal lo hi hp hse ((ha _).trans (minpoly.aeval _ _)) h0
    (λ z hz ↦ small z (isConjRoot_of_aeval_eq_zero hqc ((ha _).symm.trans hz)))
  let sign : ℤ := if 0 < p.coeff 0 then 1 else -1
  have hsign : sign=1 ∨ sign= -1 := by dsimp [sign]; split <;> simp
  let U := constPS sign * integerSeries p
  let F (z : ℂ) := (sign:ℂ)*disk q z
  have hd := disk_bounds hq hr
  have hF (z : ℂ) (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 1 := by
    refine ⟨analyticAt_const.mul (hd.1 z hz),?_⟩
    rcases hsign with h|h <;> simpa [F,h] using hd.2 z hz
  have hU : U*(p.reverse:SeriesZ) = constPS sign*(p:SeriesZ) := by
    dsimp only [U]
    rw [mulA,integerSeries_mul hp]
  have hu0 : cfPS 0 U = sign * p.coeff 0 := by
    have he := congrA ccPS hU
    simpa [c0PS,coeff_zero_reverse,hp.leadingCoeff] using he
  have hpos : 0 < cfPS 0 U := by
    rw [hu0]
    dsimp [sign]
    split <;> omega
  have hR : (constPS (L:ℂ)-varPS)*jet F =
      (1-constPS (L:ℂ)*varPS)*mapPS (ιZ ℂ) U := by
    dsimp only [F,U]
    rw [jet_mul analyticAt_const ((hd.1 0) (by simp)),jet_const,mapProd,PowerSeries.map_C]
    rw [← mulA, mulC (_ - _) (constPS _),mulA,reflected_jet hp hq hr fac]
    simp only [coeZ]
    ring
  have hh : (L:ℂ)*F 0 = ((cfPS 0 U:ℤ):ℂ) := by
    have h := congrA (cfPS 0) hR
    have hmap : ccPS (mapPS (ιZ ℂ) U) = ((cfPS 0 U:ℤ):ℂ) := by
      rw [← c0PS,PowerSeries.coeff_map]
      rfl
    exact (show (L:ℂ)*F 0 = ccPS (mapPS (ιZ ℂ) U) by
      simpa [c0PS,jet] using h).trans hmap
  have hbd := congrA norm hh
  rw [normProd, normR,normAbs,absEq (by linarith : 0<L),Complex.norm_intCast,absEq (mod_cast hpos)] at hbd
  have hlt : ((cfPS 0 U:ℤ):ℝ) < 3 := by
    have h := (hF 0 (by simp)).2
    calc _ = L*‖F 0‖ := hbd.symm
         _ ≤ L*1 := mulL h (by linarith)
         _ < 3 := by linarith
  have hlt' : cfPS 0 U < 3 := mod_cast hlt
  refine ⟨F,U,hF,by omega,?_,hR⟩
  intro he
  rw [he,one_mul] at hU
  have hpol : p.reverse = C sign*p := by
    apply Polynomial.coe_injective ℤ
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    exact hU
  apply hnr
  intro z hz
  by_cases hne : z=0
  · simpa [hne] using hz
  · let : Invertible z⁻¹ := invertibleOfNonzero (invNZ hne)
    apply (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) z⁻¹ p).mp
    have heval : aeval z p.reverse = 0 := by rw [hpol,mapProd,hz,mul_zero]
    simpa [aeval_def,invOf_eq_inv] using heval


-- RegisteredSeed
open HarmonicBlocks HarmonicSpectral

def SourceSeed (a : ℕ → ℕ) (D : ℕ) : Prop :=
  ∃ L : ℝ, RawLimit a L ∧ (D:ℝ)/((2^175)^4) ≤ L ∧ L ≤ ((D:ℝ)+1)/((2^175)^4) ∧ Seed L

private lemma bridge {a D} (h : EnclosedPisot a D)
    (lo : 27/10 ≤ (D:ℝ)/((2^175)^4)) (hi : ((D:ℝ)+1)/((2^175)^4) < 3) : SourceSeed a D := by
  have ⟨L,_,lim,hl,hh,hi',sm⟩ := h
  exact ⟨L,lim,hl,hh,of_pisot (lo.trans hl) (hh.trans_lt hi) hi' sm⟩

lemma selected_seed (h : type_of% @OMA.S_oeis_a225922.main) : SourceSeed seqA digitSeven :=
  bridge (selected_pisot h) (by norm_num [digitSeven]) (by norm_num [digitSeven])


end HarmonicSchur

namespace HarmonicSchur
-- SchurStep
open Metric Set Filter PowerSeries
noncomputable section

def Disc (F:ℂ→ℂ) : Prop := ∀ z:ℂ, ‖z‖<1 → AnalyticAt ℂ F z ∧ ‖F z‖≤1

lemma terminal {F:ℂ→ℂ} (h:Disc F) (he:‖F 0‖=1) : jet F=C (F 0) := by
  have hd:DifferentiableOn ℂ F (ball 0 1):=λ z hz=>(h z (by simpa using hz)).1.differentiableAt.differentiableWithinAt
  have e:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hd
    (by simp : (0:ℂ)∈ball 0 1) (isMaxOn_iff.mpr (λ x hx=>by simpa [Function.comp_def,he] using (h x (by simpa using hx)).2))
  rw [←jet_const]
  apply jet_congr
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
  exact e hz

private lemma mobius {g:ℝ} (hg:|g|<1) {w:ℂ} (hw:‖w‖≤1) :
    (1-(g:ℂ)*w) ≠ 0 ∧ ‖(w-g)/(1-(g:ℂ)*w)‖≤1 := by
  have m:‖(g:ℂ)*w‖<1:=by
    rw [normProd,normR,normAbs]
    exact (mul_le_of_le_one_right (absPos g) hw).trans_lt hg
  have ne:(1-(g:ℂ)*w)≠0:=subNZ.mpr (by intro eqn; rw [←eqn] at m; simp at m)
  refine ⟨ne,?_⟩
  rw [norm_div,div_le_one (normIff.mpr ne)]
  apply (sq_le_sq₀ (normPos _) (normPos _)).mp
  have h1:0 ≤ 1-g^2:=by nlinarith [sq_abs g,mul_self_le_mul_self (absPos g) hg.le]
  have h2:0 ≤ 1-(w.re*w.re+w.im*w.im):=by
    have hh:=mul_self_le_mul_self (normPos w) hw
    rwa [←sq,Complex.sq_norm,Complex.normSq_apply,one_mul,←sub_nonneg] at hh
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.one_re,Complex.one_im,zero_mul,sub_zero,add_zero]
  nlinarith [prodPos h1 h2]

lemma schur_step {F:ℂ→ℂ} (h:Disc F) {g:ℝ} (val:F 0=g) (hg:|g|<1) :
    ∃ G:ℂ→ℂ, Disc G ∧ (1+C (g:ℂ)*X*jet G)*jet F=C (g:ℂ)+X*jet G := by
  let m (z:ℂ):=(F z-g)/(1-(g:ℂ)*F z)
  have mz:m 0=0:=by simp [m,val]
  have mb (z) (hz:‖z‖<1):‖m z‖≤1:=(mobius hg (h z hz).2).2
  have md:DifferentiableOn ℂ m (ball 0 1):=by
    intro z hz
    have hh:=h z (by simpa using hz)
    have den:AnalyticAt ℂ (λ y=>1-(g:ℂ)*F y) z:=analyticAt_const.sub (analyticAt_const.mul hh.1)
    exact ((hh.1.sub analyticAt_const).div den (mobius hg hh.2).1).differentiableAt.differentiableWithinAt
  let G:=dslope m 0
  have gd:DifferentiableOn ℂ G (ball 0 1):=(Complex.differentiableOn_dslope (ball_mem_nhds 0 (by norm_num))).mpr md
  have hh:Disc G:=by
    intro z hz
    have hz':z∈ball 0 1:=by simpa using hz
    refine ⟨gd.analyticAt (isOpen_ball.mem_nhds hz'),?_⟩
    have bound:=Complex.norm_dslope_le_div_of_mapsTo_ball md (R₂:=1)
      (λ x hx=>by simpa [mz] using mb x (by simpa using hx)) hz'
    simpa using bound
  refine ⟨G,hh,?_⟩
  have A:AnalyticAt ℂ G 0:=(hh 0 (by simp)).1
  have B:AnalyticAt ℂ F 0:=(h 0 (by simp)).1
  have eqn: (λ z:ℂ=>(1+(g:ℂ)*z*G z)*F z) =ᶠ[nhds 0] (λ z=> (g:ℂ)+z*G z):=by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
    have ne:1-(g:ℂ)*F z≠0:=(mobius hg (h z (by simpa using hz)).2).1
    have v:=sub_smul_dslope m (0:ℂ) z
    change (z-0)*G z=m z-m 0 at v
    rw [mz,sub_zero,sub_zero] at v
    have cross: (z*G z)*(1-(g:ℂ)*F z)=F z-g := (eq_div_iff ne).mp v
    linear_combination -cross
  have J:=jet_congr eqn
  have ca:AnalyticAt ℂ (λ z:ℂ=>(g:ℂ)*z) 0:=analyticAt_const.mul analyticAt_id
  have cb:AnalyticAt ℂ (λ z:ℂ=>(g:ℂ)*z*G z) 0:=ca.mul A
  have cd:AnalyticAt ℂ (λ z:ℂ=>1+(g:ℂ)*z*G z) 0:=analyticAt_const.add cb
  have ce:AnalyticAt ℂ (λ z:ℂ=>z*G z) 0:=analyticAt_id.mul A
  rw [jet_mul cd B, jet_add (f:=λ _:ℂ=>(1:ℂ)) analyticAt_const cb, jet_mul ca A,
      jet_mul (f:=λ _:ℂ=>(g:ℂ)) (g:=λ z:ℂ=>z) analyticAt_const analyticAt_id,
      jet_add (f:=λ _:ℂ=>(g:ℂ)) analyticAt_const ce, jet_mul (f:=λ z:ℂ=>z) analyticAt_id A] at J
  simp only [jet_const,jet_id,map_one] at J
  exact J
end
end HarmonicSchur

-- Dyad
namespace SchurCheck

structure Box where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- Numerators are divided by one common positive scale. -/
def Covers (s : ℤ) (a : Box) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ x*s ∧ x*s ≤ (a.hi:ℝ)

def ceilDiv (p q : ℤ) := -((-p)/q)

private lemma floor_le (p q : ℤ) (hq : 0 < q) : ((p/q : ℤ):ℝ) ≤ (p:ℝ)/q :=
  (leDiv (mod_cast hq)).mpr (mod_cast Int.ediv_mul_le p hq.ne')

private lemma le_ceil (p q : ℤ) (hq : 0 < q) : (p:ℝ)/q ≤ (ceilDiv p q:ℝ) := by
  have h := floor_le (-p) q hq
  dsimp [ceilDiv]; push_cast at h ⊢; rw [neg_div] at h; linarith

def exactInt (s k : ℤ) : Box := ⟨k*s,k*s⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def timesInt (a : Box) (k : ℤ) : Box := ⟨min (k*a.lo) (k*a.hi),max (k*a.lo) (k*a.hi)⟩
def mul (s : ℤ) (a b : Box) : Box :=
  let ac := a.lo*b.lo
  let ad := a.lo*b.hi
  let bc := a.hi*b.lo
  let bd := a.hi*b.hi
  ⟨min (min ac ad) (min bc bd)/s,ceilDiv (max (max ac ad) (max bc bd)) s⟩
def positiveInv (s : ℤ) (a : Box) : Box := ⟨s^2/a.hi,ceilDiv (s^2) a.lo⟩

private lemma corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  simp only [min_le_iff,le_max_iff]
  constructor
  · rcases le_total 0 x with hp | hn
    · have hh := mulL hy.1 hp
      rcases le_total 0 c with hc | hc
      · exact Or.inl (Or.inl ((mulR₀ hx.1 hc).trans hh))
      · exact Or.inr (Or.inl ((negR hx.2 hc).trans hh))
    · have hh := negL hy.2 hn
      rcases le_total 0 d with hd | hd
      · exact Or.inl (Or.inr ((mulR₀ hx.1 hd).trans hh))
      · exact Or.inr (Or.inr ((negR hx.2 hd).trans hh))
  · rcases le_total 0 x with hp | hn
    · have hh := mulL hy.2 hp
      rcases le_total 0 d with hd | hd
      · exact Or.inr (Or.inr (hh.trans (mulR₀ hx.2 hd)))
      · exact Or.inl (Or.inr (hh.trans (negR hx.1 hd)))
    · have hh := negL hy.1 hn
      rcases le_total 0 c with hc | hc
      · exact Or.inr (Or.inl (hh.trans (mulR₀ hx.2 hc)))
      · exact Or.inl (Or.inl (hh.trans (negR hx.1 hc)))

namespace Covers
lemma integer (s k : ℤ) : Covers s (exactInt s k) k := by simp [Covers,exactInt]
lemma plus {s a b x y} (ha : Covers s a x) (hb : Covers s b y) :
    Covers s (add a b) (x+y) := by
  simp only [Covers,add,Int.cast_add,add_mul] at *
  exact ⟨sumLe ha.1 hb.1,sumLe ha.2 hb.2⟩
lemma minus {s a b x y} (ha : Covers s a x) (hb : Covers s b y) :
    Covers s (sub a b) (x-y) := by
  simp only [Covers,sub,Int.cast_sub,sub_mul] at *
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

lemma scaled {s a x} (ha : Covers s a x) (k : ℤ) : Covers s (timesInt a k) (k*x) := by
  simp only [Covers,timesInt,Int.cast_min,Int.cast_max,Int.cast_mul,mulA] at *
  rcases le_total (0:ℝ) (k:ℝ) with hk | hk
  · exact ⟨(min_le_left _ _).trans (mulL ha.1 hk),
      (mulL ha.2 hk).trans (leMaxR _ _)⟩
  · exact ⟨(min_le_right _ _).trans (negL ha.2 hk),
      (negL ha.1 hk).trans (leMaxL _ _)⟩

lemma times {s a b x y} (hs : 0 < s) (ha : Covers s a x) (hb : Covers s b y) :
    Covers s (mul s a b) (x*y) := by
  have hh := corners ha hb
  let low := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let high := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have h0 : (0:ℝ) < s := mod_cast hs
  have hl : (low:ℝ) ≤ (x*y*s)*s := by
    dsimp [low]; push_cast
    convert hh.1 using 1; ring
  have hu : (x*y*s)*s ≤ (high:ℝ) := by
    dsimp [high]; push_cast
    convert hh.2 using 1; ring
  exact ⟨(floor_le low s hs).trans ((divLe h0).mpr hl),
         ((leDiv h0).mpr hu).trans (le_ceil high s hs)⟩

lemma inv {s a x} (hs : 0 < s) (ha : Covers s a x) (hp : 0 < a.lo) :
    Covers s (positiveInv s a) x⁻¹ := by
  have hs' : (0:ℝ) < s := mod_cast hs
  have hl : (0:ℝ) < a.lo := mod_cast hp
  have hx : 0 < x := pos_of_mul_pos_left (hl.trans_le ha.1) hs'.le
  have hh : (0:ℝ) < a.hi := (hl.trans_le ha.1).trans_le ha.2
  constructor
  · refine (floor_le _ _ (mod_cast hh)).trans ((divLe hh).mpr ?_)
    push_cast
    rw [inv_mul_eq_div,div_mul_eq_mul_div,leDiv hx]
    nlinarith only [mulL ha.2 hs'.le]
  · refine ((leDiv hl).mpr ?_).trans (le_ceil _ _ hp)
    push_cast
    rw [inv_mul_eq_div,div_mul_eq_mul_div,divLe hx]
    nlinarith only [mulL ha.1 hs'.le]
end Covers

-- SchurTree

structure State where
  previous : ℤ
  coeff : List Box
  numerator : List Box
  denominator : List Box
  radius : Box
deriving Repr

def zero : Box := ⟨0,0⟩
def initial (s : ℤ) : State := ⟨0,[],[],[],exactInt s 1⟩

/-- Coefficients are newest first. The denominator starts with its constant term. -/
def middle (s : ℤ) (σ : State) : Box :=
  (zipW (mul s) σ.denominator.tail σ.coeff).foldl sub zero

def updateRow (s : ℤ) (row opposite : List Box) (g : Box) : List Box :=
  zipW add (row ++ [zero]) (zero :: opposite.reverse.map (mul s g))

def advance (s : ℤ) (σ : State) (v : ℤ) (value g : Box) : State :=
  let (p,q) := if σ.coeff.isEmpty then ([g],[exactInt s 1])
    else (updateRow s σ.numerator σ.denominator g,updateRow s σ.denominator σ.numerator g)
  ⟨v,value::σ.coeff,p,q,mul s σ.radius (sub (exactInt s 1) (mul s g g))⟩

def candidates (s : ℤ) (L : Box) (σ : State) (m : Box) : ℤ × ℤ :=
  let center := sub (mul s L (add (exactInt s σ.previous) m)) (σ.coeff.headD zero)
  let width := mul s L σ.radius
  (ceilDiv (center.lo-width.hi) s,(center.hi+width.hi)/s)

def seedException (σ : State) (v : ℤ) : Bool :=
  (σ.coeff.isEmpty && decide (v ≤ 0)) || (σ.coeff.length == 1 && σ.previous == 1 && v == 0)

def child (s : ℤ) (L invL : Box) (σ : State) (m : Box) (v : ℤ) : Box × Box :=
  let value := mul s (add (sub (exactInt s v) (timesInt L σ.previous)) (σ.coeff.headD zero)) invL
  let g := mul s (sub value m) (positiveInv s σ.radius)
  (value,g)

/-- True means the search has excluded every permitted coefficient path. -/
def excluded (s : ℤ) (L invL : Box) : ℕ → State → Bool
  | 0, _ => false
  | fuel+1, σ =>
    if σ.radius.lo ≤ 0 then false else
    let m := middle s σ
    let (lo,hi) := candidates s L σ m
    let count := (hi-lo+1).toNat
    if 12 < count then false else
      (List.range count).all λ off ↦
        let v := lo+off
        if seedException σ v then true else
        let (value,g) := child s L invL σ m v
        if g.hi < -s ∨ s < g.lo then true else
        if -s < g.lo ∧ g.hi < s then excluded s L invL fuel (advance s σ v value g)
        else false

def check (digit : ℕ) (depth : ℕ) : Bool :=
  let s : ℤ := ((2^192)^4)
  let lo : ℤ := (digit:ℤ)*2^68
  let L : Box := ⟨lo,lo+2^68⟩
  decide (0 < L.lo) && excluded s L (positiveInv s L) depth (initial s)


-- RealPath
structure Exact where
  previous : ℤ
  coeff : RList
  numerator : RList
  denominator : RList
  radius : ℝ

namespace Exact
noncomputable def start : Exact := ⟨0,[],[],[],1⟩
noncomputable def middle (e : Exact) : ℝ :=
  (zipW (· * ·) e.denominator.tail e.coeff).foldl (· - ·) 0
noncomputable def value (L : ℝ) (e : Exact) (v : ℤ) : ℝ :=
  (v-L*e.previous+e.coeff.headD 0)/L
noncomputable def parameter (L : ℝ) (e : Exact) (v : ℤ) : ℝ := (value L e v-e.middle)/e.radius
noncomputable def updateRow (p q : RList) (g : ℝ) : RList :=
  zipW (· + ·) (p++[0]) (0::q.reverse.map (g*·))
noncomputable def advance (e : Exact) (v : ℤ) (value g : ℝ) : Exact :=
  let (p,q) := if e.coeff.isEmpty then ([g],[1])
    else (updateRow e.numerator e.denominator g,updateRow e.denominator e.numerator g)
  ⟨v,value::e.coeff,p,q,e.radius*(1-g*g)⟩
def permitted (e : Exact) (v : ℤ) : Prop :=
  (e.coeff=[] → 0<v) ∧ (e.coeff.length=1 → e.previous=1 → v≠0)
end Exact

/-- A candidate at a boundary parameter is allowed to terminate. The numerical
checker must reject an unresolved boundary before it can certify exclusion. -/
inductive Path (L : ℝ) : ℕ → Exact → Prop where
  | nil (e) : Path L 0 e
  | cons {k e} (v : ℤ) (allowed : e.permitted v) (hp : 0 < e.radius)
      (bound : |e.parameter L v| ≤ 1)
      (next : |e.parameter L v| < 1 →
        Path L k (e.advance v (e.value L v) (e.parameter L v))) : Path L (k+1) e

end SchurCheck

-- SchurRows
namespace HarmonicSchur
open PowerSeries SchurCheck
noncomputable section
abbrev PS := SeriesC

def row : RList → PS
  | [] => 0
  | a::t => C (a:ℂ)+X*row t

@[simp] theorem row_empty : row []=0:=rfl
@[simp] theorem row_cons (a) (t):row (a::t)=C (a:ℂ)+X*row t:=rfl

lemma row_append (u v:RList) : row (u++v)=row u + X^u.length*row v:=by
  induction u with
  | nil=>simp
  | cons a u ih=>simp [ih,powS];ring

lemma row_scale (g:ℝ) (u:RList):row (u.map (g*·))=C (g:ℂ)*row u:=by
  induction u with
  | nil=>simp
  | cons a u ih=>simp only [List.map_cons,row_cons,ih,mulR,mapProd];ring

lemma row_plus {u v:RList} (e:u.length=v.length) :
    row (zipW (·+·) u v)=row u+row v:=by
  induction u generalizing v with
  | nil=>cases v <;> simp_all
  | cons a u ih=>
    cases v with
    | nil=>simp at e
    | cons b v=>simp only [lenC,Nat.succ.injEq] at e
                simp [ih e];ring

lemma row_next {p q:RList} (e:p.length=q.length) (g:ℝ) :
    row (Exact.updateRow p q g)=row p+C (g:ℂ)*X*row q.reverse ∧
    row (Exact.updateRow p q g).reverse=X*row p.reverse+C (g:ℂ)*row q ∧
    (Exact.updateRow p q g).length=p.length+1 :=by
  have eqsize:(p++[0]).length=(0::q.reverse.map (g*·)).length:=by simp [e]
  unfold Exact.updateRow
  constructor
  · rw [row_plus eqsize,row_append]
    simp [-List.map_reverse,row_scale];ring
  constructor
  · rw [List.reverse_zipWith (by omega : (p++[0]).length=(0::q.reverse.map (g*·)).length)]
    rw [row_plus (by simpa using eqsize)]
    simp [row_append,row_scale]
  · simp [e]
end

-- SchurHistory
noncomputable section
def history (F:PS) : ℕ→RList
  | 0=>[]
  | n+1=>(coeff n F).re::history F n

@[simp] theorem history_len (F:PS) (n): (history F n).length=n:=by induction n <;> simp_all [history]

lemma row_vanish {p:RList} {n:ℕ} (h:p.length≤n) : coeff n (row p)=0:=by
  induction p generalizing n with
  | nil=>simp
  | cons a p ih=>
    cases n with
    | zero=>simp at h
    | succ n=>simpa [coeff_C,coeff_succ_X_mul] using ih (n:=n) (by simpa using h)

lemma coeff_dot (F:PS) (realF:∀ n,(coeff n F).im=0) (q:RList) (n:ℕ) :
    coeff n (row q*F)=(((zipW (·*·) q (history F (n+1))).sum:ℝ):ℂ):=by
  have emb j : coeff j F=((coeff j F).re:ℂ):=Complex.ext rfl (by simpa using realF j)
  induction q generalizing n with
  | nil=>simp
  | cons a q ih=>
    cases n with
    | zero=>
      simp only [row_cons,add_mul,mulA,map_add,coeff_C_mul,coeff_zero_X_mul,add_zero,history,List.zipWith_cons_cons,List.zipWith_nil_right,List.sum_cons,List.sum_nil,mulR]
      rw [←emb 0]
    | succ n=>
      simp only [row_cons,add_mul,mulA,map_add,coeff_C_mul,coeff_succ_X_mul,history,List.zipWith_cons_cons,List.sum_cons,Complex.ofReal_add,mulR]
      rw [ih,emb (n+1)];rfl

private lemma sub_sum (x:ℝ) (s:RList) : s.foldl (·-·) x=x-s.sum:=by
  induction s generalizing x with
  | nil=>simp
  | cons a s h=>simp [h];ring

lemma historyMiddle {e:Exact} {F:PS} {n} (hist:e.coeff=history F n)
    (realF:∀ i,(coeff i F).im=0) (hp:e.numerator.length=n)
    (h0:constantCoeff (row e.denominator)=1):
    coeff n (row e.denominator*F-row e.numerator)=coeff n F-(e.middle:ℂ):=by
  rw [map_sub,row_vanish hp.le,sub_zero]
  unfold Exact.middle
  rw [sub_sum,zero_sub,Complex.ofReal_neg,sub_neg_eq_add,hist]
  generalize eqn:e.denominator=q at *
  cases q with
  | nil=>simp at h0
  | cons a q=>
    have ha:a=1:=by simpa using congrA Complex.re h0
    subst a
    rw [coeff_dot F realF]
    simp [history]
    exact Complex.ext rfl (by simpa using (realF n).symm)
end

-- SchurMatrix
noncomputable section

/-- The matrix entries are coefficient lists. The list reversal retains terminal zeros. -/
structure MatrixAt (n:ℕ) (p q:RList) (R:ℝ) (F G:PS) : Prop where
  plen : p.length=n
  qlen : q.length=n
  denom : constantCoeff (row q)=1
  det : X*(row q.reverse*row q - row p.reverse*row p)=X^n*C (R:ℂ)
  map_eq : (row q + X*row p.reverse*G)*F=row p + X*row q.reverse*G

lemma matrix_one (g:ℝ) (F G:PS) (rel:(1+C (g:ℂ)*X*G)*F=C (g:ℂ)+X*G) :
    MatrixAt 1 [g] [1] (1*(1-g*g)) F G :=by
  refine ⟨rfl,rfl,by simp,?_,?_⟩
  · simp [map_sub,mapProd]
  · simpa [mulC,mulA,mul_left_comm] using rel

lemma MatrixAt.next {n p q R F G} (m:MatrixAt n p q R F G) {g:ℝ} {H:PS}
    (rel:(1+C (g:ℂ)*X*H)*G=C (g:ℂ)+X*H):
    MatrixAt (n+1) (Exact.updateRow p q g) (Exact.updateRow q p g) (R*(1-g*g)) F H:=by
  have len:=m.plen.trans m.qlen.symm
  obtain ⟨ap,ar,al⟩:=row_next len g
  obtain ⟨bp,br,bl⟩:=row_next len.symm g
  refine ⟨al.trans (by rw [m.plen]),bl.trans (by rw [m.qlen]),?_,?_,?_⟩
  · rw [bp];simp [m.denom]
  · rw [ar,br,ap,bp,powS,mulR,Complex.ofReal_sub,mulR,Complex.ofReal_one,mapProd,map_sub,mapProd,map_one]
    linear_combination (norm:=ring_nf) X*(1-C (g:ℂ)*C (g:ℂ))*m.det
  · rw [ar,br,ap,bp]
    linear_combination (norm:=ring_nf) (1+C (g:ℂ)*X*H)*m.map_eq - X*(row p.reverse*F-row q.reverse)*rel

lemma MatrixAt.next_coeff {n p q R F G} (m:MatrixAt n p q R F G) :
    coeff n (row q * F - row p) = (R:ℂ)*constantCoeff G :=by
  let D:=row q+X*row p.reverse*G
  have hD:constantCoeff D=1:=by simp [D,m.denom]
  let E:=invOfUnit D 1
  have hE:D*E=1:=mul_invOfUnit D 1 hD
  have hE0:constantCoeff E=1:=by
    have h:=congrA constantCoeff hE
    simpa [hD] using h
  have h:(row q*F-row p)*D=X^n*C (R:ℂ)*G:=by
    dsimp [D]
    linear_combination (norm:=ring_nf) row q*m.map_eq + G*m.det
  have rem:row q*F-row p=X^n*(C (R:ℂ)*G*E):=by
    calc _ = ((row q*F-row p)*D)*E :=by rw [mulA,hE,mul_one]
         _ = _ := by rw [h];ring
  rw [rem,coeff_X_pow_mul'];simp only [le_refl,if_true,Nat.sub_self,c0PS]
  simp [hE0]
end

-- CoefficientLaw
open PowerSeries

lemma coeff_law_complex {L : ℝ} {F : SeriesC} {U : SeriesZ}
    (h : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (ιZ ℂ) U) :
    (L:ℂ)*coeff 0 F = ((coeff 0 U:ℤ):ℂ) ∧
    ∀ n : ℕ, (L:ℂ)*coeff (n+1) F =
        ((coeff (n+1) U:ℤ):ℂ) - (L:ℂ)*(coeff n U:ℤ) + coeff n F := by
  have hmap : constantCoeff (map (ιZ ℂ) U) = ((coeff 0 U:ℤ):ℂ) := by
    rw [← c0PS,coeff_map]
    rfl
  constructor
  · have hh := congrA constantCoeff h
    simpa [c0PS,hmap] using hh
  · intro n
    have hh := congrA (coeff (n+1)) h
    have hshift (P : SeriesC) : coeff (n+1) (X * P) = coeff n P := by
      simpa only [pow_one,mulC X P] using coeff_mul_X_pow P 1 n
    simp only [sub_mul,mulA,one_mul,map_sub,coeff_C_mul,hshift,coeff_map,coeZ] at hh
    linear_combination hh

lemma coeff_law {L : ℝ} {F : SeriesC} {U : SeriesZ}
    (h : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (ιZ ℂ) U) :
    L*(coeff 0 F).re = (coeff 0 U:ℤ) ∧
    ∀ n : ℕ, L*(coeff (n+1) F).re = (coeff (n+1) U:ℤ) - L*(coeff n U:ℤ) + (coeff n F).re := by
  have hh := coeff_law_complex h
  constructor
  · simpa using congrA Complex.re hh.1
  · intro n
    simpa using congrA Complex.re (hh.2 n)

lemma coeff_real {L : ℝ} (hL : L ≠ 0) {F : SeriesC} {U : SeriesZ}
    (h : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (ιZ ℂ) U) :
    ∀ n, (coeff n F).im = 0 := by
  have hh := coeff_law_complex h
  intro n
  induction n with
  | zero =>
    have h0 := congrA Complex.im hh.1
    simpa [hL] using h0
  | succ n ih =>
    have h1 := congrA Complex.im (hh.2 n)
    simpa [ih,hL] using h1


-- SeedBranch

private lemma product_one (f g : SeriesC) :
    coeff 1 (f*g) = coeff 1 f*coeff 0 g + coeff 0 f*coeff 1 g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ,addC]

private lemma maps_one (U : SeriesZ) (h : map (ιZ ℂ) U = 1) : U = 1 := by
  apply PowerSeries.map_injective (f:=ιZ ℂ) injZ
  simpa using h

/-- The first two integer coefficients determine the first two Schur parameters
on the exceptional branch. This lemma exposes the actual complex coefficients. -/
lemma first_branch {L : ℝ} (hL : 1 < L) {F G : SeriesC} {U : SeriesZ}
    (u0 : coeff 0 U = 1) (u1 : coeff 1 U = 0)
    (seed : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (ιZ ℂ) U)
    (step : (1+C ((1/L:ℝ):ℂ)*X*G)*F = C ((1/L:ℝ):ℂ)+X*G) :
    coeff 0 G = -1 := by
  have lne : (L:ℂ) ≠ 0 := neR.mpr (by linarith)
  have h0 : (L:ℂ)*coeff 0 F = 1 := by
    have hh := congrA (coeff 0) seed
    simp only [sub_mul,one_mul,mulA,map_sub,coeff_C_mul,coeff_map] at hh
    simpa [c0PS,← c0PS
      (map (ιZ ℂ) U),coeff_map,u0] using hh
  have h1 : (L:ℂ)*coeff 1 F-coeff 0 F = -(L:ℂ) := by
    have hh := congrA (coeff 1) seed
    simpa [product_one,coeff_C,coeff_X,coeff_map,u0,u1,sub_eq_add_neg,addC] using hh
  have h2 : (coeff 0 G)*(1/L:ℂ)*coeff 0 F+coeff 1 F = coeff 0 G := by
    have hh := congrA (coeff 1) step
    simpa [product_one,coeff_C,coeff_X,addC,mulC,mul_left_comm,mulA] using hh
  have h3 : ((L:ℂ)^2 - 1)*(coeff 0 G + 1) = 0 := by
    field_simp at h2
    linear_combination (norm := ring_nf) -((L:ℂ))*h2 + (L:ℂ)*h1 + (coeff 0 G + 1)*h0
  have hz : (L:ℂ)^2 - 1 ≠ 0 := by
    have hsq : L^2-1 ≠ 0 := by nlinarith [mul_pos (by linarith : 0<L-1) (by linarith : 0<L+1)]
    exact_mod_cast hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_left hz)

lemma branch_impossible {L : ℝ} (hL : 1 < L) {F G : SeriesC} {U : SeriesZ}
    (hne : U ≠ 1)
    (seed : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X)*map (ιZ ℂ) U)
    (step : (1+C ((1/L:ℝ):ℂ)*X*G)*F = C ((1/L:ℝ):ℂ)+X*G)
    (terminal : G = C (-1)) : False := by
  have hL0 : (L:ℂ) ≠ 0 := neR.mpr (by linarith)
  rw [terminal] at step
  have h := congrA (λ q : SeriesC => C (L:ℂ)*q) step
  have ha : C (L:ℂ) * C ((1/L:ℝ):ℂ) = (1:SeriesC) := by
    rw [← mapProd]
    simp [hL0]
  have ht : (C (L:ℂ)-X)*F = (1-C (L:ℂ)*X) := by
    simp only [map_neg,map_one] at h
    linear_combination (norm := ring_nf) h + (X*F+1) * ha
  rw [ht] at seed
  have hz : 1-C (L:ℂ)*X ≠ (0:SeriesC) := by
    intro h
    have hh := congrA constantCoeff h
    simp at hh
  apply hne
  apply maps_one U
  apply mul_left_cancel₀ hz
  simpa using seed.symm


-- FirstException

set_option maxHeartbeats 1200000 in
/-- The only early analytically discarded branch of the exact integer tree. -/
lemma exception {L : ℝ} (hL : 1 < L) {F : ℂ → ℂ} (hF : Disc F)
    {U : SeriesZ} (hne : U ≠ 1)
    (seed : (C (L:ℂ)-X)*jet F = (1-C (L:ℂ)*X)*map (ιZ ℂ) U)
    (u0 : coeff 0 U = 1) : coeff 1 U ≠ 0 := by
  intro u1
  have lp : 0 < L := by linarith
  have hg : |1/L| < 1 := by rw [one_div,absEq (inv_pos.mpr lp)]; exact (invLt lp).mpr hL
  have hu : constantCoeff (map (ιZ ℂ) U) = 1 := by
    rw [← c0PS,coeff_map,u0,map_one]
  have hc := congrA constantCoeff seed
  have he : (L:ℂ)*F 0=1 := by simpa [hu,jet,← c0PS (jet F)] using hc
  have h0 : F 0 = ((1/L:ℝ):ℂ) := by
    push_cast
    apply (eq_div_iff (neR.mpr lp.ne')).mpr
    simpa [mulC] using he
  have ⟨G,hG,hs⟩ := schur_step hF h0 hg
  have hg0 := first_branch hL u0 u1 seed hs
  have hv : G 0 = -1 := by simpa [jet] using hg0
  have ht := terminal hG (by simp [hv])
  rw [hv] at ht
  exact branch_impossible hL hne seed hs ht


-- SchurPath
noncomputable section

set_option maxHeartbeats 1200000 in
private lemma path_pos {L:ℝ} (hl:1<L) {F:ℂ→ℂ} {U:SeriesZ}
    (realF:∀ n,(coeff n (jet F)).im=0)
    (law:∀ n,L*(coeff (n+1) (jet F)).re = (coeff (n+1) U:ℤ)-L*(coeff n U:ℤ)+(coeff n (jet F)).re)
    (ex:coeff 0 U=1 → coeff 1 U≠0) (depth:ℕ) {j:ℕ} {e:Exact} {G:ℂ→ℂ}
    (hist:e.coeff=history (jet F) (j+1)) (prev:e.previous=coeff j U)
    (pos:0<e.radius) (m:MatrixAt (j+1) e.numerator e.denominator e.radius (jet F) (jet G))
    (hg:Disc G) : Path L depth e :=by
  induction depth generalizing j e G with
  | zero=>exact Path.nil _
  | succ k ih=>
    let v:=coeff (j+1) U
    let g:=e.parameter L v
    have val:e.value L v=(coeff (j+1) (jet F)).re:=by
      dsimp only [Exact.value,v];rw [prev,hist]
      change (_- _+ (coeff j (jet F)).re)/L=_
      apply (div_eq_iff (by linarith : L≠0)).mpr
      linarith [law j]
    have hz:G 0=(g:ℂ):=by
      have hh:=m.next_coeff
      rw [historyMiddle hist realF m.plen m.denom] at hh
      have con:constantCoeff (jet G)=G 0:=by simp [jet]
      rw [con] at hh
      have re:coeff (j+1) (jet F)=((coeff (j+1) (jet F)).re:ℂ):=Complex.ext rfl (by simpa using realF (j+1))
      rw [re,←val] at hh
      change G 0=(((e.value L v-e.middle)/e.radius:ℝ):ℂ)
      push_cast
      apply (eq_div_iff (neR.mpr pos.ne')).mpr
      linear_combination -hh
    have bound:|g|≤1:=by simpa [hz,normR,normAbs] using (hg 0 (by simp)).2
    apply Path.cons v _ pos bound
    · intro strict
      obtain ⟨H,hH,step⟩:=schur_step hg hz strict
      have nz:e.coeff.isEmpty=false:=by simp [hist,history]
      have rad:0<e.radius*(1-g*g):=by
        apply mul_pos pos
        have h':g*g<1:=by simpa using mul_self_lt_mul_self (absPos g) strict
        nlinarith
      apply ih (j:=j+1) (G:=H)
      · simp [Exact.advance,hist,history,←val]
      · simp [Exact.advance,nz,v]
      · simpa [Exact.advance,nz,g] using rad
      · simpa [Exact.advance,nz,g] using m.next step
      · exact hH
    · constructor
      · intro empty;rw [hist] at empty;contradiction
      · intro len p1
        rw [hist,history_len] at len
        have zj:j=0:=by omega
        subst j
        exact ex (prev.symm.trans p1)

set_option maxHeartbeats 1200000 in
lemma seed_path {L:ℝ} (hL:1<L) (h:Seed L) (depth:ℕ) : Path L depth Exact.start :=by
  obtain ⟨F,U,hF,hu,hne,seed⟩:=h
  let P:=jet F
  have disc:Disc F:=λ z hz=>hF z hz.le
  obtain ⟨first,law⟩:=coeff_law seed
  have realF:=coeff_real (by linarith : L≠0) seed
  have ex:=exception hL disc hne seed
  cases depth with
  | zero=>exact Path.nil _
  | succ k=>
    let v:=coeff 0 U
    let g:=Exact.start.parameter L v
    have val:Exact.start.value L v=(coeff 0 (jet F)).re:=by
      have z:((coeff 0 U:ℤ):ℝ)/L=(coeff 0 (jet F)).re:=(div_eq_iff (by linarith : L≠0)).mpr (first.symm.trans (mulC ..))
      simpa [Exact.start,Exact.value,v] using z
    have hg:g=(coeff 0 (jet F)).re:=by simpa [g,Exact.parameter,Exact.middle,Exact.start] using val
    have at0:F 0=(g:ℂ):=by
      have hc : coeff 0 (jet F)=F 0:=by simp [jet]
      rw [hg,←hc]
      exact Complex.ext rfl (by simpa using realF 0)
    have bound:|g|≤1:=by simpa [at0,normR,normAbs] using (disc 0 (by simp)).2
    apply Path.cons v _ (by norm_num [Exact.start]) bound
    · intro strict
      obtain ⟨G,hG,step⟩:=schur_step disc at0 strict
      apply path_pos hL realF law ex (j:=0) (G:=G)
      · change [Exact.start.value L v]=[(coeff 0 (jet F)).re];rw [val]
      · rfl
      · change 0<1*(1-g*g)
        have h':g*g<1:=by simpa using mul_self_lt_mul_self (absPos g) strict
        nlinarith
      · exact matrix_one _ _ _ step
      · exact hG
    · constructor
      · intro _; rcases hu with h|h <;> simp [v,h]
      · simp [Exact.start]
end
end HarmonicSchur


namespace PackedSchur
open SchurCheck
def bits : ℕ := 224
def s : ℤ := Int.ofNat (1 <<< bits)
def width : ℕ := 2*bits+16
def base : ℕ := 1 <<< width
def bias : ℕ := 1 <<< (bits+14)
def mask : ℕ := (1 <<< (width-bits)) - 1
def l : Box := ⟨75657361388022162563153677056711363838767322599531940010671129847660,75657361388022162563153677056711363838767322599531940010671129847661⟩
def j : Box := positiveInv s l
def ce (v : ℤ) : ℤ := -((-v) >>> bits)
def center (a : Box) : ℤ := (a.lo+a.hi) >>> 1
structure S where
  depth : ℕ
  previous : ℤ
  value : Box
  ones : ℕ
  p : ℕ
  q : ℕ
  c : ℤ
  err : ℤ
  norm : ℤ
  cmax : ℤ
  cerr : ℤ
  rad : Box
deriving Repr

def st0 : S := ⟨0,0,zero,0,0,0,0,0,0,0,0,exactInt s 1⟩
def middle (σ : S) : Box :=
  let k := width*(σ.depth-2)
  let raw := ((σ.q:ℤ) - (bias*σ.ones:ℕ))*σ.c
  let mod := (((raw + (Int.ofNat (1 <<< k) >>> 1)) >>> k) + (base >>> 1)) % base - (base >>> 1)
  let v := if σ.depth<2 then 0 else -(mod >>> bits)
  let e := ce (σ.err*σ.cmax+(σ.norm+σ.err)*σ.cerr)
  ⟨v-e-1,v+e⟩
def bounds (σ : S) (m : Box) : ℤ × ℤ :=
  let center := sub (mul s l (add (exactInt s σ.previous) m)) σ.value
  let wd := mul s l σ.rad
  (ce (center.lo-wd.hi),(center.hi+wd.hi) >>> bits)
def child (σ : S) (m : Box) (v : ℤ) : Box × Box :=
  let val := mul s (add (sub (exactInt s v) (timesInt l σ.previous)) σ.value) j
  (val,mul s (sub val m) (positiveInv s σ.rad))
def linear (p q r : ℕ) (g : ℤ) : ℕ :=
  let val := (Int.ofNat p <<< bits) + g * ((q:ℤ)-(bias*r:ℕ))
  (val.toNat >>> bits) &&& (mask*r)
def adv (σ : S) (v : ℤ) (y g : Box) : S :=
  let ga := center g
  let va := center y
  let ge := g.hi-ga
  let r := (σ.ones <<< width)+1
  let power := 1 <<< (width*σ.depth)
  let p := σ.p+bias*power
  let q := (σ.q <<< width)+bias
  let pn := if σ.depth=0 then (ga+bias).toNat else linear p q r ga
  let qn := if σ.depth=0 then s.toNat + bias else linear q p r ga
  let e := if σ.depth=0 then ge else ce ((s+|ga|)*σ.err+ge*σ.norm)+σ.depth+1
  let norm := if σ.depth=0 then s else ce ((s + max (-g.lo) g.hi)*σ.norm)
  ⟨σ.depth+1,v,y,r,pn,qn,(σ.c <<< width)+va,e,norm,max σ.cmax (max (-y.lo) y.hi),
   max σ.cerr (y.hi-va),mul s σ.rad (sub (exactInt s 1) (mul s g g))⟩
def skip (σ : S) (v : ℤ) : Bool :=
  σ.depth==0 && decide (v≤0) || σ.depth==1 && σ.previous==1 && v==0
def safe (σ : S) : Bool :=
  let M := σ.norm+σ.err
  decide (0 < σ.rad.lo ∧ 2*M ≤ bias ∧ ((bias:ℤ)+2*M)*s < base ∧
       4*M*(σ.cmax+σ.cerr) < base)

def check : ℕ → S → Bool
  | 0,_ => false
  | k+1,σ =>
    if !safe σ then false else
    let m := middle σ
    let (a,b) := bounds σ m
    let count := (b-a+1).toNat
    if 12<count then false else
    (List.range count).all λ i ↦
      let v := a+i
      if skip σ v then true else
      let (y,g) := child σ m v
      if g.hi < -s ∨ s<g.lo then true else
      if -s<g.lo ∧ g.hi<s then check k (adv σ v y g) else false

end PackedSchur

section

/-! STATUS: PARTIAL. Exact coefficientwise binary truncation for radix-packed natural numbers.
Kronecker substitution is classical. These identities support an ordinary-kernel Schur test. -/
namespace PackedDigits

def pack (w : ℕ) : NList → ℕ
  | [] => 0
  | x :: ξ => 2^w * pack w ξ + x

def ones (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2^w * ones w n + 1

def repmask (w k n : ℕ) : ℕ := (2^(w-k)-1) * ones w n

lemma round_all {w k : ℕ} (hk : k ≤ w) (ξ : NList) (bound : ∀ x ∈ ξ, x < 2^w) :
    ((pack w ξ >>> k) &&& repmask w k ξ.length) = pack w (ξ.map (· >>> k)) := by
  induction ξ with
  | nil => simp [pack,repmask,ones]
  | cons x ξ ih =>
    have hx := bound x (by simp)
    have ih' := ih (by intro y hy; exact bound y (by simp [hy]))
    have hsm : 2^(w-k)-1 < 2^w := by
      have hp : 0<2^(w-k) := by positivity
      have hle : (2:ℕ)^(w-k) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hxx : x >>> k < 2^w := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
    have hm : repmask w k (ξ.length+1) = 2^w * repmask w k ξ.length + (2^(w-k)-1) := by
      simp [repmask,ones]; ring
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [lenC, List.map_cons, pack, hm,Nat.testBit_and,Nat.testBit_shiftRight,
      testAdd _ hsm, testAdd _ hx,
      testAdd _ hxx, Nat.testBit_two_pow_sub_one]
    by_cases hl : i < w
    · simp only [if_pos hl]
      by_cases hs : i < w-k
      · simp [hs,show k+i<w by omega]
      · have hz : x.testBit (k+i) = false := Nat.testBit_lt_two_pow (hx.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hs,hz]
    · have hhi : ¬ k+i<w := by omega
      have eq := congrA (λ t : ℕ => t.testBit (i-w)) ih'
      simpa [hl,hhi,Nat.testBit_shiftRight,show k+i-w=k+(i-w) by omega] using eq

end PackedDigits
end

namespace PackedDigits

def code (b : ℤ) : ZList → ℤ
  | [] => 0
  | x :: ξ => x + b * code b ξ

lemma split_code (b : ℤ) (ξ : ZList) (k : ℕ) :
    code b ξ = code b (ξ.take k) + b^k * code b (ξ.drop k) := by
  induction k generalizing ξ with
  | zero => simp [code]
  | succ n ih =>
    cases ξ with
    | nil => simp [code]
    | cons x ξ =>
      simp only [code,List.take_succ_cons,List.drop_succ_cons]
      nth_rw 1 [ih ξ]
      ring

lemma code_small {b : ℤ} (hb : 2≤b) {ξ : ZList} (h : ∀ x ∈ ξ, 4*|x|<b) :
    2*|code b ξ| < b^ξ.length := by
  induction ξ with
  | nil => simp [code]
  | cons x ξ ih =>
    have hx := h x (by simp)
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    have h₁ := triLe x (b*code b ξ)
    rw [abs_mul,abs_of_nonneg (by omega : 0≤b)] at h₁
    simp only [code,lenC,powS]
    nlinarith [prodPos (sub_nonneg.mpr (by omega : 2*|code b ξ|+1 ≤ b^ξ.length))
      (show 0≤b by omega)]

lemma centered_digit {b : ℤ} (hb : 2≤b) (ξ : ZList) (k : ℕ)
    (h : ∀ x ∈ ξ,4*|x|<b) :
    ((((code b ξ + (b^k)/2)/(b^k)) + b/2) % b - b/2) = ξ[k]?.getD 0 := by
  let p := b^k
  let lo := code b (ξ.take k)
  have hp : 0 < p := pow_pos (by omega) _
  have he : code b ξ = lo+p*code b (ξ.drop k) := split_code b ξ k
  have hsmall := code_small hb (ξ:=ξ.take k) (by intro x hx; exact h x (List.mem_of_mem_take hx))
  have hlen : (ξ.take k).length ≤ k := by simp
  have hpow : b^(ξ.take k).length ≤ p := pow_le_pow_right₀ (by omega : (1:ℤ) ≤ b) hlen
  have hLo : 2*|lo| < p := hsmall.trans_le hpow
  have hpos : 0 ≤ lo + p/2 := by have := neg_abs_le lo; omega
  have hlt : lo+p/2 < p := by have := le_abs_self lo; omega
  have hq : (code b ξ + p/2)/p = code b (ξ.drop k) := by
    rw [he,show lo+p*code b (ξ.drop k)+p/2=(lo+p/2)+code b (ξ.drop k)*p by ring,
      Int.add_mul_ediv_right _ _ hp.ne',Int.ediv_eq_zero_of_lt hpos hlt,zero_add]
  change (((code b ξ+p/2)/p + b/2)%b - b/2) = _
  rw [hq]
  have hd : (ξ.drop k).head? = ξ[k]? := by simp
  rw [←hd]
  cases heq : ξ.drop k with
  | nil => simp [code,Int.emod_eq_of_lt (show 0 ≤ b/2 by omega) (show b/2<b by omega)]
  | cons x xt =>
    have xm : x ∈ ξ := List.mem_of_mem_drop (by rw [heq]; simp)
    have hx := h x xm
    have lo : 0≤x+b/2 := by have := neg_abs_le x; omega
    have hi : x+b/2<b := by have := le_abs_self x; omega
    simp only [code,List.head?_cons,Option.getD_some]
    rw [show x+b*code b xt+b/2 = (x+b/2)+b*(code b xt) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt lo hi]
    omega


def padadd : ZList → ZList → ZList
  | [], r => r
  | q, [] => q
  | x::ξ, y::η => (x+y)::padadd ξ η

def mult (ξ η : ZList) : ZList :=
  match ξ with
  | [] => []
  | x :: ξ => padadd (η.map λ y ↦ x*y) (0::mult ξ η)

def mag (ξ : ZList) : ℤ := (ξ.map abs).sum

def coord (ξ : ZList) (k : ℕ) := ξ[k]?.getD 0

@[simp] theorem coord_cons_zero (x : ℤ) (ξ : ZList) : coord (x::ξ) 0 = x := rfl
@[simp] theorem coord_cons_succ (x : ℤ) (ξ : ZList) (k : ℕ) : coord (x::ξ) (k+1) = coord ξ k := rfl
@[simp] theorem coord_nil (k : ℕ) : coord [] k = 0 := by cases k <;> rfl
@[simp] theorem mag_cons (x : ℤ) (ξ : ZList) : mag (x::ξ) = |x|+mag ξ := by simp [mag]
@[simp] theorem mag_nil : mag [] = 0 := rfl

lemma mag_nonneg (ξ : ZList) : 0 ≤ mag ξ := by
  induction ξ <;> simp_all [add_nonneg,absPos]

lemma coord_padadd (ξ η : ZList) (k : ℕ) :
    coord (padadd ξ η) k = coord ξ k + coord η k := by
  induction ξ generalizing η k with
  | nil => simp [padadd]
  | cons x ξ ih =>
    cases η with
    | nil => simp [padadd]
    | cons y η => cases k <;> simp [padadd,ih]

lemma coord_scale (ξ : ZList) (x : ℤ) (k : ℕ) :
    coord (ξ.map (x*·)) k = x*(coord ξ k) := by
  induction ξ generalizing k with
  | nil => simp
  | cons y η ih => cases k <;> simp [ih]

lemma code_padadd (base : ℤ) (ξ η : ZList) :
    code base (padadd ξ η) = code base ξ + code base η := by
  induction ξ generalizing η with
  | nil => simp [padadd,code]
  | cons x ξ ih =>
    cases η with
    | nil => simp [padadd,code]
    | cons y η => simp only [padadd,code,ih]; ring

lemma code_scale (base a : ℤ) (ξ : ZList) :
    code base (ξ.map (a*·)) = a*code base ξ := by
  induction ξ <;> simp_all [code,mul_add,mul_left_comm]

lemma code_mult (base : ℤ) (ξ η : ZList) :
    code base (mult ξ η) = code base ξ * code base η := by
  induction ξ with
  | nil => simp [code,mult]
  | cons x ξ ih => simp only [mult,code_padadd,code_scale,code,ih]; ring

lemma coeff_bound (ξ η : ZList) {M : ℤ} (hM : 0≤M)
    (h : ∀ k, |coord η k| ≤ M) (k : ℕ) : |coord (mult ξ η) k| ≤ mag ξ*M := by
  induction ξ generalizing k with
  | nil => simp [mult]
  | cons x ξ ih =>
    rw [mult, coord_padadd, coord_scale, mag_cons, add_mul]
    apply (triLe ..).trans
    apply sumLe
    · simpa [abs_mul] using mulL (h k) (absPos x)
    · cases k with
      | zero => simpa using prodPos (mag_nonneg ξ) hM
      | succ k => exact ih k

lemma extracted {base : ℤ} (hb : 2≤base) (ξ η : ZList) (k : ℕ)
    {M : ℤ} (hm : 0≤M) (h : ∀ i, |coord η i|≤M) (bound : 4*(mag ξ*M)<base) :
    (((code base ξ * code base η + (base^k)/2)/(base^k))+base/2)%base-base/2 =
        coord (mult ξ η) k := by
  rw [←code_mult]; apply centered_digit hb
  intro x hx
  have ⟨i,hi,hei⟩ := memAt.mp hx
  have := coeff_bound ξ η hm h i
  simpa [coord,List.getElem?_eq_getElem hi,hei] using (show 4*|coord (mult ξ η) i| < base by omega)


lemma coord_mult_zero (ξ η : ZList) :
    coord (mult ξ η) 0 = coord ξ 0 * coord η 0 := by
  cases ξ <;> simp [mult,coord_padadd,coord_scale]

lemma coord_mult_succ (x : ℤ) (ξ η : ZList) (k : ℕ) :
    coord (mult (x::ξ) η) (k+1) = x*coord η (k+1)+coord (mult ξ η) k := by
  simp [mult,coord_padadd,coord_scale]

lemma coord_mult_cons_right (ξ η : ZList) (y : ℤ) (k : ℕ) :
    coord (mult ξ (y::η)) (k+1) = coord ξ (k+1)*y + coord (mult ξ η) k := by
  induction ξ generalizing k with
  | nil => simp [mult]
  | cons x ξ ih =>
    cases k with
    | zero => simp [coord_mult_succ,coord_mult_zero,addC]
    | succ k => simp only [coord_mult_succ,coord_cons_succ,ih]; ring

lemma coord_mult_comm (ξ η : ZList) (k : ℕ) :
    coord (mult ξ η) k = coord (mult η ξ) k := by
  induction ξ generalizing k with
  | nil =>
    have h (η : ZList) (i : ℕ) : coord (mult η []) i = 0 := by
      induction η generalizing i with
      | nil => simp [mult]
      | cons y η ih => cases i <;> simp [coord_mult_zero,coord_mult_succ,ih]
    simp [h,mult]
  | cons x ξ ih =>
    cases k <;> simp [coord_mult_zero,coord_mult_succ,coord_mult_cons_right,ih,mulC]

def dot (ξ η : ZList) := (zipW (·*·) ξ η).sum

lemma coord_append_last (ξ : ZList) (v : ℤ) (tail : ZList) :
    coord (ξ++v::tail) ξ.length = v := by
  induction ξ <;> simp_all

lemma prefix_dot (ξ η extra tail : ZList) (hlen : ξ.length=η.length) (hpos : ξ≠[]) :
    coord (mult (ξ++extra) (η.reverse++tail)) (ξ.length-1) = dot ξ η := by
  induction ξ generalizing η extra tail with
  | nil => contradiction
  | cons x ξ ih =>
    cases η with
    | nil => simp at hlen
    | cons y η =>
      have hl : ξ.length=η.length := by simpa using hlen
      have he : (y::η).reverse++tail = η.reverse++y::tail := by simp
      have hv : coord (η.reverse++y::tail) ξ.length = y := by
        rw [hl,←List.length_reverse (as:=η)]; apply coord_append_last
      simp only [lenC,Nat.add_sub_cancel,List.cons_append,he]
      cases ξ with
      | nil =>
        have : η=[] := (len0.mp (by simpa using hl.symm))
        subst η; simp [dot,coord_mult_zero]
      | cons u us =>
        have h := ih η extra (y::tail) hl (by simp)
        simp only [lenC, Nat.add_sub_cancel] at h
        simp only [lenC] at hv ⊢
        rw [coord_mult_succ,hv,h]
        simp [dot]

end PackedDigits

namespace PackedSchur
open PackedDigits

def Enc (p : ℕ) (ξ : ZList) : Prop := (p:ℤ) = code base ξ + (bias:ℤ)*ones width ξ.length

def rounded (g : ℤ) (ξ η : ZList) :=
  zipW (λ x y ↦ x + (g*y)/s) ξ η

def raw (g : ℤ) (ξ η : ZList) :=
  zipW (λ x y ↦ ((bias:ℤ)+x)*s+g*y) ξ η

lemma base_two : base = 2^width := by simp [base,shlN]
lemma s_two : s = (2:ℤ)^bits := by simp [s,shlN]
lemma spos : 0 < s := by rw [s_two]; positivity

lemma code_raw {ξ η : ZList} (h : ξ.length=η.length) (g : ℤ) :
    code base (raw g ξ η) = (code base ξ + (bias:ℤ)*ones width ξ.length)*s + g*code base η := by
  induction ξ generalizing η with
  | nil => cases η  <;> simp_all [raw,code,ones]
  | cons x ξ ih =>
    cases η with
    | nil => simp at h
    | cons y η =>
      simp only [lenC,Nat.add_right_cancel_iff] at h
      change _+ (base:ℤ)*code base (raw g ξ η) = _
      rw [ih h]
      simp only [code,ones,lenC,addN,Nat.cast_mul,Nat.cast_one,←base_two]; simp only [base_two,Nat.cast_pow,ofN]; ring

lemma code_raw_div {ξ η : ZList} (h : ξ.length=η.length) (g : ℤ) :
    code base ((raw g ξ η).map (·/s)) = code base (rounded g ξ η) + (bias:ℤ)*ones width ξ.length := by
  induction ξ generalizing η with
  | nil => cases η  <;> simp_all [raw,rounded,code,ones]
  | cons x ξ ih =>
    cases η with
    | nil => simp at h
    | cons y η =>
      have hl : ξ.length=η.length := by simpa using h
      change (((bias:ℤ)+x)*s+g*y)/s+(base:ℤ)*code base ((raw g ξ η).map (·/s)) = _
      rw [ih hl]
      have hh : (((bias:ℤ)+x)*s+g*y)/s=bias+x+(g*y)/s := by
        rw [addC _ (g*y),Int.add_mul_ediv_right _ _ spos.ne',addC]
      rw [hh]
      simp only [rounded,List.zipWith_cons_cons,code,ones,lenC,addN,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,ofN,base_two]; ring

lemma raw_bounds {ξ η : ZList} {g M : ℤ} (hg : |g| ≤ s) (hm : 2*M ≤ bias)
    (hu : ((bias:ℤ)+2*M)*s < base) (hx : ∀ x ∈ ξ, |x| ≤ M) (hy : ∀ y ∈ η, |y| ≤ M) :
    ∀ z ∈ raw g ξ η, 0 ≤ z ∧ z < base := by
  intro z hz
  have ⟨k,hk,hk'⟩ := memAt.mp hz
  simp only [raw,List.length_zipWith,lt_min_iff] at hk
  have ⟨hkx,hky⟩ := hk
  let x := ξ[k]
  let y := η[k]
  have he : (bias+x)*s+g*y=z := by simpa [raw,x,y] using hk'
  have hax := hx x (List.getElem_mem ..)
  have hay := hy y (List.getElem_mem ..)
  have hg0 := absPos g
  have hy0 := absPos y
  have hg' := mul_le_mul hg hay hy0 spos.le
  rw [←abs_mul] at hg'
  have ⟨h1,h2⟩ := abs_le.mp hg'
  have ⟨h3,h4⟩ := abs_le.mp hax
  constructor
  · nlinarith [prodPos (by linarith : 0 ≤ (bias:ℤ)+x-M) spos.le]
  · nlinarith [prodPos (by linarith : 0 ≤ M-x) spos.le]

lemma code_toNat (ξ : ZList) (h : ∀ x ∈ ξ, 0 ≤ x) :
    (pack width (ξ.map Int.toNat) : ℤ)=code base ξ := by
  induction ξ with
  | nil => rfl
  | cons x ξ ih =>
    have ht := ih (λ a ha ↦ h a (by simp [ha]))
    have hx := h x (by simp)
    simp only [List.map_cons,pack,code,addN,Nat.cast_mul,Nat.cast_pow,ofN,ht, toN hx,base_two]; ring

lemma lane_round (ξ : ZList) (h : ∀ x ∈ ξ,0 ≤ x ∧ x < base) :
    (((((code base ξ).toNat >>> bits) &&& (mask*ones width ξ.length)) : ℕ):ℤ) =
        code base (ξ.map (·/s)) := by
  have eq := code_toNat ξ (λ x hx ↦ (h x hx).1)
  have heq : (code base ξ).toNat = pack width (ξ.map Int.toNat) := by rw [←eq]; rfl
  rw [heq]
  have rr := round_all (w:=width) (k:=bits) (by decide) (ξ.map Int.toNat) (by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have h' := h v hv
    rw [←base_two]; omega)
  simp only [List.length_map,repmask] at rr
  change ((pack width (ξ.map Int.toNat) >>> bits &&& ((1  <<<  (width-bits))-1)*ones width ξ.length : ℕ):ℤ)=_
  rw [show (1:ℕ)  <<<  (width-bits)=2^(width-bits) by simp [shlN],rr]
  have hk : (ξ.map Int.toNat).map (· >>> bits) = (ξ.map (·/s)).map Int.toNat := by
    simp only [List.map_map]; apply List.map_congr_left
    intro v hv
    have hp := (h v hv).1
    change v.toNat >>> bits = (v/s).toNat
    rw [Nat.shiftRight_eq_div_pow,s_two]
    lift v to ℕ using hp
    exact (congrA Int.toNat (Int.natCast_ediv _ _)).symm
  rw [hk]; apply code_toNat
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact Int.ediv_nonneg (h x hx).1 spos.le

lemma linear_enc {p q : ℕ} {ξ η : ZList} {g M : ℤ} (hp : Enc p ξ) (hq : Enc q η)
    (he : ξ.length=η.length) (hg : |g| ≤ s) (hm : 2*M ≤ bias) (hu : ((bias:ℤ)+2*M)*s < base)
    (hx : ∀ x ∈ ξ,|x| ≤ M) (hy : ∀ y ∈ η,|y| ≤ M) :
    Enc (linear p q (ones width ξ.length) g) (rounded g ξ η) := by
  have cd := code_raw he g
  have rr := lane_round (raw g ξ η) (raw_bounds hg hm hu hx hy)
  have shift : ((p:ℤ)  <<<  bits) = (p:ℤ)*s := by rw [Int.shiftLeft_eq,s_two]
  have eq : ((p:ℤ)  <<<  bits)+g*((q:ℤ)-(bias*ones width ξ.length:ℕ))=code base (raw g ξ η) := by
    rw [shift,hp,hq,←he]; push_cast; rw [cd]; ring
  have hlen : (raw g ξ η).length = ξ.length := by simp [raw,he]
  rw [hlen] at rr
  let t : ℤ := ((p:ℤ) <<< bits)+g*((q:ℤ)-(bias*ones width ξ.length:ℕ))
  change t = _ at eq
  change Enc ((t.toNat >>> bits) &&& (mask*ones width ξ.length)) _
  unfold Enc
  rw [eq]
  rw [rr,code_raw_div he]
  simp [rounded,he]


def norm1 (r : RList) : ℝ := (r.map (λ y ↦ |(s:ℝ)*y|)).sum
def dist1 (q : ZList) (r : RList) : ℝ :=
  (zipW (λ (u : ℤ) (y : ℝ) => |(u:ℝ)-(s:ℝ)*y|) q r).sum

@[simp] theorem norm1_cons (x : ℝ) (ξ : RList) : norm1 (x :: ξ)=|(s:ℝ)*x|+norm1 ξ := by simp [norm1]
@[simp] theorem dist1_cons (x : ℤ) (y : ℝ) (ξ : ZList) (η : RList) :
    dist1 (x::ξ) (y::η)=|(x:ℝ)-(s:ℝ)*y|+dist1 ξ η := by simp [dist1]
@[simp] theorem norm1_nil : norm1 []=0 := rfl
@[simp] theorem dist1_nil (η : RList) : dist1 [] η=0 := rfl

lemma srpos : 0<(s:ℝ) := mod_cast spos

lemma ce_bounds (t : ℤ) : t ≤ ce t*s ∧ ce t*s < t+s := by
  rw [ce,shrZ]; push_cast; rw [←s_two]
  have h := Int.ediv_mul_le (-t) spos.ne'
  have h' := divUB (a:=-t) spos
  constructor <;> nlinarith

lemma floor_error (t : ℤ) : |s*(t/s)-t| ≤ s := by
  have h := Int.ediv_mul_le t spos.ne'
  have h' := divUB (a:=t) spos
  apply abs_le.mpr; constructor <;> nlinarith

lemma point_error (a b g : ℤ) (x y z : ℝ) :
    (s:ℝ)*|(a+(g*b)/s:ℤ)-(s:ℝ)*(x+z*y)| ≤
    (s:ℝ)*|(a:ℝ)-(s:ℝ)*x|+|(g:ℝ)| *|(b:ℝ)-(s:ℝ)*y|+
    |(g:ℝ)-(s:ℝ)*z| *|(s:ℝ)*y|+s := by
  have hr : |(s:ℝ)*(((g*b)/s:ℤ):ℝ)-(g:ℝ)*b| ≤ s := by
    exact_mod_cast floor_error (g*b)
  rw [←absEq srpos, ←abs_mul,absEq srpos]
  push_cast
  calc
    _ = |(s:ℝ)*((a:ℝ)-(s:ℝ)*x)+(g:ℝ)*((b:ℝ)-(s:ℝ)*y)+
          ((g:ℝ)-(s:ℝ)*z)*((s:ℝ)*y)+((s:ℝ)*(((g*b)/s:ℤ):ℝ)-(g:ℝ)*b)| := by congr 1; ring
    _ ≤ _ := by
      apply (triLe ..).trans; apply sumLe _ hr
      apply (triLe ..).trans; rw [abs_mul ((g:ℝ)-(s:ℝ)*z)]
      apply add_le_add_left
      apply (triLe ..).trans; simp [abs_mul,absEq srpos]

def realStep (g : ℝ) (ξ η : RList) := zipW (λ x y ↦ x+g*y) ξ η

lemma step_error (a b : ZList) (x y : RList) (g : ℤ) (z : ℝ)
    (hb : a.length=b.length) (hx : a.length=x.length) (hy : a.length=y.length) :
    (s:ℝ)*dist1 (rounded g a b) (realStep z x y) ≤
       s*dist1 a x + |(g:ℝ)| *dist1 b y + |(g:ℝ)-(s:ℝ)*z| *norm1 y+a.length*s := by
  induction a generalizing b x y with
  | nil =>
    have hb0 := len0.mp hb.symm
    have hx0 := len0.mp hx.symm
    have hy0 := len0.mp hy.symm
    subst b; subst x; subst y; simp [rounded,realStep]
  | cons h t ih =>
    cases b with
    | nil => simp at hb
    | cons b bs =>
      cases x with
      | nil => simp at hx
      | cons k ks =>
        cases y with
        | nil => simp at hy
        | cons u us =>
          have ih' := ih bs ks us (by simpa using hb) (by simpa using hx) (by simpa using hy)
          have h' := point_error h b g k u z
          change (s:ℝ)*dist1 (_::_) (_::_ ) ≤ _
          simp only [dist1_cons,norm1_cons,lenC,addN,Nat.cast_one]
          unfold rounded realStep at ih'
          linarith only [ih',h']

lemma step_norm (x y : RList) (z : ℝ) (h : x.length=y.length) :
    norm1 (realStep z x y) ≤ norm1 x+|z| *norm1 y := by
  induction x generalizing y with
  | nil =>
    have := len0.mp h.symm; subst y; simp [realStep]
  | cons a ξ ih =>
    cases y with
    | nil => simp at h
    | cons b η =>
      have hh := ih η (by simpa using h)
      change norm1 ((a+z*b)::_) ≤ _
      simp only [norm1_cons]
      calc
        _ ≤ |(s:ℝ)*a|+|z| *|(s:ℝ)*b|+norm1 (realStep z ξ η) := by
          apply add_le_add_left
          rw [show (s:ℝ)*(a+z*b)=s*a+z*(s*b) by ring]
          simpa [abs_mul] using triLe ((s:ℝ)*a) (z*(s*b))
        _ ≤ _ := by linarith only [hh]


def Coeffs (M E : ℤ) (q : ZList) (r : RList) :=
  List.Forall₂ (λ (z : ℤ) (y : ℝ) => |(s:ℝ)*y| ≤ M ∧ |(z:ℝ)-(s:ℝ)*y| ≤ E) q r

def realDot (ξ η : RList) := (zipW (·*·) ξ η).sum

lemma mag_bound {q : ZList} {r : RList} (h : q.length=r.length) :
    (mag q : ℝ) ≤ norm1 r + dist1 q r := by
  induction q generalizing r with
  | nil => cases r <;> simp_all
  | cons x ξ ih =>
    cases r with
    | nil => simp at h
    | cons y η =>
      have ht := ih (show ξ.length=η.length by simpa using h)
      have ha := triLe ((s:ℝ)*y) ((x:ℝ)-s*y)
      rw [show (s:ℝ)*y+((x:ℝ)-s*y)=x by ring] at ha
      simp only [mag_cons,Int.cast_add,Int.cast_abs,norm1_cons,dist1_cons]
      linarith

lemma dot_error {M E : ℤ} {q : ZList} {x : RList} (lq : q.length=x.length)
    (c : ZList) (y : RList) (h : Coeffs M E c y) (hM : 0≤M) (hE : 0≤E) :
    |(dot q c : ℝ)-(s:ℝ)^2 * realDot x y| ≤ dist1 q x*M+mag q*E := by
  induction q generalizing x c y with
  | nil => cases x <;> simp_all [dot,realDot]
  | cons a q ih =>
    cases x with
    | nil => simp at lq
    | cons b x =>
      have lq' : q.length=x.length := by simpa using lq
      cases h with
      | nil =>
        simp only [dot,realDot,List.zipWith_nil,List.sum_nil,Int.cast_zero,mul_zero,sub_zero,abs_zero]
        have ha : 0 ≤ dist1 (a::q) (b::x) := by
          apply List.sum_nonneg; intro v hv
          have ⟨i,hi,hh⟩ := memAt.mp hv
          simp only [List.getElem_zipWith] at hh; rw [←hh]; exact absPos _
        exact add_nonneg (prodPos ha (mod_cast hM)) (by exact_mod_cast prodPos (mag_nonneg _) hE)
      | cons h0 ht =>
        rename_i z v c y
        have ih' := ih lq' c y ht
        have hA : |(a:ℝ)*z - (s:ℝ)^2*(b*v)| ≤ |(a:ℝ)-s*b| *(M:ℝ)+|(a:ℝ)| *(E:ℝ) := by
          rw [show (a:ℝ)*z-(s:ℝ)^2*(b*v)=((a:ℝ)-s*b)*(s*v)+a*(z-s*v) by ring]
          apply (triLe ..).trans
          rw [abs_mul ((a:ℝ)-s*b),abs_mul (a:ℝ)]
          exact sumLe (mulL h0.1 (absPos _))
            (mulL h0.2 (absPos _))
        change |((a*z+dot q c:ℤ):ℝ)-(s:ℝ)^2*(b*v+realDot x y)| ≤ _
        push_cast
        rw [show (a:ℝ)*z+dot q c-(s:ℝ)^2*(b*v+realDot x y) =
          ((a:ℝ)*z-(s:ℝ)^2*(b*v))+(dot q c-(s:ℝ)^2*realDot x y) by ring]
        apply (triLe ..).trans
        simp only [dist1_cons,mag_cons,Int.cast_add,Int.cast_abs]
        linarith only [hA,ih']


open PackedDigits SchurCheck

structure Data (σ : S) (e : Exact) (p q c : ZList) : Prop where
  np : p.length = σ.depth
  nq : q.length = σ.depth
  nc : c.length = σ.depth
  np' : p.length = e.numerator.length
  nq' : q.length = e.denominator.length
  nc' : c.length = e.coeff.length
  previous : σ.previous=e.previous
  ones_eq : σ.ones=ones width σ.depth
  ep : Enc σ.p p
  eqr : Enc σ.q q.reverse
  ec : σ.c=code base c
  enp : dist1 p e.numerator ≤ σ.err
  enq : dist1 q e.denominator ≤ σ.err
  bp : norm1 e.numerator ≤ σ.norm
  bq : norm1 e.denominator ≤ σ.norm
  coeffs : Coeffs σ.cmax σ.cerr c e.coeff
  val : Covers s σ.value (e.coeff.headD 0)
  rad : Covers s σ.rad e.radius
  cmax0 : 0 ≤ σ.cmax
  cerr0 : 0 ≤ σ.cerr
  err0 : 0 ≤ σ.err
  norm0 : 0 ≤ σ.norm

def Tracks (σ : S) (e : Exact) : Prop := ∃ p q c, Data σ e p q c

lemma initial_tracks : Tracks st0 Exact.start := by
  refine ⟨[],[],[],?_⟩
  constructor <;> first | rfl | exact .nil | decide | norm_num [st0,Exact.start,norm1,dist1,Enc,code,ones,Covers,
    SchurCheck.zero,exactInt]

lemma coeff_size {M E : ℤ} {c : ZList} {r : RList} (h : Coeffs M E c r)
    (hM : 0≤M) (hE : 0≤E) (i : ℕ) : |coord c i| ≤ M+E := by
  induction h generalizing i with
  | nil => simp [add_nonneg hM hE]
  | cons hb ht ih =>
    cases i with
    | succ i => exact ih i
    | zero =>
      rename_i a b as bs
      rw [coord_cons_zero]
      have hx := triLe ((s:ℝ)*b) ((a:ℝ)-(s:ℝ)*b)
      have he : (s:ℝ)*b+(a-(s:ℝ)*b)=a := by ring
      rw [he] at hx
      exact_mod_cast (show |(a:ℝ)| ≤ M+(E:ℝ) by linarith only [hb.1,hb.2,hx])

lemma int_row_bound {σ e p q c} (h : Data σ e p q c) :
    mag p ≤ σ.norm+σ.err ∧ mag q ≤ σ.norm+σ.err := by
  constructor
  · exact_mod_cast (mag_bound h.np').trans (sumLe h.bp h.enp)
  · exact_mod_cast (mag_bound h.nq').trans (sumLe h.bq h.enq)

lemma mem_le_mag {ξ : ZList} {v : ℤ} (hv : v ∈ ξ) : |v| ≤ mag ξ := by
  induction ξ with
  | nil => simp at hv
  | cons x ξ ih =>
    simp only [mag_cons,List.mem_cons] at *
    rcases hv with rfl|h
    · linarith [mag_nonneg ξ]
    · exact (ih h).trans (le_add_of_nonneg_left (absPos _))

@[simp] theorem mag_reverse (ξ : ZList) : mag ξ.reverse = mag ξ := by simp [mag,List.map_reverse]
@[simp] theorem norm_reverse (ξ : RList) : norm1 ξ.reverse = norm1 ξ := by simp [norm1,List.map_reverse]

lemma dist_reverse (ξ : ZList) (rs : RList) (h : ξ.length=rs.length) :
    dist1 ξ.reverse rs.reverse = dist1 ξ rs := by
  dsimp [dist1]
  rw [←List.reverse_zipWith h,List.sum_reverse]

lemma dist_tail {x : ZList} {r : RList} (h : x.length=r.length) :
    dist1 x.tail r.tail ≤ dist1 x r := by
  cases x <;> cases r <;> simp_all [dist1,absPos]

@[simp] theorem dist_pad (ξ : ZList) (rs : RList) (h : ξ.length=rs.length) :
    dist1 (ξ++[0]) (rs++[0]) = dist1 ξ rs := by
  simp [dist1,List.zipWith_append h]
@[simp] theorem norm_pad (rs : RList) : norm1 (rs++[0]) = norm1 rs := by simp [norm1]

lemma mag_tail (q : ZList) : mag q.tail ≤ mag q := by
  cases q <;> simp [absPos]

lemma take_dot (ξ cs : ZList) : dot (cs.take ξ.length) ξ = dot ξ cs := by
  induction ξ generalizing cs with
  | nil => simp [dot]
  | cons x ξ ih =>
    cases cs with
    | nil => simp [dot]
    | cons c cs => change c*x+dot (cs.take ξ.length) ξ=x*c+dot ξ cs; rw [ih,mulC]

lemma mid_integer (q c : ZList) (hlen : q.length=c.length) (hl : 2≤q.length) :
    coord (mult q.reverse c) (q.length-2) = dot q.tail c := by
  have hq : q ≠ [] := by intro e; simp [e] at hl
  obtain ⟨a,qt,rfl⟩ := List.exists_cons_of_ne_nil hq
  have hq' : qt ≠ [] := by intro h; simp [h] at hl
  have hc : c = c.take qt.length ++ c.drop qt.length := (List.take_append_drop ..).symm
  have hlen' : (c.take qt.length).length=qt.length := by simp only [lenC] at hlen; simp [List.length_take]; omega
  rw [coord_mult_comm]
  nth_rw 1 [hc]
  rw [List.reverse_cons]
  have hd := prefix_dot (c.take qt.length) qt (c.drop qt.length) [a] hlen' (by
    intro h; rw [h] at hlen'; exact hq' (len0.mp hlen'.symm))
  rw [hlen'] at hd
  rw [show (a::qt).length-2=qt.length-1 by simp,hd]
  exact take_dot qt c


lemma fold_sub_eq (l : RList) (x : ℝ) : l.foldl (·-·) x = x-l.sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,List.sum_cons,ih]; ring

lemma mid_eq (e : Exact) : e.middle = -realDot e.denominator.tail e.coeff := by
  simp [Exact.middle,fold_sub_eq,realDot]

lemma placement (σ : S) (e : Exact) (p q c : ZList) (h : Data σ e p q c)
    (hs : safe σ=true) (hn : 2 ≤ σ.depth) :
    let k := width*(σ.depth-2)
    let raw := ((σ.q:ℤ)-(bias*σ.ones:ℕ))*σ.c
    (((raw+(Int.ofNat (1 <<< k) >>> 1)) >>> k)+(base >>> 1))%base-(base >>> 1) = dot q.tail c := by
  dsimp only
  have guards := of_decide_eq_true hs
  have full : 4*(mag q.reverse*(σ.cmax+σ.cerr)) < base := by
    rw [mag_reverse]
    calc
      _ ≤ 4*((σ.norm+σ.err)*(σ.cmax+σ.cerr)) :=
        mulL (mulR₀ (int_row_bound h).2 (by linarith [h.cmax0,h.cerr0])) (by decide)
      _ < _ := by simpa [mulA] using guards.2.2.2
  have eq := extracted (base:=(base:ℤ)) (by decide) q.reverse c (σ.depth-2)
    (show 0 ≤ σ.cmax+σ.cerr by linarith [h.cmax0,h.cerr0]) (coeff_size h.coeffs h.cmax0 h.cerr0) full
  have heq : (σ.q:ℤ)-(bias*σ.ones:ℕ)=code base q.reverse := by
    rw [h.eqr,h.ones_eq,←h.nq,List.length_reverse]; push_cast; ring
  have base_z : (base:ℤ) = (2:ℤ)^width := by rw [base_two]; push_cast; rfl
  have pow_z : (base:ℤ)^(σ.depth-2) = (2:ℤ)^(width*(σ.depth-2)) := by rw [base_z,pow_mul]
  have shift : ((Int.ofNat (1 <<< (width*(σ.depth-2)))) >>> 1)=(base:ℤ)^(σ.depth-2)/2 := by
    change ((↑(1 <<< (width*(σ.depth-2)) : ℕ):ℤ) >>> (1:ℕ)) = _
    rw [shrZ,shlN,pow_z]; simp
  have hz : (↑(base >>> (1:ℕ)):ℤ)=(base:ℤ)/2 := by rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl
  rw [heq,h.ec,shift,hz,shrZ]
  push_cast
  rw [←pow_z,eq,←h.nq,mid_integer q c (h.nq.trans h.nc.symm) (by simpa [h.nq] using hn)]

lemma scalar_mid {t E : ℤ} {D : ℝ} (h : |(t:ℝ)-(s:ℝ)^2*D| ≤ E) :
    Covers s ⟨-(t >>> bits)-ce E-1,-(t >>> bits)+ce E⟩ (-D) := by
  rw [shrZ]
  push_cast
  rw [←s_two]
  have hh : (E:ℝ) ≤ (ce E:ℝ)*s := mod_cast (ce_bounds E).1
  have hf : (↑(t/s):ℝ)*s ≤ (t:ℝ) := mod_cast Int.ediv_mul_le t spos.ne'
  have hg : (t:ℝ)<((↑(t/s):ℝ)+1)*s := mod_cast divUB (a:=t) spos
  rcases abs_le.mp h with ⟨hl,hu⟩
  constructor
  · push_cast; apply (le_of_mul_le_mul_right _ srpos); nlinarith
  · push_cast; apply (le_of_mul_le_mul_right _ srpos); nlinarith

lemma middle_sound {σ e p q c} (h : Data σ e p q c) (hs : safe σ=true) :
    Covers s (middle σ) e.middle := by
  let E := σ.err*σ.cmax+(σ.norm+σ.err)*σ.cerr
  have ht : |(dot q.tail c:ℝ)-(s:ℝ)^2*realDot e.denominator.tail e.coeff| ≤ E := by
    have hl : q.tail.length=e.denominator.tail.length := by simp [h.nq']
    have h' := dot_error hl c e.coeff h.coeffs h.cmax0 h.cerr0
    have he : dist1 q.tail e.denominator.tail ≤ σ.err := (dist_tail h.nq').trans h.enq
    have hm : (mag q.tail:ℝ) ≤ σ.norm+σ.err := mod_cast (mag_tail q).trans (int_row_bound h).2
    apply h'.trans
    dsimp [E]; push_cast
    exact sumLe (mulR₀ he (mod_cast h.cmax0))
      (mulR₀ hm (mod_cast h.cerr0))
  have hh := scalar_mid ht
  rw [mid_eq]
  simp only [middle]
  by_cases hn : σ.depth<2
  · have he : q.tail=[] := by
      apply len0.mp
      have := h.nq
      simp only [List.length_tail]; omega
    rw [if_pos hn]
    simpa [he,dot] using hh
  · rw [if_neg hn,placement σ e p q c h hs (by omega)]
    exact hh

open SchurCheck
lemma center_eq (b : Box) : center b = (b.lo+b.hi)/2 := by
  have h (x : ℤ) : x >>> (1:ℤ) = x/2 := by cases x <;> rfl
  exact h _

lemma center_bounds (b : Box) {x : ℝ} (h : Covers s b x) :
    |(center b:ℝ)-s*x| ≤ (b.hi-center b:ℤ) ∧ |(s:ℝ)*x| ≤ (max (-b.lo) b.hi:ℤ) := by
  rcases h with ⟨lo,hi⟩
  have hh : 2*(center b) ≤ b.lo+b.hi := by
    rw [center_eq]; omega
  have hr : (2:ℝ)* (center b:ℝ) ≤ (b.lo:ℝ)+b.hi := mod_cast hh
  constructor <;> apply abs_le.mpr
  · push_cast; constructor <;> linarith
  · have ha : - (b.lo:ℝ) ≤ (max (-b.lo) b.hi:ℤ) := mod_cast leMaxL (-b.lo) b.hi
    have hb : (b.hi:ℝ) ≤ (max (-b.lo) b.hi:ℤ) := mod_cast leMaxR (-b.lo) b.hi
    constructor <;> linarith

lemma center_inside (b : Box) (h : b.lo ≤ b.hi) : b.lo ≤ center b ∧ center b ≤ b.hi := by
  rw [center_eq]; omega

lemma row_bounds {a b : ZList} {x y : RList} {g : Box} {z : ℝ} {E M : ℤ}
    (hb : a.length=b.length) (hx : a.length=x.length) (hy : a.length=y.length)
    (da : dist1 a x ≤ E) (db : dist1 b y ≤ E) (nx : norm1 x ≤ M) (ny : norm1 y ≤ M)
    (h : Covers s g z) :
    dist1 (rounded (center g) a b) (realStep z x y) ≤
       (ce ((s+|center g|)*E+(g.hi-center g)*M):ℝ)+a.length ∧
    norm1 (realStep z x y) ≤ (ce ((s+max (-g.lo) g.hi)*M):ℝ) := by
  have hh := center_bounds g h
  have nn : 0 ≤ norm1 y := by simp only [norm1]; exact List.sum_nonneg (by intro v hv; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv; exact absPos _)
  have nnM := nn.trans ny
  constructor
  · have hh' := step_error a b x y (center g) z hb hx hy
    have H : (↑((s+|center g|)*E+(g.hi-center g)*M):ℝ) ≤
        (ce ((s+|center g|)*E+(g.hi-center g)*M):ℝ)*s := mod_cast (ce_bounds _).1
    push_cast at H hh
    have h1 := mulL da srpos.le
    have h2 := mulL db (absPos (center g:ℝ))
    have h3 := mul_le_mul hh.1 ny nn ((absPos _).trans hh.1)
    apply le_of_mul_le_mul_left _ srpos
    linarith only [hh',H,h1,h2,h3]
  · have hh' := step_norm x y z (hx.symm.trans hy)
    have H : (↑((s+max (-g.lo) g.hi)*M):ℝ) ≤
        (ce ((s+max (-g.lo) g.hi)*M):ℝ)*s := mod_cast (ce_bounds _).1
    rw [abs_mul,absEq srpos] at hh
    have h1 := mulL hh' srpos.le
    have h2 := mulL nx srpos.le
    have h3 := mul_le_mul hh.2 ny nn ((prodPos srpos.le (absPos z)).trans hh.2)
    push_cast at H h3
    apply le_of_mul_le_mul_left _ srpos
    nlinarith only [H,h1,h2,h3]

open SchurCheck PackedDigits

lemma ones_add (w n : ℕ) : ones w (n+1)=ones w n+(2^w)^n := by
  induction n with
  | zero => simp [ones]
  | succ n ih => change 2^w*ones w (n+1)+1 = _; nth_rw 1 [ih]; rw [powS]; change _ = (2^w * ones w n + 1) + _; ring
lemma code_zero_last (b : ℤ) (ξ : ZList) : code b (ξ++[0])=code b ξ := by
  induction ξ <;> simp [code, *]
lemma pack_pad {t : ℕ} {p : ZList} (h : Enc t p) :
    Enc (t+bias*(1 <<< (width*p.length))) (p++[0]) := by
  unfold Enc at *
  rw [code_zero_last,List.length_append,List.length_singleton,ones_add,shlN]
  push_cast; rw [h,pow_mul]; ring
lemma pack_zero {t : ℕ} {p : ZList} (h : Enc t p) :
    Enc ((t <<< width)+bias) (0::p) := by
  unfold Enc at *
  simp only [shlN,lenC,ones,code,zero_add]
  push_cast; rw [base_two] at h ⊢; push_cast at *; rw [h]; ring
lemma ones_next (σ : S) {e p q c} (h : Data σ e p q c) :
    (σ.ones <<< width)+1=ones width (σ.depth+1) := by
  simp [shlN,ones,h.ones_eq,mulC]

lemma update_eq (x y : RList) (g : ℝ) :
    Exact.updateRow x y g = realStep g (x++[0]) (0::y.reverse) := by
  have he : 0::y.reverse.map (g*·) = (0::y.reverse).map (g*·) := by simp
  simp only [Exact.updateRow,realStep,he,List.zipWith_map_right]
lemma update_rev (x y : RList) (g : ℝ) (hl : x.length=y.length) :
    (Exact.updateRow x y g).reverse=realStep g (0::x.reverse) (y++[0]) := by
  rw [update_eq,realStep, List.reverse_zipWith (by simp [hl])]
  simp [realStep]


structure RowData (σ : S) (e : Exact) (p q : ZList) : Prop where
  np : p.length = σ.depth
  nq : q.length = σ.depth
  np' : p.length = e.numerator.length
  nq' : q.length = e.denominator.length
  ep : Enc σ.p p
  eqr : Enc σ.q q.reverse
  enp : dist1 p e.numerator ≤ σ.err
  enq : dist1 q e.denominator ≤ σ.err
  bp : norm1 e.numerator ≤ σ.norm
  bq : norm1 e.denominator ≤ σ.norm

lemma rows_positive {σ e p q c v y g t z} (h : Data σ e p q c)
    (hs : safe σ=true) (gC : Covers s g z) (gW : -s < g.lo ∧ g.hi < s)
    (hn : σ.depth ≠ 0) :
    ∃ p' q', RowData (adv σ v y g) (e.advance v t z) p' q' := by
  let A := p++[0]
  let B := 0::q.reverse
  let X := e.numerator++[0]
  let Y := 0::e.denominator.reverse
  have ab : A.length=B.length := by simp [A,B,h.np,h.nq]
  have ax : A.length=X.length := by simp [A,X,h.np']
  have by' : B.length=Y.length := by simp [B,Y,h.nq']
  have rn : A.length=σ.depth+1 := by simp [A,h.np]
  have xl : e.numerator.length=e.denominator.length := h.np'.symm.trans ((h.np.trans h.nq.symm).trans h.nq')
  have he : e.coeff.isEmpty=false := by
    have hn' : e.coeff.length ≠ 0 := by rw [←h.nc',h.nc]; exact hn
    simpa using hn'
  have dx : dist1 A X ≤ σ.err := by simpa [A,X,dist_pad _ _ h.np'] using h.enp
  have dy : dist1 B Y ≤ σ.err := by simpa [B,Y,dist_reverse _ _ h.nq'] using h.enq
  have nx : norm1 X ≤ σ.norm := by simpa [X] using h.bp
  have ny : norm1 Y ≤ σ.norm := by simpa [Y] using h.bq
  have hh := center_inside g (mod_cast gC.1.trans gC.2)
  have gg : |center g| ≤ s := abs_le.mpr ⟨by omega,by omega⟩
  have hg := of_decide_eq_true hs
  have sa : ∀ u ∈ A, |u| ≤ σ.norm+σ.err := by
    intro u hu; simp only [A,List.mem_append,List.mem_singleton] at hu
    rcases hu with hu|rfl
    · exact (mem_le_mag hu).trans (int_row_bound h).1
    · simp [add_nonneg h.norm0 h.err0]
  have sb : ∀ u ∈ B, |u| ≤ σ.norm+σ.err := by
    intro u hu; simp only [B,List.mem_cons,List.mem_reverse] at hu
    rcases hu with rfl|hu
    · simp [add_nonneg h.norm0 h.err0]
    · exact (mem_le_mag hu).trans (int_row_bound h).2
  have pa := pack_pad h.ep
  have pb := pack_zero h.eqr
  have pa' := linear_enc pa pb ab gg hg.2.1 hg.2.2.1 sa sb
  have pb' := linear_enc pb pa ab.symm gg hg.2.1 hg.2.2.1 sb sa
  have ra := row_bounds ab ax (ab.trans by') dx dy nx ny gC
  have rb := row_bounds ab.symm by' (ab.symm.trans ax) dy dx ny nx gC
  let AA := rounded (center g) A B
  let BB := rounded (center g) B A
  let XX := realStep z X Y
  let YY := realStep z Y X
  have la : AA.length=σ.depth+1 := by simp [AA,rounded,←ab,rn]
  have lb : BB.length=σ.depth+1 := by simp [BB,rounded,←ab,rn]
  have lx : XX.length=σ.depth+1 := by simp [XX,realStep,←ax,←by',←ab,rn]
  have ly : YY.length=σ.depth+1 := by simp [YY,realStep,←ax,←by',←ab,rn]
  have dx' : (e.advance v t z).numerator=XX := by simp [Exact.advance,he,XX,update_eq,X,Y]
  have dy' : (e.advance v t z).denominator=YY.reverse := by
    rw [←List.reverse_inj]; simp [Exact.advance,he,update_rev _ _ _ xl.symm,YY,X,Y]
  have E : (adv σ v y g).err = ce ((s+|center g|)*σ.err+(g.hi-center g)*σ.norm)+σ.depth+1 := by simp [adv,hn]
  have M : (adv σ v y g).norm = ce ((s+max (-g.lo) g.hi)*σ.norm) := by simp [adv,hn]
  refine ⟨AA,BB.reverse,la,by simpa [adv] using lb,by rw [dx',la,lx],by simp [dy',lb,ly],?_,?_,?_,?_,?_,?_⟩
  · change Enc _ (rounded _ A B)
    change Enc _ (rounded _ A B) at pa'
    rw [rn] at pa'
    simpa only [adv,if_neg hn,ones_next σ h,h.np] using pa'
  · simp only [List.reverse_reverse]
    change Enc _ (rounded _ B A) at pb'
    rw [←ab,rn] at pb'
    simpa only [adv,if_neg hn,ones_next σ h,h.np] using pb'
  · rw [dx',E]; push_cast; simpa [rn,add_assoc] using ra.1
  · rw [dy',dist_reverse _ _ (lb.trans ly.symm),E]; push_cast; simpa [←ab,rn,add_assoc] using rb.1
  · rw [dx',M]; exact ra.2
  · rw [dy',norm_reverse,M]; exact rb.2


lemma rows_zero {σ e p q c v y g t z} (h : Data σ e p q c)
    (gC : Covers s g z) (gW : -s < g.lo ∧ g.hi < s) (hn : σ.depth=0) :
    ∃ p' q', RowData (adv σ v y g) (e.advance v t z) p' q' := by
  have hz : e.coeff=[] := len0.mp (h.nc'.symm.trans (h.nc.trans hn))
  have hc := center_bounds g gC
  have hh := center_inside g (mod_cast gC.1.trans gC.2)
  have sb : s ≤ bias := by decide
  have hg : 0 ≤ center g+(bias:ℤ) := by omega
  have h0 : 0 ≤ g.hi-center g := by omega
  have h1 : |(s:ℝ)*z| ≤ (s:ℝ) := hc.2.trans (by exact_mod_cast max_le (by omega : -g.lo ≤ s) gW.2.le)
  have su : (s.toNat:ℤ)=s := toN spos.le
  refine ⟨[center g],[s],?_⟩
  constructor <;> simp only [adv,hn,Exact.advance,hz,List.isEmpty_nil,↓reduceIte,
    List.length_singleton,List.reverse_cons,List.reverse_nil,List.nil_append,zero_add]
  · simp [Enc,code,ones, toN hg]
  · simp [Enc,code,ones,su]
  · simpa using hc.1
  · simpa using h0
  · simpa using h1
  · simp [absEq srpos]

lemma advance_sound {σ e v y g t z} (h' : Tracks σ e)
    (hs : safe σ=true) (yC : Covers s y t) (gC : Covers s g z) (gW : -s<g.lo ∧ g.hi<s) :
    Tracks (adv σ v y g) (e.advance v t z) := by
  have ⟨p,q,c,h⟩ := h'
  have rows : ∃ p' q', RowData (adv σ v y g) (e.advance v t z) p' q' := by
    by_cases hz : σ.depth=0
    · exact rows_zero h gC gW hz
    · exact rows_positive h hs gC gW hz
  have ⟨p',q',r⟩ := rows
  have hc := center_bounds y yC
  have hle := center_inside y (mod_cast yC.1.trans yC.2)
  have hge := center_inside g (mod_cast gC.1.trans gC.2)
  have sc : (s:ℝ) ≥ 0 := srpos.le
  have norm0 (a : RList) : 0 ≤ norm1 a := List.sum_nonneg (λ v hv ↦ by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv; exact absPos _)
  have err0 (a : ZList) (b : RList) : 0 ≤ dist1 a b := List.sum_nonneg (λ v hv ↦ by
    have ⟨i,hi,hh⟩ := memAt.mp hv
    simp only [List.getElem_zipWith] at hh; subst v; exact absPos _)
  have e' : (e.advance v t z).coeff=t::e.coeff := by simp [Exact.advance]
  have v' : (e.advance v t z).previous=v := by simp [Exact.advance]
  have r' : (e.advance v t z).radius=e.radius*(1-z*z) := by simp [Exact.advance]
  refine ⟨p',q',center y::c,r.np,r.nq,by simp [adv,h.nc],r.np',r.nq',by simp [e',h.nc'],?_,?_,r.ep,r.eqr,?_,r.enp,r.enq,r.bp,r.bq,?_,?_,?_,?_,?_,?_,?_⟩
  · exact v'.symm
  · exact ones_next σ h
  · change (σ.c <<< width)+center y=_
    rw [Int.shiftLeft_eq,h.ec,base_two]
    simp only [code,Nat.cast_pow,ofN]; ring
  · change Coeffs (max σ.cmax (max (-y.lo) y.hi)) (max σ.cerr (y.hi-center y)) _ _
    rw [e']
    refine .cons ⟨hc.2.trans ?_,hc.1.trans ?_⟩ (h.coeffs.imp ?_)
    · exact_mod_cast leMaxR σ.cmax (max (-y.lo) y.hi)
    · exact_mod_cast leMaxR σ.cerr (y.hi-center y)
    · intro u b hu; exact ⟨hu.1.trans (mod_cast leMaxL σ.cmax _),hu.2.trans (mod_cast leMaxL σ.cerr _)⟩
  · rw [e']; exact yC
  · rw [r']; exact h.rad.times spos ((by simpa using Covers.integer s 1 : Covers s (exactInt s 1) 1).minus (gC.times spos gC))
  · exact h.cmax0.trans (leMaxL ..)
  · exact h.cerr0.trans (leMaxL ..)
  · exact_mod_cast (err0 _ _).trans r.enp
  · exact_mod_cast (norm0 _).trans r.bp

private lemma range_of_bounds {s : ℤ} (hs : 0<s) {a b v : ℤ}
    (hl : (a:ℝ) ≤ v*s) (hh : (v:ℝ)*s ≤ b) :
    ceilDiv a s ≤ v ∧ v ≤ b/s := by
  have h1 : a ≤ v*s := mod_cast hl
  have h2 : v*s ≤ b := mod_cast hh
  have h3 : -v ≤ (-a)/s := (Int.le_ediv_iff_mul_le hs).mpr (by rw [neg_mul]; omega)
  exact ⟨by unfold ceilDiv; omega,(Int.le_ediv_iff_mul_le hs).mpr h2⟩

lemma child_sound {σ e p q c L v} (h : Data σ e p q c) (hs : safe σ=true)
    (hL : Covers s l L) :
    let (b,g) := child σ (middle σ) v
    Covers s b (e.value L v) ∧ Covers s g (e.parameter L v) := by
  have hi := hL.inv spos (by decide)
  have hp := (of_decide_eq_true hs).1
  have hv := (((Covers.integer s v).minus (hL.scaled σ.previous)).plus h.val).times spos hi
  rw [h.previous] at hv
  have hb : Covers s (child σ (middle σ) v).1 (e.value L v) := by
    simpa [child,j,Exact.value,div_eq_mul_inv,mulC,h.previous] using hv
  refine ⟨hb,?_⟩
  simpa [child,j,Exact.parameter,div_eq_mul_inv] using
    ((hb.minus (middle_sound h hs)).times spos (h.rad.inv spos hp))

lemma covering {L σ e p q c v} (hL : 0<L) (hl : Covers s l L)
    (h : Data σ e p q c) (hs : safe σ=true) (hr : 0<e.radius) (hg : |e.parameter L v| ≤ 1) :
    let range := bounds σ (middle σ)
    range.1 ≤ v ∧ v ≤ range.2 := by
  have hc := (hl.times spos ((Covers.integer s σ.previous).plus (middle_sound h hs))).minus h.val
  let center := L*(e.previous+e.middle)-e.coeff.headD 0
  let w := L*e.radius
  let g := e.parameter L v
  have hw := hl.times spos h.rad
  have hs' : (0:ℝ)<s := srpos
  have hw' : 0 ≤ w := prodPos hL.le hr.le
  have eqv : (v:ℝ) = center+w*g := by
    dsimp [center,w,g,Exact.parameter,Exact.value]
    field_simp; ring
  have ha : center-w ≤ (v:ℝ) := by
    have := mulL (abs_le.mp hg).1 hw'
    dsimp [g] at eqv; linarith
  have hb : (v:ℝ) ≤ center+w := by
    have := mulL (abs_le.mp hg).2 hw'
    dsimp [g] at eqv; linarith
  simp only [bounds,ce,shrZ]
  push_cast
  rw [←s_two]
  apply range_of_bounds spos
  · push_cast
    have t0 := hc.1
    rw [h.previous] at t0
    have hm := mulR₀ ha hs'.le
    dsimp [center,w] at hm
    rw [sub_mul] at hm
    simpa [h.previous] using (sub_le_sub t0 hw.2).trans hm
  · push_cast
    have t0 := hc.2
    rw [h.previous] at t0
    have hm := mulR₀ hb hs'.le
    dsimp [center,w] at hm
    rw [add_mul] at hm
    simpa [h.previous] using hm.trans (sumLe t0 hw.2)

lemma permitted {σ e p q c v} (h : Data σ e p q c) (hv : e.permitted v) :
    skip σ v = false := by
  have hlen := h.nc.symm.trans h.nc'
  rw [Bool.eq_false_iff]
  intro hx
  simp only [skip,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hx
  rcases hx with ⟨h0,hle⟩ | ⟨⟨h1,hp⟩,hz⟩
  · have he := len0.mp (hlen.symm.trans h0)
    exact (not_lt_of_ge hle) (hv.1 he)
  · exact hv.2 (hlen.symm.trans h1) (h.previous ▸ hp) hz

lemma no_path {L σ e} (hL : 0<L) (hl : Covers s l L) (k : ℕ) (h : Tracks σ e)
    (hc : check k σ = true) : ¬ Path L k e := by
  induction k generalizing σ e with
  | zero => simp [check] at hc
  | succ k ih =>
    have ⟨p,q,c,h⟩ := h
    intro path
    cases path
    rename_i v hallowed hr hg hpath
    rw [check] at hc
    split at hc <;> rename_i hs
    · contradiction
    have good : safe σ=true := by simpa using hs
    dsimp only at hc
    split at hc
    · contradiction
    · let m := middle σ
      let range := bounds σ m
      have hh := covering hL hl h good hr hg
      change range.1 ≤ v ∧ v ≤ range.2 at hh
      let off := (v-range.1).toNat
      have hoff : range.1 + (off:ℤ) = v := by dsimp [off]; omega
      have hmem : off ∈ List.range ((range.2-range.1+1).toNat) := by
        rw [List.mem_range]; dsimp [off]; omega
      have hh' := List.all_eq_true.mp hc off hmem
      change (if skip σ (range.1+off) then true else _) = true at hh'
      rw [hoff,permitted h hallowed] at hh'
      have ⟨hb,hg'⟩ := child_sound (v:=v) h good hl
      let g := (child σ m v).2
      change Covers s g (e.parameter L v) at hg'
      have h0 : (0:ℝ) < s := srpos
      have g1 := hg'.1
      have g2 := hg'.2
      have hab := abs_le.mp hg
      have hx : ¬(g.hi < -s ∨ s < g.lo) := by
        rintro (ht|ht)
        · have hn : (g.hi:ℝ) < -(s:ℝ) := mod_cast ht
          linarith [mulR₀ hab.1 h0.le]
        · have hn : (s:ℝ) < g.lo := mod_cast ht
          linarith [mulR₀ hab.2 h0.le]
      change (if g.hi < -s ∨ s < g.lo then true else if -s < g.lo ∧ g.hi < s then _ else false) = true at hh'
      rw [if_neg hx] at hh'
      split at hh' <;> rename_i ht
      · have hstrict : |e.parameter L v| < 1 := by
          have hl' : -(s:ℝ) < g.lo := mod_cast ht.1
          have hh'' : (g.hi:ℝ) < s := mod_cast ht.2
          apply abs_lt.mpr
          constructor
          · apply (mul_lt_mul_iff_left₀ h0).mp; linarith
          · apply (mul_lt_mul_iff_left₀ h0).mp; linarith
        exact ih (advance_sound ⟨p,q,c,h⟩ good hb hg' ht) hh' (hpath hstrict)
      · contradiction


def move (σ : S) (i : ℕ) : S :=
  let m := middle σ
  let v := (bounds σ m).1+i
  let (y,g) := child σ m v
  adv σ v y g

def active (σ : S) (offsets : NList) : Bool :=
  if !safe σ then false else
  let m := middle σ
  let (a,b) := bounds σ m
  let count := (b-a+1).toNat
  if 12<count then false else
  (List.range count).all λ i ↦
    let v := a+i
    if skip σ v then true else
    let g := (child σ m v).2
    if g.hi < -s ∨ s<g.lo then true else
    if -s<g.lo ∧ g.hi<s then decide (i∈offsets) else false

lemma join {σ : S} {k : ℕ} {os : NList} (h : active σ os = true)
    (hc : ∀ i ∈ os, check k (move σ i) = true) : check (k+1) σ=true := by
  unfold active at h
  rw [check]
  split at h <;> rename_i ht
  · contradiction
  rw [if_neg ht]
  dsimp only at h ⊢
  split at h <;> rename_i ht
  · contradiction
  rw [if_neg ht]
  apply List.all_eq_true.mpr
  intro i hi
  have hh := List.all_eq_true.mp h i hi
  try dsimp only at hh ⊢
  split at hh <;> rename_i h1
  · rw [if_pos h1]
  rw [if_neg h1]
  try dsimp only at hh ⊢
  split at hh <;> rename_i h2
  · rw [if_pos h2]
  rw [if_neg h2]
  split at hh <;> rename_i h3
  · rw [if_pos h3]; exact hc _ (of_decide_eq_true hh)
  · contradiction

def branch (ξ : NList) : S := ξ.foldl move st0

def P (fuel : ℕ) (rev : NList) := check fuel (branch rev.reverse)

def Children (fuel : ℕ) (rev : NList) : NList → Prop
  | [] => True
  | o::os => P fuel (o::rev)=true ∧ Children fuel rev os

lemma merge {fuel : ℕ} {rev os : NList}
    (hc : Children fuel rev os)
    (h : active (branch rev.reverse) os = true := by decide +kernel) :
    P (fuel+1) rev = true := by
  apply join h
  intro o ho
  suffices P fuel (o::rev) = true by
    simpa only [P,branch,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] using this
  clear h
  induction os with
  | nil => simp at ho
  | cons a os ih =>
    rcases List.mem_cons.mp ho with he|ht
    · exact he ▸ hc.1
    · exact ih hc.2 ht

lemma pOk {fuel : ℕ} {rev : NList} {n : ℕ}
    (h : P fuel (n :: rev) = true := by decide +kernel) : P fuel (n :: rev) = true := h

lemma parts3 {fuel : ℕ} {r : NList} (p0 : P fuel (0::r) = true) (p1 : P fuel (1::r) = true) (p2 : P fuel (2::r) = true)
    (h : active (branch r.reverse) [0,1,2] = true := by decide +kernel) : P (fuel+1) r = true :=
  merge (os:=[0,1,2]) ⟨p0,p1,p2,trivial⟩ h

lemma parts4 {fuel : ℕ} {r : NList} (p0 : P fuel (0::r) = true) (p1 : P fuel (1::r) = true) (p2 : P fuel (2::r) = true) (p3 : P fuel (3::r) = true)
    (h : active (branch r.reverse) [0,1,2,3] = true := by decide +kernel) : P (fuel+1) r = true :=
  merge (os:=[0,1,2,3]) ⟨p0,p1,p2,p3,trivial⟩ h

lemma parts5 {fuel : ℕ} {r : NList} (p0 : P fuel (0::r) = true) (p1 : P fuel (1::r) = true) (p2 : P fuel (2::r) = true) (p3 : P fuel (3::r) = true) (p4 : P fuel (4::r) = true)
    (h : active (branch r.reverse) [0,1,2,3,4] = true := by decide +kernel) : P (fuel+1) r = true :=
  merge (os:=[0,1,2,3,4]) ⟨p0,p1,p2,p3,p4,trivial⟩ h


open SchurCheck HarmonicBlocks HarmonicSchur
private lemma source_closed (h : check 56 st0=true) (src : SourceSeed seqA digitSeven) : False := by
  have ⟨L,_,lo,hi,seed⟩ := src
  have dlo : (l.lo:ℝ)/(s:ℝ) ≤ (digitSeven:ℝ)/((2^175)^4) := by norm_num [l,s,Int.ofNat_eq_natCast,bits,shlN,digitSeven]
  have dhi : ((digitSeven:ℝ)+1)/((2^175)^4) ≤ (l.hi:ℝ)/(s:ℝ) := by norm_num [l,s,Int.ofNat_eq_natCast,bits,shlN,digitSeven]
  have ll := dlo.trans lo
  have rr := hi.trans dhi
  have lb : (1:ℝ) < (l.lo:ℝ)/s := by norm_num [l,s,Int.ofNat_eq_natCast,bits,shlN]
  have h1 := lb.trans_le ll
  exact no_path (by linarith) ⟨(divLe srpos).mp ll,(leDiv srpos).mp rr⟩ 56 initial_tracks h (seed_path h1 seed 56)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma region56315 : P 52 [2, 2, 3, 3]=true :=
 (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk pOk) pOk) (parts5 pOk pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk (parts4 pOk pOk pOk pOk) pOk pOk) pOk) (parts4 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk pOk) (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk pOk pOk pOk) pOk pOk) pOk pOk) (parts4 pOk pOk (parts4 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) (parts4 pOk (parts3 pOk pOk pOk) pOk pOk) pOk) pOk) pOk) pOk) (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk pOk) pOk) (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) (parts3 pOk (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk pOk) pOk pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk pOk) pOk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma region43532 : P 52 [1, 2, 3, 3]=true :=
 (parts5 pOk pOk (parts5 pOk (parts3 pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) pOk) (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk) pOk) (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) pOk pOk) pOk pOk) pOk) pOk pOk) (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk) (parts3 pOk (parts3 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk) pOk) (parts3 pOk (parts4 pOk (parts4 pOk pOk pOk pOk) pOk pOk) pOk) pOk) pOk pOk) pOk pOk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma region22507 : P 51 [2, 2, 2, 2, 3]=true :=
 (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts4 pOk pOk (parts3 pOk (parts4 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk pOk) pOk) pOk) pOk) (parts4 pOk (parts4 pOk (parts4 pOk pOk pOk pOk) (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) (parts3 pOk (parts4 pOk pOk (parts4 pOk pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk) pOk) pOk) (parts4 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk pOk) pOk) (parts3 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk) (parts4 pOk (parts4 pOk pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk pOk) (parts3 pOk (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk) pOk) (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk pOk) pOk pOk) pOk) pOk) (parts4 pOk (parts4 pOk (parts4 pOk pOk pOk pOk) (parts4 pOk pOk pOk pOk) pOk) pOk pOk) pOk) (parts3 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk pOk) (parts4 pOk (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk pOk) pOk) (parts4 pOk (parts4 pOk pOk (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk) pOk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma region13575 : P 51 [1, 2, 2, 2, 3]=true :=
 (parts5 pOk pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts4 pOk pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk (parts4 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk) (parts4 pOk pOk (parts3 pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk) (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk pOk pOk pOk) pOk pOk) pOk pOk) pOk pOk) pOk pOk) pOk pOk) pOk pOk) (parts3 pOk pOk pOk) pOk) pOk pOk) pOk) pOk pOk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma completed : P 56 []=true :=
 (merge (os:=[3, 4]) ⟨(merge (os:=[1, 2, 3, 4]) ⟨pOk, (parts5 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) pOk pOk) (parts4 pOk (parts4 pOk pOk (parts4 pOk pOk pOk pOk) pOk) (parts3 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk) pOk) (parts3 pOk (parts4 pOk (parts4 pOk pOk pOk pOk) (parts3 pOk pOk pOk) pOk) pOk) pOk) (parts4 pOk pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk (parts3 pOk (parts3 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) pOk) (parts5 pOk (parts5 pOk pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts3 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) (parts4 pOk pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) (parts4 pOk (parts3 pOk (parts4 pOk pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk) pOk) pOk pOk) pOk) pOk pOk) (parts4 pOk region13575 region22507 pOk) pOk pOk) pOk pOk), (parts5 pOk (parts3 pOk (parts3 pOk pOk pOk) pOk) (parts4 pOk region43532 region56315 pOk) (parts4 pOk (parts3 pOk pOk pOk) (parts5 pOk pOk (parts4 pOk (parts4 pOk (parts3 pOk (parts4 pOk pOk pOk pOk) pOk) pOk pOk) (parts4 pOk (parts4 pOk pOk pOk pOk) (parts4 pOk pOk pOk pOk) pOk) pOk) pOk pOk) pOk) pOk), pOk, trivial⟩), pOk, trivial⟩)
end PackedSchur

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225922.main) := λ h ↦
  PackedSchur.source_closed PackedSchur.completed (HarmonicSchur.selected_seed h)
