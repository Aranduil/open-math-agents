import OMAReductions.R_mo_504306_R3
import Mathlib

open Polynomial Matrix Finset

namespace Horizontal

def Variation : Prop :=
  ∀ D : ℕ, ∃ K : ℕ, 1 ≤ K ∧
    ∀ (f : ℤ[X]) (B : ℕ), f.Monic → Irreducible f → f.natDegree ≤ 3 →
      1 ≤ B → (∀ i, (f.coeff i).natAbs ≤ B) →
      ∃ q : ℤ[X], q ≠ 0 ∧ q.natDegree < f.natDegree ∧
        (∀ i, (q.coeff i).natAbs ≤ K * B ^ 5) ∧
        ∀ (t : Fin D) (z : ℤ), f.eval (t.val : ℤ) ∣ z ^ 2 →
          f.eval (t.val : ℤ) ∣ z * q.eval (t.val : ℤ)

lemma small_det {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply']
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  have h (σ : Equiv.Perm (Fin n)) :
      ((Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i).natAbs ≤ B ^ n := by
    rw [Int.natAbs_mul, Int.natAbs_of_isUnit (Units.isUnit _), one_mul]
    rw [show (∏ i, A (σ i) i).natAbs = ∏ i, (A (σ i) i).natAbs from map_prod Int.natAbsHom _ _]
    simpa using prod_le_prod' (s := univ) (f := fun i => (A (σ i) i).natAbs)
      (g := fun _ => B) (fun i _ => ha _ _)
  simpa [Fintype.card_perm] using sum_le_sum (s := univ) (fun σ _ => h σ)

lemma elimination {f g : ℤ[X]} {B : ℕ} (hB : 1 ≤ B)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 3)
    (hfc : ∀ i, (f.coeff i).natAbs ≤ B) (hgc : ∀ i, (g.coeff i).natAbs ≤ B)
    (hpos : f.natDegree ≠ 0)
    (h : IsCoprime (f.map (algebraMap ℤ ℚ)) (g.map (algebraMap ℤ ℚ))) :
    ∃ R : ℤ, R ≠ 0 ∧ R.natAbs ≤ 720 * B ^ 6 ∧
      ∃ u v : ℤ[X], f * u + g * v = C R := by
  refine ⟨f.resultant g, ?_, ?_, ?_⟩
  · have hr := resultant_ne_zero _ _ h
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),
      natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ), resultant_map_map] at hr
    exact fun e => hr (by rw [e, map_zero])
  · have hd : f.natDegree + g.natDegree ≤ 6 := by omega
    refine (small_det _ (B := B) ?_).trans (Nat.mul_le_mul
      ((Nat.factorial_le hd).trans (by decide)) (Nat.pow_le_pow_right hB hd))
    intro i j
    induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right] <;> split <;> simp [hfc, hgc]
  · obtain ⟨u, v, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl hpos)
    exact ⟨u, v, e⟩


lemma uniform_result (hv : Variation) (D : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (F : ℤ[X]) (B : ℕ), 1 ≤ B →
      (∀ f : ℤ[X], f ∣ F → ∀ i, (f.coeff i).natAbs ≤ B) →
      F.Monic → F.natDegree = 3 → (F.map (algebraMap ℤ ℚ)).Separable →
      ∃ R : ℤ, R ≠ 0 ∧ R.natAbs ≤ (K * B ^ 5) ^ 30 ∧
        ∀ (t : Fin D) (z : ℤ), F.eval (t.val : ℤ) = z ^ 2 → z ≠ 0 → z ∣ R := by
  obtain ⟨k, hk, hs⟩ := hv D
  refine ⟨720 * k, by omega, ?_⟩
  intro F B hB bound mon deg sep
  let U := k * B ^ 5
  let L := 720 * U ^ 6
  have hU : B ≤ U := (Nat.le_self_pow (by decide : 5 ≠ 0) B).trans
    (Nat.le_mul_of_pos_left _ hk)
  have hu := hB.trans hU
  have hL : 1 ≤ L := by change 0 < 720 * U ^ 6; positivity
  have main : ∀ n : ℕ, ∀ f : ℤ[X], f ∣ F → f.Monic → f.natDegree = n → 0 < n →
      ∃ R : ℤ, R ≠ 0 ∧ R.natAbs ≤ L ^ (2*n-1) ∧
        ∀ (t : Fin D) (z : ℤ), f.eval (t.val : ℤ) ∣ z ^ 2 →
          f.eval (t.val : ℤ) ∣ z * R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf hm hn hn'
      have hd := (natDegree_le_of_dvd hf mon.ne_zero).trans deg.le
      have fc (i : ℕ) := (bound f hf i).trans hU
      by_cases hi : Irreducible f
      · obtain ⟨q, hq, dq, qc, qs⟩ := hs f B hm hi hd hB (bound f hf)
        have cp : IsCoprime (f.map (algebraMap ℤ ℚ)) (q.map (algebraMap ℤ ℚ)) := by
          have irr := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
          apply irr.coprime_iff_not_dvd.mpr
          intro dvd
          have h := natDegree_le_of_dvd dvd (mt (Polynomial.map_eq_zero_iff
            (IsFractionRing.injective ℤ ℚ)).mp hq)
          rw [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ),
            natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)] at h
          exact dq.not_ge h
        obtain ⟨R, hr, size, u, v, eq⟩ := elimination hu hd (dq.le.trans hd) fc qc
          (by omega) cp
        refine ⟨R, hr, size.trans (Nat.le_self_pow (by omega) L), ?_⟩
        intro t z hz
        have e := congrArg (eval (t.val : ℤ)) eq
        simp only [eval_mul, eval_add, eval_C] at e
        rw [← e, mul_add, ← mul_assoc z (q.eval _) _]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
          (dvd_mul_of_dvd_left (qs t z hz) _)
      · rw [hm.irreducible_iff_natDegree, and_iff_right (show f ≠ 1 by
          intro e; rw [e, natDegree_one] at hn; omega)] at hi
        push Not at hi
        obtain ⟨a,b,ha,hb,he,da,db⟩ := hi
        have d := (ha.natDegree_mul hb).symm.trans (show (a*b).natDegree = n by rw [he,hn])
        subst f
        have af := dvd_trans (dvd_mul_right a b) hf
        have bf := dvd_trans (dvd_mul_left b a) hf
        obtain ⟨r, hr, sr, ar⟩ := ih a.natDegree (by omega) a af ha rfl (by omega)
        obtain ⟨s, hs', ss, bs⟩ := ih b.natDegree (by omega) b bf hb rfl (by omega)
        have se := sep.of_dvd (Polynomial.map_dvd (algebraMap ℤ ℚ) hf)
        rw [Polynomial.map_mul] at se
        obtain ⟨w, hw, sw, u, v, eq⟩ := elimination hu (f := a) (g := b) (by omega)
          (by omega) (fun i => (bound a af i).trans hU) (fun i => (bound b bf i).trans hU)
          da se.isCoprime
        refine ⟨r*s*w, mul_ne_zero (mul_ne_zero hr hs') hw, ?_, ?_⟩
        · rw [Int.natAbs_mul, Int.natAbs_mul]
          refine (Nat.mul_le_mul (Nat.mul_le_mul sr ss) sw).trans_eq ?_
          change _ * L = _
          rw [← pow_add, ← pow_succ]
          congr 1
          omega
        intro t z hz
        rw [eval_mul] at hz ⊢
        have ra := ar t z (dvd_trans (dvd_mul_right _ _) hz)
        have sb := bs t z (dvd_trans (dvd_mul_left _ _) hz)
        have e := congrArg (eval (t.val : ℤ)) eq
        simp only [eval_mul, eval_add, eval_C] at e
        rw [← e, show ∀ x y p q : ℤ, z * (r*s*(x*p+y*q)) =
          x*(z*s)*(r*p) + (z*r)*y*(s*q) from by intros; ring]
        exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) sb) _)
          (dvd_mul_of_dvd_left (mul_dvd_mul ra (dvd_refl _)) _)
  obtain ⟨R, hr, sr, h⟩ := main 3 F dvd_rfl mon deg (by decide)
  refine ⟨R, hr, sr.trans ?_, ?_⟩
  · change (720 * U ^ 6) ^ 5 ≤ (720*k*B^5)^30
    rw [mul_assoc, mul_pow 720 (U ^ 6), ← pow_mul, mul_pow 720 (k * B ^ 5)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide)) le_rfl
  · intro t z hz hne
    have dv := h t z hz.dvd
    rw [hz, sq] at dv
    exact (mul_dvd_mul_iff_left hne).mp dv


lemma vandermonde_divisibility {n : ℕ} (hn : 3 < n) (t y : Fin n → ℤ) (R : ℤ)
    (F : ℤ[X]) (hm : F.Monic) (hd : F.natDegree = 3)
    (h : ∀ i, y i ∣ R) (hy : ∀ i, y i ∣ F.eval (t i)) :
    (∏ i, y i) ∣ R ^ 3 * (vandermonde t).det := by
  let p (j : Fin n) : ℤ[X] := if j.val < 3 then X ^ j.val else F * X ^ (j.val - 3)
  have pm (j) : (p j).Monic := by
    unfold p
    split
    · exact monic_X_pow _
    · exact hm.mul (monic_X_pow _)
  have pd (j) : (p j).natDegree = j.val := by
    unfold p
    split
    · simp
    · rw [hm.natDegree_mul (monic_X_pow _), hd, natDegree_X_pow]
      omega
  let A : Matrix (Fin n) (Fin n) ℤ := .of fun i j => (p j).eval (t i)
  let v (j : Fin n) := if j.val < 3 then R else 1
  have pv : (∏ j, v j) = R ^ 3 := by
    have e : univ.filter (fun j : Fin n => j.val < 3) = Iio (⟨3,hn⟩ : Fin n) := by
      ext j; simp [Fin.lt_def]
    simp only [v, ← prod_filter, e, prod_const, Fin.card_Iio]
  have hv (i j) : y i ∣ v j * A i j := by
    simp only [A, Matrix.of_apply, p, v]
    split
    · exact dvd_mul_of_dvd_left (h i) _
    · rw [one_mul, eval_mul]
      exact dvd_mul_of_dvd_left (hy i) _
  choose B hB using hv
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde t p pd pm, ← pv, ← det_mul_row v A]
  simp_rw [hB]
  exact ⟨_, det_mul_column y (.of B)⟩

lemma interpolate {D : ℕ} :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ (t : Fin 4 → Fin D), Function.Injective t →
      ∀ (f : ℤ[X]) (M : ℕ), f.natDegree ≤ 3 →
        (∀ i, (f.eval ((t i).val : ℤ)).natAbs ≤ M) → ∀ i, (f.coeff i).natAbs ≤ L*M := by
  classical
  let V (t : Fin 4 → Fin D) := vandermonde (fun i => ((t i).val : ℤ))
  let U := univ.sup (fun t : Fin 4 → Fin D => univ.sup (fun i =>
    ∑ j, ((V t).adjugate i j).natAbs))
  refine ⟨U + 1, Nat.succ_pos _, ?_⟩
  intro t ht f M hd he i
  by_cases hi : i < 4
  · let c (j : Fin 4) := f.coeff j.val
    let k : Fin 4 := ⟨i, hi⟩
    have hdet : (V t).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (by
      intro a b h
      exact ht (Fin.ext (Int.ofNat_injective h)))
    have e : V t *ᵥ c = fun j => f.eval ((t j).val : ℤ) := by
      ext j
      rw [eval_eq_sum_range' (show f.natDegree < 4 by omega), ← Fin.sum_univ_eq_sum_range]
      simp [Matrix.mulVec, dotProduct, V, c, mul_comm]
    have a := congrFun (congrArg (fun x => (V t).adjugate *ᵥ x) e) k
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply,
      smul_eq_mul] at a
    rw [Matrix.mulVec, dotProduct] at a
    have hd1 : 1 ≤ (V t).det.natAbs := Int.natAbs_pos.mpr hdet
    calc (f.coeff i).natAbs
        ≤ (V t).det.natAbs * (c k).natAbs := Nat.le_mul_of_pos_left _ hd1
      _ = (∑ j, (V t).adjugate k j * f.eval ((t j).val : ℤ)).natAbs := by rw [← Int.natAbs_mul, a]
      _ ≤ _ := Int.natAbs_sum_le _ _
      _ ≤ ∑ j, ((V t).adjugate k j).natAbs * M := sum_le_sum fun j _ => by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (he j)
      _ ≤ (U + 1) * M := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (le_trans (le_sup (f := fun i => ∑ j,
          ((V t).adjugate i j).natAbs) (mem_univ k)) (le_trans
          (le_sup (s := univ) (f := fun t => univ.sup fun i =>
            ∑ j, ((V t).adjugate i j).natAbs) (mem_univ t)) (Nat.le_succ _)))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _


lemma fourth_value {D : ℕ} {s : Finset (Fin D)} {y : Fin D → ℤ}
    (hs : 904 ≤ s.card) (hy : ∀ i ∈ s, y i ≠ 0) :
    ∃ M : ℕ, 1 ≤ M ∧
      (∃ u : Fin 4 ↪o Fin D, ∀ i, u i ∈ s ∧ (y (u i)).natAbs ≤ M) ∧
      (∃ t : Fin 901 ↪o Fin D, ∀ i, t i ∈ s ∧ M ≤ (y (t i)).natAbs) := by
  let small (M : ℕ) := s.filter (fun i => (y i).natAbs ≤ M)
  have ex : ∃ M, 4 ≤ (small M).card := by
    refine ⟨s.sup (fun i => (y i).natAbs), ?_⟩
    rw [show small (s.sup (fun i => (y i).natAbs)) = s from
      filter_true_of_mem (fun i hi => le_sup (f := fun j => (y j).natAbs) hi)]
    omega
  let M := Nat.find ex
  obtain ⟨a, ha, h4⟩ := exists_subset_card_eq (Nat.find_spec ex)
  have hu (i : Fin 4) : a.orderEmbOfFin h4 i ∈ s ∧ (y (a.orderEmbOfFin h4 i)).natAbs ≤ M :=
    mem_filter.mp (ha (a.orderEmbOfFin_mem h4 i))
  have pos := (Int.natAbs_pos.mpr (hy _ (hu 0).1)).trans_le (hu 0).2
  have low : ¬ 4 ≤ (small (M-1)).card := Nat.find_min ex (show M - 1 < M by omega)
  have sz := card_sdiff_add_card_eq_card (show small (M-1) ⊆ s from filter_subset _ _)
  obtain ⟨b,hb,h901⟩ := exists_subset_card_eq (show 901 ≤ (s \ small (M-1)).card by omega)
  refine ⟨M, pos, ⟨_, hu⟩, b.orderEmbOfFin h901, ?_⟩
  intro i
  obtain ⟨hi, hn⟩ := mem_sdiff.mp (hb (b.orderEmbOfFin_mem h901 i))
  exact ⟨hi, le_of_not_gt (fun hh => hn (mem_filter.mpr ⟨hi, by omega⟩))⟩

lemma prodNatAbs {n : ℕ} (z : Fin n → ℤ) :
    (∏ i, z i).natAbs = ∏ i, (z i).natAbs := map_prod Int.natAbsHom z univ

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
lemma cluster (hv : Variation) (D : ℕ) :
    ∃ T : ℕ, ∀ F : ℤ[X], F.Monic → F.natDegree = 3 →
      (F.map (algebraMap ℤ ℚ)).Separable → ∀ (s : Finset (Fin D)) (y : Fin D → ℤ),
      904 ≤ s.card → (∀ i ∈ s, F.eval (i.val : ℤ) = y i ^ 2 ∧ y i ≠ 0) →
      ∀ i, (F.coeff i).natAbs ≤ T := by
  classical
  obtain ⟨K, hK, hR⟩ := uniform_result hv D
  obtain ⟨L, hL, hI⟩ := interpolate (D := D)
  let W (t : Fin 901 → Fin D) := vandermonde (fun i => ((t i).val : ℤ))
  let J := univ.sup fun t => (W t).det.natAbs
  let A := (K * L ^ 5) ^ 30
  refine ⟨L * (A^3 * J)^2, ?_⟩
  intro F hm hd sep s y hs hy
  obtain ⟨M,hM,⟨u,hu⟩,t,ht⟩ := fourth_value (y := y) hs (fun i hi => (hy i hi).2)
  have hb (f : ℤ[X]) (hf : f ∣ F) (j : ℕ) : (f.coeff j).natAbs ≤ L * M ^ 2 := by
    apply hI u u.injective _ _ ((natDegree_le_of_dvd hf hm.ne_zero).trans hd.le) _ j
    intro i
    have h := hy _ (hu i).1
    have dv := Int.natAbs_dvd_natAbs.mpr (eval_dvd (x := ((u i).val : ℤ)) hf)
    rw [h.1, Int.natAbs_pow] at dv
    exact (Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr h.2) _) dv).trans
      (Nat.pow_le_pow_left (hu i).2 _)
  obtain ⟨R, hr, size, div⟩ := hR F _ (show 0 < L * M^2 by positivity) hb hm hd sep
  have sr : R.natAbs ≤ A * M ^ 300 := by
    refine size.trans_eq ?_
    unfold A
    ring
  let z := fun i => y (t i)
  have d := vandermonde_divisibility (by decide : 3 < 901)
    (fun i => ((t i).val : ℤ)) z R F hm hd
    (fun i => div _ _ (hy _ (ht i).1).1 (hy _ (ht i).1).2) (fun i => by
      rw [(hy _ (ht i).1).1]; exact dvd_pow_self _ (by decide))
  have hw : (W t).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (by
    intro a b e; exact t.injective (Fin.ext (Int.ofNat_injective e)))
  have dm := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (pow_ne_zero 3 hr) hw))
    (Int.natAbs_dvd_natAbs.mpr d)
  rw [Int.natAbs_mul, Int.natAbs_pow,
    prodNatAbs z] at dm
  have lower : M ^ 901 ≤ ∏ i, (z i).natAbs := by
    simpa using prod_le_prod' (s := univ) (f := fun _ => M) (g := fun i => (z i).natAbs)
      (fun i _ => (ht i).2)
  have h : M ^ 900 * M ≤ M ^ 900 * (A ^ 3 * J) := by
    rw [show M ^ 900 * M = M ^ 901 by exact (pow_succ M 900).symm]
    refine ((lower.trans dm).trans (Nat.mul_le_mul (Nat.pow_le_pow_left sr 3)
      (le_sup (f := fun t => (W t).det.natAbs) (mem_univ (t : Fin 901 → Fin D))))).trans_eq ?_
    ring
  have m := le_of_mul_le_mul_left h (pow_pos hM _)
  exact fun i => (hb _ dvd_rfl i).trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_left m _))

noncomputable def shifted (A B c : ℤ) : ℤ[X] :=
  X ^ 3 + C (3*c) * X ^ 2 + C (3*c^2+A) * X + C (c^3+A*c+B)

lemma shifted_eval (A B c t : ℤ) : (shifted A B c).eval t =
    (c+t)^3 + A*(c+t) + B := by
  simp [shifted]; ring

lemma shifted_deg (A B c : ℤ) :
    (shifted A B c).Monic ∧ (shifted A B c).natDegree = 3 := by
  have h : (shifted A B c).natDegree ≤ 3 := by unfold shifted; compute_degree!
  have e : (shifted A B c).coeff 3 = 1 := by
    simp only [shifted, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]; norm_num
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 h e,
    natDegree_eq_of_le_of_coeff_ne_zero h (by simp [e])⟩

lemma shifted_sep {A B : ℤ} (h : 4*A^3+27*B^2 ≠ 0) (c : ℤ) :
    ((shifted A B c).map (algebraMap ℤ ℚ)).Separable := by
  let x : ℚ[X] := X + C (c : ℚ)
  let a : ℚ[X] := C (A : ℚ)
  let b : ℚ[X] := C (B : ℚ)
  let d : ℚ := 4*(A:ℚ)^3+27*(B:ℚ)^2
  have hd : d ≠ 0 := by unfold d; exact_mod_cast h
  have e : ((shifted A B c).map (algebraMap ℤ ℚ)) = x^3 + a*x + b := by
    simp [shifted, x, a, b]; ring
  rw [e, Separable]
  have der : derivative (x^3 + a*x + b) = 3*x^2+a := by
    simp [map_ofNat, derivative_pow, x, a, b]
  rw [der]
  refine ⟨C d⁻¹ * (9 * (3*b-2*a*x)), C d⁻¹ * (4*a^2-3*x*(3*b-2*a*x)), ?_⟩
  calc _ = C d⁻¹ * (4*a^3+27*b^2) := by ring
       _ = C d⁻¹ * C d := by simp [map_ofNat, d, a, b]
       _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]

lemma shifted_height (T : ℕ) :
    ∃ H : ℕ, ∀ A B c : ℤ, H ≤ max A.natAbs B.natAbs →
      ¬ ∀ i, ((shifted A B c).coeff i).natAbs ≤ T := by
  let U := T + 3*T^2
  refine ⟨max U (T + (T^3 + U*T)) + 1, ?_⟩
  intro A B c h hc
  have h₂ := hc 2
  have h₁ := hc 1
  have h₀ := hc 0
  simp only [shifted, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at h₂ h₁ h₀
  norm_num [Int.natAbs_mul] at h₂ h₁ h₀
  have cv : c.natAbs ≤ T := by omega
  have av : A.natAbs ≤ U := calc
    _ = ((3*c^2 + A) - 3*c^2).natAbs := by ring_nf
    _ ≤ _ := Int.natAbs_sub_le _ _
    _ ≤ U := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.add_le_add h₁ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left cv 2))
  have bv : B.natAbs ≤ T + (T^3 + U*T) := calc
    _ = (c^3+A*c+B-(c^3+A*c)).natAbs := by ring_nf
    _ ≤ _ := Int.natAbs_sub_le _ _
    _ ≤ _ := Nat.add_le_add h₀ (Int.natAbs_add_le _ _)
    _ ≤ _ := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.pow_le_pow_left cv 3)
        (Nat.mul_le_mul av cv)) _
  omega

lemma windows (hv : Variation) (D : ℕ) :
    ∃ H : ℕ, ∀ A B c : ℤ, H ≤ max A.natAbs B.natAbs →
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
      ∀ s : Finset (Fin D), (∀ t ∈ s, ∃ y : ℤ,
        y ^ 2 = (c + t.val) ^ 3 + A * (c + t.val) + B) → s.card ≤ 906 := by
  classical
  obtain ⟨T, hT⟩ := cluster hv D
  obtain ⟨H, hH⟩ := shifted_height T
  refine ⟨H, ?_⟩
  intro A B c large disc s h
  let F := shifted A B c
  obtain ⟨hm, hd⟩ := shifted_deg A B c
  have ex (i : Fin D) : ∃ y : ℤ, i ∈ s → F.eval (i.val : ℤ) = y^2 := by
    by_cases hi : i ∈ s
    · obtain ⟨z,hz⟩ := h i hi
      exact ⟨z, fun _ => (shifted_eval _ _ _ _).trans hz.symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose y hy using ex
  let Z := s.filter fun i => y i = 0
  have small : Z.card ≤ 3 := by
    have aux : Z.card ≤ F.roots.toFinset.card := by
      apply card_le_card_of_injOn (fun i => (i.val : ℤ))
      · intro i hi
        obtain ⟨hi, he⟩ := mem_filter.mp hi
        exact Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr
          (show F.eval (i.val : ℤ) = 0 by rw [hy i hi, he]; norm_num))
      · intro i _ j _ e
        exact Fin.ext (Int.ofNat_injective e)
    exact aux.trans ((Multiset.toFinset_card_le _).trans (F.card_roots'.trans hd.le))
  have bound : (s \ Z).card < 904 := by
    by_contra! he
    apply hH A B c large
    apply hT F hm hd (shifted_sep disc c) _ y he
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact ⟨hy i hi, fun h0 => hni (mem_filter.mpr ⟨hi,h0⟩)⟩
  have := card_sdiff_add_card_eq_card (show Z ⊆ s from filter_subset _ _)
  omega

end Horizontal

theorem OMA.solution : OMA.R_mo_504306_R3.H2 := Horizontal.windows
