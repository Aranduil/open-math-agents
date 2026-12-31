import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1:
Zero-vertical-frequency step drop from G_{s, b} to G_{s - 1, 2b} for s >= 2, via
McShane-Whitney extension along the block-drop homomorphism and Fejer vertical Fourier
decomposition on G_{s - 1, 2b}.
-/

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1

open Finset Real
open scoped Classical

private abbrev Mat (s b : ℕ) := Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ

private def IsU (s b : ℕ) (A : Mat s b) : Prop :=
  (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)

private def CMat (s b : ℕ) (t : Fin b → Fin b → ℝ) : Mat s b :=
  fun u v => (if u = v then (1 : ℝ) else 0) +
    (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0)

private theorem cMat_isU {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ) :
    IsU s b (CMat s b t) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
    have hnot : ¬(i.val = 0 ∧ j.val = s) := by have : j.val < i.val := hji; omega
    dsimp only [CMat]
    rw [if_neg hne, if_neg hnot, add_zero]
  · intro i p q
    have hnot : ¬(i.val = 0 ∧ i.val = s) := by omega
    dsimp only [CMat]
    rw [if_neg hnot, add_zero]
    simp

private theorem cMat_mul_eq_add {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) :
    CMat s b t * X = fun u v => X u v + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (s + 1), ∀ r : Fin b,
      CMat s b t (i, p) (k, r) * X (k, r) (j, q) =
      (if (i, p) = (k, r) then X (k, r) (j, q) else 0) +
      (if i.val = 0 ∧ k.val = s then t p r * X (k, r) (j, q) else 0) := by
    intro k r
    dsimp only [CMat]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hfirst : ∑ k : Fin (s + 1), ∑ r : Fin b, (if (i, p) = (k, r) then X (k, r) (j, q) else 0) =
      X (i, p) (j, q) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Ne.symm hrp]
      · simp
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro r _
      have : (i, p) ≠ (k, r) := fun h => hki (congrArg Prod.fst h).symm
      simp [this]
    · simp
  let is_fin : Fin (s + 1) := ⟨s, by omega⟩
  have hsecond : ∑ k : Fin (s + 1), ∑ r : Fin b,
      (if i.val = 0 ∧ k.val = s then t p r * X (k, r) (j, q) else 0) =
      if i.val = 0 ∧ j.val = s then t p q else 0 := by
    rw [Finset.sum_eq_single is_fin]
    · by_cases hi : i.val = 0
      · by_cases hj : j.val = s
        · have hjeq : j = is_fin := Fin.ext hj
          subst hjeq
          simp only [hi, is_fin, and_self, ↓reduceIte]
          calc ∑ r : Fin b, t p r * X (⟨s, by omega⟩, r) (⟨s, by omega⟩, q)
              = ∑ r : Fin b, t p r * (if r = q then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun r _ => by rw [hX.2]
            _ = ∑ r : Fin b, if r = q then t p r else 0 := by
                  refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            _ = t p q := by simp
        · simp only [hi, hj, and_false, ↓reduceIte, is_fin, and_self]
          apply Finset.sum_eq_zero
          intro r _
          have hlt : j < ⟨s, by omega⟩ := by change j.val < s; omega
          rw [hX.1 _ j r q hlt, mul_zero]
      · simp [hi]
    · intro k _ hks
      apply Finset.sum_eq_zero
      intro r _
      have : k.val ≠ s := fun h => hks (Fin.ext h)
      simp [this]
    · simp
  rw [hfirst, hsecond]

private theorem mul_cMat_eq_add {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) :
    X * CMat s b t = fun u v => X u v + (if u.1.val = 0 ∧ v.1.val = s then t u.2 v.2 else 0) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin (s + 1), ∀ r : Fin b,
      X (i, p) (k, r) * CMat s b t (k, r) (j, q) =
      (if (k, r) = (j, q) then X (i, p) (k, r) else 0) +
      (if k.val = 0 ∧ j.val = s then X (i, p) (k, r) * t r q else 0) := by
    intro k r
    dsimp only [CMat]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hfirst : ∑ k : Fin (s + 1), ∑ r : Fin b, (if (k, r) = (j, q) then X (i, p) (k, r) else 0) =
      X (i, p) (j, q) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq; simp [hrq]
      · simp
    · intro k _ hkj
      apply Finset.sum_eq_zero
      intro r _
      have : (k, r) ≠ (j, q) := fun h => hkj (congrArg Prod.fst h)
      simp [this]
    · simp
  let i0_fin : Fin (s + 1) := ⟨0, by omega⟩
  have hsecond : ∑ k : Fin (s + 1), ∑ r : Fin b,
      (if k.val = 0 ∧ j.val = s then X (i, p) (k, r) * t r q else 0) =
      if i.val = 0 ∧ j.val = s then t p q else 0 := by
    rw [Finset.sum_eq_single i0_fin]
    · by_cases hj : j.val = s
      · by_cases hi : i.val = 0
        · have hieq : i = i0_fin := Fin.ext hi
          subst hieq
          simp only [hj, i0_fin, and_self, ↓reduceIte]
          calc ∑ r : Fin b, X (⟨0, by omega⟩, p) (⟨0, by omega⟩, r) * t r q
              = ∑ r : Fin b, (if p = r then (1 : ℝ) else 0) * t r q := by
                  refine Finset.sum_congr rfl fun r _ => by rw [hX.2]
            _ = ∑ r : Fin b, if r = p then t r q else 0 := by
                  refine Finset.sum_congr rfl fun r _ => by
                    by_cases h : r = p
                    · subst h; simp
                    · have h' : p ≠ r := Ne.symm h; simp [h, h']
            _ = t p q := by simp
        · simp only [hi, hj, false_and, ↓reduceIte, i0_fin, and_self]
          apply Finset.sum_eq_zero
          intro r _
          have hlt : ⟨0, by omega⟩ < i := by change 0 < i.val; omega
          rw [hX.1 i _ p r hlt, zero_mul]
      · simp [hj]
    · intro k _ hk0
      apply Finset.sum_eq_zero
      intro r _
      have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      simp [this]
    · simp
  rw [hfirst, hsecond]

private theorem cMat_comm {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) :
    CMat s b t * X = X * CMat s b t := by
  rw [cMat_mul_eq_add hs t hX, mul_cMat_eq_add hs t hX]

private theorem cMat_mul_cMat {s b : ℕ} (hs : 1 ≤ s) (t1 t2 : Fin b → Fin b → ℝ) :
    CMat s b t1 * CMat s b t2 = CMat s b (fun p q => t1 p q + t2 p q) := by
  rw [cMat_mul_eq_add hs t1 (cMat_isU hs t2)]
  ext ⟨i, p⟩ ⟨j, q⟩
  dsimp only [CMat]
  split_ifs <;> ring

private theorem cMat_sub_one_le {s b : ℕ} (t : Fin b → Fin b → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (ht : ∀ p q, |t p q| ≤ d) :
    ∀ u v, |(CMat s b t - 1) u v| ≤ d := by
  intro u v
  rw [Matrix.sub_apply]
  dsimp only [CMat]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.one_apply_eq, ↓reduceIte, add_sub_cancel_left]
    split_ifs
    · exact ht u.2 u.2
    · simpa using hd
  · simp only [Matrix.one_apply_ne huv, if_neg huv, zero_add, sub_zero]
    split_ifs
    · simpa using ht u.2 v.2
    · simpa using hd

-- Recursive torus integral over [0, 1]^m
private noncomputable def torusInt : ∀ m : ℕ, ((Fin m → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | m + 1, f => ∫ t in (0 : ℝ)..1, torusInt m (fun v => f (Fin.cons t v))

private theorem torusInt_continuous {m : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → (Fin m → ℝ) → ℂ} (hf : Continuous (fun p : α × (Fin m → ℝ) => f p.1 p.2)) :
    Continuous (fun a => torusInt m (f a)) := by
  induction m generalizing α with
  | zero =>
    dsimp [torusInt]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | succ m ih =>
    dsimp [torusInt]
    have hg : Continuous (fun p : (α × ℝ) × (Fin m → ℝ) => f p.1.1 (Fin.cons p.1.2 p.2)) := by
      refine hf.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
      exact continuous_pi fun i => by
        refine Fin.cases ?_ ?_ i
        · exact continuous_snd.comp continuous_fst
        · intro j; exact (continuous_apply j).comp continuous_snd
    have hinner : Continuous (fun p : α × ℝ => torusInt m (fun v => f p.1 (Fin.cons p.2 v))) :=
      ih hg
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 1

private theorem torusInt_add {m : ℕ} {f g : (Fin m → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    torusInt m (fun v => f v + g v) = torusInt m f + torusInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [torusInt]
    have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2)) :=
      hf.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    have hg_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => g (Fin.cons p.1 p.2)) :=
      hg.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    have hpt : ∀ t : ℝ, torusInt m (fun v => f (Fin.cons t v) + g (Fin.cons t v)) =
        torusInt m (fun v => f (Fin.cons t v)) + torusInt m (fun v => g (Fin.cons t v)) := by
      intro t
      exact ih (hf_cons.comp (continuous_const.prodMk continuous_id))
        (hg_cons.comp (continuous_const.prodMk continuous_id))
    simp_rw [hpt]
    exact intervalIntegral.integral_add
      ((torusInt_continuous hf_cons).intervalIntegrable 0 1)
      ((torusInt_continuous hg_cons).intervalIntegrable 0 1)

private theorem torusInt_const_mul {m : ℕ} (c : ℂ) {f : (Fin m → ℝ) → ℂ} :
    torusInt m (fun v => c * f v) = c * torusInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [torusInt]
    simp_rw [ih]
    exact intervalIntegral.integral_const_mul c _

private theorem torusInt_sum {m : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (Fin m → ℝ) → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    torusInt m (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, torusInt m (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear hf f
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp [torusInt]
      simp [ih]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa : Continuous (f a) := hf a (mem_insert_self a s)
    have hfs : Continuous (fun v => ∑ i ∈ s, f i v) :=
      continuous_finset_sum s fun i hi => hf i (mem_insert_of_mem hi)
    have hrew : (fun v => ∑ i ∈ insert a s, f i v) = fun v => f a v + ∑ i ∈ s, f i v := by
      ext v; exact Finset.sum_insert ha
    rw [hrew, torusInt_add hfa hfs, ih (fun i hi => hf i (mem_insert_of_mem hi))]

private theorem torusInt_norm_le {m : ℕ} {f : (Fin m → ℝ) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ v, ‖f v‖ ≤ B) :
    ‖torusInt m f‖ ≤ B := by
  induction m with
  | zero => exact hf Fin.elim0
  | succ m ih =>
    dsimp [torusInt]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖torusInt m (fun v => f (Fin.cons t v))‖ ≤ B :=
      fun t _ => ih (fun v => hf (Fin.cons t v))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [abs_of_nonneg zero_le_one] using h

private theorem torusInt_prod {m : ℕ} (k : Fin m → ℝ → ℂ) :
    torusInt m (fun v => ∏ i : Fin m, k i (v i)) =
      ∏ i : Fin m, ∫ t in (0 : ℝ)..1, k i t := by
  induction m with
  | zero => simp [torusInt]
  | succ m ih =>
    dsimp [torusInt]
    have hsplit : ∀ t : ℝ,
        torusInt m (fun v => ∏ i : Fin (m + 1), k i (Fin.cons (α := fun _ => ℝ) t v i)) =
        k 0 t * ∏ j : Fin m, ∫ u in (0 : ℝ)..1, k j.succ u := by
      intro t
      have hprod : (fun v : Fin m → ℝ => ∏ i : Fin (m + 1), k i (Fin.cons (α := fun _ => ℝ) t v i)) =
          fun v => k 0 t * ∏ j : Fin m, k j.succ (v j) := by
        ext v; rw [Fin.prod_univ_succ]; rfl
      rw [hprod, torusInt_const_mul, ih (fun j => k j.succ)]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_mul_const, Fin.prod_univ_succ]

private theorem torusInt_shift {m : ℕ} {f : (Fin m → ℝ) → ℂ} (hf : Continuous f)
    (hper : ∀ (i : Fin m) (v : Fin m → ℝ), f (Function.update v i (v i + 1)) = f v) :
    ∀ u : Fin m → ℝ, torusInt m (fun v => f (v + u)) = torusInt m f := by
  induction m with
  | zero =>
    intro u
    dsimp [torusInt]
    congr 1; ext i; exact Fin.elim0 i
  | succ m ih =>
    intro u
    dsimp [torusInt]
    have hstep1 : ∀ t : ℝ,
        torusInt m (fun v => f (Fin.cons t v + u)) =
        torusInt m (fun v => f (Fin.cons (t + u 0) v)) := by
      intro t
      let f_t : (Fin m → ℝ) → ℂ := fun v => f (Fin.cons (t + u 0) v)
      have hft_cont : Continuous f_t :=
        hf.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)
      have hft_per : ∀ (j : Fin m) (v : Fin m → ℝ), f_t (Function.update v j (v j + 1)) = f_t v := by
        intro j v
        dsimp [f_t]
        have hupd : Fin.cons (α := fun _ => ℝ) (t + u 0) (Function.update v j (v j + 1)) =
            Function.update (Fin.cons (α := fun _ => ℝ) (t + u 0) v) j.succ
              ((Fin.cons (α := fun _ => ℝ) (t + u 0) v) j.succ + 1) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro k
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [hkj, Fin.succ_inj]
        rw [hupd, hper j.succ]
      have hcons_add : (fun v : Fin m → ℝ => f (Fin.cons t v + u)) =
          fun v => f_t (v + fun j => u j.succ) := by
        ext v
        dsimp [f_t]
        congr 1; ext i
        refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons_add]
      exact ih hft_cont hft_per (fun j => u j.succ)
    simp_rw [hstep1]
    let G : ℝ → ℂ := fun t => torusInt m (fun v => f (Fin.cons t v))
    have hG_per : Function.Periodic G 1 := by
      intro t
      dsimp [G]
      congr 1; ext v
      have hupd : Fin.cons (α := fun _ => ℝ) (t + 1) v =
          Function.update (Fin.cons (α := fun _ => ℝ) t v) 0
            ((Fin.cons (α := fun _ => ℝ) t v) 0 + 1) := by
        ext i; refine Fin.cases (by simp) (fun k => by simp [Fin.succ_ne_zero]) i
      rw [hupd, hper 0]
    have hG_int : IntervalIntegrable G MeasureTheory.volume 0 1 := by
      have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2)) :=
        hf.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
      exact (torusInt_continuous hf_cons).intervalIntegrable 0 1
    have hshift := hG_per.intervalIntegral_add_eq (u 0) 0
    have hcomp : ∫ t in (0 : ℝ)..1, G (t + u 0) = ∫ t in (0 + u 0)..(1 + u 0), G t :=
      intervalIntegral.integral_comp_add_right G (u 0)
    rw [show (fun t => torusInt m (fun v => f (Fin.cons (t + u 0) v))) = fun t => G (t + u 0) from rfl]
    rw [hcomp]
    simpa [add_comm] using hshift

-- 1D Fejer kernel
private noncomputable def fejer1C (R : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioo (-(R : ℤ)) (R : ℤ),
    ((1 - |(k : ℝ)| / (R : ℝ) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)

private theorem fejer1C_eq_norm_sq {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    fejer1C R t =
      (((1 / (R : ℝ)) *
        ‖∑ j ∈ range R, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  let S : ℂ := ∑ j ∈ range R, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hnorm : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : S * starRingEnd ℂ S =
      ∑ p ∈ range R ×ˢ range R,
        Complex.exp (((2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    dsimp [S]
    rw [map_sum, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfiber :
      ∑ p ∈ range R ×ˢ range R,
        Complex.exp (((2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      ∑ k ∈ Ioo (-(R : ℤ)) (R : ℤ),
        (((R : ℝ) - |(k : ℝ)| : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Ioo (-(R : ℤ)) (R : ℤ))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_Ioo] at hk
      have hconst :
          ∑ p ∈ (range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
            Complex.exp (((2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) =
          (((range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℂ) *
            Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])]
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      congr 1
      have hcard : ((range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
          R - k.natAbs := by
        by_cases hk0 : 0 ≤ k
        · let d : ℕ := k.toNat
          have hkd : k = (d : ℤ) := (Int.toNat_of_nonneg hk0).symm
          have hka : k.natAbs = d := by omega
          rw [hka]
          have heq : (range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k) =
              (range (R - d)).image (fun j => (j + d, j)) := by
            ext ⟨a, b⟩
            simp only [mem_filter, mem_product, mem_range, mem_image]
            constructor
            · rintro ⟨⟨ha, hb⟩, hab⟩
              exact ⟨b, by omega, Prod.ext (by omega) rfl⟩
            · rintro ⟨j, hj, hjeq⟩
              obtain ⟨h1, h2⟩ := Prod.mk.inj hjeq
              refine ⟨⟨by omega, by omega⟩, by omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
        · let d : ℕ := (-k).toNat
          have hkd : -k = (d : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          have hka : k.natAbs = d := by omega
          rw [hka]
          have heq : (range R ×ˢ range R).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k) =
              (range (R - d)).image (fun j => (j, j + d)) := by
            ext ⟨a, b⟩
            simp only [mem_filter, mem_product, mem_range, mem_image]
            constructor
            · rintro ⟨⟨ha, hb⟩, hab⟩
              exact ⟨a, by omega, Prod.ext rfl (by omega)⟩
            · rintro ⟨j, hj, hjeq⟩
              obtain ⟨h1, h2⟩ := Prod.mk.inj hjeq
              refine ⟨⟨by omega, by omega⟩, by omega⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
      rw [hcard]
      have hle : k.natAbs ≤ R := by omega
      have hcast : ((R - k.natAbs : ℕ) : ℝ) = (R : ℝ) - |(k : ℝ)| := by
        rw [Nat.cast_sub hle]
        have : (k.natAbs : ℝ) = |(k : ℝ)| := by
          rcases le_or_gt 0 k with hk0 | hk0
          · rw [abs_of_nonneg (by exact_mod_cast hk0)]
            have hna : ((k.natAbs : ℕ) : ℤ) = k := by omega
            rw [← Int.cast_natCast, hna]
          · rw [abs_of_neg (by exact_mod_cast hk0)]
            have hna : ((k.natAbs : ℕ) : ℤ) = -k := by omega
            rw [← Int.cast_natCast, hna, Int.cast_neg]
        rw [this]
      exact_mod_cast hcast
    · intro p hp
      rw [mem_product, mem_range, mem_range] at hp
      rw [mem_Ioo]
      omega
  rw [Complex.ofReal_mul, hnorm, hprod, hfiber, Finset.mul_sum]
  dsimp [fejer1C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp [show (R : ℂ) ≠ 0 by exact_mod_cast hRpos.ne']

private noncomputable def fejer1 (R : ℕ) (t : ℝ) : ℝ :=
  (1 / (R : ℝ)) *
    ‖∑ j ∈ range R, Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2

private theorem fejer1_nonneg (R : ℕ) (t : ℝ) : 0 ≤ fejer1 R t := by
  dsimp [fejer1]; positivity

private theorem fejer1_eq_re {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    (fejer1 R t : ℂ) = fejer1C R t :=
  (fejer1C_eq_norm_sq hR t).symm

private theorem fejer1_continuous (R : ℕ) : Continuous (fejer1 R) := by
  unfold fejer1
  refine continuous_const.mul (Continuous.pow ?_ 2)
  refine Continuous.norm (continuous_finset_sum _ fun j _ => ?_)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const)

private theorem integral_exp_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact_mod_cast mul_ne_zero hpi hk'
    have hrew : (fun t : ℝ => Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
      ext t; congr 1; dsimp [c]; push_cast; ring
    rw [hrew]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) MeasureTheory.volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have he1 : Complex.exp c = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      dsimp [c]; push_cast; ring
    simp [he1]

private theorem fejer1_integral_one {R : ℕ} (hR : 1 ≤ R) :
    ∫ t in (0 : ℝ)..1, fejer1 R t = 1 := by
  have hC : ∫ t in (0 : ℝ)..1, (fejer1 R t : ℂ) = 1 := by
    simp_rw [fejer1_eq_re hR]
    dsimp [fejer1C]
    rw [intervalIntegral.integral_finset_sum]
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [integral_exp_int]
      · intro k _ hk
        rw [intervalIntegral.integral_const_mul, integral_exp_int, if_neg hk, mul_zero]
      · intro h0
        exfalso
        apply h0
        rw [mem_Ioo]
        omega
    · intro k _
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))).intervalIntegrable 0 1
  have hcast : ((∫ t in (0 : ℝ)..1, fejer1 R t : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1, (fejer1 R t : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  have := congrArg Complex.re (hcast.trans hC)
  simpa using this

private theorem fejer1_tail_pointwise {R : ℕ} (hR : 1 ≤ R) {δ t : ℝ} (hδ : 0 < δ)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    fejer1 R t ≤ 1 / (4 * (R : ℝ) * δ ^ 2) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ,
      Complex.exp (((2 * Real.pi * (j : ℝ) * t : ℝ) : ℂ) * Complex.I) = z ^ j := by
    intro j
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsin_ge : 2 * δ ≤ Real.sin (Real.pi * t) := by
    by_cases hhalf : t ≤ 1 / 2
    · have h0 : 0 ≤ Real.pi * t := by nlinarith [Real.pi_pos]
      have h1 : Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h2 := Real.mul_le_sin h0 h1
      have hrew : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp [Real.pi_ne_zero]
      linarith
    · have h0 : 0 ≤ Real.pi * (1 - t) := by nlinarith [Real.pi_pos]
      have h1 : Real.pi * (1 - t) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h2 := Real.mul_le_sin h0 h1
      have hrew : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
      have hsin_eq : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
        have : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
        rw [this, Real.sin_pi_sub]
      rw [hsin_eq]
      linarith
  have hnorm_z_sub : 4 * δ ≤ ‖z - 1‖ := by
    have hsq : ‖z - 1‖ ^ 2 = (2 * Real.sin (Real.pi * t)) ^ 2 := by
      have h1 : ‖z - 1‖ ^ 2 = (z - 1).re ^ 2 + (z - 1).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1]
      dsimp [z]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
      rw [h2, Real.cos_two_mul, Real.sin_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
      nlinarith
    have hnonneg : 0 ≤ 2 * Real.sin (Real.pi * t) := by linarith
    have heq : ‖z - 1‖ = 2 * Real.sin (Real.pi * t) := by nlinarith [norm_nonneg (z - 1)]
    linarith
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hnorm_z_sub
    linarith
  have hgeom : ∑ j ∈ range R, z ^ j = (z ^ R - 1) / (z - 1) := geom_sum_eq hzne R
  have hsum_norm : ‖∑ j ∈ range R, z ^ j‖ ≤ 2 / (4 * δ) := by
    rw [hgeom, norm_div]
    have htop : ‖z ^ R - 1‖ ≤ 2 := by
      calc ‖z ^ R - 1‖ ≤ ‖z ^ R‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ R + 1 := by rw [norm_pow, norm_one]
        _ = 1 ^ R + 1 := by dsimp [z]; rw [Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    have h1 : ‖z ^ R - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ :=
      div_le_div_of_nonneg_right htop (norm_nonneg _)
    have h2 : 2 / ‖z - 1‖ ≤ 2 / (4 * δ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_z_sub
    exact h1.trans h2
  dsimp [fejer1]
  simp_rw [hpow]
  calc (1 / (R : ℝ)) * ‖∑ j ∈ range R, z ^ j‖ ^ 2
      ≤ (1 / (R : ℝ)) * (2 / (4 * δ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
    _ = 1 / (4 * (R : ℝ) * δ ^ 2) := by field_simp [hRpos.ne', hδ.ne']; ring

private theorem fejer_tail_integral {R : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∫ t in δ..(1 - δ), fejer1 R t ≤ 1 / (4 * (R : ℝ) * δ ^ 2) := by
  have hle : δ ≤ 1 - δ := by linarith
  have h1 : ∫ t in δ..(1 - δ), fejer1 R t ≤ ∫ _t in δ..(1 - δ), (1 / (4 * (R : ℝ) * δ ^ 2)) := by
    apply intervalIntegral.integral_mono_on hle
      ((fejer1_continuous R).intervalIntegrable _ _)
      intervalIntegrable_const
    intro t ht
    exact fejer1_tail_pointwise hR hδ ht.1 ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hlen : (1 - δ) - δ ≤ 1 := by linarith
  calc ∫ t in δ..(1 - δ), fejer1 R t
      ≤ (1 - δ - δ) * (1 / (4 * (R : ℝ) * δ ^ 2)) := h1
    _ ≤ 1 * (1 / (4 * (R : ℝ) * δ ^ 2)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = 1 / (4 * (R : ℝ) * δ ^ 2) := one_mul _

private noncomputable def torusIntR : ∀ m : ℕ, ((Fin m → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | m + 1, f => ∫ t in (0 : ℝ)..1, torusIntR m (fun v => f (Fin.cons t v))

private theorem torusInt_ofReal {m : ℕ} (f : (Fin m → ℝ) → ℝ) :
    torusInt m (fun v => (f v : ℂ)) = (torusIntR m f : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [torusInt, torusIntR]
    simp_rw [ih]
    exact intervalIntegral.integral_ofReal

private theorem torusIntR_continuous {m : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → (Fin m → ℝ) → ℝ} (hf : Continuous (fun p : α × (Fin m → ℝ) => f p.1 p.2)) :
    Continuous (fun a => torusIntR m (f a)) := by
  induction m generalizing α with
  | zero =>
    dsimp [torusIntR]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | succ m ih =>
    dsimp [torusIntR]
    have hg : Continuous (fun p : (α × ℝ) × (Fin m → ℝ) => f p.1.1 (Fin.cons p.1.2 p.2)) := by
      refine hf.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
      exact continuous_pi fun i => Fin.cases (continuous_snd.comp continuous_fst)
        (fun j => (continuous_apply j).comp continuous_snd) i
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (ih hg) 0 1

private theorem torusIntR_mono {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ v, f v ≤ g v) :
    torusIntR m f ≤ torusIntR m g := by
  induction m with
  | zero => exact hfg Fin.elim0
  | succ m ih =>
    dsimp [torusIntR]
    have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons p.1 p.2)) :=
      hf.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    have hg_cons : Continuous (fun p : ℝ × (Fin m → ℝ) => g (Fin.cons p.1 p.2)) :=
      hg.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
    exact intervalIntegral.integral_mono_on zero_le_one
      ((torusIntR_continuous hf_cons).intervalIntegrable 0 1)
      ((torusIntR_continuous hg_cons).intervalIntegrable 0 1)
      (fun t _ => ih (hf_cons.comp (continuous_const.prodMk continuous_id))
        (hg_cons.comp (continuous_const.prodMk continuous_id)) (fun v => hfg (Fin.cons t v)))

private theorem torusIntR_add {m : ℕ} {f g : (Fin m → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    torusIntR m (fun v => f v + g v) = torusIntR m f + torusIntR m g := by
  have h := torusInt_add (f := fun v => (f v : ℂ)) (g := fun v => (g v : ℂ))
    (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg)
  have h1 : (fun v => ((f v + g v : ℝ) : ℂ)) = fun v => (f v : ℂ) + (g v : ℂ) := by
    ext v; push_cast; rfl
  rw [← h1, torusInt_ofReal, torusInt_ofReal, torusInt_ofReal] at h
  exact_mod_cast h

private theorem torusIntR_const_mul {m : ℕ} (c : ℝ) (f : (Fin m → ℝ) → ℝ) :
    torusIntR m (fun v => c * f v) = c * torusIntR m f := by
  have h := torusInt_const_mul (c : ℂ) (f := fun v => (f v : ℂ))
  have h1 : (fun v => ((c * f v : ℝ) : ℂ)) = fun v => (c : ℂ) * (f v : ℂ) := by
    ext v; push_cast; rfl
  rw [← h1, torusInt_ofReal, torusInt_ofReal] at h
  exact_mod_cast h

private theorem torusIntR_prod {m : ℕ} (k : Fin m → ℝ → ℝ) :
    torusIntR m (fun v => ∏ i : Fin m, k i (v i)) =
      ∏ i : Fin m, ∫ t in (0 : ℝ)..1, k i t := by
  have h := torusInt_prod (fun i t => (k i t : ℂ))
  have h1 : (fun v : Fin m → ℝ => ((∏ i : Fin m, k i (v i) : ℝ) : ℂ)) =
      fun v : Fin m → ℝ => ∏ i : Fin m, (k i (v i) : ℂ) := by
    ext v; push_cast; rfl
  rw [← h1, torusInt_ofReal] at h
  have h2 : ∏ i : Fin m, ∫ t in (0 : ℝ)..1, (k i t : ℂ) =
      ((∏ i : Fin m, ∫ t in (0 : ℝ)..1, k i t : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun i _ => intervalIntegral.integral_ofReal
  rw [h2] at h
  exact_mod_cast h

-- Pointwise bump bound for multidimensional Fejer error:
-- On [0, 1]^m, if g(0) = 0, |g(v)| <= 2, and |g(v)| <= M * max_i dist(v_i, Z),
-- then |torusIntR m (fun v => g v * prod_i fejer1 R (v i))| <= M * delta + 2 * m / (4 * R * delta^2)
private theorem fejer_approx_error {m R : ℕ} (hR : 1 ≤ R) {M δ : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {g : (Fin m → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_bd : ∀ v, |g v| ≤ 2)
    (hg_lip : ∀ v, (∀ i : Fin m, v i ∈ Set.Icc (0 : ℝ) 1 → v i ≤ δ ∨ 1 - δ ≤ v i) →
      (∀ i : Fin m, v i ∈ Set.Icc (0 : ℝ) 1) → |g v| ≤ M * δ) :
    |torusIntR m (fun v => g v * ∏ i : Fin m, fejer1 R (v i))| ≤
      M * δ + 2 * (m : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
  -- Use induction on m! Actually, even cleaner: bound |torusIntR m (...)| <= torusIntR m (|g v| * prod fejer1)
  -- and note for all v in [0,1]^m: |g v| <= M * δ + 2 * ∑_i 1_{δ <= v i <= 1 - δ}!
  -- To keep everything continuous, bound directly by splitting each 1D integral into [0,δ] ∪ [δ,1-δ] ∪ [1-δ,1]!
  -- Let us prove directly by induction on m that:
  -- For any continuous h : (Fin m -> R) -> R with |h v| <= B and |h v| <= A when all v_i in [0,δ] ∪ [1-δ,1],
  -- |torusIntR m (fun v => h v * prod_i fejer1 R (v i))| <= A + B * m / (4 * R * δ^2)!
  have hmain : ∀ (k : ℕ) (h : (Fin k → ℝ) → ℝ) (A B : ℝ),
      0 ≤ A → 0 ≤ B → Continuous h →
      (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) → |h v| ≤ B) →
      (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i, v i ≤ δ ∨ 1 - δ ≤ v i) → |h v| ≤ A) →
      |torusIntR k (fun v => h v * ∏ i : Fin k, fejer1 R (v i))| ≤
        A + B * (k : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro h A B _ hB _ _ hsmall
      dsimp [torusIntR]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.cast_zero, mul_zero,
        zero_div, add_zero]
      exact hsmall Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    | succ k ih =>
      intro h A B hA hB hh_cont hbig hsmall
      dsimp [torusIntR]
      have hsplit : ∀ t : ℝ,
          torusIntR k (fun v => h (Fin.cons t v) * ∏ i : Fin (k + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) t v i)) =
          fejer1 R t * torusIntR k (fun v => h (Fin.cons t v) * ∏ j : Fin k, fejer1 R (v j)) := by
        intro t
        have heq : (fun v : Fin k → ℝ => h (Fin.cons t v) * ∏ i : Fin (k + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) t v i)) =
            fun v => fejer1 R t * (h (Fin.cons t v) * ∏ j : Fin k, fejer1 R (v j)) := by
          ext v; rw [Fin.prod_univ_succ]; simp; ring
        rw [heq, torusIntR_const_mul]
      simp_rw [hsplit]
      let inner (t : ℝ) : ℝ := torusIntR k (fun v => h (Fin.cons t v) * ∏ j : Fin k, fejer1 R (v j))
      have hh_cons : Continuous (fun p : ℝ × (Fin k → ℝ) => h (Fin.cons p.1 p.2) * ∏ j : Fin k, fejer1 R (p.2 j)) := by
        refine (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_fst
          (fun j => (continuous_apply j).comp continuous_snd) i)).mul ?_
        exact continuous_finset_prod _ fun j _ =>
          (fejer1_continuous R).comp ((continuous_apply j).comp continuous_snd)
      have hinner_cont : Continuous inner := torusIntR_continuous hh_cons
      have hinner_big : ∀ t ∈ Set.Icc (0 : ℝ) 1, |inner t| ≤ B := by
        intro t ht
        have h1 := ih (fun v => h (Fin.cons t v)) B B hB hB
          (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
          (fun v hv => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
          (fun v hv _ => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
        -- Wait: ih has B + B * k / (4 R δ^2), we want exact <= B!
        -- Prove |torusIntR k (fun v => f v * prod fejer1)| <= B directly:
        have hle_B : ∀ (m : ℕ) (f : (Fin m → ℝ) → ℝ), Continuous f →
            (∀ v, (∀ i, v i ∈ Set.Icc (0 : ℝ) 1) → |f v| ≤ B) →
            |torusIntR m (fun v => f v * ∏ i : Fin m, fejer1 R (v i))| ≤ B := by
          intro m
          induction m with
          | zero =>
            intro f _ hfB
            dsimp [torusIntR]; simp; exact hfB Fin.elim0 (fun i => Fin.elim0 i)
          | succ m ihm =>
            intro f hf_c hfB
            dsimp [torusIntR]
            have hsp : ∀ u : ℝ,
                torusIntR m (fun v => f (Fin.cons u v) * ∏ i : Fin (m + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) u v i)) =
                fejer1 R u * torusIntR m (fun v => f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j)) := by
              intro u
              have heq : (fun v : Fin m → ℝ => f (Fin.cons u v) * ∏ i : Fin (m + 1), fejer1 R (Fin.cons (α := fun _ => ℝ) u v i)) =
                  fun v => fejer1 R u * (f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j)) := by
                ext v; rw [Fin.prod_univ_succ]; simp; ring
              rw [heq, torusIntR_const_mul]
            simp_rw [hsp]
            have hf_cons : Continuous (fun p : ℝ × (Fin m → ℝ) =>
                f (Fin.cons p.1 p.2) * ∏ j : Fin m, fejer1 R (p.2 j)) :=
              (hf_c.comp (continuous_pi fun i => Fin.cases continuous_fst
                (fun j => (continuous_apply j).comp continuous_snd) i)).mul
                (continuous_finset_prod _ fun j _ =>
                  (fejer1_continuous R).comp ((continuous_apply j).comp continuous_snd))
            have h1 := intervalIntegral.abs_integral_le_integral_abs
              (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1) zero_le_one
              (f := fun u => fejer1 R u * torusIntR m (fun v => f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j)))
            have h2 : ∫ u in (0 : ℝ)..1, |fejer1 R u * torusIntR m (fun v => f (Fin.cons u v) * ∏ j : Fin m, fejer1 R (v j))| ≤
                ∫ u in (0 : ℝ)..1, (fejer1 R u * B) := by
              apply intervalIntegral.integral_mono_on zero_le_one
                (((fejer1_continuous R).mul (torusIntR_continuous hf_cons)).abs.intervalIntegrable 0 1)
                (((fejer1_continuous R).mul continuous_const).intervalIntegrable 0 1)
              intro u hu
              simp only [Pi.mul_apply]
              rw [abs_mul, abs_of_nonneg (fejer1_nonneg R u)]
              apply mul_le_mul_of_nonneg_left _ (fejer1_nonneg R u)
              exact ihm (fun v => f (Fin.cons u v))
                (hf_c.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
                (fun v hv => hfB (Fin.cons u v) (fun i => Fin.cases hu hv i))
            rw [intervalIntegral.integral_mul_const, fejer1_integral_one hR, one_mul] at h2
            exact h1.trans h2
        exact hle_B k (fun v => h (Fin.cons t v))
          (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
          (fun v hv => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
      have hinner_small : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t ≤ δ ∨ 1 - δ ≤ t) →
          |inner t| ≤ A + B * (k : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
        intro t ht ht_edge
        exact ih (fun v => h (Fin.cons t v)) A B hA hB
          (hh_cont.comp (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i))
          (fun v hv => hbig (Fin.cons t v) (fun i => Fin.cases ht hv i))
          (fun v hv hv_edge => hsmall (Fin.cons t v) (fun i => Fin.cases ht hv i)
            (fun i => Fin.cases ht_edge hv_edge i))
      let M_sm : ℝ := A + B * (k : ℝ) / (4 * (R : ℝ) * δ ^ 2)
      have hM_sm_nonneg : 0 ≤ M_sm := by dsimp [M_sm]; positivity
      have habs_int : |∫ t in (0 : ℝ)..1, fejer1 R t * inner t| ≤
          ∫ t in (0 : ℝ)..1, |fejer1 R t * inner t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      have hf_int : ∀ a b : ℝ, IntervalIntegrable (fun t => |fejer1 R t * inner t|) MeasureTheory.volume a b :=
        fun a b => ((fejer1_continuous R).mul hinner_cont).abs.intervalIntegrable a b
      have hsplit_int : ∫ t in (0 : ℝ)..1, |fejer1 R t * inner t| =
          (∫ t in (0 : ℝ)..δ, |fejer1 R t * inner t|) +
          (∫ t in δ..(1 - δ), |fejer1 R t * inner t|) +
          (∫ t in (1 - δ)..1, |fejer1 R t * inner t|) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (1 - δ)) (hf_int (1 - δ) 1),
            ← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 δ) (hf_int δ (1 - δ))]
      have hseg1 : ∫ t in (0 : ℝ)..δ, |fejer1 R t * inner t| ≤
          ∫ t in (0 : ℝ)..δ, fejer1 R t * M_sm := by
        apply intervalIntegral.integral_mono_on hδ.le (hf_int 0 δ)
          (((fejer1_continuous R).mul continuous_const).intervalIntegrable 0 δ)
        intro t ht
        rw [abs_mul, abs_of_nonneg (fejer1_nonneg R t)]
        exact mul_le_mul_of_nonneg_left
          (hinner_small t ⟨ht.1, ht.2.trans (by linarith)⟩ (Or.inl ht.2)) (fejer1_nonneg R t)
      have hseg2 : ∫ t in δ..(1 - δ), |fejer1 R t * inner t| ≤
          ∫ t in δ..(1 - δ), fejer1 R t * B := by
        apply intervalIntegral.integral_mono_on (by linarith) (hf_int δ (1 - δ))
          (((fejer1_continuous R).mul continuous_const).intervalIntegrable δ (1 - δ))
        intro t ht
        rw [abs_mul, abs_of_nonneg (fejer1_nonneg R t)]
        exact mul_le_mul_of_nonneg_left
          (hinner_big t ⟨hδ.le.trans ht.1, ht.2.trans (by linarith)⟩) (fejer1_nonneg R t)
      have hseg3 : ∫ t in (1 - δ)..1, |fejer1 R t * inner t| ≤
          ∫ t in (1 - δ)..1, fejer1 R t * M_sm := by
        apply intervalIntegral.integral_mono_on (by linarith) (hf_int (1 - δ) 1)
          (((fejer1_continuous R).mul continuous_const).intervalIntegrable (1 - δ) 1)
        intro t ht
        rw [abs_mul, abs_of_nonneg (fejer1_nonneg R t)]
        exact mul_le_mul_of_nonneg_left
          (hinner_small t ⟨by linarith [ht.1], ht.2⟩ (Or.inr ht.1)) (fejer1_nonneg R t)
      have hfejer_sum :
          (∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in (1 - δ)..1, fejer1 R t) ≤ 1 := by
        have hpos_mid : 0 ≤ ∫ t in δ..(1 - δ), fejer1 R t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => fejer1_nonneg R t)
        have htot : (∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in δ..(1 - δ), fejer1 R t) +
            (∫ t in (1 - δ)..1, fejer1 R t) = ∫ t in (0 : ℝ)..1, fejer1 R t := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((fejer1_continuous R).intervalIntegrable 0 δ)
            ((fejer1_continuous R).intervalIntegrable δ (1 - δ)),
            intervalIntegral.integral_add_adjacent_intervals
            ((fejer1_continuous R).intervalIntegrable 0 (1 - δ))
            ((fejer1_continuous R).intervalIntegrable (1 - δ) 1)]
        rw [fejer1_integral_one hR] at htot
        linarith
      have htail := fejer_tail_integral hR hδ hδhalf
      rw [intervalIntegral.integral_mul_const] at hseg1 hseg2 hseg3
      have hcomb : ∫ t in (0 : ℝ)..1, |fejer1 R t * inner t| ≤
          ((∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in (1 - δ)..1, fejer1 R t)) * M_sm +
          (∫ t in δ..(1 - δ), fejer1 R t) * B := by
        linarith [hsplit_int, hseg1, hseg2, hseg3]
      have hpart1 : ((∫ t in (0 : ℝ)..δ, fejer1 R t) + (∫ t in (1 - δ)..1, fejer1 R t)) * M_sm ≤ M_sm := by
        calc _ ≤ 1 * M_sm := mul_le_mul_of_nonneg_right hfejer_sum hM_sm_nonneg
          _ = M_sm := one_mul _
      have hpart2 : (∫ t in δ..(1 - δ), fejer1 R t) * B ≤ B / (4 * (R : ℝ) * δ ^ 2) := by
        calc _ ≤ (1 / (4 * (R : ℝ) * δ ^ 2)) * B := mul_le_mul_of_nonneg_right htail hB
          _ = B / (4 * (R : ℝ) * δ ^ 2) := by ring
      have hfinal : M_sm + B / (4 * (R : ℝ) * δ ^ 2) =
          A + B * ((k + 1 : ℕ) : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
        dsimp [M_sm]; push_cast; ring
      linarith [habs_int, hcomb, hpart1, hpart2, hfinal]
  exact hmain m g (M * δ) 2 (mul_nonneg hM hδ.le) (by norm_num) hg_cont
    (fun v _ => hg_bd v) (fun v hv hv_edge => hg_lip v (fun i _ => hv_edge i) hv)

private def unflat (b : ℕ) (v : Fin (b * b) → ℝ) : Fin b → Fin b → ℝ :=
  fun p q => v (finProdFinEquiv (p, q))

private def flat (b : ℕ) (t : Fin b → Fin b → ℝ) : Fin (b * b) → ℝ :=
  fun i => t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private def unflatZ (b : ℕ) (ξ : Fin (b * b) → ℤ) : Fin b → Fin b → ℤ :=
  fun p q => ξ (finProdFinEquiv (p, q))

private theorem unflat_flat (b : ℕ) (t : Fin b → Fin b → ℝ) : unflat b (flat b t) = t := by
  ext p q
  simp [unflat, flat]

private theorem unflat_add (b : ℕ) (v w : Fin (b * b) → ℝ) :
    unflat b (v + w) = fun p q => unflat b v p q + unflat b w p q := by
  ext p q; rfl

private theorem sum_flat_eq (b : ℕ) (ξ : Fin (b * b) → ℤ) (t : Fin b → Fin b → ℝ) :
    ∑ i : Fin (b * b), (ξ i : ℝ) * flat b t i =
      ∑ p : Fin b, ∑ q : Fin b, (unflatZ b ξ p q : ℝ) * t p q := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv
    (fun pq : Fin b × Fin b => (unflatZ b ξ pq.1 pq.2 : ℝ) * t pq.1 pq.2)
    (fun i : Fin (b * b) => (ξ i : ℝ) * flat b t i) ?_).symm
  intro ⟨p, q⟩
  simp [unflatZ, flat]

private theorem continuous_cMat_eval {s b : ℕ} (hs : 1 ≤ s) {M : ℝ} {F : Mat s b → ℝ}
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    {X : Mat s b} (hX : IsU s b X) :
    Continuous (fun v : Fin (b * b) → ℝ => F (CMat s b (unflat b v) * X)) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨ε / M', div_pos hε hM'_pos, fun w hdist => ?_⟩
  rw [Real.dist_eq]
  let diff : Fin b → Fin b → ℝ := fun p q => unflat b w p q - unflat b v p q
  have hmul : CMat s b (unflat b w) * X = CMat s b diff * (CMat s b (unflat b v) * X) := by
    rw [← Matrix.mul_assoc, cMat_mul_cMat hs]
    congr 2
    ext p q; dsimp [diff]; ring
  rw [hmul]
  have hdiff_le : ∀ p q, |diff p q| ≤ dist w v := by
    intro p q
    dsimp [diff, unflat]
    rw [← Real.dist_eq]
    exact dist_le_pi_dist w v (finProdFinEquiv (p, q))
  have hEbd := cMat_sub_one_le (s := s) diff dist_nonneg hdiff_le
  have hlip := hFlip (CMat s b (unflat b v) * X) (CMat s b diff)
    (by
      rw [cMat_mul_eq_add hs (unflat b v) hX]
      refine ⟨?_, ?_⟩
      · intro i j p q hji
        have hnot : ¬(i.val = 0 ∧ j.val = s) := by have : j.val < i.val := hji; omega
        dsimp only
        rw [if_neg hnot, add_zero]
        exact hX.1 i j p q hji
      · intro i p q
        have hnot : ¬(i.val = 0 ∧ i.val = s) := by omega
        dsimp only
        rw [if_neg hnot, add_zero]
        exact hX.2 i p q)
    (cMat_isU hs diff) (dist w v) dist_nonneg hEbd
  have h1 : M * dist w v ≤ M' * dist w v := mul_le_mul_of_nonneg_right (le_max_left M 1) dist_nonneg
  have h2 : M' * dist w v < ε := by
    have := (lt_div_iff₀' hM'_pos).mp hdist
    linarith
  linarith

private theorem cMat_isU_mul {s b : ℕ} (hs : 1 ≤ s) (t : Fin b → Fin b → ℝ)
    {X : Mat s b} (hX : IsU s b X) : IsU s b (CMat s b t * X) := by
  rw [cMat_mul_eq_add hs t hX]
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hnot : ¬(i.val = 0 ∧ j.val = s) := by have : j.val < i.val := hji; omega
    dsimp only
    rw [if_neg hnot, add_zero]
    exact hX.1 i j p q hji
  · intro i p q
    have hnot : ¬(i.val = 0 ∧ i.val = s) := by omega
    dsimp only
    rw [if_neg hnot, add_zero]
    exact hX.2 i p q

private noncomputable def vCoeff {s b : ℕ} (F : Mat s b → ℝ) (ξ : Fin (b * b) → ℤ) (X : Mat s b) : ℂ :=
  torusInt (b * b) (fun v =>
    (F (CMat s b (unflat b v) * X) : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * v i) : ℝ) : ℂ) * Complex.I))

private theorem vCoeff_norm_le_one {s b : ℕ} (hs : 1 ≤ s) {F : Mat s b → ℝ}
    (hFbd : ∀ X, IsU s b X → |F X| ≤ 1) (ξ : Fin (b * b) → ℤ) {X : Mat s b} (hX : IsU s b X) :
    ‖vCoeff F ξ X‖ ≤ 1 := by
  apply torusInt_norm_le zero_le_one
  intro v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hFbd _ (cMat_isU_mul hs (unflat b v) hX)

private theorem vCoeff_mul_gamma {s b : ℕ} (hs : 1 ≤ s) {F : Mat s b → ℝ}
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X)
    (ξ : Fin (b * b) → ℤ) {X γ : Mat s b} (hX : IsU s b X) (hγ : IsU s b γ)
    (hγz : ∀ u v, ∃ z : ℤ, γ u v = z) :
    vCoeff F ξ (X * γ) = vCoeff F ξ X := by
  dsimp [vCoeff]
  congr 1; ext v
  rw [← Matrix.mul_assoc, hFgam (CMat s b (unflat b v) * X) γ (cMat_isU_mul hs _ hX) hγ hγz]

private theorem vCoeff_lip {s b : ℕ} (hs : 1 ≤ s) {M : ℝ} {F : Mat s b → ℝ}
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    (ξ : Fin (b * b) → ℤ) {X E' : Mat s b} (hX : IsU s b X) (hE' : IsU s b E')
    {d : ℝ} (hd : 0 ≤ d) (hEbd : ∀ u v, |(E' - 1) u v| ≤ d) :
    ‖vCoeff F ξ (E' * X) - vCoeff F ξ X‖ ≤ M * d := by
  have hEX : IsU s b (E' * X) := by
    refine ⟨?_, ?_⟩
    · intro i j p q hji
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro r _
      by_cases hki : k < i
      · rw [hE'.1 i k p r hki, zero_mul]
      · rw [hX.1 k j r q (lt_of_lt_of_le hji (not_lt.mp hki)), mul_zero]
    · intro i p q
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · calc ∑ r : Fin b, E' (i, p) (i, r) * X (i, r) (i, q)
            = ∑ r : Fin b, (if p = r then (1 : ℝ) else 0) * (if r = q then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun r _ => by rw [hE'.2, hX.2]
          _ = ∑ r : Fin b, if r = p then (if r = q then (1 : ℝ) else 0) else 0 := by
                refine Finset.sum_congr rfl fun r _ => by
                  by_cases h : r = p
                  · subst h; simp
                  · have h' : p ≠ r := Ne.symm h; simp [h, h']
          _ = if p = q then 1 else 0 := by simp
      · intro k _ hki
        apply Finset.sum_eq_zero; intro r _
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hE'.1 i k p r hlt, zero_mul]
        · rw [hX.1 k i r q hgt, mul_zero]
      · simp
  let efn : (Fin (b * b) → ℝ) → ℂ := fun v =>
    Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * v i) : ℝ) : ℂ) * Complex.I)
  have hefn_cont : Continuous efn :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_neg.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i))))).mul continuous_const)
  have hf1 : Continuous (fun v => (F (CMat s b (unflat b v) * (E' * X)) : ℂ) * efn v) :=
    (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hEX)).mul hefn_cont
  have hf2 : Continuous (fun v => -(F (CMat s b (unflat b v) * X) : ℂ) * efn v) :=
    (continuous_neg.comp (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hX))).mul hefn_cont
  have hsub : vCoeff F ξ (E' * X) - vCoeff F ξ X =
      torusInt (b * b) (fun v =>
        ((F (CMat s b (unflat b v) * (E' * X)) - F (CMat s b (unflat b v) * X) : ℝ) : ℂ) * efn v) := by
    dsimp [vCoeff]
    have hneg : -torusInt (b * b) (fun v => (F (CMat s b (unflat b v) * X) : ℂ) * efn v) =
        torusInt (b * b) (fun v => -(F (CMat s b (unflat b v) * X) : ℂ) * efn v) := by
      have := torusInt_const_mul (-1 : ℂ) (f := fun v => (F (CMat s b (unflat b v) * X) : ℂ) * efn v)
      simpa [neg_mul] using this.symm
    rw [sub_eq_add_neg, hneg, ← torusInt_add hf1 hf2]
    congr 1; ext v; push_cast; ring
  rw [hsub]
  have hM0 : 0 ≤ M * d := by
    have h := hFlip X 1 hX (by
      refine ⟨fun i j p q hji => ?_, fun i p q => by simp [Matrix.one_apply]⟩
      have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
      simp [Matrix.one_apply, hne]) d hd (fun u v => by simp [hd])
    exact (abs_nonneg _).trans h
  apply torusInt_norm_le hM0
  intro v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he1 : ‖efn v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [he1, mul_one]
  have hcomm : CMat s b (unflat b v) * (E' * X) = E' * (CMat s b (unflat b v) * X) := by
    rw [← Matrix.mul_assoc, cMat_comm hs (unflat b v) hE', Matrix.mul_assoc]
  rw [hcomm]
  exact hFlip (CMat s b (unflat b v) * X) E' (cMat_isU_mul hs _ hX) hE' d hd hEbd

private theorem vCoeff_central {s b : ℕ} (hs : 1 ≤ s) {M : ℝ} {F : Mat s b → ℝ}
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X)
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    (ξ : Fin (b * b) → ℤ) {X : Mat s b} (hX : IsU s b X) (t : Fin b → Fin b → ℝ) :
    vCoeff F ξ (CMat s b t * X) =
      Complex.exp (((2 * Real.pi * ∑ p : Fin b, ∑ q : Fin b, (unflatZ b ξ p q : ℝ) * t p q : ℝ) : ℂ) *
        Complex.I) * vCoeff F ξ X := by
  let g : (Fin (b * b) → ℝ) → ℂ := fun v =>
    (F (CMat s b (unflat b v) * X) : ℂ) *
      Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * v i) : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hX)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_neg.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
          continuous_const.mul (continuous_apply i))))).mul continuous_const))
  have hg_per : ∀ (i : Fin (b * b)) (v : Fin (b * b) → ℝ),
      g (Function.update v i (v i + 1)) = g v := by
    intro i v
    dsimp [g]
    let e_i : Fin (b * b) → ℝ := fun j => if j = i then 1 else 0
    have hupd_eq : Function.update v i (v i + 1) = v + e_i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [e_i]
      · simp [e_i, hji]
    rw [hupd_eq]
    have hF_eq : F (CMat s b (unflat b (v + e_i)) * X) = F (CMat s b (unflat b v) * X) := by
      rw [unflat_add, ← cMat_mul_cMat hs, Matrix.mul_assoc,
        cMat_comm hs (unflat b e_i) hX, ← Matrix.mul_assoc]
      apply hFgam (CMat s b (unflat b v) * X) (CMat s b (unflat b e_i))
        (cMat_isU_mul hs _ hX) (cMat_isU hs _)
      intro u w
      dsimp [CMat, unflat, e_i]
      split_ifs
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    have hexp_eq :
        Complex.exp (((-(2 * Real.pi * ∑ j : Fin (b * b), (ξ j : ℝ) * (v + e_i) j) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(2 * Real.pi * ∑ j : Fin (b * b), (ξ j : ℝ) * v j) : ℝ) : ℂ) * Complex.I) := by
      have hsum : ∑ j : Fin (b * b), (ξ j : ℝ) * (v + e_i) j =
          (∑ j : Fin (b * b), (ξ j : ℝ) * v j) + (ξ i : ℝ) := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hji; simp [e_i, hji]
        · simp
      rw [hsum]
      have hsplit :
          (((-(2 * Real.pi * ((∑ j : Fin (b * b), (ξ j : ℝ) * v j) + (ξ i : ℝ))) : ℝ) : ℂ) * Complex.I) =
          (((-(2 * Real.pi * ∑ j : Fin (b * b), (ξ j : ℝ) * v j) : ℝ) : ℂ) * Complex.I) +
          (((-ξ i : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hF_eq, hexp_eq]
  let c : ℂ := Complex.exp (((2 * Real.pi * ∑ i : Fin (b * b), (ξ i : ℝ) * flat b t i : ℝ) : ℂ) * Complex.I)
  have hc_eq : c =
      Complex.exp (((2 * Real.pi * ∑ p : Fin b, ∑ q : Fin b, (unflatZ b ξ p q : ℝ) * t p q : ℝ) : ℂ) *
        Complex.I) := by
    dsimp [c]; rw [sum_flat_eq]
  rw [← hc_eq]
  have hrew : vCoeff F ξ (CMat s b t * X) = torusInt (b * b) (fun v => c * g (v + flat b t)) := by
    dsimp [vCoeff, g, c]
    congr 1; ext v
    have hm : CMat s b (unflat b v) * (CMat s b t * X) =
        CMat s b (unflat b (v + flat b t)) * X := by
      rw [← Matrix.mul_assoc, cMat_mul_cMat hs, unflat_add, unflat_flat]
    rw [hm, mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2
    have hsum : ∑ i : Fin (b * b), (ξ i : ℝ) * (v i + flat b t i) =
        (∑ i : Fin (b * b), (ξ i : ℝ) * v i) + (∑ i : Fin (b * b), (ξ i : ℝ) * flat b t i) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum]; push_cast; ring
  rw [hrew, torusInt_const_mul, torusInt_shift hg_cont hg_per (flat b t)]
  rfl

private abbrev FreqIdx (b R : ℕ) := Fin (b * b) → Fin (2 * R - 1)

private def freqVal (R : ℕ) (j : Fin (2 * R - 1)) : ℤ := (j.val : ℤ) - ((R : ℤ) - 1)

private noncomputable def freqWeight {b R : ℕ} (ξ : FreqIdx b R) : ℝ :=
  ∏ i : Fin (b * b), (1 - |(freqVal R (ξ i) : ℝ)| / (R : ℝ))

private theorem freqWeight_bounds {b R : ℕ} (hR : 1 ≤ R) (ξ : FreqIdx b R) :
    0 ≤ freqWeight ξ ∧ freqWeight ξ ≤ 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hterm : ∀ i : Fin (b * b),
      0 ≤ 1 - |(freqVal R (ξ i) : ℝ)| / (R : ℝ) ∧ 1 - |(freqVal R (ξ i) : ℝ)| / (R : ℝ) ≤ 1 := by
    intro i
    have hlt := (ξ i).isLt
    have habs : |(freqVal R (ξ i) : ℝ)| ≤ (R : ℝ) := by
      dsimp [freqVal]
      rw [abs_le]
      have h1 : ((ξ i).val : ℝ) ≤ 2 * (R : ℝ) - 1 := by
        have hnat : ((ξ i).val : ℝ) ≤ ((2 * R - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (ξ i).val ≤ 2 * R - 1 by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * R)] at hnat
        push_cast at hnat
        exact hnat
      have h0 : (0 : ℝ) ≤ ((ξ i).val : ℝ) := by positivity
      push_cast
      constructor <;> linarith
    have hdiv1 : |(freqVal R (ξ i) : ℝ)| / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr habs
    have hdiv0 : 0 ≤ |(freqVal R (ξ i) : ℝ)| / (R : ℝ) := by positivity
    constructor <;> linarith
  dsimp [freqWeight]
  exact ⟨Finset.prod_nonneg fun i _ => (hterm i).1,
    Finset.prod_le_one (fun i _ => (hterm i).1) (fun i _ => (hterm i).2)⟩

private theorem fejer1C_eq_freq_sum {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    (fejer1 R t : ℂ) =
      ∑ j : Fin (2 * R - 1),
        ((1 - |(freqVal R j : ℝ)| / (R : ℝ) : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * (freqVal R j : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  have heven : fejer1 R t = fejer1 R (-t) := by
    have hC := fejer1_eq_re hR t
    have hCm := fejer1_eq_re hR (-t)
    have hsum : fejer1C R (-t) = fejer1C R t := by
      dsimp [fejer1C]
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Ioo] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro k hk; refine ⟨-k, ?_, by omega⟩; rw [mem_Ioo] at hk ⊢; omega
      · intro k _; simp [abs_neg]
    have hEq : (fejer1 R t : ℂ) = (fejer1 R (-t) : ℂ) := by rw [hC, hCm, hsum]
    exact_mod_cast hEq
  rw [heven, fejer1_eq_re hR (-t)]
  dsimp [fejer1C]
  refine (Finset.sum_bij (fun j : Fin (2 * R - 1) => fun _ => freqVal R j) ?_ ?_ ?_ ?_).symm
  · intro j _; rw [mem_Ioo]; dsimp [freqVal]; have := j.isLt; omega
  · intro j1 _ j2 _ heq; dsimp [freqVal] at heq; ext; omega
  · intro k hk
    rw [mem_Ioo] at hk
    refine ⟨⟨(k + ((R : ℤ) - 1)).toNat, by omega⟩, mem_univ _, ?_⟩
    dsimp [freqVal]; omega
  · intro j _
    congr 2; push_cast; ring

private theorem fejer_prod_expansion {b R : ℕ} (hR : 1 ≤ R) (v : Fin (b * b) → ℝ) :
    ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ) =
      ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
        Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (freqVal R (ξ i) : ℝ) * v i) : ℝ) : ℂ) * Complex.I) := by
  push_cast
  simp_rw [fejer1C_eq_freq_sum hR]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · dsimp [freqWeight]; push_cast; rfl
  · congr 1
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring

private theorem fejer_approx_F {s b R : ℕ} (hs : 1 ≤ s) (hR : 1 ≤ R) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) {F : Mat s b → ℝ}
    (hFbd : ∀ X, IsU s b X → |F X| ≤ 1)
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X)
    (hFlip : ∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
      |F (E' * X) - F X| ≤ M * d)
    {X : Mat s b} (hX : IsU s b X) :
    ‖(F X : ℂ) - ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X‖ ≤
      M * δ + 2 * ((b * b : ℕ) : ℝ) / (4 * (R : ℝ) * δ ^ 2) := by
  have hsum_eq :
      ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X =
      torusInt (b * b) (fun v =>
        (F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) := by
    have h1 : ∀ ξ : FreqIdx b R,
        ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X =
        torusInt (b * b) (fun v =>
          ((freqWeight ξ : ℝ) : ℂ) *
            ((F (CMat s b (unflat b v) * X) : ℂ) *
              Complex.exp (((-(2 * Real.pi * ∑ i : Fin (b * b), (freqVal R (ξ i) : ℝ) * v i) : ℝ) : ℂ) *
                Complex.I))) :=
      fun ξ => (torusInt_const_mul _).symm
    simp_rw [h1]
    rw [← torusInt_sum]
    · congr 1; ext v
      rw [fejer_prod_expansion hR v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    · intro ξ _
      exact continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_cMat_eval hs hFlip hX)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_neg.comp (continuous_const.mul (continuous_finset_sum _ fun i _ =>
            continuous_const.mul (continuous_apply i))))).mul continuous_const)))
  have hFX_eq : (F X : ℂ) =
      torusInt (b * b) (fun v => (F X : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) := by
    rw [torusInt_const_mul, torusInt_ofReal, torusIntR_prod]
    simp [fejer1_integral_one hR]
  have hdiff_eq :
      (F X : ℂ) - ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) X =
      ((torusIntR (b * b) (fun v => (F X - F (CMat s b (unflat b v) * X)) *
        ∏ i : Fin (b * b), fejer1 R (v i)) : ℝ) : ℂ) := by
    rw [hsum_eq, ← torusInt_ofReal]
    conv_lhs => rw [hFX_eq]
    have hneg : -torusInt (b * b) (fun v =>
        (F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) =
        torusInt (b * b) (fun v =>
          -(F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) := by
      have := torusInt_const_mul (-1 : ℂ) (f := fun v =>
        (F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ))
      simpa [neg_mul] using this.symm
    have hprod_cont : Continuous (fun v : Fin (b * b) → ℝ =>
        ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_finset_prod _ fun i _ =>
        (fejer1_continuous R).comp (continuous_apply i))
    have hadd := torusInt_add
      (f := fun v : Fin (b * b) → ℝ => (F X : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ))
      (g := fun v : Fin (b * b) → ℝ => -(F (CMat s b (unflat b v) * X) : ℂ) * ((∏ i : Fin (b * b), fejer1 R (v i) : ℝ) : ℂ))
      (continuous_const.mul hprod_cont)
      ((continuous_neg.comp (Complex.continuous_ofReal.comp (continuous_cMat_eval hs hFlip hX))).mul hprod_cont)
    rw [sub_eq_add_neg, hneg, ← hadd]
    congr 1; ext v; push_cast; ring
  rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
  apply fejer_approx_error hR hM hδ hδhalf
  · exact continuous_const.sub (continuous_cMat_eval hs hFlip hX)
  · intro v
    have h1 := hFbd X hX
    have h2 := hFbd _ (cMat_isU_mul hs (unflat b v) hX)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · intro v hv_edge hv_icc
    let shift : Fin (b * b) → ℝ := fun i => if v i ≤ δ then v i else v i - 1
    let intShift : Fin (b * b) → ℝ := fun i => if v i ≤ δ then 0 else 1
    have hv_eq : v = shift + intShift := by
      ext i; dsimp [shift, intShift]; split_ifs <;> ring
    have hF_shift : F (CMat s b (unflat b v) * X) = F (CMat s b (unflat b shift) * X) := by
      rw [hv_eq, unflat_add, ← cMat_mul_cMat hs, Matrix.mul_assoc,
        cMat_comm hs (unflat b intShift) hX, ← Matrix.mul_assoc]
      apply hFgam (CMat s b (unflat b shift) * X) (CMat s b (unflat b intShift))
        (cMat_isU_mul hs _ hX) (cMat_isU hs _)
      intro u w
      dsimp [CMat, unflat, intShift]
      split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    rw [hF_shift, abs_sub_comm]
    apply hFlip X (CMat s b (unflat b shift)) hX (cMat_isU hs _) δ hδ.le
    apply cMat_sub_one_le _ hδ.le
    intro p q
    let i := finProdFinEquiv (p, q)
    have hicc := hv_icc i
    have hedge := hv_edge i hicc
    dsimp [unflat, shift]
    split_ifs with hle
    · rw [abs_le]; constructor <;> linarith [hicc.1]
    · have hge : 1 - δ ≤ v i := hedge.resolve_left hle
      push_cast
      rw [abs_le]; constructor <;> linarith [hicc.2]


private theorem vertical_fourier_decomp :
    ∀ s : ℕ, 1 ≤ s →
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ) (F : Mat s b → ℝ),
      3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
      (∀ x, |h x| ≤ 1) → (∀ x ∉ Icc 1 N, h x = 0) →
      H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
      (∀ X, IsU s b X → |F X| ≤ 1) →
      (∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → F (X * γ) = F X) →
      (∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
        |F (E' * X) - F X| ≤ M * d) →
      (∀ a ∈ H, ∃ g : ℕ → Mat s b, ((∀ n, IsU s b (g n)) ∧
        (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
          ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
            ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))) ∧
        η * N ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x)|) →
      let K := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
      let E := 100 * K ^ 3
      ∃ (Fc : Mat s b → ℂ) (ξ : Fin b → Fin b → ℤ) (H' : Finset ℕ),
        (∀ X, IsU s b X → ‖Fc X‖ ≤ 1) ∧
        (∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = z) → Fc (X * γ) = Fc X) ∧
        (∀ X E', IsU s b X → IsU s b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
          ‖Fc (E' * X) - Fc X‖ ≤ exp E * d) ∧
        (∀ p q, |(ξ p q : ℝ)| ≤ exp E) ∧
        (∀ X, IsU s b X → ∀ t, Fc (CMat s b t * X) =
          Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * t p q : ℝ) : ℂ) * Complex.I) * Fc X) ∧
        H' ⊆ H ∧ exp (-E) * N ≤ H'.card ∧
        ∀ a ∈ H', ∃ g : ℕ → Mat s b, ((∀ n, IsU s b (g n)) ∧
          (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
            ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
              ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))) ∧
          exp (-E) * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖ := by
  intro s hs N b M η δ h H F hN hb hM hηpos hηle1 hδpos hδle1 hhbd _ hHsub hHcard
    hFbd hFgam hFlip hcorr K E

  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlogM : 0 ≤ log M := log_nonneg hM
  have hlogη : 0 ≤ log (1 / η) := log_nonneg ((one_le_div hηpos).mpr hηle1)
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg ((one_le_div hδpos).mpr hδle1)
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith
  have hb_le_K : (b : ℝ) ≤ K := by dsimp [K]; linarith
  have hlogM_le_K : log M ≤ K := by dsimp [K]; linarith
  have hlogη_le_K : log (1 / η) ≤ K := by dsimp [K]; linarith
  have hlogδ_le_K : log (1 / δ) ≤ K := by dsimp [K]; linarith
  let δ0 : ℝ := η / (8 * M)
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
  have hδ0_half : δ0 ≤ 1 / 2 := by
    dsimp [δ0]; rw [div_le_iff₀ (by positivity)]; linarith
  let R : ℕ := ⌈2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2)⌉₊ + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have herr_le : M * δ0 + 2 * ((b * b : ℕ) : ℝ) / (4 * (R : ℝ) * δ0 ^ 2) ≤ η / 2 := by
    have h1 : M * δ0 = η / 8 := by dsimp [δ0]; field_simp [show (M : ℝ) ≠ 0 by linarith]
    have hR_ge : 2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) ≤ (R : ℝ) := by
      have hc : 2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) ≤
          (⌈2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [R]; push_cast at hc ⊢; linarith
    have h2 : 2 * ((b * b : ℕ) : ℝ) / (4 * (R : ℝ) * δ0 ^ 2) ≤ η / 4 := by
      have hmul : 2 * ((b * b : ℕ) : ℝ) ≤ (R : ℝ) * (η * δ0 ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hR_ge
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h2R_le : ((2 * R - 1 : ℕ) : ℝ) ≤ exp (25 * K) := by
    have hceil_lt : (⌈2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2)⌉₊ : ℝ) <
        2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hterm : 2 * ((b * b : ℕ) : ℝ) / (η * δ0 ^ 2) =
        128 * (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := by
      dsimp [δ0]; push_cast; field_simp [hηpos.ne']; ring
    have hprod_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb_ge1
      have h2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
      have h3 : (1 : ℝ) ≤ (1 / η) ^ 3 := one_le_pow₀ ((one_le_div hηpos).mpr hηle1)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hbd : ((2 * R - 1 : ℕ) : ℝ) ≤ 260 * (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := by
      have hsub : ((2 * R - 1 : ℕ) : ℝ) = 2 * (R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * R)]; push_cast; ring
      rw [hsub]
      dsimp [R] at *
      push_cast at hceil_lt hterm hprod_ge1 ⊢
      linarith [hceil_lt, hterm, hprod_ge1]
    have h260 : (260 : ℝ) ≤ exp 9 := by
      have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h9 : (2 : ℝ) ^ 9 ≤ (exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he 9
      rw [← exp_nat_mul] at h9; norm_num at h9; linarith
    have hb2 : (b : ℝ) ^ 2 ≤ exp (2 * K) := by
      have hb_e : (b : ℝ) ≤ exp K := hb_le_K.trans (by linarith [add_one_le_exp K])
      calc (b : ℝ) ^ 2 ≤ (exp K) ^ 2 := pow_le_pow_left₀ (by positivity) hb_e 2
        _ = exp (2 * K) := by rw [← exp_nat_mul]; ring_nf
    have hM2 : M ^ 2 ≤ exp (2 * K) := by
      have hM_e : M ≤ exp K := by rw [← exp_log (by linarith : 0 < M)]; exact exp_le_exp.mpr hlogM_le_K
      calc M ^ 2 ≤ (exp K) ^ 2 := pow_le_pow_left₀ (by positivity) hM_e 2
        _ = exp (2 * K) := by rw [← exp_nat_mul]; ring_nf
    have hη3 : (1 / η) ^ 3 ≤ exp (3 * K) := by
      have hη_e : 1 / η ≤ exp K := by
        rw [← exp_log (div_pos zero_lt_one hηpos)]; exact exp_le_exp.mpr hlogη_le_K
      calc (1 / η) ^ 3 ≤ (exp K) ^ 3 := pow_le_pow_left₀ (by positivity) hη_e 3
        _ = exp (3 * K) := by rw [← exp_nat_mul]; ring_nf
    calc ((2 * R - 1 : ℕ) : ℝ)
        ≤ 260 * (b : ℝ) ^ 2 * M ^ 2 * (1 / η) ^ 3 := hbd
      _ ≤ exp 9 * exp (2 * K) * exp (2 * K) * exp (3 * K) := by
          have m1 := mul_le_mul h260 hb2 (by positivity) (exp_pos _).le
          have m2 := mul_le_mul m1 hM2 (by positivity) (by positivity)
          exact mul_le_mul m2 hη3 (by positivity) (by positivity)
      _ = exp (9 + 2 * K + 2 * K + 3 * K) := by simp only [← exp_add]
      _ ≤ exp (25 * K) := by apply exp_le_exp.mpr; linarith
  let cardF : ℝ := (Fintype.card (FreqIdx b R) : ℝ)
  have hcardF_pos : 0 < cardF := by
    have : 0 < Fintype.card (FreqIdx b R) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact Nat.pow_pos (by omega)
    dsimp [cardF]
    exact_mod_cast this
  have hcardF_le : cardF ≤ exp (25 * K ^ 3) := by
    have hcard_eq : cardF = ((2 * R - 1 : ℕ) : ℝ) ^ (b * b) := by
      dsimp [cardF]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    rw [hcard_eq]
    calc ((2 * R - 1 : ℕ) : ℝ) ^ (b * b)
        ≤ (exp (25 * K)) ^ (b * b) := pow_le_pow_left₀ (by positivity) h2R_le _
      _ = exp (((b * b : ℕ) : ℝ) * (25 * K)) := by rw [← exp_nat_mul]
      _ ≤ exp (25 * K ^ 3) := by
          apply exp_le_exp.mpr
          have hbk : ((b * b : ℕ) : ℝ) ≤ K ^ 2 := by
            have : (b : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hb_le_K 2
            push_cast; nlinarith
          nlinarith
  have hpick : ∀ a ∈ H, ∃ ξ : FreqIdx b R, ∃ g : ℕ → Mat s b,
      ((∀ n, IsU s b (g n)) ∧
       (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
         ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))) ∧
      (η / (2 * cardF)) * (N : ℝ) ≤
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
    intro a ha
    obtain ⟨g, ⟨hg, hpoly⟩, hFcorr⟩ := hcorr a ha
    let S_orig : ℂ := ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * (F (g x) : ℂ)
    let S_approx : ℂ := ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
      (∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) (g x))
    have hS_orig_norm : η * (N : ℝ) ≤ ‖S_orig‖ := by
      have hcast : S_orig = ((∑ x ∈ Icc 1 N, h x * h (x + a) * F (g x) : ℝ) : ℂ) := by
        dsimp [S_orig]; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      exact hFcorr
    have hdiff_norm : ‖S_orig - S_approx‖ ≤ (η / 2) * (N : ℝ) := by
      dsimp [S_orig, S_approx]
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ x ∈ Icc 1 N, (((h x * h (x + a) : ℝ) : ℂ) * (F (g x) : ℂ) -
              ((h x * h (x + a) : ℝ) : ℂ) *
                (∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
                  vCoeff F (fun i => freqVal R (ξ i)) (g x)))‖
          ≤ ∑ x ∈ Icc 1 N, ‖((h x * h (x + a) : ℝ) : ℂ) * (F (g x) : ℂ) -
              ((h x * h (x + a) : ℝ) : ℂ) *
                (∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
                  vCoeff F (fun i => freqVal R (ξ i)) (g x))‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ Icc 1 N, η / 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hhh : |h x| * |h (x + a)| ≤ 1 := by
              calc |h x| * |h (x + a)| ≤ 1 * 1 :=
                    mul_le_mul (hhbd x) (hhbd (x + a)) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have herr := (fejer_approx_F hs hR_ge1 (by linarith) hδ0_pos hδ0_half
              hFbd hFgam hFlip (hg x)).trans herr_le
            calc |h x| * |h (x + a)| * _ ≤ 1 * (η / 2) :=
                  mul_le_mul hhh herr (norm_nonneg _) zero_le_one
              _ = η / 2 := one_mul _
        _ = (η / 2) * (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : N + 1 - 1 = N := by omega
            rw [this]; ring
    have hS_approx_ge : (η / 2) * (N : ℝ) ≤ ‖S_approx‖ := by
      have htri := norm_sub_norm_le S_orig S_approx
      linarith
    have hswap : S_approx = ∑ ξ : FreqIdx b R, ((freqWeight ξ : ℝ) : ℂ) *
        (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
          vCoeff F (fun i => freqVal R (ξ i)) (g x)) := by
      dsimp [S_approx]
      trans ∑ x ∈ Icc 1 N, ∑ ξ : FreqIdx b R,
          ((freqWeight ξ : ℝ) : ℂ) *
            (((h x * h (x + a) : ℝ) : ℂ) * vCoeff F (fun i => freqVal R (ξ i)) (g x))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => by rw [Finset.mul_sum]
    have hsum_ξ : (η / 2) * (N : ℝ) ≤
        ∑ ξ : FreqIdx b R,
          ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
            vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
      calc (η / 2) * (N : ℝ) ≤ ‖S_approx‖ := hS_approx_ge
        _ ≤ ∑ ξ : FreqIdx b R, ‖((freqWeight ξ : ℝ) : ℂ) *
              (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
                vCoeff F (fun i => freqVal R (ξ i)) (g x))‖ := by
            rw [hswap]; exact norm_sum_le _ _
        _ ≤ ∑ ξ : FreqIdx b R,
              ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
                vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hw := freqWeight_bounds hR_ge1 ξ
            rw [abs_of_nonneg hw.1]
            calc freqWeight ξ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw.2 (norm_nonneg _)
              _ = _ := one_mul _
    have hex_ξ : ∃ ξ : FreqIdx b R,
        (η / (2 * cardF)) * (N : ℝ) ≤
          ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
            vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ := by
      by_contra hall
      push Not at hall
      have hne : (Finset.univ : Finset (FreqIdx b R)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact ⟨fun _ => ⟨0, by omega⟩⟩
      have hlt : ∑ ξ : FreqIdx b R,
            ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
              vCoeff F (fun i => freqVal R (ξ i)) (g x)‖ <
          ∑ _ξ : FreqIdx b R, ((η / (2 * cardF)) * (N : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne (fun ξ _ => hall ξ)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      have heq : cardF * ((η / (2 * cardF)) * (N : ℝ)) = (η / 2) * (N : ℝ) := by
        field_simp [hcardF_pos.ne']
      linarith
    obtain ⟨ξ, hξ⟩ := hex_ξ
    exact ⟨ξ, g, ⟨hg, hpoly⟩, hξ⟩
  choose ξOf gOf hgOf hcorrOf using hpick
  let fiber (ξ : FreqIdx b R) : Finset ℕ :=
    H.filter (fun a => ∃ ha : a ∈ H, ξOf a ha = ξ)
  have hsum_fib : ∑ ξ : FreqIdx b R, ((fiber ξ).card : ℝ) = (H.card : ℝ) := by
    have hnat : ∑ ξ : FreqIdx b R, (fiber ξ).card = H.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
        constructor
        · rintro ⟨_, ha, _, _⟩; exact ha
        · intro ha; exact ⟨ξOf a ha, ha, ha, rfl⟩
      · intro ξ1 _ ξ2 _ hne
        change Disjoint (fiber ξ1) (fiber ξ2)
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨_, h1⟩ := (Finset.mem_filter.mp ha1).2
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp ha2).2
        exact hne (h1.symm.trans h2)
    exact_mod_cast hnat
  have hex_fib : ∃ ξ0 : FreqIdx b R, (δ / cardF) * (N : ℝ) ≤ ((fiber ξ0).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (FreqIdx b R)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨fun _ => ⟨0, by omega⟩⟩
    have hlt : ∑ ξ : FreqIdx b R, ((fiber ξ).card : ℝ) <
        ∑ _ξ : FreqIdx b R, ((δ / cardF) * (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne (fun ξ _ => hall ξ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_fib] at hlt
    have heq : cardF * ((δ / cardF) * (N : ℝ)) = δ * (N : ℝ) := by
      field_simp [hcardF_pos.ne']
    linarith
  obtain ⟨ξ0, hξ0⟩ := hex_fib
  have hK3_ge1 : 1 ≤ K ^ 3 := one_le_pow₀ hK_ge1
  have hK_le_K3 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := pow_le_pow_right₀ hK_ge1 (by omega)
  have hM_le_expE : M ≤ exp E := by
    rw [← exp_log (by linarith : 0 < M)]
    apply exp_le_exp.mpr
    dsimp [E]; linarith
  have hξ_bd : ∀ p q, |(unflatZ b (fun i => freqVal R (ξ0 i)) p q : ℝ)| ≤ exp E := by
    intro p q
    let j := ξ0 (finProdFinEquiv (p, q))
    have hlt := j.isLt
    have habs : |(freqVal R j : ℝ)| ≤ ((2 * R - 1 : ℕ) : ℝ) := by
      dsimp [freqVal]
      have h1 : (j.val : ℝ) ≤ ((2 * R - 1 : ℕ) : ℝ) := by exact_mod_cast (show j.val ≤ 2 * R - 1 by omega)
      have h2 : (R : ℝ) - 1 ≤ ((2 * R - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * R)]; push_cast; linarith
      have h3 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ (R : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR_ge1]
      push_cast
      rw [abs_le]; constructor <;> linarith
    calc |(unflatZ b (fun i => freqVal R (ξ0 i)) p q : ℝ)|
        = |(freqVal R j : ℝ)| := rfl
      _ ≤ ((2 * R - 1 : ℕ) : ℝ) := habs
      _ ≤ exp (25 * K) := h2R_le
      _ ≤ exp E := by apply exp_le_exp.mpr; dsimp [E]; linarith
  have hη'_le : exp (-E) ≤ η / (2 * cardF) := by
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hη_inv : 1 / η ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hηpos)]; exact exp_le_exp.mpr hlogη_le_K
    have hinv_le : (2 * cardF) / η ≤ exp E := by
      have hrw : (2 * cardF) / η = 2 * cardF * (1 / η) := by field_simp [hηpos.ne']
      rw [hrw]
      calc 2 * cardF * (1 / η)
          ≤ exp 1 * exp (25 * K ^ 3) * exp K := by
            have m1 := mul_le_mul h2e hcardF_le hcardF_pos.le (exp_pos _).le
            exact mul_le_mul m1 hη_inv (by positivity) (by positivity)
        _ = exp (1 + 25 * K ^ 3 + K) := by rw [← exp_add, ← exp_add]
        _ ≤ exp E := by apply exp_le_exp.mpr; dsimp [E]; linarith
    rw [exp_neg]
    have h1 : (exp E)⁻¹ ≤ ((2 * cardF) / η)⁻¹ := inv_anti₀ (by positivity) hinv_le
    rwa [inv_div] at h1
  have hδ'_le : exp (-E) ≤ δ / cardF := by
    have hδ_inv : 1 / δ ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hδpos)]; exact exp_le_exp.mpr hlogδ_le_K
    have hinv_le : cardF / δ ≤ exp E := by
      rw [div_eq_mul_one_div]
      calc cardF * (1 / δ)
          ≤ exp (25 * K ^ 3) * exp K := mul_le_mul hcardF_le hδ_inv (by positivity) (exp_pos _).le
        _ = exp (25 * K ^ 3 + K) := by rw [← exp_add]
        _ ≤ exp E := by apply exp_le_exp.mpr; dsimp [E]; linarith
    rw [exp_neg]
    have h1 : (exp E)⁻¹ ≤ (cardF / δ)⁻¹ := inv_anti₀ (by positivity) hinv_le
    rwa [inv_div] at h1
  refine ⟨vCoeff F (fun i => freqVal R (ξ0 i)), unflatZ b (fun i => freqVal R (ξ0 i)), fiber ξ0,
    ?_, ?_, ?_, hξ_bd, ?_, Finset.filter_subset _ _, ?_, ?_⟩
  · intro X hX
    exact vCoeff_norm_le_one hs hFbd _ hX
  · intro X γ hX hγ hγz
    exact vCoeff_mul_gamma hs hFgam _ hX hγ hγz
  · intro X E' hX hE' d hd hEbd
    exact (vCoeff_lip hs hFlip _ hX hE' hd hEbd).trans (mul_le_mul_of_nonneg_right hM_le_expE hd)
  · intro X hX t
    exact vCoeff_central hs hFgam hFlip _ hX t
  · exact (mul_le_mul_of_nonneg_right hδ'_le hNpos.le).trans hξ0
  · intro a ha
    obtain ⟨haH', hξ_eq⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨gOf a haH', hgOf a haH', ?_⟩
    have hcorr_a := hcorrOf a haH'
    rw [hξ_eq] at hcorr_a
    exact (mul_le_mul_of_nonneg_right hη'_le hNpos.le).trans hcorr_a
private def IsInt {s b : ℕ} (A : Mat s b) : Prop :=
  ∀ u v, ∃ z : ℤ, A u v = (z : ℝ)

private theorem isU_one (s b : ℕ) : IsU s b 1 := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
    simp [hne]
  · intro i p q
    simp [Matrix.one_apply]

private theorem isInt_one (s b : ℕ) : IsInt (1 : Mat s b) := by
  intro u v
  by_cases h : u = v
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Matrix.one_apply, h]⟩

private theorem isInt_add {s b : ℕ} {A B : Mat s b} (hA : IsInt A) (hB : IsInt B) :
    IsInt (A + B) := by
  intro u v
  obtain ⟨za, hza⟩ := hA u v
  obtain ⟨zb, hzb⟩ := hB u v
  exact ⟨za + zb, by simp [Matrix.add_apply, hza, hzb]⟩

private theorem isInt_sub {s b : ℕ} {A B : Mat s b} (hA : IsInt A) (hB : IsInt B) :
    IsInt (A - B) := by
  intro u v
  obtain ⟨za, hza⟩ := hA u v
  obtain ⟨zb, hzb⟩ := hB u v
  exact ⟨za - zb, by simp [Matrix.sub_apply, hza, hzb]⟩

private theorem isInt_neg {s b : ℕ} {A : Mat s b} (hA : IsInt A) : IsInt (-A) := by
  intro u v
  obtain ⟨z, hz⟩ := hA u v
  exact ⟨-z, by simp [hz]⟩

private theorem isInt_mul {s b : ℕ} {A B : Mat s b} (hA : IsInt A) (hB : IsInt B) :
    IsInt (A * B) := by
  intro u v
  rw [Matrix.mul_apply]
  choose za hza using fun k => hA u k
  choose zb hzb using fun k => hB k v
  refine ⟨∑ k, za k * zb k, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hza k, hzb k]

private theorem isInt_pow {s b : ℕ} {A : Mat s b} (hA : IsInt A) (m : ℕ) : IsInt (A ^ m) := by
  induction m with
  | zero => simpa using isInt_one s b
  | succ m ih => rw [pow_succ]; exact isInt_mul ih hA

private theorem isU_mul {s b : ℕ} {A B : Mat s b} (hA : IsU s b A) (hB : IsU s b B) :
    IsU s b (A * B) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro t _
    by_cases hki : k < i
    · rw [hA.1 i k p t hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hB.1 k j t q hjk, mul_zero]
  · intro i p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · calc ∑ t : Fin b, A (i, p) (i, t) * B (i, t) (i, q)
          = ∑ t : Fin b, (if p = t then (1 : ℝ) else 0) * (if t = q then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun t _ => by rw [hA.2 i p t, hB.2 i t q]
        _ = ∑ t : Fin b, (if t = p then (if t = q then (1 : ℝ) else 0) else 0) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases htp : t = p
              · subst htp; simp
              · have hpt : p ≠ t := Ne.symm htp
                simp [htp, hpt]
        _ = if p = q then 1 else 0 := by simp
    · intro k _ hki
      apply Finset.sum_eq_zero
      intro t _
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.1 i k p t hlt, zero_mul]
      · rw [hB.1 k i t q hgt, mul_zero]
    · intro hi; exact (hi (mem_univ i)).elim

private theorem strictly_upper_pow_zero {s b : ℕ} {N : Mat s b}
    (hN : ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val → N (i, p) (j, q) = 0) :
    ∀ m : ℕ, ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val < i.val + m → (N ^ m) (i, p) (j, q) = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j p q hlt
    have hne : (i, p) ≠ (j, q) := by
      intro h
      have h1 : i.val = j.val := congrArg (fun x => x.1.val) h
      omega
    simp [hne]
  | succ m ih =>
    intro i j p q hlt
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro t _
    by_cases hk : k.val < i.val + m
    · rw [ih i k p t hk, zero_mul]
    · have hjk : j.val ≤ k.val := by omega
      rw [hN k j t q hjk, mul_zero]

private theorem sub_one_strictly_upper {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val → (A - 1) (i, p) (j, q) = 0 := by
  intro i j p q hle
  rw [Matrix.sub_apply]
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hlt (congrArg (fun x => x.1.val) h).symm
    rw [hA.1 i j p q hlt, Matrix.one_apply_ne hne, sub_zero]
  · have hij : i = j := Fin.ext heq.symm
    subst hij
    rw [hA.2 i p q]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.one_apply, hpq]

private theorem sub_one_pow_succ_eq_zero {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    (A - 1) ^ (s + 1) = 0 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  exact strictly_upper_pow_zero (sub_one_strictly_upper hA) (s + 1) i j p q (by omega)

private def unitriInv {s b : ℕ} (A : Mat s b) : Mat s b :=
  ∑ m ∈ range (s + 1), (-(A - 1)) ^ m

private theorem unitriInv_mul_cancel {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    A * unitriInv A = 1 := by
  set N : Mat s b := -(A - 1)
  have hAeq : A = 1 - N := by dsimp [N]; abel
  have htele : ∀ n : ℕ, (1 - N) * (∑ m ∈ range n, N ^ m) = 1 - N ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hNpow : N ^ (s + 1) = 0 := by
    dsimp [N]
    rw [neg_pow, sub_one_pow_succ_eq_zero hA, mul_zero]
  dsimp only [unitriInv]
  change A * (∑ m ∈ range (s + 1), N ^ m) = 1
  rw [hAeq, htele (s + 1), hNpow, sub_zero]

private theorem mul_unitriInv_cancel {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    unitriInv A * A = 1 := by
  set N : Mat s b := -(A - 1)
  have hAeq : A = 1 - N := by dsimp [N]; abel
  have htele : ∀ n : ℕ, (∑ m ∈ range n, N ^ m) * (1 - N) = 1 - N ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  have hNpow : N ^ (s + 1) = 0 := by
    dsimp [N]
    rw [neg_pow, sub_one_pow_succ_eq_zero hA, mul_zero]
  dsimp only [unitriInv]
  change (∑ m ∈ range (s + 1), N ^ m) * A = 1
  rw [hAeq, htele (s + 1), hNpow, sub_zero]

private theorem isU_unitriInv {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    IsU s b (unitriInv A) := by
  have hN : ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val → (-(A - 1)) (i, p) (j, q) = 0 := by
    intro i j p q hle
    simp [sub_one_strictly_upper hA i j p q hle]
  have hpow : ∀ m : ℕ, 1 ≤ m → ∀ i j : Fin (s + 1), ∀ p q : Fin b, j.val ≤ i.val →
      ((-(A - 1)) ^ m) (i, p) (j, q) = 0 := by
    intro m hm i j p q hle
    exact strictly_upper_pow_zero hN m i j p q (by omega)
  have hsplit : unitriInv A = 1 + ∑ m ∈ range s, (-(A - 1)) ^ (m + 1) := by
    dsimp [unitriInv]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    rw [Matrix.add_apply, Matrix.sum_apply, (isU_one s b).1 i j p q hji, zero_add]
    exact Finset.sum_eq_zero fun m _ => hpow (m + 1) (by omega) i j p q (le_of_lt hji)
  · intro i p q
    rw [Matrix.add_apply, Matrix.sum_apply, (isU_one s b).2 i p q]
    have hzero : (∑ m ∈ range s, ((-(A - 1)) ^ (m + 1)) (i, p) (i, q)) = 0 :=
      Finset.sum_eq_zero fun m _ => hpow (m + 1) (by omega) i i p q le_rfl
    rw [hzero, add_zero]

private theorem isInt_unitriInv {s b : ℕ} {A : Mat s b} (hA : IsInt A) :
    IsInt (unitriInv A) := by
  dsimp [unitriInv]
  have hN : IsInt (-(A - 1)) := isInt_neg (isInt_sub hA (isInt_one s b))
  intro u v
  rw [Matrix.sum_apply]
  choose z hz using fun m => isInt_pow hN m u v
  refine ⟨∑ m ∈ range (s + 1), z m, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun m _ => hz m

private theorem unitriInv_one (s b : ℕ) : unitriInv (1 : Mat s b) = 1 := by
  have h := unitriInv_mul_cancel (isU_one s b)
  simpa using h

private theorem unitriInv_unitriInv {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    unitriInv (unitriInv A) = A := by
  calc unitriInv (unitriInv A)
      = unitriInv (unitriInv A) * (unitriInv A * A) := by rw [mul_unitriInv_cancel hA, mul_one]
    _ = (unitriInv (unitriInv A) * unitriInv A) * A := (Matrix.mul_assoc ..).symm
    _ = 1 * A := by rw [mul_unitriInv_cancel (isU_unitriInv hA)]
    _ = A := one_mul A

private theorem unitriInv_mul {s b : ℕ} {A B : Mat s b} (hA : IsU s b A) (hB : IsU s b B) :
    unitriInv (A * B) = unitriInv B * unitriInv A := by
  calc unitriInv (A * B)
      = unitriInv (A * B) * ((A * B) * (unitriInv B * unitriInv A)) := by
          have h1 : (A * B) * (unitriInv B * unitriInv A) = 1 := by
            calc (A * B) * (unitriInv B * unitriInv A)
                = A * (B * unitriInv B) * unitriInv A := by simp [Matrix.mul_assoc]
              _ = A * 1 * unitriInv A := by rw [unitriInv_mul_cancel hB]
              _ = 1 := by rw [mul_one, unitriInv_mul_cancel hA]
          rw [h1, mul_one]
    _ = (unitriInv (A * B) * (A * B)) * (unitriInv B * unitriInv A) := (Matrix.mul_assoc ..).symm
    _ = 1 * (unitriInv B * unitriInv A) := by rw [mul_unitriInv_cancel (isU_mul hA hB)]
    _ = unitriInv B * unitriInv A := one_mul _

private noncomputable def matNorm {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) : ℝ :=
  let u0 : (Fin (s + 1) × Fin b) × (Fin (s + 1) × Fin b) :=
    ((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩))
  Finset.univ.sup' ⟨u0, mem_univ u0⟩ (fun p => |A p.1 p.2|)

private theorem abs_le_matNorm {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b)
    (u v : Fin (s + 1) × Fin b) : |A u v| ≤ matNorm hb A :=
  Finset.le_sup' (f := fun p : (Fin (s + 1) × Fin b) × (Fin (s + 1) × Fin b) => |A p.1 p.2|)
    (mem_univ (u, v))

private theorem matNorm_nonneg {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) : 0 ≤ matNorm hb A :=
  (abs_nonneg _).trans (abs_le_matNorm hb A (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩))

private theorem matNorm_le_iff {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) {c : ℝ} :
    matNorm hb A ≤ c ↔ ∀ u v, |A u v| ≤ c := by
  constructor
  · intro h u v; exact (abs_le_matNorm hb A u v).trans h
  · intro h
    dsimp [matNorm]
    exact Finset.sup'_le _ _ fun p _ => h p.1 p.2

private theorem matNorm_zero {s b : ℕ} (hb : 1 ≤ b) : matNorm hb (0 : Mat s b) = 0 :=
  le_antisymm ((matNorm_le_iff hb 0).mpr fun _ _ => by simp) (matNorm_nonneg hb 0)

private theorem matNorm_neg {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) : matNorm hb (-A) = matNorm hb A := by
  apply le_antisymm
  · exact (matNorm_le_iff hb (-A)).mpr fun u v => by simpa using abs_le_matNorm hb A u v
  · exact (matNorm_le_iff hb A).mpr fun u v => by simpa using abs_le_matNorm hb (-A) u v

private theorem matNorm_add_le {s b : ℕ} (hb : 1 ≤ b) (A B : Mat s b) :
    matNorm hb (A + B) ≤ matNorm hb A + matNorm hb B := by
  rw [matNorm_le_iff]
  intro u v
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (abs_le_matNorm hb A u v) (abs_le_matNorm hb B u v))

private theorem matNorm_sum_le {s b : ℕ} (hb : 1 ≤ b) {ι : Type*} (S : Finset ι) (f : ι → Mat s b) :
    matNorm hb (∑ i ∈ S, f i) ≤ ∑ i ∈ S, matNorm hb (f i) := by
  rw [matNorm_le_iff]
  intro u v
  rw [Matrix.sum_apply]
  calc |∑ i ∈ S, f i u v|
      ≤ ∑ i ∈ S, |f i u v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, matNorm hb (f i) := Finset.sum_le_sum fun i _ => abs_le_matNorm hb (f i) u v

private theorem matNorm_mul_le {s b : ℕ} (hb : 1 ≤ b) (A B : Mat s b) :
    matNorm hb (A * B) ≤ (((s + 1) * b : ℕ) : ℝ) * matNorm hb A * matNorm hb B := by
  rw [matNorm_le_iff]
  intro u v
  rw [Matrix.mul_apply]
  have hcard : (Fintype.card (Fin (s + 1) × Fin b) : ℝ) = (((s + 1) * b : ℕ) : ℝ) := by
    simp [Fintype.card_prod]
  calc |∑ k : Fin (s + 1) × Fin b, A u k * B k v|
      ≤ ∑ k : Fin (s + 1) × Fin b, |A u k * B k v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1) × Fin b, matNorm hb A * matNorm hb B := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_le_matNorm hb A u k) (abs_le_matNorm hb B k v)
          (abs_nonneg _) (matNorm_nonneg hb A)
    _ = (Fintype.card (Fin (s + 1) × Fin b) : ℝ) * (matNorm hb A * matNorm hb B) := by simp
    _ = (((s + 1) * b : ℕ) : ℝ) * matNorm hb A * matNorm hb B := by rw [hcard]; ring

private theorem matNorm_pow_le {s b : ℕ} (hb : 1 ≤ b) (A : Mat s b) (m : ℕ) (hm : 1 ≤ m) :
    matNorm hb (A ^ m) ≤ ((((s + 1) * b : ℕ) : ℝ) ^ (m - 1)) * (matNorm hb A) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hih := ih (by omega)
      rw [pow_succ]
      have hmul := matNorm_mul_le hb (A ^ k) A
      have hstep : (((s + 1) * b : ℕ) : ℝ) * matNorm hb (A ^ k) * matNorm hb A ≤
          (((s + 1) * b : ℕ) : ℝ) * (((((s + 1) * b : ℕ) : ℝ) ^ (k - 1)) * (matNorm hb A) ^ k) * matNorm hb A := by
        have hn : (0 : ℝ) ≤ (((s + 1) * b : ℕ) : ℝ) := by positivity
        have hA : 0 ≤ matNorm hb A := matNorm_nonneg hb A
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih hn) hA
      have hpow_eq : (((s + 1) * b : ℕ) : ℝ) * (((((s + 1) * b : ℕ) : ℝ) ^ (k - 1)) * (matNorm hb A) ^ k) * matNorm hb A =
          ((((s + 1) * b : ℕ) : ℝ) ^ k) * (matNorm hb A) ^ (k + 1) := by
        have hk1 : k - 1 + 1 = k := by omega
        calc (((s + 1) * b : ℕ) : ℝ) * (((((s + 1) * b : ℕ) : ℝ) ^ (k - 1)) * (matNorm hb A) ^ k) * matNorm hb A
            = ((((s + 1) * b : ℕ) : ℝ) ^ (k - 1) * (((s + 1) * b : ℕ) : ℝ)) * ((matNorm hb A) ^ k * matNorm hb A) := by ring
          _ = ((((s + 1) * b : ℕ) : ℝ) ^ (k - 1 + 1)) * (matNorm hb A) ^ (k + 1) := by rw [pow_succ, pow_succ]
          _ = ((((s + 1) * b : ℕ) : ℝ) ^ k) * (matNorm hb A) ^ (k + 1) := by rw [hk1]
      exact hmul.trans (hstep.trans_eq hpow_eq)

private theorem matNorm_inv_sub_one_le {s b : ℕ} (hb : 1 ≤ b) {E : Mat s b}
    (hE : IsU s b E) (hsmall : (((s + 1) * b : ℕ) : ℝ) * matNorm hb (E - 1) ≤ 1 / 2) :
    matNorm hb (unitriInv E - 1) ≤ 2 * matNorm hb (E - 1) := by
  set N : Mat s b := -(E - 1)
  have hNnorm : matNorm hb N = matNorm hb (E - 1) := matNorm_neg hb (E - 1)
  have hsplit : unitriInv E - 1 = ∑ m ∈ range s, N ^ (m + 1) := by
    dsimp [unitriInv, N]
    rw [Finset.sum_range_succ']
    simp
  rw [hsplit]
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  set δ : ℝ := matNorm hb (E - 1)
  have hδ0 : 0 ≤ δ := matNorm_nonneg hb (E - 1)
  have hnδ : n * δ ≤ 1 / 2 := hsmall
  have hnδ0 : 0 ≤ n * δ := by positivity
  calc matNorm hb (∑ m ∈ range s, N ^ (m + 1))
      ≤ ∑ m ∈ range s, matNorm hb (N ^ (m + 1)) := matNorm_sum_le hb _ _
    _ ≤ ∑ m ∈ range s, (n ^ m * δ ^ (m + 1)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h := matNorm_pow_le hb N (m + 1) (by omega)
        simpa [n, δ, hNnorm] using h
    _ = δ * ∑ m ∈ range s, (n * δ) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, pow_succ]; ring
    _ ≤ δ * ∑ m ∈ range s, (1 / 2 : ℝ) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ hδ0
        exact Finset.sum_le_sum fun m _ => pow_le_pow_left₀ hnδ0 hnδ m
    _ ≤ δ * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hδ0
        have hgeom : (∑ m ∈ range s, (1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) - 1) = (1 / 2 : ℝ) ^ s - 1 :=
          geom_sum_mul (1 / 2 : ℝ) s
        have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
        linarith
    _ = 2 * δ := by ring

private theorem exists_reduce_mod_gamma {s b : ℕ} {X : Mat s b} (hX : IsU s b X) :
    ∃ γ : Mat s b, IsU s b γ ∧ IsInt γ ∧
      ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
        0 ≤ (X * γ) (i, p) (j, q) ∧ (X * γ) (i, p) (j, q) < 1 := by
  have hind : ∀ d : ℕ, ∃ γ : Mat s b, IsU s b γ ∧ IsInt γ ∧
      ∀ i j : Fin (s + 1), i < j → j.val - i.val ≤ d → ∀ p q : Fin b,
        0 ≤ (X * γ) (i, p) (j, q) ∧ (X * γ) (i, p) (j, q) < 1 := by
    intro d
    induction d with
    | zero =>
      refine ⟨1, isU_one s b, isInt_one s b, ?_⟩
      intro i j hij hle
      have : i.val < j.val := hij
      omega
    | succ d ih =>
      obtain ⟨γ0, hγ0U, hγ0I, hγ0red⟩ := ih
      let Y : Mat s b := X * γ0
      have hYU : IsU s b Y := isU_mul hX hγ0U
      let D : Mat s b := fun u v =>
        if v.1.val = u.1.val + (d + 1) then -((⌊Y u v⌋ : ℤ) : ℝ) else 0
      let γ1 : Mat s b := 1 + D
      have hγ1U : IsU s b γ1 := by
        refine ⟨?_, ?_⟩
        · intro i j p q hji
          have hne : j.val ≠ i.val + (d + 1) := by have : j.val < i.val := hji; omega
          dsimp only [γ1]
          rw [Matrix.add_apply, (isU_one s b).1 i j p q hji, zero_add]
          dsimp only [D]
          rw [if_neg hne]
        · intro i p q
          have hne : i.val ≠ i.val + (d + 1) := by omega
          dsimp only [γ1]
          rw [Matrix.add_apply, (isU_one s b).2 i p q]
          dsimp only [D]
          rw [if_neg hne, add_zero]
      have hγ1I : IsInt γ1 := by
        apply isInt_add (isInt_one s b)
        intro u v
        dsimp [D]
        split_ifs
        · exact ⟨-⌊Y u v⌋, by simp⟩
        · exact ⟨0, by simp⟩
      refine ⟨γ0 * γ1, isU_mul hγ0U hγ1U, isInt_mul hγ0I hγ1I, ?_⟩
      intro i j hij hle p q
      rw [← Matrix.mul_assoc]
      change 0 ≤ (Y * γ1) (i, p) (j, q) ∧ (Y * γ1) (i, p) (j, q) < 1
      have hmul_eq : (Y * γ1) (i, p) (j, q) =
          Y (i, p) (j, q) + ∑ k : Fin (s + 1), ∑ t : Fin b, Y (i, p) (k, t) * D (k, t) (j, q) := by
        dsimp [γ1]
        rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [hmul_eq]
      by_cases hlt : j.val - i.val ≤ d
      · have hsum0 : (∑ k : Fin (s + 1), ∑ t : Fin b, Y (i, p) (k, t) * D (k, t) (j, q)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          apply Finset.sum_eq_zero
          intro t _
          by_cases hk : j.val = k.val + (d + 1)
          · have hki : k < i := by change k.val < i.val; omega
            rw [hYU.1 i k p t hki, zero_mul]
          · simp [D, hk]
        rw [hsum0, add_zero]
        exact hγ0red i j hij hlt p q
      · have heq : j.val = i.val + (d + 1) := by have : i.val < j.val := hij; omega
        have hsum : (∑ k : Fin (s + 1), ∑ t : Fin b, Y (i, p) (k, t) * D (k, t) (j, q)) =
            -((⌊Y (i, p) (j, q)⌋ : ℤ) : ℝ) := by
          rw [Finset.sum_eq_single i]
          · calc ∑ t : Fin b, Y (i, p) (i, t) * D (i, t) (j, q)
                = ∑ t : Fin b, (if t = p then D (i, t) (j, q) else 0) := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    rw [hYU.2 i p t]
                    by_cases htp : t = p
                    · subst htp; simp
                    · have hpt : p ≠ t := Ne.symm htp
                      simp [htp, hpt]
              _ = D (i, p) (j, q) := by simp
              _ = -((⌊Y (i, p) (j, q)⌋ : ℤ) : ℝ) := by simp [D, heq]
          · intro k _ hki
            apply Finset.sum_eq_zero
            intro t _
            have hne : j.val ≠ k.val + (d + 1) := by
              intro hk
              exact hki (Fin.ext (by omega))
            simp [D, hne]
          · intro hi; exact (hi (mem_univ i)).elim
        rw [hsum]
        constructor
        · linarith [Int.floor_le (Y (i, p) (j, q))]
        · linarith [Int.lt_floor_add_one (Y (i, p) (j, q))]
  obtain ⟨γ, hγU, hγI, hγred⟩ := hind s
  refine ⟨γ, hγU, hγI, fun i j hij p q => hγred i j hij (by omega) p q⟩

private theorem matNorm_reduced_le_one {s b : ℕ} (hb : 1 ≤ b) {X : Mat s b}
    (hX : IsU s b X) (hred : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b, 0 ≤ X (i, p) (j, q) ∧ X (i, p) (j, q) < 1) :
    matNorm hb X ≤ 1 := by
  rw [matNorm_le_iff]
  intro ⟨i, p⟩ ⟨j, q⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have ⟨h1, h2⟩ := hred i j hlt p q
    rw [abs_of_nonneg h1]; exact h2.le
  · rw [hX.2 i p q]; split_ifs <;> norm_num
  · rw [hX.1 i j p q hgt]; norm_num

private theorem matNorm_inv_reduced_le {s b : ℕ} (hs : 1 ≤ s) (hb : 1 ≤ b) {X : Mat s b}
    (hX : IsU s b X) (hred : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b, 0 ≤ X (i, p) (j, q) ∧ X (i, p) (j, q) < 1) :
    matNorm hb (unitriInv X) ≤ (((s + 1) * b : ℕ) : ℝ) ^ s := by
  set N : Mat s b := -(X - 1)
  have hN1 : matNorm hb N ≤ 1 := by
    rw [matNorm_neg, matNorm_le_iff]
    intro ⟨i, p⟩ ⟨j, q⟩
    rcases lt_or_ge i j with hlt | hge
    · have hne : (i, p) ≠ (j, q) := fun h => ne_of_lt hlt (congrArg Prod.fst h)
      have ⟨h1, h2⟩ := hred i j hlt p q
      rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, abs_of_nonneg h1]
      exact h2.le
    · rw [sub_one_strictly_upper hX i j p q hge]; norm_num
  have hsplit : unitriInv X = 1 + ∑ m ∈ range s, N ^ (m + 1) := by
    dsimp [unitriInv, N]
    rw [Finset.sum_range_succ']
    simp [add_comm]
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  have hn_ge : (s + 1 : ℝ) ≤ n := by
    have h1 : s + 1 ≤ (s + 1) * b := Nat.le_mul_of_pos_right (s + 1) hb
    have h2 : ((s + 1 : ℕ) : ℝ) ≤ n := by dsimp [n]; exact_mod_cast h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have h1norm : matNorm hb (1 : Mat s b) ≤ 1 := by
    rw [matNorm_le_iff]
    intro u v
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  rw [hsplit]
  calc matNorm hb (1 + ∑ m ∈ range s, N ^ (m + 1))
      ≤ matNorm hb (1 : Mat s b) + matNorm hb (∑ m ∈ range s, N ^ (m + 1)) := matNorm_add_le hb _ _
    _ ≤ 1 + ∑ m ∈ range s, matNorm hb (N ^ (m + 1)) := add_le_add h1norm (matNorm_sum_le hb _ _)
    _ ≤ 1 + ∑ m ∈ range s, n ^ m := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun m _ => ?_
        have h := matNorm_pow_le hb N (m + 1) (by omega)
        have hNpow : (matNorm hb N) ^ (m + 1) ≤ 1 := pow_le_one₀ (matNorm_nonneg hb N) hN1
        calc matNorm hb (N ^ (m + 1))
            ≤ n ^ m * (matNorm hb N) ^ (m + 1) := by simpa [n] using h
          _ ≤ n ^ m * 1 := mul_le_mul_of_nonneg_left hNpow (by positivity)
          _ = n ^ m := mul_one _
    _ ≤ 1 + ∑ _m ∈ range s, n ^ (s - 1) := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' : m < s := mem_range.mp hm
        exact pow_le_pow_right₀ hn1 (by omega)
    _ = 1 + (s : ℝ) * n ^ (s - 1) := by simp
    _ ≤ n ^ (s - 1) + (s : ℝ) * n ^ (s - 1) := by
        have h1le : (1 : ℝ) ≤ n ^ (s - 1) := one_le_pow₀ hn1
        linarith
    _ = ((s : ℝ) + 1) * n ^ (s - 1) := by ring
    _ ≤ n * n ^ (s - 1) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
    _ = n ^ s := by
        rw [← pow_succ']
        congr 1; omega

private noncomputable def stepCost {s b : ℕ} (hb : 1 ≤ b) (E : Mat s b) : ℝ :=
  max (matNorm hb (E - 1)) (matNorm hb (unitriInv E - 1))

private theorem stepCost_nonneg {s b : ℕ} (hb : 1 ≤ b) (E : Mat s b) : 0 ≤ stepCost hb E :=
  (matNorm_nonneg hb _).trans (le_max_left _ _)

private theorem stepCost_inv {s b : ℕ} (hb : 1 ≤ b) {E : Mat s b} (hE : IsU s b E) :
    stepCost hb (unitriInv E) = stepCost hb E := by
  dsimp [stepCost]
  rw [unitriInv_unitriInv hE, max_comm]

private def chainProd {s b : ℕ} (L : List (Mat s b)) : Mat s b :=
  L.foldr (· * ·) 1

private noncomputable def chainLen {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b)) : ℝ :=
  (L.map (stepCost hb)).sum

private theorem chainLen_nonneg {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b)) :
    0 ≤ chainLen hb L := by
  induction L with
  | nil => simp [chainLen]
  | cons E rest ih =>
    simp only [chainLen, List.map_cons, List.sum_cons]
    exact add_nonneg (stepCost_nonneg hb E) ih

private theorem chainProd_append {s b : ℕ} (L1 L2 : List (Mat s b)) :
    chainProd (L1 ++ L2) = chainProd L1 * chainProd L2 := by
  induction L1 with
  | nil => simp [chainProd]
  | cons E rest ih =>
    change E * chainProd (rest ++ L2) = (E * chainProd rest) * chainProd L2
    rw [ih, Matrix.mul_assoc]

private theorem chainLen_append {s b : ℕ} (hb : 1 ≤ b) (L1 L2 : List (Mat s b)) :
    chainLen hb (L1 ++ L2) = chainLen hb L1 + chainLen hb L2 := by
  simp [chainLen, List.map_append, List.sum_append]

private theorem chainProd_isU {s b : ℕ} (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) :
    IsU s b (chainProd L) := by
  induction L with
  | nil => exact isU_one s b
  | cons E rest ih =>
    simp only [chainProd, List.foldr_cons]
    exact isU_mul (hL E (by simp)) (ih fun F hF => hL F (by simp [hF]))

private def chainInv {s b : ℕ} (L : List (Mat s b)) : List (Mat s b) :=
  (L.map unitriInv).reverse

private theorem chainInv_isU {s b : ℕ} (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) :
    ∀ E ∈ chainInv L, IsU s b E := by
  intro E hE
  rw [chainInv, List.mem_reverse, List.mem_map] at hE
  obtain ⟨F, hF, rfl⟩ := hE
  exact isU_unitriInv (hL F hF)

private theorem chainInv_prod {s b : ℕ} (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) :
    chainProd (chainInv L) = unitriInv (chainProd L) := by
  induction L with
  | nil => simp [chainInv, chainProd, unitriInv_one]
  | cons E rest ih =>
    have hE : IsU s b E := hL E (by simp)
    have hrest : ∀ F ∈ rest, IsU s b F := fun F hF => hL F (by simp [hF])
    have hinv_cons : chainInv (E :: rest) = chainInv rest ++ [unitriInv E] := by
      simp [chainInv]
    rw [hinv_cons, chainProd_append, ih hrest]
    simp only [chainProd, List.foldr_cons, List.foldr_nil, mul_one]
    exact (unitriInv_mul hE (chainProd_isU rest hrest)).symm

private theorem chainInv_len {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b))
    (hL : ∀ E ∈ L, IsU s b E) :
    chainLen hb (chainInv L) = chainLen hb L := by
  induction L with
  | nil => simp [chainInv, chainLen]
  | cons E rest ih =>
    have hE : IsU s b E := hL E (by simp)
    have hrest : ∀ F ∈ rest, IsU s b F := fun F hF => hL F (by simp [hF])
    have hinv_cons : chainInv (E :: rest) = chainInv rest ++ [unitriInv E] := by
      simp [chainInv]
    rw [hinv_cons, chainLen_append, ih hrest]
    simp only [chainLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      stepCost_inv hb hE]
    ring

private theorem chainProd_sub_one_bound {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b)) :
    (((s + 1) * b : ℕ) : ℝ) * matNorm hb (chainProd L - 1) ≤
      Real.exp ((((s + 1) * b : ℕ) : ℝ) * chainLen hb L) - 1 := by
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  have hn0 : 0 ≤ n := by positivity
  induction L with
  | nil => simp [chainProd, chainLen, matNorm_zero]
  | cons E rest ih =>
    set A : Mat s b := E - 1
    set B : Mat s b := chainProd rest - 1
    have hident : chainProd (E :: rest) - 1 = B + A + A * B := by
      simp only [chainProd, List.foldr_cons, A, B]
      rw [sub_mul, mul_sub, one_mul, mul_one]
      abel
    have hnorm : matNorm hb (chainProd (E :: rest) - 1) ≤
        matNorm hb B + matNorm hb A + n * matNorm hb A * matNorm hb B := by
      rw [hident]
      calc matNorm hb (B + A + A * B)
          ≤ matNorm hb (B + A) + matNorm hb (A * B) := matNorm_add_le hb _ _
        _ ≤ (matNorm hb B + matNorm hb A) + n * matNorm hb A * matNorm hb B :=
            add_le_add (matNorm_add_le hb B A) (matNorm_mul_le hb A B)
    have hA_le : matNorm hb A ≤ stepCost hb E := le_max_left _ _
    have h1 : 1 + n * matNorm hb (chainProd (E :: rest) - 1) ≤
        (1 + n * stepCost hb E) * (1 + n * matNorm hb B) := by
      have hmul : n * matNorm hb (chainProd (E :: rest) - 1) ≤
          n * matNorm hb B + n * matNorm hb A + (n * matNorm hb A) * (n * matNorm hb B) := by
        have := mul_le_mul_of_nonneg_left hnorm hn0
        linarith
      have hA2 : n * matNorm hb A ≤ n * stepCost hb E := mul_le_mul_of_nonneg_left hA_le hn0
      have hB0 : 0 ≤ n * matNorm hb B := mul_nonneg hn0 (matNorm_nonneg hb B)
      nlinarith
    have h2 : 1 + n * stepCost hb E ≤ Real.exp (n * stepCost hb E) := by
      linarith [Real.add_one_le_exp (n * stepCost hb E)]
    have h3 : 1 + n * matNorm hb B ≤ Real.exp (n * chainLen hb rest) := by linarith
    have h4 : (1 + n * stepCost hb E) * (1 + n * matNorm hb B) ≤
        Real.exp (n * stepCost hb E) * Real.exp (n * chainLen hb rest) :=
      mul_le_mul h2 h3 (add_nonneg zero_le_one (mul_nonneg hn0 (matNorm_nonneg hb B))) (Real.exp_pos _).le
    have h5 : Real.exp (n * stepCost hb E) * Real.exp (n * chainLen hb rest) =
        Real.exp (n * chainLen hb (E :: rest)) := by
      rw [← Real.exp_add]
      congr 1
      simp only [chainLen, List.map_cons, List.sum_cons]
      ring
    linarith

private theorem chainProd_sub_one_le_two_mul {s b : ℕ} (hb : 1 ≤ b) (L : List (Mat s b))
    (hsmall : (((s + 1) * b : ℕ) : ℝ) * chainLen hb L ≤ 1) :
    matNorm hb (chainProd L - 1) ≤ 2 * chainLen hb L := by
  set n : ℝ := (((s + 1) * b : ℕ) : ℝ)
  have hn_pos : 0 < n := by
    have : 0 < (s + 1) * b := Nat.mul_pos (by omega) hb
    dsimp [n]; exact_mod_cast this
  have hL0 : 0 ≤ chainLen hb L := chainLen_nonneg hb L
  have h1 := chainProd_sub_one_bound hb L
  have hexp : Real.exp (n * chainLen hb L) - 1 ≤ 2 * (n * chainLen hb L) := by
    have hconv : Real.exp (n * chainLen hb L) ≤
        (1 - n * chainLen hb L) * Real.exp 0 + (n * chainLen hb L) * Real.exp 1 := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (show 0 ≤ 1 - n * chainLen hb L by linarith)
        (mul_nonneg hn_pos.le hL0) (by ring)
      simpa using h
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    rw [Real.exp_zero, mul_one] at hconv
    nlinarith [mul_nonneg hn_pos.le hL0]
  have h2 : n * matNorm hb (chainProd L - 1) ≤ n * (2 * chainLen hb L) := by linarith
  exact le_of_mul_le_mul_left h2 hn_pos

private noncomputable def dR {s b : ℕ} (hb : 1 ≤ b) (X Y : Mat s b) : ℝ :=
  sInf { c : ℝ | ∃ L : List (Mat s b), (∀ E ∈ L, IsU s b E) ∧
    chainProd L * Y = X ∧ chainLen hb L = c }

private theorem dR_set_nonempty {s b : ℕ} (hb : 1 ≤ b) {X Y : Mat s b}
    (hX : IsU s b X) (hY : IsU s b Y) :
    { c : ℝ | ∃ L : List (Mat s b), (∀ E ∈ L, IsU s b E) ∧
      chainProd L * Y = X ∧ chainLen hb L = c }.Nonempty := by
  refine ⟨stepCost hb (X * unitriInv Y), [X * unitriInv Y], ?_, ?_, ?_⟩
  · intro E hE
    simp only [List.mem_singleton] at hE
    rw [hE]
    exact isU_mul hX (isU_unitriInv hY)
  · simp only [chainProd, List.foldr_cons, List.foldr_nil, mul_one]
    rw [Matrix.mul_assoc, mul_unitriInv_cancel hY, mul_one]
  · simp [chainLen]

private theorem dR_set_bddBelow {s b : ℕ} (hb : 1 ≤ b) (X Y : Mat s b) :
    BddBelow { c : ℝ | ∃ L : List (Mat s b), (∀ E ∈ L, IsU s b E) ∧
      chainProd L * Y = X ∧ chainLen hb L = c } := by
  refine ⟨0, ?_⟩
  rintro c ⟨L, _, _, rfl⟩
  exact chainLen_nonneg hb L

private theorem dR_nonneg {s b : ℕ} (hb : 1 ≤ b) (X Y : Mat s b) : 0 ≤ dR hb X Y :=
  Real.sInf_nonneg fun c ⟨L, _, _, hEq⟩ => hEq ▸ chainLen_nonneg hb L

private theorem dR_le_of_chain {s b : ℕ} (hb : 1 ≤ b) {X Y : Mat s b}
    (L : List (Mat s b)) (hL : ∀ E ∈ L, IsU s b E) (hprod : chainProd L * Y = X) :
    dR hb X Y ≤ chainLen hb L :=
  csInf_le (dR_set_bddBelow hb X Y) ⟨L, hL, hprod, rfl⟩

private theorem dR_self {s b : ℕ} (hb : 1 ≤ b) (X : Mat s b) : dR hb X X = 0 := by
  apply le_antisymm _ (dR_nonneg hb X X)
  have h := dR_le_of_chain hb (X := X) (Y := X) [] (fun _ h => by simp at h) (by simp [chainProd])
  simpa [chainLen] using h

private theorem dR_right_inv {s b : ℕ} (hb : 1 ≤ b) {X Y Z : Mat s b} (hZ : IsU s b Z) :
    dR hb (X * Z) (Y * Z) = dR hb X Y := by
  dsimp [dR]
  congr 1
  ext c
  constructor
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨L, hL, ?_, rfl⟩
    have h := congrArg (· * unitriInv Z) hprod
    simp only [Matrix.mul_assoc, unitriInv_mul_cancel hZ, mul_one] at h
    exact h
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨L, hL, ?_, rfl⟩
    rw [← Matrix.mul_assoc, hprod]

private theorem dR_symm {s b : ℕ} (hb : 1 ≤ b) {X Y : Mat s b} :
    dR hb X Y = dR hb Y X := by
  dsimp [dR]
  congr 1
  ext c
  constructor
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨chainInv L, chainInv_isU L hL, ?_, chainInv_len hb L hL⟩
    rw [chainInv_prod L hL, ← hprod, ← Matrix.mul_assoc,
      mul_unitriInv_cancel (chainProd_isU L hL), one_mul]
  · rintro ⟨L, hL, hprod, rfl⟩
    refine ⟨chainInv L, chainInv_isU L hL, ?_, chainInv_len hb L hL⟩
    rw [chainInv_prod L hL, ← hprod, ← Matrix.mul_assoc,
      mul_unitriInv_cancel (chainProd_isU L hL), one_mul]

private theorem dR_triangle {s b : ℕ} (hb : 1 ≤ b) {X Y Z : Mat s b}
    (hX : IsU s b X) (hY : IsU s b Y) (hZ : IsU s b Z) :
    dR hb X Z ≤ dR hb X Y + dR hb Y Z := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (dR_set_nonempty hb hX hY) ?_
  rintro c1 ⟨L1, hL1, hprod1, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (dR_set_nonempty hb hY hZ) ?_
  rintro c2 ⟨L2, hL2, hprod2, rfl⟩
  rw [sub_le_iff_le_add']
  have hcat := dR_le_of_chain hb (X := X) (Y := Z) (L1 ++ L2)
    (fun E hE => by rcases List.mem_append.mp hE with h1 | h2; exact hL1 E h1; exact hL2 E h2)
    (by rw [chainProd_append, Matrix.mul_assoc, hprod2, hprod1])
  rwa [chainLen_append] at hcat

private theorem dR_left_mul_le {s b : ℕ} (hb : 1 ≤ b) {E X : Mat s b} (hE : IsU s b E) :
    dR hb (E * X) X ≤ stepCost hb E := by
  have h := dR_le_of_chain hb (X := E * X) (Y := X) [E]
    (fun F hF => by simp only [List.mem_singleton] at hF; rwa [hF])
    (by simp [chainProd])
  simpa [chainLen] using h


private def drop {s b : ℕ} (A : Mat (s + 1) b) : Mat s (2 * b) :=
  fun u v =>
    if hp : u.2.val < b then
      if hq : v.2.val < b then
        A (⟨u.1.val, by have := u.1.isLt; omega⟩, ⟨u.2.val, hp⟩)
          (⟨v.1.val, by have := v.1.isLt; omega⟩, ⟨v.2.val, hq⟩)
      else 0
    else
      if hq : v.2.val < b then 0
      else
        A (⟨u.1.val + 1, by have := u.1.isLt; omega⟩, ⟨u.2.val - b, by have := u.2.isLt; omega⟩)
          (⟨v.1.val + 1, by have := v.1.isLt; omega⟩, ⟨v.2.val - b, by have := v.2.isLt; omega⟩)

private theorem drop_isU {s b : ℕ} {A : Mat (s + 1) b} (hA : IsU (s + 1) b A) :
    IsU s (2 * b) (drop A) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    dsimp [drop]
    by_cases hp : p.val < b
    · by_cases hq : q.val < b
      · rw [dif_pos hp, dif_pos hq]
        exact hA.1 _ _ _ _ hji
      · rw [dif_pos hp, dif_neg hq]
    · by_cases hq : q.val < b
      · rw [dif_neg hp, dif_pos hq]
      · rw [dif_neg hp, dif_neg hq]
        exact hA.1 _ _ _ _ (by change j.val + 1 < i.val + 1; have : j.val < i.val := hji; omega)
  · intro i p q
    dsimp [drop]
    by_cases hp : p.val < b
    · by_cases hq : q.val < b
      · rw [dif_pos hp, dif_pos hq, hA.2]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (⟨p.val, hp⟩ : Fin b) ≠ ⟨q.val, hq⟩ :=
            fun h => hpq (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hpq, hne]
      · rw [dif_pos hp, dif_neg hq]
        have hpq : p ≠ q := fun h => hq (h ▸ hp)
        simp [hpq]
    · by_cases hq : q.val < b
      · rw [dif_neg hp, dif_pos hq]
        have hpq : p ≠ q := fun h => hp (h ▸ hq)
        simp [hpq]
      · rw [dif_neg hp, dif_neg hq, hA.2]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (⟨p.val - b, by have := p.isLt; omega⟩ : Fin b) ≠
              ⟨q.val - b, by have := q.isLt; omega⟩ := by
            intro h
            have hv : p.val - b = q.val - b := congrArg Fin.val h
            exact hpq (Fin.ext (by omega))
          simp [hpq, hne]

private theorem drop_one (s b : ℕ) : drop (1 : Mat (s + 1) b) = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  dsimp [drop]
  by_cases hp : p.val < b
  · by_cases hq : q.val < b
    · rw [dif_pos hp, dif_pos hq]
      by_cases h : (i, p) = (j, q)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ((⟨i.val, by have := i.isLt; omega⟩ : Fin (s + 2)), (⟨p.val, hp⟩ : Fin b)) ≠
            (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq⟩) := by
          intro he
          rcases Prod.mk.inj he with ⟨hi, hpq⟩
          exact h (Prod.ext (Fin.ext (by simpa using congrArg Fin.val hi))
            (Fin.ext (by simpa using congrArg Fin.val hpq)))
        simp [h, hne]
    · rw [dif_pos hp, dif_neg hq]
      have hne : (i, p) ≠ (j, q) := fun he => hq ((Prod.mk.inj he).2 ▸ hp)
      simp [hne]
  · by_cases hq : q.val < b
    · rw [dif_neg hp, dif_pos hq]
      have hne : (i, p) ≠ (j, q) := fun he => hp ((Prod.mk.inj he).2.symm ▸ hq)
      simp [hne]
    · rw [dif_neg hp, dif_neg hq]
      by_cases h : (i, p) = (j, q)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ((⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (s + 2)),
            (⟨p.val - b, by have := p.isLt; omega⟩ : Fin b)) ≠
            (⟨j.val + 1, by have := j.isLt; omega⟩,
            ⟨q.val - b, by have := q.isLt; omega⟩) := by
          intro he
          rcases Prod.mk.inj he with ⟨hi, hpq⟩
          have hiv : i.val + 1 = j.val + 1 := by simpa using congrArg Fin.val hi
          have hpv : p.val - b = q.val - b := by simpa using congrArg Fin.val hpq
          exact h (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        simp [h, hne]

private theorem drop_mul {s b : ℕ} {A B : Mat (s + 1) b}
    (hA : IsU (s + 1) b A) (hB : IsU (s + 1) b B) :
    drop (A * B) = drop A * drop B := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [drop]
  by_cases hp : p.val < b
  · by_cases hq : q.val < b
    · rw [dif_pos hp, dif_pos hq, Matrix.mul_apply, Fintype.sum_prod_type]
      have hLsub :
          (∑ k : Fin (s + 2), ∑ r : Fin b,
            A (⟨i.val, by have := i.isLt; omega⟩, ⟨p.val, hp⟩) (k, r) *
            B (k, r) (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq⟩)) =
          ∑ k ∈ (univ : Finset (Fin (s + 2))).filter (fun k => k.val < s + 1), ∑ r : Fin b,
            A (⟨i.val, by have := i.isLt; omega⟩, ⟨p.val, hp⟩) (k, r) *
            B (k, r) (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq⟩) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        have hknot : ¬(k.val < s + 1) := by simpa using hk
        apply Finset.sum_eq_zero
        intro r _
        have hlt : (⟨j.val, by have := j.isLt; omega⟩ : Fin (s + 2)) < k := by
          change j.val < k.val; have := j.isLt; omega
        rw [hB.1 k _ r _ hlt, mul_zero]
      rw [hLsub]
      refine Finset.sum_bij (fun k hk => (⟨k.val, (mem_filter.mp hk).2⟩ : Fin (s + 1))) ?_ ?_ ?_ ?_
      · intro k _; exact mem_univ _
      · intro k1 _ k2 _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
      · intro k _
        exact ⟨⟨k.val, by have := k.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, k.isLt⟩, rfl⟩
      · intro k hk
        have hklt : k.val < s + 1 := (mem_filter.mp hk).2
        have hRsub :
            (∑ r : Fin (2 * b),
              (if hp' : p.val < b then
                if hr : r.val < b then A (⟨i.val, by have := i.isLt; omega⟩, ⟨p.val, hp'⟩)
                  (⟨k.val, by omega⟩, ⟨r.val, hr⟩) else 0
              else if hr : r.val < b then 0 else
                A (⟨i.val + 1, by have := i.isLt; omega⟩, ⟨p.val - b, by have := p.isLt; omega⟩)
                  (⟨k.val + 1, by omega⟩, ⟨r.val - b, by have := r.isLt; omega⟩)) *
              (if hr : r.val < b then
                if hq' : q.val < b then B (⟨k.val, by omega⟩, ⟨r.val, hr⟩)
                  (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq'⟩) else 0
              else if hq' : q.val < b then 0 else
                B (⟨k.val + 1, by omega⟩, ⟨r.val - b, by have := r.isLt; omega⟩)
                  (⟨j.val + 1, by have := j.isLt; omega⟩, ⟨q.val - b, by have := q.isLt; omega⟩))) =
            ∑ r ∈ (univ : Finset (Fin (2 * b))).filter (fun r => r.val < b),
              if hr : r.val < b then
                A (⟨i.val, by have := i.isLt; omega⟩, ⟨p.val, hp⟩) (k, ⟨r.val, hr⟩) *
                B (k, ⟨r.val, hr⟩) (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq⟩)
              else 0 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin (2 * b) => r.val < b) univ)]
          · refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r.val < b
            · simp only [dif_pos hp, dif_pos hq, dif_pos hr]
            · simp only [dif_pos hp, dif_neg hr, zero_mul]
          · intro r _ hr
            have hnot : ¬(r.val < b) := by simpa using hr
            simp only [dif_pos hp, dif_neg hnot, zero_mul]
        rw [hRsub]
        symm
        refine Finset.sum_bij (fun r hr => (⟨r.val, (mem_filter.mp hr).2⟩ : Fin b)) ?_ ?_ ?_ ?_
        · intro r _; exact mem_univ _
        · intro r1 _ r2 _ h12; exact Fin.ext (by simpa using congrArg Fin.val h12)
        · intro r _
          exact ⟨⟨r.val, by have := r.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, r.isLt⟩, rfl⟩
        · intro r hr
          have hrlt : r.val < b := (mem_filter.mp hr).2
          simp only [dif_pos hrlt]
    · rw [dif_pos hp, dif_neg hq]
      symm
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : r.val < b
      · simp only [dif_pos hp, dif_pos hr, dif_neg hq, mul_zero]
      · simp only [dif_pos hp, dif_neg hr, zero_mul]
  · by_cases hq : q.val < b
    · rw [dif_neg hp, dif_pos hq]
      symm
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : r.val < b
      · simp only [dif_neg hp, dif_pos hr, zero_mul]
      · simp only [dif_neg hp, dif_neg hr, dif_pos hq, mul_zero]
    · rw [dif_neg hp, dif_neg hq, Matrix.mul_apply, Fintype.sum_prod_type]
      have hLsub :
          (∑ k : Fin (s + 2), ∑ r : Fin b,
            A (⟨i.val + 1, by have := i.isLt; omega⟩, ⟨p.val - b, by have := p.isLt; omega⟩) (k, r) *
            B (k, r) (⟨j.val + 1, by have := j.isLt; omega⟩, ⟨q.val - b, by have := q.isLt; omega⟩)) =
          ∑ k ∈ (univ : Finset (Fin (s + 2))).filter (fun k => 0 < k.val), ∑ r : Fin b,
            A (⟨i.val + 1, by have := i.isLt; omega⟩, ⟨p.val - b, by have := p.isLt; omega⟩) (k, r) *
            B (k, r) (⟨j.val + 1, by have := j.isLt; omega⟩, ⟨q.val - b, by have := q.isLt; omega⟩) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        have hknot : ¬(0 < k.val) := by simpa using hk
        apply Finset.sum_eq_zero
        intro r _
        have hlt : k < (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (s + 2)) := by
          change k.val < i.val + 1; omega
        rw [hA.1 _ k _ r hlt, zero_mul]
      rw [hLsub]
      refine Finset.sum_bij (fun k hk => (⟨k.val - 1, by have := k.isLt; have := (mem_filter.mp hk).2; omega⟩ : Fin (s + 1))) ?_ ?_ ?_ ?_
      · intro k _; exact mem_univ _
      · intro k1 hk1 k2 hk2 h12
        have h1 : 0 < k1.val := (mem_filter.mp hk1).2
        have h2 : 0 < k2.val := (mem_filter.mp hk2).2
        have hv : k1.val - 1 = k2.val - 1 := congrArg Fin.val h12
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.val + 1, by have := k.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
        exact Fin.ext (by simp)
      · intro k hk
        have hkpos : 0 < k.val := (mem_filter.mp hk).2
        have hk_eq : (⟨k.val - 1 + 1, by have := k.isLt; omega⟩ : Fin (s + 2)) = k :=
          Fin.ext (by dsimp; omega)
        have hRsub :
            (∑ r : Fin (2 * b),
              (if hp' : p.val < b then
                if hr : r.val < b then A (⟨i.val, by have := i.isLt; omega⟩, ⟨p.val, hp'⟩)
                  (⟨k.val - 1, by have := k.isLt; omega⟩, ⟨r.val, hr⟩) else 0
              else if hr : r.val < b then 0 else
                A (⟨i.val + 1, by have := i.isLt; omega⟩, ⟨p.val - b, by have := p.isLt; omega⟩)
                  (⟨k.val - 1 + 1, by have := k.isLt; omega⟩, ⟨r.val - b, by have := r.isLt; omega⟩)) *
              (if hr : r.val < b then
                if hq' : q.val < b then B (⟨k.val - 1, by have := k.isLt; omega⟩, ⟨r.val, hr⟩)
                  (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq'⟩) else 0
              else if hq' : q.val < b then 0 else
                B (⟨k.val - 1 + 1, by have := k.isLt; omega⟩, ⟨r.val - b, by have := r.isLt; omega⟩)
                  (⟨j.val + 1, by have := j.isLt; omega⟩, ⟨q.val - b, by have := q.isLt; omega⟩))) =
            ∑ r ∈ (univ : Finset (Fin (2 * b))).filter (fun r => ¬(r.val < b)),
              if hr : ¬(r.val < b) then
                A (⟨i.val + 1, by have := i.isLt; omega⟩, ⟨p.val - b, by have := p.isLt; omega⟩)
                  (k, ⟨r.val - b, by have := r.isLt; omega⟩) *
                B (k, ⟨r.val - b, by have := r.isLt; omega⟩)
                  (⟨j.val + 1, by have := j.isLt; omega⟩, ⟨q.val - b, by have := q.isLt; omega⟩)
              else 0 := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin (2 * b) => ¬(r.val < b)) univ)]
          · refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : r.val < b
            · simp only [dif_neg hp, dif_pos hr, zero_mul]
              rw [dif_neg (not_not.mpr hr)]
            · simp only [dif_neg hp, dif_neg hq, dif_neg hr, dif_pos hr, hk_eq]
          · intro r _ hr
            have hrlt : r.val < b := by simpa using hr
            simp only [dif_neg hp, dif_pos hrlt, zero_mul]
        rw [hRsub]
        symm
        refine Finset.sum_bij (fun r hr => (⟨r.val - b, by have := r.isLt; have := (mem_filter.mp hr).2; omega⟩ : Fin b)) ?_ ?_ ?_ ?_
        · intro r _; exact mem_univ _
        · intro r1 hr1 r2 hr2 h12
          have h1 : ¬(r1.val < b) := (mem_filter.mp hr1).2
          have h2 : ¬(r2.val < b) := (mem_filter.mp hr2).2
          have hv : r1.val - b = r2.val - b := congrArg Fin.val h12
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨r.val + b, by have := r.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
          exact Fin.ext (by simp)
        · intro r hr
          have hrge : ¬(r.val < b) := (mem_filter.mp hr).2
          simp only [dif_pos hrge]

private theorem drop_unitriInv {s b : ℕ} {A : Mat (s + 1) b} (hA : IsU (s + 1) b A) :
    drop (unitriInv A) = unitriInv (drop A) := by
  have h1 : drop A * drop (unitriInv A) = 1 := by
    rw [← drop_mul hA (isU_unitriInv hA), unitriInv_mul_cancel hA, drop_one]
  calc drop (unitriInv A)
      = 1 * drop (unitriInv A) := (one_mul _).symm
    _ = (unitriInv (drop A) * drop A) * drop (unitriInv A) := by
        rw [mul_unitriInv_cancel (drop_isU hA)]
    _ = unitriInv (drop A) * (drop A * drop (unitriInv A)) := Matrix.mul_assoc ..
    _ = unitriInv (drop A) := by rw [h1, mul_one]

private theorem drop_isInt {s b : ℕ} {A : Mat (s + 1) b} (hA : IsInt A) :
    IsInt (drop A) := by
  intro u v
  dsimp [drop]
  split_ifs
  · exact hA _ _
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact hA _ _

private theorem drop_matNorm_le {s b : ℕ} (hb : 1 ≤ b) (A : Mat (s + 1) b) :
    matNorm (show 1 ≤ 2 * b by omega) (drop A) ≤ matNorm hb A := by
  rw [matNorm_le_iff]
  intro u v
  dsimp [drop]
  split_ifs
  · exact abs_le_matNorm hb A _ _
  · simp [matNorm_nonneg hb A]
  · simp [matNorm_nonneg hb A]
  · exact abs_le_matNorm hb A _ _

private theorem drop_cMat {s b : ℕ} (hs : 1 ≤ s) (v : Fin b → Fin b → ℝ) :
    drop (CMat (s + 1) b v) = 1 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  dsimp [drop, CMat]
  by_cases hp : p.val < b
  · by_cases hq : q.val < b
    · rw [dif_pos hp, dif_pos hq]
      have hne_s : ¬(i.val = 0 ∧ j.val = s + 1) := by have := j.isLt; omega
      rw [if_neg hne_s, add_zero]
      by_cases h : (i, p) = (j, q)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ((⟨i.val, by have := i.isLt; omega⟩ : Fin (s + 2)), (⟨p.val, hp⟩ : Fin b)) ≠
            (⟨j.val, by have := j.isLt; omega⟩, ⟨q.val, hq⟩) := by
          intro he; rcases Prod.mk.inj he with ⟨hi, hpq⟩
          exact h (Prod.ext (Fin.ext (by simpa using congrArg Fin.val hi))
            (Fin.ext (by simpa using congrArg Fin.val hpq)))
        simp [h, hne]
    · rw [dif_pos hp, dif_neg hq]
      have hne : (i, p) ≠ (j, q) := fun he => hq ((Prod.mk.inj he).2 ▸ hp)
      simp [hne]
  · by_cases hq : q.val < b
    · rw [dif_neg hp, dif_pos hq]
      have hne : (i, p) ≠ (j, q) := fun he => hp ((Prod.mk.inj he).2.symm ▸ hq)
      simp [hne]
    · rw [dif_neg hp, dif_neg hq, add_zero]
      by_cases h : (i, p) = (j, q)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ((⟨i.val + 1, by have := i.isLt; omega⟩ : Fin (s + 2)),
            (⟨p.val - b, by have := p.isLt; omega⟩ : Fin b)) ≠
            (⟨j.val + 1, by have := j.isLt; omega⟩,
            ⟨q.val - b, by have := q.isLt; omega⟩) := by
          intro he; rcases Prod.mk.inj he with ⟨hi, hpq⟩
          have hiv : i.val + 1 = j.val + 1 := by simpa using congrArg Fin.val hi
          have hpv : p.val - b = q.val - b := by simpa using congrArg Fin.val hpq
          exact h (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        simp [h, hne]

private theorem exists_undrop {s b : ℕ} (hs : 1 ≤ s) {B : Mat s (2 * b)}
    (hBU : IsU s (2 * b) B)
    (hcross : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin (2 * b),
      ((p.val < b ∧ ¬(q.val < b)) ∨ (¬(p.val < b) ∧ q.val < b)) → B (i, p) (j, q) = 0)
    (hoverlap : ∀ i j : Fin s, i < j → ∀ p q : Fin b,
      B (⟨i.val + 1, by omega⟩, ⟨p.val, by have := p.isLt; omega⟩)
        (⟨j.val + 1, by omega⟩, ⟨q.val, by have := q.isLt; omega⟩) =
      B (⟨i.val, by omega⟩, ⟨p.val + b, by have := p.isLt; omega⟩)
        (⟨j.val, by omega⟩, ⟨q.val + b, by have := q.isLt; omega⟩)) :
    ∃ A : Mat (s + 1) b, IsU (s + 1) b A ∧ drop A = B ∧ (IsInt B → IsInt A) := by
  let A : Mat (s + 1) b := fun u v =>
    if hu : u.1.val < s + 1 then
      if hv : v.1.val < s + 1 then
        B (⟨u.1.val, hu⟩, ⟨u.2.val, by have := u.2.isLt; omega⟩)
          (⟨v.1.val, hv⟩, ⟨v.2.val, by have := v.2.isLt; omega⟩)
      else if u.1.val = 0 then 0
      else
        B (⟨u.1.val - 1, by omega⟩, ⟨u.2.val + b, by have := u.2.isLt; omega⟩)
          (⟨s, by omega⟩, ⟨v.2.val + b, by have := v.2.isLt; omega⟩)
    else
      if hv : v.1.val < s + 1 then 0
      else if u.2 = v.2 then 1 else 0
  refine ⟨A, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j p q hji
      dsimp [A]
      by_cases hi : i.val < s + 1
      · have hj : j.val < s + 1 := by have : j.val < i.val := hji; omega
        rw [dif_pos hi, dif_pos hj]
        exact hBU.1 _ _ _ _ hji
      · have hj : j.val < s + 1 := by have : j.val < i.val := hji; have := i.isLt; omega
        rw [dif_neg hi, if_pos hj]
    · intro i p q
      dsimp [A]
      by_cases hi : i.val < s + 1
      · rw [dif_pos hi, dif_pos hi, hBU.2]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : (⟨p.val, by have := p.isLt; omega⟩ : Fin (2 * b)) ≠
              ⟨q.val, by have := q.isLt; omega⟩ :=
            fun h => hpq (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hpq, hne]
      · rw [dif_neg hi, if_neg hi]
  · ext ⟨i, p⟩ ⟨j, q⟩
    dsimp [drop]
    by_cases hp : p.val < b
    · by_cases hq : q.val < b
      · rw [dif_pos hp, dif_pos hq]
        dsimp [A]
        rw [dif_pos i.isLt, dif_pos j.isLt]
      · rw [dif_pos hp, dif_neg hq]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hcross i j hlt p q (Or.inl ⟨hp, hq⟩)).symm
        · rw [hBU.2 i p q]
          have hne : p ≠ q := fun h => hq (h ▸ hp)
          simp [hne]
        · exact (hBU.1 i j p q hgt).symm
    · by_cases hq : q.val < b
      · rw [dif_neg hp, dif_pos hq]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hcross i j hlt p q (Or.inr ⟨hp, hq⟩)).symm
        · rw [hBU.2 i p q]
          have hne : p ≠ q := fun h => hp (h ▸ hq)
          simp [hne]
        · exact (hBU.1 i j p q hgt).symm
      · rw [dif_neg hp, dif_neg hq]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · by_cases hj : j.val + 1 < s + 1
          · have hi : i.val + 1 < s + 1 := by have : i.val < j.val := hlt; omega
            dsimp [A]
            rw [dif_pos hi, dif_pos hj]
            have h := hoverlap ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
              ⟨p.val - b, by have := p.isLt; omega⟩ ⟨q.val - b, by have := q.isLt; omega⟩
            have hp_eq : (⟨p.val - b + b, by have := p.isLt; omega⟩ : Fin (2 * b)) = p :=
              Fin.ext (by dsimp; omega)
            have hq_eq : (⟨q.val - b + b, by have := q.isLt; omega⟩ : Fin (2 * b)) = q :=
              Fin.ext (by dsimp; omega)
            simpa [hp_eq, hq_eq] using h
          · have hj_eq : j.val = s := by have := j.isLt; omega
            have hi : i.val + 1 < s + 1 := by have : i.val < j.val := hlt; omega
            dsimp [A]
            rw [dif_pos hi, dif_neg hj]
            exact congrArg₂ B
              (Prod.ext rfl (Fin.ext (by dsimp; omega)))
              (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        · rw [hBU.2 i p q]
          by_cases hi : i.val + 1 < s + 1
          · dsimp [A]
            rw [dif_pos hi, dif_pos hi, hBU.2]
            by_cases hpq : p = q
            · subst hpq; simp
            · have hne : (⟨p.val - b, by have := p.isLt; omega⟩ : Fin (2 * b)) ≠
                  ⟨q.val - b, by have := q.isLt; omega⟩ := by
                intro h
                have hv : p.val - b = q.val - b := by simpa using congrArg Fin.val h
                exact hpq (Fin.ext (by omega))
              simp [hpq, hne]
          · dsimp [A]
            rw [dif_neg hi, if_neg hi]
            by_cases hpq : p = q
            · subst hpq; simp
            · have hne : (⟨p.val - b, by have := p.isLt; omega⟩ : Fin b) ≠
                  ⟨q.val - b, by have := q.isLt; omega⟩ := by
                intro h
                have hv : p.val - b = q.val - b := by simpa using congrArg Fin.val h
                exact hpq (Fin.ext (by omega))
              simp [hpq, hne]
        · rw [hBU.1 i j p q hgt]
          have hj : j.val + 1 < s + 1 := by have : j.val < i.val := hgt; have := i.isLt; omega
          by_cases hi : i.val + 1 < s + 1
          · dsimp [A]
            rw [dif_pos hi, dif_pos hj]
            exact hBU.1 _ _ _ _ (by change j.val + 1 < i.val + 1; have : j.val < i.val := hgt; omega)
          · dsimp [A]
            rw [dif_neg hi, if_pos hj]
  · intro hBI u v
    dsimp [A]
    split_ifs
    · exact hBI _ _
    · exact ⟨0, by simp⟩
    · exact hBI _ _
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

private theorem F_lip_on_drop {s b : ℕ} {M1 : ℝ}
    (hs : 1 ≤ s) (hb : 1 ≤ b)
    {F : Mat (s + 1) b → ℝ}
    (hFbd : ∀ X, IsU (s + 1) b X → |F X| ≤ 1)
    (hFgam : ∀ X γ, IsU (s + 1) b X → IsU (s + 1) b γ → IsInt γ → F (X * γ) = F X)
    (hFlip : ∀ X E, IsU (s + 1) b X → IsU (s + 1) b E →
      ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ M1 * d)
    (hFcent : ∀ X, IsU (s + 1) b X → ∀ v, F (CMat (s + 1) b v * X) = F X)
    {X Y : Mat (s + 1) b} (hX : IsU (s + 1) b X) (hY : IsU (s + 1) b Y)
    {γ : Mat s (2 * b)} (hγU : IsU s (2 * b) γ) (hγI : IsInt γ)
    (L : List (Mat s (2 * b))) (hL : ∀ E ∈ L, IsU s (2 * b) E)
    (hprod : chainProd L * (drop Y * γ) = drop X) :
    |F X - F Y| ≤ max (2 * M1) (8 * ((((s + 1) * (2 * b) : ℕ) : ℝ) ^ (s + 3))) *
      chainLen (show 1 ≤ 2 * b by omega) L := by
  have hb2 : 1 ≤ 2 * b := by omega
  set L0 : ℝ := max (2 * M1) (8 * ((((s + 1) * (2 * b) : ℕ) : ℝ) ^ (s + 3)))
  set n1 : ℝ := (((s + 2) * b : ℕ) : ℝ)
  set n2 : ℝ := (((s + 1) * (2 * b) : ℕ) : ℝ)
  have hn1_le_n2 : n1 ≤ n2 := by
    have : (s + 2) * b ≤ (s + 1) * (2 * b) := by
      have h1 : s + 2 ≤ 2 * (s + 1) := by omega
      calc (s + 2) * b ≤ (2 * (s + 1)) * b := Nat.mul_le_mul_right b h1
        _ = (s + 1) * (2 * b) := by ring
    dsimp [n1, n2]; exact_mod_cast this
  have hn2_ge1 : (1 : ℝ) ≤ n2 := by
    have : 1 ≤ (s + 1) * (2 * b) := Nat.mul_pos (by omega) hb2
    dsimp [n2]; exact_mod_cast this
  have hFdiff2 : |F X - F Y| ≤ 2 := by
    calc |F X - F Y| ≤ |F X| + |F Y| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hFbd X hX) (hFbd Y hY)
      _ = 2 := by norm_num
  have hL0_ge_poly : 8 * n2 ^ (s + 3) ≤ L0 := le_max_right _ _
  by_cases hbig : 1 ≤ 4 * n2 ^ (s + 3) * chainLen hb2 L
  · calc |F X - F Y| ≤ 2 := hFdiff2
      _ ≤ 8 * n2 ^ (s + 3) * chainLen hb2 L := by linarith
      _ ≤ L0 * chainLen hb2 L := mul_le_mul_of_nonneg_right hL0_ge_poly (chainLen_nonneg hb2 L)
  · push Not at hbig
    have hn2_small : n2 * chainLen hb2 L ≤ 1 := by
      have hpow : n2 ≤ 4 * n2 ^ (s + 3) := by
        have h1 : n2 ^ 1 ≤ n2 ^ (s + 3) := pow_le_pow_right₀ hn2_ge1 (by omega)
        rw [pow_one] at h1
        linarith
      nlinarith [chainLen_nonneg hb2 L]
    obtain ⟨γX, hγXU, hγXI, hXred⟩ := exists_reduce_mod_gamma hX
    obtain ⟨γY, hγYU, hγYI, hYred⟩ := exists_reduce_mod_gamma hY
    let X' : Mat (s + 1) b := X * γX
    let Y' : Mat (s + 1) b := Y * γY
    have hX'U : IsU (s + 1) b X' := isU_mul hX hγXU
    have hY'U : IsU (s + 1) b Y' := isU_mul hY hγYU
    let P : Mat s (2 * b) := chainProd L
    have hPU : IsU s (2 * b) P := chainProd_isU L hL
    let γ' : Mat s (2 * b) := drop (unitriInv γY) * γ * drop γX
    have hγ'U : IsU s (2 * b) γ' :=
      isU_mul (isU_mul (drop_isU (isU_unitriInv hγYU)) hγU) (drop_isU hγXU)
    have hγ'I : IsInt γ' :=
      isInt_mul (isInt_mul (drop_isInt (isInt_unitriInv hγYI)) hγI) (drop_isInt hγXI)
    have hrel : P * (drop Y' * γ') = drop X' := by
      have hY'γ' : drop Y' * γ' = drop Y * γ * drop γX := by
        calc drop Y' * γ'
            = (drop Y * drop γY) * (drop (unitriInv γY) * γ * drop γX) := by
                dsimp [Y', γ']; rw [drop_mul hY hγYU]
          _ = drop Y * ((drop γY * drop (unitriInv γY)) * (γ * drop γX)) := by
                simp only [Matrix.mul_assoc]
          _ = drop Y * (1 * (γ * drop γX)) := by
                rw [← drop_mul hγYU (isU_unitriInv hγYU), unitriInv_mul_cancel hγYU, drop_one]
          _ = drop Y * γ * drop γX := by simp only [one_mul, Matrix.mul_assoc]
      rw [hY'γ', ← Matrix.mul_assoc, hprod, ← drop_mul hX hγXU]
    have hγ'_eq : γ' = drop (unitriInv Y') * unitriInv P * drop X' := by
      have h1 := congrArg (fun M => unitriInv P * M) hrel
      simp only [← Matrix.mul_assoc, mul_unitriInv_cancel hPU, one_mul] at h1
      have h2 := congrArg (fun M => drop (unitriInv Y') * M) h1
      simp only [← Matrix.mul_assoc, ← drop_mul (isU_unitriInv hY'U) hY'U,
        mul_unitriInv_cancel hY'U, drop_one, one_mul] at h2
      rw [← h2]
    have hPinv_norm : matNorm hb2 (unitriInv P - 1) ≤ 2 * chainLen hb2 L := by
      rw [← chainInv_prod L hL]
      have hsmall' : (((s + 1) * (2 * b) : ℕ) : ℝ) * chainLen hb2 (chainInv L) ≤ 1 := by
        rw [chainInv_len hb2 L hL]; exact hn2_small
      have h := chainProd_sub_one_le_two_mul hb2 (chainInv L) hsmall'
      rwa [chainInv_len hb2 L hL] at h
    have hPnorm : matNorm hb2 (P - 1) ≤ 2 * chainLen hb2 L :=
      chainProd_sub_one_le_two_mul hb2 L hn2_small
    have hY'inv_norm : matNorm hb2 (drop (unitriInv Y')) ≤ n2 ^ (s + 1) := by
      have h1 := drop_matNorm_le hb (unitriInv Y')
      have h2 := matNorm_inv_reduced_le (show 1 ≤ s + 1 by omega) hb hY'U hYred
      have h3 : n1 ^ (s + 1) ≤ n2 ^ (s + 1) := pow_le_pow_left₀ (by positivity) hn1_le_n2 (s + 1)
      exact h1.trans (h2.trans h3)
    have hX'_norm : matNorm hb2 (drop X') ≤ 1 :=
      (drop_matNorm_le hb X').trans (matNorm_reduced_le_one hb hX'U hXred)
    set Err : Mat s (2 * b) := drop (unitriInv Y') * (unitriInv P - 1) * drop X'
    have hsplit_γ' : γ' = drop (unitriInv Y' * X') + Err := by
      dsimp [Err]
      rw [hγ'_eq, mul_sub, sub_mul, mul_one, drop_mul (isU_unitriInv hY'U) hX'U]
      abel
    have hErr_bound : matNorm hb2 Err ≤ 2 * n2 ^ (s + 3) * chainLen hb2 L := by
      have hnm2 := matNorm_mul_le hb2 (drop (unitriInv Y') * (unitriInv P - 1)) (drop X')
      have hnm3 := matNorm_mul_le hb2 (drop (unitriInv Y')) (unitriInv P - 1)
      have hstep1 : matNorm hb2 (drop (unitriInv Y') * (unitriInv P - 1)) ≤
          n2 * n2 ^ (s + 1) * (2 * chainLen hb2 L) := by
        calc matNorm hb2 (drop (unitriInv Y') * (unitriInv P - 1))
            ≤ n2 * matNorm hb2 (drop (unitriInv Y')) * matNorm hb2 (unitriInv P - 1) := hnm3
          _ ≤ n2 * n2 ^ (s + 1) * (2 * chainLen hb2 L) := by
              have ha := mul_le_mul_of_nonneg_left hY'inv_norm (by positivity : (0 : ℝ) ≤ n2)
              exact mul_le_mul ha hPinv_norm (matNorm_nonneg hb2 _) (by positivity)
      calc matNorm hb2 Err
          ≤ n2 * matNorm hb2 (drop (unitriInv Y') * (unitriInv P - 1)) * matNorm hb2 (drop X') := hnm2
        _ ≤ n2 * (n2 * n2 ^ (s + 1) * (2 * chainLen hb2 L)) * 1 := by
            have hb' := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ n2)
            exact mul_le_mul hb' hX'_norm (matNorm_nonneg hb2 _)
              (mul_nonneg (by positivity) (mul_nonneg (by positivity)
                (mul_nonneg (by norm_num) (chainLen_nonneg hb2 L))))
        _ = 2 * n2 ^ (s + 3) * chainLen hb2 L := by ring
    have hγ'_cross : ∀ i j : Fin (s + 1), i < j → ∀ p q : Fin (2 * b),
        ((p.val < b ∧ ¬(q.val < b)) ∨ (¬(p.val < b) ∧ q.val < b)) → γ' (i, p) (j, q) = 0 := by
      intro i j _ p q hpq
      have hfirst0 : drop (unitriInv Y' * X') (i, p) (j, q) = 0 := by
        dsimp [drop]
        rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [dif_pos hp, dif_neg hq]
        · rw [dif_neg hp, dif_pos hq]
      have habs_lt1 : |γ' (i, p) (j, q)| < 1 := by
        rw [hsplit_γ', Matrix.add_apply, hfirst0, zero_add]
        have h1 := (abs_le_matNorm hb2 Err (i, p) (j, q)).trans hErr_bound
        linarith [mul_nonneg (show (0 : ℝ) ≤ n2 ^ (s + 3) by positivity) (chainLen_nonneg hb2 L)]
      obtain ⟨z, hz⟩ := hγ'I (i, p) (j, q)
      rw [hz] at habs_lt1 ⊢
      have hz0 : z = 0 := by
        have h2 : |z| < 1 := by exact_mod_cast habs_lt1
        rw [abs_lt] at h2; omega
      simp [hz0]
    have hγ'_overlap : ∀ i j : Fin s, i < j → ∀ p q : Fin b,
        γ' (⟨i.val + 1, by omega⟩, ⟨p.val, by have := p.isLt; omega⟩)
           (⟨j.val + 1, by omega⟩, ⟨q.val, by have := q.isLt; omega⟩) =
        γ' (⟨i.val, by omega⟩, ⟨p.val + b, by have := p.isLt; omega⟩)
           (⟨j.val, by omega⟩, ⟨q.val + b, by have := q.isLt; omega⟩) := by
      intro i j _ p q
      let u1 : Fin (s + 1) × Fin (2 * b) := (⟨i.val + 1, by omega⟩, ⟨p.val, by have := p.isLt; omega⟩)
      let v1 : Fin (s + 1) × Fin (2 * b) := (⟨j.val + 1, by omega⟩, ⟨q.val, by have := q.isLt; omega⟩)
      let u2 : Fin (s + 1) × Fin (2 * b) := (⟨i.val, by omega⟩, ⟨p.val + b, by have := p.isLt; omega⟩)
      let v2 : Fin (s + 1) × Fin (2 * b) := (⟨j.val, by omega⟩, ⟨q.val + b, by have := q.isLt; omega⟩)
      have hbase_eq : drop (unitriInv Y' * X') u1 v1 = drop (unitriInv Y' * X') u2 v2 := by
        dsimp [drop, u1, v1, u2, v2]
        rw [dif_pos p.isLt, if_pos q.isLt, dif_neg (by omega), dif_neg (by omega)]
        exact congrArg₂ (unitriInv Y' * X')
          (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
          (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)))
      have habs_lt1 : |γ' u1 v1 - γ' u2 v2| < 1 := by
        have hdiff : γ' u1 v1 - γ' u2 v2 = Err u1 v1 - Err u2 v2 := by
          rw [hsplit_γ', Matrix.add_apply, Matrix.add_apply, hbase_eq]; ring
        rw [hdiff]
        have h1 : |Err u1 v1 - Err u2 v2| ≤ |Err u1 v1| + |Err u2 v2| := abs_sub _ _
        have h2 := (abs_le_matNorm hb2 Err u1 v1).trans hErr_bound
        have h3 := (abs_le_matNorm hb2 Err u2 v2).trans hErr_bound
        linarith
      obtain ⟨z1, hz1⟩ := hγ'I u1 v1
      obtain ⟨z2, hz2⟩ := hγ'I u2 v2
      have hzeq : z1 = z2 := by
        have h1 : |((z1 - z2 : ℤ) : ℝ)| < 1 := by push_cast; rwa [← hz1, ← hz2]
        have h2 : |z1 - z2| < 1 := by exact_mod_cast h1
        rw [abs_lt] at h2; omega
      change γ' u1 v1 = γ' u2 v2
      rw [hz1, hz2, hzeq]
    obtain ⟨γ0, hγ0U, hγ0eq, hγ0I_fn⟩ := exists_undrop hs hγ'U hγ'_cross hγ'_overlap
    have hγ0I : IsInt γ0 := hγ0I_fn hγ'I
    let E0 : Mat (s + 1) b := X' * unitriInv (Y' * γ0)
    have hE0U : IsU (s + 1) b E0 := isU_mul hX'U (isU_unitriInv (isU_mul hY'U hγ0U))
    have hE0_drop : drop E0 = P := by
      have h1 : P * drop (Y' * γ0) = drop X' := by
        rw [drop_mul hY'U hγ0U, hγ0eq, hrel]
      calc drop E0
          = drop X' * unitriInv (drop (Y' * γ0)) := by
              dsimp [E0]; rw [drop_mul hX'U (isU_unitriInv (isU_mul hY'U hγ0U)),
                drop_unitriInv (isU_mul hY'U hγ0U)]
        _ = (P * drop (Y' * γ0)) * unitriInv (drop (Y' * γ0)) := by rw [h1]
        _ = P * (drop (Y' * γ0) * unitriInv (drop (Y' * γ0))) := Matrix.mul_assoc ..
        _ = P := by rw [unitriInv_mul_cancel (drop_isU (isU_mul hY'U hγ0U)), mul_one]
    let v : Fin b → Fin b → ℝ := fun p q => -E0 (⟨0, by omega⟩, p) (⟨s + 1, by omega⟩, q)
    let E1 : Mat (s + 1) b := CMat (s + 1) b v * E0
    have hE1U : IsU (s + 1) b E1 := isU_mul (cMat_isU (by omega) v) hE0U
    have hE1_bd : ∀ u w, |(E1 - 1) u w| ≤ 2 * chainLen hb2 L := by
      intro ⟨i, p⟩ ⟨j, q⟩
      have hE1_eq : E1 (i, p) (j, q) =
          E0 (i, p) (j, q) + (if i.val = 0 ∧ j.val = s + 1 then v p q else 0) := by
        dsimp [E1]; rw [cMat_mul_eq_add (by omega) v hE0U]
      by_cases htop : i.val = 0 ∧ j.val = s + 1
      · have hne : (i, p) ≠ (j, q) := by
          intro h; have hij : i.val = j.val := congrArg (fun x => x.1.val) h; omega
        rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, hE1_eq, if_pos htop]
        have hzero : E0 (i, p) (j, q) + v p q = 0 := by
          dsimp [v]
          have h1 : E0 (i, p) (j, q) = E0 (0, p) (⟨s + 1, by omega⟩, q) :=
            congrArg₂ E0 (Prod.ext (Fin.ext htop.1) rfl) (Prod.ext (Fin.ext htop.2) rfl)
          linarith
        rw [hzero, abs_zero]
        exact mul_nonneg (by norm_num) (chainLen_nonneg hb2 L)
      · have hE1_e0 : E1 (i, p) (j, q) = E0 (i, p) (j, q) := by
          rw [hE1_eq, if_neg htop, add_zero]
        by_cases hj : j.val < s + 1
        · by_cases hi : i.val < s + 1
          · have hpe : (E1 - 1) (i, p) (j, q) =
                (P - 1) (⟨i.val, hi⟩, ⟨p.val, by have := p.isLt; omega⟩)
                        (⟨j.val, hj⟩, ⟨q.val, by have := q.isLt; omega⟩) := by
              rw [← hE0_drop, Matrix.sub_apply, Matrix.sub_apply, hE1_e0]
              dsimp [drop]
              rw [dif_pos p.isLt, if_pos q.isLt]
              by_cases h1 : (i, p) = (j, q)
              · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp
              · have h2 : ((⟨i.val, hi⟩ : Fin (s + 1)), (⟨p.val, by have := p.isLt; omega⟩ : Fin (2 * b))) ≠
                    (⟨j.val, hj⟩, ⟨q.val, by have := q.isLt; omega⟩) := by
                  intro he; rcases Prod.mk.inj he with ⟨hA, hB⟩
                  exact h1 (Prod.ext (Fin.ext (by simpa using congrArg Fin.val hA))
                    (Fin.ext (by simpa using congrArg Fin.val hB)))
                simp [h1, h2]
            rw [hpe]
            exact (abs_le_matNorm hb2 (P - 1) _ _).trans hPnorm
          · have hlt : j < i := by change j.val < i.val; omega
            have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hlt (congrArg Prod.fst h)
            rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero, hE1U.1 i j p q hlt, abs_zero]
            exact mul_nonneg (by norm_num) (chainLen_nonneg hb2 L)
        · have hi_pos : 0 < i.val := by
            have := j.isLt; omega
          have hpe : (E1 - 1) (i, p) (j, q) =
              (P - 1) (⟨i.val - 1, by have := i.isLt; omega⟩, ⟨p.val + b, by have := p.isLt; omega⟩)
                      (⟨j.val - 1, by have := j.isLt; omega⟩, ⟨q.val + b, by have := q.isLt; omega⟩) := by
            rw [← hE0_drop, Matrix.sub_apply, Matrix.sub_apply, hE1_e0]
            dsimp [drop]
            rw [dif_neg (by omega), dif_neg (by omega)]
            have hi_eq : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (s + 2)) = i := Fin.ext (by dsimp; omega)
            have hj_eq : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin (s + 2)) = j := Fin.ext (by dsimp; omega)
            have hp_eq : (⟨p.val + b - b, by have := p.isLt; omega⟩ : Fin b) = p := Fin.ext (by dsimp; omega)
            have hq_eq : (⟨q.val + b - b, by have := q.isLt; omega⟩ : Fin b) = q := Fin.ext (by dsimp; omega)
            rw [hi_eq, hj_eq, hp_eq, hq_eq]
            by_cases h1 : (i, p) = (j, q)
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; simp
            · have h2 : ((⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (s + 1)),
                  (⟨p.val + b, by have := p.isLt; omega⟩ : Fin (2 * b))) ≠
                  (⟨j.val - 1, by have := j.isLt; omega⟩,
                  ⟨q.val + b, by have := q.isLt; omega⟩) := by
                intro he; rcases Prod.mk.inj he with ⟨hA, hB⟩
                have hAv : i.val - 1 = j.val - 1 := by simpa using congrArg Fin.val hA
                have hBv : p.val + b = q.val + b := by simpa using congrArg Fin.val hB
                have hi_eq' : i = j := Fin.ext (by omega)
                have hp_eq' : p = q := Fin.ext (by omega)
                exact h1 (Prod.ext hi_eq' hp_eq')
              simp [h1, h2]
          rw [hpe]
          exact (abs_le_matNorm hb2 (P - 1) _ _).trans hPnorm
    have hE1_act : E1 * (Y' * γ0) = CMat (s + 1) b v * X' := by
      dsimp [E1, E0]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_unitriInv_cancel (isU_mul hY'U hγ0U), mul_one]
    calc |F X - F Y|
        = |F X' - F (Y' * γ0)| := by
            dsimp [X', Y']
            rw [hFgam X γX hX hγXU hγXI, hFgam (Y * γY) γ0 hY'U hγ0U hγ0I, hFgam Y γY hY hγYU hγYI]
      _ = |F (E1 * (Y' * γ0)) - F (Y' * γ0)| := by
            rw [hE1_act, hFcent X' hX'U v]
      _ ≤ M1 * (2 * chainLen hb2 L) :=
          hFlip (Y' * γ0) E1 (isU_mul hY'U hγ0U) hE1U (2 * chainLen hb2 L)
            (mul_nonneg (by norm_num) (chainLen_nonneg hb2 L)) hE1_bd
      _ = (2 * M1) * chainLen hb2 L := by ring
      _ ≤ L0 * chainLen hb2 L :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (chainLen_nonneg hb2 L)

private theorem step_drop_extend {s b : ℕ} {M1 : ℝ}
    (hs : 1 ≤ s) (hb : 1 ≤ b) (hM1 : 1 ≤ M1)
    {F1 : Mat (s + 1) b → ℝ}
    (hF1bd : ∀ X, IsU (s + 1) b X → |F1 X| ≤ 1)
    (hF1gam : ∀ X γ, IsU (s + 1) b X → IsU (s + 1) b γ → IsInt γ → F1 (X * γ) = F1 X)
    (hF1lip : ∀ X E, IsU (s + 1) b X → IsU (s + 1) b E →
      ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F1 (E * X) - F1 X| ≤ M1 * d)
    (hF1cent : ∀ X, IsU (s + 1) b X → ∀ v, F1 (CMat (s + 1) b v * X) = F1 X) :
    let M2 : ℝ := max (4 * M1) (16 * ((((s + 1) * (2 * b) : ℕ) : ℝ) ^ (s + 3)))
    ∃ F2 : Mat s (2 * b) → ℝ,
      (∀ X, IsU s (2 * b) X → |F2 X| ≤ 1) ∧
      (∀ X γ, IsU s (2 * b) X → IsU s (2 * b) γ → IsInt γ → F2 (X * γ) = F2 X) ∧
      (∀ X E, IsU s (2 * b) X → IsU s (2 * b) E →
        ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F2 (E * X) - F2 X| ≤ M2 * d) ∧
      ∀ X, IsU (s + 1) b X → F2 (drop X) = F1 X := by
  intro M2
  have hb2 : 1 ≤ 2 * b := by omega
  set L0 : ℝ := max (2 * M1) (8 * ((((s + 1) * (2 * b) : ℕ) : ℝ) ^ (s + 3)))
  have hL0_pos : 0 < L0 := lt_of_lt_of_le (by linarith : (0 : ℝ) < 2 * M1) (le_max_left _ _)
  have h2L0_le_M2 : 2 * L0 ≤ M2 := by
    dsimp [L0, M2]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply max_le
    · exact (by linarith : 2 * (2 * M1) ≤ 4 * M1).trans (le_max_left _ _)
    · exact (show 2 * (8 * ((((s + 1) * (2 * b) : ℕ) : ℝ) ^ (s + 3))) ≤
        16 * ((((s + 1) * (2 * b) : ℕ) : ℝ) ^ (s + 3)) by linarith).trans (le_max_right _ _)
  let Sset (Z : Mat s (2 * b)) : Set ℝ :=
    { v : ℝ | ∃ (Y : Mat (s + 1) b) (γ : Mat s (2 * b)), IsU (s + 1) b Y ∧ IsU s (2 * b) γ ∧ IsInt γ ∧
      v = F1 Y + L0 * dR hb2 Z (drop Y * γ) }
  have hSset_ne : ∀ Z : Mat s (2 * b), (Sset Z).Nonempty := fun Z =>
    ⟨F1 1 + L0 * dR hb2 Z (drop 1 * 1), 1, 1, isU_one (s + 1) b, isU_one s (2 * b), isInt_one s (2 * b), rfl⟩
  have hSset_bdd : ∀ Z : Mat s (2 * b), BddBelow (Sset Z) := by
    intro Z
    refine ⟨-1, ?_⟩
    rintro v ⟨Y, γ, hYU, _, _, rfl⟩
    have h1 : -1 ≤ F1 Y := (abs_le.mp (hF1bd Y hYU)).1
    have h2 : 0 ≤ L0 * dR hb2 Z (drop Y * γ) := mul_nonneg hL0_pos.le (dR_nonneg hb2 _ _)
    linarith
  let Fraw (Z : Mat s (2 * b)) : ℝ := sInf (Sset Z)
  let F2 (Z : Mat s (2 * b)) : ℝ := max (-1) (min 1 (Fraw Z))
  refine ⟨F2, ?_, ?_, ?_, ?_⟩
  · intro X _
    dsimp [F2]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro X γ hXU hγU hγI
    dsimp [F2, Fraw]
    congr 3
    ext v
    constructor
    · rintro ⟨Y, γ1, hYU, hγ1U, hγ1I, rfl⟩
      refine ⟨Y, γ1 * unitriInv γ, hYU, isU_mul hγ1U (isU_unitriInv hγU),
        isInt_mul hγ1I (isInt_unitriInv hγI), ?_⟩
      congr 2
      have h := dR_right_inv hb2 (X := X * γ) (Y := drop Y * γ1) (Z := unitriInv γ) (isU_unitriInv hγU)
      rw [Matrix.mul_assoc, unitriInv_mul_cancel hγU, mul_one, Matrix.mul_assoc] at h
      exact h.symm
    · rintro ⟨Y, γ1, hYU, hγ1U, hγ1I, rfl⟩
      refine ⟨Y, γ1 * γ, hYU, isU_mul hγ1U hγU, isInt_mul hγ1I hγI, ?_⟩
      congr 2
      have h := dR_right_inv hb2 (X := X) (Y := drop Y * γ1) (Z := γ) hγU
      rw [Matrix.mul_assoc] at h
      exact h.symm
  · intro X E hXU hEU δ hδ hEbd
    set n2 : ℝ := (((s + 1) * (2 * b) : ℕ) : ℝ)
    by_cases hsmall : n2 * δ ≤ 1 / 2
    · have hEnorm : matNorm hb2 (E - 1) ≤ δ := (matNorm_le_iff hb2 (E - 1)).mpr hEbd
      have hEinv : matNorm hb2 (unitriInv E - 1) ≤ 2 * δ := by
        have h1 : n2 * matNorm hb2 (E - 1) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left hEnorm (by positivity : (0 : ℝ) ≤ n2)).trans hsmall
        exact (matNorm_inv_sub_one_le hb2 hEU h1).trans (by linarith)
      have hstep : stepCost hb2 E ≤ 2 * δ := max_le (by linarith) hEinv
      have hraw_le : ∀ A B : Mat s (2 * b), IsU s (2 * b) A → IsU s (2 * b) B →
          Fraw A - Fraw B ≤ L0 * dR hb2 A B := by
        intro A B hAU hBU
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
        refine le_csInf (hSset_ne B) ?_
        rintro v ⟨Y, γ, hYU, hγU, hγI, rfl⟩
        have hmem : F1 Y + L0 * dR hb2 A (drop Y * γ) ∈ Sset A := ⟨Y, γ, hYU, hγU, hγI, rfl⟩
        have h1 : Fraw A ≤ F1 Y + L0 * dR hb2 A (drop Y * γ) := csInf_le (hSset_bdd A) hmem
        have htri := dR_triangle hb2 hAU hBU (isU_mul (drop_isU hYU) hγU)
        have h2 : L0 * dR hb2 A (drop Y * γ) ≤ L0 * dR hb2 A B + L0 * dR hb2 B (drop Y * γ) := by
          have := mul_le_mul_of_nonneg_left htri hL0_pos.le; linarith
        linarith
      have hEXU : IsU s (2 * b) (E * X) := isU_mul hEU hXU
      have hd1 : dR hb2 (E * X) X ≤ 2 * δ := (dR_left_mul_le hb2 hEU).trans hstep
      have hd2 : dR hb2 X (E * X) ≤ 2 * δ := by rw [dR_symm]; exact hd1
      have hraw_abs : |Fraw (E * X) - Fraw X| ≤ L0 * (2 * δ) := by
        rw [abs_le]
        constructor
        · have h := hraw_le X (E * X) hXU hEXU
          have hmul := mul_le_mul_of_nonneg_left hd2 hL0_pos.le; linarith
        · have h := hraw_le (E * X) X hEXU hXU
          have hmul := mul_le_mul_of_nonneg_left hd1 hL0_pos.le; linarith
      have hclamp : |F2 (E * X) - F2 X| ≤ |Fraw (E * X) - Fraw X| := by
        dsimp [F2]
        have h1 : |max (-1) (min 1 (Fraw (E * X))) - max (-1) (min 1 (Fraw X))| ≤
            |min 1 (Fraw (E * X)) - min 1 (Fraw X)| := by
          rw [max_comm (-1), max_comm (-1)]
          exact abs_max_sub_max_le_abs _ _ _
        have h2 : |min 1 (Fraw (E * X)) - min 1 (Fraw X)| ≤ |Fraw (E * X) - Fraw X| := by
          set a := Fraw (E * X)
          set b' := Fraw X
          have hle1 : a - b' ≤ |a - b'| := le_abs_self _
          have hle2 : -(a - b') ≤ |a - b'| := neg_le_abs _
          rcases le_total 1 a with ha | ha <;> rcases le_total 1 b' with hb' | hb'
          · rw [min_eq_left ha, min_eq_left hb', sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_left ha, min_eq_right hb', abs_of_nonneg (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_left hb', abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right ha, min_eq_right hb']
        exact h1.trans h2
      calc |F2 (E * X) - F2 X| ≤ |Fraw (E * X) - Fraw X| := hclamp
        _ ≤ L0 * (2 * δ) := hraw_abs
        _ = (2 * L0) * δ := by ring
        _ ≤ M2 * δ := mul_le_mul_of_nonneg_right h2L0_le_M2 hδ
    · push Not at hsmall
      have hbd1 : |F2 (E * X)| ≤ 1 := by
        dsimp [F2]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hbd2 : |F2 X| ≤ 1 := by
        dsimp [F2]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have h4n2 : 4 * n2 ≤ M2 := by
        have hn2_ge1 : (1 : ℝ) ≤ n2 := by
          have : 1 ≤ (s + 1) * (2 * b) := Nat.mul_pos (by omega) hb2
          dsimp [n2]; exact_mod_cast this
        have h1 : n2 ^ 1 ≤ n2 ^ (s + 3) := pow_le_pow_right₀ hn2_ge1 (by omega)
        rw [pow_one] at h1
        have h2 : 16 * n2 ^ (s + 3) ≤ M2 := le_max_right _ _
        nlinarith
      calc |F2 (E * X) - F2 X| ≤ |F2 (E * X)| + |F2 X| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hbd1 hbd2
        _ = 2 := by norm_num
        _ ≤ 4 * n2 * δ := by linarith
        _ ≤ M2 * δ := mul_le_mul_of_nonneg_right h4n2 hδ
  · intro X hX
    have hFraw_eq : Fraw (drop X) = F1 X := by
      apply le_antisymm
      · have hmem : F1 X + L0 * dR hb2 (drop X) (drop X * 1) ∈ Sset (drop X) :=
          ⟨X, 1, hX, isU_one s (2 * b), isInt_one s (2 * b), rfl⟩
        have h := csInf_le (hSset_bdd (drop X)) hmem
        simpa [mul_one, dR_self] using h
      · refine le_csInf (hSset_ne (drop X)) ?_
        rintro v ⟨Y, γ, hYU, hγU, hγI, rfl⟩
        have hdiff_le : F1 X - F1 Y ≤ L0 * dR hb2 (drop X) (drop Y * γ) := by
          rw [← div_le_iff₀' hL0_pos]
          refine le_csInf (dR_set_nonempty hb2 (drop_isU hX) (isU_mul (drop_isU hYU) hγU)) ?_
          rintro c ⟨L, hL, hprod, rfl⟩
          rw [div_le_iff₀' hL0_pos]
          exact (le_abs_self _).trans (F_lip_on_drop hs hb hF1bd hF1gam hF1lip hF1cent hX hYU hγU hγI L hL hprod)
        linarith
    dsimp [F2]
    rw [hFraw_eq]
    have hbd := abs_le.mp (hF1bd X hX)
    rw [min_eq_right hbd.2, max_eq_right hbd.1]

private theorem drop_poly {s b : ℕ} {g : ℕ → Mat (s + 1) b}
    (hgU : ∀ n, IsU (s + 1) b (g n))
    (hgpoly : ∀ i j : Fin (s + 2), i < j → ∀ p q : Fin b,
      ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧ ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ)) :
    (∀ n, IsU s (2 * b) (drop (g n))) ∧
    (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin (2 * b),
      ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
        ∀ n : ℕ, drop (g n) (i, p) (j, q) = Q.eval (n : ℝ)) := by
  refine ⟨fun n => drop_isU (hgU n), ?_⟩
  intro i j hij p q
  by_cases hp : p.val < b
  · by_cases hq : q.val < b
    · obtain ⟨Q, hQdeg, hQeval⟩ := hgpoly ⟨i.val, by have := i.isLt; omega⟩
        ⟨j.val, by have := j.isLt; omega⟩ hij ⟨p.val, hp⟩ ⟨q.val, hq⟩
      refine ⟨Q, hQdeg, fun n => ?_⟩
      dsimp [drop]; rw [dif_pos hp, dif_pos hq]; exact hQeval n
    · refine ⟨0, by simp, fun n => ?_⟩
      dsimp [drop]; rw [dif_pos hp, dif_neg hq]; simp
  · by_cases hq : q.val < b
    · refine ⟨0, by simp, fun n => ?_⟩
      dsimp [drop]; rw [dif_neg hp, dif_pos hq]; simp
    · obtain ⟨Q, hQdeg, hQeval⟩ := hgpoly ⟨i.val + 1, by have := i.isLt; omega⟩
        ⟨j.val + 1, by have := j.isLt; omega⟩
        (by change i.val + 1 < j.val + 1; have : i.val < j.val := hij; omega)
        ⟨p.val - b, by have := p.isLt; omega⟩ ⟨q.val - b, by have := q.isLt; omega⟩
      refine ⟨Q, by simpa using hQdeg, fun n => ?_⟩
      dsimp [drop]; rw [dif_neg hp, dif_neg hq]; exact hQeval n

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1

open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  open Finset Real OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1 in
  intro s hs2
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hs' : 1 ≤ s' := by omega
  let As : ℝ := 10 + ((s' + 3 : ℕ) : ℝ) * (4 + (2 * (s' + 1) : ℝ))
  have hAs_pos : 0 < As := by dsimp [As]; positivity
  refine ⟨100 * As ^ 3, by positivity, 3, ?_⟩
  intro N b M η δ h H _ Fc hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
    _ _ _ _ _ ⟨hFbd, hFgam, hFlip⟩ hFcent hcorr K E
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK1 : 1 ≤ K := by
    have h1 : 0 ≤ log M := log_nonneg hM
    have h2 : 0 ≤ log (1 / η) := log_nonneg ((one_le_div hη0).mpr hη1)
    have h3 : 0 ≤ log (1 / δ) := log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
    dsimp [K]; linarith
  have hre_or_im : ∀ a ∈ H,
      (∃ g : ℕ → Mat (s' + 1) b,
        ((∀ n, IsU (s' + 1) b (g n)) ∧
         (∀ i j : Fin (s' + 2), i < j → ∀ p q : Fin b,
           ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
             ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
        (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).re|) ∨
      (∃ g : ℕ → Mat (s' + 1) b,
        ((∀ n, IsU (s' + 1) b (g n)) ∧
         (∀ i j : Fin (s' + 2), i < j → ∀ p q : Fin b,
           ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
             ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
        (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).im|) := by
    intro a ha
    obtain ⟨g, ⟨hgU, hgpoly⟩, hgcorr⟩ := hcorr a ha
    let S : ℂ := ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)
    have hSre : S.re = ∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).re := by
      dsimp [S]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hSim : S.im = ∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).im := by
      dsimp [S]; rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hnorm_le : ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
    rw [hSre, hSim] at hnorm_le
    by_cases hre : (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).re|
    · exact Or.inl ⟨g, ⟨hgU, hgpoly⟩, hre⟩
    · exact Or.inr ⟨g, ⟨hgU, hgpoly⟩, by linarith⟩
  let Hre : Finset ℕ := H.filter fun a =>
    ∃ g : ℕ → Mat (s' + 1) b,
      ((∀ n, IsU (s' + 1) b (g n)) ∧
       (∀ i j : Fin (s' + 2), i < j → ∀ p q : Fin b,
         ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
      (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).re|
  let Him : Finset ℕ := H.filter fun a =>
    ∃ g : ℕ → Mat (s' + 1) b,
      ((∀ n, IsU (s' + 1) b (g n)) ∧
       (∀ i j : Fin (s' + 2), i < j → ∀ p q : Fin b,
         ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
      (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * (Fc (g x)).im|
  have hcover : H ⊆ Hre ∪ Him := by
    intro a ha
    rcases hre_or_im a ha with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha, h2⟩)
  have hcard_sum : (H.card : ℝ) ≤ (Hre.card : ℝ) + (Him.card : ℝ) := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le Hre Him)
  have hreal_win :
      ∃ (Freal : Mat (s' + 1) b → ℝ) (H0 : Finset ℕ),
        (∀ X, IsU (s' + 1) b X → |Freal X| ≤ 1) ∧
        (∀ X γ, IsU (s' + 1) b X → IsU (s' + 1) b γ → IsInt γ → Freal (X * γ) = Freal X) ∧
        (∀ X E', IsU (s' + 1) b X → IsU (s' + 1) b E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
          |Freal (E' * X) - Freal X| ≤ M * d) ∧
        (∀ X, IsU (s' + 1) b X → ∀ v, Freal (CMat (s' + 1) b v * X) = Freal X) ∧
        H0 ⊆ H ∧ (δ / 2) * (N : ℝ) ≤ (H0.card : ℝ) ∧
        ∀ a ∈ H0, ∃ g : ℕ → Mat (s' + 1) b,
          ((∀ n, IsU (s' + 1) b (g n)) ∧
           (∀ i j : Fin (s' + 2), i < j → ∀ p q : Fin b,
             ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
               ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
          (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * Freal (g x)| := by
    by_cases hre_big : (δ / 2) * (N : ℝ) ≤ (Hre.card : ℝ)
    · refine ⟨fun X => (Fc X).re, Hre, ?_, ?_, ?_, ?_, filter_subset _ _, hre_big, ?_⟩
      · intro X hX; exact (Complex.abs_re_le_norm (Fc X)).trans (hFbd X hX)
      · intro X γ hX hγ hγI; exact congrArg Complex.re (hFgam X γ hX ⟨hγ, hγI⟩)
      · intro X E' hX hE' d hd hbd
        calc |(Fc (E' * X)).re - (Fc X).re| = |(Fc (E' * X) - Fc X).re| := by simp
          _ ≤ ‖Fc (E' * X) - Fc X‖ := Complex.abs_re_le_norm _
          _ ≤ M * d := hFlip X E' hX hE' d hd hbd
      · intro X hX v; exact congrArg Complex.re (hFcent X hX v)
      · intro a ha; exact (mem_filter.mp ha).2
    · refine ⟨fun X => (Fc X).im, Him, ?_, ?_, ?_, ?_, filter_subset _ _, by linarith, ?_⟩
      · intro X hX; exact (Complex.abs_im_le_norm (Fc X)).trans (hFbd X hX)
      · intro X γ hX hγ hγI; exact congrArg Complex.im (hFgam X γ hX ⟨hγ, hγI⟩)
      · intro X E' hX hE' d hd hbd
        calc |(Fc (E' * X)).im - (Fc X).im| = |(Fc (E' * X) - Fc X).im| := by simp
          _ ≤ ‖Fc (E' * X) - Fc X‖ := Complex.abs_im_le_norm _
          _ ≤ M * d := hFlip X E' hX hE' d hd hbd
      · intro X hX v; exact congrArg Complex.im (hFcent X hX v)
      · intro a ha; exact (mem_filter.mp ha).2
  obtain ⟨Freal, H0, hFrbd, hFrgam, hFrlip, hFrcent, hH0sub, hH0card, hH0corr⟩ := hreal_win
  let M2 : ℝ := max (4 * M) (16 * ((((s' + 1) * (2 * b) : ℕ) : ℝ) ^ (s' + 3)))
  have hM2_ge1 : 1 ≤ M2 := (by linarith : (1 : ℝ) ≤ 4 * M).trans (le_max_left _ _)
  obtain ⟨F2, hF2bd, hF2gam, hF2lip, hF2drop⟩ :=
    step_drop_extend hs' hb hM hFrbd hFrgam hFrlip hFrcent
  have hH0corr2 : ∀ a ∈ H0, ∃ g : ℕ → Mat s' (2 * b),
      ((∀ n, IsU s' (2 * b) (g n)) ∧
       (∀ i j : Fin (s' + 1), i < j → ∀ p q : Fin (2 * b),
         ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
      (η / 2) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * F2 (g x)| := by
    intro a ha
    obtain ⟨g, ⟨hgU, hgpoly⟩, hgcorr⟩ := hH0corr a ha
    refine ⟨fun n => drop (g n), drop_poly hgU hgpoly, ?_⟩
    have hsum : ∑ x ∈ Icc 1 N, h x * h (x + a) * F2 (drop (g x)) =
        ∑ x ∈ Icc 1 N, h x * h (x + a) * Freal (g x) :=
      Finset.sum_congr rfl fun x _ => by rw [hF2drop (g x) (hgU x)]
    rwa [hsum]
  obtain ⟨Fc', ξ', H', hFc'bd, hFc'gam, hFc'lip, hξ'bd, hFc'cent, hH'sub, hH'card, hH'corr⟩ :=
    vertical_fourier_decomp s' hs' N (2 * b) M2 (η / 2) (δ / 2) h H0 F2
      hN (by omega) hM2_ge1 (by positivity) (by linarith) (by positivity) (by linarith)
      hhbd hhsupp (hH0sub.trans hHsub) hH0card hF2bd hF2gam hF2lip hH0corr2
  let K2 : ℝ := ((2 * b : ℕ) : ℝ) + log M2 + log (1 / (η / 2)) + log (1 / (δ / 2)) + 1
  have hK2_le : K2 ≤ As * K := by
    have hlog2 : log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      calc log 2 ≤ log (exp 1) := log_le_log (by norm_num) h2e
        _ = 1 := log_exp 1
    have hlog4 : log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, log_mul (by norm_num) (by norm_num)]; linarith
    have hlog16 : log 16 ≤ 4 := by
      have h16 : (16 : ℝ) = 4 * 4 := by norm_num
      rw [h16, log_mul (by norm_num) (by norm_num)]; linarith
    have hlogM2 : log M2 ≤ log M + 4 + ((s' + 3 : ℕ) : ℝ) * (2 * (s' + 1) + (b : ℝ)) := by
      have h1 : log (4 * M) ≤ log M + 2 := by
        rw [log_mul (by norm_num) (by linarith : M ≠ 0)]; linarith
      have h2 : log (16 * ((((s' + 1) * (2 * b) : ℕ) : ℝ) ^ (s' + 3))) ≤
          4 + ((s' + 3 : ℕ) : ℝ) * (2 * (s' + 1) + (b : ℝ)) := by
        have hpos1 : (0 : ℝ) < (((s' + 1) * (2 * b) : ℕ) : ℝ) := by
          have : 0 < (s' + 1) * (2 * b) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        rw [log_mul (by norm_num) (pow_pos hpos1 _).ne', log_pow]
        have hlog_prod : log (((s' + 1) * (2 * b) : ℕ) : ℝ) ≤ 2 * ((s' : ℝ) + 1) + (b : ℝ) := by
          have hle1 : log (((s' + 1) * (2 * b) : ℕ) : ℝ) ≤
              log (2 * ((s' : ℝ) + 1)) + log (b : ℝ) := by
            have heq : (((s' + 1) * (2 * b) : ℕ) : ℝ) = (2 * ((s' : ℝ) + 1)) * (b : ℝ) := by
              push_cast; ring
            have hpos_a : (0 : ℝ) < 2 * ((s' : ℝ) + 1) := by positivity
            have hpos_b : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
            rw [heq, log_mul hpos_a.ne' hpos_b.ne']
          have hl1 : log (2 * ((s' : ℝ) + 1)) ≤ 2 * ((s' : ℝ) + 1) :=
            (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have hl2 : log (b : ℝ) ≤ (b : ℝ) :=
            (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_prod (show (0 : ℝ) ≤ ((s' + 3 : ℕ) : ℝ) by positivity)
        linarith
      have hlogM_nn : 0 ≤ log M := log_nonneg hM
      have hterm_nn : 0 ≤ ((s' + 3 : ℕ) : ℝ) * (2 * ((s' : ℝ) + 1) + (b : ℝ)) := by positivity
      dsimp [M2]
      rcases le_total (4 * M) (16 * ((((s' + 1) * (2 * b) : ℕ) : ℝ) ^ (s' + 3))) with hle | hle
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hle]; linarith
    have hlogη2 : log (1 / (η / 2)) ≤ 1 + log (1 / η) := by
      have heq : 1 / (η / 2) = 2 * (1 / η) := by field_simp [hη0.ne']
      rw [heq, log_mul (by norm_num) (one_div_pos.mpr hη0).ne']; linarith
    have hlogδ2 : log (1 / (δ / 2)) ≤ 1 + log (1 / δ) := by
      have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ0.ne']
      rw [heq, log_mul (by norm_num) (one_div_pos.mpr hδ0).ne']; linarith
    have hlogM_le : log M ≤ K := by
      have h2 := log_nonneg ((one_le_div hη0).mpr hη1)
      have h3 := log_nonneg ((one_le_div hδ0).mpr hδ1)
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      dsimp [K]; linarith
    have hb_le : (b : ℝ) ≤ K := by
      have h1 := log_nonneg hM
      have h2 := log_nonneg ((one_le_div hη0).mpr hη1)
      have h3 := log_nonneg ((one_le_div hδ0).mpr hδ1)
      dsimp [K]; linarith
    have hlogη_le : log (1 / η) ≤ K := by
      have h1 := log_nonneg hM
      have h3 := log_nonneg ((one_le_div hδ0).mpr hδ1)
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      dsimp [K]; linarith
    have hlogδ_le : log (1 / δ) ≤ K := by
      have h1 := log_nonneg hM
      have h2 := log_nonneg ((one_le_div hη0).mpr hη1)
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      dsimp [K]; linarith
    have h2b_cast : ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) := by push_cast; ring
    have hs3_nn : (0 : ℝ) ≤ ((s' + 3 : ℕ) : ℝ) := by positivity
    have h2s1_nn : (0 : ℝ) ≤ 2 * ((s' : ℝ) + 1) := by positivity
    have hprod_le : ((s' + 3 : ℕ) : ℝ) * (2 * ((s' : ℝ) + 1) + (b : ℝ)) ≤
        ((s' + 3 : ℕ) : ℝ) * (4 + 2 * ((s' : ℝ) + 1)) * K := by
      have h1 : 2 * ((s' : ℝ) + 1) + (b : ℝ) ≤ (4 + 2 * ((s' : ℝ) + 1)) * K := by nlinarith
      calc ((s' + 3 : ℕ) : ℝ) * (2 * ((s' : ℝ) + 1) + (b : ℝ))
          ≤ ((s' + 3 : ℕ) : ℝ) * ((4 + 2 * ((s' : ℝ) + 1)) * K) :=
            mul_le_mul_of_nonneg_left h1 hs3_nn
        _ = ((s' + 3 : ℕ) : ℝ) * (4 + 2 * ((s' : ℝ) + 1)) * K := by ring
    dsimp [K2, As]
    rw [h2b_cast]
    nlinarith
  have hK2_nn : 0 ≤ K2 := by
    have h1 : 0 ≤ log M2 := log_nonneg hM2_ge1
    have h2 : 0 ≤ log (1 / (η / 2)) := log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    have h3 : 0 ≤ log (1 / (δ / 2)) := log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    have hb0 : (0 : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by positivity
    dsimp [K2]; linarith
  have hE2_le : 100 * K2 ^ 3 ≤ E := by
    have hpow : K2 ^ 3 ≤ (As * K) ^ 3 := pow_le_pow_left₀ hK2_nn hK2_le 3
    calc 100 * K2 ^ 3 ≤ 100 * (As * K) ^ 3 := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 100 * As ^ 3 * K ^ 3 := by rw [mul_pow]; ring
  refine ⟨Fc', ξ', H', ⟨hFc'bd, fun X γ hX ⟨hγU, hγI⟩ => hFc'gam X γ hX hγU hγI, ?_⟩,
    ?_, hFc'cent, hH'sub.trans hH0sub, ?_, ?_⟩
  · intro X E' hX hE' d hd hbd
    exact (hFc'lip X E' hX hE' d hd hbd).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hE2_le) hd)
  · intro p q
    exact (hξ'bd p q).trans (exp_le_exp.mpr hE2_le)
  · exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hE2_le)) hNpos.le).trans hH'card
  · intro a ha
    obtain ⟨g, hgp, hgcorr⟩ := hH'corr a ha
    exact ⟨g, hgp, (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hE2_le)) hNpos.le).trans hgcorr⟩
