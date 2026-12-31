import OMAReductions.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1
import Mathlib

-- Step PartitionParity.ono.polynomial.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction PartitionParity.ono.polynomial.R2.H2.R1.H1.R1
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0cbbc99392c0ad77a28044dd0ecd34177df832c/proofs/PartitionParity.ahlgren.odd.lean (PR #398797 by @kent234535, Apache-2.0)
-- Preserved upstream credits from proofs/PartitionParity.ahlgren.odd.lean: @kent234535, @gdyan2022, @LordMike

/-! 分拆数的模二生成函数与四个中间命题。 -/

open Finset PowerSeries Matrix
open scoped BigOperators
noncomputable section
namespace OddGrid

abbrev R := PowerSeries (ZMod 2)

def P : R := PowerSeries.mk fun m =>
  if 24 ∣ m then (Nat.partitionNumber (m / 24) : ZMod 2) else 0

def poly (p : ℕ) (c : ℕ → ZMod 2) : R :=
  ∑ j ∈ range (p+1), PowerSeries.C (c j) * X ^ (p-j) * P ^ j

def partOf (r t p : ℕ) (g : R) : R := PowerSeries.mk fun m =>
  if p*m+1 ≡ 24*r+p^2 [MOD 24*t] then g.coeff m else 0

def TraceFormula : Prop :=
  ∃ c : ℕ → ℕ → ZMod 2, ∀ p : ℕ, p.Prime → 3 < p → ∀ m,
    (poly p (c p)).coeff m = (if p ∣ m then P.coeff (m / p) else 0) +
    (if p < m then P.coeff (p * (m-p) + 1) else 0)

def PrimeSupply : Prop :=
  ∀ b t : ℕ, 0 < t → b.Coprime t → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Y : ℕ in Filter.atTop, (Y:ℝ) ≤
    (((Ioc Y (2*Y)).filter fun p => p.Prime ∧ p ≡ b [MOD t]).card : ℝ) *
      (C * Real.log Y)

def Seeds : Prop :=
  ∀ r t : ℕ, 0 < t → ∃ b : ℕ, b.Coprime (24*t) ∧
    {m : ℕ | b^2*m+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff m ≠ 0}.Infinite

def OrderBound : Prop :=
  ∀ r t : ℕ, 0 < t → ∃ K : ℕ, ∀ (n Y : ℕ) (x y : Fin n → ℕ)
    (c : ℕ → ℕ → ZMod 2), 0 < n → 0 < Y → (∀ i j, x i + y j ≤ 2 * Y) →
    let B : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun i j => partOf r t (x i + y j) (poly (x i + y j) (c (x i + y j)))
    B.det ≠ 0 → B.det.order ≤ ((K * n * Y : ℕ) : ℕ∞)

/- 按列展开行列式，重复列对应的项为零。严格重排不等式保证最低次项唯一。 -/
variable {n : ℕ}

lemma id_le_strict (f : Fin n → ℕ) (h : StrictMono f) (i : Fin n) : i.val ≤ f i := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (h (show (⟨i, by omega⟩ : Fin n) <
      ⟨i+1, hi⟩ by simp)))

lemma cost (w : Fin n → ℕ) (hw : StrictAnti w) (hp : ∀ i, 0 < w i)
    (a : ℕ → ℕ) (ha : StrictMono a)
    (f : Fin n → ℕ) (hf : Function.Injective f) :
    (∑ i, w i * a i) ≤ ∑ i, w i * a (f i) ∧
      ((∑ i, w i * a i) = ∑ i, w i * a (f i) → f = Fin.val) := by
  let s := univ.image f
  have hs : s.card = n := (card_image_of_injective _ hf).trans (Fintype.card_fin n)
  let g := s.orderEmbOfFin hs
  let ρ : Fin n → Fin n := fun i => (s.orderIsoOfFin hs).symm ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have hρ : ∀ i, g (ρ i) = f i := by
    intro i
    unfold g ρ
    rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hρi : Function.Injective ρ := fun i j hij => hf (by rw [← hρ i, ← hρ j, hij])
  let σ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp hρi)
  have hg : StrictMono (a ∘ g) := ha.comp g.strictMono
  have hav : Antivary w (a ∘ g) := fun i j hij => (hw (hg.lt_iff_lt.mp hij)).le
  have h1 : ∀ i : Fin n, w i * a i ≤ w i * (a ∘ g) i :=
    fun i => Nat.mul_le_mul_left _ (ha.monotone (id_le_strict _ g.strictMono i))
  have h2 : (∑ i, w i * (a ∘ g) i) ≤ ∑ i, w i * a (f i) := by
    have he : ∀ i, (a ∘ g) (σ i) = a (f i) := fun i => congrArg a (hρ i)
    simpa only [he] using hav.sum_mul_le_sum_mul_comp_perm (σ := σ)
  refine ⟨(sum_le_sum fun i _ => h1 i).trans h2, fun he => ?_⟩
  have h3 : (∑ i, w i * a i) = ∑ i, w i * (a ∘ g) i :=
    le_antisymm (sum_le_sum fun i _ => h1 i) (h2.trans he.ge)
  have hg' (i : Fin n) : g i = i.val := by
    have hx := (sum_eq_sum_iff_of_le fun i _ => h1 i).mp h3 i (mem_univ i)
    exact ha.injective (Nat.eq_of_mul_eq_mul_left (hp i) hx.symm)
  have h4 : Antivary w ((a ∘ g) ∘ σ) := by
    apply (hav.sum_mul_eq_sum_mul_comp_perm_iff (σ := σ)).mp
    have he' : ∀ i, (a ∘ g) (σ i) = a (f i) := fun i => congrArg a (hρ i)
    simp only [he']
    exact he.symm.trans h3
  have hstrict : StrictMono ρ := by
    intro i j hij
    rcases lt_trichotomy (ρ i) (ρ j) with h|h|h
    · exact h
    · exact (hij.ne (hρi h)).elim
    · exact ((hw hij).not_ge (h4 (show ((a ∘ g) ∘ σ) j < ((a ∘ g) ∘ σ) i from hg h))).elim
  have h5 : (∑ i : Fin n, i.val) = ∑ i, (ρ i).val := (Equiv.sum_comp σ Fin.val).symm
  funext i
  rw [← hρ i, hg']
  exact ((sum_eq_sum_iff_of_le fun i _ => id_le_strict _ (Fin.val_strictMono.comp hstrict) i).mp h5
    i (mem_univ i)).symm

def weight (x y : Fin n → ℕ) (a : ℕ → ℕ) := ∑ i, (x i + y i) * a i

lemma weight_min (x y : Fin n → ℕ) (hx : StrictAnti x) (hy : StrictAnti y)
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (a : ℕ → ℕ) (ha : StrictMono a)
    (f : Fin n → ℕ) (hf : Function.Injective f) (σ : Equiv.Perm (Fin n))
    (he : (∑ i, (x (σ i) + y i) * a (f i)) ≤ weight x y a) :
    f = Fin.val ∧ σ = 1 := by
  obtain ⟨hu, hu'⟩ := cost x hx px a ha (f ∘ σ.symm) (hf.comp σ.symm.injective)
  obtain ⟨hv, hv'⟩ := cost y hy py a ha f hf
  have hr : (∑ i, x (σ i) * a (f i)) = ∑ i, x i * a ((f ∘ σ.symm) i) := by
    simpa using Equiv.sum_comp σ (fun i => x i * a ((f ∘ σ.symm) i))
  simp only [weight, add_mul, Finset.sum_add_distrib, hr] at he
  have hf' := hv' (by omega)
  have hσ := hu' (by omega)
  refine ⟨hf', Equiv.ext fun i => Fin.ext ?_⟩
  simpa [hf'] using (congrFun hσ (σ i)).symm

lemma grid_mod {A : Type} [CommRing A] (z : A)
    (x y : Fin n → ℕ) (hx : StrictAnti x) (hy : StrictAnti y)
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (a : ℕ → ℕ) (ha : StrictMono a)
    (hz : z ^ (weight x y a + 1) = 0) (L : ℕ) (hL : n ≤ L) :
    (Matrix.of fun i j => ∑ k : Fin L, z ^ ((x i + y j) * a k)).det =
      z ^ weight x y a := by
  let M (f : Fin n → Fin L) : Matrix (Fin n) (Fin n) A :=
    Matrix.of fun i j => z ^ (x i * a (f j))
  let b (f : Fin n → Fin L) := ∏ i, z ^ (y i * a (f i))
  have hex : (Matrix.of fun i j => ∑ k : Fin L, z ^ ((x i + y j) * a k)).det =
      ∑ f : Fin n → Fin L, (M f).det * b f := by
    simp only [M, b, Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum,
      Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul, add_mul, pow_add,
      Finset.prod_mul_distrib, mul_assoc]
    rw [Finset.sum_comm]
  rw [hex]
  let e : Fin n → Fin L := Fin.castLE hL
  have hterm (f : Fin n → Fin L) (hf : Function.Injective f) (σ : Equiv.Perm (Fin n))
      (hne : ¬ (f = e ∧ σ = 1)) :
      (∏ i, M f (σ i) i) * b f = 0 := by
    have hge : weight x y a + 1 ≤ ∑ i, (x (σ i) + y i) * a (f i) := by
      by_contra! h
      obtain ⟨h1,h2⟩ := weight_min x y hx hy px py a ha (Fin.val ∘ f)
        (Fin.val_injective.comp hf) σ (by exact Nat.le_of_lt_succ h)
      exact hne ⟨funext fun i => Fin.ext (congrFun h1 i), h2⟩
    simp only [M, Matrix.of_apply, b, ← pow_add, Finset.prod_pow_eq_pow_sum]
    simp only [add_mul, Finset.sum_add_distrib] at hge
    exact pow_eq_zero_of_le hge hz
  rw [Finset.sum_eq_single e]
  · rw [Matrix.det_apply', Finset.sum_mul, Finset.sum_eq_single 1]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, M,
        Matrix.of_apply, Equiv.Perm.one_apply, b, ← Finset.prod_mul_distrib,
        ← pow_add, ← add_mul, e, Fin.val_castLE, weight]
      rw [Finset.prod_pow_eq_pow_sum]
    · intro σ _ hσ
      rw [mul_assoc, hterm _ (Fin.castLE_injective hL) σ (by simp [hσ]), mul_zero]
    · simp
  · intro f _ hne
    by_cases hf : Function.Injective f
    · rw [Matrix.det_apply', Finset.sum_mul]
      refine sum_eq_zero fun σ _ => ?_
      rw [mul_assoc, hterm f hf σ (by simp [hne]), mul_zero]
    · unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i,j,hij,hn⟩ := hf
      rw [Matrix.det_zero_of_column_eq hn (by intro k; simp [M,hij]), zero_mul]
  · simp

lemma det_order (x y : Fin n → ℕ) (hx : StrictAnti x) (hy : StrictAnti y)
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (a : ℕ → ℕ) (ha : StrictMono a)
    (L : ℕ) (hL : n ≤ L) (B : Matrix (Fin n) (Fin n) R)
    (hB : ∀ i j m, m ≤ weight x y a →
      (B i j).coeff m = (∑ k : Fin L, (X : R) ^ ((x i + y j) * a k)).coeff m) :
    B.det.order = (weight x y a : ℕ∞) := by
  let D := weight x y a
  let I : Ideal R := Ideal.span {(X : R) ^ (D + 1)}
  let π := Ideal.Quotient.mk I
  have hm : B.map π = Matrix.of fun i j => ∑ k : Fin L, (π X) ^ ((x i + y j) * a k) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, ← map_pow, ← map_sum]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m h
    rw [map_sub, hB _ _ _ (Nat.le_of_lt_succ h), sub_self]
  have hz : (π X) ^ (D + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hd : π B.det = π (X ^ D) := by
    rw [RingHom.map_det, map_pow]
    change (B.map π).det = _
    rw [hm, grid_mod _ x y hx hy px py a ha hz L hL]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hd
  have hs (m : ℕ) (h : m ≤ D) : B.det.coeff m = if m = D then 1 else 0 := by
    have he := hd m (Nat.lt_succ_of_le h)
    rwa [map_sub, sub_eq_zero, PowerSeries.coeff_X_pow] at he
  rw [PowerSeries.order_eq_nat]
  exact ⟨by rw [hs _ le_rfl, if_pos rfl];exact one_ne_zero,
    fun i hi => by rw [hs _ hi.le, if_neg hi.ne]⟩

lemma grid (n Y : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Y < p ∧ p ≤ 2 * Y)
    (hsize : (2 * Y)^n * n < Y * S.card.choose n) :
    ∃ x y : Fin n → ℕ, StrictAnti x ∧ StrictAnti y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      ∀ i j, x i + y j ∈ S := by
  let U := Icc 1 Y
  let V := Icc 1 (2*Y)
  let W := V.powersetCard n
  let F (i : ℕ) := S.image (fun p => p - i)
  have hU : U.card = Y := by simp [U]
  have hV : V.card = 2*Y := by simp [V]
  have hF (i : ℕ) (hi : i ∈ U) : F i ⊆ V ∧ (F i).card = S.card := by
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    constructor
    · intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact mem_Icc.mpr (by have := hS p hp; omega)
    · apply card_image_of_injOn
      intro a ha b hb hab
      simp only [mem_coe] at ha hb
      have := hS a ha
      have := hS b hb
      dsimp at hab
      omega
  let G (w : Finset ℕ) := U.filter (fun i => w ⊆ F i)
  have hcount : (∑ w ∈ W, (G w).card) = Y * S.card.choose n := by
    simp only [G, Finset.card_filter]
    rw [Finset.sum_comm]
    have hcard (i : ℕ) (hi : i ∈ U) : (W.filter (fun w => w ⊆ F i)).card = S.card.choose n := by
      have h : W.filter (fun w => w ⊆ F i) = (F i).powersetCard n := by
        ext w
        simp only [W, mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (hF _ hi).1,h.2⟩,h.1⟩⟩
      rw [h,card_powersetCard,(hF _ hi).2]
    simp only [← Finset.card_filter]
    rw [sum_congr rfl hcard, sum_const, smul_eq_mul, hU]
  have hgt : (∑ _w ∈ W, n) < ∑ w ∈ W, (G w).card := by
    rw [sum_const, smul_eq_mul,hcount]
    apply lt_of_le_of_lt _ hsize
    unfold W; rw [card_powersetCard, hV]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  obtain ⟨w,hw,hg⟩ := Finset.exists_lt_of_sum_lt hgt
  obtain ⟨v,hv,hvc⟩ := Finset.exists_subset_card_eq hg.le
  obtain ⟨hwV,hwc⟩ := mem_powersetCard.mp hw
  let x := v.orderEmbOfFin hvc
  let y := w.orderEmbOfFin hwc
  have hx (i : Fin n) := mem_filter.mp (hv (v.orderEmbOfFin_mem hvc i))
  refine ⟨x ∘ Fin.rev, y ∘ Fin.rev, x.strictMono.comp_strictAnti Fin.rev_strictAnti,
    y.strictMono.comp_strictAnti Fin.rev_strictAnti,
    fun i => (mem_Icc.mp (hx _).1).1, fun i => (mem_Icc.mp (hwV (w.orderEmbOfFin_mem hwc _))).1, ?_⟩
  intro i j
  have h := (hx i.rev).2 (w.orderEmbOfFin_mem hwc j.rev)
  obtain ⟨p,hp,he⟩ := mem_image.mp h
  have hp1 := (hS p hp).1
  have hx1 := (mem_Icc.mp (hx i.rev).1).2
  change p - x i.rev = y j.rev at he
  change x i.rev ≤ Y at hx1
  change x i.rev + y j.rev ∈ S
  rwa [show x i.rev + y j.rev = p by omega]

open Real Filter Asymptotics

lemma many_grid (n : ℕ) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ S : Finset ℕ, (Y:ℝ) ≤ S.card * (C * log Y) →
      (2 * Y)^n * n < Y * S.card.choose n := by
  let D : ℝ := 2^n * (n+1) * n.factorial * (2*C)^n
  have hd : 0 < D := by unfold D; positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := n)).bound (show 0 < 1/(D+1) by positivity)
  have h2 := (Real.isLittleO_pow_log_id_atTop (n := 1)).bound
    (show 0 < 1/((2*n+1)*C) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop 2] with Y hy hz hY S hS
  have hy2 : 1 < (Y:ℝ) := by exact_mod_cast hY
  have hl := Real.log_pos hy2
  have hy0 : 0 < (Y:ℝ) := by linarith
  change ‖log (Y:ℝ) ^ n‖ ≤ _ * ‖(Y:ℝ)‖ at hy
  change ‖log (Y:ℝ) ^ 1‖ ≤ _ * ‖(Y:ℝ)‖ at hz
  rw [pow_one, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hy0.le, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at hz
  have hns : 2 * (n:ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ (mul_pos hc hl)
    nlinarith
  have hns' : 2*n ≤ S.card := by exact_mod_cast hns
  have hsmall : (Y:ℝ) ≤ (S.card + 1 - n : ℕ) * (2*C * log Y) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hns) (mul_pos hc hl).le, mul_pos hc hl]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hy0.le,
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hy
  have hbound : (2:ℝ)^n * n * n.factorial * (2*C*log Y)^n < Y := by
    rw [mul_pow (2*C)]
    have hD : (2:ℝ)^n * n * n.factorial * ((2*C)^n * log Y ^n) ≤ D * log Y ^n := by
      unfold D
      rw [← mul_assoc]
      gcongr
      linarith
    nlinarith [show 0 < log Y ^n by positivity]
  have hfall : ((S.card + 1 - n : ℕ):ℝ)^n ≤ (n.factorial:ℝ) * S.card.choose n := by
    exact_mod_cast (Nat.pow_sub_le_descFactorial S.card n).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose _ _)
  have hleft : (2 * (Y:ℝ))^n * n < (Y:ℝ) * S.card.choose n := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ n.factorial * (2*C*log Y)^n by positivity)
    calc
      _ = ((2:ℝ)^n * n * n.factorial * (2*C*log Y)^n) * (Y:ℝ)^n := by ring
      _ < Y * (Y:ℝ)^n := by gcongr
      _ ≤ Y * (((S.card+1-n : ℕ):ℝ) * (2*C*log Y))^n := by gcongr
      _ ≤ Y * (n.factorial * (S.card.choose n:ℝ) * (2*C*log Y)^n) := by rw [mul_pow];gcongr
      _ = _ := by ring
  exact_mod_cast hleft

open Filter Asymptotics Real

lemma sequence_of_seeds (h : Seeds) (r t : ℕ) (ht : 0 < t) :
    ∃ b : ℕ, b.Coprime (24*t) ∧ ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ m, (b^2*m+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff m ≠ 0) ↔ ∃ i, a i = m := by
  classical
  obtain ⟨b,hb,hs⟩ := h r t ht
  let f (m : ℕ) := b^2*m+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff m ≠ 0
  have hf : (Set.ofPred f).Infinite := hs
  refine ⟨b,hb,Nat.nth f,Nat.nth_strictMono hf, fun m => ⟨fun hm =>
    ⟨Nat.count f m, Nat.nth_count (p := f) hm⟩, ?_⟩⟩
  rintro ⟨i,rfl⟩
  exact Nat.nth_mem_of_infinite hf i

def Hit (r t p Z : ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ u ≤ Z ∧ u ≡ r [MOD t] ∧ Odd (Nat.partitionNumber u) ∧ p ∣ 24*u-1

lemma coeff_of_miss {r t p b m Z : ℕ} {c : ℕ → ZMod 2}
    (htr : (poly p c).coeff m = (if p ∣ m then P.coeff (m/p) else 0) +
      (if p < m then P.coeff (p*(m-p)+1) else 0))
    (_hp : 0 < p) (hb : p ≡ b [MOD 24*t])
    (hmiss : ¬ Hit r t p Z) (hm : p*m ≤ Z) :
    (partOf r t p (poly p c)).coeff m =
      if p ∣ m ∧ b^2*(m/p)+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff (m/p) ≠ 0 then 1 else 0 := by
  have hpm (hd : p ∣ m) : p*m+1 ≡ 24*r+p^2 [MOD 24*t] ↔
      b^2*(m/p)+1 ≡ 24*r+b^2 [MOD 24*t] := by
    have he : p*m = p^2*(m/p) := by rw [sq, mul_assoc, Nat.mul_div_cancel' hd]
    rw [he]
    have h1 := ((hb.pow 2).mul_right (m / p)).add_right 1
    have h2 := (hb.pow 2).add_left (24*r)
    exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
  rw [partOf, PowerSeries.coeff_mk,htr]
  by_cases he : p*m+1 ≡ 24*r+p^2 [MOD 24*t]
  · rw [if_pos he]
    have hz : (if p < m then P.coeff (p*(m-p)+1) else 0) = 0 := by
      split_ifs with h
      · rw [P, PowerSeries.coeff_mk]
        split_ifs with hd
        · obtain ⟨u,hu⟩ := hd
          rw [hu, Nat.mul_div_cancel_left _ (by decide : 0 < 24)]
          by_contra hn
          apply hmiss
          have hodd : Odd (Nat.partitionNumber u) := by
            rw [Nat.odd_iff]
            rw [ZMod.natCast_eq_zero_iff] at hn
            omega
          have h1 : 24*u + p^2 = p*m+1 := by
            rw [← hu, sq]
            nlinarith [congrArg (p * ·) (Nat.sub_add_cancel h.le)]
          rw [← h1] at he
          have h2 := Nat.ModEq.add_right_cancel' (p^2) he
          have h3 : u ≡ r [MOD t] := Nat.ModEq.mul_left_cancel' (by decide : (24:ℕ) ≠ 0) h2
          exact ⟨u,by omega,by nlinarith,h3,hodd,⟨m-p,by omega⟩⟩
        · rfl
      · rfl
    rw [hz, add_zero]
    by_cases hd : p ∣ m
    · simp only [hd,(hpm hd).mp he, true_and, if_true]
      generalize P.coeff (m/p) = z
      fin_cases z <;> norm_num <;> split <;> first | rfl | contradiction | rename_i h; exact False.elim (one_ne_zero h)
    · simp [hd]
  · rw [if_neg he, if_neg (fun h => he ((hpm h.1).mpr h.2.1))]

lemma monomial_coeff {p m b r t L : ℕ} (a : ℕ → ℕ) (ha : StrictMono a)
    (hs : ∀ k, (b^2*k+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff k ≠ 0) ↔ ∃ i, a i = k)
    (hp : 0 < p) (hl : m < L) :
    (∑ k : Fin L, (X : R) ^ (p * a k)).coeff m =
      if p ∣ m ∧ b^2*(m/p)+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff (m/p) ≠ 0 then 1 else 0 := by
  classical
  simp only [map_sum, hs]
  simp only [PowerSeries.coeff_X_pow]
  split_ifs with h
  · obtain ⟨hd,i,hi⟩ := h
    have hi' : i < L := (ha.id_le i).trans_lt (by rw [hi]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hl)
    have he : p * a i = m := by rw [hi, Nat.mul_div_cancel' hd]
    rw [sum_eq_single (⟨i,hi'⟩ : Fin L)]
    · exact if_pos he.symm
    · intro j _ hj
      exact if_neg fun hj' => hj (Fin.ext (ha.injective (Nat.eq_of_mul_eq_mul_left hp (hj'.symm.trans he.symm))))
    · simp
  · refine sum_eq_zero fun j _ => if_neg fun he => ?_
    apply h
    exact ⟨⟨a j,he⟩,j.val,by rw [he, Nat.mul_div_cancel_left _ hp]⟩

/- 未命中奇分拆指标的素数若过多，可从中抽取任意固定大小的加法网格。网格行列式的阶下界与模形式给出的线性上界矛盾。 -/
lemma weight_bounds {K Y : ℕ} (hy : 0 < Y) (hn : n = 2*K+2) (a : ℕ → ℕ) (ha : StrictMono a)
    (x y : Fin n → ℕ) (hxy : ∀ i j, Y < x i + y j ∧ x i + y j ≤ 2*Y) :
    K * n * Y < weight x y a ∧ weight x y a ≤ n * (2 * Y * a n) := by
  unfold weight
  constructor
  · have hsum : (∑ i : Fin n, (i:ℕ)) * 2 = n * (n-1) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i)]
      exact Finset.sum_range_id_mul_two n
    calc
      _ < ∑ i : Fin n, Y * i.val := by
        rw [← Finset.mul_sum]
        have hk : K * n < ∑ i : Fin n, (i:ℕ) := by
          rw [show n-1 = 2*K+1 by omega] at hsum
          nlinarith
        rw [mul_comm _ Y]
        exact Nat.mul_lt_mul_of_pos_left hk hy
      _ ≤ _ := sum_le_sum fun i _ => Nat.mul_le_mul (hxy i i).1.le (ha.id_le i)
  · refine (sum_le_sum (fun i _ => Nat.mul_le_mul (hxy i i).2 (ha.monotone i.isLt.le))).trans ?_
    simp

open scoped Classical
def primesIn (b M Y : ℕ) := (Ioc Y (2*Y)).filter fun p => p.Prime ∧ p ≡ b [MOD M]

theorem many_hits (hpnt : PrimeSupply) (hf : TraceFormula) (ho : OrderBound) (hs : Seeds)
    (r t : ℕ) (ht : 0 < t) :
    ∃ (b D : ℕ) (C : ℝ), 0 < D ∧ 0 < C ∧
      ∀ᶠ Y : ℕ in atTop, (Y:ℝ) ≤
        (((primesIn b (24*t) Y).filter fun p => Hit r t p (D*Y^2)).card : ℝ) * (C * log Y) := by
  obtain ⟨b,hb,a,ha,hseed⟩ := sequence_of_seeds hs r t ht
  obtain ⟨C,hc,hp⟩ := hpnt b (24*t) (by positivity) hb
  obtain ⟨K,hK⟩ := ho r t ht
  obtain ⟨c,hc'⟩ := hf
  let n := 2*K+2
  let D := 4*n*a n+1
  refine ⟨b,D,2*C, Nat.succ_pos _,by positivity,?_⟩
  filter_upwards [hp, many_grid n (2*C) (by positivity), eventually_ge_atTop 4] with Y hY hgrid hY4
  let S := primesIn b (24*t) Y
  let F (p : ℕ) := Hit r t p (D*Y^2)
  by_contra! hlt
  have hbad : (Y:ℝ) ≤ ((S.filter fun p => ¬F p).card : ℝ) * (2*C * log Y) := by
    have hsum : ((S.filter F).card : ℝ) + ((S.filter fun p => ¬F p).card : ℝ) = S.card := by
      exact_mod_cast card_filter_add_card_filter_not F
    change (Y:ℝ) ≤ (S.card:ℝ) * (C * log Y) at hY
    change ((S.filter F).card:ℝ) * (2*C * log Y) < Y at hlt
    rw [← hsum] at hY
    linarith
  have hinfo (p) (h : p ∈ S.filter fun p => ¬F p) :
      (Y < p ∧ p ≤ 2*Y) ∧ (p.Prime ∧ p ≡ b [MOD 24*t]) ∧ ¬F p := by
    simpa only [S, primesIn, mem_filter, mem_Ioc, and_assoc] using h
  obtain ⟨x,y,hx,hy,px,py,hxy⟩ := grid n Y _ (fun p h => (hinfo p h).1) (hgrid _ hbad)
  let B : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => partOf r t (x i + y j) (poly (x i + y j) (c (x i + y j)))
  have hbound := fun i j => (hinfo _ (hxy i j)).1
  have hw := weight_bounds (by omega : 0 < Y) (show n = 2*K+2 from rfl) a ha x y hbound
  have hdet : B.det.order = (weight x y a : ℕ∞) := by
    refine det_order x y hx hy px py a ha (weight x y a + n + 1) (by omega) B ?_
    intro i j m hm
    obtain ⟨⟨hp1,hp2⟩,⟨hp3,hp4⟩,hmiss⟩ := hinfo _ (hxy i j)
    rw [monomial_coeff (b := b) (r := r) (t := t) a ha hseed hp3.pos (by omega)]
    refine coeff_of_miss (hc' _ hp3 (by omega) m) hp3.pos hp4 hmiss ?_
    refine (Nat.mul_le_mul hp2 (hm.trans hw.2)).trans ?_
    unfold D
    nlinarith [Nat.zero_le (Y^2)]
  have hne : B.det ≠ 0 := PowerSeries.order_eq_top.not.mp (hdet ▸ ENat.natCast_ne_top _)
  have hu : B.det.order ≤ ((K * n * Y : ℕ) : ℕ∞) := hK n Y x y c (by unfold n; omega) (by omega) (fun i j => (hbound i j).2) hne
  rw [hdet] at hu
  exact hw.1.not_ge (by exact_mod_cast hu)

lemma exists_odd_modEq_of_inputs (hpnt : PrimeSupply) (hf : TraceFormula) (ho : OrderBound)
    (hs : Seeds) (r t : ℕ) (ht : 0 < t) :
    ∃ u : ℕ, u ≡ r [MOD t] ∧ Odd (Nat.partitionNumber u) := by
  obtain ⟨b, D, C, _, _, h⟩ := many_hits hpnt hf ho hs r t ht
  obtain ⟨Y, hY, hY2⟩ := (h.and (eventually_ge_atTop 2)).exists
  have hpos : 0 < ((primesIn b (24 * t) Y).filter fun p => Hit r t p (D * Y ^ 2)).card := by
    by_contra h0
    have hcard0 :
        ((primesIn b (24 * t) Y).filter fun p => Hit r t p (D * Y ^ 2)).card = 0 := by
      omega
    simp only [hcard0, Nat.cast_zero, zero_mul] at hY
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    linarith
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨_, u, _, _, hmod, hodd, _⟩ := mem_filter.mp hp
  exact ⟨u, hmod, hodd⟩

end OddGrid
end

/-
Hecke 迹公式的解析证明改编自 lefttosolve2/open-math-agents 的
proofs/PartitionParity.zheng.odd.lean，版本 7a706d385fd77c9c9aa46618b520ee55bb6ad21f。
这里保留全部指标上的等式，包括素数整除指标时的第二项。
-/
section
open Finset Polynomial PowerSeries
open scoped Classical

namespace ScratchMod1
noncomputable def qFac (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1))

lemma qFac_zero : qFac 0 = 1 := by simp [qFac]

lemma qFac_succ (n : ℕ) : qFac (n + 1) = qFac n * (1 - Polynomial.X ^ (n + 1)) := by
  simp [qFac, Finset.prod_range_succ]

/- ### Part 2: Euler product, Partition generating function, Pentagonal & Jacobi cube identities -/

lemma qFac_coeff_eq_of_le {m n : ℕ} (h : m ≤ n) :
    (qFac n).coeff m = (qFac m).coeff m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · rw [qFac_succ, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]
      exact ih hmk
    · have hm : m = k + 1 := by omega
      subst hm; rfl

lemma qFac_coeff_eq_of_ge {m n₁ n₂ : ℕ} (h1 : m ≤ n₁) (h2 : m ≤ n₂) :
    (qFac n₁).coeff m = (qFac n₂).coeff m := by
  rw [qFac_coeff_eq_of_le h1, qFac_coeff_eq_of_le h2]

noncomputable def eulerProd : PowerSeries ℤ :=
  PowerSeries.mk fun m => (qFac m).coeff m

lemma coeff_eulerProd (m : ℕ) : eulerProd.coeff m = (qFac m).coeff m :=
  PowerSeries.coeff_mk m _

lemma coeff_eulerProd_eq_qFac {m n : ℕ} (h : m ≤ n) :
    eulerProd.coeff m = (qFac n).coeff m := by
  rw [coeff_eulerProd, qFac_coeff_eq_of_le h]

lemma constantCoeff_eulerProd : PowerSeries.constantCoeff eulerProd = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_eulerProd, qFac_zero, Polynomial.coeff_one_zero]

noncomputable def partSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.partitionNumber n : ℤ)

lemma coeff_partSeries (n : ℕ) : partSeries.coeff n = (Nat.partitionNumber n : ℤ) :=
  PowerSeries.coeff_mk n _

lemma eulerProd_mul_partSeries : eulerProd * partSeries = 1 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have : IsTopologicalRing ℤ :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  open PowerSeries.WithPiTopology in
  have hpart : Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = partSeries := by
    ext n
    simp [Nat.Partition.coeff_genFun, coeff_partSeries, Nat.partitionNumber]
  have hprod_part := Nat.Partition.hasProd_genFun (R := ℤ) (fun _ _ => (1 : ℤ))
  rw [hpart] at hprod_part
  have hprod_euler :
      HasProd (fun i : ℕ => (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) eulerProd := by
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range d) fun s hs => ?_
    have hsplit :
        ∏ i ∈ s, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) =
        (∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) *
        (∏ i ∈ s \ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
    rw [hsplit]
    have htail :
        ∀ t : Finset ℕ, (∀ i ∈ t, d ≤ i) →
        ∀ m ≤ d, (∏ i ∈ t, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff m =
          if m = 0 then 1 else 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        intro m _
        simp [PowerSeries.coeff_one]
      | insert a t ha ih =>
        intro m hm
        rw [Finset.prod_insert ha, mul_comm, mul_sub, mul_one, map_sub,
          PowerSeries.coeff_mul_X_pow']
        have had : d ≤ a := ht a (Finset.mem_insert_self a t)
        rw [if_neg (by omega), sub_zero]
        exact ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) m hm
    rw [PowerSeries.coeff_mul]
    have hsum :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
          (∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff x.1 *
          (∏ i ∈ s \ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff x.2 =
        (∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)).coeff d := by
      rw [Finset.sum_eq_single (d, 0)]
      · rw [htail (s \ Finset.range d) (fun i hi => by
          have := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range] at this; omega) 0 (Nat.zero_le d)]
        simp
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx2_ne : x.2 ≠ 0 := by intro h0; apply hne; ext <;> omega
        rw [htail (s \ Finset.range d) (fun i hi => by
          have := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range] at this; omega) x.2 (by omega),
          if_neg hx2_ne, mul_zero]
      · intro hnot
        exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d))
    rw [hsum, coeff_eulerProd]
    have hcoe : (qFac d : PowerSeries ℤ) =
        ∏ i ∈ Finset.range d, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, qFac, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [← hcoe, Polynomial.coeff_coe]
  have hmul := hprod_euler.mul hprod_part
  have hterm_one : ∀ i : ℕ,
      (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) *
        (1 + ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    ext n
    have hs := Nat.Partition.summable_genFun_term (R := ℤ) (fun _ _ => (1 : ℤ)) i
    have hgeom : ∀ m : ℕ,
        (1 + ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))).coeff m =
        if (i + 1) ∣ m then 1 else 0 := by
      intro m
      rw [map_add]
      have htsum_eq : (PowerSeries.coeff m) (∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
          ∑' j : ℕ, (PowerSeries.coeff m) ((1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) :=
        ((hs.hasSum).map (PowerSeries.coeff m) (PowerSeries.WithPiTopology.continuous_coeff ℤ m)).tsum_eq.symm
      rw [htsum_eq]
      by_cases hm0 : m = 0
      · subst hm0
        have hzero_fn : ∀ j : ℕ, (PowerSeries.coeff 0) ((1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 0 := by
          intro j
          rw [map_smul, PowerSeries.coeff_X_pow, if_neg (by positivity), smul_zero]
        simp only [hzero_fn, tsum_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_one, add_zero,
          dvd_zero, ↓reduceIte]
      · rw [PowerSeries.coeff_one, if_neg hm0, zero_add]
        by_cases hdvd : (i + 1) ∣ m
        · rcases hdvd with ⟨q, hq⟩
          have hqpos : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with rfl | hpos
            · simp at hq; omega
            · exact hpos
          rw [if_pos ⟨q, hq⟩, tsum_eq_single (q - 1)]
          · rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_pos]
            have hq1 : q - 1 + 1 = q := by omega
            rw [hq1, hq]
          · intro b hb
            rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
            intro heq
            have : b + 1 = q := mul_left_cancel₀ (Nat.succ_ne_zero i) (by linarith)
            omega
        · have hzero_fn : ∀ j : ℕ, (PowerSeries.coeff m) ((1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) = 0 := by
            intro j
            rw [map_smul, one_smul, PowerSeries.coeff_X_pow, if_neg]
            intro heq; exact hdvd ⟨j + 1, heq⟩
          simp only [if_neg hdvd, hzero_fn, tsum_zero]
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', hgeom n, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0]
      by_cases hle : i + 1 ≤ n
      · rw [if_pos hle, hgeom (n - (i + 1))]
        have hiff : (i + 1) ∣ n ↔ (i + 1) ∣ (n - (i + 1)) := by
          constructor
          · rintro ⟨q, hq⟩
            cases q with
            | zero => simp at hq; omega
            | succ q' =>
              have hmul' : (i + 1) * (q' + 1) = (i + 1) * q' + (i + 1) := by ring
              exact ⟨q', by omega⟩
          · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
        by_cases hd : (i + 1) ∣ n
        · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
        · rw [if_neg hd, if_neg (mt hiff.mpr hd), sub_self]
      · rw [if_neg hle, sub_zero]
        have hnd : ¬ (i + 1) ∣ n := fun ⟨q, hq⟩ => by
          cases q with
          | zero => simp at hq; omega
          | succ q' => nlinarith
        rw [if_neg hnd]
  have hprod_one : HasProd (fun _ : ℕ => (1 : PowerSeries ℤ)) 1 := hasProd_one
  have hmul' : HasProd (fun _ : ℕ => (1 : PowerSeries ℤ)) (eulerProd * partSeries) := by
    convert hmul using 1
    exact (funext hterm_one).symm
  exact hmul'.unique hprod_one

lemma zmod2_sq_eq_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma powerSeries_sq_zmod2 (f : PowerSeries (ZMod 2)) :
    f ^ 2 = f.expand 2 (by omega) := by
  ext n
  rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_expand]
  have hsymm :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff x.1 * f.coeff x.2 =
      if 2 ∣ n then f.coeff (n / 2) * f.coeff (n / 2) else 0 := by
    have hsplit : Finset.HasAntidiagonal.antidiagonal n =
        (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) ∪
        (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2) ∪
        (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.2 < x.1) := by
      ext x
      by_cases hx : x ∈ Finset.HasAntidiagonal.antidiagonal n
      · simp only [Finset.mem_union, Finset.mem_filter, hx, true_and, true_iff]; omega
      · simp only [Finset.mem_union, Finset.mem_filter, hx, false_and, or_self]
    have hdisj1 : Disjoint ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2))
        ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hdisj2 : Disjoint
        ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) ∪
          (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2))
        ((Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.2 < x.1)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hpair :
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.2 < x.1), f.coeff x.1 * f.coeff x.2 =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 < x.2), f.coeff x.1 * f.coeff x.2 := by
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, hx.2⟩
      · intro x₁ _ x₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
      · intro x hx; simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        exact ⟨(x.2, x.1), ⟨by omega, hx.2⟩, rfl⟩
      · intro x _; exact mul_comm _ _
    rw [add_assoc, hpair, zmod2_add_self, add_zero]
    by_cases hd : 2 ∣ n
    · rw [if_pos hd]
      have hsing : (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) = {(n / 2, n / 2)} := by
        ext x
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_singleton, Prod.ext_iff]
        rcases hd with ⟨q, rfl⟩; omega
      rw [hsing, Finset.sum_singleton]
    · rw [if_neg hd]
      have hemp : (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 = x.2) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.notMem_empty, iff_false]
        intro ⟨h1, h2⟩; exact hd ⟨x.1, by omega⟩
      rw [hemp, Finset.sum_empty]
  rw [hsymm]
  split_ifs
  · exact zmod2_sq_eq_self _
  · rfl

lemma powerSeries_pow4_zmod2 (f : PowerSeries (ZMod 2)) :
    f ^ 4 = f.expand 4 (by omega) := by
  have h1 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h1, powerSeries_sq_zmod2, powerSeries_sq_zmod2, ← PowerSeries.expand_mul]

noncomputable def eulerProd2 : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) eulerProd

noncomputable def partSeries2 : PowerSeries (ZMod 2) :=
  PowerSeries.map (Int.castRingHom (ZMod 2)) partSeries

end ScratchMod1
end
section Sec_mod4

/-
Scratch Module 4:
Modular Hecke-Faber identity for `H(z) = E₄(3z) / η(3z)^8` and mod-2 reduction
`B(ℓ, s) ≡ p((ℓ*s + 1)/24) (mod 2)` for prime `ℓ > 3`, `ℓ ∤ s`, `24 ∣ (ℓ*s + 1)`.
-/

open Finset Filter Topology ModularForm ModularGroup MatrixGroups
open Complex hiding eta
open UpperHalfPlane hiding I
open Function (Periodic)
open scoped Real

namespace ScratchMod4

/- ### Part 1: Explicit character `phi3` on `SL(2, ℤ)` factoring through `SL(2, ZMod 3)` -/

def phi3Raw (a b c d : ZMod 3) : ZMod 3 :=
  -(a + d) * c - a * b * (1 - c ^ 2)

lemma phi3Raw_mul_S (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    phi3Raw b (-a) d (-c) = phi3Raw a b c d := by
  revert a b c d hdet
  decide

lemma phi3Raw_mul_T (a b c d : ZMod 3) (hdet : a * d - b * c = 1) :
    phi3Raw a (a + b) c (c + d) = phi3Raw a b c d + 2 := by
  revert a b c d hdet
  decide

def phi3 (g : SL(2, ℤ)) : ZMod 3 :=
  phi3Raw (g 0 0 : ZMod 3) (g 0 1 : ZMod 3) (g 1 0 : ZMod 3) (g 1 1 : ZMod 3)

lemma phi3_one : phi3 1 = 0 := by
  unfold phi3 phi3Raw
  change -((1 : ZMod 3) + 1) * 0 - 1 * 0 * (1 - 0 ^ 2) = 0
  decide

lemma phi3_S : phi3 S = 0 := by
  unfold phi3 phi3Raw S
  change -((0 : ZMod 3) + 0) * 1 - 0 * (-1) * (1 - 1 ^ 2) = 0
  decide

lemma phi3_T : phi3 T = 2 := by
  unfold phi3 phi3Raw T
  change -((1 : ZMod 3) + 1) * 0 - 1 * 1 * (1 - 0 ^ 2) = 2
  decide

lemma sl2_det_mod3 (g : SL(2, ℤ)) :
    (g 0 0 : ZMod 3) * (g 1 1 : ZMod 3) - (g 0 1 : ZMod 3) * (g 1 0 : ZMod 3) = 1 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hdet
  have := congrArg (Int.cast (R := ZMod 3)) hdet
  simpa using this

lemma phi3_mul_S (g : SL(2, ℤ)) : phi3 (g * S) = phi3 g := by
  unfold phi3
  have h00 : ((g * S : SL(2, ℤ)) 0 0 : ZMod 3) = (g 0 1 : ZMod 3) := by
    change (((g.1 * S.1) 0 0 : ℤ) : ZMod 3) = (g.1 0 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  have h01 : ((g * S : SL(2, ℤ)) 0 1 : ZMod 3) = -(g 0 0 : ZMod 3) := by
    change (((g.1 * S.1) 0 1 : ℤ) : ZMod 3) = -(g.1 0 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  have h10 : ((g * S : SL(2, ℤ)) 1 0 : ZMod 3) = (g 1 1 : ZMod 3) := by
    change (((g.1 * S.1) 1 0 : ℤ) : ZMod 3) = (g.1 1 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  have h11 : ((g * S : SL(2, ℤ)) 1 1 : ZMod 3) = -(g 1 0 : ZMod 3) := by
    change (((g.1 * S.1) 1 1 : ℤ) : ZMod 3) = -(g.1 1 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, S]
  rw [h00, h01, h10, h11]
  exact phi3Raw_mul_S _ _ _ _ (sl2_det_mod3 g)

lemma phi3_mul_T (g : SL(2, ℤ)) : phi3 (g * T) = phi3 g + 2 := by
  unfold phi3
  have h00 : ((g * T : SL(2, ℤ)) 0 0 : ZMod 3) = (g 0 0 : ZMod 3) := by
    change (((g.1 * T.1) 0 0 : ℤ) : ZMod 3) = (g.1 0 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  have h01 : ((g * T : SL(2, ℤ)) 0 1 : ZMod 3) = (g 0 0 : ZMod 3) + (g 0 1 : ZMod 3) := by
    change (((g.1 * T.1) 0 1 : ℤ) : ZMod 3) = (g.1 0 0 : ZMod 3) + (g.1 0 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  have h10 : ((g * T : SL(2, ℤ)) 1 0 : ZMod 3) = (g 1 0 : ZMod 3) := by
    change (((g.1 * T.1) 1 0 : ℤ) : ZMod 3) = (g.1 1 0 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  have h11 : ((g * T : SL(2, ℤ)) 1 1 : ZMod 3) = (g 1 0 : ZMod 3) + (g 1 1 : ZMod 3) := by
    change (((g.1 * T.1) 1 1 : ℤ) : ZMod 3) = (g.1 1 0 : ZMod 3) + (g.1 1 1 : ZMod 3)
    simp [Matrix.mul_apply, Fin.sum_univ_two, T]
  rw [h00, h01, h10, h11]
  exact phi3Raw_mul_T _ _ _ _ (sl2_det_mod3 g)

lemma phi3_mul (g₁ g₂ : SL(2, ℤ)) : phi3 (g₁ * g₂) = phi3 g₁ + phi3 g₂ := by
  have hmem : g₂ ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert g₁
  refine Subgroup.closure_induction (p := fun g₂ _ => ∀ g₁ : SL(2, ℤ), phi3 (g₁ * g₂) = phi3 g₁ + phi3 g₂)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx g₁
    rcases hx with rfl | rfl
    · rw [phi3_mul_S, phi3_S, add_zero]
    · rw [phi3_mul_T, phi3_T]
  · intro g₁; rw [mul_one, phi3_one, add_zero]
  · intro x y _ _ ihx ihy g₁
    rw [← mul_assoc, ihy (g₁ * x), ihx g₁, ihy x]; ring
  · intro x _ ihx g₁
    have h1 := ihx (g₁ * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx (x⁻¹)
    rw [inv_mul_cancel, phi3_one] at h2
    have h3 : phi3 x⁻¹ = -phi3 x := eq_neg_of_add_eq_zero_left h2.symm
    rw [h3]
    linear_combination -h1

lemma phi3_eq_zero_of_diag_zero {g : SL(2, ℤ)} (h00 : (g 0 0 : ZMod 3) = 0)
    (h11 : (g 1 1 : ZMod 3) = 0) : phi3 g = 0 := by
  unfold phi3 phi3Raw
  rw [h00, h11]
  simp

/- ### Part 2: `F(w) = E₄(w) / η(w)^8` and its `SL(2, ℤ)` transformation -/

noncomputable def ζ₃ : ℂ := Complex.exp (2 * π * I / 3)

lemma ζ₃_pow_three : ζ₃ ^ 3 = 1 := by
  unfold ζ₃
  rw [← Complex.exp_nat_mul]
  have : (3 : ℕ) * (2 * π * I / 3) = 2 * π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma ζ₃_ne_zero : ζ₃ ≠ 0 := Complex.exp_ne_zero _

lemma ζ₃_inv_eq_sq : ζ₃⁻¹ = ζ₃ ^ 2 := by
  refine mul_left_cancel₀ ζ₃_ne_zero ?_
  rw [mul_inv_cancel₀ ζ₃_ne_zero, ← pow_succ', ζ₃_pow_three]

lemma ζ₃_pow_zmod3_add (a b : ZMod 3) :
    ζ₃ ^ (a + b).val = ζ₃ ^ a.val * ζ₃ ^ b.val := by
  rw [← pow_add]
  have hmod : (a + b).val = (a.val + b.val) % 3 := ZMod.val_add a b
  rw [hmod]
  have hdiv : a.val + b.val = 3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3 :=
    (Nat.div_add_mod _ 3).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, ζ₃_pow_three, one_pow, one_mul]

lemma ζ₃_pow_mod3 (n : ℕ) : ζ₃ ^ n = ζ₃ ^ (n % 3) := by
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, ζ₃_pow_three, one_pow, one_mul]

lemma ζ₃_zpow_mod3 (m : ℤ) : ζ₃ ^ m = ζ₃ ^ ((m : ZMod 3).val) := by
  have h3 : ((3 : ℕ) : ℤ) ∣ m - ((m : ZMod 3).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases h3 with ⟨q, hq⟩
  have hm : m = 3 * q + ((m : ZMod 3).val : ℤ) := by push_cast at hq; linarith
  conv_lhs => rw [hm]
  rw [zpow_add₀ ζ₃_ne_zero, _root_.zpow_mul, zpow_ofNat, ζ₃_pow_three, _root_.one_zpow, one_mul, zpow_natCast]

noncomputable def F_fn (w : ℍ) : ℂ := E₄ w / eta w ^ 8

lemma F_fn_T (w : ℍ) : F_fn (T • w) = ζ₃ ^ (2 : ℕ) * F_fn w := by
  unfold F_fn
  have hE : E₄ (T • w) = E₄ w := by
    rw [modular_T_smul]
    have h1 := SlashInvariantFormClass.eq_cuspFunction E₄ ((1 : ℝ) +ᵥ w) one_mem_strictPeriods_SL one_ne_zero
    have h2 := SlashInvariantFormClass.eq_cuspFunction E₄ w one_mem_strictPeriods_SL one_ne_zero
    rw [← h1, ← h2]
    congr 1
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one, div_one, mul_add, mul_one]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have heta : eta (T • w : ℍ) ^ 8 = ζ₃ * eta w ^ 8 := by
    rw [modular_T_smul]
    unfold eta
    have hq : Periodic.qParam 24 ((1 : ℝ) +ᵥ w : ℍ) = Complex.exp (2 * π * I / 24) * Periodic.qParam 24 w := by
      simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hprod : ∏' n, (1 - eta_q n ((1 : ℝ) +ᵥ w : ℍ)) = ∏' n, (1 - eta_q n w) := by
      refine tprod_congr fun n => ?_
      congr 1
      rw [eta_q_eq_pow, eta_q_eq_pow]
      congr 1
      simp only [UpperHalfPlane.coe_vadd, ofReal_one, mul_add, mul_one]
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    rw [hq, hprod, mul_assoc, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    unfold ζ₃
    congr 1; push_cast; ring
  rw [hE, heta, ← ζ₃_inv_eq_sq]
  field_simp [ζ₃_ne_zero, eta_ne_zero w.2]

lemma F_fn_S (w : ℍ) : F_fn (S • w) = F_fn w := by
  unfold F_fn
  have hE : E₄ (S • w) = (w : ℂ) ^ 4 * E₄ w := by
    have h := congrFun (E₄.slash_action_eq' _ ⟨S, rfl⟩) w
    change ((⇑E₄ ∣[(4 : ℤ)] S) w) = E₄ w at h
    rw [SL_slash_apply, ModularGroup.denom_S, _root_.zpow_neg, zpow_ofNat] at h
    have hw : ((w : ℂ) ^ 4) ≠ 0 := pow_ne_zero 4 w.ne_zero
    calc
      E₄ (S • w) = (E₄ (S • w) * ((w : ℂ) ^ 4)⁻¹) * (w : ℂ) ^ 4 := by
        rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
      _ = E₄ w * (w : ℂ) ^ 4 := by rw [h]
      _ = (w : ℂ) ^ 4 * E₄ w := mul_comm _ _
  have heta : eta (S • w : ℍ) ^ 8 = (w : ℂ) ^ 4 * eta w ^ 8 := by
    have hS_coe : ((S • w : ℍ) : ℂ) = -1 / (w : ℂ) := by
      rw [modular_S_smul]; simp [neg_div, one_div]
    rw [hS_coe]
    have htr := eta_comp_eq_csqrt_I_inv w.2
    simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at htr
    rw [htr, mul_pow, mul_pow, inv_pow]
    have hsqrt8 : ∀ {z : ℂ}, z ≠ 0 → Complex.sqrt z ^ 8 = z ^ 4 := by
      intro z hz
      rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
      rw [show (8 : ℕ) * (Complex.log z / 2) = (4 : ℕ) * Complex.log z by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_log hz]
    have hI8 : Complex.sqrt I ^ 8 = 1 := by
      rw [hsqrt8 I_ne_zero, Complex.I_pow_four]
    have hw8 : Complex.sqrt (w : ℂ) ^ 8 = (w : ℂ) ^ 4 := hsqrt8 w.ne_zero
    rw [hI8, hw8, inv_one, one_mul]
  rw [hE, heta]
  have hw4 : (w : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 w.ne_zero
  field_simp [w.ne_zero, hw4, eta_ne_zero w.2]

lemma F_fn_SL2Z (g : SL(2, ℤ)) (w : ℍ) : F_fn (g • w) = ζ₃ ^ (phi3 g).val * F_fn w := by
  have hmem : g ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  revert w
  refine Subgroup.closure_induction (p := fun g _ => ∀ w : ℍ, F_fn (g • w) = ζ₃ ^ (phi3 g).val * F_fn w)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx w
    rcases hx with rfl | rfl
    · rw [phi3_S, ZMod.val_zero, pow_zero, one_mul, F_fn_S]
    · rw [phi3_T]; exact F_fn_T w
  · intro w; rw [one_smul, phi3_one, ZMod.val_zero, pow_zero, one_mul]
  · intro x y _ _ ihx ihy w
    rw [mul_smul, ihx (y • w), ihy w, phi3_mul, ζ₃_pow_zmod3_add]; ring
  · intro x _ ihx w
    have h1 := ihx (x⁻¹ • w)
    rw [smul_inv_smul] at h1
    have hinv : phi3 x + phi3 x⁻¹ = 0 := by rw [← phi3_mul, mul_inv_cancel, phi3_one]
    have hprod : ζ₃ ^ (phi3 x⁻¹).val * ζ₃ ^ (phi3 x).val = 1 := by
      rw [← ζ₃_pow_zmod3_add, add_comm, hinv, ZMod.val_zero, pow_zero]
    calc
      F_fn (x⁻¹ • w)
        = (ζ₃ ^ (phi3 x⁻¹).val * ζ₃ ^ (phi3 x).val) * F_fn (x⁻¹ • w) := by rw [hprod, one_mul]
      _ = ζ₃ ^ (phi3 x⁻¹).val * (ζ₃ ^ (phi3 x).val * F_fn (x⁻¹ • w)) := by ring
      _ = ζ₃ ^ (phi3 x⁻¹).val * F_fn w := by rw [← h1]

lemma F_fn_add_int (m : ℤ) (w : ℍ) : F_fn ((m : ℝ) +ᵥ w) = ζ₃ ^ (-m) * F_fn w := by
  have hTm : (T ^ m) • w = (m : ℝ) +ᵥ w := modular_T_zpow_smul w m
  rw [← hTm, F_fn_SL2Z]
  have hphi_Tm : phi3 (T ^ m) = -(m : ZMod 3) := by
    have hpow : ∀ n : ℕ, phi3 (T ^ n) = (n : ZMod 3) * 2 := by
      intro n
      induction n with
      | zero => simp [phi3_one]
      | succ k ih => rw [pow_succ, phi3_mul, ih, phi3_T]; push_cast; ring
    have h2eq : (2 : ZMod 3) = -1 := by decide
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, hpow, h2eq]; simp
    | negSucc n =>
      rw [zpow_negSucc]
      have hinv : phi3 ((T ^ (n + 1))⁻¹) = -phi3 (T ^ (n + 1)) := by
        have := phi3_mul (T ^ (n + 1)) (T ^ (n + 1))⁻¹
        rw [mul_inv_cancel, phi3_one] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      rw [hinv, hpow, h2eq]
      push_cast; ring
  rw [hphi_Tm, ζ₃_zpow_mod3]
  congr 2; simp

lemma F_fn_differentiableAt {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (F_fn ∘ UpperHalfPlane.ofComplex) z := by
  have hE : DifferentiableAt ℂ (E₄ ∘ UpperHalfPlane.ofComplex) z := by
    have h := (UpperHalfPlane.mdifferentiable_iff.mp E₄.holo') z hz
    exact h.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have heta : DifferentiableAt ℂ (fun x => eta x ^ 8) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8
  have hdiv := hE.div heta (pow_ne_zero 8 (eta_ne_zero hz))
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [F_fn, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

/- ### Part 3: Hecke sum `G_ℓ(w) = F(ℓ*w) + ∑_{k=0}^{ℓ-1} F((w + 3k)/ℓ)` and its `S, T` invariance -/

noncomputable def mulNatH (ℓ : ℕ) (hℓ : 0 < ℓ) (w : ℍ) : ℍ :=
  ⟨(ℓ : ℂ) * (w : ℂ), by
    have := w.im_pos
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]; positivity⟩

noncomputable def divAddH (ℓ : ℕ) (hℓ : 0 < ℓ) (k : ℕ) (w : ℍ) : ℍ :=
  ⟨((w : ℂ) + (3 * k : ℂ)) / (ℓ : ℂ), by
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have : (((w : ℂ) + (3 * k : ℂ)) / (ℓ : ℂ)).im = w.im / (ℓ : ℝ) := by
      rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by simp, div_ofReal_im]
      simp
    rw [this]; positivity⟩

noncomputable def G_ell (ℓ : ℕ) (hℓ : 0 < ℓ) (w : ℍ) : ℂ :=
  F_fn (mulNatH ℓ hℓ w) + ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ k w)

lemma G_ell_T {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (w : ℍ) :
    G_ell ℓ hℓ.pos (T • w) = ζ₃ ^ (-(ℓ : ℤ)) * G_ell ℓ hℓ.pos w := by
  unfold G_ell
  rw [mul_add]
  congr 1
  · have h1 : mulNatH ℓ hℓ.pos (T • w) = ((ℓ : ℤ) : ℝ) +ᵥ mulNatH ℓ hℓ.pos w := by
      ext
      change (ℓ : ℂ) * ((T • w : ℍ) : ℂ) = (((ℓ : ℤ) : ℝ) +ᵥ mulNatH ℓ hℓ.pos w : ℍ)
      rw [modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]
      simp [mulNatH, mul_add]
    rw [h1, F_fn_add_int]
  · -- Bijection on k ∈ range ℓ: 3*k + 1 = 3*k' + m*ℓ
    have hcop : Nat.Coprime 3 ℓ := by
      rw [Nat.coprime_comm]
      exact hℓ.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by norm_num) hd; omega
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have h3unit : (3 : ZMod ℓ) ≠ 0 := by
      intro h0
      have : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h0
      have := Nat.le_of_dvd (by norm_num) this; omega
    let step : ℕ → ℕ := fun k => (((3 : ZMod ℓ)⁻¹ * ((3 * k + 1 : ℕ) : ZMod ℓ)).val)
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => step k) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt _)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      have hz : ((3 : ZMod ℓ)⁻¹ * ((3 * k₁ + 1 : ℕ) : ZMod ℓ)) =
          ((3 : ZMod ℓ)⁻¹ * ((3 * k₂ + 1 : ℕ) : ZMod ℓ)) := by
        exact (ZMod.val_injective ℓ) heq
      have hz2 : ((3 * k₁ + 1 : ℕ) : ZMod ℓ) = ((3 * k₂ + 1 : ℕ) : ZMod ℓ) :=
        mul_left_cancel₀ (inv_ne_zero h3unit) hz
      push_cast at hz2
      have hz3 : (3 : ZMod ℓ) * (k₁ : ZMod ℓ) = (3 : ZMod ℓ) * (k₂ : ZMod ℓ) := by linear_combination hz2
      have hz4 : (k₁ : ZMod ℓ) = (k₂ : ZMod ℓ) := mul_left_cancel₀ h3unit hz3
      have hmod := (ZMod.natCast_eq_natCast_iff' k₁ k₂ ℓ).mp hz4
      rwa [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
    · intro k' hk'
      rw [Finset.mem_range] at hk'
      set k : ℕ := (((3 : ZMod ℓ)⁻¹ * ((3 * k' : ℕ) - 1 : ZMod ℓ)).val)
      refine ⟨k, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      dsimp only [step]
      have h1 : ((3 * k + 1 : ℕ) : ZMod ℓ) = (3 * k' : ZMod ℓ) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ h3unit, one_mul]
        push_cast; ring
      rw [h1]
      have h2 : (3 : ZMod ℓ)⁻¹ * (3 * (k' : ZMod ℓ)) = (k' : ZMod ℓ) := by
        rw [← mul_assoc, inv_mul_cancel₀ h3unit, one_mul]
      rw [h2, ZMod.val_natCast_of_lt hk']
    · intro k hk
      set k' := step k
      have hcong : ((3 * k' : ℕ) : ZMod ℓ) = ((3 * k + 1 : ℕ) : ZMod ℓ) := by
        dsimp only [k', step]
        push_cast
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ h3unit, one_mul]
      have hdvd : (ℓ : ℤ) ∣ (3 * (k : ℤ) + 1) - 3 * (k' : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have : (3 : ZMod ℓ) * (k' : ZMod ℓ) = (3 : ZMod ℓ) * (k : ZMod ℓ) + 1 := by
          simpa using hcong
        linear_combination -this
      rcases hdvd with ⟨m, hm⟩
      have hshift : divAddH ℓ hℓ.pos k (T • w) = (m : ℝ) +ᵥ divAddH ℓ hℓ.pos k' w := by
        ext
        change (((T • w : ℍ) : ℂ) + 3 * (k : ℂ)) / (ℓ : ℂ) = (((m : ℝ) +ᵥ divAddH ℓ hℓ.pos k' w : ℍ) : ℂ)
        rw [modular_T_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd]
        simp only [divAddH, ofReal_one, ofReal_intCast, UpperHalfPlane.coe_mk]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hmC : 3 * (k : ℂ) + 1 - 3 * (k' : ℂ) = (ℓ : ℂ) * (m : ℂ) := by exact_mod_cast hm
        field_simp [hℓC]
        linear_combination hmC
      rw [hshift, F_fn_add_int]
      -- Show m ≡ ℓ (mod 3), hence ζ₃ ^ (-m) = ζ₃ ^ (-ℓ)
      have hm_mod3 : (m : ZMod 3) = (ℓ : ZMod 3) := by
        have h1 : ((ℓ : ℤ) * m : ZMod 3) = 1 := by
          have := congrArg (Int.cast (R := ZMod 3)) hm
          have h30 : (3 : ZMod 3) = 0 := by decide
          simpa [h30] using this.symm
        have hℓ_ne0 : (ℓ : ZMod 3) ≠ 0 := by
          intro h0
          have : 3 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ 3).mp h0
          rcases (Nat.dvd_prime hℓ).mp this with h | h <;> omega
        have hℓ_sq : (ℓ : ZMod 3) * (ℓ : ZMod 3) = 1 := by
          generalize h : (ℓ : ZMod 3) = x
          rw [h] at hℓ_ne0
          fin_cases x
          · exact (hℓ_ne0 rfl).elim
          · decide
          · decide
        calc
          (m : ZMod 3) = ((ℓ : ZMod 3) * (ℓ : ZMod 3)) * (m : ZMod 3) := by rw [hℓ_sq, one_mul]
          _ = (ℓ : ZMod 3) * ((ℓ : ZMod 3) * (m : ZMod 3)) := by ring
          _ = (ℓ : ZMod 3) * 1 := by rw [show (ℓ : ZMod 3) * (m : ZMod 3) = ((ℓ : ℤ) * m : ZMod 3) by push_cast; rfl, h1]
          _ = (ℓ : ZMod 3) := mul_one _
      rw [ζ₃_zpow_mod3 (-m), ζ₃_zpow_mod3 (-(ℓ : ℤ))]
      congr 2
      push_cast; rw [hm_mod3]

lemma G_ell_S {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (w : ℍ) :
    G_ell ℓ hℓ.pos (S • w) = G_ell ℓ hℓ.pos w := by
  unfold G_ell
  have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr hℓ.pos
  have hsplit : ∀ u : ℍ,
      F_fn (mulNatH ℓ hℓ.pos u) + ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k u) =
      (F_fn (mulNatH ℓ hℓ.pos u) + F_fn (divAddH ℓ hℓ.pos 0 u)) +
      ∑ k ∈ (Finset.range ℓ).erase 0, F_fn (divAddH ℓ hℓ.pos k u) := by
    intro u
    rw [← Finset.add_sum_erase _ _ h0_mem]; ring
  rw [hsplit (S • w), hsplit w]
  -- First pair: mulNatH ℓ (S • w) = S • (divAddH ℓ 0 w), and divAddH ℓ 0 (S • w) = S • (mulNatH ℓ w)
  have hswap1 : mulNatH ℓ hℓ.pos (S • w) = S • divAddH ℓ hℓ.pos 0 w := by
    ext
    simp only [mulNatH, divAddH, modular_S_smul, Nat.cast_zero, mul_zero, add_zero,
      UpperHalfPlane.coe_mk]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp [hℓC, w.ne_zero]
  have hswap2 : divAddH ℓ hℓ.pos 0 (S • w) = S • mulNatH ℓ hℓ.pos w := by
    ext
    simp only [mulNatH, divAddH, modular_S_smul, Nat.cast_zero, mul_zero, add_zero,
      UpperHalfPlane.coe_mk]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    field_simp [hℓC, w.ne_zero]
  have hpair0 : F_fn (mulNatH ℓ hℓ.pos (S • w)) + F_fn (divAddH ℓ hℓ.pos 0 (S • w)) =
      F_fn (mulNatH ℓ hℓ.pos w) + F_fn (divAddH ℓ hℓ.pos 0 w) := by
    rw [hswap1, hswap2, F_fn_S, F_fn_S, add_comm]
  rw [hpair0]
  congr 1
  -- Bijection on {1, ..., ℓ - 1}: (3*k)*(3*k') ≡ -1 (mod ℓ)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h3unit : (3 : ZMod ℓ) ≠ 0 := by
    intro h0
    have : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h0
    have := Nat.le_of_dvd (by norm_num) this; omega
  let partner : ℕ → ℕ := fun k => (-(9 * (k : ZMod ℓ))⁻¹).val
  have hpartner_mem : ∀ k ∈ (Finset.range ℓ).erase 0, partner k ∈ (Finset.range ℓ).erase 0 := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_range] at hk ⊢
    refine ⟨?_, ZMod.val_lt _⟩
    intro hval0
    have hz : -(9 * (k : ZMod ℓ))⁻¹ = 0 := by
      have := (ZMod.val_eq_zero _).mp hval0; exact this
    have hk_ne : (k : ZMod ℓ) ≠ 0 := by
      intro h0
      have : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
      have := Nat.le_of_dvd (by omega) this; omega
    have h9_ne : (9 : ZMod ℓ) ≠ 0 := by
      rw [show (9 : ZMod ℓ) = 3 * 3 by norm_num]
      exact mul_ne_zero h3unit h3unit
    have hne0 : -(9 * (k : ZMod ℓ))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero h9_ne hk_ne))
    exact hne0 hz
  have hpartner_invol : ∀ k ∈ (Finset.range ℓ).erase 0, partner (partner k) = k := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_range] at hk
    have hk_ne : (k : ZMod ℓ) ≠ 0 := by
      intro h0; have : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
      have := Nat.le_of_dvd (by omega) this; omega
    have h9_ne : (9 : ZMod ℓ) ≠ 0 := by
      rw [show (9 : ZMod ℓ) = 3 * 3 by norm_num]; exact mul_ne_zero h3unit h3unit
    dsimp only [partner]
    rw [ZMod.natCast_zmod_val]
    have heq : -(9 * -(9 * (k : ZMod ℓ))⁻¹)⁻¹ = (k : ZMod ℓ) := by
      field_simp [h9_ne, hk_ne]
    rw [heq, ZMod.val_natCast_of_lt hk.2]
  refine Finset.sum_bij (fun k _ => partner k) hpartner_mem
    (fun k₁ hk₁ k₂ hk₂ heq => by rw [← hpartner_invol k₁ hk₁, ← hpartner_invol k₂ hk₂, heq])
    (fun k' hk' => ⟨partner k', hpartner_mem k' hk', hpartner_invol k' hk'⟩) ?_
  intro k hk
  set k' := partner k
  rw [Finset.mem_erase, Finset.mem_range] at hk
  have hk_ne : (k : ZMod ℓ) ≠ 0 := by
    intro h0; have : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp h0
    have := Nat.le_of_dvd (by omega) this; omega
  have h9_ne : (9 : ZMod ℓ) ≠ 0 := by
    rw [show (9 : ZMod ℓ) = 3 * 3 by norm_num]; exact mul_ne_zero h3unit h3unit
  have hcong : ((9 * k * k' + 1 : ℕ) : ZMod ℓ) = 0 := by
    dsimp only [k', partner]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp [h9_ne, hk_ne]
    ring
  have hdvd : ℓ ∣ 9 * k * k' + 1 := (ZMod.natCast_eq_zero_iff _ ℓ).mp hcong
  rcases hdvd with ⟨c, hc⟩
  let γ : SL(2, ℤ) := ⟨!![(3 * k : ℤ), -(c : ℤ); (ℓ : ℤ), -(3 * k' : ℤ)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcZ : 9 * (k : ℤ) * (k' : ℤ) + 1 = (ℓ : ℤ) * (c : ℤ) := by exact_mod_cast hc
    linarith⟩
  have hγ_act : divAddH ℓ hℓ.pos k (S • w) = γ • divAddH ℓ hℓ.pos k' w := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [divAddH, modular_S_smul, γ, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast,
      Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
      ofReal_mul, ofReal_neg, ofReal_ofNat, ofReal_natCast]
    have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
    have hcC : 9 * (k : ℂ) * (k' : ℂ) + 1 = (ℓ : ℂ) * (c : ℂ) := by exact_mod_cast hc
    have hden_ne : (ℓ : ℂ) * (((w : ℂ) + 3 * (k' : ℂ)) / (ℓ : ℂ)) + -(3 * (k' : ℂ)) ≠ 0 := by
      have : (ℓ : ℂ) * (((w : ℂ) + 3 * (k' : ℂ)) / (ℓ : ℂ)) + -(3 * (k' : ℂ)) = (w : ℂ) := by
        field_simp [hℓC]; ring
      rw [this]; exact w.ne_zero
    field_simp [hℓC, w.ne_zero, hden_ne]
    linear_combination -(w : ℂ) * hcC
  have hφ0 : phi3 γ = 0 := by
    apply phi3_eq_zero_of_diag_zero
    · change ((3 * (k : ℤ) : ℤ) : ZMod 3) = 0
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
    · change ((-(3 * (k' : ℤ)) : ℤ) : ZMod 3) = 0
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul, neg_zero]
  rw [hγ_act, F_fn_SL2Z, hφ0, ZMod.val_zero, pow_zero, one_mul]

/- ### Part 4: Holomorphic q-expansion of `tildeH_fn`, Integer Faber polynomials `P_H`, and `D ≡ 0` -/

noncomputable def E4_ser : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℤ)

lemma E4_qExpansion_eq (m : ℕ) :
    (qExpansion 1 (E₄ : ℍ → ℂ)).coeff m = (E4_ser.coeff m : ℂ) := by
  have h4 := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ m
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  rw [E4_ser, PowerSeries.coeff_mk]
  change (qExpansion 1 (E (by norm_num : 3 ≤ 4))).coeff m = _
  rw [h4, hb4]
  split_ifs
  · simp
  · push_cast; norm_num

/-- Helper: Taylor power series of a holomorphic function on the unit ball. -/
noncomputable def taylorPS (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m => ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0

lemma taylorPS_coeff (f : ℂ → ℂ) (m : ℕ) :
    (taylorPS f).coeff m = ((m.factorial : ℂ))⁻¹ * iteratedDeriv m f 0 :=
  PowerSeries.coeff_mk m _

lemma taylorPS_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ => (taylorPS f).coeff m * q ^ m) (f q) := by
  have h := hasSum_taylorSeries_on_ball hf (show q ∈ Metric.ball 0 1 by simpa using hq)
  refine h.congr_fun fun m => ?_
  rw [taylorPS_coeff, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

lemma taylorPS_mul {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    taylorPS (fun q => f q * g q) = taylorPS f * taylorPS g := by
  have hfC : ContDiffAt ℂ ⊤ f 0 :=
    (hf.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
  have hgC : ContDiffAt ℂ ⊤ g 0 :=
    (hg.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
  ext n
  rw [taylorPS_coeff, PowerSeries.coeff_mul]
  have hleib := iteratedDeriv_mul (n := n) (hfC.of_le le_top) (hgC.of_le le_top)
  change ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (f * g) 0 = _
  rw [hleib, Finset.mul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (taylorPS f).coeff i * (taylorPS g).coeff j) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [taylorPS_coeff, taylorPS_coeff]
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hnf, hkf, hnkf]
  linear_combination iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0 * hch

lemma taylorPS_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorPS (fun q => f q ^ k) = (taylorPS f) ^ k := by
  induction k with
  | zero =>
    ext m
    simp only [pow_zero, taylorPS_coeff, PowerSeries.coeff_one]
    cases m with
    | zero => simp
    | succ m' => simp [iteratedDeriv_const]
  | succ k ih =>
    simp_rw [pow_succ]
    rw [taylorPS_mul (hf.fun_pow k) hf, ih]

lemma hasFPowerSeriesOnBall_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun m : ℕ => c m * q ^ m) (f q)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, mul_comm] using
        (hc (r : ℂ) (by simpa using hr)).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hc y hy

lemma taylorPS_eq_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hc : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun m : ℕ => c m * q ^ m) (f q)) (m : ℕ) :
    (taylorPS f).coeff m = c m := by
  have h1 := hasFPowerSeriesOnBall_of_hasSum hc
  have h2 := hasFPowerSeriesOnBall_of_hasSum (fun q hq => taylorPS_hasSum hf hq)
  have heq := h2.hasFPowerSeriesAt.eq_formalMultilinearSeries h1.hasFPowerSeriesAt
  simpa using congrArg (FormalMultilinearSeries.coeff · m) heq

lemma taylorPS_comp_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {k : ℕ} (hk : k ≠ 0) :
    taylorPS (fun q => f (q ^ k)) = (taylorPS f).expand k hk := by
  have hdiff : DifferentiableOn ℂ (fun q => f (q ^ k)) (Metric.ball 0 1) := by
    refine hf.comp (differentiable_pow k).differentiableOn fun q hq => ?_
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg q) hq hk
  ext m
  rw [taylorPS_eq_of_hasSum hdiff (c := fun n => ((taylorPS f).expand k hk).coeff n)]
  intro q hq
  have hqk : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk
  have hs := taylorPS_hasSum hf hqk
  have hcomp := (hasSum_iff_hasSum_of_ne_zero_bij
    (f := fun n : ℕ => ((taylorPS f).expand k hk).coeff n * q ^ n)
    (g := fun n : ℕ => (taylorPS f).coeff n * (q ^ k) ^ n)
    (i := fun x => k * x.1)
    (fun a b h => Subtype.ext (mul_left_cancel₀ hk h)) ?_ ?_).mpr hs
  · exact hcomp
  · intro n hn
    have hdvd : k ∣ n := by
      by_contra hnot
      apply hn
      dsimp only
      rw [PowerSeries.coeff_expand, if_neg hnot, zero_mul]
    rcases hdvd with ⟨q', rfl⟩
    have hq'_supp : q' ∈ Function.support (fun n : ℕ => (taylorPS f).coeff n * (q ^ k) ^ n) := by
      intro h0
      apply hn
      dsimp only at h0 ⊢
      rw [PowerSeries.coeff_expand_mul, pow_mul]
      exact h0
    exact ⟨⟨q', hq'_supp⟩, rfl⟩
  · intro x
    rw [PowerSeries.coeff_expand_mul, pow_mul]

lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {p : Filter ι} [p.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hdiff : ∀ᶠ i in p, DifferentiableOn ℂ (F i) U)
    (htend : TendstoLocallyUniformlyOn F f p U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (F i)) (iteratedDeriv k f) p U := by
  have hdiff_iter : ∀ n (g : ℂ → ℂ), DifferentiableOn ℂ g U → DifferentiableOn ℂ (iteratedDeriv n g) U := by
    intro n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih => intro g hg; simpa only [iteratedDeriv_succ] using (ih g hg).deriv hU
  induction k with
  | zero => simpa using htend
  | succ k ih =>
    have hdiff_k : ∀ᶠ i in p, DifferentiableOn ℂ (iteratedDeriv k (F i)) U := by
      filter_upwards [hdiff] with i hi
      exact hdiff_iter k (F i) hi
    have hder := ih.deriv hdiff_k hU
    simpa only [Function.comp_def, iteratedDeriv_succ] using hder

section ModularHeckeFaber

noncomputable def etaProdFn (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))

lemma etaProdFn_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : etaProdFn q ≠ 0 := by
  unfold etaProdFn
  have h := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1)) ?_ ?_
  · simpa only [sub_eq_add_neg] using h
  · intro n
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    intro h0
    have heq : q ^ (n + 1) = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  · simpa [norm_neg, norm_pow] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)

lemma taylorPS_etaProdFn
    (qFac : ℕ → Polynomial ℤ) (eulerProd : PowerSeries ℤ)
    (hqFac_def : ∀ n, qFac n = ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1)))
    (heuler_qFac : ∀ {m n : ℕ}, m ≤ n → eulerProd.coeff m = (qFac n).coeff m) :
    taylorPS etaProdFn = PowerSeries.map (Int.castRingHom ℂ) eulerProd := by
  have hlu_range : TendstoLocallyUniformlyOn
      (fun N : ℕ => fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) etaProdFn atTop (Metric.ball 0 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  ext m
  rw [taylorPS_coeff, PowerSeries.coeff_map, Int.coe_castRingHom]
  have hder := tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball
    (Filter.Eventually.of_forall fun N =>
      (Differentiable.fun_finsetProd fun _ _ => by fun_prop).differentiableOn)
    hlu_range m
  have hpt : Tendsto (fun N : ℕ => iteratedDeriv m (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) 0)
      atTop (𝓝 (iteratedDeriv m etaProdFn 0)) :=
    hder.tendsto_at (Metric.mem_ball_self one_pos)
  have hev : ∀ N ≥ m,
      iteratedDeriv m (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) 0 =
      (m.factorial : ℂ) * (eulerProd.coeff m : ℂ) := by
    intro N hN
    have hpoly : (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) =
        fun q : ℂ => ((qFac N).map (Int.castRingHom ℂ)).eval q := by
      ext q
      rw [hqFac_def N, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    rw [hpoly]
    have hev_deriv : iteratedDeriv m (fun q : ℂ => ((qFac N).map (Int.castRingHom ℂ)).eval q) 0 =
        (m.factorial : ℂ) * (((qFac N).map (Int.castRingHom ℂ)).coeff m) := by
      -- Standard Taylor formula for polynomials at 0
      set P : Polynomial ℂ := (qFac N).map (Int.castRingHom ℂ)
      have hP_hasSum : ∀ q : ℂ, ‖q‖ < 1 →
          HasSum (fun k : ℕ => P.coeff k * q ^ k) (P.eval q) := by
        intro q _
        have hfin : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * q ^ k = P.eval q := by
          rw [Polynomial.eval_eq_sum_range]
        rw [← hfin]
        refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      have hcoef := taylorPS_eq_of_hasSum (f := fun q => P.eval q) (c := fun k => P.coeff k)
        P.differentiable.differentiableOn hP_hasSum m
      rw [taylorPS_coeff] at hcoef
      have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      calc
        iteratedDeriv m (fun q : ℂ => P.eval q) 0
          = (m.factorial : ℂ) * ((m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun q : ℂ => P.eval q) 0) := by
              field_simp [hmf]
        _ = (m.factorial : ℂ) * P.coeff m := by rw [hcoef]
    rw [hev_deriv, Polynomial.coeff_map, Int.coe_castRingHom, ← heuler_qFac hN]
  have hconst : Tendsto (fun N : ℕ => iteratedDeriv m (fun q : ℂ => ∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) 0)
      atTop (𝓝 ((m.factorial : ℂ) * (eulerProd.coeff m : ℂ))) :=
    tendsto_atTop_of_eventually_const hev
  have heq := tendsto_nhds_unique hpt hconst
  rw [heq]
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hmf]

noncomputable def tildeH_fn (q : ℂ) : ℂ :=
  cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3) / (etaProdFn (q ^ 3)) ^ 8

noncomputable def tildeH_ser (partSeries : PowerSeries ℤ) : PowerSeries ℤ :=
  (E4_ser * partSeries ^ 8).expand 3 (by omega)

lemma tildeH_fn_differentiableOn :
    DifferentiableOn ℂ tildeH_fn (Metric.ball 0 1) := by
  unfold tildeH_fn
  have hq3 : Set.MapsTo (fun q : ℂ => q ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE4_diff : DifferentiableOn ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) (Metric.ball 0 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hnum : DifferentiableOn ℂ (fun q : ℂ => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) (Metric.ball 0 1) :=
    hE4_diff.comp (differentiable_pow 3).differentiableOn hq3
  have hden : DifferentiableOn ℂ (fun q : ℂ => (etaProdFn (q ^ 3)) ^ 8) (Metric.ball 0 1) :=
    (differentiableOn_tprod_one_sub_pow.comp (differentiable_pow 3).differentiableOn hq3).pow 8
  exact hnum.div hden fun q hq => pow_ne_zero 8 (etaProdFn_ne_zero (by simpa using hq3 hq))

lemma taylorPS_tildeH_fn
    (qFac : ℕ → Polynomial ℤ) (eulerProd partSeries : PowerSeries ℤ)
    (hqFac_def : ∀ n, qFac n = ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1)))
    (heuler_qFac : ∀ {m n : ℕ}, m ≤ n → eulerProd.coeff m = (qFac n).coeff m)
    (heuler_mul_part : eulerProd * partSeries = 1) :
    taylorPS tildeH_fn = PowerSeries.map (Int.castRingHom ℂ) (tildeH_ser partSeries) := by
  have hq3 : Set.MapsTo (fun q : ℂ => q ^ 3) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro q hq
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE4_diff : DifferentiableOn ℂ (cuspFunction 1 (E₄ : ℍ → ℂ)) (Metric.ball 0 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction E₄ one_pos one_mem_strictPeriods_SL
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hden_diff : DifferentiableOn ℂ (fun q : ℂ => (etaProdFn (q ^ 3)) ^ 8) (Metric.ball 0 1) :=
    (differentiableOn_tprod_one_sub_pow.comp (differentiable_pow 3).differentiableOn hq3).pow 8
  have hprod_eq : Set.EqOn (fun q => tildeH_fn q * (etaProdFn (q ^ 3)) ^ 8)
      (fun q => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) (Metric.ball 0 1) := by
    intro q hq
    unfold tildeH_fn
    exact div_mul_cancel₀ _ (pow_ne_zero 8 (etaProdFn_ne_zero (by simpa using hq3 hq)))
  have htaylor_eq : taylorPS (fun q => tildeH_fn q * (etaProdFn (q ^ 3)) ^ 8) =
      taylorPS (fun q => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) := by
    ext m
    rw [taylorPS_coeff, taylorPS_coeff]
    congr 1
    exact Filter.EventuallyEq.iteratedDeriv_eq m
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)) hprod_eq)
  rw [taylorPS_mul tildeH_fn_differentiableOn hden_diff] at htaylor_eq
  -- Identify taylorPS of denominator and numerator
  have htaylor_E4 : taylorPS (cuspFunction 1 (E₄ : ℍ → ℂ)) =
      PowerSeries.map (Int.castRingHom ℂ) E4_ser := by
    ext m
    simp only [taylorPS_coeff, PowerSeries.coeff_map, Int.coe_castRingHom, ← E4_qExpansion_eq,
      UpperHalfPlane.qExpansion_coeff]
  have htaylor_num : taylorPS (fun q => cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3)) =
      (PowerSeries.map (Int.castRingHom ℂ) E4_ser).expand 3 (by omega) := by
    rw [taylorPS_comp_pow hE4_diff (by omega), htaylor_E4]
  have htaylor_den : taylorPS (fun q => (etaProdFn (q ^ 3)) ^ 8) =
      ((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8 := by
    have heta : DifferentiableOn ℂ etaProdFn (Metric.ball 0 1) := differentiableOn_tprod_one_sub_pow
    have heta3 : DifferentiableOn ℂ (fun q : ℂ => etaProdFn (q ^ 3)) (Metric.ball 0 1) :=
      heta.comp (differentiable_pow 3).differentiableOn hq3
    rw [taylorPS_pow heta3 8,
      taylorPS_comp_pow heta (by omega),
      taylorPS_etaProdFn qFac eulerProd hqFac_def heuler_qFac]
  rw [htaylor_num, htaylor_den] at htaylor_eq
  -- Multiply by ((map partSeries).expand 3)^8
  have hinv : ((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8 *
      ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8 = 1 := by
    rw [← mul_pow, ← map_mul, ← map_mul, heuler_mul_part, map_one, map_one, one_pow]
  calc
    taylorPS tildeH_fn
      = taylorPS tildeH_fn * (((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8 *
          ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8) := by
          rw [hinv, mul_one]
    _ = (taylorPS tildeH_fn * ((PowerSeries.map (Int.castRingHom ℂ) eulerProd).expand 3 (by omega)) ^ 8) *
          ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8 := by ring
    _ = (PowerSeries.map (Int.castRingHom ℂ) E4_ser).expand 3 (by omega) *
          ((PowerSeries.map (Int.castRingHom ℂ) partSeries).expand 3 (by omega)) ^ 8 := by rw [htaylor_eq]
    _ = PowerSeries.map (Int.castRingHom ℂ) (tildeH_ser partSeries) := by
          unfold tildeH_ser
          rw [PowerSeries.map_expand, map_mul, map_pow, map_mul, map_pow]

lemma F_fn_three_mul (z : ℍ) :
    F_fn (mulNatH 3 (by omega) z) = (Periodic.qParam 1 z)⁻¹ * tildeH_fn (Periodic.qParam 1 z) := by
  unfold F_fn tildeH_fn
  set q : ℂ := Periodic.qParam 1 z
  have hq3 : q ^ 3 = Periodic.qParam 1 (mulNatH 3 (by omega) z) := by
    simp only [q, Periodic.qParam, mulNatH, ofReal_one, div_one, UpperHalfPlane.coe_mk,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hE : E₄ (mulNatH 3 (by omega) z) = cuspFunction 1 (E₄ : ℍ → ℂ) (q ^ 3) := by
    rw [hq3]
    exact (SlashInvariantFormClass.eq_cuspFunction E₄ (mulNatH 3 (by omega) z) one_mem_strictPeriods_SL one_ne_zero).symm
  have heta : eta (mulNatH 3 (by omega) z : ℍ) ^ 8 = q * (etaProdFn (q ^ 3)) ^ 8 := by
    unfold eta etaProdFn
    rw [mul_pow]
    congr 1
    · simp only [q, Periodic.qParam, mulNatH, ofReal_one, div_one, UpperHalfPlane.coe_mk,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    · congr 1
      refine tprod_congr fun n => ?_
      rw [eta_q, ← hq3]
  rw [hE, heta]
  have hq_ne : q ≠ 0 := Periodic.qParam_ne_zero z
  have hden_ne : (etaProdFn (q ^ 3)) ^ 8 ≠ 0 :=
    pow_ne_zero 8 (etaProdFn_ne_zero (by rw [hq3]; exact Periodic.norm_qParam_lt_one one_pos (mulNatH 3 (by omega) z).im_pos))
  field_simp [hq_ne, hden_ne]

/- ### Part 5: Integer Faber polynomials `P_H` and `evalShiftZ` -/

noncomputable def evalShiftZ (d : ℕ) (P : Polynomial ℤ) (U : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (d + 1), PowerSeries.C (P.coeff j) * PowerSeries.X ^ (d - j) * U ^ j

noncomputable def P_H (U : PowerSeries ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | d + 1 =>
    Polynomial.X ^ (d + 1) -
      ∑ k ∈ (Finset.range (d + 1)).attach,
        Polynomial.C ((U ^ (d + 1)).coeff (d + 1 - k.1)) * P_H U k.1
termination_by d => d
decreasing_by
  have hk := Finset.mem_range.mp k.2
  omega

lemma P_H_zero (U : PowerSeries ℤ) : P_H U 0 = 1 := by rw [P_H]

lemma P_H_succ (U : PowerSeries ℤ) (d : ℕ) :
    P_H U (d + 1) = Polynomial.X ^ (d + 1) -
      ∑ k ∈ Finset.range (d + 1), Polynomial.C ((U ^ (d + 1)).coeff (d + 1 - k)) * P_H U k := by
  conv_lhs => rw [P_H]
  congr 1
  exact Finset.sum_attach (Finset.range (d + 1))
    (fun k => Polynomial.C ((U ^ (d + 1)).coeff (d + 1 - k)) * P_H U k)

lemma P_H_coeff_gt (U : PowerSeries ℤ) : ∀ d j : ℕ, d < j → (P_H U d).coeff j = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hj
    cases d with
    | zero =>
      simp [P_H_zero, Polynomial.coeff_one, show j ≠ 0 by omega]
    | succ d' =>
      simp only [P_H_succ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (show j ≠ d' + 1 by omega),
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have h0 : ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih k (by omega) j (by omega), mul_zero]
      rw [h0, sub_zero]

lemma P_H_coeff_mod3 (U : PowerSeries ℤ)
    (hU3 : ∀ n, ¬ 3 ∣ n → U.coeff n = 0) :
    ∀ d j : ℕ, j % 3 ≠ d % 3 → (P_H U d).coeff j = 0 := by
  have hUpow3 : ∀ m n : ℕ, ¬ 3 ∣ n → (U ^ m).coeff n = 0 := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [pow_zero, PowerSeries.coeff_one, if_neg]
      intro h0; subst h0; exact hn (dvd_zero 3)
    | succ m ih =>
      intro n hn
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : 3 ∣ x.1
      · have h2 : ¬ 3 ∣ x.2 := fun h2 => hn (hx ▸ dvd_add h1 h2)
        rw [hU3 x.2 h2, mul_zero]
      · rw [ih x.1 h1, zero_mul]
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j hj
    cases d with
    | zero =>
      simp [P_H_zero, Polynomial.coeff_one, show j ≠ 0 by omega]
    | succ d' =>
      simp only [P_H_succ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (show j ≠ d' + 1 by omega),
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      have h0 : ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        by_cases h3 : 3 ∣ (d' + 1 - k)
        · rw [ih k (by omega) j (by omega), mul_zero]
        · rw [hUpow3 (d' + 1) (d' + 1 - k) h3, zero_mul]
      rw [h0, sub_zero]

lemma evalShiftZ_P_H_coeff_le (U : PowerSeries ℤ) (hU0 : PowerSeries.constantCoeff U = 1) :
    ∀ d m : ℕ, m ≤ d → (evalShiftZ d (P_H U d) U).coeff m = if m = 0 then 1 else 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hm
    cases d with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; simp [evalShiftZ, P_H_zero]
    | succ d' =>
      -- Expand evalShiftZ (d'+1) (P_H U (d'+1)) U
      have heval_lin :
          evalShiftZ (d' + 1) (P_H U (d' + 1)) U =
          U ^ (d' + 1) -
          ∑ k ∈ Finset.range (d' + 1),
            PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) *
              PowerSeries.X ^ (d' + 1 - k) * evalShiftZ k (P_H U k) U := by
        unfold evalShiftZ
        simp only [P_H_succ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul]
        have hsub :
            ∑ j ∈ Finset.range (d' + 1 + 1),
              PowerSeries.C ((if j = d' + 1 then 1 else 0) -
                ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                PowerSeries.X ^ (d' + 1 - j) * U ^ j =
            U ^ (d' + 1) -
            ∑ j ∈ Finset.range (d' + 1 + 1),
              (∑ k ∈ Finset.range (d' + 1),
                PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                  PowerSeries.X ^ (d' + 1 - j) * U ^ j) := by
          have h1 : ∀ j ∈ Finset.range (d' + 1 + 1),
              PowerSeries.C ((if j = d' + 1 then 1 else 0) -
                ∑ k ∈ Finset.range (d' + 1), (U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                PowerSeries.X ^ (d' + 1 - j) * U ^ j =
              PowerSeries.C (if j = d' + 1 then (1 : ℤ) else 0) * PowerSeries.X ^ (d' + 1 - j) * U ^ j -
              ∑ k ∈ Finset.range (d' + 1),
                PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
                  PowerSeries.X ^ (d' + 1 - j) * U ^ j := by
            intro j _
            rw [map_sub, map_sum, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single (d' + 1)]
          · simp
          · intro j _ hne; simp [hne]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        rw [hsub]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Finset.mul_sum]
        have htail : ∀ j ∈ Finset.range (d' + 1 + 1), j ∉ Finset.range (k + 1) →
            PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k) * (P_H U k).coeff j) *
              PowerSeries.X ^ (d' + 1 - j) * U ^ j = 0 := by
          intro j _ hnot
          rw [Finset.mem_range] at hnot
          rw [P_H_coeff_gt U k j (by omega), mul_zero, map_zero, zero_mul, zero_mul]
        rw [← Finset.sum_subset (Finset.range_mono (by omega)) htail]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hexp : (d' + 1 - k) + (k - j) = d' + 1 - j := by omega
        rw [map_mul]
        calc
          PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.C ((P_H U k).coeff j) *
              PowerSeries.X ^ (d' + 1 - j) * U ^ j
            = PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) *
                (PowerSeries.X ^ (d' + 1 - k) * PowerSeries.X ^ (k - j)) *
                (PowerSeries.C ((P_H U k).coeff j) * U ^ j) := by rw [← pow_add, hexp]; ring
          _ = PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.X ^ (d' + 1 - k) *
                (PowerSeries.C ((P_H U k).coeff j) * PowerSeries.X ^ (k - j) * U ^ j) := by ring
      rw [heval_lin, map_sub, map_sum]
      by_cases hm0 : m = 0
      · subst hm0
        have hsum0 : ∑ k ∈ Finset.range (d' + 1),
            (PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.X ^ (d' + 1 - k) *
              evalShiftZ k (P_H U k) U).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
        rw [hsum0, sub_zero, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hU0, one_pow]
      · rw [if_neg hm0]
        set k₀ : ℕ := d' + 1 - m
        have hk0_mem : k₀ ∈ Finset.range (d' + 1) := Finset.mem_range.mpr (by omega)
        have hsum_m : ∑ k ∈ Finset.range (d' + 1),
            (PowerSeries.C ((U ^ (d' + 1)).coeff (d' + 1 - k)) * PowerSeries.X ^ (d' + 1 - k) *
              evalShiftZ k (P_H U k) U).coeff m = (U ^ (d' + 1)).coeff m := by
          rw [Finset.sum_eq_single k₀]
          · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            have hsub : d' + 1 - k₀ = m := by omega
            rw [hsub, if_pos le_rfl, Nat.sub_self, ih k₀ (by omega) 0 (Nat.zero_le _), if_pos rfl, mul_one]
          · intro k hk hne
            rw [Finset.mem_range] at hk
            rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            by_cases hle : d' + 1 - k ≤ m
            · rw [if_pos hle, ih k (by omega) (m - (d' + 1 - k)) (by omega), if_neg (by omega), mul_zero]
            · rw [if_neg hle, mul_zero]
          · intro hnot; exact (hnot hk0_mem).elim
        rw [hsum_m, sub_self]

lemma eval_P_H_ζ₃ {ℓ : ℕ} (_hℓ3 : ℓ % 3 ≠ 0) (U : PowerSeries ℤ)
    (hU3 : ∀ n, ¬ 3 ∣ n → U.coeff n = 0) (x : ℂ) :
    ((P_H U ℓ).map (Int.castRingHom ℂ)).eval (ζ₃ ^ (2 : ℕ) * x) =
    ζ₃ ^ (-(ℓ : ℤ)) * ((P_H U ℓ).map (Int.castRingHom ℂ)).eval x := by
  have hdeg : ((P_H U ℓ).map (Int.castRingHom ℂ)).natDegree ≤ ℓ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    simp only [Polynomial.coeff_map, Int.coe_castRingHom, P_H_coeff_gt U ℓ j hj, Int.cast_zero]
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self ℓ)),
    Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self ℓ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.coeff_map, Int.coe_castRingHom]
  by_cases hj3 : j % 3 = ℓ % 3
  · rw [mul_pow, ← pow_mul]
    have hpow : ζ₃ ^ (2 * j) = ζ₃ ^ (-(ℓ : ℤ)) := by
      rw [ζ₃_pow_mod3 (2 * j), ζ₃_zpow_mod3 (-(ℓ : ℤ))]
      congr 1
      have h1 : (2 * j) % 3 = (2 * (j % 3)) % 3 := by omega
      have h2 : (-(ℓ : ZMod 3)).val = (2 * (ℓ % 3)) % 3 := by
        have hval : (-(ℓ : ZMod 3)) = ((2 * (ℓ % 3) : ℕ) : ZMod 3) := by
          have : (2 : ZMod 3) = -1 := by decide
          push_cast; rw [this, ZMod.natCast_mod]; ring
        rw [hval, ZMod.val_natCast]
      simp only [Int.cast_neg, Int.cast_natCast]
      rw [h1, h2, hj3]
    rw [hpow]; ring
  · simp only [P_H_coeff_mod3 U hU3 ℓ j hj3, Int.cast_zero, zero_mul, mul_zero]

/-- **MAIN THEOREM OF MODULE 4**: For every prime `ℓ > 3` and every `s ≥ 1`:
`(evalShiftZ ℓ (P_H (tildeH_ser partSeries) ℓ) (tildeH_ser partSeries)).coeff (ℓ + s) =
  ℓ * (tildeH_ser partSeries).coeff (ℓ * s + 1) +
  if ℓ ∣ s then (tildeH_ser partSeries).coeff (1 + s / ℓ) else 0`. -/
theorem hecke_faber_identity_Z
    (qFac : ℕ → Polynomial ℤ) (eulerProd partSeries : PowerSeries ℤ)
    (hqFac_def : ∀ n, qFac n = ∏ j ∈ Finset.range n, (1 - Polynomial.X ^ (j + 1)))
    (heuler_qFac : ∀ {m n : ℕ}, m ≤ n → eulerProd.coeff m = (qFac n).coeff m)
    (heuler_mul_part : eulerProd * partSeries = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (m : ℕ) :
    (evalShiftZ ℓ (P_H (tildeH_ser partSeries) ℓ) (tildeH_ser partSeries)).coeff m =
      (if ℓ ∣ m then (tildeH_ser partSeries).coeff (m / ℓ) else 0) +
      if ℓ < m then (ℓ : ℤ) * (tildeH_ser partSeries).coeff (ℓ * (m - ℓ) + 1) else 0 := by
  obtain hm | hm := le_or_gt m ℓ
  · have hU0 : PowerSeries.constantCoeff (tildeH_ser partSeries) = 1 := by
      unfold tildeH_ser
      rw [PowerSeries.constantCoeff_expand, map_mul, map_pow]
      have hE4_0 : PowerSeries.constantCoeff E4_ser = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, E4_ser, PowerSeries.coeff_mk, if_pos rfl]
      have hP0 : PowerSeries.constantCoeff partSeries = 1 := by
        have h1 := congrArg PowerSeries.constantCoeff heuler_mul_part
        rw [map_mul, map_one] at h1
        have hE0 : PowerSeries.constantCoeff eulerProd = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, heuler_qFac (le_refl 0), hqFac_def 0]
          simp
        rwa [hE0, one_mul] at h1
      rw [hE4_0, hP0, one_pow, one_mul]
    rw [evalShiftZ_P_H_coeff_le _ hU0 _ _ hm, if_neg hm.not_gt, add_zero]
    by_cases hm0 : m = 0
    · subst m
      simp [hU0,PowerSeries.coeff_zero_eq_constantCoeff]
    rw [if_neg hm0]
    split_ifs with hd
    · have he : m = ℓ := le_antisymm hm (Nat.le_of_dvd (by omega) hd)
      rw [he,Nat.div_self hℓ.pos]
      exact (PowerSeries.coeff_expand_of_not_dvd 3 (by omega) _ (by decide : ¬ 3 ∣ 1)).symm
    · rfl
  obtain ⟨s,hs,rfl⟩ : ∃ s : ℕ, 1 ≤ s ∧ m = ℓ + s := ⟨m-ℓ,by omega,by omega⟩
  set U : PowerSeries ℤ := tildeH_ser partSeries
  have hU3 : ∀ n, ¬ 3 ∣ n → U.coeff n = 0 := fun n hn => by
    dsimp only [U, tildeH_ser]
    exact PowerSeries.coeff_expand_of_not_dvd 3 (by omega) _ hn
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    dsimp only [U, tildeH_ser]
    rw [PowerSeries.constantCoeff_expand, map_mul, map_pow]
    have hE4_0 : PowerSeries.constantCoeff E4_ser = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, E4_ser, PowerSeries.coeff_mk, if_pos rfl]
    have hP0 : PowerSeries.constantCoeff partSeries = 1 := by
      have h1 := congrArg PowerSeries.constantCoeff heuler_mul_part
      have hE0 : PowerSeries.constantCoeff eulerProd = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, heuler_qFac (le_refl 0), hqFac_def 0]
        simp
      rw [map_mul, map_one, hE0, one_mul] at h1
      exact h1
    rw [hE4_0, hP0, one_pow, mul_one]
  -- Define D(w) = G_ℓ(w) - (P_H U ℓ)(F(w))
  set Pℂ : Polynomial ℂ := (P_H U ℓ).map (Int.castRingHom ℂ)
  let D : ℍ → ℂ := fun w => G_ell ℓ hℓ.pos w - Pℂ.eval (F_fn w)
  have hℓ_mod3 : ℓ % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hℓ).mp this with h | h <;> omega
  -- 1. Transformation of D under T and S
  have hD_T : ∀ w : ℍ, D (T • w) = ζ₃ ^ (-(ℓ : ℤ)) * D w := by
    intro w
    dsimp only [D, Pℂ]
    rw [G_ell_T hℓ hℓ3 w, F_fn_T w, eval_P_H_ζ₃ hℓ_mod3 U hU3 (F_fn w)]
    ring
  have hD_S : ∀ w : ℍ, D (S • w) = D w := by
    intro w
    dsimp only [D]
    rw [G_ell_S hℓ hℓ3 w, F_fn_S w]
  -- 2. Compute the convergent q-expansion of D(w) in terms of q = 𝕢 3 w = exp(2πiw/3)!
  set Δ : ℕ → ℤ := fun m =>
    (if ℓ ∣ m then U.coeff (m / ℓ) else 0) +
    (if ℓ < m then (ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) else 0) -
    (evalShiftZ ℓ (P_H U ℓ) U).coeff m
  have hΔ_le : ∀ m ≤ ℓ, Δ m = 0 := by
    intro m hm
    dsimp only [Δ]
    rw [if_neg (show ¬ ℓ < m by omega), add_zero, evalShiftZ_P_H_coeff_le U hU0 ℓ m hm]
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos (dvd_zero ℓ), Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff, hU0,
        if_pos rfl, sub_self]
    · rw [if_neg hm0, sub_zero]
      by_cases hdvd : ℓ ∣ m
      · rw [if_pos hdvd]
        have hmeq : m = ℓ := by
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by
            cases q with
            | zero => simp at hq; omega
            | succ q' =>
              cases q' with
              | zero => rfl
              | succ q'' => nlinarith
          rw [hq1, mul_one] at hq
          exact hq
        subst hmeq
        rw [Nat.div_self hℓ.pos]
        exact hU3 1 (by omega)
      · rw [if_neg hdvd]
  -- Helper: Taylor series of q ↦ ∑ j ≤ ℓ, (P_H U ℓ).coeff j * q^(ℓ - j) * tildeH_fn q ^ j
  set polyFn : ℂ → ℂ := fun q =>
    ∑ j ∈ Finset.range (ℓ + 1),
      ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j) * tildeH_fn q ^ j
  have hpolyFn_diff : DifferentiableOn ℂ polyFn (Metric.ball 0 1) := by
    refine DifferentiableOn.fun_sum fun j _ => ?_
    exact ((differentiableOn_const _).mul (differentiable_pow (ℓ - j)).differentiableOn).mul
      (tildeH_fn_differentiableOn.pow j)
  have hpolyFn_taylor :
      taylorPS polyFn = PowerSeries.map (Int.castRingHom ℂ) (evalShiftZ ℓ (P_H U ℓ) U) := by
    have ht_sum : ∀ (S : Finset ℕ) (f : ℕ → ℂ → ℂ),
        (∀ j ∈ S, DifferentiableOn ℂ (f j) (Metric.ball 0 1)) →
        taylorPS (fun q => ∑ j ∈ S, f j q) = ∑ j ∈ S, taylorPS (f j) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty =>
        ext m; simp only [Finset.sum_empty, taylorPS_coeff, map_zero]
        have : iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
          cases m with
          | zero => simp
          | succ m' => simp
        rw [this, mul_zero]
      | insert a s ha ih =>
        have hsum_fn : (fun q => ∑ j ∈ insert a s, f j q) =
            fun q => f a q + ∑ j ∈ s, f j q := by
          ext q; exact Finset.sum_insert ha
        rw [hsum_fn, Finset.sum_insert ha, ← ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
        have hfa : ContDiffAt ℂ ⊤ (f a) 0 := ((hf a (Finset.mem_insert_self a s)).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
        have hfs : ContDiffAt ℂ ⊤ (fun q => ∑ j ∈ s, f j q) 0 := by
          have hd : DifferentiableOn ℂ (fun q => ∑ j ∈ s, f j q) (Metric.ball 0 1) :=
            DifferentiableOn.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
          exact (hd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt
        ext m
        rw [taylorPS_coeff, map_add, taylorPS_coeff, taylorPS_coeff]
        have hadd := iteratedDeriv_add (n := m) (f := f a) (g := fun q => ∑ j ∈ s, f j q)
          (hfa.of_le le_top) (hfs.of_le le_top)
        change ((m.factorial : ℂ))⁻¹ * iteratedDeriv m (f a + fun q => ∑ j ∈ s, f j q) 0 = _
        rw [hadd, mul_add]
    have hpolyFn_sum := ht_sum (Finset.range (ℓ + 1))
      (fun j q => ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j) * tildeH_fn q ^ j)
      (fun j _ => ((differentiableOn_const _).mul (differentiable_pow (ℓ - j)).differentiableOn).mul
        (tildeH_fn_differentiableOn.pow j))
    dsimp only [polyFn]
    rw [hpolyFn_sum]
    unfold evalShiftZ
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorPS_mul (f := fun q : ℂ => ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j))
        (g := fun q : ℂ => tildeH_fn q ^ j)
        (by fun_prop) (tildeH_fn_differentiableOn.fun_pow j),
      taylorPS_pow tildeH_fn_differentiableOn j,
      taylorPS_tildeH_fn qFac eulerProd partSeries hqFac_def heuler_qFac heuler_mul_part,
      map_mul, map_mul, PowerSeries.map_C, Int.coe_castRingHom, map_pow, PowerSeries.map_X, map_pow]
    congr 1
    ext m
    have hmon : ∀ q : ℂ, ‖q‖ < 1 →
        HasSum (fun n : ℕ => (PowerSeries.C (((P_H U ℓ).coeff j : ℂ)) * PowerSeries.X ^ (ℓ - j)).coeff n * q ^ n)
          (((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j)) := by
      intro q _
      convert hasSum_single (ℓ - j) (f := fun n : ℕ =>
          (PowerSeries.C (((P_H U ℓ).coeff j : ℂ)) * PowerSeries.X ^ (ℓ - j)).coeff n * q ^ n)
        (fun n hn => by
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hn, mul_zero, zero_mul]) using 1
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
    exact taylorPS_eq_of_hasSum (f := fun q : ℂ => ((P_H U ℓ).coeff j : ℂ) * q ^ (ℓ - j))
      (by fun_prop) hmon m
  -- 3. Prove HasSum (fun t => (Δ (ℓ + t) : ℂ) * (𝕢 3 w)^t) (D w) for all w : ℍ!
  have hD_hasSum : ∀ w : ℍ, HasSum (fun t : ℕ => (Δ (ℓ + t) : ℂ) • Periodic.qParam 3 w ^ t) (D w) := by
    intro w
    set q : ℂ := Periodic.qParam 3 w
    have hq_norm : ‖q‖ < 1 := Periodic.norm_qParam_lt_one (by norm_num : (0 : ℝ) < 3) w.im_pos
    have hq_ne : q ≠ 0 := Periodic.qParam_ne_zero w
    have hqℓ_ne : q ^ ℓ ≠ 0 := pow_ne_zero ℓ hq_ne
    -- Relate w = mulNatH 3 _ z
    set z : ℍ := ⟨(w : ℂ) / 3, by
      have him3 : ((w : ℂ) / 3).im = w.im / 3 := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, div_ofReal_im]; rfl
      have hw_pos := w.im_pos
      rw [him3]; positivity⟩
    have hw_eq : mulNatH 3 (by omega) z = w := by ext; simp [mulNatH, z]; ring
    have hqz : Periodic.qParam 1 z = q := by
      simp only [q, Periodic.qParam, z, ofReal_one, div_one]
      congr 1; push_cast; ring
    -- Term 1: q^ℓ * F_fn (mulNatH ℓ w) = tildeH_fn (q^ℓ)
    have hT1_val : q ^ ℓ * F_fn (mulNatH ℓ hℓ.pos w) = tildeH_fn (q ^ ℓ) := by
      have h3ℓ : mulNatH ℓ hℓ.pos w = mulNatH 3 (by omega) (mulNatH ℓ hℓ.pos z) := by
        ext; simp [mulNatH, z]; ring
      have hqℓ : Periodic.qParam 1 (mulNatH ℓ hℓ.pos z) = q ^ ℓ := by
        simp only [q, Periodic.qParam, mulNatH, z, ofReal_one, div_one, UpperHalfPlane.coe_mk,
          ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [h3ℓ, F_fn_three_mul, hqℓ]
      field_simp [hqℓ_ne]
    have hT1_sum : HasSum (fun m : ℕ => (if ℓ ∣ m then (U.coeff (m / ℓ) : ℂ) else 0) * q ^ m)
        (q ^ ℓ * F_fn (mulNatH ℓ hℓ.pos w)) := by
      rw [hT1_val]
      have hqℓ_norm : ‖q ^ ℓ‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm hℓ.ne_zero
      have hs := taylorPS_hasSum tildeH_fn_differentiableOn hqℓ_norm
      rw [taylorPS_tildeH_fn qFac eulerProd partSeries hqFac_def heuler_qFac heuler_mul_part] at hs
      have hs' : HasSum (fun n : ℕ => (U.coeff n : ℂ) * (q ^ ℓ) ^ n) (tildeH_fn (q ^ ℓ)) := by
        refine hs.congr_fun fun n => ?_
        simp only [PowerSeries.coeff_map, Int.coe_castRingHom]
        rfl
      refine (hasSum_iff_hasSum_of_ne_zero_bij
        (f := fun m : ℕ => (if ℓ ∣ m then (U.coeff (m / ℓ) : ℂ) else 0) * q ^ m)
        (g := fun n : ℕ => (U.coeff n : ℂ) * (q ^ ℓ) ^ n)
        (i := fun x => ℓ * x.1)
        (fun a b h => Subtype.ext (mul_left_cancel₀ hℓ.ne_zero h)) ?_ ?_).mpr hs'
      · intro m hm
        have hdvd : ℓ ∣ m := by
          by_contra hnot; apply hm; dsimp only; rw [if_neg hnot, zero_mul]
        rcases hdvd with ⟨n, rfl⟩
        have hn_supp : n ∈ Function.support (fun n : ℕ => (U.coeff n : ℂ) * (q ^ ℓ) ^ n) := by
          intro h0; apply hm
          dsimp only at h0 ⊢
          rw [if_pos (dvd_mul_right ℓ n), Nat.mul_div_cancel_left n hℓ.pos, pow_mul]
          exact h0
        exact ⟨⟨n, hn_supp⟩, rfl⟩
      · intro x
        rw [if_pos (dvd_mul_right ℓ x.1), Nat.mul_div_cancel_left x.1 hℓ.pos, pow_mul]
    -- Term 2: q^ℓ * ∑ k < ℓ, F_fn (divAddH ℓ k w)
    have hT2_sum : HasSum
        (fun m : ℕ => (if ℓ < m then ((ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) : ℂ) else 0) * q ^ m)
        (q ^ ℓ * ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k w)) := by
      set r : ℂ := Complex.exp (2 * π * I * (w : ℂ) / (3 * (ℓ : ℂ)))
      set ζℓ : ℂ := Complex.exp (2 * π * I / (ℓ : ℂ))
      have hr_norm : ‖r‖ < 1 := by
        have hpos : 0 < ((w : ℂ) / (3 * (ℓ : ℂ))).im := by
          have h3ℓ : (3 * (ℓ : ℂ)) = (((3 * ℓ : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [h3ℓ, div_ofReal_im]
          have := w.im_pos
          have : (0 : ℝ) < (3 * ℓ : ℕ) := by positivity
          positivity
        have heq : r = Periodic.qParam 1 (⟨(w : ℂ) / (3 * (ℓ : ℂ)), hpos⟩ : ℍ) := by
          simp only [r, Periodic.qParam, ofReal_one, div_one]
          congr 1; ring
        rw [heq]; exact Periodic.norm_qParam_lt_one one_pos hpos
      have hr_ne : r ≠ 0 := Complex.exp_ne_zero _
      have hr_pow : r ^ ℓ = q := by
        simp only [r, q, Periodic.qParam, ← Complex.exp_nat_mul]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        congr 1; field_simp [hℓC]; push_cast; ring
      have hζ_norm : ∀ k : ℕ, ‖ζℓ ^ k * r‖ < 1 := by
        intro k
        rw [norm_mul, norm_pow]
        have hζ1 : ‖ζℓ‖ = 1 := by
          dsimp only [ζℓ]
          rw [show 2 * π * I / (ℓ : ℂ) = ((2 * π / (ℓ : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [hζ1, one_pow, one_mul]; exact hr_norm
      have hζ_ne1 : ζℓ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have h2 : (n : ℂ) * (ℓ : ℂ) = 1 := by
          rw [div_eq_iff hℓC] at hn
          have hfac : (2 * π * I : ℂ) * ((n : ℂ) * (ℓ : ℂ) - 1) = 0 := by linear_combination -hn
          have := (mul_eq_zero.mp hfac).resolve_left hpi
          linear_combination this
        have h2Z : n * (ℓ : ℤ) = 1 := by exact_mod_cast h2
        have hℓdvd : (ℓ : ℤ) ∣ 1 := ⟨n, by linarith⟩
        have hℓle : ℓ ≤ 1 := by
          have := Int.natAbs_dvd_natAbs.mpr hℓdvd
          simpa using Nat.le_of_dvd one_pos this
        omega
      have hζ_pow : ζℓ ^ ℓ = 1 := by
        dsimp only [ζℓ]
        rw [← Complex.exp_nat_mul]
        have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have : (ℓ : ℂ) * (2 * π * I / (ℓ : ℂ)) = 2 * π * I := by field_simp [hℓC]
        rw [this, Complex.exp_two_pi_mul_I]
      have hFk_sum : ∀ k ∈ Finset.range ℓ,
          HasSum (fun n : ℕ => (U.coeff n : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ n))
            (F_fn (divAddH ℓ hℓ.pos k w)) := by
        intro k _
        set zk : ℍ := ⟨((w : ℂ) + 3 * (k : ℂ)) / (3 * (ℓ : ℂ)), by
          have h3ℓ : (3 * (ℓ : ℂ)) = (((3 * ℓ : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [h3ℓ, div_ofReal_im]
          have him_eq : (((w : ℂ) + 3 * (k : ℂ))).im = w.im := by simp
          have hw_pos := w.im_pos
          have h3ℓ_pos : (0 : ℝ) < (3 * ℓ : ℕ) := by positivity
          rw [him_eq]; positivity⟩
        have h3zk : mulNatH 3 (by omega) zk = divAddH ℓ hℓ.pos k w := by
          ext; simp only [mulNatH, divAddH, zk, UpperHalfPlane.coe_mk]
          have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
          field_simp [hℓC]; ring
        have hqzk : Periodic.qParam 1 zk = ζℓ ^ k * r := by
          simp only [Periodic.qParam, zk, ζℓ, r, ofReal_one, div_one,
            ← Complex.exp_nat_mul, ← Complex.exp_add]
          have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
          congr 1; field_simp [hℓC]; ring
        rw [← h3zk, F_fn_three_mul, hqzk]
        have hs := (taylorPS_hasSum tildeH_fn_differentiableOn (hζ_norm k)).mul_left (ζℓ ^ k * r)⁻¹
        rw [taylorPS_tildeH_fn qFac eulerProd partSeries hqFac_def heuler_qFac heuler_mul_part] at hs
        refine hs.congr_fun fun n => ?_
        simp only [PowerSeries.coeff_map, Int.coe_castRingHom]; ring
      have hsum_all := hasSum_sum hFk_sum
      -- Evaluate inner character sum over k ∈ range ℓ
      have hchar_sum : ∀ n : ℕ,
          (∑ k ∈ Finset.range ℓ, (U.coeff n : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ n)) =
          if n ≥ 1 ∧ ℓ ∣ (n - 1) then (ℓ : ℂ) * (U.coeff n : ℂ) * r ^ (n - 1) else 0 := by
        intro n
        have hζ_ne : ζℓ ≠ 0 := Complex.exp_ne_zero _
        cases n with
        | zero =>
          rw [if_neg (by omega)]
          have hgeom : ∑ k ∈ Finset.range ℓ, (ζℓ⁻¹) ^ k = 0 := by
            have hinv_ne1 : ζℓ⁻¹ ≠ 1 := fun h => hζ_ne1 (inv_eq_one.mp h)
            rw [geom_sum_eq hinv_ne1, inv_pow, hζ_pow, inv_one, sub_self, zero_div]
          calc
            ∑ k ∈ Finset.range ℓ, (U.coeff 0 : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ 0)
              = (U.coeff 0 : ℂ) * r⁻¹ * ∑ k ∈ Finset.range ℓ, (ζℓ⁻¹) ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [pow_zero, mul_one, mul_inv, inv_pow]; ring
            _ = 0 := by rw [hgeom, mul_zero]
        | succ n' =>
          have hsimp :
              ∑ k ∈ Finset.range ℓ, (U.coeff (n' + 1) : ℂ) * ((ζℓ ^ k * r)⁻¹ * (ζℓ ^ k * r) ^ (n' + 1)) =
              (U.coeff (n' + 1) : ℂ) * r ^ n' * ∑ k ∈ Finset.range ℓ, (ζℓ ^ n') ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hne : ζℓ ^ k * r ≠ 0 := mul_ne_zero (pow_ne_zero k hζ_ne) hr_ne
            rw [pow_succ']
            field_simp [hne]
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k n']
            ring
          rw [hsimp]
          by_cases hdvd : ℓ ∣ n'
          · rw [if_pos ⟨by omega, by simpa using hdvd⟩]
            rcases hdvd with ⟨t, rfl⟩
            have h1 : ζℓ ^ (ℓ * t) = 1 := by rw [pow_mul, hζ_pow, one_pow]
            rw [h1, Finset.sum_congr rfl (fun _ _ => one_pow _), Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
            ring
          · rw [if_neg (fun h => hdvd (by simpa using h.2))]
            have hne1 : ζℓ ^ n' ≠ 1 := by
              intro h1
              dsimp only [ζℓ] at h1
              rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
              rcases h1 with ⟨c, hc⟩
              have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
              have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
              have h2 : (n' : ℂ) = (c : ℂ) * (ℓ : ℂ) := by
                rw [mul_div_assoc', div_eq_iff hℓC] at hc
                have hfac : (2 * π * I : ℂ) * ((n' : ℂ) - (c : ℂ) * (ℓ : ℂ)) = 0 := by
                  linear_combination hc
                have := (mul_eq_zero.mp hfac).resolve_left hpi
                linear_combination this
              have h2Z : (n' : ℤ) = c * (ℓ : ℤ) := by exact_mod_cast h2
              have : ℓ ∣ n' := by
                have hdvdZ : (ℓ : ℤ) ∣ (n' : ℤ) := ⟨c, by linarith⟩
                have := Int.natAbs_dvd_natAbs.mpr hdvdZ
                simpa using this
              exact hdvd this
            rw [geom_sum_eq hne1, ← pow_mul, mul_comm n' ℓ, pow_mul, hζ_pow, one_pow, sub_self,
              zero_div, mul_zero]
      have hsum_all' := (hsum_all.congr_fun fun n => (hchar_sum n).symm).mul_left (q ^ ℓ)
      -- Reindex nonzero terms n = ℓ * t + 1 (t ≥ 1, since n = 1 has U.coeff 1 = 0) to m = ℓ + t
      refine (hasSum_iff_hasSum_of_ne_zero_bij
        (f := fun n : ℕ => q ^ ℓ * if n ≥ 1 ∧ ℓ ∣ (n - 1) then (ℓ : ℂ) * (U.coeff n : ℂ) * r ^ (n - 1) else 0)
        (g := fun m : ℕ => (if ℓ < m then ((ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) : ℂ) else 0) * q ^ m)
        (i := fun x => ℓ * (x.1 - ℓ) + 1) ?_ ?_ ?_).mp hsum_all'
      · intro a b heq
        dsimp only at heq
        have ha_gt : ℓ < a.1 := by
          by_contra hle; apply a.2; dsimp only; rw [if_neg hle, zero_mul]
        have hb_gt : ℓ < b.1 := by
          by_contra hle; apply b.2; dsimp only; rw [if_neg hle, zero_mul]
        have : ℓ * (a.1 - ℓ) = ℓ * (b.1 - ℓ) := by omega
        have := mul_left_cancel₀ hℓ.ne_zero this
        exact Subtype.ext (by omega)
      · intro n hn
        have hcond : n ≥ 1 ∧ ℓ ∣ (n - 1) := by
          by_contra hc; apply hn; dsimp only; rw [if_neg hc, mul_zero]
        rcases hcond.2 with ⟨t, ht⟩
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have ht0' : t = 0 := by omega
          rw [ht0', mul_zero] at ht
          have hn1 : n = 1 := by omega
          apply hn; dsimp only; rw [hn1, hU3 1 (by omega)]; simp
        have hlt : ℓ < ℓ + t := by omega
        have hm_supp : ℓ + t ∈ Function.support
            (fun m : ℕ => (if ℓ < m then ((ℓ : ℤ) * U.coeff (ℓ * (m - ℓ) + 1) : ℂ) else 0) * q ^ m) := by
          intro h0; apply hn
          dsimp only at h0 ⊢
          rw [if_pos hcond, ht, pow_mul, hr_pow]
          have h1 : (if ℓ < ℓ + t then ((ℓ : ℤ) * U.coeff (ℓ * (ℓ + t - ℓ) + 1) : ℂ) else 0) * q ^ (ℓ + t) = 0 := h0
          rw [if_pos hlt, Nat.add_sub_cancel_left, show ℓ * t + 1 = n by omega, pow_add] at h1
          have h2 : q ^ ℓ * ((ℓ : ℂ) * (U.coeff n : ℂ) * q ^ t) =
              ((ℓ : ℤ) * U.coeff n : ℂ) * (q ^ ℓ * q ^ t) := by push_cast; ring
          rw [h2]; exact h1
        exact ⟨⟨ℓ + t, hm_supp⟩, by dsimp; rw [Nat.add_sub_cancel_left]; omega⟩
      · intro x
        have hm_gt : ℓ < x.1 := by by_contra hle; apply x.2; dsimp only; rw [if_neg hle, zero_mul]
        rw [if_pos hm_gt, if_pos ⟨by omega, by rw [Nat.add_sub_cancel]; exact dvd_mul_right ℓ _⟩,
          Nat.add_sub_cancel, pow_mul, hr_pow]
        have hqm : q ^ x.1 = q ^ ℓ * q ^ (x.1 - ℓ) := by rw [← pow_add, show ℓ + (x.1 - ℓ) = x.1 by omega]
        rw [hqm]; push_cast; ring
    -- Term 3: q^ℓ * Pℂ.eval (F_fn w) = polyFn q
    have hT3_val : q ^ ℓ * Pℂ.eval (F_fn w) = polyFn q := by
      rw [← hw_eq, F_fn_three_mul, hqz]
      have hdeg : Pℂ.natDegree ≤ ℓ := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        dsimp only [Pℂ]; simp only [Polynomial.coeff_map, Int.coe_castRingHom, P_H_coeff_gt U ℓ j hj, Int.cast_zero]
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self ℓ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      dsimp only [Pℂ, polyFn]
      simp only [Polynomial.coeff_map, Int.coe_castRingHom, mul_pow, inv_pow]
      have hqsplit : q ^ ℓ = q ^ (ℓ - j) * q ^ j := by rw [← pow_add, show ℓ - j + j = ℓ by omega]
      rw [hqsplit]
      have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq_ne
      field_simp [hqj_ne]
    have hT3_sum : HasSum (fun m : ℕ => ((evalShiftZ ℓ (P_H U ℓ) U).coeff m : ℂ) * q ^ m)
        (q ^ ℓ * Pℂ.eval (F_fn w)) := by
      rw [hT3_val]
      have hs := taylorPS_hasSum hpolyFn_diff hq_norm
      rw [hpolyFn_taylor] at hs
      refine hs.congr_fun fun m => ?_
      simp only [PowerSeries.coeff_map, Int.coe_castRingHom]
    -- Combine Terms 1 + 2 - 3
    have hcomb := (hT1_sum.add hT2_sum).sub hT3_sum
    have hD_val : q ^ ℓ * F_fn (mulNatH ℓ hℓ.pos w) +
        q ^ ℓ * ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k w) -
        q ^ ℓ * Pℂ.eval (F_fn w) = q ^ ℓ * D w := by
      dsimp only [D, G_ell]; ring
    rw [hD_val] at hcomb
    have hcomb' : HasSum (fun m : ℕ => (Δ m : ℂ) * q ^ m) (q ^ ℓ * D w) := by
      refine hcomb.congr_fun fun m => ?_
      dsimp only [Δ]
      push_cast; split_ifs <;> ring
    -- Shift by ℓ using Δ m = 0 for m < ℓ, then cancel q^ℓ
    have hshift : HasSum (fun t : ℕ => (Δ (ℓ + t) : ℂ) * q ^ (ℓ + t)) (q ^ ℓ * D w) := by
      rw [← hasSum_nat_add_iff' ℓ] at hcomb'
      have hfin0 : ∑ m ∈ Finset.range ℓ, (Δ m : ℂ) * q ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [hΔ_le m (by omega), Int.cast_zero, zero_mul]
      rw [hfin0, sub_zero] at hcomb'
      simpa [add_comm] using hcomb'
    have hdiv := hshift.mul_left (q ^ ℓ)⁻¹
    rw [inv_mul_cancel_left₀ hqℓ_ne] at hdiv
    refine hdiv.congr_fun fun t => ?_
    rw [pow_add, smul_eq_mul]
    field_simp [hqℓ_ne]
  -- 4. Deduce D → 0 at i∞
  have hD_tend0 : Tendsto D atImInfty (𝓝 0) := by
    have hc0 : (Δ ℓ : ℂ) = 0 := by rw [hΔ_le ℓ le_rfl, Int.cast_zero]
    have hupd : HasFPowerSeriesOnBall
        (Function.update (cuspFunction 3 D) 0 (Δ (ℓ + 0) : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ fun t => (Δ (ℓ + t) : ℂ)) 0 1 := by
      -- Build directly as in QExpansion.lean
      constructor
      · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
        rcases eq_or_ne r 0 with rfl | hr'
        · simp
        · lift r to NNReal using hr.ne_top
          let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
          apply FormalMultilinearSeries.le_radius_of_summable
          have hr_lt1 : ‖(r : ℂ)‖ < 1 := by simpa using hr
          have hr_ne0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'
          have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hr_lt1 hr_ne0
          let τ : ℍ := ⟨Periodic.invQParam 3 (r : ℂ), him⟩
          have hqτ : Periodic.qParam 3 τ = (r : ℂ) :=
            Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hr_ne0
          have hs := (hD_hasSum τ).summable.norm
          rw [hqτ] at hs
          simpa [FormalMultilinearSeries.ofScalars_norm, smul_eq_mul, norm_mul, norm_pow, mul_comm] using hs
      · simp
      · intro y hy
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
        rcases eq_or_ne y 0 with rfl | hy'
        · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (Δ (ℓ + 0) : ℂ)
        · have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hy hy'
          let τ : ℍ := ⟨Periodic.invQParam 3 y, him⟩
          have hqτ : Periodic.qParam 3 τ = y := Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hy'
          have hcf : cuspFunction 3 D y = D τ := by
            have := Periodic.cuspFunction_eq_of_nonzero 3 (D ∘ UpperHalfPlane.ofComplex) hy'
            simpa [cuspFunction, UpperHalfPlane.ofComplex_apply_of_im_pos him] using this
          rw [zero_add, Function.update_of_ne hy', hcf]
          have hs := hD_hasSum τ
          rw [hqτ] at hs
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
    have hD_eq_upd : D = fun w : ℍ => Function.update (cuspFunction 3 D) 0 (Δ (ℓ + 0) : ℂ) (Periodic.qParam 3 w) := by
      funext w
      have hne : Periodic.qParam 3 w ≠ 0 := Periodic.qParam_ne_zero w
      rw [Function.update_of_ne hne]
      have h1 := hupd.hasSum (y := Periodic.qParam 3 w) (by
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
        exact Periodic.norm_qParam_lt_one (by norm_num : (0 : ℝ) < 3) w.im_pos)
      rw [zero_add, Function.update_of_ne hne] at h1
      have h2 := hD_hasSum w
      exact h2.unique (by simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h1)
    rw [hD_eq_upd]
    have hcomp := hupd.hasFPowerSeriesAt.continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 3))
    simpa [Function.update_self, hc0, Function.comp_def] using hcomp
  -- 5. Construct ModularForm 𝒮ℒ 0 for D^3 and deduce D ≡ 0 via levelOne_weight_zero_const!
  have hD3_S : (fun w : ℍ => D w ^ 3) ∣[(0 : ℤ)] S = fun w : ℍ => D w ^ 3 := by
    ext w
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hD_S w]
  have hD3_T : (fun w : ℍ => D w ^ 3) ∣[(0 : ℤ)] T = fun w : ℍ => D w ^ 3 := by
    ext w
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hD_T w, mul_pow]
    have hζ3 : (ζ₃ ^ (-(ℓ : ℤ))) ^ 3 = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ζ₃_pow_three, _root_.one_zpow]
    rw [hζ3, one_mul]
  have hD_diff : DifferentiableOn ℂ (D ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet := by
    intro w hw
    have hF_w : DifferentiableAt ℂ (F_fn ∘ UpperHalfPlane.ofComplex) w := F_fn_differentiableAt hw
    have h1 : DifferentiableAt ℂ (fun x => F_fn (mulNatH ℓ hℓ.pos (UpperHalfPlane.ofComplex x))) w := by
      have hlin : DifferentiableAt ℂ (fun x : ℂ => (ℓ : ℂ) * x) w := by fun_prop
      have hmem : (ℓ : ℂ) * w ∈ upperHalfPlaneSet := by
        change 0 < ((ℓ : ℂ) * w).im
        simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        have : 0 < w.im := hw
        positivity
      have hcomp := (F_fn_differentiableAt hmem).comp w hlin
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
      have hmemx : 0 < ((ℓ : ℂ) * x).im := by
        simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
        have : 0 < x.im := hx; positivity
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx,
        UpperHalfPlane.ofComplex_apply_of_im_pos hmemx, mulNatH]
    have h2 : DifferentiableAt ℂ
        (fun x => ∑ k ∈ Finset.range ℓ, F_fn (divAddH ℓ hℓ.pos k (UpperHalfPlane.ofComplex x))) w := by
      refine DifferentiableAt.fun_sum fun k _ => ?_
      have hlin : DifferentiableAt ℂ (fun x : ℂ => (x + 3 * (k : ℂ)) / (ℓ : ℂ)) w := by fun_prop
      have hmem : (w + 3 * (k : ℂ)) / (ℓ : ℂ) ∈ upperHalfPlaneSet := by
        change 0 < ((w + 3 * (k : ℂ)) / (ℓ : ℂ)).im
        rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by simp, div_ofReal_im]
        have : (w + 3 * (k : ℂ)).im = w.im := by simp
        rw [this]; have : 0 < w.im := hw; positivity
      have hcomp := (F_fn_differentiableAt hmem).comp w hlin
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with x hx
      have hmemx : 0 < ((x + 3 * (k : ℂ)) / (ℓ : ℂ)).im := by
        rw [show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) by simp, div_ofReal_im]
        have : (x + 3 * (k : ℂ)).im = x.im := by simp
        rw [this]; have : 0 < x.im := hx; positivity
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hx,
        UpperHalfPlane.ofComplex_apply_of_im_pos hmemx, divAddH]
    have h3 : DifferentiableAt ℂ (fun x => Pℂ.eval ((F_fn ∘ UpperHalfPlane.ofComplex) x)) w :=
      Pℂ.differentiableAt.comp w hF_w
    have hall := (h1.add h2).sub h3
    exact hall.differentiableWithinAt
  let D3_MF : ModularForm 𝒮ℒ 0 :=
    { toFun := fun w => D w ^ 3
      slash_action_eq' := by
        rintro _ ⟨A, rfl⟩
        exact SlashInvariantForm.slash_action_generators_SL2Z hD3_S hD3_T A
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        exact (hD_diff.pow 3).congr fun z hz => by simp [Pi.pow_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [SlashInvariantForm.slash_action_generators_SL2Z hD3_S hD3_T]
        have ht3 : Tendsto (fun w : ℍ => D w ^ 3) atImInfty (𝓝 0) := by
          simpa using hD_tend0.pow 3
        exact ht3.isBigO_one ℝ }
  obtain ⟨c_const, hc_const⟩ := ModularFormClass.levelOne_weight_zero_const D3_MF
  have hc_zero : c_const = 0 := by
    have ht3 : Tendsto (fun w : ℍ => D w ^ 3) atImInfty (𝓝 0) := by
      simpa using hD_tend0.pow 3
    have htc : Tendsto (fun w : ℍ => D w ^ 3) atImInfty (𝓝 c_const) := by
      have hfun : (fun w : ℍ => D w ^ 3) = Function.const ℍ c_const := hc_const
      rw [hfun]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htc ht3
  have hD_zero : ∀ w : ℍ, D w = 0 := by
    intro w
    have h1 : D w ^ 3 = 0 := by
      have hfun : (fun x : ℍ => D x ^ 3) = Function.const ℍ c_const := hc_const
      have := congrFun hfun w
      rw [hc_zero] at this
      exact this
    exact eq_zero_of_pow_eq_zero h1
  -- 6. Uniqueness of power series coefficients: Δ (ℓ + s) = 0!
  have hcoeff_zero : (Δ (ℓ + s) : ℂ) = 0 := by
    have hfps1 : HasFPowerSeriesOnBall (fun _ : ℂ => (0 : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ fun t => (Δ (ℓ + t) : ℂ)) 0 1 := by
      constructor
      · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
        rcases eq_or_ne r 0 with rfl | hr'
        · simp
        · lift r to NNReal using hr.ne_top
          let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
          apply FormalMultilinearSeries.le_radius_of_summable
          have hr_lt1 : ‖(r : ℂ)‖ < 1 := by simpa using hr
          have hr_ne0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'
          have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hr_lt1 hr_ne0
          let τ : ℍ := ⟨Periodic.invQParam 3 (r : ℂ), him⟩
          have hqτ : Periodic.qParam 3 τ = (r : ℂ) :=
            Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hr_ne0
          have hs := (hD_hasSum τ).summable.norm
          rw [hqτ] at hs
          simpa [FormalMultilinearSeries.ofScalars_norm, smul_eq_mul, norm_mul, norm_pow, mul_comm] using hs
      · simp
      · intro y hy
        rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
        rcases eq_or_ne y 0 with rfl | hy'
        · have hc0 : (Δ ℓ : ℂ) = 0 := by rw [hΔ_le ℓ le_rfl, Int.cast_zero]
          refine hasSum_zero.congr_fun fun n => ?_
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
          by_cases hn : n = 0
          · subst hn; simp [hc0]
          · simp [hn]
        · have him := Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num : (0 : ℝ) < 3) hy hy'
          let τ : ℍ := ⟨Periodic.invQParam 3 y, him⟩
          have hqτ : Periodic.qParam 3 τ = y := Periodic.qParam_right_inv (by norm_num : (3 : ℝ) ≠ 0) hy'
          have hs := hD_hasSum τ
          rw [hqτ, hD_zero τ] at hs
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
    have heq := hfps1.hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hasFPowerSeriesAt_const (𝕜 := ℂ) (e := (0 : ℂ)) (c := (0 : ℂ)))
    have hval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p s (fun _ => (1 : ℂ))) heq
    simpa [FormalMultilinearSeries.ofScalars_apply_eq,
      constFormalMultilinearSeries_apply_of_nonzero (show s ≠ 0 by omega)] using hval
  have hΔs : Δ (ℓ + s) = 0 := by exact_mod_cast hcoeff_zero
  dsimp only [Δ] at hΔs

  exact (sub_eq_zero.mp hΔs).symm
end ModularHeckeFaber

end ScratchMod4

end Sec_mod4

namespace TraceProof
open ScratchMod1 ScratchMod4 OddGrid
noncomputable def M_unit_24 : PowerSeries (ZMod 2) :=
  partSeries2.expand 24 (by omega)

lemma tildeH_ser_mod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (tildeH_ser partSeries) = M_unit_24 := by
  have hE4_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) E4_ser = 1 := by
    ext m
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, E4_ser, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    split_ifs with hm
    · simp
    · push_cast
      have h240 : (240 : ZMod 2) = 0 := rfl
      rw [h240, zero_mul]
  have hP8 : partSeries2 ^ 8 = partSeries2.expand 8 (by omega) := by
    calc
      partSeries2 ^ 8 = (partSeries2 ^ 4) ^ 2 := by ring
      _ = (partSeries2.expand 4 (by omega)).expand 2 (by omega) := by
          rw [powerSeries_pow4_zmod2, powerSeries_sq_zmod2]
      _ = partSeries2.expand 8 (by omega) := by
          have := PowerSeries.expand_mul (p := 2) (by omega) 4 (by omega) partSeries2
          simpa using this.symm
  unfold tildeH_ser M_unit_24
  rw [PowerSeries.map_expand, map_mul, map_pow, hE4_mod2, one_mul]
  change (partSeries2 ^ 8).expand 3 (by omega) = partSeries2.expand 24 (by omega)
  rw [hP8]
  have := PowerSeries.expand_mul (p := 3) (by omega) 8 (by omega) partSeries2
  simpa using this.symm

theorem formula : TraceFormula := by
  let U := tildeH_ser partSeries
  have hU : PowerSeries.map (Int.castRingHom (ZMod 2)) U = P := by
    rw [show U = tildeH_ser partSeries from rfl, tildeH_ser_mod2]
    ext m
    simp only [M_unit_24,PowerSeries.coeff_expand, partSeries2,PowerSeries.coeff_map,
      Int.coe_castRingHom,coeff_partSeries,Int.cast_natCast,P,PowerSeries.coeff_mk]
  have hc (m : ℕ) : (U.coeff m : ZMod 2) = P.coeff m := by
    rw [← hU, PowerSeries.coeff_map];rfl
  refine ⟨fun p j => ((P_H U p).coeff j : ZMod 2), fun p hp hp3 m => ?_⟩
  have hm : poly p (fun j => ((P_H U p).coeff j : ZMod 2)) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (evalShiftZ p (P_H U p) U) := by
    simp only [poly, evalShiftZ, map_sum, map_mul, map_pow, PowerSeries.map_X,
      PowerSeries.map_C, hU, Int.coe_castRingHom]
  have hp1 : (p : ZMod 2) = 1 := by
    have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h|h <;> omega
    rw [← ZMod.natCast_mod, hodd];rfl
  rw [hm, PowerSeries.coeff_map, Int.coe_castRingHom]
  have H := hecke_faber_identity_Z qFac eulerProd partSeries (fun _ => rfl)
    (fun h => coeff_eulerProd_eq_qFac h) eulerProd_mul_partSeries hp hp3 m
  rw [show U = tildeH_ser partSeries from rfl, H]
  change (((if p ∣ m then U.coeff (m / p) else 0 : ℤ) +
    (if p < m then (p:ℤ) * U.coeff (p*(m-p)+1) else 0) : ℤ) : ZMod 2) = _
  split_ifs <;> simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero,
    hc,hp1,one_mul]
end TraceProof

/- 等差数列素数定理的解析论证也取自上文同一版本的 PartitionParity.zheng.odd.lean。这里保留任意互素剩余类。 -/
section Sec_mod5

/-
Scratch Module 5:
Self-contained Prime Number Theorem in Arithmetic Progressions via rectangular
Newman-Zagier Tauberian theorem (adapted from our fleet's verified Newman-Zagier proof
and Mathlib's `ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux`).
-/

open Finset Filter MeasureTheory Complex Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ScratchMod5

/- ### Section 1: Rectangular Newman-Zagier Tauberian Theorem -/

noncomputable def rectB (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma hasDerivAt_arctan_div {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / a) (1 / a) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const a⁻¹
  have h2 := (Real.hasDerivAt_arctan (x / a)).comp x h1
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hden : a ^ 2 + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg ha2 (sq_nonneg x)).ne'
  have heq : 1 / (1 + (x / a) ^ 2) * (1 / a) = a / (a ^ 2 + x ^ 2) := by
    have hrew : 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 := by field_simp [ha]
    rw [hrew]
    field_simp [ha, hden]
  rw [heq] at h2
  exact h2

private lemma hasDerivAt_half_log_sq_add {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => (2 : ℝ)⁻¹ * Real.log (a ^ 2 + t ^ 2))
      (y / (a ^ 2 + y ^ 2)) y := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hpos : 0 < a ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)
  have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (0 + (2 : ℕ) * y ^ (2 - 1)) y :=
    (hasDerivAt_const y (a ^ 2)).add (hasDerivAt_pow 2 y)
  have h2 := (h1.log hpos.ne').const_mul (2 : ℝ)⁻¹
  have heq : (2 : ℝ)⁻¹ * ((0 + (2 : ℕ) * y ^ (2 - 1)) / (a ^ 2 + y ^ 2)) = y / (a ^ 2 + y ^ 2) := by
    simp only [zero_add, Nat.cast_ofNat]
    ring
  rw [heq] at h2
  exact h2

private lemma integral_real_div_sq_add {a c d : ℝ} (ha : a ≠ 0) :
    (∫ t : ℝ in c..d, a / (a ^ 2 + t ^ 2)) = Real.arctan (d / a) - Real.arctan (c / a) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_arctan_div ha x) ?_
  refine Continuous.intervalIntegrable ?_ c d
  exact continuous_const.div (continuous_const.add (continuous_pow 2))
    (fun x => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg x)).ne')

private lemma integral_real_id_div_sq_add_symm {a R : ℝ} (ha : a ≠ 0) :
    (∫ y : ℝ in (-R)..R, y / (a ^ 2 + y ^ 2)) = 0 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun y _ => hasDerivAt_half_log_sq_add ha y)
    (Continuous.intervalIntegrable
      (continuous_id.div (continuous_const.add (continuous_pow 2))
        (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne')) _ _)
  rw [h]
  simp

private lemma integral_inv_vertical {a R : ℝ} (ha : a ≠ 0) :
    I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) =
      (2 * Real.arctan (R / a) : ℝ) * I := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have heq : ∀ y : ℝ, I * ((a : ℂ) + (y : ℂ) * I)⁻¹ =
      ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) + ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
    intro y
    have hpos : (a ^ 2 + y ^ 2 : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'
    have hposC : ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
    have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact ha hre
    rw [mul_inv_eq_iff_eq_mul₀ hne]
    push_cast
    field_simp [hposC]
    linear_combination -(a : ℂ) * (y : ℂ) * I_sq
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [heq]
  have hint1 : IntervalIntegrable (fun y : ℝ => ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp (continuous_id.div
      (continuous_const.add (continuous_pow 2))
      (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
    ((Complex.continuous_ofReal.comp (continuous_const.div
      (continuous_const.add (continuous_pow 2))
      (fun y => (add_pos_of_pos_of_nonneg ha2 (sq_nonneg y)).ne'))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_real_id_div_sq_add_symm ha, integral_real_div_sq_add ha]
  simp only [ofReal_zero, zero_add, neg_div, Real.arctan_neg, sub_neg_eq_add]
  push_cast
  ring

private lemma rectB_inv_eq {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectB (fun z => z⁻¹) (-δ) R (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectB
  have hint_bot : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) volume (-δ) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hint_top : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) volume (-δ) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 => ?_
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have hhoriz : (∫ x : ℝ in (-δ)..R, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have heq : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 : ℂ) * I * ((R / (R ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      intro x
      have hpos : (R ^ 2 + x ^ 2 : ℝ) ≠ 0 := by positivity
      have hposC : ((R : ℂ) ^ 2 + (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hprod : ((x : ℂ) - (R : ℂ) * I) * ((x : ℂ) + (R : ℂ) * I) = (R : ℂ) ^ 2 + (x : ℂ) ^ 2 := by
        linear_combination -(R : ℂ) ^ 2 * I_sq
      push_cast
      rw [show (x : ℂ) + -(R : ℂ) * I = (x : ℂ) - (R : ℂ) * I by ring,
        inv_sub_inv h1 h2, hprod]
      field_simp [hposC]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_real_div_sq_add hR.ne', div_self hR.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]
    push_cast
    ring
  rw [hhoriz, integral_inv_vertical hR.ne', integral_inv_vertical (neg_ne_zero.mpr hδ.ne')]
  rw [div_self hR.ne', div_neg, Real.arctan_neg, Real.arctan_one]
  have hinv : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have := Real.arctan_inv_of_pos (div_pos hδ hR)
    rwa [inv_div] at this
  rw [hinv]
  push_cast
  ring

private lemma rectB_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectB f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
    add_im, mul_im, zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

private lemma rectB_cauchy_zero {h : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hh : DifferentiableOn ℂ h U) :
    rectB (fun z => h z / z) (-δ) R (-R) R = 2 * (Real.pi : ℂ) * I * h 0 := by
  have h0_mem : (0 : ℂ) ∈ U := hsub ⟨by simp [hδ.le, hR.le], by simp [hR.le]⟩
  have hQ_diff : DifferentiableOn ℂ (dslope h 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hh
  have hQ_zero : rectB (dslope h 0) (-δ) R (-R) R = 0 :=
    rectB_eq_zero_of_diff (by linarith) (by linarith) (hQ_diff.mono hsub)
  have h_eq : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z - h 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv]
    ring
  have hcont_h : ContinuousOn h (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) :=
    (hh.mono hsub).continuousOn
  have hint_edge_horiz : ∀ y : ℝ, y = -R ∨ y = R →
      IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I) / ((x : ℂ) + (y : ℂ) * I)) volume (-δ) R ∧
      IntervalIntegrable (fun x : ℝ => h 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-δ) R := by
    intro y hy
    have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> linarith
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; exact hy0 this
    have hmem : ∀ x ∈ Set.uIcc (-δ) R, (x : ℂ) + (y : ℂ) * I ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      refine ⟨by simpa using hx, ?_⟩
      rcases hy with rfl | rfl <;> simp [hR.le]
    have hc1 : ContinuousOn (fun x : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-δ) R) :=
      hcont_h.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn hmem
    have hc2 : ContinuousOn (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-δ) R) :=
      (Continuous.inv₀ (by fun_prop) hne).continuousOn
    exact ⟨(hc1.div (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun x _ => hne x)).intervalIntegrable,
      (continuousOn_const.mul hc2).intervalIntegrable⟩
  have hint_edge_vert : ∀ x : ℝ, x = -δ ∨ x = R →
      IntervalIntegrable (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I) / ((x : ℂ) + (y : ℂ) * I)) volume (-R) R ∧
      IntervalIntegrable (fun y : ℝ => h 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-R) R := by
    intro x hx
    have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> linarith
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; exact hx0 this
    have hmem : ∀ y ∈ Set.uIcc (-R) R, (x : ℂ) + (y : ℂ) * I ∈ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      refine ⟨?_, by simpa using hy⟩
      rcases hx with rfl | rfl <;> constructor <;> simp <;> linarith
    have hc1 : ContinuousOn (fun y : ℝ => h ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc (-R) R) :=
      hcont_h.comp (by fun_prop : Continuous (fun y : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn hmem
    have hc2 : ContinuousOn (fun y : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) :=
      (Continuous.inv₀ (by fun_prop) hne).continuousOn
    exact ⟨(hc1.div (by fun_prop : ContinuousOn (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) _)
      (fun y _ => hne y)).intervalIntegrable,
      (continuousOn_const.mul hc2).intervalIntegrable⟩
  have hB : rectB (dslope h 0) (-δ) R (-R) R =
      rectB (fun z => h z / z) (-δ) R (-R) R - h 0 * rectB (fun z => z⁻¹) (-δ) R (-R) R := by
    unfold rectB
    have hb1 : ∀ x : ℝ, dslope h 0 ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
        h ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
        h 0 * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ := fun x => h_eq _ (fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)
    have hb2 : ∀ x : ℝ, dslope h 0 ((x : ℂ) + (R : ℂ) * I) =
        h ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) -
        h 0 * ((x : ℂ) + (R : ℂ) * I)⁻¹ := fun x => h_eq _ (fun h0 => by
      have := congrArg Complex.im h0; simp at this; linarith)
    have hb3 : ∀ y : ℝ, dslope h 0 ((R : ℂ) + (y : ℂ) * I) =
        h ((R : ℂ) + (y : ℂ) * I) / ((R : ℂ) + (y : ℂ) * I) -
        h 0 * ((R : ℂ) + (y : ℂ) * I)⁻¹ := fun y => h_eq _ (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)
    have hb4 : ∀ y : ℝ, dslope h 0 (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
        h (((-δ : ℝ) : ℂ) + (y : ℂ) * I) / (((-δ : ℝ) : ℂ) + (y : ℂ) * I) -
        h 0 * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => h_eq _ (fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith)
    simp_rw [hb1, hb2, hb3, hb4]
    rw [intervalIntegral.integral_sub (hint_edge_horiz (-R) (Or.inl rfl)).1
          (hint_edge_horiz (-R) (Or.inl rfl)).2,
        intervalIntegral.integral_sub (hint_edge_horiz R (Or.inr rfl)).1
          (hint_edge_horiz R (Or.inr rfl)).2,
        intervalIntegral.integral_sub (hint_edge_vert R (Or.inr rfl)).1
          (hint_edge_vert R (Or.inr rfl)).2,
        intervalIntegral.integral_sub (hint_edge_vert (-δ) (Or.inl rfl)).1
          (hint_edge_vert (-δ) (Or.inl rfl)).2]
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [hB, rectB_inv_eq hδ hR, sub_eq_zero] at hQ_zero
  rw [hQ_zero, mul_comm]

private lemma differentiable_laplace_trunc {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ)))
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  let B : ℝ := M * T * Real.exp ((‖z₀‖ + 1) * T)
  have hmeas_uIoc : AEStronglyMeasurable f (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT]
    exact hf_meas.mono_set Set.Ioc_subset_Ioi_self
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 T)) := fun z =>
    hmeas_uIoc.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine Integrable.mono' (g := fun _ : ℝ => M * Real.exp (‖z₀‖ * T))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by rw [← Set.uIoc_of_le hT]; exact hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : -z₀.re ≤ ‖z₀‖ := (neg_le_abs z₀.re).trans (Complex.abs_re_le_norm z₀)
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hM0
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 T)) :=
    hmeas_uIoc.mul (((continuous_neg.comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [Set.uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      have htri := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at this
      linarith
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      nlinarith [ht.1, ht.2, norm_nonneg z₀]
    have hstep1 : t * Real.exp (-z * (t : ℂ)).re ≤ T * Real.exp ((‖z₀‖ + 1) * T) :=
      mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hT
    calc
      ‖f t‖ * (t * Real.exp (-z * (t : ℂ)).re)
        ≤ M * (T * Real.exp ((‖z₀‖ + 1) * T)) :=
          mul_le_mul (hf_bdd t ht.1.le) hstep1 (mul_nonneg ht.1.le (Real.exp_pos _).le) hM0
      _ = B := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t _ z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * -(t : ℂ)) z := h1.cexp
    simpa [F, F', mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (f t)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.differentiableAt

private lemma integral_Ioi_exp_neg_mul {a T : ℝ} (ha : 0 < a) :
    (∫ t : ℝ in Set.Ioi T, Real.exp (-a * t)) = Real.exp (-a * T) / a := by
  have hderiv : ∀ t ∈ Set.Ici T,
      HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-a * x) / a) (-(Real.exp (-a * t) * -a) / a) t :=
      ((h1.exp).neg).div_const a
    rw [show -(Real.exp (-a * t) * -a) / a = Real.exp (-a * t) by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ ha.ne']] at h2
    exact h2
  have htend : Tendsto (fun x : ℝ => -Real.exp (-a * x) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -a * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 := Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg).div_const a
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) T) htend
  rw [h]
  ring

private lemma norm_laplace_tail_le {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) -
      (∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = -z.re * t := fun t => by simp [neg_mul]
  have hint_all : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono'
      (g := fun t : ℝ => M * Real.exp (-z.re * t))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul M)
      (hf_meas.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_pos _).le
  have hsplit : (∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) =
      (∫ t : ℝ in Set.Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ))) +
      (∫ t : ℝ in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hT)), Set.Ioc_union_Ioi_eq_Ioi hT]
  rw [intervalIntegral.integral_of_le hT, hsplit, add_sub_cancel_left]
  calc
    ‖∫ t : ℝ in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t : ℝ in Set.Ioi T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Set.Ioi T, M * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hT)).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul M) measurableSet_Ioi ?_
        intro t ht
        rw [norm_mul, Complex.norm_exp, hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_pos _).le
    _ = M * Real.exp (-z.re * T) / z.re := by
        rw [integral_const_mul, integral_Ioi_exp_neg_mul hz, mul_div_assoc]

private lemma norm_exp_mul_laplace_trunc_le {f : ℝ → ℂ} {M T : ℝ} (hT : 0 ≤ T)
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M) {z : ℂ} (hz : z.re < 0) :
    ‖Complex.exp ((T : ℂ) * z) *
      (∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ)))‖ ≤ M / (-z.re) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  have ha : 0 < -z.re := neg_pos.mpr hz
  have hre : ∀ t : ℝ, (-z * (t : ℂ)).re = (-z.re) * t := fun t => by simp [neg_mul]
  have h_int : (∫ t : ℝ in (0 : ℝ)..T, M * Real.exp ((-z.re) * t)) =
      M * (Real.exp ((-z.re) * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ Set.uIcc 0 T,
        HasDerivAt (fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re)) (Real.exp ((-z.re) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (-z.re) * x) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp ((-z.re) * x) / (-z.re))
          (Real.exp ((-z.re) * t) * (-z.re) / (-z.re)) t := (h1.exp).div_const (-z.re)
      rw [mul_div_cancel_right₀ _ ha.ne'] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hbound : ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp ((-z.re) * T) / (-z.re) := by
    calc
      ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, M * Real.exp ((-z.re) * t) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hT ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          rw [norm_mul, Complex.norm_exp, hre]
          exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_pos _).le
      _ = M * (Real.exp ((-z.re) * T) - 1) / (-z.re) := h_int
      _ ≤ M * Real.exp ((-z.re) * T) / (-z.re) := by
          gcongr
          linarith
  rw [norm_mul, Complex.norm_exp]
  have hreT : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreT]
  calc
    Real.exp (T * z.re) * ‖∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ Real.exp (T * z.re) * (M * Real.exp ((-z.re) * T) / (-z.re)) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = M / (-z.re) := by
        rw [mul_div_assoc', ← mul_assoc, mul_comm (Real.exp (T * z.re)) M, mul_assoc,
          ← Real.exp_add]
        have : T * z.re + (-z.re) * T = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

noncomputable def newmanK (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2

private lemma norm_newmanK_horiz {R x sgn : ℝ} (hR : 0 < R) (hx : |x| ≤ R)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖newmanK R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hz_ne : z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [z] at him
    rcases hsgn with rfl | rfl <;> simp [hR.ne'] at him
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hK : newmanK R z = ((x : ℂ) * ((x : ℂ) + (2 * sgn * R : ℝ) * I)) / ((R : ℂ) ^ 2 * z) := by
    unfold newmanK
    field_simp [hz_ne, hR_ne]
    simp only [z]
    push_cast
    ring_nf
    simp only [I_sq]
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn2
    linear_combination (R : ℂ) ^ 2 * (-hsgnC)
  rw [hK, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h1 : ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ ≤ 3 * R := by
    calc
      ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖((2 * sgn * R : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |2 * sgn * R| := by simp [Complex.norm_real]
      _ ≤ R + 2 * R := by
          have : |2 * sgn * R| = 2 * R := by
            rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 3 * R := by ring
  have h2 : R ≤ ‖z‖ := by
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hzim : |z.im| = R := by
      simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    linarith
  calc
    |x| * ‖(x : ℂ) + (2 * sgn * R : ℝ) * I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) := by gcongr
    _ = 3 * |x| / R ^ 2 := by field_simp [hR.ne']

private lemma norm_newmanK_vert {R y sgn : ℝ} (hR : 0 < R) (hy : |y| ≤ R)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖newmanK R (((sgn * R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
  set z : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * I
  have hz_ge : R ≤ ‖z‖ := by
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have hzre : |z.re| = R := by
      simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
    linarith
  have hz_le : ‖z‖ ≤ 2 * R := by
    calc
      ‖z‖ ≤ ‖((sgn * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |sgn * R| + |y| := by simp [Complex.norm_real]
      _ ≤ R + R := by
          have : |sgn * R| = R := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hR]
          linarith
      _ = 2 * R := by ring
  unfold newmanK
  calc
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z⁻¹‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ R⁻¹ + (2 * R) / R ^ 2 := by gcongr
    _ = 3 / R := by field_simp [hR.ne']; ring

private lemma newman_tauberian {f : ℝ → ℂ} {g : ℂ → ℂ} {M : ℝ} {U : Set ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M)
    (hU_open : IsOpen U)
    (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bdd 0 le_rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR_pos, hR_big⟩ : ∃ R : ℝ, 0 < R ∧ 24 * M / (2 * Real.pi * R) < ε / 2 := by
    refine ⟨max 1 (48 * M / (Real.pi * ε) + 1), by positivity, ?_⟩
    have hR1 : 48 * M / (Real.pi * ε) < max 1 (48 * M / (Real.pi * ε) + 1) := by
      have : 48 * M / (Real.pi * ε) < 48 * M / (Real.pi * ε) + 1 := by linarith
      exact this.trans_le (le_max_right _ _)
    have hRpos : 0 < max 1 (48 * M / (Real.pi * ε) + 1) := by positivity
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp hR1
    nlinarith [Real.pi_pos]
  have hK_comp : IsCompact (Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) R ×ℂ Set.Icc (-R) R ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  set δ : ℝ := min (δ₀ / 2) R
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) hR_pos
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      apply hthick
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℂ) + (z.im : ℂ) * I, ⟨by simp [hR_pos.le], by simpa using hz.2⟩, ?_⟩
      have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
        rw [dist_eq_norm]
        have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      rw [hdist, abs_of_neg hre]
      have h1 : -z.re ≤ δ := by linarith [hz.1.1]
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
  have hKg_cont : ContinuousOn (fun z => newmanK R z * g z)
      ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
    have hK_cont : ContinuousOn (newmanK R) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
      (continuousOn_inv₀.mono fun z hz => hz.2).add (continuousOn_id.div_const _)
    exact hK_cont.mul ((hg_diff.mono hrect_sub).continuousOn.mono Set.sdiff_subset)
  have h_top_bdd : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I)‖ ≤ C₁ := by
    have hc : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I))
        (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (R : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, by simp [hR_pos.le]⟩, ?_⟩
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have h_bot_bdd : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ Set.Icc (-δ) 0,
      ‖newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ C₂ := by
    have hc : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + ((-R : ℝ) : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, by simp [hR_pos.le]⟩, ?_⟩
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  have h_left_bdd : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ y ∈ Set.Icc (-R) R,
      ‖newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ C₃ := by
    have hc : ContinuousOn (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro y hy
      refine ⟨⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
  obtain ⟨C₁, hC₁, hC₁_le⟩ := h_top_bdd
  obtain ⟨C₂, hC₂, hC₂_le⟩ := h_bot_bdd
  obtain ⟨C₃, hC₃, hC₃_le⟩ := h_left_bdd
  have hG3_tend : Tendsto (fun T : ℝ => ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) / (2 * Real.pi))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (C₁ + C₂) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ => 2 * R * C₃ * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ha : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have hrew : (fun T : ℝ => -T * δ) = (fun T : ℝ => (-δ) * T) := by ext T; ring
        rw [hrew]
        exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ha).const_mul (2 * R * C₃)
    simpa using (h1.add h2).div_const (2 * Real.pi)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hG3_tend.eventually (gt_mem_nhds (half_pos hε))] with T hT_pos hT_err
  set gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc hT_pos.le hf_meas hf_bdd
  have hgT0 : gT 0 = ∫ t : ℝ in (0 : ℝ)..T, f t := by simp [gT]
  rw [dist_comm, dist_eq_norm, ← hgT0]
  let h : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) * (g z - gT z)
  have hh_diff : DifferentiableOn ℂ h U := by
    refine (((Differentiable.cexp (differentiable_id.const_mul (T : ℂ))).mul
      (differentiable_const 1 |>.add ((differentiable_pow 2).div_const ((R : ℂ) ^ 2)))).differentiableOn).mul
      (hg_diff.sub hgT_diff.differentiableOn)
  have hh0 : h 0 = g 0 - gT 0 := by simp [h]
  let F : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * (g z - gT z)
  let H : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * g z
  let HT : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * newmanK R z * gT z
  have hF_eq_hdiv : ∀ z : ℂ, z ≠ 0 → h z / z = F z := by
    intro z hz
    simp only [h, F, newmanK]
    field_simp [hz, ofReal_ne_zero.mpr hR_pos.ne']
  have hF_sub : ∀ z : ℂ, F z = H z - HT z := fun z => by simp only [F, H, HT]; ring
  have hcauchy : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) = rectB F (-δ) R (-R) R := by
    rw [← hh0, ← rectB_cauchy_zero hδ_pos hR_pos hU_open hrect_sub hh_diff]
    unfold rectB
    congr 1; congr 1; congr 1
    · exact intervalIntegral.integral_congr fun x _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    · exact intervalIntegral.integral_congr fun x _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.im h0; simp at this; linarith)
    · congr 1; exact intervalIntegral.integral_congr fun y _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
    · congr 1; exact intervalIntegral.integral_congr fun y _ => hF_eq_hdiv _ (fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)
  have hHT_R2 : rectB HT (-R) (-δ) (-R) R = 0 := by
    refine rectB_eq_zero_of_diff (by linarith) (by linarith) ?_
    have hK_diff : DifferentiableOn ℂ (newmanK R) (Set.Icc (-R) (-δ) ×ℂ Set.Icc (-R) R) := by
      refine DifferentiableOn.add (differentiableOn_inv.mono fun z hz h0 => ?_)
        (differentiable_id.div_const _).differentiableOn
      have hre := hz.1.2
      rw [h0] at hre
      simp at hre
      linarith
    exact (((Differentiable.cexp (differentiable_id.const_mul (T : ℂ))).differentiableOn).mul
      hK_diff).mul hgT_diff.differentiableOn
  have hint_H_horiz : ∀ y : ℝ, y = -R ∨ y = R →
      IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * I)) volume (-δ) 0 := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hc1 : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
        (Set.Icc (-δ) 0) := by fun_prop
    have hc2 : ContinuousOn (fun x : ℝ => newmanK R ((x : ℂ) + (y : ℂ) * I) *
        g ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro x hx
      refine ⟨⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR_pos]⟩, ?_⟩, hne x⟩
      rcases hy with rfl | rfl <;> simp [hR_pos.le]
    have hprod : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)) *
        (newmanK R ((x : ℂ) + (y : ℂ) * I) * g ((x : ℂ) + (y : ℂ) * I))) (Set.Icc (-δ) 0) :=
      hc1.mul hc2
    exact hprod.congr fun x _ => by simp only [H]; ring
  have hint_HT_horiz : ∀ y : ℝ, y = -R ∨ y = R → ∀ a b : ℝ,
      IntervalIntegrable (fun x : ℝ => HT ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy a b
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine Continuous.intervalIntegrable ?_ a b
    have hK_c : Continuous (fun x : ℝ => newmanK R ((x : ℂ) + (y : ℂ) * I)) :=
      (Continuous.inv₀ (by fun_prop) hne).add
        ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).div_const _)
    exact (((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul hK_c).mul
      (hgT_diff.continuous.comp (by fun_prop)))
  have hint_F_horiz : ∀ y : ℝ, y = -R ∨ y = R → ∀ a b : ℝ, -δ ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy a b ha hab hb
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h0 => by
      have := congrArg Complex.im h0; simp at this; rcases hy with rfl | rfl <;> linarith
    refine ContinuousOn.intervalIntegrable ?_
    have hcF : ContinuousOn F ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
      have hc1 : ContinuousOn (fun z => Complex.exp ((T : ℂ) * z))
          ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by fun_prop
      have hc2 : ContinuousOn (newmanK R) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
        (continuousOn_inv₀.mono fun z hz => hz.2).add (continuousOn_id.div_const _)
      have hc3 : ContinuousOn (fun z => g z - gT z) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
        ((hg_diff.mono hrect_sub).continuousOn.sub hgT_diff.continuous.continuousOn).mono Set.sdiff_subset
      exact (hc1.mul hc2).mul hc3
    refine hcF.comp (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    refine ⟨⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, ?_⟩, hne x⟩
    rcases hy with rfl | rfl <;> simp [hR_pos.le]
  have hint_H_left : IntervalIntegrable (fun y : ℝ => H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    have hc1 : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
        (Set.Icc (-R) R) := by fun_prop
    have hc2 : ContinuousOn (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) *
        g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
      refine hKg_cont.comp (by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).continuousOn ?_
      intro y hy
      refine ⟨⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩, ?_⟩
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hprod : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
        (newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) (Set.Icc (-R) R) :=
      hc1.mul hc2
    exact hprod.congr fun y _ => by simp only [H]; ring
  have hint_HT_left : IntervalIntegrable (fun y : ℝ => HT (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) volume (-R) R := by
    refine Continuous.intervalIntegrable ?_ (-R) R
    have hne : ∀ y : ℝ, ((-δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hK_c : Continuous (fun y : ℝ => newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) :=
      (Continuous.inv₀ (by fun_prop) hne).add
        ((by fun_prop : Continuous (fun y : ℝ => ((-δ : ℝ) : ℂ) + (y : ℂ) * I)).div_const _)
    exact (((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul hK_c).mul
      (hgT_diff.continuous.comp (by fun_prop)))
  let I1b : ℂ := ∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I1t : ℂ := ∫ x : ℝ in (0 : ℝ)..R, F ((x : ℂ) + (R : ℂ) * I)
  let I1r : ℂ := I * (∫ y : ℝ in (-R)..R, F ((R : ℂ) + (y : ℂ) * I))
  let I2b : ℂ := ∫ x : ℝ in (-R)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I2t : ℂ := ∫ x : ℝ in (-R)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)
  let I2l : ℂ := I * (∫ y : ℝ in (-R)..R, HT (((-R : ℝ) : ℂ) + (y : ℂ) * I))
  let I3b : ℂ := ∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
  let I3t : ℂ := ∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)
  let I3l : ℂ := I * (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I))
  have hdecomp : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
      (I1b - I1t + I1r) + (-I2b + I2t + I2l) + (I3b - I3t - I3l) := by
    have hcomb : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
        rectB F (-δ) R (-R) R - rectB HT (-R) (-δ) (-R) R := by
      rw [hcauchy, hHT_R2, sub_zero]
    rw [hcomb]
    unfold rectB
    have hFb := (intervalIntegral.integral_add_adjacent_intervals
      (hint_F_horiz (-R) (Or.inl rfl) (-δ) 0 le_rfl (by linarith) hR_pos.le)
      (hint_F_horiz (-R) (Or.inl rfl) 0 R (by linarith) hR_pos.le le_rfl)).symm
    have hFt := (intervalIntegral.integral_add_adjacent_intervals
      (hint_F_horiz R (Or.inr rfl) (-δ) 0 le_rfl (by linarith) hR_pos.le)
      (hint_F_horiz R (Or.inr rfl) 0 R (by linarith) hR_pos.le le_rfl)).symm
    rw [hFb, hFt]
    have hF_bot_mid : (∫ x : ℝ in (-δ)..(0 : ℝ), F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        I3b - (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub (hint_H_horiz (-R) (Or.inl rfl))
        (hint_HT_horiz (-R) (Or.inl rfl) (-δ) 0)
    have hF_top_mid : (∫ x : ℝ in (-δ)..(0 : ℝ), F ((x : ℂ) + (R : ℂ) * I)) =
        I3t - (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub (hint_H_horiz R (Or.inr rfl))
        (hint_HT_horiz R (Or.inr rfl) (-δ) 0)
    have hF_left_mid : (∫ y : ℝ in (-R)..R, F (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in (-R)..R, H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, HT (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
      simp_rw [hF_sub]
      exact intervalIntegral.integral_sub hint_H_left hint_HT_left
    have hHT_bot : (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) = I2b :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_HT_horiz (-R) (Or.inl rfl) (-R) (-δ))
        (hint_HT_horiz (-R) (Or.inl rfl) (-δ) 0)
    have hHT_top : (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + (R : ℂ) * I)) +
        (∫ x : ℝ in (-δ)..(0 : ℝ), HT ((x : ℂ) + (R : ℂ) * I)) = I2t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_HT_horiz R (Or.inr rfl) (-R) (-δ))
        (hint_HT_horiz R (Or.inr rfl) (-δ) 0)
    rw [hF_bot_mid, hF_top_mid, hF_left_mid]
    dsimp only [I1b, I1t, I1r, I2l, I3l]
    linear_combination -hHT_bot + hHT_top
  have hF_point_horiz : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ x ∈ Set.uIoc (0 : ℝ) R,
      ‖F ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
    intro sgn hsgn x hx
    rw [Set.uIoc_of_le hR_pos.le] at hx
    set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
    have hzre : z.re = x := by simp [z]
    have hxpos : 0 < x := hx.1
    have hK := norm_newmanK_horiz hR_pos (by rw [abs_of_pos hxpos]; exact hx.2) hsgn
    have htail : ‖g z - gT z‖ ≤ M * Real.exp (-x * T) / x := by
      rw [hg_eq z (by linarith [hzre])]
      simpa [hzre, gT] using norm_laplace_tail_le hT_pos.le hf_meas hf_bdd (z := z) (by linarith [hzre])
    have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * x) := by
      rw [Complex.norm_exp]; simp [z]
    simp only [F, norm_mul, hexp]
    rw [abs_of_pos hxpos] at hK
    calc
      Real.exp (T * x) * ‖newmanK R z‖ * ‖g z - gT z‖
        ≤ Real.exp (T * x) * (3 * x / R ^ 2) * (M * Real.exp (-x * T) / x) := by gcongr
      _ = 3 * M / R ^ 2 := by
          rw [show -x * T = -(T * x) by ring, Real.exp_neg]
          have hexp_ne : Real.exp (T * x) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hxpos.ne', hR_pos.ne', hexp_ne]
  have hG1_bot : ‖I1b‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (a := 0) (b := R) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hF_point_horiz (-1) (Or.inr rfl) x hx
        simpa [neg_one_mul] using h1)
    rw [sub_zero, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG1_top : ‖I1t‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I)) (a := 0) (b := R) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hF_point_horiz 1 (Or.inl rfl) x hx
        simpa [one_mul] using h1)
    rw [sub_zero, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG1_right : ‖I1r‖ ≤ 6 * M / R := by
    dsimp only [I1r]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => F ((R : ℂ) + (y : ℂ) * I)) (a := -R) (b := R) (C := 3 * M / R ^ 2)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        set z : ℂ := (R : ℂ) + (y : ℂ) * I
        have hzre : z.re = R := by simp [z]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hK := norm_newmanK_vert hR_pos hyabs (Or.inl rfl)
        simp only [one_mul] at hK
        have htail : ‖g z - gT z‖ ≤ M * Real.exp (-R * T) / R := by
          rw [hg_eq z (by linarith [hzre])]
          simpa [hzre, gT] using norm_laplace_tail_le hT_pos.le hf_meas hf_bdd (z := z) (by linarith [hzre])
        have hexp : ‖Complex.exp ((T : ℂ) * z)‖ = Real.exp (T * R) := by
          rw [Complex.norm_exp]; simp [z]
        simp only [F, norm_mul, hexp]
        calc
          Real.exp (T * R) * ‖newmanK R z‖ * ‖g z - gT z‖
            ≤ Real.exp (T * R) * (3 / R) * (M * Real.exp (-R * T) / R) := by gcongr
          _ = 3 * M / R ^ 2 := by
              rw [show -R * T = -(T * R) by ring, Real.exp_neg]
              have hexp_ne : Real.exp (T * R) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hR_pos.ne', hexp_ne])
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    exact h.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hHT_point_horiz : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ x ∈ Set.uIoc (-R) (0 : ℝ),
      ‖HT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
    intro sgn hsgn x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
    rcases eq_or_lt_of_le hx.2 with rfl | hxneg
    · have hK0 : newmanK R z = 0 := by
        have hK := norm_newmanK_horiz hR_pos (x := 0) (by simp [hR_pos.le]) hsgn
        simp only [abs_zero, mul_zero, zero_div] at hK
        exact norm_le_zero_iff.mp hK
      simp only [HT, hK0, mul_zero, zero_mul, norm_zero]
      positivity
    · have hnx : 0 < -x := neg_pos.mpr hxneg
      have hzre : z.re = x := by simp [z]
      have hxabs : |x| = -x := abs_of_neg hxneg
      have hK := norm_newmanK_horiz hR_pos (by rw [hxabs]; linarith [hx.1]) hsgn
      rw [hxabs] at hK
      have htr := norm_exp_mul_laplace_trunc_le hT_pos.le hf_bdd (z := z) (by linarith [hzre])
      rw [hzre] at htr
      have hrew : HT z = newmanK R z * (Complex.exp ((T : ℂ) * z) * gT z) := by
        simp only [HT]; ring
      rw [hrew, norm_mul]
      calc
        ‖newmanK R z‖ * ‖Complex.exp ((T : ℂ) * z) * gT z‖
          ≤ (3 * (-x) / R ^ 2) * (M / (-x)) :=
            mul_le_mul hK htr (norm_nonneg _) (by positivity)
        _ = 3 * M / R ^ 2 := by
            field_simp [hxneg.ne, hR_pos.ne']
  have hG2_bot : ‖I2b‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => HT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (a := -R) (b := 0) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hHT_point_horiz (-1) (Or.inr rfl) x hx
        simpa [neg_one_mul] using h1)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG2_top : ‖I2t‖ ≤ 3 * M / R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => HT ((x : ℂ) + (R : ℂ) * I)) (a := -R) (b := 0) (C := 3 * M / R ^ 2)
      (fun x hx => by
        have h1 := hHT_point_horiz 1 (Or.inl rfl) x hx
        simpa [one_mul] using h1)
    rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos] at h
    exact h.trans_eq (by field_simp [hR_pos.ne'])
  have hG2_left : ‖I2l‖ ≤ 6 * M / R := by
    dsimp only [I2l]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => HT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (a := -R) (b := R) (C := 3 * M / R ^ 2)
      (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
        have hzre : z.re = -R := by simp [z]
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hK := norm_newmanK_vert hR_pos hyabs (Or.inr rfl)
        simp only [neg_one_mul] at hK
        have htr := norm_exp_mul_laplace_trunc_le hT_pos.le hf_bdd (z := z) (by linarith [hzre])
        rw [hzre, neg_neg] at htr
        have hrew : HT z = newmanK R z * (Complex.exp ((T : ℂ) * z) * gT z) := by
          simp only [HT]; ring
        rw [hrew, norm_mul]
        calc
          ‖newmanK R z‖ * ‖Complex.exp ((T : ℂ) * z) * gT z‖
            ≤ (3 / R) * (M / R) := by gcongr
          _ = 3 * M / R ^ 2 := by field_simp [hR_pos.ne'])
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    exact h.trans_eq (by field_simp [hR_pos.ne']; ring)
  have h_exp_int : (∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x)) ≤ 1 / T := by
    have hderiv : ∀ x ∈ Set.uIcc (-δ) 0,
        HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
        simpa using (hasDerivAt_id x).const_mul T
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x) * T / T) x :=
        (h1.exp).div_const T
      rw [mul_div_cancel_right₀ _ hT_pos.ne'] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (T * -δ) / T := by positivity
    linarith
  have hG3_bot : ‖I3b‖ ≤ C₂ / T := by
    dsimp only [I3b]
    calc
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), C₂ * Real.exp (T * x) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hrew : H ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
              Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) *
              (newmanK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) := by
            simp only [H]; ring
          rw [hrew, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)).re = T * x := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₂_le x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      _ = C₂ * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ C₂ * (1 / T) := mul_le_mul_of_nonneg_left h_exp_int hC₂
      _ = C₂ / T := by ring
  have hG3_top : ‖I3t‖ ≤ C₁ / T := by
    dsimp only [I3t]
    calc
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), C₁ * Real.exp (T * x) := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine Filter.Eventually.of_forall fun x hx => ?_
          have hrew : H ((x : ℂ) + (R : ℂ) * I) =
              Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) *
              (newmanK R ((x : ℂ) + (R : ℂ) * I) * g ((x : ℂ) + (R : ℂ) * I)) := by
            simp only [H]; ring
          rw [hrew, norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)).re = T * x := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC₁_le x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
      _ = C₁ * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
      _ ≤ C₁ * (1 / T) := mul_le_mul_of_nonneg_left h_exp_int hC₁
      _ = C₁ / T := by ring
  have hG3_left : ‖I3l‖ ≤ 2 * R * C₃ * Real.exp (-T * δ) := by
    dsimp only [I3l]
    rw [norm_mul, norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => H (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (a := -R) (b := R)
      (C := C₃ * Real.exp (-T * δ)) (fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hrew : H (((-δ : ℝ) : ℂ) + (y : ℂ) * I) =
            Complex.exp ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) *
            (newmanK R (((-δ : ℝ) : ℂ) + (y : ℂ) * I) * g (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) := by
          simp only [H]; ring
        rw [hrew, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * (((-δ : ℝ) : ℂ) + (y : ℂ) * I)).re = -T * δ := by simp
        rw [hre, mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₃_le y ⟨hy.1.le, hy.2⟩) (Real.exp_pos _).le)
    have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at h
    linarith
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have htotal : 2 * Real.pi * ‖g 0 - gT 0‖ ≤
      24 * M / R + ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) := by
    rw [← hnorm_lhs, hdecomp]
    have htri1 := norm_add_le ((I1b - I1t + I1r) + (-I2b + I2t + I2l)) (I3b - I3t - I3l)
    have htri2 := norm_add_le (I1b - I1t + I1r) (-I2b + I2t + I2l)
    have hsum12 : 3 * M / R + 3 * M / R + 6 * M / R = 12 * M / R := by ring
    have hsum24 : 12 * M / R + 12 * M / R = 24 * M / R := by ring
    have hg1 : ‖I1b - I1t + I1r‖ ≤ 12 * M / R := by
      have ha := norm_add_le (I1b - I1t) I1r
      have hb := norm_sub_le I1b I1t
      linarith
    have hg2 : ‖-I2b + I2t + I2l‖ ≤ 12 * M / R := by
      have ha := norm_add_le (-I2b + I2t) I2l
      have hb := norm_add_le (-I2b) I2t
      rw [norm_neg] at hb
      linarith
    have hg3 : ‖I3b - I3t - I3l‖ ≤ (C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ) := by
      have ha := norm_sub_le (I3b - I3t) I3l
      have hb := norm_sub_le I3b I3t
      rw [add_div]
      linarith
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖g 0 - gT 0‖ ≤ 24 * M / (2 * Real.pi * R) +
      ((C₁ + C₂) / T + 2 * R * C₃ * Real.exp (-T * δ)) / (2 * Real.pi) := by
    have h1 := (div_le_div_iff_of_pos_right hpi).mpr htotal
    rw [mul_div_cancel_left₀ _ hpi.ne', add_div, div_div, mul_comm R (2 * Real.pi)] at h1
    exact h1
  linarith

private lemma tendsto_div_self_of_monotone_of_integral_tendsto {A : ℝ → ℝ} {L : ℝ}
    (hA_mono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → A x ≤ A y)
    (hA_int : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume 0 T)
    (hL : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, (A (Real.exp t) / Real.exp t - 1))
      atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => A x / x) atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun T => ∫ t : ℝ in (0 : ℝ)..T, (A (Real.exp t) / Real.exp t - 1)
  have hF_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      F b - F a = ∫ t : ℝ in a..b, (A (Real.exp t) / Real.exp t - 1) := by
    intro a b ha hab
    have hint_ab : IntervalIntegrable (fun t : ℝ => A (Real.exp t) / Real.exp t - 1) volume a b := by
      refine (hA_int b (ha.trans hab)).mono_set ?_
      rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc_left ha
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hA_int a ha) hint_ab
    dsimp only [F]
    linarith
  have hint_exp_sub : ∀ (r a b : ℝ),
      (∫ s : ℝ in a..b, (r * Real.exp (a - s) - 1)) =
      r * (1 - Real.exp (a - b)) - (b - a) := by
    intro r a b
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => -r * Real.exp (a - t) - t) (r * Real.exp (a - s) - 1) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => a - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub a
      have h2 : HasDerivAt (fun t : ℝ => -r * Real.exp (a - t) - t)
          (-r * (Real.exp (a - s) * -1) - 1) s := ((h1.exp).const_mul (-r)).sub (hasDerivAt_id s)
      rw [show -r * (Real.exp (a - s) * -1) - 1 = r * Real.exp (a - s) - 1 by ring] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, Real.exp_zero, mul_one]
    ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have h_upper : ∀ᶠ x : ℝ in atTop, A x / x < 1 + δ := by
    set r : ℝ := 1 + δ
    have hr_gt1 : 1 < r := by linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    set c : ℝ := (r - 1) - Real.log r
    have hc_pos : 0 < c := by
      have := Real.log_lt_sub_one_of_pos (by linarith : 0 < r) hr_gt1.ne'
      linarith
    have hdiff_tend : Tendsto (fun t : ℝ => F (t + Real.log r) - F t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => F (t + Real.log r)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_add_const_right atTop (Real.log r) tendsto_id)
      simpa using h1.sub hL
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdiff_tend.eventually (gt_mem_nhds hc_pos))
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ 0), fun x hx => ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    set t : ℝ := Real.log x
    have ht_ge_T0 : T₀ ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ 0)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_left T₀ 0).trans h1
    have ht_nonneg : 0 ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ 0)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_right T₀ 0).trans h1
    have hexpt : Real.exp t = x := Real.exp_log hx_pos
    by_contra hnot
    push Not at hnot
    have hAt : r * Real.exp t ≤ A (Real.exp t) := by
      rw [hexpt]
      exact (le_div_iff₀ hx_pos).mp hnot
    have hint_ab : IntervalIntegrable (fun s : ℝ => A (Real.exp s) / Real.exp s - 1)
        volume t (t + Real.log r) := by
      refine (hA_int (t + Real.log r) (by linarith)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left ht_nonneg
    have hmono_int : (∫ s : ℝ in t..(t + Real.log r), (r * Real.exp (t - s) - 1)) ≤
        ∫ s : ℝ in t..(t + Real.log r), (A (Real.exp s) / Real.exp s - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) hint_ab fun s hs => ?_
      have h1_le_et : 1 ≤ Real.exp t := Real.one_le_exp ht_nonneg
      have het_le_es : Real.exp t ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
      have hAs : r * Real.exp t ≤ A (Real.exp s) := hAt.trans (hA_mono h1_le_et het_le_es)
      have hdiv : r * Real.exp (t - s) ≤ A (Real.exp s) / Real.exp s := by
        rw [Real.exp_sub, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAs (Real.exp_pos s).le
      linarith
    rw [← hF_sub ht_nonneg (by linarith), hint_exp_sub] at hmono_int
    have hr_eval : r * (1 - Real.exp (t - (t + Real.log r))) - (t + Real.log r - t) = c := by
      rw [show t - (t + Real.log r) = -Real.log r by ring, Real.exp_neg,
        Real.exp_log (by linarith : 0 < r)]
      field_simp [(by linarith : r ≠ 0)]
      dsimp only [c]
      ring
    rw [hr_eval] at hmono_int
    linarith [hT₀ t ht_ge_T0]
  have h_lower : ∀ᶠ x : ℝ in atTop, 1 - δ < A x / x := by
    set μ : ℝ := 1 - δ
    have hμ_pos : 0 < μ := by linarith
    have hμ_lt1 : μ < 1 := by linarith
    set hstep : ℝ := -Real.log μ
    have hh_pos : 0 < hstep := neg_pos.mpr (Real.log_neg hμ_pos hμ_lt1)
    set c' : ℝ := (μ - 1) - Real.log μ
    have hc'_pos : 0 < c' := by
      have := Real.log_lt_sub_one_of_pos hμ_pos hμ_lt1.ne
      linarith
    have hdiff_tend : Tendsto (fun t : ℝ => F t - F (t - hstep)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => F (t - hstep)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_add_const_right atTop (-hstep) tendsto_id)
      simpa using hL.sub h1
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hdiff_tend.eventually (lt_mem_nhds (neg_lt_zero.mpr hc'_pos)))
    refine eventually_atTop.mpr ⟨Real.exp (max T₀ hstep), fun x hx => ?_⟩
    have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
    set t : ℝ := Real.log x
    have ht_ge_T0 : T₀ ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ hstep)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_left T₀ hstep).trans h1
    have ht_ge_h : hstep ≤ t := by
      have h1 : Real.log (Real.exp (max T₀ hstep)) ≤ t := Real.log_le_log (Real.exp_pos _) hx
      rw [Real.log_exp] at h1
      exact (le_max_right T₀ hstep).trans h1
    have hexpt : Real.exp t = x := Real.exp_log hx_pos
    by_contra hnot
    push Not at hnot
    have hAt : A (Real.exp t) ≤ μ * Real.exp t := by
      rw [hexpt]
      exact (div_le_iff₀ hx_pos).mp hnot
    have hint_ab : IntervalIntegrable (fun s : ℝ => A (Real.exp s) / Real.exp s - 1)
        volume (t - hstep) t := by
      refine (hA_int t (by linarith)).mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc_left (by linarith)
    have hmono_int : (∫ s : ℝ in (t - hstep)..t, (A (Real.exp s) / Real.exp s - 1)) ≤
        ∫ s : ℝ in (t - hstep)..t, (μ * Real.exp (t - s) - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint_ab
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
      have h1_le_es : 1 ≤ Real.exp s := Real.one_le_exp (by linarith [hs.1])
      have hes_le_et : Real.exp s ≤ Real.exp t := Real.exp_le_exp.mpr hs.2
      have hAs : A (Real.exp s) ≤ μ * Real.exp t := (hA_mono h1_le_es hes_le_et).trans hAt
      have hdiv : A (Real.exp s) / Real.exp s ≤ μ * Real.exp (t - s) := by
        rw [Real.exp_sub, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hAs (Real.exp_pos s).le
      linarith
    have h_eval_lower : (∫ s : ℝ in (t - hstep)..t, (μ * Real.exp (t - s) - 1)) = -c' := by
      have hderiv : ∀ s ∈ Set.uIcc (t - hstep) t,
          HasDerivAt (fun u : ℝ => -μ * Real.exp (t - u) - u) (μ * Real.exp (t - s) - 1) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub t
        have h2 : HasDerivAt (fun u : ℝ => -μ * Real.exp (t - u) - u)
            (-μ * (Real.exp (t - s) * -1) - 1) s := ((h1.exp).const_mul (-μ)).sub (hasDerivAt_id s)
        rw [show -μ * (Real.exp (t - s) * -1) - 1 = μ * Real.exp (t - s) - 1 by ring] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [sub_self, Real.exp_zero, mul_one, show t - (t - hstep) = hstep by ring]
      have hexph : Real.exp hstep = μ⁻¹ := by
        dsimp only [hstep]
        rw [Real.exp_neg, Real.exp_log hμ_pos]
      rw [hexph]
      dsimp only [c', hstep]
      field_simp [hμ_pos.ne']
      ring
    rw [← hF_sub (by linarith) (by linarith), h_eval_lower] at hmono_int
    linarith [hT₀ t ht_ge_T0]
  filter_upwards [h_upper, h_lower] with x hup hlo
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma laplace_step_eq_LSeries_div {a : ℕ → ℂ}
    (hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ => (n : ℝ))
    {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ),
      ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) / (Real.exp t : ℂ)) * Complex.exp (-z * (t : ℂ))) =
    LSeries a (z + 1) / (z + 1) := by
  set s : ℂ := z + 1
  have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
  have hs_ne : s ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hO' : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simpa using hO
  have hL := LSeries_eq_mul_integral' a zero_le_one hs_re hO'
  have hdiv : LSeries a s / s =
      ∫ u : ℝ in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊u⌋₊, a k) * (u : ℂ) ^ (-(s + 1)) := by
    rw [hL, mul_div_cancel_left₀ _ hs_ne]
  rw [hdiv]
  have hcomp := MeasureTheory.integral_comp_exp_Ioi
    (fun u : ℝ => (∑ k ∈ Icc 1 ⌊u⌋₊, a k) * (u : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [Complex.real_smul]
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
  rw [hcpow, Complex.ofReal_exp]
  have hexp_eq : Complex.exp (t : ℂ) * Complex.exp (-(s + 1) * (t : ℂ)) =
      (Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [s]
    ring
  rw [div_eq_mul_inv]
  calc
    (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * (Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ))
      = (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * ((Complex.exp (t : ℂ))⁻¹ * Complex.exp (-z * (t : ℂ))) := by ring
    _ = (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * (Complex.exp (t : ℂ) * Complex.exp (-(s + 1) * (t : ℂ))) := by
        rw [hexp_eq]
    _ = Complex.exp (t : ℂ) * ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) * Complex.exp (-(s + 1) * (t : ℂ))) := by ring

private lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ))) = z⁻¹ := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z)
        (-(Complex.exp (-z * (t : ℂ)) * -z) / z) t := ((h1.cexp).neg).div_const z
    rw [show -(Complex.exp (-z * (t : ℂ)) * -z) / z = Complex.exp (-z * (t : ℂ)) by
      rw [mul_neg, neg_neg, mul_div_cancel_right₀ _ hz_ne]] at h2
    exact h2
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono' (g := fun t : ℝ => Real.exp (-z.re * t))
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [neg_mul]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ => -z.re * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.exp (-z.re * x) / ‖z‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).div_const ‖z‖
    refine h2.congr fun x => ?_
    rw [norm_div, norm_neg, Complex.norm_exp]
    simp [neg_mul]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, neg_div, neg_neg, one_div] at h
  exact h

private lemma measurable_step_sum {α : Type*} [AddCommMonoid α] [MeasurableSpace α]
    (a : ℕ → α) : Measurable (fun t : ℝ => ∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, a k) := by
  have h1 : Measurable (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) := measurable_of_countable _
  exact h1.comp (Nat.measurable_floor.comp Real.measurable_exp)

/- ### Section 2: Prime Number Theorem in Arithmetic Progressions -/

noncomputable def psiAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a k

noncomputable def thetaAP {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass a p

lemma psiAP_nonneg {q : ℕ} (a : ZMod q) (x : ℝ) : 0 ≤ psiAP a x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _

lemma psiAP_le_psi {q : ℕ} (a : ZMod q) (x : ℝ) : psiAP a x ≤ Chebyshev.psi x := by
  unfold psiAP Chebyshev.psi
  have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc]
  exact Finset.sum_le_sum fun k _ => ArithmeticFunction.vonMangoldt.residueClass_le a k

lemma psiAP_sub_thetaAP_le {q : ℕ} (a : ZMod q) (x : ℝ) :
    0 ≤ psiAP a x - thetaAP a x ∧ psiAP a x - thetaAP a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  unfold psiAP thetaAP Chebyshev.psi Chebyshev.theta
  have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc]
  have hsub1 : (∑ k ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a k) -
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass a p) =
      ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt.residueClass a k := by
    have := Finset.sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt.residueClass a k)
    linarith
  have hsub2 : (∑ k ∈ Ioc 0 ⌊x⌋₊, Λ k) -
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ k.Prime), Λ k := by
    have hlog : ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) =
        ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Λ p :=
      Finset.sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [hlog]
    have := Finset.sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) Nat.Prime (fun k => Λ k)
    linarith
  rw [hsub1, hsub2]
  exact ⟨Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a k,
    Finset.sum_le_sum fun k _ => ArithmeticFunction.vonMangoldt.residueClass_le a k⟩

lemma psiAP_pnt {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (q.totient : ℝ) * psiAP a x / x) atTop (𝓝 1) := by
  have hq_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hqC_ne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let f : ℝ → ℂ := fun t => (((q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)
  let G : ℂ → ℂ := fun z =>
    ((q.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (z + 1) - 1) / (z + 1)
  let U : Set ℂ :=
    {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ q (z + 1) ≠ 0 ∧
      (∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0) ∧
      z + 1 ≠ 0}
  have hL1_diff : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ q) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ q (z + 1) ≠ 0} :=
      isOpen_ne.preimage (hL1_diff.continuous.comp (continuous_id.add continuous_const))
    have h2 : IsOpen {z : ℂ | ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
      have heq : {z : ℂ | ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
          ⋂ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
            {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
        ext z; simp
      rw [heq]
      refine isOpen_biInter_finset fun χ hχ => ?_
      have hne1 : χ ≠ 1 := by simpa using hχ
      exact isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction hne1).continuous.comp
        (continuous_id.add continuous_const))
    have h3 : IsOpen {z : ℂ | z + 1 ≠ 0} := isOpen_ne.preimage (continuous_id.add continuous_const)
    exact h1.inter (h2.inter h3)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    change 0 ≤ z.re at hz
    have hs_re : (1 : ℝ) ≤ (z + 1).re := by simp; linarith
    refine ⟨?_, ?_, fun h0 => by have := congrArg Complex.re h0; simp at this; linarith⟩
    · by_cases h1 : z + 1 = 1
      · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1]
        exact mul_ne_zero (sub_ne_zero.mpr h1)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q)
            (Or.inr h1) hs_re)
    · intro χ hne1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne1) hs_re
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hcomp1 : DifferentiableAt ℂ (fun w => DirichletCharacter.LFunctionTrivChar₁ q (w + 1)) z :=
      (hL1_diff (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    have hcomp1_d : DifferentiableAt ℂ (fun w => deriv (DirichletCharacter.LFunctionTrivChar₁ q) (w + 1)) z :=
      (hL1_diff.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
    have hterm1 : DifferentiableAt ℂ
        (fun w => -deriv (DirichletCharacter.LFunctionTrivChar₁ q) (w + 1) /
          DirichletCharacter.LFunctionTrivChar₁ q (w + 1)) z :=
      hcomp1_d.neg.div hcomp1 hz.1
    have haux : DifferentiableAt ℂ
        (fun w => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (w + 1)) z := by
      unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
      refine (differentiableAt_const _).fun_mul (hterm1.fun_sub ?_)
      refine DifferentiableAt.fun_sum fun χ hχ => ?_
      have hne1 : χ ≠ 1 := by simpa using hχ
      have hL := DirichletCharacter.differentiable_LFunction hne1
      have hc : DifferentiableAt ℂ (fun w => DirichletCharacter.LFunction χ (w + 1)) z :=
        (hL (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
      have hcd : DifferentiableAt ℂ (fun w => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
        (hL.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
      exact ((differentiableAt_const _).fun_mul hcd).fun_div hc (hz.2.1 χ hne1)
    exact ((((differentiableAt_const _).fun_mul haux).fun_sub (differentiableAt_const 1)).fun_div
      (differentiableAt_id.fun_add (differentiableAt_const 1)) hz.2.2).differentiableWithinAt
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have hm : Measurable (fun t : ℝ => psiAP a (Real.exp t)) :=
      measurable_step_sum (fun k => ArithmeticFunction.vonMangoldt.residueClass a k)
    exact (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.mul hm).div Real.measurable_exp).sub measurable_const)).aestronglyMeasurable
  set M : ℝ := (q.totient : ℝ) * (Real.log 4 + 4) + 1
  have hf_bdd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M := by
    intro t _
    simp only [f, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have h0 : 0 ≤ (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_nonneg a _)) hpos.le
    have h1 : psiAP a (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
      (psiAP_le_psi a _).trans (Chebyshev.psi_le_const_mul_self hpos.le)
    have h2 : (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t ≤ (q.totient : ℝ) * (Real.log 4 + 4) := by
      rw [div_le_iff₀ hpos]
      calc
        (q.totient : ℝ) * psiAP a (Real.exp t)
          ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp t) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (q.totient : ℝ) * (Real.log 4 + 4) * Real.exp t := by ring
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hqt : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    dsimp only [M]
    constructor <;> nlinarith
  have hO_res : (fun n : ℕ => ∑ k ∈ Icc 1 n,
      ‖((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound ((q.totient : ℝ) * (Real.log 4 + 4))
      (eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    have hsum : (∑ k ∈ Icc 1 n, ‖((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)‖) =
        (q.totient : ℝ) * psiAP a n := by
      unfold psiAP
      rw [Nat.floor_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ArithmeticFunction.vonMangoldt.residueClass_nonneg a k))]
    rw [hsum, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_nonneg a _)),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    have h1 := (psiAP_le_psi a n).trans (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
    calc
      (q.totient : ℝ) * psiAP a n ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (q.totient : ℝ) * (Real.log 4 + 4) * (n : ℝ) := by ring
  have hG_eq : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t : ℝ in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs_re : (1 : ℝ) < s.re := by simp [s, hz]
    have hs_ne0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have hG_L : G z =
        LSeries (fun k => ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) s / s - z⁻¹ := by
      have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha
        (show s ∈ {w : ℂ | 1 < w.re} from hs_re)
      have hLscale :
          LSeries (fun k => ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) s =
          (q.totient : ℂ) * LSeries (fun k => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) s := by
        have hrew : (fun k => ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) =
            (q.totient : ℂ) • (fun k => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) := by
          ext k; simp
        rw [hrew, LSeries_smul]
      dsimp only [G]
      change ((q.totient : ℂ) * ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a s - 1) / s = _
      rw [heq, hLscale]
      dsimp only
      have hs1 : s - 1 = z := by dsimp only [s]; ring
      rw [hs1]
      have hs_eq : s = z + 1 := rfl
      field_simp [hs_ne0, hz_ne, hqC_ne]
      rw [hs_eq]
      ring
    rw [hG_L, ← laplace_step_eq_LSeries_div hO_res hz, ← integral_Ioi_cexp_neg_mul hz]
    have hint1 : IntegrableOn (fun t : ℝ =>
        ((∑ k ∈ Icc 1 ⌊Real.exp t⌋₊,
            ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) /
          (Real.exp t : ℂ)) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
      refine Integrable.mono'
        (g := fun t : ℝ => ((q.totient : ℝ) * (Real.log 4 + 4)) * Real.exp (-z.re * t))
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _)
        (((measurable_step_sum _).div
          (Complex.continuous_ofReal.measurable.comp Real.measurable_exp)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊,
            ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) =
          (((q.totient : ℝ) * psiAP a (Real.exp t) : ℝ) : ℂ) := by
        unfold psiAP; push_cast; rw [Finset.mul_sum]
      rw [hsum, ← ofReal_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_nonneg a _)) (Real.exp_pos t).le),
        Complex.norm_exp]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have h1 := (psiAP_le_psi a (Real.exp t)).trans (Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le)
      have h2 : (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t ≤ (q.totient : ℝ) * (Real.log 4 + 4) := by
        rw [div_le_iff₀ (Real.exp_pos t)]
        calc
          (q.totient : ℝ) * psiAP a (Real.exp t)
            ≤ (q.totient : ℝ) * ((Real.log 4 + 4) * Real.exp t) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (q.totient : ℝ) * (Real.log 4 + 4) * Real.exp t := by ring
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
      refine Integrable.mono' (g := fun t : ℝ => Real.exp (-z.re * t))
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Complex.norm_exp]; simp [neg_mul]
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hsum : (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊,
          ((q.totient : ℝ) * ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) =
        (((q.totient : ℝ) * psiAP a (Real.exp t) : ℝ) : ℂ) := by
      unfold psiAP; push_cast; rw [Finset.mul_sum]
    simp only [f, hsum]
    push_cast
    ring
  have hnewm := newman_tauberian hf_meas hf_bdd hU_open hU_sub hG_diff hG_eq
  have hre_tend : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T,
      ((q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1)) atTop (𝓝 (G 0).re) := by
    have h := (Complex.continuous_re.tendsto (G 0)).comp hnewm
    refine h.congr fun T => ?_
    change (∫ t : ℝ in (0 : ℝ)..T,
      (((q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hint_real : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t : ℝ => (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1) volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hm : Measurable (fun t : ℝ => (q.totient : ℝ) * psiAP a (Real.exp t) / Real.exp t - 1) := by
      unfold psiAP
      exact (((measurable_const.mul (measurable_step_sum _)).div Real.measurable_exp).sub measurable_const)
    refine Integrable.mono' (g := fun _ : ℝ => M)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hb := hf_bdd t ht.1.le
    simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hb
  have hmono : ∀ ⦃x y : ℝ⦄, 1 ≤ x → x ≤ y → (q.totient : ℝ) * psiAP a x ≤ (q.totient : ℝ) * psiAP a y := by
    intro x y _ hxy
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    unfold psiAP
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
      (fun _ _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)
  exact tendsto_div_self_of_monotone_of_integral_tendsto hmono hint_real hre_tend

lemma thetaAP_pnt {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (q.totient : ℝ) * thetaAP a x / x) atTop (𝓝 1) := by
  have hpnt := psiAP_pnt ha
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (q.totient : ℝ) * (psiAP a x - thetaAP a x) / x) atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ => ((q.totient : ℝ) * C) / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (psiAP_sub_thetaAP_le a x).1) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hle : psiAP a x - thetaAP a x ≤ C * Real.sqrt x :=
        (psiAP_sub_thetaAP_le a x).2.trans (hC x)
      calc
        (q.totient : ℝ) * (psiAP a x - thetaAP a x) / x
          ≤ (q.totient : ℝ) * (C * Real.sqrt x) / x :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) hx.le
        _ = ((q.totient : ℝ) * C) * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [hsq]; ring
        _ = (q.totient : ℝ) * C / Real.sqrt x := mul_div_mul_right _ _ hsq_pos.ne'
  have hsub := hpnt.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr fun x => ?_
  ring

theorem supply : OddGrid.PrimeSupply := by
  intro b q hq hcop
  have : NeZero q := ⟨hq.ne'⟩
  have hφ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  refine ⟨4 * q.totient, by positivity, ?_⟩
  have htheta := thetaAP_pnt (q := q) ((ZMod.isUnit_iff_coprime b q).mpr hcop)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htheta (1 / 20) (by norm_num))
  suffices hh : ∀ᶠ Y : ℝ in atTop, Y ≤
      (((Ioc ⌊Y⌋₊ ⌊2*Y⌋₊).filter fun p => p.Prime ∧ p ≡ b [MOD q]).card : ℝ) *
        ((4:ℝ) * q.totient * Real.log Y) by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with Y hY
    rw [show 2 * (Y:ℝ) = ((2 * Y : ℕ) : ℝ) by push_cast;ring, Nat.floor_natCast,Nat.floor_natCast] at hY
    exact hY
  refine eventually_atTop.mpr ⟨max X₀ 2, fun Y hY => ?_⟩
  have hY2 : 2 ≤ Y := (le_max_right X₀ 2).trans hY
  have hYX : X₀ ≤ Y := (le_max_left X₀ 2).trans hY
  have h2YX : X₀ ≤ 2 * Y := by linarith
  have h1 := hX₀ Y hYX
  have h2 := hX₀ (2 * Y) h2YX
  rw [Real.dist_eq, abs_lt] at h1 h2
  have htY : (q.totient : ℝ) * thetaAP (b : ZMod q) Y < (21 / 20 : ℝ) * Y :=
    (div_lt_iff₀ (by linarith : 0 < Y)).mp (by linarith [h1.2])
  have ht2Y : (19 / 20 : ℝ) * (2 * Y) < (q.totient : ℝ) * thetaAP (b : ZMod q) (2 * Y) :=
    (lt_div_iff₀ (by linarith : 0 < 2 * Y)).mp (by linarith [h2.1])
  have hl : Real.log (2*Y) ≤ 2*Real.log Y := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log
      (by linarith : 0 < 2*Y) (by nlinarith : 2*Y ≤ Y^2)
  have hdiff_ub : thetaAP (b : ZMod q) (2 * Y) - thetaAP (b : ZMod q) Y ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) * Real.log (2 * Y) := by
    unfold thetaAP
    have hsub_eq :
        (∑ p ∈ (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q) p) -
        (∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q) p) =
        ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q) p := by
      have hunion : (Icc 1 ⌊Y⌋₊).filter Nat.Prime ∪ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime =
          (Icc 1 ⌊2 * Y⌋₊).filter Nat.Prime := by
        ext p; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
        have hfl1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
        have hfl2 : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
        by_cases hp : p.Prime
        · simp only [hp, and_true]; omega
        · simp only [hp, and_false, or_self]
      have hdisj : Disjoint ((Icc 1 ⌊Y⌋₊).filter Nat.Prime) ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    rw [hsub_eq]
    -- Restrict to p with p ≡ b [MOD q]
    have hfilt :
        ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q) p =
        ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime) (fun p => p ≡ b [MOD q])]
      have hzero : ∑ p ∈ ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter Nat.Prime).filter (fun p => ¬ p ≡ b [MOD q]),
          ArithmeticFunction.vonMangoldt.residueClass (b : ZMod q) p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [mem_filter] at hp
        unfold ArithmeticFunction.vonMangoldt.residueClass
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hp.2
        exact (ZMod.natCast_eq_natCast_iff p b q).mp hmem
      rw [hzero, add_zero, Finset.filter_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [mem_filter] at hp
      unfold ArithmeticFunction.vonMangoldt.residueClass
      rw [Set.indicator_of_mem, ArithmeticFunction.vonMangoldt_apply_prime hp.2.1]
      change (p : ZMod q) = (b : ZMod q)
      exact (ZMod.natCast_eq_natCast_iff p b q).mpr hp.2.2
    rw [hfilt]
    calc
      ∑ p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (2 * Y) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [mem_filter, mem_Ioc] at hp
          refine Real.log_le_log (Nat.cast_pos.mpr hp.2.1.pos) ?_
          exact (Nat.le_floor_iff (by linarith)).mp hp.1.2
      _ = (((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) * Real.log (2 * Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]

  have hb := hdiff_ub.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  linarith only [hY2,htY,ht2Y,mul_le_mul_of_nonneg_left hb hφ.le]

end ScratchMod5
end Sec_mod5

/- 由特征零的 Sturm 界控制模二约化空间的维数。
以下的范数论证引自 lefttosolve2/open-math-agents 的
proofs/PartitionParity.ahlgren.even.lean，版本 7a706d385fd77c9c9aa46618b520ee55bb6ad21f。
-/
noncomputable section
open MatrixGroups

open UpperHalfPlane
open Function Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

namespace PartitionParityOnePrime

open CongruenceSubgroup

theorem qExpansion_nat_period {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [ModularFormClass F Γ k]
    (f : F) (L : ℕ) (hL : 0 < L)
    (hOne : (1 : ℝ) ∈ Γ.strictPeriods) (hPeriod : (L : ℝ) ∈ Γ.strictPeriods) :
    qExpansion L f = (qExpansion 1 f).expand L hL.ne' := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hL' hPeriod⟩
  apply PowerSeries.ext
  intro m
  symm
  apply ModularFormClass.qExpansion_coeff_unique hL' hPeriod (f := f) _ m
  intro τ
  let c := (qExpansion 1 f).expand L hL.ne'
  let g : ℕ → ℕ := fun n ↦ L * n
  have hg : Injective g := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hL h
  have hv (n : ℕ) (h : n ∉ Set.range g) : c.coeff n • Periodic.qParam L τ ^ n = 0 := by
    have hndvd : ¬ L ∣ n := by
      rintro ⟨a, rfl⟩
      exact h ⟨a, rfl⟩
    simp [c, PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd]
  apply (hg.hasSum_iff hv).mp
  have hq : Periodic.qParam L τ ^ L = Periodic.qParam 1 τ := by
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [Periodic.qParam, Complex.ofReal_natCast , Complex.ofReal_one , div_one,
      ← Complex.exp_nat_mul ]
    congr 1
    field_simp
  refine (ModularForm.hasSum_qExpansion f zero_lt_one hOne τ).congr_fun fun n ↦ ?_
  simp [c, g, pow_mul, hq, smul_eq_mul]

private def restrictTo {H G : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : H ≤ G)
    (f : ModularForm G k) : ModularForm H k where
  toFun := f
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono hle)
  slash_action_eq' γ hγ := f.slash_action_eq' γ (hle hγ)

private lemma nat_mem_zmultiples_one (L : ℕ) : (L : ℝ) ∈ AddSubgroup.zmultiples 1 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨(L : ℤ), by simp⟩

private lemma gamma_in_conj_gamma1 (L : ℕ) (r : 𝒮ℒ) :
    (↑(Gamma L) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct ((r.val⁻¹)⁻¹) • (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ Gamma L, mapGL ℝ b = x := hx
  obtain ⟨a, ha⟩ : ∃ a : SL(2, ℤ), mapGL ℝ a = r.val := r.property
  rw [inv_inv, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_inv_smul, ← ha]
  have hmap : (mapGL ℝ a)⁻¹ * mapGL ℝ b * mapGL ℝ a = mapGL ℝ (a⁻¹ * b * a) := by simp
  rw [hmap]
  apply Subgroup.mem_map_of_mem
  apply (Gamma1_mem L _).mpr
  have hc := Gamma_mem.mp ((Gamma_normal L).conj_mem b hb a⁻¹)
  simpa only [inv_inv] using And.intro hc.1 (And.intro hc.2.2.2 hc.2.2.1)

private lemma gamma1_norm_order (L : ℕ) (hL : 0 < L) (k : ℤ) (f : ModularForm
    (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k) [NeZero L] :
    (qExpansion L f).order ≤ (qExpansion L (ModularForm.norm 𝒮ℒ f)).order := by
  classical
  let G : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma1 L)
  let H : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma L)
  let Q := 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ
  let : Fintype Q := Fintype.ofFinite Q
  let E (q : Q) : ModularForm H k :=
    restrictTo (gamma_in_conj_gamma1 L q.out) (ModularForm.translate f q.out.val⁻¹)
  have hE (q : Q) : (E q : ℍ → ℂ) = SlashInvariantForm.quotientFunc f q := by
    have hq : (⟦q.out⟧ : Q) = q := Quotient.out_eq q
    conv_rhs => rw [← hq, SlashInvariantForm.quotientFunc_mk]
    change (ModularForm.translate f q.out.val⁻¹ : ℍ → ℂ) = _
    exact ModularForm.coe_translate f _
  let e : Q := ⟦(1 : 𝒮ℒ)⟧
  have he : SlashInvariantForm.quotientFunc f e = (f : ℍ → ℂ) := by simp [e]
  let g := ModularForm.prodEqualWeights (s := Finset.univ.erase e) E
  have hmul : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) = (f : ℍ → ℂ) * (g : ℍ → ℂ) := by
    rw [ModularForm.coe_norm]
    change (∏ q : Q, SlashInvariantForm.quotientFunc f q) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), he]
    congr 1
    simp [g, ModularForm.prodEqualWeights, ModularForm.coe_prod, hE]
  have hp : (L : ℝ) ∈ G.strictPeriods := by
    change (L : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    rw [strictPeriods_Gamma1]
    exact nat_mem_zmultiples_one L
  have hpg : (L : ℝ) ∈ H.strictPeriods := by
    change (L : ℝ) ∈ (↑(Gamma L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [hmul, UpperHalfPlane.qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero f hL' hp)
    (ModularFormClass.analyticAt_cuspFunction_zero g hL' hpg), PowerSeries.order_mul]
  exact le_self_add

theorem gamma1_qExpansion_finite_injective (L : ℕ) (hL : 0 < L) (k : ℤ) (hk : 0 ≤ k) :
    ∃ N : ℕ, N ≤ k.toNat * Nat.card (𝒮ℒ ⧸ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) + 1 ∧ Function.Injective (fun (f : ModularForm
      (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k) (i : Fin N) ↦ (qExpansion 1 f).coeff i) := by
  let : NeZero L := ⟨hL.ne'⟩
  let G : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma1 L)
  let Q := 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ
  let B := (k * Nat.card Q).toNat / 12
  have hvanish (f : ModularForm G k) (hf : ∀ m < B + 1, (qExpansion 1 f).coeff m = 0) : f = 0 := by
    let g := ModularForm.norm 𝒮ℒ f
    have hp1 : (1 : ℝ) ∈ G.strictPeriods := by
      change (1 : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
      simp
    have hpL : (L : ℝ) ∈ G.strictPeriods := by
      change (L : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
      rw [strictPeriods_Gamma1]
      exact nat_mem_zmultiples_one L
    have hpSL : (L : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [Subgroup.strictPeriods_SL2Z]
      exact nat_mem_zmultiples_one L
    have hOrd : (↑(L * (B + 1)) : ℕ∞) ≤ (qExpansion L f).order := by
      apply PowerSeries.nat_le_order
      intro n hn
      rw [qExpansion_nat_period f L hL hp1 hpL, PowerSeries.coeff_expand]
      split_ifs with hd
      · exact hf _ ((Nat.div_lt_iff_lt_mul hL).2 (by simpa [mul_comm] using hn))
      · rfl
    have hOrd' := hOrd.trans (gamma1_norm_order L hL k f)
    have hgOrd : ((B + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 g).order := by
      apply PowerSeries.nat_le_order
      intro n hn
      have hlt : ((L * n : ℕ) : ℕ∞) < ((L * (B + 1) : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.mul_lt_mul_of_pos_left hn hL
      have hz := PowerSeries.coeff_of_lt_order _ (hlt.trans_le hOrd')
      rwa [qExpansion_nat_period g L hL (by simp) hpSL, PowerSeries.coeff_expand_mul] at hz
    have hbound : (B : ℕ∞) < ((B + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self B
    have hg0 : g = 0 := ModularForm.sturm_bound_levelOne (hbound.trans_le hgOrd)
    exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hg0)
  refine ⟨B + 1, by
    unfold B
    rw [Int.toNat_mul hk (by positivity), Int.toNat_natCast]
    exact Nat.succ_le_succ (Nat.div_le_self _ _), fun f g hfg ↦ sub_eq_zero.mp (hvanish (f - g) ?_)⟩
  intro m hm
  have hEq := congr_fun hfg ⟨m, hm⟩
  have hp1 : (1 : ℝ) ∈ G.strictPeriods := by
    change (1 : ℝ) ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos hp1, map_sub]
  exact sub_eq_zero.mpr hEq

end PartitionParityOnePrime
end

noncomputable section
namespace OddGrid
open MatrixGroups UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm Pointwise

abbrev G (L : ℕ) : Subgroup (GL (Fin 2) ℝ) := ↑(Gamma1 L)

theorem per (L : ℕ) : (1 : ℝ) ∈ (G L).strictPeriods := by simp [G]

def Lift (L k : ℕ) (f : R) : Prop :=
  ∃ (F : ModularForm (G L) k) (b : PowerSeries ℤ),
    qExpansion 1 F = PowerSeries.map (Int.castRingHom ℂ) b ∧
    PowerSeries.map (Int.castRingHom (ZMod 2)) b = f

variable {L k j : ℕ} {f g : R}
lemma Lift.zero (L k : ℕ) : Lift L k 0 := by
  refine ⟨0,0,?_,map_zero _⟩
  simp [UpperHalfPlane.qExpansion_zero]

lemma Lift.one (L : ℕ) : Lift L 0 1 := by
  refine ⟨(1 : ModularForm (G L) 0),1,?_,map_one _⟩
  rw [ModularForm.qExpansion_one,map_one]

lemma Lift.add (hf : Lift L k f) (hg : Lift L k g) : Lift L k (f+g) := by
  obtain ⟨F,b,hb,rfl⟩ := hf
  obtain ⟨H,c,hc,rfl⟩ := hg
  exact ⟨F+H,b+c,by rw [FunLike.coe_add,ModularForm.qExpansion_add one_pos (per L), hb,hc,map_add],
    map_add _ _ _⟩

lemma Lift.mul (hf : Lift L k f) (hg : Lift L j g) : Lift L (k+j) (f*g) := by
  obtain ⟨F,b,hb,rfl⟩ := hf
  obtain ⟨H,c,hc,rfl⟩ := hg
  refine ⟨(F.mul H).mcast (Nat.cast_add _ _).symm,b*c,?_,map_mul _ _ _⟩
  rw [ModularForm.qExpansion_mcast,ModularForm.qExpansion_mul one_pos (per L),hb,hc,map_mul]

lemma Lift.pow (hf : Lift L k f) (j : ℕ) : Lift L (j*k) (f^j) := by
  induction j with
  | zero => simpa using Lift.one L
  | succ j ih => rw [pow_succ,Nat.succ_mul];exact ih.mul hf

lemma Lift.sum {ι : Type} (s : Finset ι) (a : ι → R) (h : ∀ i ∈ s, Lift L k (a i)) :
    Lift L k (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lift.zero L k
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Lift.prod {ι : Type} (s : Finset ι) (a : ι → R) (d : ι → ℕ) (h : ∀ i ∈ s, Lift L (d i) (a i)) :
    Lift L (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lift.one L
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

def idx (L : ℕ) := Nat.card (𝒮ℒ ⧸ (G L).subgroupOf 𝒮ℒ)

def coord (L k : ℕ) {m : ℕ} (s : Fin m → ℕ) :
    ModularForm (G L) k →ₗ[ℂ] (Fin m → ℂ) where
  toFun F i := (qExpansion 1 F).coeff (s i)
  map_add' F H := by
    funext i
    change (qExpansion 1 ((F : ℍ → ℂ) + H)).coeff _ = _ + _
    rw [ModularForm.qExpansion_add one_pos (per L),map_add]
  map_smul' c F := by
    funext i
    change (qExpansion 1 (c • (F : ℍ → ℂ))).coeff _ = c • _
    rw [ModularForm.qExpansion_smul one_pos (per L),PowerSeries.coeff_smul]

lemma lift_count {m : ℕ} (hL : 0 < L) (u : Fin m → ℕ) (hu : StrictMono u)
    (h : ∀ i, ∃ f, Lift L k f ∧ f.order = (u i : ℕ∞)) : m ≤ k * idx L + 1 := by
  classical
  choose a ha ho using h
  unfold Lift at ha
  choose F b hq hm using ha
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => (b i).coeff (u j)
  have hred (i j) : (A i j : ZMod 2) = (a i).coeff (u j) := by
    rw [← hm i,PowerSeries.coeff_map]; rfl
  have hd : ((Int.castRingHom (ZMod 2)).mapMatrix A).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      change (A i i : ZMod 2) ≠ 0
      rw [hred]
      exact (PowerSeries.order_eq_nat.mp (ho i)).1
    · intro i j hj
      change (A i j : ZMod 2) = 0
      rw [hred]
      exact (PowerSeries.order_eq_nat.mp (ho i)).2 _ (hu hj)
  rw [← RingHom.map_det] at hd
  have hd' : A.det ≠ 0 := fun he => hd (by rw [he,map_zero])
  have hc : ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det,Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hd'
  have hi : LinearIndependent ℂ (coord L k u ∘ F) := by
    have he : coord L k u ∘ F = ((Int.castRingHom ℂ).mapMatrix A).row := by
      funext i j
      change (qExpansion 1 (F i)).coeff (u j) = (A i j : ℂ)
      rw [hq i, PowerSeries.coeff_map];rfl
    rw [he]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hc
  have hl : LinearIndependent ℂ F := LinearIndependent.of_comp (coord L k u) hi
  obtain ⟨N,hN,hIn⟩ := PartitionParityOnePrime.gamma1_qExpansion_finite_injective L hL k (by positivity)
  have hli := hl.map' (coord L k (Fin.val : Fin N → ℕ)) (LinearMap.ker_eq_bot.mpr hIn)
  have hc' := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hc'
  exact hc'.trans (by simpa only [Int.toNat_natCast,idx,G] using hN)

/- 将不同次数的乘积提升到同一权重，按首个非零系数排序后用维数估计消失阶。 -/
open PowerSeries
lemma order_growth {s : ℕ} {A J : R} (hL : 0 < L)
    {F : R} (ha : Lift L k F) (ho : F.order = A.order) (hb : Lift L k J)
    {e : ℕ} (hae : A.order = e) (hbe : J.order = ((e+1 : ℕ) : ℕ∞))
    (hg : Lift L (s*k) (A^s * g)) (hg0 : g ≠ 0) :
    g.order ≤ (((s+1)*k*idx L + 1 : ℕ) : ℕ∞) := by
  let d := g.order.toNat
  have hd : g.order = (d : ℕ∞) := (ENat.natCast_toNat_eq_self.mpr
    (PowerSeries.order_eq_top.not.mpr hg0)).symm
  rw [hd]
  norm_cast
  by_cases hd0 : d = 0
  · omega
  have hdpos := Nat.pos_of_ne_zero hd0
  let w := d*(s+1)
  have hdim : d*d ≤ w*k*idx L+1 := by
    refine lift_count hL (fun i : Fin (d*d) => w*e+i.val) (fun _ _ h => Nat.add_lt_add_left h _) ?_
    intro m
    let i := m.val/d
    let j := m.val%d
    have hi : i < d := (Nat.div_lt_iff_lt_mul hdpos).mpr m.isLt
    have hj : j < d := Nat.mod_lt _ hdpos
    have hij : j + i*d = m.val := by unfold i j; rw [mul_comm (m.val/d) d, Nat.mod_add_div]
    have hv : i*s+j ≤ w := by unfold w; nlinarith
    let v := w-(i*s+j)
    have hsum : i*s+j+v = w := Nat.add_sub_of_le hv
    refine ⟨(A^s*g)^i * J^j * F^v, ?_, ?_⟩
    · have h := ((hg.pow i).mul (hb.pow j)).mul (ha.pow v)
      rwa [show i*(s*k)+j*k+v*k = w*k by rw [← mul_assoc,← add_mul,← add_mul,hsum]] at h
    · simp only [PowerSeries.order_mul,PowerSeries.order_pow,ho,hae,hbe,hd,nsmul_eq_mul]
      norm_cast
      nlinarith [congrArg (· * e) hsum]

  have hdim' : d*d ≤ d*((s+1)*k*idx L+1) := by
    apply hdim.trans
    unfold w
    nlinarith
  exact Nat.le_of_mul_le_mul_left hdim' hdpos

lemma lift_det {n : ℕ} {A : R} (x y : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, Lift L ((x i + y j)*k) (A^(x i + y j) * B i j)) :
    Lift L ((∑ i, (x i + y i))*k) (A^(∑ i, (x i + y i)) * B.det) := by
  classical
  rw [Matrix.det_apply',Finset.mul_sum]
  apply Lift.sum
  intro σ _
  have he : ∑ i, (x (σ i) + y i) = ∑ i, (x i + y i) := by
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ x]
  have h1 := Lift.prod univ (fun i => A^(x (σ i)+y i) * B (σ i) i)
    (fun i => (x (σ i)+y i)*k) (fun i _ => h (σ i) i)
  rw [← sum_mul, prod_mul_distrib, prod_pow_eq_pow_sum, he] at h1
  have hs : (((Equiv.Perm.sign σ : ℤ) : R)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
    · simp [hs]
    · simp only [hs,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
      ext i
      rw [map_neg,PowerSeries.coeff_one];split <;> decide
  rw [hs,one_mul]
  exact h1

def LiftData : Prop :=
  ∀ r t : ℕ, 0 < t → ∃ L k e : ℕ, 0 < L ∧ ∃ A : R,
    A.order = (e:ℕ∞) ∧ Lift L k (A*P) ∧ Lift L k (X*A) ∧
    ∀ (p : ℕ) (c : ℕ → ZMod 2), Lift L (p*k) (A^p * partOf r t p (poly p c))

lemma order_bound (data : LiftData) : OrderBound := by
  intro r t ht
  obtain ⟨L,k,e,hL,A,hA,ha,hb,h⟩ := data r t ht
  refine ⟨3*k*idx L+1,?_⟩
  intro n Y x y c hn0 hY0 hxy B hn
  have hp := Nat.mul_pos hn0 hY0
  have hsum : ∑ i, (x i + y i) ≤ 2*(n*Y) := by
    refine (sum_le_sum fun i _ => hxy i i).trans ?_
    simp; nlinarith
  have hb' : (X*A).order = ((e+1:ℕ):ℕ∞) := by
    rw [PowerSeries.order_mul,PowerSeries.order_X,hA,add_comm];simp
  have hd := lift_det (L:=L) (k:=k) (A:=A) x y B (fun i j => h _ _)
  have hP : (A * P).order = A.order := by
    have hz : P.order = 0 := by
      rw [← Nat.cast_zero (R:=ℕ∞), PowerSeries.order_eq_nat]
      simp [P, Nat.partitionNumber]
    rw [PowerSeries.order_mul,hz,add_zero]
  refine (order_growth hL ha hP hb hA hb' hd hn).trans ?_
  norm_cast
  have ht' : (∑ i, (x i + y i))+1 ≤ 3*(n*Y) := by omega
  nlinarith [Nat.mul_le_mul_right (k*idx L) ht']

section Projection
open Matrix.SpecialLinearGroup Complex
open scoped Pointwise ModularForm Real Manifold

def rot (M a : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,(a:ℝ)/M;0,1] (by simp [Matrix.det_fin_two_of])

lemma rot_val (M a : ℕ) : (rot M a).val = !![1,(a:ℝ)/M;0,1] := rfl

lemma rot_level (M : ℕ) (hM : 0 < M) (a : ℕ) :
    G (L*M*M) ≤ ConjAct.toConjAct (rot M a)⁻¹ • G L := by
  rintro g ⟨γ,hγ,rfl⟩
  obtain ⟨h0,h1,h2⟩ := (Gamma1_mem _ γ).mp hγ
  have h00 : (↑(L*M*M) : ℤ) ∣ γ.val 0 0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp [h0]
  have h11 : (↑(L*M*M) : ℤ) ∣ γ.val 1 1 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd];simp [h1]
  have h10 : (↑(L*M*M) : ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  obtain ⟨u,hu⟩ := h00
  obtain ⟨v,hv⟩ := h11
  obtain ⟨w,hw⟩ := h10
  push_cast at hu hv hw
  have hu' : γ.val 0 0 = 1 + L * (M:ℤ) * M * u := by linarith
  have hv' : γ.val 1 1 = 1 + L * (M:ℤ) * M * v := by linarith
  let D : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1 + L * (M:ℤ) * M * u + a*L*M*w,
       γ.val 0 1 + a*L*M*(v-u) - a*a*L*w;
       L*M*M*w, 1 + L*M*M*v - a*L*M*w]
  have hd : D.det = 1 := by
    have h := γ.property
    rw [Matrix.det_fin_two,hu',hv',hw] at h
    simp only [D,Matrix.det_fin_two_of]
    linear_combination h
  let δ : SL(2,ℤ) := ⟨D,hd⟩
  have hδ : δ ∈ Gamma1 L := by
    rw [Gamma1_mem]
    simp [δ,D]
  have he : rot M a * γ.mapGL ℝ = δ.mapGL ℝ * rot M a := by
    apply Units.ext
    have hn : (M:ℝ) ≠ 0 := by positivity
    rw [Units.val_mul,Units.val_mul,mapGL_coe_matrix,mapGL_coe_matrix]
    simp only [map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot_val,Matrix.mul_apply,Fin.sum_univ_two,
        δ,D,hu',hv',hw] <;> field_simp <;> ring
  change γ.mapGL ℝ ∈ (G L).map _
  refine ⟨δ.mapGL ℝ, ⟨δ,hδ,rfl⟩, ?_⟩
  change (rot M a)⁻¹ * δ.mapGL ℝ * ((rot M a)⁻¹)⁻¹ = _
  rw [inv_inv,mul_assoc,← he,inv_mul_cancel_left]

lemma translated {M : ℕ} (hM : 0 < M) (a : ℕ) (F : ModularForm (G L) k) :
    ∃ H : ModularForm (G (L*M*M)) k, ∀ z : ℍ, H z = F (rot M a • z) := by
  let T := ModularForm.translate F (rot M a)
  refine ⟨{ toFun := T
            slash_action_eq' := fun g hg => T.slash_action_eq' g (rot_level M hM a hg)
            holo' := T.holo'
            bdd_at_cusps' := fun h => T.bdd_at_cusps' (h.mono (rot_level M hM a)) },?_⟩
  intro z
  change ((F : ℍ → ℂ) ∣[(k:ℤ)] rot M a) z = _
  have hd : (rot M a).det.val = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply,rot_val]
    simp [Matrix.det_fin_two_of]
  have hd' : 0 < (rot M a).det.val := by rw [hd];norm_num
  rw [ModularForm.slash_apply, UpperHalfPlane.σ,if_pos hd',ContinuousAlgEquiv.refl_apply,hd]
  simp [UpperHalfPlane.denom,rot_val]

lemma shift_q (M a : ℕ) (z : ℍ) :
    Function.Periodic.qParam 1 (rot M a • z : ℍ) =
    Function.Periodic.qParam 1 z * Complex.exp (2 * π * Complex.I / M) ^ a := by
  have hd : 0 < (rot M a).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply,rot_val]
    simp [Matrix.det_fin_two_of]
  rw [UpperHalfPlane.coe_smul_of_det_pos hd]
  simp [UpperHalfPlane.num,UpperHalfPlane.denom,rot_val,Function.Periodic.qParam,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1;ring

lemma lift_select {M : ℕ} (hM : 0 < M) (p r : ℕ) (hf : Lift L k f) :
    Lift (L*M*M) k (PowerSeries.mk fun m => if p*m+1 ≡ r [MOD M] then f.coeff m else 0) := by
  obtain ⟨F,b,hF,rfl⟩ := hf
  choose H hH using fun j : ℕ => translated hM (p*j) F
  let ω := Complex.exp (2 * π * Complex.I / M)
  let w : ℕ → ℂ := fun j => (ω / ω^r)^j
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hn : ω ≠ 0 := Complex.exp_ne_zero _
  let V := (M:ℂ)⁻¹ • ∑ j ∈ range M, w j • H j
  let c : PowerSeries ℤ := PowerSeries.mk fun m => if p*m+1 ≡ r [MOD M] then b.coeff m else 0
  refine ⟨V,c,?_,?_⟩
  · have hq (z : ℍ) (j : ℕ) :
        HasSum (fun m => w j * (((b.coeff m : ℂ)) *
          (Function.Periodic.qParam 1 z * ω^(p*j))^m)) (w j * H j z) := by
      rw [hH]
      have : Fact (IsCusp OnePoint.infty (G L)) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (per L)⟩
      have h := ModularForm.hasSum_qExpansion F one_pos (per L) (rot M (p*j) • z)
      apply (h.mul_left (w j)).congr_fun
      intro m
      rw [hF,PowerSeries.coeff_map,shift_q]
      rfl
    ext m
    symm
    apply ModularFormClass.qExpansion_coeff_unique one_pos (per _) (f := V) _ m
    intro z
    have hsum := (hasSum_sum (s := range M) (fun j _ => hq z j)).mul_left (M:ℂ)⁻¹
    have hv : V z = (M:ℂ)⁻¹ * ∑ j ∈ range M, w j * H j z := by
      simp [V,smul_eq_mul]
    rw [hv]
    apply hsum.congr_fun
    intro n
    let u := ω^(p*n+1)/ω^r
    have hu : u = 1 ↔ p*n+1 ≡ r [MOD M] := by
      unfold u;rw [div_eq_one_iff_eq (pow_ne_zero r hn)]
      have he (i : ℕ) : ω^(i%M) = ω^i := by rw [hω.eq_orderOf,pow_mod_orderOf]
      exact ⟨fun h => hω.pow_inj (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)
        ((he _).trans (h.trans (he _).symm)),fun h => (he _).symm.trans
        ((congrArg (ω^·) h).trans (he _))⟩
    have hw : ∑ j ∈ range M, u^j = if p*n+1 ≡ r [MOD M] then (M:ℂ) else 0 := by
      split_ifs with he
      · simp [hu.mpr he]
      · rw [geom_sum_eq (mt hu.mp he)]
        have hpow : u^M = 1 := by
          dsimp [u]
          rw [div_pow,pow_right_comm ω (p*n+1),pow_right_comm ω r,hω.pow_eq_one]
          simp
        rw [hpow,sub_self,zero_div]
    rw [PowerSeries.coeff_map, smul_eq_mul]
    symm
    calc
      _ = (M:ℂ)⁻¹ * (∑ j ∈ range M, u^j) *
          ((b.coeff n:ℂ) * Function.Periodic.qParam 1 z ^ n) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        unfold u w
        rw [mul_pow,div_pow,div_pow,pow_succ,mul_pow,← pow_mul,← pow_mul,
          show p*j*n = p*n*j by ring]
        ring
      _ = _ := by
        rw [hw]
        simp only [c,PowerSeries.coeff_mk]
        split_ifs <;> simp [hM.ne']
  · ext m
    simp only [c,PowerSeries.coeff_map,PowerSeries.coeff_mk]
    split_ifs <;> simp
end Projection

lemma lift_poly {A : R} (ha : Lift L k (A*P)) (hb : Lift L k (X*A))
    (p : ℕ) (c : ℕ → ZMod 2) : Lift L (p*k) (A^p * poly p c) := by
  rw [poly,Finset.mul_sum]
  apply Lift.sum
  intro j hj
  have hjp : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
  have h := (hb.pow (p-j)).mul (ha.pow j)
  rw [← add_mul,Nat.sub_add_cancel hjp,mul_pow,mul_pow] at h
  have hc : c j = 0 ∨ c j = 1 := by exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c j)
  rcases hc with hz|hz
  · rw [hz,map_zero,zero_mul,zero_mul,mul_zero];exact Lift.zero _ _
  · rw [hz,map_one,one_mul]
    convert h using 1
    rw [show A^p = A^(p-j) * A^j by rw [← pow_add,Nat.sub_add_cancel hjp]]
    ring

lemma trans_filter {A : R} {r t p : ℕ} (c : ℕ → ZMod 2)
    (h : ∀ i : ℕ, (A^p).coeff i ≠ 0 → 24*t ∣ i+p) :
    A^p * partOf r t p (poly p c) =
      PowerSeries.mk fun m => if p*m+1 ≡ 24*r [MOD 24*t]
      then (A^p * poly p c).coeff m else 0 := by
  ext m
  rw [coeff_mk,coeff_mul,coeff_mul,Finset.ite_sum_zero]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨i,j⟩ := ij
  have hm : i+j = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simp only [partOf, coeff_mk]
  by_cases hi : (A^p).coeff i = 0
  · simp [hi]
  have hi0 := (Nat.modEq_zero_iff_dvd.mpr (h i hi)).mul_left p
  rw [mul_zero] at hi0
  have he : p*m+1+p^2 ≡ p*j+1 [MOD 24*t] := by
    rw [← hm, show p*(i+j)+1+p^2 = p*(i+p)+(p*j+1) by ring]
    simpa using hi0.add_right (p*j+1)
  split_ifs with h1 h2 h3
  · rfl
  · exact False.elim (h2 (Nat.ModEq.add_right_cancel' _ (he.trans h1)))
  · exact False.elim (h1 (he.symm.trans (h3.add_right _)))
  · simp

def EtaData : Prop :=
  ∀ t : ℕ, 0 < t → ∃ L k e : ℕ, 0 < L ∧ ∃ A : R,
    A.order = (e:ℕ∞) ∧ Lift L k (A*P) ∧ Lift L k (X*A) ∧
    ∀ p i : ℕ, (A^p).coeff i ≠ 0 → 24*t ∣ i+p

lemma get_data (h : EtaData) : LiftData := by
  intro r t ht
  obtain ⟨L,k,e,hL,A,hA,ha,hb,hc⟩ := h t ht
  have ht' : 0 < 24*t := by positivity
  have restr {f : R} (hf : Lift L k f) : Lift (L*(24*t)*(24*t)) k f := by
    convert lift_select ht' 0 1 hf using 1
    ext m; simp [Nat.ModEq.refl]
  refine ⟨L*(24*t)*(24*t),k,e,by positivity,A,hA,restr ha,restr hb,?_⟩
  intro p c
  rw [trans_filter c (hc p)]
  exact lift_select ht' p (24*r) (lift_poly ha hb p c)

end OddGrid
end

noncomputable section
open scoped MatrixGroups
/- 以下 eta 商构造、Fourier 展开及相应辅助引理改编自
lefttosolve2/open-math-agents 的 proofs/PartitionParity.ahlgren.even.lean
（7a706d385fd77c9c9aa46618b520ee55bb6ad21f，Apache-2.0）。
Adapted helper lemmas from merged repository proofs (Apache-2.0):
- `proofs/OeisA179524.conjecture1.lean` (`Gamma02_eq_closure`)
- `proofs/CongruentNumber.Tunnell_even.R1.H1.R1.H1.lean` (`constant_of_pow_24`, `zero_of_pow_24`,
  `taylor_of_convergent_polynomials`)
- `proofs/PartitionParity.bellaiche_nicolas.even.R2.H1.lean` (`jacobi_cube_fin_int`)
- `proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H1.lean` and
  `proofs/PartitionParity.kolberg.lean` by @LordMike (`partPS_mul_pentagonal`, `char_two_expand`)
Credit: @gdyan2022
-/

namespace AhlgrenEvenH2

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm Filter
open Matrix.GeneralLinearGroup
open scoped Manifold Topology Real

/- ### Part 1: Dilations in GL(2, ℝ) and Δ(M * τ) invariance on Γ₀(M) -/

def dilR (M : ℕ) (hM : 0 < M) : GL (Fin 2) ℝ :=
  mkOfDetNeZero !![(M : ℝ), 0; 0, 1] (by simp [Matrix.det_fin_two , hM.ne'])

lemma val_dilR (M : ℕ) (hM : 0 < M) :
    ((dilR M hM : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(M : ℝ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dilR, mkOfDetNeZero]

lemma det_dilR (M : ℕ) (hM : 0 < M) : (dilR M hM).det.val = (M : ℝ) := by
  rw [val_det_apply, val_dilR, Matrix.det_fin_two ]; simp

lemma det_dilR_pos (M : ℕ) (hM : 0 < M) : 0 < (dilR M hM).det.val := by
  rw [det_dilR]; exact_mod_cast hM

@[simp] lemma coe_dilR_smul (M : ℕ) (hM : 0 < M) (τ : ℍ) :
    ((dilR M hM • τ : ℍ) : ℂ) = (M : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_dilR_pos M hM), num, denom, val_dilR]
  simp

def conjDilGamma0 (M : ℕ) (γ : SL(2, ℤ)) (hM : (M : ℤ) ∣ γ 1 0) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (M : ℤ) * γ 0 1; γ 1 0 / (M : ℤ), γ 1 1], by
    rw [Matrix.det_fin_two_of ]
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.2; rwa [Matrix.det_fin_two ] at h
    have hc : (M : ℤ) * (γ 1 0 / (M : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hM
    calc γ 0 0 * γ 1 1 - (M : ℤ) * γ 0 1 * (γ 1 0 / (M : ℤ))
        = γ 0 0 * γ 1 1 - γ 0 1 * ((M : ℤ) * (γ 1 0 / (M : ℤ))) := by ring
      _ = 1 := by rw [hc, hdet]⟩

@[simp] lemma mapGL_val_apply (g : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ g).1 i j = (g i j : ℝ) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix , Matrix.SpecialLinearGroup.map_apply_coe ]

lemma sigma_eq_self_of_det_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (w : ℂ) :
    UpperHalfPlane.σ g w = w := by
  simp only [UpperHalfPlane.σ, if_pos hg, ContinuousAlgEquiv.refl_apply]

lemma dilR_mul_mapGL (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (hdvd : (M : ℤ) ∣ γ 1 0) :
    dilR M hM * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd) * dilR M hM := by
  have hc : (M : ℤ) * (γ 1 0 / (M : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hdvd
  have hcR : (M : ℝ) * ((γ 1 0 / (M : ℤ) : ℤ) : ℝ) = (γ 1 0 : ℝ) := by exact_mod_cast hc
  apply Units.ext
  ext i j
  change ((dilR M hM).1 * (Matrix.SpecialLinearGroup.mapGL ℝ γ).1) i j =
    ((Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd)).1 * (dilR M hM).1) i j
  simp only [Matrix.mul_apply , Fin.sum_univ_two, mapGL_val_apply]
  rw [val_dilR]
  fin_cases i <;> fin_cases j <;> simp [conjDilGamma0]
  · ring
  · linear_combination -hcR

lemma dilR_smul_SL (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (hdvd : (M : ℤ) ∣ γ 1 0) (τ : ℍ) :
    dilR M hM • (γ • τ) = conjDilGamma0 M γ hdvd • (dilR M hM • τ) := by
  change dilR M hM • (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) =
    Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd) • (dilR M hM • τ)
  rw [← mul_smul, dilR_mul_mapGL M hM γ hdvd, mul_smul]

def deltaDil (M : ℕ) (hM : 0 < M) (τ : ℍ) : ℂ :=
  ModularForm.discriminant (dilR M hM • τ)

lemma real_smul_slash (c : ℝ) (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    (c • f) ∣[k] g = c • (f ∣[k] g) := by
  ext τ
  simp only [ModularForm.slash_def, Pi.smul_apply, Complex.real_smul , map_mul,
    UpperHalfPlane.σ_ofReal]
  ring

lemma discriminant_slash_dilR (M : ℕ) (hM : 0 < M) :
    (⇑CuspForm.discriminant ∣[(12 : ℤ)] dilR M hM) = ((M : ℝ) ^ 11) • deltaDil M hM := by
  ext τ
  have hden : UpperHalfPlane.denom (dilR M hM) τ = 1 := by
    simp [UpperHalfPlane.denom, val_dilR]
  simp only [ModularForm.slash_def, sigma_eq_self_of_det_pos _ (det_dilR_pos M hM), det_dilR,
    abs_of_pos (by exact_mod_cast hM : (0 : ℝ) < M), Pi.smul_apply, Complex.real_smul ,
    CuspForm.coe_discriminant, deltaDil, hden, _root_.one_zpow]
  norm_num
  ring

lemma deltaDil_eq_smul_slash (M : ℕ) (hM : 0 < M) :
    deltaDil M hM = (((M : ℝ) ^ 11)⁻¹) • (⇑CuspForm.discriminant ∣[(12 : ℤ)] dilR M hM) := by
  rw [discriminant_slash_dilR, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 11 (Nat.cast_ne_zero.mpr hM.ne')), one_smul]

lemma deltaDil_slash_of_dvd (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (hdvd : (M : ℤ) ∣ γ 1 0) :
    deltaDil M hM ∣[(12 : ℤ)] γ = deltaDil M hM := by
  change deltaDil M hM ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = deltaDil M hM
  rw [deltaDil_eq_smul_slash M hM, real_smul_slash, ← SlashAction.slash_mul,
    dilR_mul_mapGL M hM γ hdvd, SlashAction.slash_mul]
  have hinv : ⇑CuspForm.discriminant ∣[(12 : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd) = ⇑CuspForm.discriminant :=
    CuspForm.discriminant.slash_action_eq'
      (Matrix.SpecialLinearGroup.mapGL ℝ (conjDilGamma0 M γ hdvd))
      ⟨conjDilGamma0 M γ hdvd, rfl⟩
  rw [hinv]

lemma eta_dil_mdiff (M : ℕ) (hM : 0 < M) :
    MDiff (fun τ : ℍ => ModularForm.eta ((dilR M hM • τ : ℍ) : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hzM : (M : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((M : ℂ) * z).im
    have hz0 : 0 < z.im := hz
    simpa [Complex.mul_im ] using mul_pos (Nat.cast_pos.mpr hM : 0 < (M : ℝ)) hz0
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hzM).comp z
    (differentiableAt_id.const_mul (M : ℂ))).differentiableWithinAt.congr
    (fun w hw => by simp [ofComplex_apply_of_im_pos hw])
    (by simp [ofComplex_apply_of_im_pos hz])

lemma deltaDil_mdiff (M : ℕ) (hM : 0 < M) : MDiff (deltaDil M hM) := by
  have heq : deltaDil M hM = (fun τ : ℍ => ModularForm.eta ((dilR M hM • τ : ℍ) : ℂ)) ^ 24 := by
    ext τ; simp [deltaDil, ModularForm.discriminant]
  rw [heq]
  exact (eta_dil_mdiff M hM).pow 24

/- ### Part 2: Γ₀(2) generation and 24th-root multiplier of q₀(w) = η(w) / η(2w) -/

def Umat : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

lemma Umat_inv_coe : (Umat⁻¹ : SL(2, ℤ)).1 = !![1, 0; -2, 1] := by
  let Uinv : SL(2, ℤ) := ⟨!![1, 0; -2, 1], by decide⟩
  have hmul : Umat * Uinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hinv : Umat⁻¹ = Uinv := inv_eq_of_mul_eq_one_right hmul
  rw [hinv]

lemma neg_one_mem_Gamma02 : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.Gamma0_mem]; decide

lemma T_mem_Gamma02 : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.Gamma0_mem]; decide

lemma Umat_mem_Gamma02 : Umat ∈ CongruenceSubgroup.Gamma0 2 := by
  rw [CongruenceSubgroup.Gamma0_mem]; decide

-- Adapted from merged proofs/OeisA179524.conjecture1.lean (Apache-2.0)
lemma Gamma02_eq_closure :
    CongruenceSubgroup.Gamma0 2 =
      Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, Umat} : Set SL(2, ℤ)) := by
  let H := Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, Umat} : Set SL(2, ℤ))
  have hHle : H ≤ CongruenceSubgroup.Gamma0 2 := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact neg_one_mem_Gamma02
    · exact T_mem_Gamma02
    · exact Umat_mem_Gamma02
  apply le_antisymm _ hHle
  have hTmem : ModularGroup.T ∈ H := Subgroup.subset_closure (by simp)
  have hUmem : Umat ∈ H := Subgroup.subset_closure (by simp)
  have hNegmem : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have key : ∀ n : ℕ, ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 2 →
      (γ 0 0).natAbs + (γ 1 0).natAbs = n → γ ∈ H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro γ hγ hn
      have hc2 : (2 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγ
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have hd := γ.2; rwa [Matrix.det_fin_two ] at hd
      by_cases hc0 : γ 1 0 = 0
      · have hmul1 : γ 0 0 * γ 1 1 = 1 := by linear_combination hdet + γ 0 1 * hc0
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul1 with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
        · have heq : γ = ModularGroup.T ^ (γ 0 1) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha1, hd1, hc0]
          rw [heq]; exact Subgroup.zpow_mem _ hTmem _
        · have heq : γ = (-1) * ModularGroup.T ^ (-(γ 0 1)) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha1, hd1, hc0]
          rw [heq]; exact Subgroup.mul_mem _ hNegmem (Subgroup.zpow_mem _ hTmem _)
      · have ha_odd : ¬ (2 : ℤ) ∣ γ 0 0 := by
          intro ⟨k, hk⟩
          obtain ⟨m, hm⟩ := hc2
          have : 2 * (k * γ 1 1 - γ 0 1 * m) = 1 := by
            linear_combination hdet - γ 1 1 * hk + γ 0 1 * hm
          omega
        have hne_abs : (γ 0 0).natAbs ≠ (γ 1 0).natAbs := by
          intro heq
          obtain ⟨m, hm⟩ := hc2
          have : (2 : ℤ) ∣ γ 0 0 := by
            rcases Int.natAbs_eq_natAbs_iff.mp heq with h1 | h1
            · exact ⟨m, by omega⟩
            · exact ⟨-m, by omega⟩
          exact ha_odd this
        rcases lt_or_gt_of_ne hne_abs with hlt | hgt
        · let s : ℤ := if (0 < γ 0 0 ↔ 0 < γ 1 0) then -1 else 1
          let γ' : SL(2, ℤ) := Umat ^ s * γ
          have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 2 :=
            Subgroup.mul_mem _ (Subgroup.zpow_mem _ Umat_mem_Gamma02 s) hγ
          have hUs : (Umat ^ s : SL(2, ℤ)).1 = !![1, 0; 2 * s, 1] := by
            dsimp [s]
            split_ifs
            · rw [_root_.zpow_neg_one, Umat_inv_coe]; norm_num
            · rw [zpow_one]; rfl
          have ha' : γ' 0 0 = γ 0 0 := by
            change (Umat ^ s * γ).1 0 0 = γ 0 0
            rw [Matrix.SpecialLinearGroup.coe_mul , hUs]
            simp [Matrix.mul_apply , Fin.sum_univ_two]
          have hc' : γ' 1 0 = γ 1 0 + 2 * s * γ 0 0 := by
            change (Umat ^ s * γ).1 1 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul , hUs]
            simp [Matrix.mul_apply , Fin.sum_univ_two]; ring
          have hdec : (γ' 1 0).natAbs < (γ 1 0).natAbs := by
            rw [hc']; dsimp [s]; split_ifs with hs <;> omega
          have hmem' : γ' ∈ H := ih _ (by omega) γ' hγ' rfl
          have heq : γ = Umat ^ (-s) * γ' := by simp [γ', ← mul_assoc]
          rw [heq]; exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hUmem _) hmem'
        · let s : ℤ := if (0 < γ 0 0 ↔ 0 < γ 1 0) then -1 else 1
          let γ' : SL(2, ℤ) := ModularGroup.T ^ s * γ
          have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 2 :=
            Subgroup.mul_mem _ (Subgroup.zpow_mem _ T_mem_Gamma02 s) hγ
          have ha' : γ' 0 0 = γ 0 0 + s * γ 1 0 := by
            change (ModularGroup.T ^ s * γ).1 0 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul , ModularGroup.coe_T_zpow]
            simp [Matrix.mul_apply , Fin.sum_univ_two]
          have hc' : γ' 1 0 = γ 1 0 := by
            change (ModularGroup.T ^ s * γ).1 1 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul , ModularGroup.coe_T_zpow]
            simp [Matrix.mul_apply , Fin.sum_univ_two]
          have hdec : (γ' 0 0).natAbs < (γ 0 0).natAbs := by
            rw [ha']; dsimp [s]; split_ifs with hs <;> omega
          have hmem' : γ' ∈ H := ih _ (by omega) γ' hγ' rfl
          have heq : γ = ModularGroup.T ^ (-s) * γ' := by simp [γ', ← mul_assoc]
          rw [heq]; exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hTmem _) hmem'
  intro γ hγ
  exact key _ γ hγ rfl

def q0 (w : ℍ) : ℂ :=
  ModularForm.eta (w : ℂ) / ModularForm.eta ((dilR 2 (by decide) • w : ℍ) : ℂ)

lemma q0_ne_zero (w : ℍ) : q0 w ≠ 0 :=
  div_ne_zero (ModularForm.eta_ne_zero w.2) (ModularForm.eta_ne_zero (dilR 2 (by decide) • w).2)

lemma q0_mdiff : MDiff q0 := by
  have h1 : MDiff (fun w : ℍ => ModularForm.eta (w : ℂ)) := fun w =>
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet w.2).mdifferentiableAt.comp w
      (UpperHalfPlane.mdifferentiable_coe w)
  have h2 := eta_dil_mdiff 2 (by decide)
  intro w
  exact (h1 w).div (h2 w) (ModularForm.eta_ne_zero (dilR 2 (by decide) • w).2)

lemma dilR_one_smul (w : ℍ) : dilR 1 (by decide) • w = w := by
  ext; simp

lemma q0_pow_24 (w : ℍ) :
    q0 w ^ 24 = deltaDil 1 (by decide) w / deltaDil 2 (by decide) w := by
  simp [q0, deltaDil, ModularForm.discriminant, div_pow, dilR_one_smul]

lemma q0_pow_24_smul_Gamma02 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0 (γ • w) ^ 24 = q0 w ^ 24 := by
  have hc2 : (2 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγ
  have hc1 : ((1 : ℕ) : ℤ) ∣ γ 1 0 := one_dvd _
  have hd1 := congrFun (deltaDil_slash_of_dvd 1 (by decide) γ hc1) w
  have hd2 := congrFun (deltaDil_slash_of_dvd 2 (by decide) γ hc2) w
  rw [SL_slash_apply] at hd1 hd2
  set denTerm : ℂ :=
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) w ^ (-12 : ℤ)
  have hden_ne : denTerm ≠ 0 := zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ w)
  rw [q0_pow_24, q0_pow_24]
  calc deltaDil 1 (by decide) (γ • w) / deltaDil 2 (by decide) (γ • w)
      = (deltaDil 1 (by decide) (γ • w) * denTerm) /
          (deltaDil 2 (by decide) (γ • w) * denTerm) :=
        (mul_div_mul_right _ _ hden_ne).symm
    _ = deltaDil 1 (by decide) w / deltaDil 2 (by decide) w := by rw [hd1, hd2]

-- Adapted from merged proofs/CongruentNumber.Tunnell_even.R1.H1.R1.H1.lean (Apache-2.0)
lemma constant_of_pow_24 (q : ℍ → ℂ) (hq : Continuous q) (hp : ∀ z, q z ^ 24 = 1)
    (x y : ℍ) : q x = q y := by
  let Z := Polynomial.nthRootsFinset 24 (1 : ℂ)
  apply isPreconnected_univ.constant_of_mapsTo (T := (Z : Set ℂ)) Z.finite_toSet.isDiscrete
    hq.continuousOn _ (Set.mem_univ x) (Set.mem_univ y)
  exact fun z _ => (Polynomial.mem_nthRootsFinset (by decide : 0 < 24) 1).mpr (hp z)

def q0Ratio (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) : ℂ :=
  q0 (γ.1 • w) / q0 w

lemma q0Ratio_pow_24 (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0Ratio γ w ^ 24 = 1 := by
  unfold q0Ratio
  rw [div_pow, q0_pow_24_smul_Gamma02 γ.1 γ.2 w, div_self (pow_ne_zero 24 (q0_ne_zero w))]

lemma q0Ratio_const (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0Ratio γ w = q0Ratio γ UpperHalfPlane.I := by
  apply constant_of_pow_24 _ _ (q0Ratio_pow_24 γ)
  have hslash : (q0 ∣[(0 : ℤ)] γ.1) = fun z : ℍ => q0 (γ.1 • z) := by
    ext z; simp [SL_slash_apply]
  have hsmul : Continuous (fun z : ℍ => q0 (γ.1 • z)) := by
    rw [← hslash]
    exact (q0_mdiff.slash 0 (Matrix.SpecialLinearGroup.mapGL ℝ γ.1)).continuous
  exact hsmul.div q0_mdiff.continuous q0_ne_zero

lemma q0_smul_eq (γ : CongruenceSubgroup.Gamma0 2) (w : ℍ) :
    q0 (γ.1 • w) = q0Ratio γ UpperHalfPlane.I * q0 w :=
  (div_eq_iff (q0_ne_zero w)).mp (q0Ratio_const γ w)

def chiQ0 : CongruenceSubgroup.Gamma0 2 →* ℂ where
  toFun γ := q0Ratio γ UpperHalfPlane.I
  map_one' := by simp [q0Ratio, q0_ne_zero]
  map_mul' g h := by
    have h1 := q0_smul_eq (g * h) UpperHalfPlane.I
    have h2 : (g * h).1 • UpperHalfPlane.I = g.1 • (h.1 • UpperHalfPlane.I) := mul_smul g.1 h.1 _
    rw [h2, q0_smul_eq g, q0_smul_eq h, ← mul_assoc] at h1
    exact mul_right_cancel₀ (q0_ne_zero UpperHalfPlane.I) h1.symm

lemma chiQ0_pow_24 (γ : CongruenceSubgroup.Gamma0 2) : chiQ0 γ ^ 24 = 1 :=
  q0Ratio_pow_24 γ UpperHalfPlane.I

lemma chiQ0_neg_one : chiQ0 ⟨-1, neg_one_mem_Gamma02⟩ = 1 := by
  have hneg : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) = (-1 : GL (Fin 2) ℝ) := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [mapGL_val_apply]
  have hact : (-1 : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
    change Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [hneg, UpperHalfPlane.neg_smul, one_smul]
  change q0 ((-1 : SL(2, ℤ)) • UpperHalfPlane.I) / q0 UpperHalfPlane.I = 1
  rw [hact, div_self (q0_ne_zero _)]

lemma Tinv_mul_Umat_sq : (ModularGroup.T⁻¹ * Umat) ^ 2 = (-1 : SL(2, ℤ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/- ### Part 3: Explicit matrix-entry abelianization homomorphisms on Γ₀(2) -/

def phi2 (M : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 2 :=
  ((M 1 0 / 2 : ℤ) : ZMod 2)

def phi8 (M : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 8 :=
  ((M 0 0 * (M 0 1 + M 1 0 / 2) + (M 0 0 ^ 2 - 1) / 2 : ℤ) : ZMod 8)

def phi3 (M : Matrix (Fin 2) (Fin 2) ℤ) : ZMod 3 :=
  ((M 0 1 * M 1 1 * (1 - M 1 0 ^ 2) + M 1 0 * (M 0 0 + M 1 1) : ℤ) : ZMod 3)

lemma odd_decomp_of_det_one {M : Matrix (Fin 2) (Fin 2) ℤ} {c : ℤ}
    (hc : M 1 0 = 2 * c) (hd : M.det = 1) :
    (∃ u : ℤ, M 0 0 = 2 * u + 1) ∧ (∃ v : ℤ, M 1 1 = 2 * v + 1) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * (2 * c) = 1 := by rwa [Matrix.det_fin_two , hc] at hd
  have ha : ∃ u : ℤ, M 0 0 = 2 * u + 1 := by
    rcases Int.even_or_odd (M 0 0) with ⟨u, hu⟩ | ⟨u, hu⟩
    · exfalso
      have : 2 * (u * M 1 1 - M 0 1 * c) = 1 := by linear_combination hdet - M 1 1 * hu
      omega
    · exact ⟨u, hu⟩
  have hd' : ∃ v : ℤ, M 1 1 = 2 * v + 1 := by
    rcases Int.even_or_odd (M 1 1) with ⟨v, hv⟩ | ⟨v, hv⟩
    · exfalso
      have : 2 * (M 0 0 * v - M 0 1 * c) = 1 := by linear_combination hdet - M 0 0 * hv
      omega
    · exact ⟨v, hv⟩
  exact ⟨ha, hd'⟩

lemma even_mul_succ_int (x : ℤ) : ∃ w : ℤ, x * (x + 1) = 2 * w := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

lemma phi2_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hc1 : (2 : ℤ) ∣ M₁ 1 0) (hc2 : (2 : ℤ) ∣ M₂ 1 0)
    (hd1 : M₁.det = 1) (hd2 : M₂.det = 1) :
    phi2 (M₁ * M₂) = phi2 M₁ + phi2 M₂ := by
  obtain ⟨c1, hc1'⟩ := hc1
  obtain ⟨c2, hc2'⟩ := hc2
  obtain ⟨_, ⟨v1, hv1⟩⟩ := odd_decomp_of_det_one hc1' hd1
  obtain ⟨⟨u2, hu2⟩, _⟩ := odd_decomp_of_det_one hc2' hd2
  have h10 : (M₁ * M₂) 1 0 = 2 * (c1 * M₂ 0 0 + M₁ 1 1 * c2) := by
    simp only [Matrix.mul_apply , Fin.sum_univ_two, hc1', hc2']; ring
  have hdiv1 : M₁ 1 0 / 2 = c1 := by omega
  have hdiv2 : M₂ 1 0 / 2 = c2 := by omega
  have hdiv12 : (M₁ * M₂) 1 0 / 2 = c1 * M₂ 0 0 + M₁ 1 1 * c2 := by omega
  unfold phi2
  rw [hdiv12, hdiv1, hdiv2, ← Int.cast_add ]
  have hdvd : (2 : ℤ) ∣ ((c1 * M₂ 0 0 + M₁ 1 1 * c2) - (c1 + c2)) :=
    ⟨c1 * u2 + v1 * c2, by rw [hu2, hv1]; ring⟩
  have hz : (((c1 * M₂ 0 0 + M₁ 1 1 * c2) - (c1 + c2) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
  push_cast at hz ⊢
  exact sub_eq_zero.mp hz

def mkSL3 (t u v : ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  if t = 0 then
    (if u = 0 then 1 else 2, v, 0, if u = 0 then 1 else 2)
  else if t = 1 then
    (u, u * v - 1, 1, v)
  else
    (u, 2 * (u * v - 1), 2, v)

def phi3Tup (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  x.2.1 * x.2.2.2 * (1 - x.2.2.1 ^ 2) + x.2.2.1 * (x.1 + x.2.2.2)

def mulTup3 (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

lemma exists_mkSL3 :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 → ∃ t u v : ZMod 3, mkSL3 t u v = (a, b, c, d) := by
  decide

lemma phi3_mkSL3_mul :
    ∀ t1 u1 v1 t2 u2 v2 : ZMod 3,
      phi3Tup (mulTup3 (mkSL3 t1 u1 v1) (mkSL3 t2 u2 v2)) =
        phi3Tup (mkSL3 t1 u1 v1) + phi3Tup (mkSL3 t2 u2 v2) := by
  decide

lemma phi3_eq_phi3Tup (M : Matrix (Fin 2) (Fin 2) ℤ) :
    phi3 M = phi3Tup (M 0 0, M 0 1, M 1 0, M 1 1) := by
  unfold phi3 phi3Tup
  push_cast
  rfl

lemma phi3_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hd1 : M₁.det = 1) (hd2 : M₂.det = 1) :
    phi3 (M₁ * M₂) = phi3 M₁ + phi3 M₂ := by
  have h1 : (M₁ 0 0 : ZMod 3) * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) hd1
    rw [Matrix.det_fin_two ] at h; push_cast at h; exact h
  have h2 : (M₂ 0 0 : ZMod 3) * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 = 1 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) hd2
    rw [Matrix.det_fin_two ] at h; push_cast at h; exact h
  obtain ⟨t1, u1, v1, heq1⟩ := exists_mkSL3 _ _ _ _ h1
  obtain ⟨t2, u2, v2, heq2⟩ := exists_mkSL3 _ _ _ _ h2
  rw [phi3_eq_phi3Tup, phi3_eq_phi3Tup, phi3_eq_phi3Tup]
  have hmul_tup :
      (((M₁ * M₂) 0 0 : ZMod 3), ((M₁ * M₂) 0 1 : ZMod 3),
       ((M₁ * M₂) 1 0 : ZMod 3), ((M₁ * M₂) 1 1 : ZMod 3)) =
      mulTup3 (M₁ 0 0, M₁ 0 1, M₁ 1 0, M₁ 1 1) (M₂ 0 0, M₂ 0 1, M₂ 1 0, M₂ 1 1) := by
    simp only [mulTup3, Matrix.mul_apply , Fin.sum_univ_two]
    push_cast; rfl
  rw [hmul_tup, ← heq1, ← heq2]
  exact phi3_mkSL3_mul t1 u1 v1 t2 u2 v2

lemma phi8_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hc1 : (2 : ℤ) ∣ M₁ 1 0) (hc2 : (2 : ℤ) ∣ M₂ 1 0)
    (hd1 : M₁.det = 1) (hd2 : M₂.det = 1) :
    phi8 (M₁ * M₂) = phi8 M₁ + phi8 M₂ := by
  obtain ⟨c1, hc1'⟩ := hc1
  obtain ⟨c2, hc2'⟩ := hc2
  obtain ⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩ := odd_decomp_of_det_one hc1' hd1
  obtain ⟨⟨u2, hu2⟩, ⟨v2, hv2⟩⟩ := odd_decomp_of_det_one hc2' hd2
  set b1 := M₁ 0 1
  set b2 := M₂ 0 1
  have he1 : (2 * u1 + 1) * (2 * v1 + 1) - 2 * b1 * c1 - 1 = 0 := by
    have h := hd1; rw [Matrix.det_fin_two , hu1, hv1, hc1'] at h; linarith
  have he2 : (2 * u2 + 1) * (2 * v2 + 1) - 2 * b2 * c2 - 1 = 0 := by
    have h := hd2; rw [Matrix.det_fin_two , hu2, hv2, hc2'] at h; linarith
  obtain ⟨wu1, hwu1⟩ := even_mul_succ_int u1
  obtain ⟨wu2, hwu2⟩ := even_mul_succ_int u2
  obtain ⟨wb1, hwb1⟩ := even_mul_succ_int b1
  obtain ⟨wc2, hwc2⟩ := even_mul_succ_int c2
  obtain ⟨wbc, hwbc⟩ := even_mul_succ_int (b1 * c2)
  set U : ℤ := u1 + u2 + 2 * u1 * u2 + b1 * c2
  have h00 : (M₁ * M₂) 0 0 = 2 * U + 1 := by
    simp only [Matrix.mul_apply , Fin.sum_univ_two, hu1, hc2', hu2, b1, U]; ring
  have h01 : (M₁ * M₂) 0 1 = (2 * u1 + 1) * b2 + b1 * (2 * v2 + 1) := by
    simp only [Matrix.mul_apply , Fin.sum_univ_two, hu1, hv2, b1, b2]
  have hdiv1 : M₁ 1 0 / 2 = c1 := by omega
  have hdiv2 : M₂ 1 0 / 2 = c2 := by omega
  have hdiv12 : (M₁ * M₂) 1 0 / 2 = c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2 := by
    have : (M₁ * M₂) 1 0 = 2 * (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2) := by
      simp only [Matrix.mul_apply , Fin.sum_univ_two, hc1', hc2', hu2, hv1]; ring
    omega
  have hsqU : ((2 * U + 1) ^ 2 - 1) / 2 = 2 * U * (U + 1) := by
    have : (2 * U + 1) ^ 2 - 1 = 2 * (2 * U * (U + 1)) := by ring
    omega
  have hsq1 : ((2 * u1 + 1) ^ 2 - 1) / 2 = 2 * (u1 * (u1 + 1)) := by
    have : (2 * u1 + 1) ^ 2 - 1 = 2 * (2 * (u1 * (u1 + 1))) := by ring
    omega
  have hsq2 : ((2 * u2 + 1) ^ 2 - 1) / 2 = 2 * (u2 * (u2 + 1)) := by
    have : (2 * u2 + 1) ^ 2 - 1 = 2 * (2 * (u2 * (u2 + 1))) := by ring
    omega
  unfold phi8
  rw [h00, h01, hdiv12, hu1, hu2, hdiv1, hdiv2, hsqU, hsq1, hsq2, ← Int.cast_add ]
  change (((2 * U + 1) * (((2 * u1 + 1) * b2 + b1 * (2 * v2 + 1)) +
      (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2)) + 2 * U * (U + 1) : ℤ) : ZMod 8) =
    ((((2 * u1 + 1) * (b1 + c1) + 2 * (u1 * (u1 + 1))) +
      ((2 * u2 + 1) * (b2 + c2) + 2 * (u2 * (u2 + 1))) : ℤ) : ZMod 8)
  set q8 : ℤ := b1 * c1 * u2 * c2 - b1 ^ 2 * u2 * c2 - b1 ^ 2 * u2 * b2 * c2 ^ 2 +
    b1 ^ 2 * u2 ^ 2 * c2 + 2 * b1 ^ 2 * u2 ^ 2 * v2 * c2 + u1 * u2 + u1 * u2 * b2 +
    u1 * u2 ^ 2 + u1 * c1 * u2 + u1 * c1 * u2 ^ 2 - u1 * b1 * c2 ^ 2 + u1 * b1 * b2 * c2 +
    u1 * b1 * u2 * c2 - u1 * b1 ^ 2 * c1 * c2 ^ 2 + u1 ^ 2 * u2 + u1 ^ 2 * u2 * b2 +
    u1 ^ 2 * u2 ^ 2 + u1 ^ 2 * b1 * c2 ^ 2 + 2 * u1 ^ 2 * v1 * b1 * c2 ^ 2
  have hdvd8 : (8 : ℤ) ∣
      (((2 * U + 1) * (((2 * u1 + 1) * b2 + b1 * (2 * v2 + 1)) +
          (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2)) + 2 * U * (U + 1)) -
        (((2 * u1 + 1) * (b1 + c1) + 2 * (u1 * (u1 + 1))) +
          ((2 * u2 + 1) * (b2 + c2) + 2 * (u2 * (u2 + 1))))) := by
    refine ⟨c1 * wu2 + b2 * wu1 + wb1 * wc2 + u2 * c2 * wb1 + u1 * b1 * wc2 +
      (b2 + c1) * wbc + q8, ?_⟩
    dsimp only [U, q8]
    linear_combination
      (c2 * (1 + 2 * u2) + 2 * b1 * c2 ^ 2 * (1 - 2 * u1)) * he1 +
      ((2 * u1 + 1) * b1 + 2 * b1 ^ 2 * c2 * (1 - 2 * u2)) * he2 +
      4 * c1 * hwu2 + 4 * b2 * hwu1 +
      (2 * c2 * (c2 + 1) + 4 * u2 * c2) * hwb1 +
      (4 * wb1 + 4 * u1 * b1) * hwc2 +
      4 * (b2 + c1) * hwbc
  have hz : (((((2 * U + 1) * (((2 * u1 + 1) * b2 + b1 * (2 * v2 + 1)) +
      (c1 * (2 * u2 + 1) + (2 * v1 + 1) * c2)) + 2 * U * (U + 1)) -
      (((2 * u1 + 1) * (b1 + c1) + 2 * (u1 * (u1 + 1))) +
      ((2 * u2 + 1) * (b2 + c2) + 2 * (u2 * (u2 + 1)))) : ℤ)) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hdvd8
  push_cast at hz ⊢
  exact sub_eq_zero.mp hz

/- ### Part 4: Identification of chiQ0 on Γ₀(2) and triviality on conj(Γ₁(1152 * t)) -/

lemma pow_zmod_add {M : Type*} [CommMonoid M] (z : M) (N : ℕ) [NeZero N] (hz : z ^ N = 1)
    (x y : ZMod N) : z ^ (x + y).val = z ^ x.val * z ^ y.val := by
  calc z ^ (x + y).val
      = 1 ^ ((x.val + y.val) / N) * z ^ ((x.val + y.val) % N) := by simp [ZMod.val_add ]
    _ = (z ^ N) ^ ((x.val + y.val) / N) * z ^ ((x.val + y.val) % N) := by rw [hz]
    _ = z ^ (N * ((x.val + y.val) / N) + (x.val + y.val) % N) := by rw [← pow_mul, ← pow_add]
    _ = z ^ (x.val + y.val) := by rw [Nat.div_add_mod]
    _ = z ^ x.val * z ^ y.val := pow_add z x.val y.val

def psiQ0 : CongruenceSubgroup.Gamma0 2 →* ℂ := by
  let ζT := chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩
  let εE := chiQ0 ⟨ModularGroup.T⁻¹ * Umat,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ T_mem_Gamma02) Umat_mem_Gamma02⟩
  let ζ8 := ζT ^ 9
  let ζ3 := ζT ^ 16
  refine
    { toFun := fun γ =>
        ζ8 ^ (phi8 γ.1.1).val * ζ3 ^ (phi3 γ.1.1).val * εE ^ (phi2 γ.1.1).val
      map_one' := ?_
      map_mul' := ?_ }
  · have h8 : phi8 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by decide
    have h3 : phi3 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by decide
    have h2 : phi2 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by decide
    change ζ8 ^ (phi8 (1 : Matrix (Fin 2) (Fin 2) ℤ)).val *
      ζ3 ^ (phi3 (1 : Matrix (Fin 2) (Fin 2) ℤ)).val *
      εE ^ (phi2 (1 : Matrix (Fin 2) (Fin 2) ℤ)).val = 1
    rw [h8, h3, h2]; simp
  · intro g h
    have hζ8 : ζ8 ^ 8 = 1 := by
      dsimp [ζ8]; rw [← pow_mul, show 9 * 8 = 24 * 3 by decide, pow_mul, chiQ0_pow_24, one_pow]
    have hζ3 : ζ3 ^ 3 = 1 := by
      dsimp [ζ3]; rw [← pow_mul, show 16 * 3 = 24 * 2 by decide, pow_mul, chiQ0_pow_24, one_pow]
    have hε2 : εE ^ 2 = 1 := by
      dsimp [εE]
      rw [← map_pow]
      have hsq : (⟨ModularGroup.T⁻¹ * Umat,
          Subgroup.mul_mem _ (Subgroup.inv_mem _ T_mem_Gamma02) Umat_mem_Gamma02⟩ :
          CongruenceSubgroup.Gamma0 2) ^ 2 = ⟨-1, neg_one_mem_Gamma02⟩ :=
        Subtype.ext Tinv_mul_Umat_sq
      rw [hsq, chiQ0_neg_one]
    have hcg : (2 : ℤ) ∣ g.1.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp g.2
    have hch : (2 : ℤ) ∣ h.1.1 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h.2
    change ζ8 ^ (phi8 (g.1.1 * h.1.1)).val * ζ3 ^ (phi3 (g.1.1 * h.1.1)).val *
        εE ^ (phi2 (g.1.1 * h.1.1)).val = _
    rw [phi8_mul hcg hch g.1.2 h.1.2, phi3_mul g.1.2 h.1.2, phi2_mul hcg hch g.1.2 h.1.2,
      pow_zmod_add ζ8 8 hζ8, pow_zmod_add ζ3 3 hζ3, pow_zmod_add εE 2 hε2]
    ring

lemma chiQ0_eq_psiQ0 (γ : CongruenceSubgroup.Gamma0 2) : chiQ0 γ = psiQ0 γ := by
  suffices ∀ x (hx : x ∈ CongruenceSubgroup.Gamma0 2),
      chiQ0 ⟨x, hx⟩ = psiQ0 ⟨x, hx⟩ from this γ.1 γ.2
  intro x hx
  have hx' : x ∈ Subgroup.closure ({(-1 : SL(2, ℤ)), ModularGroup.T, Umat} : Set SL(2, ℤ)) := by
    rwa [← Gamma02_eq_closure]
  induction hx' using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl
    · rw [show (⟨-1, hx⟩ : CongruenceSubgroup.Gamma0 2) = ⟨-1, neg_one_mem_Gamma02⟩ from rfl,
        chiQ0_neg_one]
      have h8 : phi8 ((-1 : SL(2, ℤ)).1) = 0 := by decide
      have h3 : phi3 ((-1 : SL(2, ℤ)).1) = 0 := by decide
      have h2 : phi2 ((-1 : SL(2, ℤ)).1) = 0 := by decide
      change 1 = (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 9) ^ (phi8 ((-1 : SL(2, ℤ)).1)).val *
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 16) ^ (phi3 ((-1 : SL(2, ℤ)).1)).val *
        chiQ0 ⟨ModularGroup.T⁻¹ * Umat, _⟩ ^ (phi2 ((-1 : SL(2, ℤ)).1)).val
      rw [h8, h3, h2]; simp
    · have h8 : phi8 ModularGroup.T.1 = 1 := by decide
      have h3 : phi3 ModularGroup.T.1 = 1 := by decide
      have h2 : phi2 ModularGroup.T.1 = 0 := by decide
      have hv8 : (1 : ZMod 8).val = 1 := by decide
      have hv3 : (1 : ZMod 3).val = 1 := by decide
      change chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ =
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 9) ^ (phi8 ModularGroup.T.1).val *
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 16) ^ (phi3 ModularGroup.T.1).val *
        chiQ0 ⟨ModularGroup.T⁻¹ * Umat, _⟩ ^ (phi2 ModularGroup.T.1).val
      rw [h8, h3, h2, hv8, hv3, ZMod.val_zero , pow_one, pow_one, pow_zero, mul_one, ← pow_add,
        show 9 + 16 = 24 + 1 by decide, pow_add, chiQ0_pow_24, one_mul, pow_one]
    · have h8 : phi8 Umat.1 = 1 := by decide
      have h3 : phi3 Umat.1 = 1 := by decide
      have h2 : phi2 Umat.1 = 1 := by decide
      have hv8 : (1 : ZMod 8).val = 1 := by decide
      have hv3 : (1 : ZMod 3).val = 1 := by decide
      have hv2 : (1 : ZMod 2).val = 1 := by decide
      change chiQ0 ⟨Umat, Umat_mem_Gamma02⟩ =
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 9) ^ (phi8 Umat.1).val *
        (chiQ0 ⟨ModularGroup.T, T_mem_Gamma02⟩ ^ 16) ^ (phi3 Umat.1).val *
        chiQ0 ⟨ModularGroup.T⁻¹ * Umat, _⟩ ^ (phi2 Umat.1).val
      rw [h8, h3, h2, hv8, hv3, hv2, pow_one, pow_one, pow_one, ← pow_add,
        show 9 + 16 = 24 + 1 by decide, pow_add, chiQ0_pow_24, one_mul, pow_one]
      have hU : (⟨Umat, Umat_mem_Gamma02⟩ : CongruenceSubgroup.Gamma0 2) =
          ⟨ModularGroup.T, T_mem_Gamma02⟩ * ⟨ModularGroup.T⁻¹ * Umat,
            Subgroup.mul_mem _ (Subgroup.inv_mem _ T_mem_Gamma02) Umat_mem_Gamma02⟩ := by
        apply Subtype.ext
        rw [Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      conv_lhs => rw [hU]
      rw [map_mul]
  | one => exact (chiQ0.map_one).trans (psiQ0.map_one).symm
  | mul x y hx1 hy1 ihx ihy =>
    have hx0 : x ∈ CongruenceSubgroup.Gamma0 2 := by rwa [Gamma02_eq_closure]
    have hy0 : y ∈ CongruenceSubgroup.Gamma0 2 := by rwa [Gamma02_eq_closure]
    change chiQ0 (⟨x, hx0⟩ * ⟨y, hy0⟩) = psiQ0 (⟨x, hx0⟩ * ⟨y, hy0⟩)
    rw [map_mul, map_mul, ihx hx0, ihy hy0]
  | inv x hx1 ihx =>
    have hx0 : x ∈ CongruenceSubgroup.Gamma0 2 := by rwa [Gamma02_eq_closure]
    change chiQ0 ⟨x, hx0⟩⁻¹ = psiQ0 ⟨x, hx0⟩⁻¹
    rw [map_inv, map_inv, ihx hx0]

def Q24 (τ : ℍ) : ℂ := q0 (dilR 24 (by decide) • τ)

lemma Q24_mdiff : MDiff Q24 :=
  q0_mdiff.comp (UpperHalfPlane.mdifferentiable_smul (det_dilR_pos 24 (by decide)))

lemma Q24_slash_Gamma1 (t : ℕ) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma1 (1152 * t)) :
    Q24 ∣[(0 : ℤ)] γ = Q24 := by
  rw [CongruenceSubgroup.Gamma1_mem] at hγ
  obtain ⟨ha, _, hc⟩ := hγ
  have h1152_c : ((1152 * t : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have h1152_a : ((1152 * t : ℕ) : ℤ) ∣ (γ 0 0 - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd ]; push_cast; rw [ha, sub_self]
  have ht_dvd : (1152 : ℤ) ∣ ((1152 * t : ℕ) : ℤ) := ⟨t, by push_cast; ring⟩
  have hc1152 : (1152 : ℤ) ∣ γ 1 0 := ht_dvd.trans h1152_c
  have ha1152 : (1152 : ℤ) ∣ (γ 0 0 - 1) := ht_dvd.trans h1152_a
  have hc24 : ((24 : ℕ) : ℤ) ∣ γ 1 0 := (show (24 : ℤ) ∣ 1152 by decide).trans hc1152
  let γ' := conjDilGamma0 24 γ hc24
  have hc'_48 : (48 : ℤ) ∣ γ' 1 0 := by
    obtain ⟨m, hm⟩ := hc1152
    refine ⟨m, ?_⟩
    have h1152m : (1152 : ℤ) * m = 24 * (48 * m) := by ring
    change γ 1 0 / (24 : ℤ) = 48 * m
    rw [hm, h1152m, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0)]
  have hγ'_G02 : γ' ∈ CongruenceSubgroup.Gamma0 2 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd ]
    exact (show (2 : ℤ) ∣ 48 by decide).trans hc'_48
  have hphi2 : phi2 γ'.1 = 0 := by
    unfold phi2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd ]
    obtain ⟨m, hm⟩ := hc'_48
    refine ⟨12 * m, ?_⟩
    have h48m : (48 : ℤ) * m = 2 * (2 * (12 * m)) := by ring
    rw [hm, h48m, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    push_cast; ring
  have hphi3 : phi3 γ'.1 = 0 := by
    unfold phi3
    have hb : (γ' 0 1 : ZMod 3) = 0 := by
      change (((24 : ℤ) * γ 0 1 : ℤ) : ZMod 3) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd ]
      exact ⟨8 * γ 0 1, by ring⟩
    have hc3 : (γ' 1 0 : ZMod 3) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd ]
      exact (show (3 : ℤ) ∣ 48 by decide).trans hc'_48
    push_cast; rw [hb, hc3]; ring
  have hphi8 : phi8 γ'.1 = 0 := by
    obtain ⟨m, hm⟩ := hc'_48
    obtain ⟨u, hu⟩ : (8 : ℤ) ∣ (γ' 0 0 - 1) := by
      change (8 : ℤ) ∣ (γ 0 0 - 1)
      exact (show (8 : ℤ) ∣ 1152 by decide).trans ha1152
    have ha' : γ' 0 0 = 8 * u + 1 := by linarith
    have hb' : γ' 0 1 = 8 * (3 * γ 0 1) := by
      change (24 : ℤ) * γ 0 1 = 8 * (3 * γ 0 1); ring
    have hc' : γ' 1 0 / 2 = 8 * (3 * m) := by
      have h48m : (48 : ℤ) * m = 2 * (8 * (3 * m)) := by ring
      rw [hm, h48m, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hsq : (γ' 0 0 ^ 2 - 1) / 2 = 8 * (4 * u ^ 2 + u) := by
      rw [ha']
      have h2u : (8 * u + 1) ^ 2 - 1 = 2 * (8 * (4 * u ^ 2 + u)) := by ring
      rw [h2u, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    unfold phi8
    rw [hb', hc', hsq, ha']
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd ]
    exact ⟨(8 * u + 1) * (3 * γ 0 1 + 3 * m) + (4 * u ^ 2 + u), by ring⟩
  have hchi : chiQ0 ⟨γ', hγ'_G02⟩ = 1 := by
    rw [chiQ0_eq_psiQ0]; simp [psiQ0, hphi8, hphi3, hphi2]
  ext τ
  simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one]
  unfold Q24
  rw [dilR_smul_SL 24 (by decide) γ hc24 τ]
  have hsm := q0_smul_eq ⟨γ', hγ'_G02⟩ (dilR 24 (by decide) • τ)
  change q0 (γ' • (dilR 24 (by decide) • τ)) = _
  rw [hsm]
  change chiQ0 ⟨γ', hγ'_G02⟩ * q0 (dilR 24 (by decide) • τ) = _
  rw [hchi, one_mul]

/- ### Part 5: Hermite decomposition and cusp vanishing at all cusps -/

lemma pow_slash (f : ℍ → ℂ) (g : SL(2, ℤ)) (k n : ℕ) :
    (f ^ n) ∣[((n * k : ℕ) : ℤ)] g = (f ∣[(k : ℤ)] g) ^ n := by
  induction n with
  | zero => ext z; simp [SL_slash_apply]
  | succ n ih => rw [pow_succ, Nat.succ_mul, Nat.cast_add , mul_slash_SL2, ih, pow_succ]

lemma zero_of_pow_24 {f : ℍ → ℂ} (h : IsZeroAtImInfty (f ^ 24)) : IsZeroAtImInfty f := by
  rw [isZeroAtImInfty_iff] at h ⊢
  intro ε hε
  obtain ⟨b, hb⟩ := h (ε ^ 24) (by positivity)
  refine ⟨b, fun z hz => ?_⟩
  have ht := hb z hz
  simp only [Pi.pow_apply, norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by decide : 24 ≠ 0) hε.le ht

def upperGL (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) : GL (Fin 2) ℝ :=
  mkOfDetNeZero !![(A : ℝ), (B : ℝ); 0, (D : ℝ)] (by
    rw [Matrix.det_fin_two_of ]
    have hpos : (0 : ℝ) < (A : ℝ) * (D : ℝ) - (B : ℝ) * 0 := by simp [hA, hD]
    exact ne_of_gt hpos)

lemma val_upperGL (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) :
    ((upperGL A B D hA hD : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(A : ℝ), (B : ℝ); 0, (D : ℝ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperGL, mkOfDetNeZero]

lemma det_upperGL (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) :
    (upperGL A B D hA hD).det.val = (A : ℝ) * (D : ℝ) := by
  rw [val_det_apply, val_upperGL, Matrix.det_fin_two_of ]; ring

lemma im_upperGL_smul (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) (τ : ℍ) :
    (upperGL A B D hA hD • τ).im = ((A : ℝ) / (D : ℝ)) * τ.im := by
  have hden : UpperHalfPlane.denom (upperGL A B D hA hD) τ = (D : ℂ) := by
    simp [UpperHalfPlane.denom, val_upperGL]
  rw [UpperHalfPlane.im_smul_eq_div_normSq, det_upperGL, abs_of_pos (by positivity), hden]
  have hns : Complex.normSq (D : ℂ) = (D : ℝ) ^ 2 := by
    change Complex.normSq ((D : ℝ) : ℂ) = (D : ℝ) ^ 2
    rw [Complex.normSq_ofReal ]; ring
  rw [hns]
  have hDR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp [hDR]

lemma hermite_dilR_mul_SL (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) :
    ∃ (σ : SL(2, ℤ)) (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D),
      A * D = M ∧
      dilR M hM * Matrix.SpecialLinearGroup.mapGL ℝ γ =
        Matrix.SpecialLinearGroup.mapGL ℝ σ * upperGL A B D hA hD := by
  set p : ℤ := (M : ℤ) * γ 0 0
  set r0 : ℤ := γ 1 0
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rwa [Matrix.det_fin_two ] at h
  set A : ℕ := p.gcd r0
  have hA : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    obtain ⟨hp0, hr0⟩ := Int.gcd_eq_zero_iff.mp hA0
    have hγ00 : γ 0 0 = 0 := (mul_eq_zero.mp hp0).resolve_left (by exact_mod_cast hM.ne')
    have hγ10 : γ 1 0 = 0 := hr0
    rw [hγ00, hγ10] at hdetγ; norm_num at hdetγ
  have hdvd_p : (A : ℤ) ∣ p := Int.gcd_dvd_left p r0
  have hdvd_r : (A : ℤ) ∣ r0 := Int.gcd_dvd_right p r0
  set p' : ℤ := p / (A : ℤ)
  set r' : ℤ := r0 / (A : ℤ)
  have hp' : (A : ℤ) * p' = p := Int.mul_ediv_cancel' hdvd_p
  have hr' : (A : ℤ) * r' = r0 := Int.mul_ediv_cancel' hdvd_r
  set v0 : ℤ := p.gcdA r0
  set u0 : ℤ := -p.gcdB r0
  have hbez : p' * v0 - r' * u0 = 1 := by
    have hab : (A : ℤ) = p * p.gcdA r0 + r0 * p.gcdB r0 := Int.gcd_eq_gcd_ab p r0
    have hmul : (A : ℤ) * (p' * v0 - r' * u0) = (A : ℤ) * 1 := by
      dsimp only [v0, u0]
      linear_combination -hab + v0 * hp' + p.gcdB r0 * hr'
    exact mul_left_cancel₀ (by exact_mod_cast hA.ne') hmul
  let σ : SL(2, ℤ) := ⟨!![p', u0; r', v0], by rw [Matrix.det_fin_two_of ]; linarith⟩
  set B : ℤ := v0 * ((M : ℤ) * γ 0 1) - u0 * γ 1 1
  set D_int : ℤ := -r' * ((M : ℤ) * γ 0 1) + p' * γ 1 1
  have hmat_int :
      (!![(M : ℤ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * γ.1 =
        σ.1 * !![(A : ℤ), B; 0, D_int] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.mul_apply , Fin.sum_univ_two, Matrix.of_apply ,
        Matrix.cons_val_zero , Matrix.cons_val_one , σ]
      linear_combination -hp'
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply , Fin.sum_univ_two, Matrix.of_apply ,
        Matrix.cons_val_zero , Matrix.cons_val_one , σ, B, D_int]
      linear_combination -((M : ℤ) * γ 0 1) * hbez
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply , Fin.sum_univ_two, Matrix.of_apply ,
        Matrix.cons_val_zero , Matrix.cons_val_one , σ]
      linear_combination -hr'
    · simp only [Fin.mk_one, Matrix.mul_apply , Fin.sum_univ_two, Matrix.of_apply ,
        Matrix.cons_val_zero , Matrix.cons_val_one , σ, B, D_int]
      linear_combination -(γ 1 1) * hbez
  have hAD_int : (A : ℤ) * D_int = (M : ℤ) := by
    have hd := congrArg Matrix.det hmat_int
    rw [Matrix.det_mul , Matrix.det_mul , γ.2, σ.2, Matrix.det_fin_two_of ,
      Matrix.det_fin_two_of ] at hd
    linarith
  have hD_pos_int : 0 < D_int := by
    by_contra hle
    have : (A : ℤ) * D_int ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    have : (0 : ℤ) < M := by exact_mod_cast hM
    omega
  set D : ℕ := D_int.toNat
  have hD_eq : (D : ℤ) = D_int := Int.toNat_of_nonneg hD_pos_int.le
  have hD : 0 < D := by omega
  have hAD : A * D = M := by
    have : ((A * D : ℕ) : ℤ) = (M : ℤ) := by push_cast; rw [hD_eq]; exact hAD_int
    exact_mod_cast this
  refine ⟨σ, A, B, D, hA, hD, hAD, ?_⟩
  apply Units.ext
  change (dilR M hM).1 * (Matrix.SpecialLinearGroup.mapGL ℝ γ).1 =
    (Matrix.SpecialLinearGroup.mapGL ℝ σ).1 * (upperGL A B D hA hD).1
  rw [val_dilR, val_upperGL]
  ext i j
  have hij := congrFun (congrFun hmat_int i) j
  have hijR := congrArg (Int.cast : ℤ → ℝ) hij
  simp only [Matrix.mul_apply , Fin.sum_univ_two, Int.cast_add , Int.cast_mul ] at hijR
  fin_cases i <;> fin_cases j <;> {
    simp only [Matrix.mul_apply , Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix ,
      Matrix.SpecialLinearGroup.map_apply_coe , RingHom.mapMatrix_apply]
    simpa [← hD_eq] using hijR
  }

lemma deltaDil_slash_eq_upper (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) :
    ∃ (A : ℕ) (B : ℤ) (D : ℕ) (hA : 0 < A) (hD : 0 < D) (C0 : ℂ),
      A * D = M ∧ C0 ≠ 0 ∧
      ∀ τ : ℍ, (deltaDil M hM ∣[(12 : ℤ)] γ) τ =
        C0 * ModularForm.discriminant (upperGL A B D hA hD • τ) := by
  obtain ⟨σ, A, B, D, hA, hD, hAD, hmul⟩ := hermite_dilR_mul_SL M hM γ
  refine ⟨A, B, D, hA, hD, (D : ℂ) ^ (-12 : ℤ), hAD,
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr hD.ne'), fun τ => ?_⟩
  change (deltaDil M hM ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) τ = _
  rw [deltaDil_eq_smul_slash M hM, real_smul_slash, ← SlashAction.slash_mul,
    hmul, SlashAction.slash_mul]
  have hinv : ⇑CuspForm.discriminant ∣[(12 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ σ =
      ⇑CuspForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ σ) ⟨σ, rfl⟩
  rw [hinv]
  simp only [Pi.smul_apply, Complex.real_smul , ModularForm.slash_def, CuspForm.coe_discriminant]
  have hdetU : (upperGL A B D hA hD).det.val = (M : ℝ) := by
    rw [det_upperGL, ← Nat.cast_mul , hAD]
  have hposU : 0 < (upperGL A B D hA hD).det.val := by
    rw [hdetU]; exact_mod_cast hM
  have hdenU : UpperHalfPlane.denom (upperGL A B D hA hD) τ = (D : ℂ) := by
    simp [UpperHalfPlane.denom, val_upperGL]
  rw [sigma_eq_self_of_det_pos _ hposU, hdetU, abs_of_pos (by exact_mod_cast hM), hdenU]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  norm_num
  field_simp [hM0, hD0]

lemma discriminant_upper_bound_atImInfty :
    ∀ᶠ w : ℍ in atImInfty, ‖ModularForm.discriminant w‖ ≤ 2 * Real.exp (-2 * Real.pi * w.im) := by
  have hprod := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.eventually
    (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hprod] with w hw
  rw [ModularForm.discriminant_eq_q_prod, norm_mul]
  have hq : ‖Function.Periodic.qParam 1 (w : ℂ)‖ = Real.exp (-2 * Real.pi * w.im) := by
    simp [Function.Periodic.qParam , Complex.norm_exp ]
  rw [hq]
  have hlt : ‖(∏' n : ℕ, (1 - ModularForm.eta_q n w) ^ 24) - 1‖ < 1 := by
    rwa [Complex.dist_eq ] at hw
  have hle2 : ‖∏' n : ℕ, (1 - ModularForm.eta_q n w) ^ 24‖ ≤ 2 := by
    have := norm_sub_norm_le (∏' n : ℕ, (1 - ModularForm.eta_q n w) ^ 24) 1
    rw [norm_one] at this; linarith
  nlinarith [Real.exp_pos (-2 * Real.pi * w.im)]

lemma discriminant_lower_bound_atImInfty :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ w : ℍ in atImInfty,
      Real.exp (-2 * Real.pi * w.im) ≤ K * ‖ModularForm.discriminant w‖ := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp ModularForm.exp_isBigO_discriminant
  refine ⟨max K 1, by positivity, ?_⟩
  filter_upwards [hK] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (norm_nonneg _))

def FVal (t d : ℕ) (ht : 0 < t) : ℍ → ℂ :=
  deltaDil (24 * t) (by positivity) ^ d * Q24

lemma FVal_mdiff (t d : ℕ) (ht : 0 < t) : MDiff (FVal t d ht) :=
  ((deltaDil_mdiff (24 * t) (by positivity)).pow d).mul Q24_mdiff

lemma FVal_slash_Gamma1 (t d : ℕ) (ht : 0 < t) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma1 (1152 * t)) :
    FVal t d ht ∣[((12 * d : ℕ) : ℤ)] γ = FVal t d ht := by
  have hc : ((24 * t : ℕ) : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma1_mem] at hγ
    have h1152 : ((1152 * t : ℕ) : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.2
    exact dvd_trans ⟨48, by push_cast; ring⟩ h1152
  have hd_slash : (deltaDil (24 * t) (by positivity) ^ d) ∣[((12 * d : ℕ) : ℤ)] γ =
      deltaDil (24 * t) (by positivity) ^ d := by
    rw [Nat.mul_comm 12 d, pow_slash]
    have h12 := deltaDil_slash_of_dvd (24 * t) (by positivity) γ hc
    simpa using congrArg (fun g => g ^ d) h12
  have hQ_slash := Q24_slash_Gamma1 t γ hγ
  unfold FVal
  have hmul := mul_slash_SL2 ((12 * d : ℕ) : ℤ) (0 : ℤ) γ
    (deltaDil (24 * t) (by positivity) ^ d) Q24
  rw [add_zero] at hmul
  rw [hmul, hd_slash, hQ_slash]

lemma FVal_pow_24_slash_eq (t d : ℕ) (ht : 0 < t) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((FVal t d ht ^ 24) ∣[((288 * d : ℕ) : ℤ)] γ) τ =
      ((deltaDil (24 * t) (by positivity) ∣[(12 : ℤ)] γ) τ) ^ (24 * d) *
        ((deltaDil 24 (by decide) ∣[(12 : ℤ)] γ) τ) /
        ((deltaDil 48 (by decide) ∣[(12 : ℤ)] γ) τ) := by
  have hQ24_pow : ∀ z : ℍ, Q24 z ^ 24 = deltaDil 24 (by decide) z / deltaDil 48 (by decide) z := by
    intro z
    unfold Q24
    rw [q0_pow_24]
    have h1 : dilR 1 (by decide) • (dilR 24 (by decide) • z) = dilR 24 (by decide) • z :=
      dilR_one_smul _
    have h2 : dilR 2 (by decide) • (dilR 24 (by decide) • z) = dilR 48 (by decide) • z := by
      ext; simp [coe_dilR_smul]; ring
    simp only [deltaDil, h1, h2]
  rw [SL_slash_apply, SL_slash_apply, SL_slash_apply, SL_slash_apply]
  simp only [Pi.pow_apply, Pi.mul_apply, FVal, mul_pow, ← pow_mul, Nat.mul_comm d 24, hQ24_pow]
  set den : ℂ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ
  have hden_ne : den ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
  have hden_pow : (den ^ (-12 : ℤ)) ^ (24 * d) = den ^ (-((288 * d : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [hden_pow]
  have hd48_ne : deltaDil 48 (by decide) (γ • τ) ≠ 0 :=
    ModularForm.discriminant_ne_zero _
  have hden12_ne : den ^ (-12 : ℤ) ≠ 0 := zpow_ne_zero _ hden_ne
  field_simp [hd48_ne, hden12_ne]

lemma cusp_bound_real (n : ℕ) (x1 x2 x3 c1 c2 c3 K r1 r2 r3 y : ℝ)
    (hx1_0 : 0 ≤ x1) (hx2_0 : 0 ≤ x2) (_hx3_0 : 0 < x3)
    (hc1_0 : 0 ≤ c1) (hc2_0 : 0 ≤ c2) (hc3_0 : 0 < c3) (hK : 0 < K) (hy : 0 ≤ y)
    (hx1 : x1 ≤ 2 * Real.exp (-2 * Real.pi * (r1 * y)))
    (hx2 : x2 ≤ 2 * Real.exp (-2 * Real.pi * (r2 * y)))
    (hx3 : Real.exp (-2 * Real.pi * (r3 * y)) ≤ K * x3)
    (hslope : 1 ≤ (n : ℝ) * r1 + r2 - r3) :
    (c1 * x1) ^ n * (c2 * x2) / (c3 * x3) ≤
      ((2 * c1) ^ n * (2 * c2) * K / c3) * Real.exp (-2 * Real.pi * y) := by
  have h1 : (c1 * x1) ^ n ≤ (2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) := by
    have hle : c1 * x1 ≤ (2 * c1) * Real.exp (-2 * Real.pi * (r1 * y)) := by
      have := mul_le_mul_of_nonneg_left hx1 hc1_0
      linarith
    calc (c1 * x1) ^ n ≤ ((2 * c1) * Real.exp (-2 * Real.pi * (r1 * y))) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hc1_0 hx1_0) hle n
      _ = (2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) := by
          rw [mul_pow, ← Real.exp_nat_mul ]; congr 2; ring
  have h2 : c2 * x2 ≤ (2 * c2) * Real.exp (-2 * Real.pi * (r2 * y)) := by
    have := mul_le_mul_of_nonneg_left hx2 hc2_0
    linarith
  have h3 : Real.exp (-2 * Real.pi * (r3 * y)) / K ≤ x3 :=
    (div_le_iff₀ hK).mpr (by linarith [hx3])
  have hexp :
      Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) * Real.exp (-2 * Real.pi * (r2 * y)) /
        Real.exp (-2 * Real.pi * (r3 * y)) ≤
      Real.exp (-2 * Real.pi * y) := by
    rw [← Real.exp_add , ← Real.exp_sub ]
    apply Real.exp_le_exp.mpr
    have hpi : 0 ≤ 2 * Real.pi * y := mul_nonneg (by positivity) hy
    have hrew : -2 * Real.pi * ((n : ℝ) * r1 * y) + -2 * Real.pi * (r2 * y) -
        -2 * Real.pi * (r3 * y) =
        -(2 * Real.pi * y) * ((n : ℝ) * r1 + r2 - r3) := by ring
    rw [hrew]
    nlinarith
  have hnum12 : (c1 * x1) ^ n * (c2 * x2) ≤
      ((2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y))) *
        ((2 * c2) * Real.exp (-2 * Real.pi * (r2 * y))) :=
    mul_le_mul h1 h2 (mul_nonneg hc2_0 hx2_0) (by positivity)
  have hden_pos : 0 < c3 * (Real.exp (-2 * Real.pi * (r3 * y)) / K) :=
    mul_pos hc3_0 (div_pos (Real.exp_pos _) hK)
  have hden_le : c3 * (Real.exp (-2 * Real.pi * (r3 * y)) / K) ≤ c3 * x3 :=
    mul_le_mul_of_nonneg_left h3 hc3_0.le
  calc (c1 * x1) ^ n * (c2 * x2) / (c3 * x3)
      ≤ ((2 * c1) ^ n * Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y))) *
          ((2 * c2) * Real.exp (-2 * Real.pi * (r2 * y))) /
          (c3 * (Real.exp (-2 * Real.pi * (r3 * y)) / K)) :=
        div_le_div₀ (by positivity) hnum12 hden_pos hden_le
    _ = ((2 * c1) ^ n * (2 * c2) * K / c3) *
          (Real.exp (-2 * Real.pi * ((n : ℝ) * r1 * y)) * Real.exp (-2 * Real.pi * (r2 * y)) /
            Real.exp (-2 * Real.pi * (r3 * y))) := by
        field_simp [hc3_0.ne', hK.ne']
    _ ≤ ((2 * c1) ^ n * (2 * c2) * K / c3) * Real.exp (-2 * Real.pi * y) := by
        apply mul_le_mul_of_nonneg_left hexp
        positivity

lemma FVal_zero_at_all_cusps (t d : ℕ) (ht : 0 < t) (hd : 49 * t ≤ d) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (FVal t d ht ∣[((12 * d : ℕ) : ℤ)] γ) := by
  apply zero_of_pow_24
  have hpow : (FVal t d ht ∣[((12 * d : ℕ) : ℤ)] γ) ^ 24 =
      (FVal t d ht ^ 24) ∣[((288 * d : ℕ) : ℤ)] γ := by
    have hp := pow_slash (FVal t d ht) γ (12 * d) 24
    have hm : 24 * (12 * d) = 288 * d := by ring
    rw [hm] at hp
    exact hp.symm
  rw [hpow]
  obtain ⟨A1, B1, D1, hA1, hD1, C1, hAD1, _, hEq1⟩ :=
    deltaDil_slash_eq_upper (24 * t) (by positivity) γ
  obtain ⟨A2, B2, D2, hA2, hD2, C2, hAD2, _, hEq2⟩ :=
    deltaDil_slash_eq_upper 24 (by decide) γ
  obtain ⟨A3, B3, D3, hA3, hD3, C3, hAD3, hC3, hEq3⟩ :=
    deltaDil_slash_eq_upper 48 (by decide) γ
  obtain ⟨K, hKpos, hlow⟩ := discriminant_lower_bound_atImInfty
  have h1_ev := (UpperHalfPlane.tendsto_smul_atImInfty
    (g := upperGL A1 B1 D1 hA1 hD1) (by simp [val_upperGL])).eventually
    discriminant_upper_bound_atImInfty
  have h2_ev := (UpperHalfPlane.tendsto_smul_atImInfty
    (g := upperGL A2 B2 D2 hA2 hD2) (by simp [val_upperGL])).eventually
    discriminant_upper_bound_atImInfty
  have h3_ev := (UpperHalfPlane.tendsto_smul_atImInfty
    (g := upperGL A3 B3 D3 hA3 hD3) (by simp [val_upperGL])).eventually hlow
  have hslope : 1 ≤ ((24 * d : ℕ) : ℝ) * ((A1 : ℝ) / D1) + (A2 : ℝ) / D2 - (A3 : ℝ) / D3 := by
    have hD1_le : D1 ≤ 24 * t := by
      have : 1 * D1 ≤ A1 * D1 := Nat.mul_le_mul_right D1 hA1
      omega
    have hA1_ge : 1 / (24 * (t : ℝ)) ≤ (A1 : ℝ) / D1 := by
      have hD1R : (D1 : ℝ) ≤ 24 * (t : ℝ) := by exact_mod_cast hD1_le
      have hA1R : (1 : ℝ) ≤ A1 := by exact_mod_cast hA1
      calc 1 / (24 * (t : ℝ)) ≤ 1 / (D1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) hD1R
        _ ≤ (A1 : ℝ) / D1 := div_le_div_of_nonneg_right hA1R (by positivity)
    have h24d : (49 : ℝ) ≤ ((24 * d : ℕ) : ℝ) * ((A1 : ℝ) / D1) := by
      have hdR : 49 * (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      push_cast
      calc (49 : ℝ) = (24 * (49 * (t : ℝ))) * (1 / (24 * (t : ℝ))) := by
            field_simp [show (t : ℝ) ≠ 0 by positivity]
        _ ≤ (24 * (d : ℝ)) * ((A1 : ℝ) / D1) :=
            mul_le_mul (by linarith) hA1_ge (by positivity) (by positivity)
    have hA3_le : (A3 : ℝ) / D3 ≤ 48 := by
      have hA3_48 : A3 ≤ 48 := by
        have : A3 * 1 ≤ A3 * D3 := Nat.mul_le_mul_left A3 hD3
        omega
      have hD3R : (1 : ℝ) ≤ D3 := by exact_mod_cast hD3
      calc (A3 : ℝ) / D3 ≤ (A3 : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hD3R
        _ ≤ 48 := by simpa using (show (A3 : ℝ) ≤ 48 by exact_mod_cast hA3_48)
    have hA2_nn : 0 ≤ (A2 : ℝ) / D2 := by positivity
    linarith
  set Mconst : ℝ := (2 * ‖C1‖) ^ (24 * d) * (2 * ‖C2‖) * K / ‖C3‖
  have hbound : ∀ᶠ τ : ℍ in atImInfty,
      ‖((FVal t d ht ^ 24) ∣[((288 * d : ℕ) : ℤ)] γ) τ‖ ≤
        Mconst * Real.exp (-2 * Real.pi * τ.im) := by
    filter_upwards [h1_ev, h2_ev, h3_ev,
      (UpperHalfPlane.atImInfty_mem _).mpr ⟨0, fun z hz => hz⟩] with τ h1 h2 h3 hτ0
    rw [FVal_pow_24_slash_eq, hEq1, hEq2, hEq3, norm_div, norm_mul, norm_pow, norm_mul, norm_mul,
      norm_mul]
    simp only [im_upperGL_smul] at h1 h2 h3
    exact cusp_bound_real (24 * d)
      ‖ModularForm.discriminant (upperGL A1 B1 D1 hA1 hD1 • τ)‖
      ‖ModularForm.discriminant (upperGL A2 B2 D2 hA2 hD2 • τ)‖
      ‖ModularForm.discriminant (upperGL A3 B3 D3 hA3 hD3 • τ)‖
      ‖C1‖ ‖C2‖ ‖C3‖ K ((A1 : ℝ) / D1) ((A2 : ℝ) / D2) ((A3 : ℝ) / D3) τ.im
      (norm_nonneg _) (norm_nonneg _)
      (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero _))
      (norm_nonneg _) (norm_nonneg _) (norm_pos_iff.mpr hC3) hKpos hτ0
      h1 h2 h3 hslope
  have htend0 : Tendsto (fun τ : ℍ => Mconst * Real.exp (-2 * Real.pi * τ.im)) atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -2 * Real.pi * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos ])
    have h2 : Tendsto (fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im)) atImInfty (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp h1).comp tendsto_comap
    simpa using h2.const_mul Mconst
  rw [IsZeroAtImInfty, ZeroAtFilter]
  exact squeeze_zero_norm' hbound htend0

def mkAhlgrenCuspForm (t d : ℕ) (ht : 0 < t) (hd : 49 * t ≤ d) :
    CuspForm (↑(CongruenceSubgroup.Gamma1 (1152 * t)) : Subgroup (GL (Fin 2) ℝ))
      ((12 * d : ℕ) : ℤ) := by
  have hL : 0 < 1152 * t := by positivity
  letI : NeZero (1152 * t) := ⟨hL.ne'⟩
  refine
    { toFun := FVal t d ht
      slash_action_eq' := ?_
      holo' := FVal_mdiff t d ht
      zero_at_cusps' := ?_ }
  · rintro _ ⟨γ, hγ, rfl⟩
    exact FVal_slash_Gamma1 t d ht γ hγ
  · intro c hc
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hcSL]
    intro γ _
    exact FVal_zero_at_all_cusps t d ht hd γ

end AhlgrenEvenH2

namespace AhlgrenEvenP3

open Complex UpperHalfPlane ModularForm Filter Finset PowerSeries PowerSeries.WithPiTopology
open scoped Manifold Topology Real Classical

lemma coeff_mul_one_sub_X_pow_ps {R : Type*} [CommRing R] (g : R⟦X⟧) {m k : ℕ} (hk : m < k) :
    (g * (1 - X ^ k)).coeff m = g.coeff m := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr hk), sub_zero]

lemma coeff_prod_range_eq_pentagonal {R : Type*} [CommRing R] (n D : ℕ) (hD : n ≤ D) :
    (∏ k ∈ Finset.range D, (1 - (X : R⟦X⟧) ^ (k + 1))).coeff n =
      (PowerSeries.pentagonalSeries R).coeff n := by
  have htrim : ∀ K₁ K₂ : ℕ, n ≤ K₁ → K₁ ≤ K₂ →
      (∏ k ∈ Finset.range K₂, (1 - (X : R⟦X⟧) ^ (k + 1))).coeff n =
      (∏ k ∈ Finset.range K₁, (1 - (X : R⟦X⟧) ^ (k + 1))).coeff n := by
    intro K₁ K₂ hn h12
    induction K₂, h12 using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ , coeff_mul_one_sub_X_pow_ps _ (by omega : n < M + 1), ih]
  have hev := (Filter.tendsto_finset_range.eventually
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R n))
  rw [Filter.eventually_atTop ] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  set M := max D M₀
  rw [← htrim D M hD (le_max_left _ _)]
  exact hM₀ M (le_max_right _ _)
/- ### Section 2: Characteristic-2 Frobenius & partition-pentagonal inverse
Adapted from merged `proofs/PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H1.lean`
and `proofs/PartitionParity.kolberg.lean` by @LordMike (Apache-2.0). -/

abbrev partNum (n : ℕ) : ℕ := Nat.partitionNumber n

def partPS : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun n => (partNum n : ZMod 2)

lemma partPS_mul_pentagonal : partPS * PowerSeries.pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : partPS = ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [partPS, partNum, Nat.Partition.restricted , Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i + 1) : (ZMod 2)⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

lemma char_two_expand (P : (ZMod 2)⟦X⟧) (i : ℕ) :
    P ^ (2 ^ i) = PowerSeries.expand (2 ^ i) (by positivity) P := by
  have f : iterateFrobenius (ZMod 2) 2 i = RingHom.id _ := by
    apply RingHom.ext; intro x
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have g := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide : 2 ≠ 0) P i
  rw [f, MvPowerSeries.map_id] at g
  exact g.symm

lemma map_pentagonalSeries_zmod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries (ZMod 2) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.pentagonalSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Int.coe_negOnePow]
  · simp

/- ### Section 3: Analytic q-expansion of infinite products & powers on ℍ -/

def prodDisk (a : ℕ) (q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1))

def prodH (a : ℕ) (τ : ℍ) : ℂ :=
  prodDisk a (Function.Periodic.qParam 1 (τ : ℂ))

def qPowH (s : ℕ) (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 (τ : ℂ) ^ s

lemma mapsTo_pow_ball (a : ℕ) (ha : 0 < a) :
    Set.MapsTo (fun q : ℂ => q ^ a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro q hq
  simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
  exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'

lemma prodDisk_diffOn (a : ℕ) (ha : 0 < a) :
    DifferentiableOn ℂ (prodDisk a) (Metric.ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow.comp (differentiableOn_id.pow a)
    (mapsTo_pow_ball a ha)

lemma prodDisk_zero (a : ℕ) (ha : 0 < a) : prodDisk a 0 = 1 := by
  simp [prodDisk, zero_pow ha.ne']

lemma prodDisk_ne_zero (a : ℕ) (ha : 0 < a) {q : ℂ} (hq : ‖q‖ < 1) : prodDisk a q ≠ 0 := by
  have hqa : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  refine tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(q ^ a) ^ (k + 1)) ?_ ?_
  · intro k h0
    have h1 : (q ^ a) ^ (k + 1) = 1 := by linear_combination -h0
    have hnorm := congrArg norm h1
    rw [norm_pow, norm_one] at hnorm
    exact (pow_lt_one₀ (norm_nonneg _) hqa (Nat.succ_ne_zero k)).ne hnorm
  · simpa [summable_nat_add_iff 1] using summable_geometric_of_lt_one (norm_nonneg _) hqa

lemma qParam_one_periodic : Function.Periodic (Function.Periodic.qParam 1) (1 : ℝ) := by
  intro z
  simp only [Function.Periodic.qParam , Complex.ofReal_one , div_one, mul_add, mul_one,
    Complex.exp_add ]
  have h1 : cexp (2 * ↑Real.pi * Complex.I) = 1 := by
    simpa only [Nat.cast_one , one_mul] using Complex.exp_nat_mul_two_pi_mul_I 1
  rw [h1, mul_one]

lemma periodic_of_qParam_fn (g : ℂ → ℂ) :
    Function.Periodic ((fun τ : ℍ => g (Function.Periodic.qParam 1 (τ : ℂ))) ∘
      UpperHalfPlane.ofComplex) (1 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply , ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.coe_mk]
    rw [qParam_one_periodic w]
  · have hw0 : w.im ≤ 0 := not_lt.mp hw
    have hw1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using hw0
    rw [Function.comp_apply , Function.comp_apply , ofComplex_apply_of_im_nonpos hw1,
      ofComplex_apply_of_im_nonpos hw0]

lemma cuspFunction_eqOn_of_disk (g : ℂ → ℂ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    let f : ℍ → ℂ := fun τ => g (Function.Periodic.qParam 1 (τ : ℂ))
    Set.EqOn (UpperHalfPlane.cuspFunction 1 f) g (Metric.ball 0 1) ∧
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 := by
  intro f
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := periodic_of_qParam_fn g
  have hmdiff : MDiff f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    have hq : Function.Periodic.qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 ⟨z, hz⟩
    exact ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hq)).comp z
      (by fun_prop)).differentiableWithinAt.congr
      (fun w hw => by simp [f, ofComplex_apply_of_im_pos hw])
      (by simp [f, ofComplex_apply_of_im_pos hz])
  have htend : Tendsto f atImInfty (𝓝 (g 0)) := by
    have hc0 : ContinuousAt g 0 :=
      hg_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    exact hc0.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  have hbdd : IsBoundedAtImInfty f := htend.isBigO_one ℝ
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hmdiff hbdd
  refine ⟨?_, hana⟩
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    rw [UpperHalfPlane.cuspFunction_apply_zero one_pos hana hper]
    exact htend.limUnder_eq
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa using hq) hq0
    simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
      ofComplex_apply_of_im_pos him, f, Function.Periodic.qParam_right_inv one_ne_zero hq0]

-- Adapted from merged proofs/CongruentNumber.Tunnell_even.R1.H1.R1.H1.lean (Apache-2.0)
lemma deriv_eval_poly (p : Polynomial ℂ) :
    deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
  funext fun z => (p.hasDerivAt z).deriv

lemma taylor_of_convergent_polynomials (P : ℕ → Polynomial ℂ) (g : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun D z => (P D).eval z) g atTop (Metric.ball 0 1))
    (m : ℕ) (c : ℂ) (hst : ∀ D ≥ m, (P D).coeff m = c) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0 = c := by
  have iter (j : ℕ) : TendstoLocallyUniformlyOn
      (fun D z => (Polynomial.derivative ^[j] (P D)).eval z) (iteratedDeriv j g)
      atTop (Metric.ball 0 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h' := ih.deriv (Eventually.of_forall fun D =>
        (Polynomial.derivative ^[j] (P D)).differentiableOn) Metric.isOpen_ball
      simpa only [iteratedDeriv_succ, Function.comp_def , deriv_eval_poly,
        Function.iterate_succ_apply' ] using h'
  have ht := (iter m).tendsto_at (Metric.mem_ball_self one_pos)
  have hconst : ∀ᶠ D in atTop, (Polynomial.derivative ^[m] (P D)).eval 0 = (m.factorial : ℂ) * c := by
    filter_upwards [eventually_ge_atTop m] with D hD
    rw [← Polynomial.coeff_zero_eq_eval_zero , Polynomial.coeff_iterate_derivative ]
    simp [hst D hD, mul_comm, Nat.descFactorial_self]
  have hev : iteratedDeriv m g 0 = (m.factorial : ℂ) * c :=
    tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq hconst)
  rw [hev, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

lemma prodH_qExpansion (a : ℕ) (ha : 0 < a) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (prodH a)) 0 ∧
      UpperHalfPlane.qExpansion 1 (prodH a) =
        PowerSeries.map (Int.castRingHom ℂ)
          (PowerSeries.expand a ha.ne' (PowerSeries.pentagonalSeries ℤ)) := by
  obtain ⟨heqOn, hana⟩ := cuspFunction_eqOn_of_disk (prodDisk a) (prodDisk_diffOn a ha)
  refine ⟨hana, ?_⟩
  ext m
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map]
  have hiter : iteratedDeriv m (UpperHalfPlane.cuspFunction 1 (prodH a)) 0 =
      iteratedDeriv m (prodDisk a) 0 := by
    unfold prodH
    exact (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) heqOn).iteratedDeriv_eq m
  rw [hiter]
  let P_int (D : ℕ) : Polynomial ℤ :=
    Polynomial.expand ℤ a (∏ k ∈ Finset.range D, (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)))
  have hunif : TendstoLocallyUniformlyOn
      (fun D q => ((P_int D).map (Int.castRingHom ℂ)).eval q)
      (prodDisk a) atTop (Metric.ball 0 1) := by
    have hbase := (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp
      (fun q : ℂ => q ^ a) (mapsTo_pow_ball a ha) (by fun_prop)).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
    refine hbase.congr fun D q _ => ?_
    simp only [P_int, Polynomial.map_expand , Polynomial.expand_eval , Polynomial.map_prod ,
      Polynomial.map_sub , Polynomial.map_one , Polynomial.map_pow , Polynomial.map_X ,
      Polynomial.eval_prod , Polynomial.eval_sub , Polynomial.eval_one , Polynomial.eval_pow ,
      Polynomial.eval_X ]
  refine taylor_of_convergent_polynomials (fun D => (P_int D).map (Int.castRingHom ℂ))
    (prodDisk a) hunif m _ fun D hD => ?_
  rw [Polynomial.coeff_map ]; congr 1
  dsimp only [P_int]
  rw [Polynomial.coeff_expand ha, PowerSeries.coeff_expand]
  split_ifs with hdvd
  · have hle : m / a ≤ D := (Nat.div_le_self m a).trans hD
    have hps := coeff_prod_range_eq_pentagonal (R := ℤ) (m / a) D hle
    have hcoe : ∀ K : ℕ, (∏ k ∈ Finset.range K, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) =
        ((∏ k ∈ Finset.range K, (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)) : Polynomial ℤ) : ℤ⟦X⟧) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.prod_range_succ , Finset.prod_range_succ , Polynomial.coe_mul , ih]; simp
    rw [hcoe D, Polynomial.coeff_coe ] at hps
    exact hps
  · rfl

lemma qPowH_qExpansion (s : ℕ) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (qPowH s)) 0 ∧
      UpperHalfPlane.qExpansion 1 (qPowH s) =
        PowerSeries.map (Int.castRingHom ℂ) ((X : ℤ⟦X⟧) ^ s) := by
  obtain ⟨heqOn, hana⟩ := cuspFunction_eqOn_of_disk (fun q : ℂ => q ^ s)
    (differentiableOn_id.pow s)
  refine ⟨hana, ?_⟩
  ext m
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_map]
  have hiter : iteratedDeriv m (UpperHalfPlane.cuspFunction 1 (qPowH s)) 0 =
      iteratedDeriv m (fun q : ℂ => q ^ s) 0 := by
    unfold qPowH
    exact (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) heqOn).iteratedDeriv_eq m
  rw [hiter]
  have hunif : TendstoLocallyUniformlyOn
      (fun (_ : ℕ) (q : ℂ) => ((Polynomial.X ^ s : Polynomial ℂ)).eval q)
      (fun q : ℂ => q ^ s) atTop (Metric.ball 0 1) := by
    simp only [Polynomial.eval_pow , Polynomial.eval_X ]
    intro u hu x _
    exact ⟨Set.univ, Filter.univ_mem , .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  refine taylor_of_convergent_polynomials (fun _ => Polynomial.X ^ s) (fun q => q ^ s)
    hunif m _ fun _ _ => ?_
  simp [Polynomial.coeff_X_pow , PowerSeries.coeff_X_pow]

lemma qExpansion_pow_nat (f : ℍ → ℂ) (hf : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (f ^ n)) 0 ∧
      UpperHalfPlane.qExpansion 1 (f ^ n) = (UpperHalfPlane.qExpansion 1 f) ^ n := by
  intro n
  induction n with
  | zero =>
    have h1 : (f ^ 0 : ℍ → ℂ) = qPowH 0 := by ext τ; simp [qPowH]
    rw [h1]
    obtain ⟨ha0, hq0⟩ := qPowH_qExpansion 0
    exact ⟨ha0, by simpa using hq0⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hmul_c : UpperHalfPlane.cuspFunction 1 (f ^ n * f) =
        UpperHalfPlane.cuspFunction 1 (f ^ n) * UpperHalfPlane.cuspFunction 1 f :=
      UpperHalfPlane.cuspFunction_mul ih.1.continuousAt hf.continuousAt
    refine ⟨hmul_c ▸ ih.1.mul hf, ?_⟩
    rw [UpperHalfPlane.qExpansion_mul ih.1 hf, ih.2]

/- ### Section 4: Extracting integer coefficients `b` and proving mod-2 convolution parity -/

lemma qParam_dilate_nat (a : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((a : ℂ) * z) = Function.Periodic.qParam 1 z ^ a := by
  simp only [Function.Periodic.qParam , Complex.ofReal_one , div_one, ← Complex.exp_nat_mul ]
  congr 1; ring

lemma qParam24_mul24 (a : ℕ) (z : ℂ) :
    Function.Periodic.qParam 24 ((24 * a : ℕ) * z) = Function.Periodic.qParam 1 z ^ a := by
  simp only [Function.Periodic.qParam , Complex.ofReal_one , div_one, ← Complex.exp_nat_mul ]
  congr 1; push_cast; ring

lemma eta_mul24_eq (a : ℕ) (z : ℂ) :
    ModularForm.eta (((24 * a : ℕ) : ℂ) * z) =
      Function.Periodic.qParam 1 z ^ a * prodDisk (24 * a) (Function.Periodic.qParam 1 z) := by
  unfold ModularForm.eta prodDisk
  rw [qParam24_mul24 a z]
  congr 1
  apply tprod_congr
  intro k
  rw [ModularForm.eta_q, qParam_dilate_nat (24 * a) z]

lemma discriminant_mul24_eq (t : ℕ) (z : ℍ) (hz24 : ℍ) (hh : (hz24 : ℂ) = ((24 * t : ℕ) : ℂ) * (z : ℂ)) :
    ModularForm.discriminant hz24 =
      Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t) *
        (prodH (24 * t) z) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod hz24]
  have hq1 : Function.Periodic.qParam 1 (hz24 : ℂ) = Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t) := by
    rw [hh, qParam_dilate_nat (24 * t) (z : ℂ)]
  have hprod : (∏' k : ℕ, (1 - ModularForm.eta_q k (hz24 : ℂ)) ^ 24) = (prodH (24 * t) z) ^ 24 := by
    have hq_lt : ‖Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t)‖ < 1 := by
      rw [← hq1]; simpa using UpperHalfPlane.norm_qParam_lt_one 1 hz24
    have hm := ModularForm.multipliable_one_sub_pow hq_lt
    have hterm : (∏' k : ℕ, (1 - ModularForm.eta_q k (hz24 : ℂ)) ^ 24) =
        ∏' k : ℕ, (1 - (Function.Periodic.qParam 1 (z : ℂ) ^ (24 * t)) ^ (k + 1)) ^ 24 := by
      apply tprod_congr
      intro k
      rw [ModularForm.eta_q, hh, qParam_dilate_nat (24 * t) (z : ℂ)]
    rw [hterm]
    unfold prodH prodDisk
    exact hm.tprod_pow 24
  rw [hq1, hprod]

open OddGrid
def aux (t d : ℕ) (ht : 0 < t) : R :=
  X ^ (24*t*d-1) * (PowerSeries.expand (24*t) (by positivity) (pentagonalSeries (ZMod 2))) ^ (24*d)

theorem qExpansion_and_parity (t : ℕ) (ht : 0 < t) :
    let u := t + 6
    let d := 2 ^ u
    ∀ (f : ℍ → ℂ) (z24t z24 z48 : ℍ → ℍ),
      (∀ τ : ℍ, (z24t τ : ℂ) = ((24 * t : ℕ) : ℂ) * (τ : ℂ)) →
      (∀ τ : ℍ, (z24 τ : ℂ) = ((24 : ℕ) : ℂ) * (τ : ℂ)) →
      (∀ τ : ℍ, (z48 τ : ℂ) = ((48 : ℕ) : ℂ) * (τ : ℂ)) →
      (∀ τ : ℍ, f τ = ModularForm.discriminant (z24t τ) ^ d *
        (ModularForm.eta (z24 τ : ℂ) / ModularForm.eta (z48 τ : ℂ))) →
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 →

      ∃ b : PowerSeries ℤ,
        UpperHalfPlane.qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) b ∧
        PowerSeries.map (Int.castRingHom (ZMod 2)) b = aux t d ht * OddGrid.P := by
  intro u d f z24t z24 z48 hz24t hz24 hz48 hf hanaF
  have hd_pos : 0 < d := by positivity
  have h24td_pos : 1 ≤ 24 * t * d := by nlinarith
  have hpt : prodH 48 * f =
      qPowH (24 * t * d - 1) * (prodH (24 * t)) ^ (24 * d) * prodH 24 := by
    ext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hf τ, discriminant_mul24_eq t τ (z24t τ) (hz24t τ), hz24 τ, hz48 τ]
    have he24 := eta_mul24_eq 1 (τ : ℂ)
    have he48 := eta_mul24_eq 2 (τ : ℂ)
    simp only [Nat.mul_one , show 24 * 2 = 48 by decide] at he24 he48
    rw [he24, he48]
    set q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
    have hq_ne : q ≠ 0 := Function.Periodic.qParam_ne_zero (τ : ℂ)
    have hq_lt : ‖q‖ < 1 := by simpa [q] using UpperHalfPlane.norm_qParam_lt_one 1 τ
    have hp48_ne : prodDisk 48 q ≠ 0 := prodDisk_ne_zero 48 (by decide) hq_lt
    have hqp : (q ^ (24 * t)) ^ d = q ^ (24 * t * d - 1) * q := by
      conv_lhs => rw [← pow_mul, ← Nat.sub_add_cancel h24td_pos, pow_succ]
    change prodDisk 48 q * ((q ^ (24 * t) * prodH (24 * t) τ ^ 24) ^ d *
        ((q ^ 1 * prodDisk 24 q) / (q ^ 2 * prodDisk 48 q))) =
      q ^ (24 * t * d - 1) * prodH (24 * t) τ ^ (24 * d) * prodDisk 24 q
    rw [mul_pow, hqp, ← pow_mul, pow_one, sq]
    generalize q ^ (24 * t * d - 1) = qP
    generalize prodH (24 * t) τ ^ (24 * d) = pT
    field_simp [hq_ne, hp48_ne]
  obtain ⟨hana48, hq48⟩ := prodH_qExpansion 48 (by decide)
  obtain ⟨hana24, hq24⟩ := prodH_qExpansion 24 (by decide)
  obtain ⟨hana24t, hq24t⟩ := prodH_qExpansion (24 * t) (by positivity)
  obtain ⟨hanaPow, hqPow⟩ := qPowH_qExpansion (24 * t * d - 1)
  obtain ⟨hana24t_pow, hq24t_pow⟩ := qExpansion_pow_nat (prodH (24 * t)) hana24t (24 * d)
  have hana_lhs12 : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (qPowH (24 * t * d - 1) * prodH (24 * t) ^ (24 * d))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hanaPow.continuousAt hana24t_pow.continuousAt]
    exact hanaPow.mul hana24t_pow
  let E_int : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  let P2 : ℤ⟦X⟧ := PowerSeries.expand 48 (by decide) E_int
  let P1 : ℤ⟦X⟧ := (X : ℤ⟦X⟧) ^ (24 * t * d - 1) *
    (PowerSeries.expand (24 * t) (by positivity) E_int) ^ (24 * d) *
    PowerSeries.expand 24 (by decide) E_int
  have hqEqC : PowerSeries.map (Int.castRingHom ℂ) P2 * UpperHalfPlane.qExpansion 1 f =
      PowerSeries.map (Int.castRingHom ℂ) P1 := by
    have hL := UpperHalfPlane.qExpansion_mul hana48 hanaF
    rw [hpt, UpperHalfPlane.qExpansion_mul hana_lhs12 hana24,
      UpperHalfPlane.qExpansion_mul hanaPow hana24t_pow,
      hqPow, hq24t_pow, hq24t, hq24, hq48] at hL
    dsimp only [P1, P2, E_int]
    have hpow_map :
        PowerSeries.map (Int.castRingHom ℂ)
          ((PowerSeries.expand (24 * t) (by positivity) (PowerSeries.pentagonalSeries ℤ)) ^ (24 * d)) =
        (PowerSeries.map (Int.castRingHom ℂ)
          (PowerSeries.expand (24 * t) (by positivity) (PowerSeries.pentagonalSeries ℤ))) ^ (24 * d) :=
      map_pow _ _ _
    rw [map_mul, map_mul, hpow_map]
    exact hL.symm
  have hP2_c0 : PowerSeries.constantCoeff P2 = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [P2, E_int]
    rw [PowerSeries.coeff_expand, if_pos (dvd_zero 48), Nat.zero_div]
    have h0 : (0 : ℕ) = pentagonal 0 := by simp [pentagonal]
    rw [h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  have hP2_unit : IsUnit P2 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hP2_c0]
    exact isUnit_one
  let B_ps : ℤ⟦X⟧ := ↑(hP2_unit.unit⁻¹) * P1
  have hP2_mul_B : P2 * B_ps = P1 := by
    dsimp only [B_ps]
    rw [← mul_assoc]
    have hinv : P2 * ↑(hP2_unit.unit⁻¹) = 1 := hP2_unit.mul_val_inv
    rw [hinv, one_mul]

  refine ⟨B_ps, ?_, ?_⟩
  · have hmap_unit : IsUnit (PowerSeries.map (Int.castRingHom ℂ) P2) := hP2_unit.map _
    have hmap_eq : PowerSeries.map (Int.castRingHom ℂ) P2 * UpperHalfPlane.qExpansion 1 f =
        PowerSeries.map (Int.castRingHom ℂ) P2 * PowerSeries.map (Int.castRingHom ℂ) B_ps := by
      rw [hqEqC, ← map_mul, hP2_mul_B]
    have hQ_eq : UpperHalfPlane.qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) B_ps :=
      hmap_unit.mul_left_cancel hmap_eq

    exact hQ_eq
  have hmod2_rel := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hP2_mul_B
  let B2 : (ZMod 2)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 2)) B_ps
  let E2 : (ZMod 2)⟦X⟧ := PowerSeries.pentagonalSeries (ZMod 2)
  have hP2_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) P2 =
      (PowerSeries.expand 24 (by decide) E2) ^ 2 := by
    dsimp only [P2, E_int]
    rw [PowerSeries.map_expand, map_pentagonalSeries_zmod2]
    have hsq : (PowerSeries.expand 24 (by decide) E2) ^ 2 =
        PowerSeries.expand 2 (by decide) (PowerSeries.expand 24 (by decide) E2) :=
      char_two_expand (PowerSeries.expand 24 (by decide) E2) 1
    rw [hsq]
    exact PowerSeries.expand_mul 2 (by decide) 24 (by decide) E2
  have hP1_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) P1 =
      (X : (ZMod 2)⟦X⟧) ^ (24 * t * d - 1) *
        (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) *
        PowerSeries.expand 24 (by decide) E2 := by
    dsimp only [P1, E_int]
    have hX_map : PowerSeries.map (Int.castRingHom (ZMod 2)) ((X : ℤ⟦X⟧) ^ (24 * t * d - 1)) =
        (X : (ZMod 2)⟦X⟧) ^ (24 * t * d - 1) := by
      rw [map_pow, PowerSeries.map_X]
    have hE_map : PowerSeries.map (Int.castRingHom (ZMod 2))
        ((PowerSeries.expand (24 * t) (by positivity) (PowerSeries.pentagonalSeries ℤ)) ^ (24 * d)) =
        (PowerSeries.expand (24 * t) (by positivity) E2) ^ (24 * d) := by
      rw [map_pow, PowerSeries.map_expand, map_pentagonalSeries_zmod2]
    rw [map_mul, map_mul, hX_map, hE_map, PowerSeries.map_expand, map_pentagonalSeries_zmod2]
  rw [map_mul, hP2_mod2, hP1_mod2] at hmod2_rel
  have hexp_inv : PowerSeries.expand 24 (by decide) partPS *
      PowerSeries.expand 24 (by decide) E2 = 1 := by
    rw [← map_mul, partPS_mul_pentagonal, map_one]

  have hP : OddGrid.P = PowerSeries.expand 24 (by decide) partPS := by
    ext m
    simp only [OddGrid.P,PowerSeries.coeff_mk,PowerSeries.coeff_expand,partPS,partNum]
  rw [hP]
  have h := congrArg (fun f => (PowerSeries.expand 24 (by decide) partPS)^2 * f) hmod2_rel
  rw [← mul_assoc,← mul_pow,hexp_inv,one_pow,one_mul] at h
  rw [h]
  unfold aux
  change _ = X ^ _ * (PowerSeries.expand (24*t) _ E2)^_ * _
  conv_rhs => rw [← one_mul (PowerSeries.expand 24 _ partPS), ← hexp_inv]
  ring

end AhlgrenEvenP3
namespace AhlgrenBridge

open Complex UpperHalfPlane MatrixGroups

lemma mul_64_succ_le_two_pow_add_six (t : ℕ) : 64 * (t + 1) ≤ 2 ^ (t + 6) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.add_right_comm t 1 6, pow_succ]
    omega

lemma mul_49_le_two_pow_add_six (t : ℕ) : 49 * t ≤ 2 ^ (t + 6) := by
  have h64 := mul_64_succ_le_two_pow_add_six t
  omega

end AhlgrenBridge

open AhlgrenEvenH2 AhlgrenEvenP3 OddGrid UpperHalfPlane MatrixGroups PowerSeries
open scoped MatrixGroups ModularForm Manifold Pointwise

lemma delta_lift (t : ℕ) (ht : 0 < t) :
    Lift (1152*t) 12 (X^(24*t) * (PowerSeries.expand (24*t) (by positivity)
      (pentagonalSeries (ZMod 2)))^24) := by
  let M := 24*t
  have hM : 0 < M := by positivity
  let D := dilR M hM
  have hle : G (1152*t) ≤ ConjAct.toConjAct D⁻¹ • 𝒮ℒ := by
    rintro _ ⟨γ,hγ,rfl⟩
    have hc : (M:ℤ) ∣ γ 1 0 := by
      change γ ∈ CongruenceSubgroup.Gamma1 (1152*t) at hγ
      rw [CongruenceSubgroup.Gamma1_mem] at hγ
      have h1152 : ((1152*t:ℕ):ℤ) ∣ γ 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ.2.2
      exact dvd_trans ⟨48, by unfold M; push_cast; ring⟩ h1152
    let δ := conjDilGamma0 M γ hc
    refine ⟨δ.mapGL ℝ,⟨δ,rfl⟩,?_⟩
    change D⁻¹ * δ.mapGL ℝ * (D⁻¹)⁻¹ = _
    rw [inv_inv,mul_assoc,← dilR_mul_mapGL M hM γ hc,inv_mul_cancel_left]
  let T := ModularForm.translate CuspForm.discriminant D
  let H : ModularForm (G (1152*t)) 12 :=
    { toFun := T
      slash_action_eq' := fun g hg => T.slash_action_eq' g (hle hg)
      holo' := T.holo'
      bdd_at_cusps' := fun h => T.bdd_at_cusps' (h.mono hle) }
  let F := (((M : ℝ)^11)⁻¹ : ℂ) • H
  have hF : (F : ℍ → ℂ) = deltaDil M hM := by
    rw [deltaDil_eq_smul_slash]
    ext z
    simp only [F,H,FunLike.coe_smul,Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_pow]
    rfl
  refine ⟨F,X^M * (PowerSeries.expand M hM.ne' (pentagonalSeries ℤ))^24,?_,?_⟩
  · have hfun : (F : ℍ → ℂ) = qPowH M * prodH M ^ 24 := by
      rw [hF]
      funext z
      exact discriminant_mul24_eq t z (D • z) (coe_dilR_smul M hM z)
    obtain ⟨h1,h2⟩ := qPowH_qExpansion M
    obtain ⟨h3,h4⟩ := prodH_qExpansion M hM
    obtain ⟨h5,h6⟩ := qExpansion_pow_nat _ h3 24
    rw [hfun,UpperHalfPlane.qExpansion_mul h1 h5,h2,h6,h4,map_mul,map_pow,map_pow,PowerSeries.map_X]
  · rw [map_mul,map_pow,map_pow,PowerSeries.map_X,PowerSeries.map_expand,map_pentagonalSeries_zmod2]

theorem eta_data : OddGrid.EtaData := by
  intro t ht
  let u : ℕ := t + 6
  let d : ℕ := 2 ^ u
  have hd_pos : 0 < d := by positivity
  have hd49 : 49 * t ≤ d := AhlgrenBridge.mul_49_le_two_pow_add_six t
  let L : ℕ := 1152 * t
  have hL_pos : 0 < L := by positivity
  let k : ℤ := ((12 * d : ℕ) : ℤ)
  let F := AhlgrenEvenH2.mkAhlgrenCuspForm t d ht hd49
  have h1_per : (1 : ℝ) ∈
      (↑(CongruenceSubgroup.Gamma1 L) :
        Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)).strictPeriods := by
    simp [L]
  have hanaF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 F) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero F one_pos h1_per
  let z24t : UpperHalfPlane → UpperHalfPlane :=
    fun τ => AhlgrenEvenH2.dilR (24 * t) (by positivity) • τ
  let z24 : UpperHalfPlane → UpperHalfPlane :=
    fun τ => AhlgrenEvenH2.dilR 24 (by decide) • τ
  let z48 : UpperHalfPlane → UpperHalfPlane :=
    fun τ => AhlgrenEvenH2.dilR 2 (by decide) • (AhlgrenEvenH2.dilR 24 (by decide) • τ)
  have hz24t : ∀ τ : UpperHalfPlane, (z24t τ : ℂ) = ((24 * t : ℕ) : ℂ) * (τ : ℂ) := fun τ =>
    AhlgrenEvenH2.coe_dilR_smul (24 * t) (by positivity) τ
  have hz24 : ∀ τ : UpperHalfPlane, (z24 τ : ℂ) = ((24 : ℕ) : ℂ) * (τ : ℂ) := fun τ =>
    AhlgrenEvenH2.coe_dilR_smul 24 (by decide) τ
  have hz48 : ∀ τ : UpperHalfPlane, (z48 τ : ℂ) = ((48 : ℕ) : ℂ) * (τ : ℂ) := by
    intro τ
    simp only [z48, AhlgrenEvenH2.coe_dilR_smul]
    ring
  have hf_eq : ∀ τ : UpperHalfPlane, (F : UpperHalfPlane → ℂ) τ =
      ModularForm.discriminant (z24t τ) ^ d *
        (ModularForm.eta (z24 τ : ℂ) / ModularForm.eta (z48 τ : ℂ)) := fun _ => rfl

  obtain ⟨b,hb,hb'⟩ := AhlgrenEvenP3.qExpansion_and_parity t ht (F : UpperHalfPlane → ℂ)
    z24t z24 z48 hz24t hz24 hz48 hf_eq hanaF
  let E := PowerSeries.expand (24*t) (by positivity) (pentagonalSeries (ZMod 2))
  let A := aux t d ht
  have hpos : 1 ≤ 24*t*d := by nlinarith
  have hA : X * A = (X^(24*t) * E^24)^d := by
    unfold A aux E
    rw [← mul_assoc, ← pow_succ',Nat.sub_add_cancel hpos,mul_pow,← pow_mul,← pow_mul]
  refine ⟨1152*t,12*d,24*t*d-1,hL_pos,A,?_,⟨CuspForm.toModularFormₗ F,b,hb,hb'⟩,?_,?_⟩
  · have hunit : IsUnit E := by
      apply IsUnit.map
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
      have h0 : (0:ℕ) = pentagonal 0 := by simp [pentagonal]
      rw [h0,coeff_pentagonalSeries_pentagonal]
      simp
    change (X ^ (24*t*d-1) * E ^ (24*d)).order = _
    rw [order_mul,order_X_pow,order_zero_of_unit (hunit.pow _), add_zero]
  · rw [hA, Nat.mul_comm 12 d]
    exact (delta_lift t ht).pow d
  · intro p i hi
    have he : X^p * A^p = PowerSeries.expand (24*t) (by positivity)
        (((X * (pentagonalSeries (ZMod 2))^24)^d) ^ p) := by
      rw [← mul_pow,hA,map_pow,map_pow,map_mul,PowerSeries.expand_X,map_pow]
    have hi' := congrArg (PowerSeries.coeff (i+p)) he
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand] at hi'
    exact by_contradiction fun hn => hi (hi'.trans (if_neg hn))
end

/- 提升模数时用平方修正剩余类。这样只需处理与 6 互素的模数。 -/
noncomputable section
namespace OddGrid

def AnyClass : Prop :=
  ∀ t : ℕ, 0 < t → t.Coprime 6 → ∀ r : ℕ,
    ∃ m : ℕ, m ≡ 24*r [MOD t] ∧ P.coeff m ≠ 0

def Many (r t : ℕ) : Prop :=
  ∃ b : ℕ, b.Coprime (24*t) ∧
    {m : ℕ | b^2*m+1 ≡ 24*r+b^2 [MOD 24*t] ∧ P.coeff m ≠ 0}.Infinite

lemma many_base (hc : AnyClass) (r t : ℕ) (ht : 0 < t) (ht6 : t.Coprime 6) :
    Many r t := by
  refine ⟨1,Nat.coprime_one_left _,Set.infinite_of_forall_exists_gt fun n => ?_⟩
  let a := r+t*(n+1)
  let M := 1+6*(24*a+1)
  have hM : M.Coprime 6 := (Nat.coprime_add_mul_left_left 1 6 _).mpr (Nat.coprime_one_left _)
  obtain ⟨m,hm,hp⟩ := hc (t*M) (by unfold M; positivity) (ht6.mul_left hM) a
  have h24 : 24 ∣ m := by
    by_contra h
    simp [P,h] at hp
  have h24t : t.Coprime 24 := (ht6.pow_right 3).of_dvd_right (by decide)
  have he : m ≡ 24*r [MOD t] := by
    refine (hm.of_dvd (dvd_mul_right _ _)).trans ((Nat.ModEq.mul_left 24 ?_))
    simp [a,Nat.ModEq]
  have he' : m ≡ 24*r [MOD 24*t] := (Nat.modEq_and_modEq_iff_modEq_mul h24t.symm).mp
    ⟨(Nat.modEq_zero_iff_dvd.mpr h24).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm,he⟩
  refine ⟨m,⟨by simpa using he'.add_right 1,hp⟩,?_⟩
  have hma : 24*a < t*M := by unfold M; nlinarith
  have hn : n < a := by unfold a; nlinarith
  have hh : m % (t*M) = 24*a := Eq.trans hm (Nat.mod_eq_of_lt hma)
  have := Nat.mod_le m (t*M)
  omega

lemma change_square {t b r m : ℕ} (ht : 0 < t) (hb : b.Coprime (24*t))
    (h : b^2*m+1 ≡ 24*r+b^2 [MOD 24*t]) :
    ∃ c : ZMod (144*t), c.val.Coprime (144*t) ∧
      c.val^2*m+1 ≡ 24*r+c.val^2 [MOD 144*t] := by
  have : NeZero (144*t) := ⟨by positivity⟩
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp h.symm
  let S := ZMod (144*t)
  have h0 : 144*(t : S) = 0 := by
    have e := ZMod.natCast_self (144*t)
    rw [Nat.cast_mul,Nat.cast_ofNat] at e
    exact e
  have he : (b:S)^2*m+1-(24*r+(b:S)^2) = 24*t*k := by
    have hkk := congrArg (Int.castRingHom (ZMod (144*t))) hk
    simp only [map_sub,map_mul,map_natCast,map_add,map_pow,map_one,map_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hkk
    exact hkk
  let u := 1+12*(t:S)*k
  have hu : IsUnit u := by
    refine IsUnit.of_mul_eq_one (1-12*(t:S)*(k:S)) ?_
    unfold u
    linear_combination -(t:S)*k^2*h0
  have hb' : b.Coprime (144*t) := by
    rw [show 144*t=6*(24*t) by ring]
    exact (hb.of_dvd_right (dvd_mul_of_dvd_left (by decide : 6 ∣ 24) _)).mul_right hb
  refine ⟨u*b,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact hu.mul ((ZMod.isUnit_iff_coprime _ _).mpr hb')
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold u
    linear_combination (1+12*(t:S)*k)^2*he +
      (4*k*r+3*t*k^2+24*t*k^2*r+24*t^2*k^3)*h0

lemma many_six {r t : ℕ} (ht : 0 < t) (h : Many r t) : Many r (6*t) := by
  obtain ⟨b,hb,hb'⟩ := h
  unfold Many
  rw [show 24*(6*t)=144*t by ring]
  have : NeZero (144*t) := ⟨by positivity⟩
  by_contra! h
  let B (c : ZMod (144*t)) := {m : ℕ | c.val.Coprime (144*t) ∧
    c.val^2*m+1 ≡ 24*r+c.val^2 [MOD 144*t] ∧ P.coeff m ≠ 0}
  have hf (c : ZMod (144*t)) : (B c).Finite := by
    by_cases hc : c.val.Coprime (144*t)
    · exact (h c.val hc).subset fun m hm => hm.2
    · simp [B,hc]
  apply hb'
  apply (Set.finite_iUnion hf).subset
  rintro m ⟨hm,hp⟩
  obtain ⟨c,hc,he⟩ := change_square ht hb hm
  exact Set.mem_iUnion.mpr ⟨c,hc,he,hp⟩

lemma seeds_of_any (hc : AnyClass) : Seeds := by
  intro r t ht
  change Many r t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht6 : t.Coprime 6
    · exact many_base hc r t ht ht6
    obtain ⟨p,hp,hpt,hp6⟩ := not_forall.mp (mt Nat.coprime_of_dvd ht6) |>.imp
      (fun p h => by push Not at h; exact h)
    obtain ⟨m,rfl⟩ := hpt
    have hm : 0 < m := Nat.pos_of_mul_pos_left ht
    obtain ⟨b,hb,hs⟩ := many_six hm (ih m (by nlinarith [hp.two_le]) hm)
    have hd : 24*(p*m) ∣ 24*(6*m) := Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right hp6 _)
    exact ⟨b,hb.of_dvd_right hd,hs.mono fun i hi => ⟨hi.1.of_dvd hd,hi.2⟩⟩
end OddGrid
end

noncomputable section
/- Hecke 算子与陪集代表的置换证明引自与上文相同版本的
proofs/PartitionParity.ahlgren.even.lean。 -/
open MatrixGroups
namespace PartitionParityOnePrime

open scoped Matrix

/-- If `B` has zero determinant modulo `p` and its kernel modulo `p` is contained in
the kernel of `A` modulo `p`, then every entry of `A * B.adjugate` is divisible by `p`. -/
theorem dvd_mul_adjugate_of_kernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (p : ℕ) (hdet : (B.det : ZMod p) = 0)
    (hker : ∀ v : ι → ZMod p,
      (Int.castRingHom (ZMod p)).mapMatrix B *ᵥ v = 0 →
      (Int.castRingHom (ZMod p)).mapMatrix A *ᵥ v = 0) (i j : ι) :
    (p : ℤ) ∣ (A * B.adjugate) i j := by
  let reduce := Int.castRingHom (ZMod p)
  have hdet' : (reduce.mapMatrix B).det = 0 := (reduce.map_det B).symm.trans hdet
  have hmul : reduce.mapMatrix B * (reduce.mapMatrix B).adjugate = 0 := by
    rw [Matrix.mul_adjugate , hdet', zero_smul]
  let column : ι → ZMod p := fun k => (reduce.mapMatrix B).adjugate k j
  have hcolumn : reduce.mapMatrix B *ᵥ column = 0 := by
    funext k
    exact congrArg (fun M : Matrix ι ι (ZMod p) => M k j) hmul
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change (reduce.mapMatrix (A * B.adjugate)) i j = 0
  rw [map_mul, reduce.map_adjugate]
  exact congrFun (hker column hcolumn) i

end PartitionParityOnePrime

namespace PartitionParityOnePrime

/-- The normalized rows `(0, 1)` and `(1, j)`. -/
def heckeRowForm (K : Type*) [Field K] : Option K → (Fin 2 → K) →ₗ[K] K
  | none => LinearMap.proj 1
  | some j => LinearMap.proj 0 + j • LinearMap.proj 1

theorem heckeRowForm_ne_zero (K : Type*) [Field K] (j : Option K) :
    heckeRowForm K j ≠ 0 := by
  intro h
  cases j with
  | none => simpa [heckeRowForm] using DFunLike.congr_fun h (![0, 1] : Fin 2 → K)
  | some j => simpa [heckeRowForm] using DFunLike.congr_fun h (![1, 0] : Fin 2 → K)

/-- Distinct normalized rows have distinct kernels. -/
theorem heckeRowKernels_injective (K : Type*) [Field K] :
    Function.Injective (fun j => (heckeRowForm K j).ker) := by
  intro i j h
  change (heckeRowForm K i).ker = (heckeRowForm K j).ker at h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      have hz : (![1, 0] : Fin 2 → K) ∈ (heckeRowForm K none).ker := by
        simp [heckeRowForm]
      rw [h] at hz
      simp [heckeRowForm] at hz
  | some a =>
    cases j with
    | none =>
      have hz : (![1, 0] : Fin 2 → K) ∈ (heckeRowForm K none).ker := by
        simp [heckeRowForm]
      rw [← h] at hz
      simp [heckeRowForm] at hz
    | some b =>
      have hz : (![-a, 1] : Fin 2 → K) ∈ (heckeRowForm K (some a)).ker := by
        simp [heckeRowForm]
      rw [h] at hz
      have hab : b - a = 0 := by simpa [heckeRowForm, sub_eq_add_neg, add_comm] using hz
      exact congrArg some (sub_eq_zero.mp hab).symm

/-- Every nonzero row on a two-dimensional coordinate space has one of the normalized kernels. -/
theorem exists_heckeRowKernel {K : Type*} [Field K] (f : (Fin 2 → K) →ₗ[K] K)
    (hf : f ≠ 0) : ∃ j : Option K, (heckeRowForm K j).ker = f.ker := by
  let a := f (![1, 0] : Fin 2 → K)
  let b := f (![0, 1] : Fin 2 → K)
  have happly (v : Fin 2 → K) : f v = a * v 0 + b * v 1 := by
    have hv : v = v 0 • (![1, 0] : Fin 2 → K) + v 1 • (![0, 1] : Fin 2 → K) := by
      funext i
      fin_cases i <;> simp [Pi.add_apply, smul_eq_mul]
    calc
      f v = f (v 0 • (![1, 0] : Fin 2 → K) + v 1 • (![0, 1] : Fin 2 → K)) := congrArg f hv
      _ = a * v 0 + b * v 1 := by
        rw [map_add, map_smul, map_smul]
        simp only [a, b, smul_eq_mul, mul_comm]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      apply hf
      apply LinearMap.ext
      intro v
      simp [happly, ha, hb]
    have hform : f = b • heckeRowForm K none := by
      apply LinearMap.ext
      intro v
      simp [happly, ha, heckeRowForm, smul_eq_mul]
    exact ⟨none, by rw [hform, LinearMap.ker_smul _ _ hb]⟩
  · have hform : f = a • heckeRowForm K (some (a⁻¹ * b)) := by
      apply LinearMap.ext
      intro v
      change f v = a * (v 0 + (a⁻¹ * b) * v 1)
      rw [happly, mul_add, ← mul_assoc a (a⁻¹ * b) (v 1),
        ← mul_assoc a a⁻¹ b, mul_inv_cancel₀ ha, one_mul]
    exact ⟨some (a⁻¹ * b), by rw [hform, LinearMap.ker_smul _ _ ha]⟩

theorem existsUnique_heckeRowKernel {K : Type*} [Field K] (f : (Fin 2 → K) →ₗ[K] K)
    (hf : f ≠ 0) : ∃! j : Option K, (heckeRowForm K j).ker = f.ker := by
  obtain ⟨j, hj⟩ := exists_heckeRowKernel f hf
  exact ⟨j, hj, fun k hk => heckeRowKernels_injective K (hk.trans hj.symm)⟩

/-- Pullback along an invertible linear map permutes the normalized row kernels. -/
theorem exists_heckeRowKernelPerm {K : Type*} [Field K] [Finite K]
    (e : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K)) :
    ∃ σ : Equiv.Perm (Option K), ∀ j,
      (heckeRowForm K (σ j)).ker = ((heckeRowForm K j).ker).comap e.toLinearMap := by
  classical
  have hnonzero (j : Option K) : (heckeRowForm K j).comp e.toLinearMap ≠ 0 := by
    intro h
    apply heckeRowForm_ne_zero K j
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    exact DFunLike.congr_fun h x
  choose σ hσ using fun j => exists_heckeRowKernel _ (hnonzero j)
  simp only [LinearMap.ker_comp] at hσ
  have hinj : Function.Injective σ := by
    intro i j hij
    apply heckeRowKernels_injective K
    apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
    rw [← hσ i, ← hσ j, hij]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open scoped Matrix MatrixGroups

theorem exists_gamma1_mul_eq_of_kernel_le
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (p L : ℕ) (hp : 0 < p)
    (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (hA00 : (A 0 0 : ZMod L) = 1) (hA11 : (A 1 1 : ZMod L) = 1)
    (hA10 : (A 1 0 : ZMod L) = 0)
    (hB00 : (B 0 0 : ZMod L) = 1) (hB11 : (B 1 1 : ZMod L) = 1)
    (hB10 : (B 1 0 : ZMod L) = 0)
    (hker : ∀ v : Fin 2 → ZMod p,
      (Int.castRingHom (ZMod p)).mapMatrix B *ᵥ v = 0 →
      (Int.castRingHom (ZMod p)).mapMatrix A *ᵥ v = 0) :
    ∃ D : SL(2, ℤ), D ∈ CongruenceSubgroup.Gamma1 L ∧ D.val * B = A := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hBmod : (B.det : ZMod p) = 0 := by
    rw [hB, Int.cast_natCast , ZMod.natCast_self ]
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (A * B.adjugate) i j / (p : ℤ)
  have hD : (p : ℤ) • D = A * B.adjugate := by
    ext i j
    change (p : ℤ) * ((A * B.adjugate) i j / (p : ℤ)) = (A * B.adjugate) i j
    exact Int.mul_ediv_cancel' (dvd_mul_adjugate_of_kernel_le A B p hBmod hker i j)
  have hsmul : (p : ℤ) • (D * B) = (p : ℤ) • A := by
    rw [← Matrix.smul_mul , hD, Matrix.mul_assoc , Matrix.adjugate_mul , hB,
      Matrix.mul_smul , mul_one]
  have hmul : D * B = A := by
    ext i j
    apply mul_left_cancel₀ hp0
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) hsmul
  have hdetD : D.det = 1 := by
    apply mul_right_cancel₀ hp0
    calc
      D.det * (p : ℤ) = D.det * B.det := by rw [hB]
      _ = (D * B).det := (Matrix.det_mul D B).symm
      _ = (1 : ℤ) * p := by rw [hmul, hA, one_mul]
  have hentry (i j : Fin 2) :
      (D i 0 : ZMod L) * (B 0 j : ZMod L) + (D i 1 : ZMod L) * (B 1 j : ZMod L) =
        (A i j : ZMod L) := by
    simpa only [Matrix.mul_apply , Fin.sum_univ_two, Int.cast_add , Int.cast_mul ] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => (M i j : ZMod L)) hmul
  have hD00 : (D 0 0 : ZMod L) = 1 := by
    simpa [hA00, hB00, hB10] using hentry 0 0
  have hD10 : (D 1 0 : ZMod L) = 0 := by
    simpa [hA10, hB00, hB10] using hentry 1 0
  have hD11 : (D 1 1 : ZMod L) = 1 := by
    simpa [hA11, hB11, hD10] using hentry 1 1
  let S : SL(2, ℤ) := ⟨D, hdetD⟩
  exact ⟨S, (CongruenceSubgroup.Gamma1_mem L S).mpr ⟨hD00, hD11, hD10⟩, hmul⟩

end PartitionParityOnePrime

namespace PartitionParityOnePrime

/-- The geometric sum over a primitive root retains exactly the multiples of its order. -/
theorem sum_pow_primitive_root {ζ : ℂ} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    (∑ j ∈ Finset.range p, (ζ ^ m) ^ j) = if p ∣ m then (p : ℂ) else 0 := by
  by_cases hm : p ∣ m
  · rw [if_pos hm, (hζ.pow_eq_one_iff_dvd m).mpr hm]
    simp
  · have hne : ζ ^ m ≠ 1 := fun heq => hm ((hζ.pow_eq_one_iff_dvd m).mp heq)
    rw [if_neg hm, geom_sum_eq hne, ← pow_mul, mul_comm m p, pow_mul, hζ.pow_eq_one]
    simp

theorem sum_exp_hecke_root (p m : ℕ) (hp : 0 < p) :
    (∑ j ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m * j) / p)) =
      if p ∣ m then (p : ℂ) else 0 := by
  rw [← sum_pow_primitive_root (Complex.isPrimitiveRoot_exp p hp.ne') m]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← Complex.exp_nat_mul , Nat.cast_mul ]
  congr 1
  ring

/-- Averaging a convergent power series at the rotations of `q` retains only the
coefficients with indices divisible by `p`. -/
theorem hasSum_root_average (p : ℕ) (hp : 0 < p) {ζ q : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {b v : ℕ → ℂ}
    (h : ∀ j ∈ Finset.range p, HasSum (fun m => b m * (q * ζ ^ j) ^ m) (v j)) :
    HasSum (fun n => b (p * n) * (q ^ p) ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, v j) := by
  have hs := (hasSum_sum h).mul_left (p : ℂ)⁻¹
  let g : ℕ → ℂ := fun m => b m * q ^ m
  have hfilter : HasSum ({m : ℕ | p ∣ m}.indicator g)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, v j) := by
    refine hs.congr_fun fun m => ?_
    symm
    calc
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, b m * (q * ζ ^ j) ^ m =
          (p : ℂ)⁻¹ * (b m * q ^ m * ∑ j ∈ Finset.range p, (ζ ^ m) ^ j) := by
        rw [Finset.mul_sum (Finset.range p) (fun j => (ζ ^ m) ^ j) (b m * q ^ m)]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow, mul_assoc, ← pow_mul, mul_comm j m, pow_mul]
      _ = {m : ℕ | p ∣ m}.indicator g m := by
        rw [sum_pow_primitive_root hζ m]
        by_cases hm : p ∣ m
        · rw [if_pos hm, Set.indicator_of_mem (s := {m : ℕ | p ∣ m}) hm]
          rw [mul_comm (b m * q ^ m), ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),
            one_mul]
        · simp [hm, Set.indicator]
  have hinj : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ heq => Nat.eq_of_mul_eq_mul_left hp heq
  have hset : Set.range (fun n : ℕ => p * n) = {m : ℕ | p ∣ m} := by
    ext m
    exact exists_congr fun n => eq_comm
  rw [← hset] at hfilter
  have hsub := hasSum_subtype_iff_indicator.mpr hfilter
  simpa [Function.comp_def , g, pow_mul] using hinj.hasSum_range_iff.mp hsub

/-- The Fourier expansion of the normalized average of the `p` translates
`(z + j) / p`, the first summand of the prime Hecke action. -/
theorem hasSum_hecke_average (p : ℕ) (hp : 0 < p) (z : ℂ) {b v : ℕ → ℂ}
    (h : ∀ j ∈ Finset.range p,
      HasSum (fun m => b m * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((z + j) / p)) ^ m)
        (v j)) :
    HasSum (fun n => b (p * n) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, v j) := by
  let q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / p)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
  have hshift (j : ℕ) :
      q * ζ ^ j = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((z + j) / p)) := by
    dsimp only [q, ζ]
    rw [← Complex.exp_nat_mul , ← Complex.exp_add ]
    congr 1
    ring
  have hpower : q ^ p = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul ]
    congr 1
    field_simp [show (p : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne']
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne'
  have hsum := hasSum_root_average p hp (q := q) hζ fun j hj => by rw [hshift]; exact h j hj
  simpa only [hpower] using hsum

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open UpperHalfPlane
open scoped Matrix MatrixGroups ModularForm

/-- The determinant-`p` matrix sending `z` to `(z + j) / p`. -/
noncomputable def heckeAverageMatrix (p : ℕ) (hp : 0 < p) (j : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, j; 0, p] (by
    simpa [Matrix.det_fin_two_of ] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℚ) ≠ 0))

/-- The determinant-`p` matrix sending `z` to `p * z`. -/
noncomputable def heckeDilationMatrix (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![p, 0; 0, 1] (by
    simpa [Matrix.det_fin_two_of ] using (Nat.cast_ne_zero.mpr hp.ne' : (p : ℚ) ≠ 0))

/-- The `p + 1` representatives in the prime Hecke sum. -/
noncomputable def heckeMatrix (p : ℕ) (hp : 0 < p) : Option (Fin p) → GL (Fin 2) ℚ
  | none => heckeDilationMatrix p hp
  | some j => heckeAverageMatrix p hp j.val

@[simp] theorem heckeAverageMatrix_val (p : ℕ) (hp : 0 < p) (j : ℕ) :
    (heckeAverageMatrix p hp j : Matrix (Fin 2) (Fin 2) ℚ) = !![1, (j : ℚ); 0, (p : ℚ)] := rfl

@[simp] theorem heckeDilationMatrix_val (p : ℕ) (hp : 0 < p) :
    (heckeDilationMatrix p hp : Matrix (Fin 2) (Fin 2) ℚ) = !![(p : ℚ), 0; 0, 1] := rfl

@[simp] theorem heckeAverageMatrix_map_val (p : ℕ) (hp : 0 < p) (j : ℕ) :
    ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, (j : ℝ); 0, (p : ℝ)] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp

@[simp] theorem heckeDilationMatrix_map_val (p : ℕ) (hp : 0 < p) :
    ((heckeDilationMatrix p hp).map (Rat.castHom ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(p : ℝ), 0; 0, 1] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp

@[simp] theorem heckeAverageMatrix_map_det (p : ℕ) (hp : 0 < p) (j : ℕ) :
    ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply , heckeAverageMatrix_map_val]
  simp [Matrix.det_fin_two_of ]

@[simp] theorem heckeDilationMatrix_map_det (p : ℕ) (hp : 0 < p) :
    ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply , heckeDilationMatrix_map_val]
  simp [Matrix.det_fin_two_of ]

theorem heckeAverageMatrix_smul_coe (p : ℕ) (hp : 0 < p) (j : ℕ) (z : ℍ) :
    (((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z : ℍ) : ℂ) = (z + j) / p := by
  have hdet : 0 < ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)).det.val := by
    rw [heckeAverageMatrix_map_det]
    exact Nat.cast_pos.mpr hp
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

theorem heckeDilationMatrix_smul_coe (p : ℕ) (hp : 0 < p) (z : ℍ) :
    (((heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z : ℍ) : ℂ) = p * z := by
  have hdet : 0 < ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)).det.val := by
    rw [heckeDilationMatrix_map_det]
    exact Nat.cast_pos.mpr hp
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

theorem slash_heckeAverageMatrix (p : ℕ) (hp : 0 < p) (j : ℕ) (k : ℤ)
    (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] (heckeAverageMatrix p hp j).map (Rat.castHom ℝ)) z =
      (p : ℂ)⁻¹ * f ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z) := by
  have hpr : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpow : (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (-k) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hpc, show k - 1 + -k = -1 by omega, _root_.zpow_neg_one]
  have hdet : 0 < ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)).det.val := by
    rw [heckeAverageMatrix_map_det]
    exact hpr
  have hdenom : UpperHalfPlane.denom ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ)) z =
      (p : ℂ) := by simp [UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    heckeAverageMatrix_map_det, abs_of_pos hpr, hdenom]
  simp only [Complex.ofReal_natCast , mul_assoc, hpow]
  exact mul_comm _ _

theorem slash_heckeDilationMatrix (p : ℕ) (hp : 0 < p) (k : ℤ)
    (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] (heckeDilationMatrix p hp).map (Rat.castHom ℝ)) z =
      (p : ℂ) ^ (k - 1) * f ((heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z) := by
  have hpr : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdet : 0 < ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)).det.val := by
    rw [heckeDilationMatrix_map_det]
    exact hpr
  have hdenom : UpperHalfPlane.denom ((heckeDilationMatrix p hp).map (Rat.castHom ℝ)) z = 1 := by
    simp [UpperHalfPlane.denom]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    heckeDilationMatrix_map_det, abs_of_pos hpr, hdenom]
  simp only [Complex.ofReal_natCast , _root_.one_zpow, mul_one]
  exact mul_comm _ _

/-- The slash sum separates into the normalized average and the dilation term. -/
theorem sum_slash_heckeMatrix (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (∑ i : Option (Fin p), (f ∣[k] (heckeMatrix p hp i).map (Rat.castHom ℝ)) z) =
      (p : ℂ)⁻¹ * (∑ j ∈ Finset.range p, f ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z)) +
        (p : ℂ) ^ (k - 1) * f ((heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z) := by
  rw [Fintype.sum_option, add_comm]
  simp only [heckeMatrix, slash_heckeAverageMatrix, slash_heckeDilationMatrix, ← Finset.mul_sum ]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => f ((heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z)) p]

/-- Reindexing the expansion evaluated at `q ^ p` gives the dilation coefficients. -/
theorem hasSum_hecke_dilation (p : ℕ) (hp : 0 < p) {b : ℕ → ℂ} {q v : ℂ}
    (h : HasSum (fun n => b n * (q ^ p) ^ n) v) :
    HasSum (fun m => (if p ∣ m then b (m / p) else 0) * q ^ m) v := by
  have hinj : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ heq => Nat.eq_of_mul_eq_mul_left hp heq
  have hext : HasSum (Function.extend (fun n : ℕ => p * n) (fun n => b n * q ^ (p * n)) 0) v :=
    (hasSum_extend_zero hinj).mpr (by simpa only [pow_mul] using h)
  refine hext.congr_fun fun m => ?_
  by_cases hm : p ∣ m
  · obtain ⟨n, rfl⟩ := hm
    rw [if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp]
    exact (hinj.extend_apply (fun i => b i * q ^ (p * i)) (0 : ℕ → ℂ) n).symm
  · simp only [if_neg hm, zero_mul]
    exact (Function.extend_apply' (f := fun i : ℕ => p * i) (fun i => b i * q ^ (p * i))
      (0 : ℕ → ℂ) m fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩).symm

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

private def intHeckeMatrix (p : ℕ) : Option (Fin p) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![p, 0; 0, 1]
  | some j => !![1, j.val; 0, p]

private theorem det_intHeckeMatrix (p : ℕ) (j : Option (Fin p)) :
    (intHeckeMatrix p j).det = (p : ℤ) := by
  cases j <;> simp [intHeckeMatrix, Matrix.det_fin_two_of ]

private theorem finEquiv_zmod_eq_natCast (p : ℕ) [NeZero p] (j : Fin p) :
    ZMod.finEquiv p j = (j.val : ZMod p) := by
  apply ZMod.val_injective p
  rw [ZMod.val_natCast , Nat.mod_eq_of_lt j.isLt]
  cases p with
  | zero => exact Fin.elim0 j
  | succ n => rfl

private theorem mem_heckeRowKernel_iff (p : ℕ) [Fact p.Prime] (j : Option (Fin p))
    (v : Fin 2 → ZMod p) :
    v ∈ (heckeRowForm (ZMod p) ((Equiv.optionCongr (ZMod.finEquiv p).toEquiv) j)).ker ↔
      (Int.castRingHom (ZMod p)).mapMatrix (intHeckeMatrix p j) *ᵥ v = 0 := by
  rw [LinearMap.mem_ker]
  cases j with
  | none =>
    constructor
    · intro hv
      funext i
      fin_cases i <;> simp [intHeckeMatrix, Matrix.mulVec , dotProduct, Fin.sum_univ_two,
        heckeRowForm] at hv ⊢
      exact hv
    · intro hv
      simpa [intHeckeMatrix, Matrix.mulVec , dotProduct, Fin.sum_univ_two, heckeRowForm]
        using congr_fun hv 1
  | some j =>
    constructor
    · intro hv
      funext i
      fin_cases i <;> simp [intHeckeMatrix, Matrix.mulVec , dotProduct, Fin.sum_univ_two,
        heckeRowForm, finEquiv_zmod_eq_natCast] at hv ⊢
      exact hv
    · intro hv
      simpa [intHeckeMatrix, Matrix.mulVec , dotProduct, Fin.sum_univ_two, heckeRowForm,
        finEquiv_zmod_eq_natCast] using congr_fun hv 0

private theorem map_intHeckeMatrix (p : ℕ) (hp : 0 < p) (j : Option (Fin p)) :
    ((heckeMatrix p hp j).map (Rat.castHom ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (intHeckeMatrix p j) := by
  cases j <;> ext i l <;> fin_cases i <;> fin_cases l <;> simp [heckeMatrix, intHeckeMatrix]

/-- Split-prime representatives are permuted by right multiplication, up to left Γ₁ factors. -/
theorem exists_heckeMatrix_perm_gamma1 (p L : ℕ) (hp : p.Prime) (hmod : p ≡ 1 [MOD L])
    (g : GL (Fin 2) ℝ) (hg : g ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ))) :
    ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i, ∃ d ∈ (↑(Gamma1 L) : Subgroup (GL (Fin 2) ℝ)),
      (heckeMatrix p hp.pos i).map (Rat.castHom ℝ) * g =
        d * (heckeMatrix p hp.pos (σ i)).map (Rat.castHom ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨γ, hγ, rfl⟩ := hg
  obtain ⟨hγ00, hγ11, hγ10⟩ := (Gamma1_mem L γ).mp hγ
  have hp1 : (p : ZMod L) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 L).mpr hmod
  let e := (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).toLin'
  obtain ⟨σ, hσ⟩ := exists_heckeRowKernelPerm e
  let idx := Equiv.optionCongr (ZMod.finEquiv p).toEquiv
  let σ' := idx.trans (σ.trans idx.symm)
  refine ⟨σ', ?_⟩
  intro i
  let A := intHeckeMatrix p i * γ.val
  let B := intHeckeMatrix p (σ' i)
  have hA : A.det = (p : ℤ) := by
    simp [A, Matrix.det_mul , det_intHeckeMatrix, γ.property]
  have hB : B.det = (p : ℤ) := det_intHeckeMatrix _ _
  have hentries (j : Option (Fin p)) : (intHeckeMatrix p j 0 0 : ZMod L) = 1 ∧
      (intHeckeMatrix p j 1 1 : ZMod L) = 1 ∧ (intHeckeMatrix p j 1 0 : ZMod L) = 0 := by
    cases j <;> simp [intHeckeMatrix, hp1]
  obtain ⟨hi00, hi11, hi10⟩ := hentries i
  obtain ⟨hB00, hB11, hB10⟩ := hentries (σ' i)
  have hA00 : (A 0 0 : ZMod L) = 1 := by
    simp only [A, Matrix.mul_apply , Fin.sum_univ_two, Int.cast_add , Int.cast_mul , hi00, hγ00,
      hγ10, mul_zero, mul_one, add_zero]
  have hA11 : (A 1 1 : ZMod L) = 1 := by
    simp only [A, Matrix.mul_apply , Fin.sum_univ_two, Int.cast_add , Int.cast_mul , hi10, hi11, hγ11,
      zero_mul, mul_one, zero_add]
  have hA10 : (A 1 0 : ZMod L) = 0 := by
    simp only [A, Matrix.mul_apply , Fin.sum_univ_two, Int.cast_add , Int.cast_mul , hi10, hγ10,
      zero_mul, mul_zero, add_zero]
  have hker (v : Fin 2 → ZMod p)
      (hv : (Int.castRingHom (ZMod p)).mapMatrix B *ᵥ v = 0) :
      (Int.castRingHom (ZMod p)).mapMatrix A *ᵥ v = 0 := by
    have hmem := (mem_heckeRowKernel_iff p (σ' i) v).2 hv
    have heq : idx (σ' i) = σ (idx i) := by simp [σ']
    change v ∈ (heckeRowForm (ZMod p) (idx (σ' i))).ker at hmem
    rw [heq, hσ] at hmem
    have hright := (mem_heckeRowKernel_iff p i (e v)).1 hmem
    change (Int.castRingHom (ZMod p)).mapMatrix (intHeckeMatrix p i) *ᵥ
      ((Int.castRingHom (ZMod p)).mapMatrix γ.val *ᵥ v) = 0 at hright
    rw [Matrix.mulVec_mulVec , ← map_mul] at hright
    exact hright
  obtain ⟨d, hd, hmul⟩ :=
    exists_gamma1_mul_eq_of_kernel_le A B p L hp.pos hA hB hA00 hA11 hA10 hB00 hB11 hB10 hker
  refine ⟨d.mapGL ℝ, ⟨d, hd, rfl⟩, Units.ext ?_⟩
  have hreal := congrArg ((Int.castRingHom ℝ).mapMatrix) hmul.symm
  simp only [Units.val_mul, map_intHeckeMatrix, mapGL_coe_matrix, map_apply_coe]
  change (Int.castRingHom ℝ).mapMatrix (intHeckeMatrix p i) *
    (Int.castRingHom ℝ).mapMatrix γ.val =
      (Int.castRingHom ℝ).mapMatrix d.val * (Int.castRingHom ℝ).mapMatrix B
  simpa only [A, map_mul] using hreal

end PartitionParityOnePrime

open Filter UpperHalfPlane
open scoped Manifold ModularForm Pointwise

namespace PartitionParityOnePrime

/-- A permuted sum of rational translates of a cusp form is again a cusp form. -/
noncomputable def cuspTranslateSum {ι : Type} [Fintype ι]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (s : ι → GL (Fin 2) ℚ)
    (hperm : ∀ g ∈ Γ, ∃ σ : Equiv.Perm ι, ∀ i, ∃ d ∈ Γ,
      (s i).map (Rat.castHom ℝ) * g = d * (s (σ i)).map (Rat.castHom ℝ)) :
    CuspForm Γ k where
  toFun := ∑ i, (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ)
  slash_action_eq' g hg := by
    obtain ⟨σ, hσ⟩ := hperm g hg
    rw [SlashAction.sum_slash]
    calc
      _ = ∑ i, (f : ℍ → ℂ) ∣[k] (s (σ i)).map (Rat.castHom ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨d, hd, heq⟩ := hσ i
        rw [← SlashAction.slash_mul, heq, SlashAction.slash_mul,
          SlashInvariantFormClass.slash_action_eq f d hd]
      _ = _ := Equiv.sum_comp σ (fun i => (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ))
  holo' := by
    change MDiff (∑ i, (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ))
    refine MDifferentiable.sum (f := fun i => (f : ℍ → ℂ) ∣[k] (s i).map (Rat.castHom ℝ)) ?_
    intro i _
    exact (CuspFormClass.holo f).slash k ((s i).map (Rat.castHom ℝ))
  zero_at_cusps' hc g hg := by
    rw [SlashAction.sum_slash, IsZeroAtImInfty, Filter.ZeroAtFilter , Finset.sum_fn ]
    rw [show (0 : ℂ) = ∑ _ : ι, 0 by simp]
    refine tendsto_finsetSum _ (fun i _ => ?_)
    have harith : (ConjAct.toConjAct ((s i).map (Rat.castHom ℝ))⁻¹ • Γ).IsArithmetic := by
      simpa using Subgroup.IsArithmetic.conj Γ (s i)⁻¹
    have hc' : IsCusp _ (ConjAct.toConjAct ((s i).map (Rat.castHom ℝ))⁻¹ • Γ) :=
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).2
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).1 hc))
    exact (CuspForm.translate f ((s i).map (Rat.castHom ℝ))).zero_at_cusps' hc' g hg

end PartitionParityOnePrime

namespace PartitionParityOnePrime

open Function UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- The prime Hecke slash sum has the usual coefficient formula when the
representatives are permuted modulo left translation by the group. -/
theorem hecke_coefficients_of_permutation {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} (f : CuspForm Γ k) (hOne : (1 : ℝ) ∈ Γ.strictPeriods) (p : ℕ) (hp : 0 < p)
    (hperm : ∀ a ∈ Γ, ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i, ∃ d ∈ Γ,
      (heckeMatrix p hp i).map (Rat.castHom ℝ) * a =
        d * (heckeMatrix p hp (σ i)).map (Rat.castHom ℝ)) :
    ∃ g : CuspForm Γ k, ∀ n : ℕ,
      (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff (p * n) +
        if p ∣ n then (p : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (n / p) else 0 := by
  let b : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
  let g := cuspTranslateSum f (heckeMatrix p hp) hperm
  refine ⟨g, fun n => ?_⟩
  symm
  apply ModularFormClass.qExpansion_coeff_unique zero_lt_one hOne (f := g) _ n
  intro z
  let q := Periodic.qParam 1 (z : ℂ)
  let averagePoint (j : ℕ) := (heckeAverageMatrix p hp j).map (Rat.castHom ℝ) • z
  let dilationPoint := (heckeDilationMatrix p hp).map (Rat.castHom ℝ) • z
  let w : ℂ := (p : ℂ) ^ (k - 1)
  have havg : HasSum (fun m => b (p * m) * q ^ m)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (averagePoint j)) := by
    have hs := hasSum_hecke_average p hp (z : ℂ) (b := b)
      (v := fun j => f (averagePoint j)) fun j _ => by
        simpa only [averagePoint, b, Periodic.qParam, Complex.ofReal_one , div_one,
          heckeAverageMatrix_smul_coe] using
          ModularForm.hasSum_qExpansion f zero_lt_one hOne (averagePoint j)
    simpa only [q, Periodic.qParam, Complex.ofReal_one , div_one] using hs
  have hq : Periodic.qParam 1 (dilationPoint : ℂ) = q ^ p := by
    simp only [dilationPoint, q, Periodic.qParam, Complex.ofReal_one , div_one,
      heckeDilationMatrix_smul_coe, ← Complex.exp_nat_mul ]
    congr 1
    ring
  have hraw : HasSum (fun m => b m * (q ^ p) ^ m) (f dilationPoint) := by
    simpa only [b, hq] using ModularForm.hasSum_qExpansion f zero_lt_one hOne dilationPoint
  have hdil := (hasSum_hecke_dilation p hp hraw).mul_left w
  have hg : g z = (∑ i : Option (Fin p), (f : ℍ → ℂ) ∣[k]
      (heckeMatrix p hp i).map (Rat.castHom ℝ)) z := rfl
  rw [hg, Finset.sum_apply , sum_slash_heckeMatrix]
  refine (havg.add hdil).congr_fun fun m => ?_
  simp only [smul_eq_mul]
  change (b (p * m) + (if p ∣ m then w * b (m / p) else 0)) * q ^ m =
    b (p * m) * q ^ m + w * ((if p ∣ m then b (m / p) else 0) * q ^ m)
  by_cases hm : p ∣ m <;> simp [hm, add_mul, mul_assoc]

end PartitionParityOnePrime

open UpperHalfPlane

namespace PartitionParityOnePrime
theorem exists_odd_hecke_weight (p : ℕ) (hp : p.Prime) (hgt : 2 < p)
    (k : ℤ) (hk : 1 ≤ k) : ∃ w : ℤ, (w : ZMod 2) = 1 ∧ (w : ℂ) = (p : ℂ) ^ (k - 1) := by
  have hnonneg : 0 ≤ k - 1 := sub_nonneg.mpr hk
  have hcast : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg hnonneg
  refine ⟨(p : ℤ) ^ (k - 1).toNat, ?_, ?_⟩
  · have hodd : Odd p := hp.odd_of_ne_two (ne_of_gt hgt)
    have hp1 : (p : ZMod 2) = 1 := hodd.natCast_zmod_two
    simp [hp1]
  · rw [Int.cast_pow , Int.cast_natCast ]
    calc
      (p : ℂ) ^ (k - 1).toNat = (p : ℂ) ^ ((k - 1).toNat : ℤ) := (zpow_natCast _ _).symm
      _ = (p : ℂ) ^ (k - 1) := by rw [hcast]

end PartitionParityOnePrime

end

/- 由一级 Sturm 界及 Δ、E₄ 的整系数展开，逐次消去首项，得到 Hecke 幂和的次数界。 -/
noncomputable section
namespace OddGrid
open ModularForm MatrixGroups UpperHalfPlane PartitionParityOnePrime CongruenceSubgroup
open scoped MatrixGroups ModularForm

abbrev modTwo := PowerSeries.map (Int.castRingHom (ZMod 2))
abbrev overC := PowerSeries.map (Int.castRingHom ℂ)
def Genuine (k : ℕ) (b : PowerSeries ℤ) :=
  ∃ f : ModularForm 𝒮ℒ (k:ℤ), qExpansion 1 f = overC b

def discr (B : Type) [CommRing B] : PowerSeries B :=
  X * (pentagonalSeries B)^24

def HeckeLaw (d : R) : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ k : ℕ,
    ∃ g : Polynomial (ZMod 2), g.natDegree ≤ k ∧
      ∀ n : ℕ, (Polynomial.aeval d g).coeff n =
      (d^k).coeff (p*n) + if p ∣ n then (d^k).coeff (n/p) else 0

lemma per1 : (1:ℝ) ∈ (𝒮ℒ).strictPeriods := by
  rw [← Gamma_one_coe_eq_SL]
  simp

lemma Genuine.mul {f g : PowerSeries ℤ} {k j} (h : Genuine k f) (h' : Genuine j g) :
    Genuine (k+j) (f*g) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨H,hH⟩ := h'
  refine ⟨(F.mul H).mcast (Nat.cast_add k j).symm, ?_⟩
  rw [ModularForm.qExpansion_mcast,ModularForm.qExpansion_mul one_pos per1,hF,hH,map_mul]

lemma Genuine.pow {f : PowerSeries ℤ} {k} (h : Genuine k f) (n : ℕ) :
    Genuine (n*k) (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.zero_mul]
    refine ⟨(1 : ModularForm 𝒮ℒ 0),?_⟩
    rw [ModularForm.qExpansion_one,map_one]
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

lemma Genuine.subC {f g : PowerSeries ℤ} {k} (h : Genuine k f) (h' : Genuine k g) (c : ℤ) :
    Genuine k (f - PowerSeries.C c*g) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨H,hH⟩ := h'
  refine ⟨F-(c:ℂ) • H,?_⟩
  rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos per1,FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos per1,hF,hH,map_sub,map_mul]
  congr 1
  ext m
  rw [PowerSeries.coeff_smul,PowerSeries.map_C,PowerSeries.coeff_C_mul];rfl

lemma Genuine.kill {k j : ℕ} {b : PowerSeries ℤ} (h : Genuine (k*12) b) (hk : k < j)
    (hb : ∀ i < j, b.coeff i = 0) : b = 0 := by
  obtain ⟨F,hF⟩ := h
  have hv : F = 0 := by
    apply ModularForm.sturm_bound_levelOne_nat
    rw [Nat.mul_div_cancel _ (by decide : 0 < 12),hF]
    refine lt_of_lt_of_le (by exact_mod_cast hk : (k:ℕ∞) < (j:ℕ∞)) (PowerSeries.le_order _ _ ?_)
    intro i hi
    rw [PowerSeries.coeff_map,hb i (by exact_mod_cast hi), map_zero]
  rw [hv] at hF
  have ht : overC b = 0 := by rw [← hF]; simp [UpperHalfPlane.qExpansion_zero]
  ext i
  have hi := congrArg (PowerSeries.coeff i) ht
  simpa [overC] using hi

lemma discr_const : constantCoeff (pentagonalSeries ℤ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,show (0:ℕ) = pentagonal 0 by simp [pentagonal],
    coeff_pentagonalSeries_pentagonal]
  simp

lemma Genuine.express {k : ℕ} {d e : PowerSeries ℤ}
    (hd : Genuine 12 d) (he : Genuine 12 e)
    (hd' : d = discr ℤ) (he' : constantCoeff e = 1) (he2 : modTwo e = 1)
    (j : ℕ) (b : PowerSeries ℤ) (h : Genuine (k*12) b) (hb : ∀ i < j, b.coeff i = 0) :
    ∃ g : Polynomial (ZMod 2), g.natDegree ≤ k ∧ Polynomial.aeval (modTwo d) g = modTwo b := by
  by_cases hj : k < j
  · exact ⟨0,by simp,by rw [h.kill hj hb,map_zero,map_zero]⟩
  have hjk : j ≤ k := le_of_not_gt hj
  let a := d^j*e^(k-j)
  have ha : Genuine (k*12) a := by
    have h' := (hd.pow j).mul (he.pow (k-j))
    rwa [← add_mul,Nat.add_sub_of_le hjk] at h'
  let c := b.coeff j
  let f := b - PowerSeries.C c*a
  have hf : ∀ i < j+1, f.coeff i = 0 := by
    intro i hi
    simp only [f,map_sub,coeff_C_mul,a,hd',discr,mul_pow,mul_assoc,coeff_X_pow_mul']
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · simp [c,coeff_zero_eq_constantCoeff_apply,he',discr_const]
    · rw [if_neg (not_le_of_gt hl),hb i hl,mul_zero,sub_self]
  obtain ⟨g,hg,heg⟩ := Genuine.express hd he hd' he' he2 (j+1) f (h.subC ha c) hf
  refine ⟨g+Polynomial.C (c:ZMod 2)*Polynomial.X^j,
    (Polynomial.natDegree_add_le _ _).trans (max_le hg
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans hjk)),?_⟩
  rw [map_add,heg,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
  simp only [f,a,map_sub,map_mul,map_pow,he2,one_pow,mul_one]
  rw [modTwo,PowerSeries.map_C,Int.coe_castRingHom,PowerSeries.algebraMap_eq]
  rw [sub_add_cancel]
termination_by k+1-j

lemma Genuine.hecke {k p : ℕ} {f : PowerSeries ℤ} (hk : 0 < k)
    (h : Genuine (k*12) f) (h0 : constantCoeff f = 0) (hp : p.Prime) (h2 : 2 < p) :
    ∃ b : PowerSeries ℤ, Genuine (k*12) b ∧ ∀ n : ℕ,
      (modTwo b).coeff n = (modTwo f).coeff (p*n) +
        if p ∣ n then (modTwo f).coeff (n/p) else 0 := by
  obtain ⟨F,hF⟩ := h
  have hc : (qExpansion 1 F).coeff 0 = 0 := by
    rw [hF,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero]
  have hl : (↑(Gamma1 1) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    have he : Gamma1 1 = Gamma 1 := by
      rw [Gamma_one_top]
      ext γ
      rw [Gamma1_mem,iff_true_intro (Subgroup.mem_top γ),iff_true]; exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    rw [he,Gamma_one_coe_eq_SL]
  have hperm := exists_heckeMatrix_perm_gamma1 p 1 hp (by simp [Nat.ModEq,Nat.mod_one])
  rw [hl] at hperm
  obtain ⟨G,hG⟩ := hecke_coefficients_of_permutation (toCuspForm F hc) per1 p hp.pos hperm
  obtain ⟨w,hw,hw'⟩ := exists_odd_hecke_weight p hp h2 ((k*12:ℕ):ℤ) (by omega)
  let b : PowerSeries ℤ := PowerSeries.mk fun n => f.coeff (p*n) +
    if p ∣ n then w * f.coeff (n/p) else 0
  refine ⟨b,⟨CuspForm.toModularFormₗ G,?_⟩,?_⟩
  · change qExpansion 1 G = _
    ext n
    rw [hG,show (⇑(toCuspForm F hc)) = F from rfl,hF]
    simp only [b,overC,coeff_map,coeff_mk,Int.coe_castRingHom]
    split_ifs <;> simp [hw']
  · intro n
    simp only [b,modTwo,coeff_map,coeff_mk,Int.coe_castRingHom]
    split_ifs <;> simp [hw]

lemma law_of_genuine {d e : PowerSeries ℤ}
    (hd : Genuine 12 d) (he : Genuine 12 e)
    (hd' : d = discr ℤ) (he' : constantCoeff e = 1) (he2 : modTwo e = 1) :
    HeckeLaw (modTwo d) := by
  intro p hp h2 k
  rcases k with _|k
  · refine ⟨0,by simp,fun n => ?_⟩
    by_cases hn : n = 0
    · subst n; simp;decide
    · have hpn : p*n ≠ 0 := mul_ne_zero hp.ne_zero hn
      rw [map_zero,pow_zero,map_zero,coeff_one,coeff_one,if_neg hpn]
      split_ifs with h h'
      · exact (hn (by rw [← Nat.mul_div_cancel' h,h',mul_zero])).elim
      all_goals simp
  obtain ⟨b,hb,heq⟩ := (hd.pow (k+1)).hecke (by omega) (by simp [hd',discr]) hp h2
  obtain ⟨g,hg,heg⟩ := Genuine.express hd he hd' he' he2 0 b hb (by simp)
  exact ⟨g,hg,fun n => by rw [heg,heq,map_pow]⟩
end OddGrid
end

noncomputable section
namespace OddGrid
open ScratchMod4 AhlgrenEvenP3 UpperHalfPlane ModularForm

lemma genuine_delta : Genuine 12 (discr ℤ) := by
  refine ⟨CuspForm.toModularFormₗ CuspForm.discriminant,?_⟩
  change qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) = _
  have hf : (ModularForm.discriminant : ℍ → ℂ) = qPowH 1 * prodH 1 ^ 24 := by
    funext z
    rw [ModularForm.discriminant_eq_q_prod]
    simp only [Pi.mul_apply,Pi.pow_apply,qPowH,prodH,prodDisk,pow_one,ModularForm.eta_q]
    congr 1
    exact (ModularForm.multipliable_one_sub_pow (by simpa using norm_qParam_lt_one 1 z : ‖Function.Periodic.qParam 1 z‖ < 1)).tprod_pow 24
  obtain ⟨h1,h2⟩ := qPowH_qExpansion 1
  obtain ⟨h3,h4⟩ := prodH_qExpansion 1 one_pos
  obtain ⟨h5,h6⟩ := qExpansion_pow_nat _ h3 24
  rw [hf,UpperHalfPlane.qExpansion_mul h1 h5,h2,h6,h4,pow_one,PowerSeries.expand_one,
    discr,map_mul,map_pow]; rfl

theorem hecke_delta : HeckeLaw (discr (ZMod 2)) := by
  have he : Genuine 4 E4_ser := by
    refine ⟨E₄,?_⟩
    ext i
    rw [E4_qExpansion_eq,PowerSeries.coeff_map]; rfl
  have hE4_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) E4_ser = 1 := by
    ext m
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, E4_ser, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
    split_ifs with hm
    · simp
    · push_cast
      have h240 : (240 : ZMod 2) = 0 := rfl
      rw [h240, zero_mul]
  have hd : modTwo (discr ℤ) = discr (ZMod 2) := by
    rw [discr,discr,modTwo,map_mul,map_pow,PowerSeries.map_X,map_pentagonalSeries_zmod2]
  rw [← hd]
  apply law_of_genuine genuine_delta (he.pow 3) rfl
  · rw [map_pow,← coeff_zero_eq_constantCoeff_apply,E4_ser,coeff_mk]; simp
  · rw [modTwo,map_pow,hE4_mod2,one_pow]

lemma cube_identity :
    P^3 * PowerSeries.expand 3 (by decide) (discr (ZMod 2)) = X^3 := by
  let e := pentagonalSeries (ZMod 2)
  have hp : P * PowerSeries.expand 24 (by decide) e = 1 := by
    have he : P = PowerSeries.expand 24 (by decide) partPS := by
      ext i
      simp only [P,coeff_mk,coeff_expand,partPS,partNum]
    rw [he,← map_mul,partPS_mul_pentagonal,map_one]
  have h8 : e^8 = PowerSeries.expand 8 (by decide) e := char_two_expand e 3
  have h24 : PowerSeries.expand 3 (by decide) (e^24) =
      (PowerSeries.expand 24 (by decide) e)^3 := by
    rw [show e^24 = (e^8)^3 by ring,h8,map_pow,← PowerSeries.expand_mul]
  rw [discr,map_mul,PowerSeries.expand_X,h24,mul_left_comm,← mul_pow,hp,one_pow,mul_one]
end OddGrid
end

/- 互异元素的全部幂和决定其集合。若这些幂和落在 Noetherian 子环中，Vandermonde 矩阵也给出整性。 -/
noncomputable section
namespace OddGrid
open Polynomial
variable {K I : Type} [Field K] [Fintype I]

def mom (v w : I → K) (k : ℕ) := ∑ i, v i ^ k * w i

lemma mom_inj {v : I → K} (hv : Function.Injective v)
    {a b : I → K} (he : ∀ k < Fintype.card I, mom v a k = mom v b k) : a = b := by
  classical
  let e := (Fintype.equivFin I).symm
  let M := (Matrix.vandermonde (v ∘ e))ᵀ
  have hM : IsUnit M := by
    unfold M
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,isUnit_iff_ne_zero,
      Matrix.det_vandermonde_ne_zero_iff]
    exact hv.comp e.injective
  have hm (w : I → K) (j : Fin (Fintype.card I)) : (M.mulVec (w ∘ e)) j = mom v w j := by
    simp only [Matrix.mulVec,dotProduct,M,Matrix.transpose_apply,vandermonde_apply,Function.comp_apply,mom]
    exact e.sum_comp (fun i => v i ^ j.val * w i)
  have h : a ∘ e = b ∘ e := by
    apply Matrix.mulVec_injective_of_isUnit hM
    funext j
    rw [hm,hm,he j j.isLt]
  exact e.surjective.injective_comp_right h

lemma moments_determine {v w : I → K} (hv : Function.Injective v)
    (h : ∀ k : ℕ, ∑ i, v i ^ k = ∑ i, w i ^ k) (i : I) : ∃ j, v i = w j := by
  classical
  let D : Polynomial K := ∏ j, (Polynomial.X - Polynomial.C (w j))
  have he (g : Polynomial K) : ∑ j, g.eval (v j) = ∑ j, g.eval (w j) := by
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add,sum_add_distrib,hp,hq]
    | monomial n a => simp only [eval_monomial,← Finset.mul_sum,h]
  have hw (j : I) : D.eval (w j) = 0 := by
    simp only [D,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have h0 : (fun j => D.eval (v j)) = (0 : I → K) := by
    apply mom_inj hv
    intro k _
    have hg := he (Polynomial.X^k*D)
    simpa only [mom,eval_mul,eval_pow,eval_X,hw,mul_zero,Pi.zero_apply] using hg
  have hi := congrFun h0 i
  simp only [D,eval_prod,eval_sub,eval_X,eval_C,Pi.zero_apply,prod_eq_zero_iff,
    mem_univ,true_and,sub_eq_zero] at hi
  exact hi

lemma moment_integral {B : Type} [CommRing B] [Algebra B K] (S : Subalgebra B K)
    [IsNoetherianRing S] {v : I → K} (hv : Function.Injective v)
    (h : ∀ k : ℕ, ∑ i, v i ^ k ∈ S) (i : I) : IsIntegral S (v i) := by
  classical
  let A := (Polynomial.aeval (R:=S) v).range
  have hm (a : A) (k : ℕ) : mom v (a : I → K) k ∈ S := by
    obtain ⟨a,⟨g,rfl⟩⟩ := a
    change mom v (Polynomial.aeval v g) k ∈ S
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      unfold mom at *
      simp only [Pi.add_apply,mul_add,sum_add_distrib]
      exact S.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
      change ∑ j, v j ^ k * ((c:K)* v j ^ n) ∈ S
      simp_rw [← mul_left_comm (c:K), ← pow_add]
      rw [← Finset.mul_sum]
      exact S.mul_mem c.2 (h _)
  let T : A →ₗ[S] (Fin (Fintype.card I) → S) :=
    { toFun := fun a k => ⟨mom v a.val k, hm a k⟩
      map_add' := by
        intro a b
        funext k
        apply Subtype.ext
        change mom v (a.val+b.val) k = mom v a.val k + mom v b.val k
        simp [mom,mul_add,sum_add_distrib]
      map_smul' := by
        intro c a
        funext k
        apply Subtype.ext
        change mom v (c • a.val) k = (c:K)*mom v a.val k
        simp [mom,Algebra.smul_def,Finset.mul_sum,mul_left_comm] }
  have hi : Function.Injective T := by
    intro a b he
    apply Subtype.ext
    apply mom_inj hv
    exact fun k hk => congrArg Subtype.val (congrFun he ⟨k,hk⟩)
  let u : A := ⟨v,Polynomial.X,Polynomial.aeval_X v⟩
  have hu := isIntegral_of_noetherian (isNoetherian_of_injective T hi) u
  exact hu.map ((Pi.evalAlgHom S (fun _ : I => K) i).comp A.val)

end OddGrid
end

/- 将相对代数闭包的自同构沿超越基延拓，利用可分次数判别是否存在非平凡的共轭。 -/
noncomputable section
namespace OddGrid
open Polynomial
variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra F K]

lemma extend_auto (σ : F ≃+* F) :
    ∃ τ : K ≃+* K, ∀ a, τ (algebraMap F K a) = algebraMap F K (σ a) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
  let v : s → K := Subtype.val
  let A := Algebra.adjoin F (Set.range v)
  let e : MvPolynomial s F ≃ₐ[F] A := hs.1.aevalEquiv
  let r := (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s σ)).trans e.toRingEquiv
  have : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  refine ⟨IsAlgClosure.equivOfEquiv K K r,fun a => ?_⟩
  rw [IsScalarTower.algebraMap_apply F A K a,IsAlgClosure.equivOfEquiv_algebraMap,
    IsScalarTower.algebraMap_apply F A K (σ a)]
  congr 1
  change e (MvPolynomial.map σ.toRingHom (e.symm (algebraMap F A a))) = _
  rw [e.symm.commutes]
  change e (MvPolynomial.map σ.toRingHom (MvPolynomial.C a)) = _
  rw [MvPolynomial.map_C]
  exact e.commutes _

lemma move_of_no_power {u : K} (hu : IsIntegral F u)
    (hn : ∀ n : ℕ, 0 < n → u^n ∉ (algebraMap F K).range) :
    ∃ τ : K ≃+* K, (∀ a : F, τ (algebraMap F K a) = algebraMap F K a) ∧ τ u ≠ u := by
  classical
  let E := algebraicClosure F K
  let x : E := ⟨u,hu⟩
  have hE : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hmov : ∃ σ : E ≃ₐ[F] E, σ x ≠ x := by
    by_contra! h
    have hs : (minpoly F x).natSepDegree = 1 := by
      rw [Polynomial.natSepDegree_eq_of_isAlgClosed E _,Finset.card_eq_one]
      refine ⟨x,?_⟩
      ext y
      rw [Multiset.mem_toFinset,← isConjRoot_iff_mem_minpoly_aroots hx,
        isConjRoot_iff_exists_algEquiv,Finset.mem_singleton]
      exact ⟨fun ⟨σ,he⟩ => σ.injective (he.trans (h σ).symm),fun h' =>
        ⟨AlgEquiv.refl,h'⟩⟩
    obtain ⟨q,hq⟩ := ExpChar.exists F
    obtain ⟨n,a,ha⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem q).mp hs
    exact hn (q^n) (expChar_pow_pos F q n) ⟨a,congrArg Subtype.val ha⟩
  obtain ⟨σ,hσ⟩ := hmov
  obtain ⟨τ,hτ⟩ := extend_auto (K:=K) σ.toRingEquiv
  refine ⟨τ,fun a => ?_,fun h => hσ (Subtype.ext ?_)⟩
  · rw [IsScalarTower.algebraMap_apply F E K a,hτ]
    exact congrArg (algebraMap E K) (σ.commutes _)
  · exact (hτ x).symm.trans h

lemma move_integral (S : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    (B : Type) [Field B] [Algebra S B] [IsFractionRing S B] [Algebra S K] [Algebra B K]
    [IsScalarTower S B K] {u : K} (hu : IsIntegral S u)
    (hn : ∀ n : ℕ, 0 < n → u^n ∉ (algebraMap S K).range) :
    ∃ τ : K ≃+* K, (∀ a : S, τ (algebraMap S K a) = algebraMap S K a) ∧ τ u ≠ u := by
  have hn' (n : ℕ) (hn0 : 0 < n) : u^n ∉ (algebraMap B K).range := by
    rintro ⟨a,ha⟩
    have ha' : IsIntegral S a := (isIntegral_algebraMap_iff (algebraMap B K).injective).mp
      (ha.symm ▸ hu.pow n)
    obtain ⟨x,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha'
    exact hn n hn0 ⟨x,by rw [IsScalarTower.algebraMap_apply S B K,ha]⟩
  obtain ⟨τ,hτ,hne⟩ := move_of_no_power (hu.tower_top (A:=B)) hn'
  exact ⟨τ,fun a => by rw [IsScalarTower.algebraMap_apply S B K,hτ],hne⟩
end OddGrid
end

/- 归一化邻点整于由中心的倒数生成的环。向上邻点的比值具有正阶，因此其任何正次幂都不在该环中。 -/
noncomputable section
namespace OddGrid
open PowerSeries
abbrev F := AlgebraicClosure (ZMod 2)
abbrev PS := PowerSeries F
abbrev K := AlgebraicClosure (FractionRing PS)
abbrev ι : PS →+* K := algebraMap PS K

lemma inj : Function.Injective ι := by
  rw [show ι = (algebraMap (FractionRing PS) K).comp (algebraMap PS (FractionRing PS))
    from IsScalarTower.algebraMap_eq PS (FractionRing PS) K]
  exact (algebraMap (FractionRing PS) K).injective.comp (IsFractionRing.injective _ _)

lemma binary {A : Type} [Semiring A] (f g : ZMod 2 →+* A) (c : ZMod 2) : f c = g c := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective c
  simp

lemma neg_pole {y : PS} (hy : y ≠ 0) (hc : y.constantCoeff = 0)
    (p : Polynomial (ZMod 2)) {f : PS} (hf : f.constantCoeff = 0)
    (he : Polynomial.aeval (ι y)⁻¹ p = ι f) : p = 0 := by
  have hmap (a : ZMod 2) : algebraMap (ZMod 2) K a =
      ι (PowerSeries.C (algebraMap (ZMod 2) F a)) :=
    binary _ (ι.comp (PowerSeries.C.comp (algebraMap (ZMod 2) F))) _
  by_cases h0 : p.natDegree = 0
  · have he' := Polynomial.eq_C_of_natDegree_eq_zero h0
    conv_lhs at he => rw [he',Polynomial.aeval_C,hmap]
    have ht := congrArg PowerSeries.constantCoeff (inj he)
    rw [PowerSeries.constantCoeff_C,hf] at ht
    rw [he',(map_eq_zero_iff _ (algebraMap (ZMod 2) F).injective).mp ht,map_zero]
  have hn : ι y ≠ 0 := (map_ne_zero_iff _ inj).mpr hy
  conv_lhs at he => rw [← Polynomial.X_mul_divX_add p,map_add,map_mul,Polynomial.aeval_X,
    Polynomial.aeval_C,hmap]
  have hp : p.divX = 0 := by
    apply neg_pole hy hc _ (f:=y*(f-PowerSeries.C (algebraMap (ZMod 2) F (p.coeff 0))))
      (by simp [hc])
    rw [map_mul,map_sub,← eq_sub_iff_add_eq.mpr he,mul_inv_cancel_left₀ hn]
  have hp0 := Polynomial.divX_eq_zero_iff.mp hp
  exact (h0 (by conv_lhs => rw [hp0,Polynomial.natDegree_C])).elim
termination_by p.natDegree
decreasing_by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one];omega

lemma series_ratio {x y : PS} (hx : x ≠ 0) (hy : y.order < x.order) :
    ∃ f : PS, f ≠ 0 ∧ f.constantCoeff = 0 ∧ x = y*f := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  have hu : IsUnit (divXPowOrder y) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
      Ne,PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]
    exact hy0
  have hlt : y.order.toNat < x.order.toNat := by
    apply (ENat.natCast_lt_natCast).mp
    rwa [ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hy0),
      ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hx)]
  let f := (X : PS)^(x.order.toNat-y.order.toNat)*divXPowOrder x*↑hu.unit⁻¹
  have h : x = y*f := by
    calc
      _ = X ^ y.order.toNat * X ^ (x.order.toNat-y.order.toNat) * divXPowOrder x := by
        rw [← pow_add,Nat.add_sub_of_le hlt.le,X_pow_order_mul_divXPowOrder]
      _ = (X ^ y.order.toNat * divXPowOrder y)*f := by
        unfold f
        change _ = (X ^ y.order.toNat * (hu.unit:PS))*(X ^ (x.order.toNat-y.order.toNat)*divXPowOrder x*(↑hu.unit⁻¹:PS))
        simp only [mul_assoc]
        rw [mul_left_comm (hu.unit:PS),mul_left_comm (hu.unit:PS),Units.mul_inv,mul_one]
      _ = y*f := by rw [X_pow_order_mul_divXPowOrder]
  exact ⟨f,fun hf => hx (by rw [h,hf,mul_zero]),by simp [f, Nat.sub_ne_zero_of_lt hlt],h⟩

open scoped IntermediateField.algebraAdjoinAdjoin

lemma move_neighbor {I : Type} [Fintype I] (v : I → PS) (hv : Function.Injective v)
    (y : PS) (hy : y.constantCoeff = 0) (i : I) (hi : y.order < (v i).order)
    (hi' : v i ≠ 0)
    (hm : ∀ k : ℕ, ∃ g : Polynomial (ZMod 2), g.natDegree ≤ k ∧
        ∑ j, ι (v j)^k = Polynomial.aeval (ι y) g) :
    ∃ τ : K ≃+* K, τ (ι y) = ι y ∧ τ (ι (v i)) ≠ ι (v i) := by
  have hy' : y ≠ 0 := by rintro rfl; simp at hi
  have hn : ι y ≠ 0 := (map_ne_zero_iff _ inj).mpr hy'
  let z := (ι y)⁻¹
  let S := Algebra.adjoin (ZMod 2) ({z} : Set K)
  let B := IntermediateField.adjoin (ZMod 2) ({z} : Set K)
  have hpi : Function.Injective (Polynomial.aeval (R:=ZMod 2) z) := by
    intro p q he
    apply sub_eq_zero.mp
    exact neg_pole hy' hy _ (f:=0) (map_zero _) (by rw [map_sub,he,sub_self,map_zero])
  have hno : IsNoetherianRing S := by
    unfold S
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    let e := AlgEquiv.ofInjective _ hpi
    exact isNoetherianRing_of_surjective _ _ e.toRingEquiv.toRingHom e.surjective
  have hcl : IsIntegrallyClosed S := by
    have ht (T : Subalgebra (ZMod 2) K) (ht : T = (Polynomial.aeval (R:=ZMod 2) z).range) : IsIntegrallyClosed T := by
      subst T
      exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective _ hpi).toRingEquiv
    exact ht _ (Algebra.adjoin_singleton_eq_range_aeval _ _)
  let w := fun j => ι (v j) / ι y
  have hw : Function.Injective w :=
    fun _ _ h => hv (inj ((div_left_inj' hn).mp h))
  have hm' (k : ℕ) : (∑ j, w j^k) ∈ S := by
    obtain ⟨g,hg,he⟩ := hm k
    simp only [w,div_pow,← sum_div,he]
    rw [div_eq_mul_inv,← inv_pow]
    rw [g.as_sum_range_C_mul_X_pow,map_sum,Finset.sum_mul]
    apply S.sum_mem
    intro j hj
    have hjk : j ≤ k := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hg
    rw [map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,mul_assoc,
      show (ι y)⁻¹^k = (ι y)⁻¹^j*(ι y)⁻¹^(k-j) by rw [← pow_add,Nat.add_sub_of_le hjk],
      ← mul_assoc ((ι y)^j),← mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul]
    exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)
  have hiw := moment_integral S hw hm' i
  have hp (n : ℕ) (hn0 : 0 < n) : w i ^ n ∉ (algebraMap S K).range := by
    obtain ⟨f,hf,hc,hv'⟩ := series_ratio hi' hi
    rintro ⟨a,ha⟩
    have ha' : w i ^ n ∈ S := ha ▸ a.2
    unfold S at ha'
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨g,hg⟩ := ha'
    have he : w i = ι f := by unfold w;rw [hv',map_mul,mul_div_cancel_left₀ _ hn]
    rw [he,← map_pow] at hg
    have hg0 := neg_pole hy' hy g (f:=f^n) (by simp [hc,hn0.ne']) hg
    rw [hg0,map_zero] at hg
    exact (pow_ne_zero n hf) (inj (hg.symm.trans (map_zero ι).symm))
  obtain ⟨τ,hτ,hmv⟩ := move_integral S B hiw hp
  have he : τ (ι y) = ι y := by
    have hh : τ (ι y)⁻¹ = (ι y)⁻¹ := hτ ⟨z,Algebra.self_mem_adjoin_singleton _ _⟩
    rwa [map_inv₀,_root_.inv_inj] at hh
  exact ⟨τ,he,fun h => hmv (by unfold w;rw [map_div₀,h,he])⟩
end OddGrid
end

/- 把 Δ 在各个单位根处的展开组织为 p + 1 个邻点。Hecke 幂和恒等式保证自同构保持邻接关系。 -/
noncomputable section
namespace OddGrid
open PowerSeries
abbrev base : ZMod 2 →+* F := algebraMap _ _
abbrev toF : R →+* PS := PowerSeries.map base
abbrev d0 := discr (ZMod 2)
abbrev dF := toF d0
def D (z : F) (a : ℕ) : PS := PowerSeries.mk fun n =>
  if 3*a ∣ n then (rescale z dF).coeff (n/(3*a)) else 0

lemma D_eq {a : ℕ} (ha : 0 < a) (z : F) :
    D z a = expand (3*a) (by positivity) (rescale z dF) := by
  ext n; rw [D,coeff_mk,coeff_expand]

lemma D_lead {a : ℕ} (ha : 0 < a) (z : F) : (D z a).coeff (3*a) = z := by
  have h : constantCoeff (pentagonalSeries (ZMod 2)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,show (0:ℕ) = pentagonal 0 by simp [pentagonal],
      coeff_pentagonalSeries_pentagonal];simp
  rw [D_eq ha,coeff_expand,if_pos (dvd_refl _),Nat.div_self (by positivity),coeff_rescale,
    pow_one,show dF = toF d0 by rfl,coeff_map]
  simp [d0,discr,coeff_zero_eq_constantCoeff_apply,h]

lemma D_order {a : ℕ} {z : F} (ha : 0 < a) (hz : z ≠ 0) :
    (D z a).order = ((3*a:ℕ):ℕ∞) := by
  rw [order_eq_nat]
  refine ⟨by rwa [D_lead ha],fun i hi => ?_⟩
  rw [D_eq ha,coeff_expand,Nat.div_eq_of_lt hi,coeff_rescale]
  simp [dF,toF,d0,discr,coeff_zero_eq_constantCoeff_apply]

lemma D_ne {a : ℕ} {z : F} (ha : 0 < a) (hz : z ≠ 0) : D z a ≠ 0 :=
  fun h => hz (by rw [← D_lead ha z,h,map_zero])

lemma D_inj {a b : ℕ} {z w : F} (ha : 0 < a) (hb : 0 < b) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ι (D z a) = ι (D w b)) : a = b ∧ z = w := by
  have hd := inj h
  have ho := congrArg PowerSeries.order hd
  rw [D_order ha hz,D_order hb hw] at ho
  have he : a=b := by norm_cast at ho;omega
  subst b
  exact ⟨rfl, by rw [← D_lead ha z,hd,D_lead ha]⟩

lemma root_exists (p : ℕ) (hp : ¬ 2 ∣ p) : ∃ z : F, IsPrimitiveRoot z p := by
  have : NeZero (p : F) := ⟨mt (CharP.cast_eq_zero_iff F 2 p).mp hp⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot F p

lemma root_sum {p : ℕ} {ω : F} (hω : IsPrimitiveRoot ω p) (hp : Odd p) (m : ℕ) :
    ∑ i : Fin p, (ω^i.val)^m = if p ∣ m then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun i => (ω^i)^m]
  simp_rw [pow_right_comm ω _ m]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd _).mpr h]
    simpa using congrArg base hp.natCast_zmod_two
  · rw [geom_sum_eq (mt (hω.pow_eq_one_iff_dvd m).mp h),pow_right_comm,hω.pow_eq_one]
    simp

lemma eval_post {A B : Type} [CommRing A] [CommRing B] [Algebra (ZMod 2) A] [Algebra (ZMod 2) B]
    (f : A →+* B) (x : A) (g : Polynomial (ZMod 2)) :
    f (Polynomial.aeval x g) = Polynomial.aeval (f x) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
      Polynomial.aeval_X,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C]
    rw [show f (algebraMap (ZMod 2) A a) = algebraMap (ZMod 2) B a from
      binary (f.comp _) _ _]

variable {p a : ℕ} {z ω : F}
lemma basic_star (H : HeckeLaw d0) (hp : p.Prime) (h2 : 2 < p) (hω : IsPrimitiveRoot ω p) (k : ℕ) :
    ∃ g : Polynomial (ZMod 2), g.natDegree ≤ k ∧
      (expand p hp.ne_zero (expand p hp.ne_zero dF))^k +
        ∑ i : Fin p, (rescale (ω^i.val) dF)^k =
      Polynomial.aeval (expand p hp.ne_zero dF) g := by
  obtain ⟨g,hg,he⟩ := H p hp h2 k
  refine ⟨g,hg,?_⟩
  rw [show Polynomial.aeval (expand p hp.ne_zero dF) g =
       expand p hp.ne_zero (Polynomial.aeval dF g) from
       (eval_post (expand p hp.ne_zero (R:=F)).toRingHom dF g).symm,
      show Polynomial.aeval dF g = toF (Polynomial.aeval d0 g) from (eval_post toF d0 g).symm]
  have hk : dF ^ k = toF (d0^k) := (map_pow toF _ k).symm
  simp only [← map_pow (expand p hp.ne_zero (R:=F)),← map_pow (rescale _),hk]
  ext n
  rw [map_add,map_sum,coeff_expand,coeff_expand,coeff_expand]
  simp only [toF,coeff_map,he,coeff_rescale,← Finset.sum_mul,root_sum hω (hp.odd_of_ne_two (by omega))]
  by_cases hn : p ∣ n
  · obtain ⟨l,rfl⟩ := hn
    simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,one_mul,map_add]
    split_ifs <;> simp [map_zero,add_comm]
  · simp [hn]

def star (p : ℕ) (z ω : F) (a : ℕ) : Option (Fin p) → PS
  | none => D ((z^p)^p) (a*p*p)
  | some j => D (z*ω^j.val) a

lemma twist {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (z : F) (f : PS) :
    expand (3*a) (by positivity) (rescale z (expand p hp.ne' f)) =
    expand (3*(a*p)) (by positivity) (rescale (z^p) f) := by
  have he : rescale z (expand p hp.ne' f) = expand p hp.ne' (rescale (z^p) f) := by
    ext n
    rw [coeff_rescale,coeff_expand,coeff_expand,coeff_rescale,← pow_mul]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · rw [mul_zero]
  rw [he,← PowerSeries.expand_mul]
  congr 2;ring

lemma star_moment (H : HeckeLaw d0) (hp : p.Prime) (h2 : 2 < p)
    (hω : IsPrimitiveRoot ω p) (k : ℕ) :
    ∃ g : Polynomial (ZMod 2), g.natDegree ≤ k ∧ ∀ (z : F) (a : ℕ), 0 < a →
    ∑ i, ι (star p z ω a i)^k = Polynomial.aeval (ι (D (z^p) (a*p))) g := by
  obtain ⟨g,hg,he⟩ := basic_star H hp h2 hω k
  refine ⟨g,hg,fun z a ha => ?_⟩
  have h := congrArg (fun f => ι (expand (3*a) (by positivity) (rescale z f))) he
  simp only [map_add,map_sum,map_pow,rescale_rescale,mul_comm _ z] at h
  rw [Fintype.sum_option]
  simp only [star,D_eq (show 0 < a*p*p by have := hp.pos;positivity),D_eq ha,
    D_eq (show 0 < a*p by have := hp.pos;positivity)]
  rw [twist ha hp.pos,twist (Nat.mul_pos ha hp.pos) hp.pos,
    eval_post (rescale z),show ∀ f : PS, expand (3*a) (by positivity) (Polynomial.aeval f g) =
      Polynomial.aeval (expand (3*a) (by positivity) f) g from
      fun f => eval_post (expand (3*a) (by positivity)).toRingHom f g,eval_post ι,twist ha hp.pos] at h
  exact h

lemma star_inj (hp : p.Prime) (hz : z ≠ 0) (hω : IsPrimitiveRoot ω p) (ha : 0 < a) :
    Function.Injective (star p z ω a) := by
  have hn := hω.ne_zero hp.ne_zero
  have hpp := hp.pos
  have hne (j : Fin p) : star p z ω a none ≠ star p z ω a (some j) := by
    intro e
    have he := (D_inj (by positivity) ha (by positivity) (by positivity)
      (congrArg ι (show D ((z^p)^p) (a*p*p) = D (z*ω^j.val) a from e))).1
    nlinarith [Nat.mul_lt_mul_of_pos_left hp.one_lt ha,
      Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos ha hpp)]
  rintro (_|i) (_|j) h
  · rfl
  · exact (hne j h).elim
  · exact (hne i h.symm).elim
  · have he := congrArg (PowerSeries.coeff (3*a)) h
    simp only [star,D_lead ha] at he
    exact congrArg some (Fin.ext (hω.pow_inj i.isLt j.isLt (mul_left_cancel₀ hz he)))

abbrev V (z : F) (a : ℕ) := ι (D z a)

def Adj (p : ℕ) (z : F) (a : ℕ) (v : K) :=
  v = V (z^p) (a*p) ∨ ∃ w : F, w^p = z ∧ v = V w (a/p)

lemma star_range (hp : p.Prime) (hz : z ≠ 0) (hω : IsPrimitiveRoot ω p) (a : ℕ) (v : K) :
    Adj p (z^p) (a*p) v ↔ ∃ i, v = ι (star p z ω a i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Adj,Nat.mul_div_cancel _ hp.pos]
  constructor
  · rintro (h|⟨w,hw,h⟩)
    · exact ⟨none,h⟩
    · obtain ⟨i,hi,he⟩ := hω.eq_pow_of_pow_eq_one (show (w/z)^p = 1 by
        rw [div_pow,hw,div_self (pow_ne_zero _ hz)])
      refine ⟨some ⟨i,hi⟩,?_⟩
      change v = V (z*ω^i) a
      rw [he,mul_div_cancel₀ _ hz,h]
  · rintro ⟨_|i,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z*ω^i.val,by rw [mul_pow,pow_right_comm,hω.pow_eq_one,one_pow,mul_one],rfl⟩

def Stable : Prop :=
  ∀ (σ : K ≃+* K) (p : ℕ), p.Prime → 2 < p →
  ∀ (z w : F) (a b : ℕ), z ≠ 0 → w ≠ 0 → 0 < a → 0 < b → p ∣ a → p ∣ b →
  σ (V z a) = V w b → ∀ v, Adj p z a v → Adj p w b (σ v)

lemma pnz {x : F} {n : ℕ} (hn : 0 < n) (h : x^n ≠ 0) : x ≠ 0 :=
  fun e => h (by rw [e,zero_pow hn.ne'])

lemma stable (H : HeckeLaw d0) : Stable := by
  intro σ p hp h2 z w a b hz hw ha hb hpa hpb he v hv
  obtain ⟨ω,hω⟩ := root_exists p (hp.odd_of_ne_two (by omega) |>.not_two_dvd_nat)
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hp.pos
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w hp.pos
  obtain ⟨a',rfl⟩ := hpa
  obtain ⟨b',rfl⟩ := hpb
  rw [mul_comm p a'] at he hv
  rw [mul_comm p b'] at he ⊢
  have hu := pnz hp.pos hz
  have ht := pnz hp.pos hw
  have ha' := Nat.pos_of_mul_pos_left ha
  have hb' := Nat.pos_of_mul_pos_left hb
  obtain ⟨i,rfl⟩ := (star_range hp hu hω _ _).mp hv
  apply (star_range hp ht hω _ _).mpr
  refine moments_determine (v := fun j => σ (ι (star p u ω a' j)))
    (w := fun j => ι (star p t ω b' j)) (σ.injective.comp (inj.comp (star_inj hp hu hω ha'))) ?_ i
  intro k
  obtain ⟨g,_,hg⟩ := star_moment H hp h2 hω k
  simp only [← map_pow σ,← map_sum σ]
  rw [hg u a' ha',hg t b' hb']
  refine (eval_post σ.toRingHom _ _).trans ?_
  exact congrArg (fun x : K => Polynomial.aeval x g) he

def Movable : Prop := ∀ (p a : ℕ), p.Prime → 2 < p → 0 < a → p ∣ a →
  ∃ τ : K ≃+* K, τ (V 1 a) = V 1 a ∧ τ (V 1 (a*p)) ≠ V 1 (a*p)

lemma movable (H : HeckeLaw d0) : Movable := by
  intro p a hp h2 ha hd
  obtain ⟨ω,hω⟩ := root_exists p (hp.odd_of_ne_two (by omega) |>.not_two_dvd_nat)
  obtain ⟨a,rfl⟩ := hd
  rw [mul_comm p a]
  have ha' := Nat.pos_of_mul_pos_left ha
  have hpp := hp.pos
  have hm (k : ℕ) := star_moment H hp h2 hω k
  have hmo (k : ℕ) : ∃ g : Polynomial (ZMod 2), g.natDegree ≤ k ∧
      ∑ i, ι (star p 1 ω a i)^k = Polynomial.aeval (V 1 (a*p)) g := by
    obtain ⟨g,hg,he⟩ := hm k
    exact ⟨g,hg,by simpa only [one_pow] using he 1 a ha'⟩
  have hh := move_neighbor (star p 1 ω a) (star_inj hp one_ne_zero hω ha')
    (D 1 (a*p)) (by rw [← order_ne_zero_iff_constCoeff_eq_zero, D_order (by positivity) one_ne_zero];positivity)
    none (by
      simp only [star,one_pow,D_order (by positivity : 0 < a*p*p) one_ne_zero,
        D_order (by positivity : 0 < a*p) one_ne_zero]
      norm_cast
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith [Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos ha' hpp)]) (by decide))
    (by simp only [star,one_pow];exact D_ne (by positivity) one_ne_zero) hmo
  simpa only [star,one_pow] using hh
end OddGrid
end

/- 对每个素因子共轭一次旋转，使向上邻点移动，同时保持其余素因子对应的邻点。 -/
noncomputable section
namespace OddGrid
open PowerSeries

lemma turn {ξ : F} (hξ : ξ ≠ 0) : ∃ ρ : K ≃+* K, ∀ (z : F) (a : ℕ), 0 < a →
    ρ (V z a) = V (z*ξ^(3*a)) a := by
  let e : PS ≃+* PS :=
    { (PowerSeries.rescale ξ) with
      invFun := PowerSeries.rescale ξ⁻¹
      left_inv := by intro f; simp [rescale_rescale,hξ]
      right_inv := by intro f; simp [rescale_rescale,hξ] }
  let r : FractionRing PS ≃+* FractionRing PS := IsFractionRing.ringEquivOfRingEquiv e
  let ρ := IsAlgClosure.equivOfEquiv K K r
  have hr (f : PS) : ρ (ι f) = ι (rescale ξ f) := by
    rw [show ι = (algebraMap (FractionRing PS) K).comp (algebraMap PS (FractionRing PS))
      from IsScalarTower.algebraMap_eq PS (FractionRing PS) K,RingHom.comp_apply,RingHom.comp_apply,
      IsAlgClosure.equivOfEquiv_algebraMap,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  refine ⟨ρ,fun z a ha => ?_⟩
  rw [V,hr,V]
  apply congrArg ι
  ext n
  rw [coeff_rescale,D,coeff_mk,D,coeff_mk]
  split_ifs with h
  · rw [coeff_rescale,coeff_rescale,mul_pow,← pow_mul,Nat.mul_div_cancel' h];ring
  · rw [mul_zero]

lemma cop6 {h p : ℕ} (h6 : h.Coprime 6) (hp : p.Prime) (hd : p ∣ h) : 3 < p := by
  have h' := h6.of_dvd_left hd
  have hnd : ¬ p ∣ 6 := hp.coprime_iff_not_dvd.mp h'
  have := hp.two_le
  by_contra! hle
  interval_cases p <;> exact hnd (by decide)

def Oriented (h : ℕ) (σ : K ≃+* K) :=
  σ (V 1 h) = V 1 h ∧ ∀ p : ℕ, p.Prime → p ∣ h → σ (V 1 (h*p)) ≠ V 1 (h*p)

lemma opp {h p : ℕ} (H : Stable) (h6 : h.Coprime 6) (hh : 0 < h)
    (hp : p.Prime) (hd : p ∣ h) {σ : K ≃+* K} (he : σ (V 1 h) = V 1 h)
    (hne : σ (V 1 (h*p)) ≠ V 1 (h*p)) :
    ∃ w : F, w ≠ 0 ∧ σ (V 1 (h*p)) = V w (h/p) := by
  have ht := H σ p hp (by have := cop6 h6 hp hd;omega) 1 1 h h one_ne_zero one_ne_zero
    hh hh hd hd he (V 1 (h*p)) (Or.inl (by rw [one_pow]))
  rcases ht with h'|⟨w,hw,he⟩
  · exact (hne (by rwa [one_pow] at h')).elim
  exact ⟨w,pnz hp.pos (by rw [hw];exact one_ne_zero),he⟩

lemma orient (H : Stable) (M : Movable) {h : ℕ} (hh : 0 < h) (h6 : h.Coprime 6) :
    ∃ σ, Oriented h σ := by
  classical
  have h2 : ¬ 2 ∣ h := fun hd => by have := cop6 h6 Nat.prime_two hd;omega
  obtain ⟨ξ,hξ⟩ := root_exists h h2
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∣ h) →
      ∃ σ : K ≃+* K, σ (V 1 h) = V 1 h ∧ ∀ p ∈ s, σ (V 1 (h*p)) ≠ V 1 (h*p) by
    obtain ⟨σ,he,hs⟩ := this h.primeFactors fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp⟩
    exact ⟨σ,he,fun p hp hd => hs p (Nat.mem_primeFactors.mpr ⟨hp,hd,hh.ne'⟩)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨RingEquiv.refl _,rfl,by simp⟩
  | @insert p s hp0 ih =>
    intro hs
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    obtain ⟨σ,he,hσ⟩ := ih hs'
    obtain ⟨hp,hd⟩ := hs p (mem_insert_self _ _)
    by_cases ha : σ (V 1 (h*p)) = V 1 (h*p)
    · obtain ⟨τ,ht,ht'⟩ := M p h hp (by have := cop6 h6 hp hd;omega) hh hd
      let b := ∏ q ∈ s, q
      have hb : ¬ p ∣ b := by
        have ha : p.Coprime b := by
          apply Finset.prod_induction (fun n : ℕ => n) (fun n => p.Coprime n)
          · intro x y;exact Nat.Coprime.mul_right
          · exact Nat.coprime_one_right _
          · intro q hq
            exact (Nat.coprime_primes hp (hs' q hq).1).mpr (by rintro rfl;exact hp0 hq)
        exact hp.coprime_iff_not_dvd.mp ha
      obtain ⟨ρ,hr⟩ := turn (pow_ne_zero b (hξ.ne_zero hh.ne'))
      have hfix (z : F) (a : ℕ) (ha : 0 < a) (had : h ∣ b*(3*a)) : ρ (V z a) = V z a := by
        rw [hr z a ha,← pow_mul,(hξ.pow_eq_one_iff_dvd _).mpr had,mul_one]
      have hρ := hfix 1 h hh (by exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      have hρp : ρ (τ (V 1 (h*p))) ≠ τ (V 1 (h*p)) := by
        obtain ⟨w,hw,heq⟩ := opp H h6 hh hp hd ht ht'
        have hh' := Nat.div_pos (Nat.le_of_dvd hh hd) hp.pos
        rw [heq,hr _ _ hh']
        intro eq
        have hi := (D_inj hh' hh' (mul_ne_zero hw (pow_ne_zero _ (pow_ne_zero _ (hξ.ne_zero hh.ne')))) hw eq).2
        rw [← pow_mul] at hi
        have hdv := (hξ.pow_eq_one_iff_dvd _).mp ((mul_left_cancel₀ hw) (hi.trans (mul_one w).symm))
        have hdv' : p*(h/p) ∣ b*3*(h/p) := by
          rwa [Nat.mul_div_cancel' hd,mul_assoc]
        have hk := (Nat.dvd_of_mul_dvd_mul_right hh' hdv')
        exact (hp.dvd_mul.mp hk).elim hb fun h3 =>
          (not_le_of_gt (cop6 h6 hp hd)) (Nat.le_of_dvd (by decide) h3)
      have hρs (q : ℕ) (hq : q ∈ s) : ρ (τ (V 1 (h*q))) = τ (V 1 (h*q)) := by
        obtain ⟨hq',hdq⟩ := hs' q hq
        by_cases hf : τ (V 1 (h*q)) = V 1 (h*q)
        · rw [hf]
          exact hfix 1 _ (Nat.mul_pos hh hq'.pos)
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _)
        obtain ⟨w,_,heq⟩ := opp H h6 hh hq' hdq ht hf
        rw [heq]
        apply hfix w _ (Nat.div_pos (Nat.le_of_dvd hh hdq) hq'.pos)
        have hqb : q ∣ b := Finset.dvd_prod_of_mem id hq
        obtain ⟨u,hu⟩ := hqb
        exact ⟨u*3,by rw [hu];linear_combination u*3*(Nat.mul_div_cancel' hdq)⟩
      refine ⟨((τ.trans ρ).trans τ.symm).trans σ,?_,?_⟩
      · simp only [RingEquiv.trans_apply,ht,hρ,show τ.symm (V 1 h) = V 1 h from
          τ.symm_apply_eq.mpr ht.symm,he]
      · intro q hq
        simp only [RingEquiv.trans_apply]
        rcases mem_insert.mp hq with rfl|hq
        · intro e
          exact hρp (τ.symm_apply_eq.mp (σ.injective (e.trans ha.symm)))
        · rw [hρs q hq,τ.symm_apply_apply]
          exact hσ _ hq
    · refine ⟨σ,he,fun q hq => ?_⟩
      rcases mem_insert.mp hq with rfl|hq
      · exact ha
      · exact hσ _ hq
end OddGrid
end

/- 沿因子分解逐层控制像的阶。逆向追踪最高阶的像可以找到唯一达到上界的单位根。 -/
noncomputable section
namespace OddGrid
open PowerSeries

lemma path_bound (H : Stable) (σ : K ≃+* K) {d : ℕ} (hd : 0 < d) (h6 : d.Coprime 6)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {u z : F} (hu : u ≠ 0)
    (hσ : σ (V 1 (a*d)) = V u (b*d)) (hz : z^d = 1) :
    ∃ (l : ℕ) (w : F), 0 < l ∧ w ≠ 0 ∧ σ (V z a) = V w (b*l) ∧
      l ≤ d^2 ∧ (l = d^2 → w = u^d) := by
  induction d using Nat.strong_induction_on generalizing a b z with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst d
      simp only [pow_one] at hz
      subst z
      exact ⟨1,u,one_pos,hu,by simpa using hσ,by simp,by simp⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hp3 := cop6 h6 hp hpd
    obtain ⟨e,rfl⟩ := hpd
    have he := Nat.pos_of_mul_pos_left hd
    have hel : e < p*e := by nlinarith
    rw [← mul_assoc,← mul_assoc b] at hσ
    rw [pow_mul] at hz
    obtain ⟨l,w,hl,hw,hm,hl',hw'⟩ := ih e hel he (h6.of_dvd_left (dvd_mul_left _ _))
      (Nat.mul_pos ha hp.pos) (Nat.mul_pos hb hp.pos) hσ hz
    have hz0 := pnz he (show (z^p)^e ≠ 0 by rw [hz];exact one_ne_zero)
    have hs := H σ p hp (by omega) _ _ _ _ hz0 hw (Nat.mul_pos ha hp.pos)
      (Nat.mul_pos (Nat.mul_pos hb hp.pos) hl) (dvd_mul_left _ _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hm (V z a)
      (Or.inr ⟨z,rfl,by rw [Nat.mul_div_cancel _ hp.pos]⟩)
    rcases hs with h|⟨w',hw'',h⟩
    · refine ⟨p^2*l,w^p,by positivity,pow_ne_zero _ hw,?_,?_,?_⟩
      · rwa [show b*(p^2*l)=b*p*l*p by ring]
      · rw [mul_pow];exact Nat.mul_le_mul_left _ hl'
      · intro heq
        rw [mul_pow] at heq
        rw [hw' (Nat.eq_of_mul_eq_mul_left (by positivity) heq),← pow_mul,mul_comm e p]
    · refine ⟨l,w',hl,pnz hp.pos (by rwa [hw'']),?_,by nlinarith,?_⟩
      · rwa [show b*l = b*p*l/p by rw [mul_right_comm,Nat.mul_div_cancel _ hp.pos]]
      · intro h'
        nlinarith

lemma path_top (H : Stable) {σ : K ≃+* K} {h : ℕ} (hh : 0 < h) (h6 : h.Coprime 6)
    (ho : Oriented h σ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (heq : h = a*d) :
    ∃ z : F, z^d = 1 ∧ σ (V z a) = V 1 (h*d) := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst d; simp only [mul_one] at heq ⊢
      exact ⟨1,one_pow _,heq ▸ ho.1⟩
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hph : p ∣ h := dvd_trans hpd (heq ▸ dvd_mul_left _ _)
    have hp3 := cop6 h6 hp hph
    obtain ⟨e,rfl⟩ := hpd
    have he := Nat.pos_of_mul_pos_left hd
    have hel : e < p*e := by nlinarith
    have he6 : e.Coprime 6 := h6.of_dvd_left (by rw [heq];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    obtain ⟨w,hw,hw'⟩ := ih e hel (Nat.mul_pos ha hp.pos) he (by rwa [mul_assoc])
    have hw0 := pnz he (show w^e ≠ 0 by rw [hw];exact one_ne_zero)
    have hs := H σ.symm p hp (by omega) 1 w (h*e) (a*p) one_ne_zero hw0
      (Nat.mul_pos hh he) (Nat.mul_pos ha hp.pos) (dvd_mul_of_dvd_left hph _)
      (dvd_mul_left _ _) (σ.symm_apply_eq.mpr hw'.symm) (V 1 (h*(p*e)))
      (Or.inl (by rw [one_pow];congr 1;ring))
    rcases hs with ht|⟨z,hz,ht⟩
    · have ht' := (σ.symm_apply_eq.mp ht).symm
      obtain ⟨u,hu,hu'⟩ := opp H h6 hh hp hph ho.1 (ho.2 p hp hph)
      have hu'' : σ (V 1 (a*p*p*e)) = V u (a*e) := by
        rw [show a*p*p*e=h*p by rw [heq];ring,hu',show h/p=a*e by
          rw [show h=a*e*p by rw [heq];ring,Nat.mul_div_cancel _ hp.pos]]
      obtain ⟨l,t,hl,ht0,hm,hle,_⟩ := path_bound H σ he he6
        (Nat.mul_pos (Nat.mul_pos ha hp.pos) hp.pos) ha hu hu''
        (show (w^p)^e=1 by rw [pow_right_comm,hw,one_pow])
      have he' := (D_inj (Nat.mul_pos ha hl) (Nat.mul_pos hh hd) ht0 one_ne_zero
        (hm.symm.trans ht')).1
      rw [heq,mul_assoc] at he'
      have := Nat.eq_of_mul_eq_mul_left ha he'
      nlinarith
    · rw [Nat.mul_div_cancel _ hp.pos] at ht
      exact ⟨z,by rw [pow_mul,hz,hw],(σ.symm_apply_eq.mp ht).symm⟩

end OddGrid
end

/- 除以唯一的最高极点。若原和为零，则形式变量的倒数整于幂级数环，矛盾。 -/
noncomputable section
namespace OddGrid
open PowerSeries

lemma no_inverse : ¬ IsIntegral PS (ι X)⁻¹ := by
  intro hi
  let x := algebraMap PS (FractionRing PS) X
  have hx : (algebraMap (FractionRing PS) K) x⁻¹ = (ι X)⁻¹ := by
    rw [map_inv₀];congr 1
  rw [← hx,isIntegral_algebraMap_iff (algebraMap (FractionRing PS) K).injective] at hi
  obtain ⟨f,hf⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have h0 : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have he : (X:PS)*f = 1 := by
    apply IsFractionRing.injective PS (FractionRing PS)
    rw [map_mul,hf,map_one]; exact mul_inv_cancel₀ h0
  have := congrArg PowerSeries.constantCoeff he
  simp at this

lemma div_order {f g : PS} (hf : f ≠ 0) (hg : g ≠ 0) (h : f.order ≤ g.order) : f ∣ g := by
  have hu : IsUnit (divXPowOrder f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,
      Ne,PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff]
    exact hf
  have hle : f.order.toNat ≤ g.order.toNat := by
    apply ENat.natCast_le_natCast.mp
    rwa [ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hf),
      ENat.natCast_toNat_eq_self.mpr (order_eq_top.not.mpr hg)]
  have he : X ^ f.order.toNat * divXPowOrder f ∣ g :=
    dvd_trans (b := X ^ f.order.toNat)
      ⟨(↑hu.unit⁻¹:PS),by rw [mul_assoc,show divXPowOrder f * (↑hu.unit⁻¹:PS) = 1 from Units.mul_inv hu.unit,mul_one]⟩
      ((pow_dvd_pow X hle).trans (X_pow_order_dvd (φ:=g)))
  rwa [X_pow_order_mul_divXPowOrder] at he

lemma maximum_pole {h : ℕ} (hh : 0 < h) (y : Fin h → K) (j : Fin h)
    (ht : y j ^ (3*h) * V 1 (h^2)^h = 1)
    (hl : ∀ i, i ≠ j → ∃ (a : ℕ) (w : F), 0 < a ∧ a < h^2 ∧ w ≠ 0 ∧
      y i ^ (3*h) * V w a ^ h = 1) : ∑ i, y i ≠ 0 := by
  classical
  intro he
  have hy : y j ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : 3*h ≠ 0),zero_mul] at ht
    exact zero_ne_one ht
  have hx : ι X ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
  let A (i : Fin h) := y i / y j / ι X
  have hi (i : Fin h) (hne : i ≠ j) : IsIntegral PS (A i) := by
    obtain ⟨a,w,ha,ha',hw,hi⟩ := hl i hne
    have h0 := D_ne ha hw
    have ht0 := D_ne (by positivity : 0 < h^2) (one_ne_zero : (1:F) ≠ 0)
    have hd : (X:PS)^3 * D w a ∣ D 1 (h^2) := by
      apply div_order (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0) ht0
      rw [order_mul,order_X_pow,D_order ha hw,D_order (by positivity) one_ne_zero]
      norm_cast; omega
    obtain ⟨g,hg⟩ := hd
    apply IsIntegral.of_pow (show 0 < 3*h by positivity)
    have hv : V w a ≠ 0 := (map_ne_zero_iff _ inj).mpr h0
    have ht' : V 1 (h^2) = (ι X)^3 * V w a * ι g := by
      unfold V;rw [hg,map_mul,map_mul,map_pow]
    have hratio : A i ^ (3*h) = ι (g^h) := by
      unfold A
      rw [div_pow,div_pow,div_eq_mul_inv (y i ^ (3*h)),
        show (y j ^ (3*h))⁻¹ = V 1 (h^2)^h from inv_eq_of_mul_eq_one_right ht,
        ht',mul_pow,mul_pow,map_pow,pow_mul (ι X),show y i ^ (3*h) = (V w a ^ h)⁻¹ from (inv_eq_of_mul_eq_one_left hi).symm]
      field_simp
    rw [hratio]
    exact isIntegral_algebraMap
  have hh' : IsIntegral PS (∑ i ∈ univ.erase j, A i) :=
    IsIntegral.sum A fun i h => hi i (mem_erase.mp h).1
  have hs : ∑ i, A i = 0 := by simp [A,← Finset.sum_div,he]
  rw [← Finset.sum_erase_add _ _ (mem_univ j),show A j = (ι X)⁻¹ by
    unfold A;rw [div_self hy,one_div]] at hs
  exact no_inverse (eq_neg_of_add_eq_zero_right hs ▸ hh'.neg)
end OddGrid
end

/- 单位根筛选给出加权和。利用分拆生成函数的三次幂与 Δ 的关系，把它送到上述极点比较中。 -/
noncomputable section
namespace OddGrid
open PowerSeries

def summand (z : F) (r : ℕ) : K :=
  ι (PowerSeries.C (z^(24*r))⁻¹ * rescale z (toF P)) / ι X

lemma summand_pow (hc : P^3 * expand 3 (by decide) d0 = X^3)
    {h : ℕ} (_hh : 0 < h) {z : F} (hz : z^h = 1) (r : ℕ) :
    summand z r ^ (3*h) * V (z^3) 1 ^ h = 1 := by
  have h1 := congrArg (fun f => rescale z (toF f)) hc
  have he : rescale z (expand 3 (by decide) dF) = D (z^3) 1 := by
    rw [D_eq one_pos]
    ext n
    rw [coeff_rescale,coeff_expand,coeff_expand,coeff_rescale,mul_one,← pow_mul]
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · rw [mul_zero]
  have h2 : (rescale z (toF P))^3 * D (z^3) 1 = (PowerSeries.C z * X)^3 := by
    rw [← he]
    simpa only [map_mul,map_pow,toF,dF,PowerSeries.map_expand,PowerSeries.map_X,rescale_X] using h1
  have h3 : summand z r^3 * V (z^3) 1 = ι (PowerSeries.C ((z^(24*r))⁻¹^3*z^3)) := by
    have hx : ι X ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
    rw [summand,V,div_pow,div_mul_eq_mul_div,← map_pow,← map_mul,mul_pow, mul_assoc,h2,
      mul_pow,← mul_assoc,map_mul,map_pow,mul_div_cancel_right₀ _ (pow_ne_zero 3 hx)]
    simp only [map_mul,map_pow]
  rw [pow_mul,← mul_pow,h3,← map_pow,← map_pow,mul_pow,pow_right_comm ((z^(24*r))⁻¹) 3 h,inv_pow _ h,
    pow_right_comm z (24*r) h,pow_right_comm z 3 h,hz]
  simp

lemma summand_zero {h : ℕ} {ω : F} (hω : IsPrimitiveRoot ω h) (hh : 0 < h) (r : ℕ)
    (hn : ∀ m : ℕ, m ≡ 24*r [MOD h] → P.coeff m = 0) :
    ∑ i : Fin h, summand (ω^i.val) r = 0 := by
  have hn0 := hω.ne_zero hh.ne'
  simp only [summand,← Finset.sum_div,← map_sum]
  suffices ∑ i : Fin h, PowerSeries.C ((ω^i.val)^(24*r))⁻¹ * rescale (ω^i.val) (toF P) = 0 by
    rw [this,map_zero,zero_div]
  ext m
  rw [map_sum,map_zero]
  simp only [coeff_C_mul,coeff_rescale,toF,coeff_map,← mul_assoc,← sum_mul]
  by_cases hm : m ≡ 24*r [MOD h]
  · rw [hn m hm,map_zero,mul_zero]
  let u := (ω^(24*r))⁻¹ * ω^m
  have hu : u ≠ 1 := by
    intro he
    have hw := (inv_mul_eq_one₀ (pow_ne_zero (24*r) hn0)).mp he
    have hmod (a : ℕ) : ω^(a%h) = ω^a := by rw [hω.eq_orderOf,pow_mod_orderOf]
    exact hm (hω.pow_inj (Nat.mod_lt _ hh) (Nat.mod_lt _ hh)
      (by rw [hmod,hmod];first | exact hw | exact hw.symm))
  have hp : u^h = 1 := by
    unfold u
    rw [mul_pow,inv_pow,pow_right_comm ω (24*r) h,pow_right_comm ω m h,hω.pow_eq_one]
    simp
  rw [show ∑ i : Fin h, ((ω^i.val)^(24*r))⁻¹ * (ω^i.val)^m =
      ∑ i : Fin h, u^i.val from sum_congr rfl fun i _ => by
        unfold u;rw [mul_pow,inv_pow,pow_right_comm ω _ i.val,pow_right_comm ω m i.val],
    Fin.sum_univ_eq_sum_range fun i => u^i,geom_sum_eq hu,hp,sub_self,zero_div,zero_mul]

theorem all_classes (H : Stable) (M : Movable)
    (hc : P^3 * expand 3 (by decide) d0 = X^3) : AnyClass := by
  intro h hh h6 r
  by_contra! hn
  have h2 : ¬ 2 ∣ h := fun hd => by have := cop6 h6 Nat.prime_two hd;omega
  have h3 : Nat.Coprime 3 h := Nat.prime_three.coprime_iff_not_dvd.mpr fun hd =>
    by have := cop6 h6 Nat.prime_three hd;omega
  obtain ⟨ω,hω⟩ := root_exists h h2
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨σ,ho⟩ := orient H M hh h6
  let y (i : Fin h) := σ (summand (ω^i.val) r)
  have hy : ∑ i, y i = 0 := by
    unfold y
    rw [← map_sum,summand_zero hω hh r hn,map_zero]
  have hr (i : Fin h) : (ω^i.val)^h = 1 := by rw [pow_right_comm,hω.pow_eq_one,one_pow]
  have hpow (i : Fin h) : y i^(3*h) * σ (V ((ω^i.val)^3) 1)^h = 1 := by
    simpa only [y,map_mul,map_pow,map_one] using congrArg σ (summand_pow hc hh (hr i) r)
  obtain ⟨z,hz,hz'⟩ := path_top H hh h6 ho one_pos hh (one_mul h).symm
  have hw := hω.pow_of_coprime 3 h3
  obtain ⟨j,hj,he⟩ := hw.eq_pow_of_pow_eq_one hz
  let t : Fin h := ⟨j,hj⟩
  have ht : σ (V ((ω^t.val)^3) 1) = V 1 (h^2) := by
    rw [pow_right_comm,show (ω^3)^t.val=z from he,hz',sq]
  apply maximum_pole hh y t (by rw [← ht];exact hpow t) _ hy
  intro i hi
  obtain ⟨l,w,hl,hw0,heq,hle,he'⟩ := path_bound H σ hh h6 one_pos one_pos
    (one_ne_zero : (1:F) ≠ 0) (by simpa using ho.1)
    (show ((ω^i.val)^3)^h = 1 by rw [pow_right_comm,hr,one_pow])
  rw [one_mul] at heq
  refine ⟨l,w,hl,lt_of_le_of_ne hle ?_,hw0,by rw [← heq];exact hpow i⟩
  intro hel
  have hew : w=1 := by rw [he' hel,one_pow]
  rw [hew,hel,← ht] at heq
  have heq' := (D_inj one_pos one_pos (pow_ne_zero 3 (pow_ne_zero _ (hω.ne_zero hh.ne')))
    (pow_ne_zero 3 (pow_ne_zero _ (hω.ne_zero hh.ne'))) (σ.injective heq)).2
  rw [pow_right_comm ω i.val 3,pow_right_comm ω t.val 3] at heq'
  exact hi (Fin.ext (hw.pow_inj i.isLt t.isLt heq'))
end OddGrid
end

theorem OMA.solution : OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1.H2 := by
  intro b c₀ _ hb _ hc₀
  let t : ℕ := (b + 1) * (b * c₀)
  have ht : 0 < t := Nat.mul_pos (Nat.succ_pos b) (Nat.mul_pos hb hc₀)
  obtain ⟨u, hmod, hodd⟩ := OddGrid.exists_odd_modEq_of_inputs
    ScratchMod5.supply TraceProof.formula
    (OddGrid.order_bound (OddGrid.get_data eta_data))
    (OddGrid.seeds_of_any (OddGrid.all_classes (OddGrid.stable OddGrid.hecke_delta)
      (OddGrid.movable OddGrid.hecke_delta) OddGrid.cube_identity))
    b t ht
  have hbt : b < t := by
    dsimp [t]
    have hbc : 1 ≤ b * c₀ := Nat.mul_pos hb hc₀
    nlinarith
  have humod : u % t = b := by
    have h1 : u % t = b % t := hmod
    rw [h1, Nat.mod_eq_of_lt hbt]
  refine ⟨(b + 1) * (u / t), ?_⟩
  have hu_eq : b * (1 + c₀ * ((b + 1) * (u / t))) = u := by
    calc
      b * (1 + c₀ * ((b + 1) * (u / t))) = (b + 1) * (b * c₀) * (u / t) + b := by ring
      _ = t * (u / t) + u % t := by rw [humod]
      _ = u := Nat.div_add_mod u t
  rw [hu_eq]
  exact Nat.odd_iff.mp hodd
