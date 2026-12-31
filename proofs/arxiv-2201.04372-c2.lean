import OMAStatements.S_arxiv_2201_04372_c2
import Mathlib

-- Part 1
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

/-- The values of the diagonal form at an integer vector. -/
def V (n : ℕ) {r : ℕ} (a : Fin r → ℤ) (x : Fin r → ℤ) : ℤ := ∑ i, a i * x i ^ n

lemma eval_diag (n : ℕ) {r : ℕ} (a x : Fin r → ℤ) : eval x (diag n a) = V n a x := by
  simp [diag, V, map_sum]

/-- `t` is the `n`-th power of a nonzero `p`-adic number. -/
def Pw (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ℚ_[p]) : Prop := ∃ w : ℚ_[p], w ≠ 0 ∧ w ^ n = t

variable {p : ℕ} [hp : Fact p.Prime]

lemma Pw.mul {n : ℕ} {s t : ℚ_[p]} (hs : Pw p n s) (ht : Pw p n t) : Pw p n (s * t) := by
  obtain ⟨a, ha, rfl⟩ := hs
  obtain ⟨b, hb, rfl⟩ := ht
  exact ⟨a * b, mul_ne_zero ha hb, mul_pow a b n⟩

lemma Pw.inv {n : ℕ} {t : ℚ_[p]} (ht : Pw p n t) : Pw p n t⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := ht
  exact ⟨a⁻¹, inv_ne_zero ha, inv_pow a n⟩

lemma Pw.div {n : ℕ} {s t : ℚ_[p]} (hs : Pw p n s) (ht : Pw p n t) : Pw p n (s / t) := by
  rw [div_eq_mul_inv]; exact hs.mul ht.inv

lemma Pw.ne_zero {n : ℕ} {t : ℚ_[p]} (ht : Pw p n t) : t ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := ht
  exact pow_ne_zero _ ha

lemma pw_pow {n : ℕ} {w : ℚ_[p]} (hw : w ≠ 0) : Pw p n (w ^ n) := ⟨w, hw, rfl⟩

lemma pw_one (n : ℕ) : Pw p n 1 := ⟨1, one_ne_zero, one_pow n⟩

lemma p_ne_zero : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma pw_p_zpow (n : ℕ) (k : ℤ) : Pw p n ((p : ℚ_[p]) ^ ((n : ℤ) * k)) :=
  ⟨(p : ℚ_[p]) ^ k, zpow_ne_zero _ p_ne_zero, by rw [← zpow_natCast, ← zpow_mul, mul_comm]⟩

lemma pw_p_pow (n k : ℕ) : Pw p n ((p : ℚ_[p]) ^ (n * k)) :=
  ⟨(p : ℚ_[p]) ^ k, pow_ne_zero _ p_ne_zero, by rw [← pow_mul, mul_comm]⟩

/-- The `n`-th powers contain a ball around `1`. -/
lemma pw_nhd {n : ℕ} (hn : 0 < n) : ∃ δ > 0, ∀ t : ℚ_[p], ‖t - 1‖ < δ → Pw p n t := by
  have hm := (hasStrictDerivAt_pow n (1 : ℚ_[p])).map_nhds_eq (by
    simp only [one_pow, mul_one, ne_eq, Nat.cast_eq_zero]; omega)
  have h := Filter.image_mem_map (m := fun u : ℚ_[p] => u ^ n)
    (show {u : ℚ_[p] | u ≠ 0} ∈ 𝓝 1 from isOpen_ne.mem_nhds one_ne_zero)
  rw [hm, one_pow] at h
  obtain ⟨e, he, hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨e, he, fun t ht => ?_⟩
  obtain ⟨u, hu, hut⟩ := hh (by simpa [Metric.mem_ball, dist_eq_norm] using ht)
  exact ⟨u, hu, hut⟩

lemma V_smul (n : ℕ) {r : ℕ} (a x : Fin r → ℤ) (c : ℤ) :
    V n a (fun i => c * x i) = c ^ n * V n a x := by
  simp only [V, mul_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Density forces every class of nonzero numbers modulo `n`-th powers to be a quotient. -/
lemma classes_of_dense {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ)
    (hd : Dense (ratios p (diag n a))) (z : ℚ_[p]) (hz : z ≠ 0) :
    ∃ x y : Fin r → ℤ, V n a x ≠ 0 ∧ V n a y ≠ 0 ∧
      Pw p n ((V n a x : ℚ_[p]) / (z * (V n a y : ℚ_[p]))) := by
  obtain ⟨δ, hδ, hδ'⟩ := pw_nhd (p := p) hn
  have hU : IsOpen {t : ℚ_[p] | ‖t / z - 1‖ < δ} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨t, ⟨x, y, hx, hy, rfl⟩, ht⟩ :=
    hd.exists_mem_open hU ⟨z, by simp [div_self hz, hδ]⟩
  simp only [eval_diag] at hx hy ht
  refine ⟨x, y, hx, hy, ?_⟩
  have := hδ' _ ht
  rwa [div_div, mul_comm] at this

/-- The converse: if every nonzero class is met, the quotient set is dense. -/
lemma dense_of_classes' {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ)
    (h : ∀ z : ℚ_[p], z ≠ 0 → ∃ x y : Fin r → ℤ, V n a x ≠ 0 ∧ V n a y ≠ 0 ∧
      Pw p n ((V n a x : ℚ_[p]) / (z * (V n a y : ℚ_[p])))) :
    Dense (ratios p (diag n a)) := by
  have hcl : ∀ z : ℚ_[p], z ≠ 0 → z ∈ closure (ratios p (diag n a)) := by
    intro z hz
    obtain ⟨x, y, hx, hy, w, hw, hwz⟩ := h z hz
    set r0 : ℚ_[p] := (V n a x : ℚ_[p]) / (V n a y : ℚ_[p])
    have hy' : (V n a y : ℚ_[p]) ≠ 0 := by exact_mod_cast hy
    have hr0 : r0 = z * w ^ n := by
      rw [hwz]; simp only [r0]; field_simp
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont : Continuous fun t : ℚ_[p] => r0 * t ^ n := by fun_prop
    have hz' : r0 * (w⁻¹) ^ n = z := by
      rw [hr0, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw), mul_one]
    obtain ⟨η, hη, hη'⟩ := Metric.continuous_iff.mp hcont w⁻¹ ε hε
    have hwi : 0 < ‖w⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hw)
    obtain ⟨q, hq⟩ := Padic.rat_dense (p := p) w⁻¹ (lt_min hη hwi)
    have hq0 : (q : ℚ_[p]) ≠ 0 := by
      intro h0; rw [h0, sub_zero] at hq; exact lt_irrefl _ (hq.trans_le (min_le_right _ _))
    have hq0' : q ≠ 0 := by exact_mod_cast hq0
    refine ⟨r0 * (q : ℚ_[p]) ^ n, ?_, ?_⟩
    · refine ⟨fun i => q.num * x i, fun i => (q.den : ℤ) * y i, ?_, ?_, ?_⟩
      · rw [eval_diag, V_smul]
        exact mul_ne_zero (pow_ne_zero _ (Rat.num_ne_zero.mpr hq0')) hx
      · rw [eval_diag, V_smul]
        exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q.den_ne_zero)) hy
      · rw [eval_diag, eval_diag, V_smul, V_smul]
        have hd0 : ((q.den : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast q.den_ne_zero
        have hq' : (q : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) := by
          rw [Rat.cast_def]; push_cast; rfl
        simp only [r0]; push_cast; rw [hq']; field_simp
        simp only [Int.cast_natCast]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q.den_ne_zero))]
    · rw [← hz', dist_comm]
      exact hη' _ (by rw [dist_eq_norm, ← norm_neg]; simpa using hq.trans_le (min_le_left _ _))
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro t
  have hsub : ({0}ᶜ : Set ℚ_[p]) ⊆ closure (ratios p (diag n a)) := fun z hz => hcl z hz
  have := closure_mono hsub
  rw [closure_closure, (dense_compl_singleton (0 : ℚ_[p])).closure_eq] at this
  exact this (Set.mem_univ t)

/-- Density from integer targets: it suffices to meet the classes of `p ^ i * g`, `p ∤ g`. -/
lemma dense_of_classes {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ)
    (h : ∀ (i : ℕ) (g : ℤ), ¬ (p : ℤ) ∣ g → ∃ x y : Fin r → ℤ, V n a x ≠ 0 ∧ V n a y ≠ 0 ∧
      Pw p n ((V n a x : ℚ_[p]) / ((p : ℚ_[p]) ^ i * g * (V n a y : ℚ_[p])))) :
    Dense (ratios p (diag n a)) := by
  refine dense_of_classes' hn a fun z hz => ?_
  obtain ⟨δ, hδ, hδ'⟩ := pw_nhd (p := p) hn
  set k := z.valuation
  set u : ℚ_[p] := z * (p : ℚ_[p]) ^ (-k)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hz, neg_neg]
    rw [← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]; simp [k]
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hzu : z = (p : ℚ_[p]) ^ k * u := by
    simp only [u]; rw [mul_comm z, ← mul_assoc, ← zpow_add₀ p_ne_zero]; simp
  obtain ⟨g, hg⟩ : ∃ g : ℤ, ‖u - g‖ < min δ 1 := by
    let x0 : ℤ_[p] := ⟨u, hu.le⟩
    obtain ⟨g, hg⟩ := (PadicInt.denseRange_intCast (p := p)).exists_dist_lt x0
      (lt_min hδ one_pos)
    refine ⟨g, ?_⟩
    rw [dist_eq_norm, PadicInt.norm_def] at hg
    have e : ((x0 - (g : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = u - g := by
      rw [PadicInt.coe_sub, PadicInt.coe_intCast]
    rwa [e] at hg
  have hg1 : ‖(g : ℚ_[p])‖ = 1 := by
    have h1 : ‖u - g‖ < ‖u‖ := by rw [hu]; exact hg.trans_le (min_le_right _ _)
    have := Padic.norm_eq_of_norm_add_lt_left (p := p) (z1 := u) (z2 := -g)
      (by rwa [← sub_eq_add_neg])
    rw [norm_neg, hu] at this; exact this.symm
  have hg0 : (g : ℚ_[p]) ≠ 0 := by intro h0; rw [h0, norm_zero] at hg1; exact zero_ne_one hg1
  have hpg : ¬ (p : ℤ) ∣ g := by
    intro hd
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) g 1).mpr (by simpa using hd)
    rw [hg1] at this
    have h2 : (p : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 :=
      zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by norm_num)
    linarith
  have hug : Pw p n (u / g) := hδ' _ (by
    rw [show u / g - 1 = (u - g) / g by field_simp, norm_div, hg1, div_one]
    exact hg.trans_le (min_le_left _ _))
  obtain ⟨i, m, hki⟩ : ∃ (i : ℕ) (m : ℤ), k = (i : ℤ) + n * m := by
    have h0 : 0 ≤ k % n := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
    refine ⟨(k % n).toNat, k / n, ?_⟩
    rw [Int.toNat_of_nonneg h0]; have := Int.emod_add_ediv_mul k n; linarith
  obtain ⟨x, y, hx, hy, hxy⟩ := h i g hpg
  refine ⟨x, y, hx, hy, ?_⟩
  have hy' : (V n a y : ℚ_[p]) ≠ 0 := by exact_mod_cast hy
  have hpi : (p : ℚ_[p]) ^ ((n : ℤ) * m) ≠ 0 := zpow_ne_zero _ p_ne_zero
  have key : (V n a x : ℚ_[p]) / (z * V n a y) =
      (V n a x : ℚ_[p]) / ((p : ℚ_[p]) ^ i * g * V n a y) *
        ((u / g)⁻¹ * ((p : ℚ_[p]) ^ ((n : ℤ) * m))⁻¹) := by
    rw [hzu, hki, zpow_add₀ p_ne_zero, zpow_natCast]
    field_simp
  rw [key]
  exact hxy.mul (hug.inv.mul (pw_p_zpow n _).inv)

end OMA.P_arxiv_2201_04372_c2

-- Part 2
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_unit_int {B : ℤ} (hB : ¬ (p : ℤ) ∣ B) : ‖(B : ℤ_[p])‖ = 1 := by
  have h1 := PadicInt.norm_le_one (B : ℤ_[p])
  have h2 : ¬ ‖(B : ℤ_[p])‖ < 1 := by rwa [PadicInt.norm_int_lt_one_iff_dvd]
  push Not at h2; exact le_antisymm h1 h2

lemma norm_unit_int' {B : ℤ} (hB : ¬ (p : ℤ) ∣ B) : ‖(B : ℚ_[p])‖ = 1 := by
  have := norm_unit_int (p := p) hB
  rwa [PadicInt.norm_def, PadicInt.coe_intCast] at this

lemma norm_natCast_pv (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn), Padic.valuation_natCast]

/-- Hensel's lemma in the form used here. -/
lemma pw_of_hensel {n : ℕ} (hn : 0 < n) {A B X Y : ℤ} (hA : A ≠ 0) (hB : ¬ (p : ℤ) ∣ B)
    (hX : ¬ (p : ℤ) ∣ X) (hY : ¬ (p : ℤ) ∣ Y)
    (h : (p : ℤ) ^ (2 * padicValNat p n + 1) ∣ B * X ^ n - A * Y ^ n) :
    Pw p n ((A : ℚ_[p]) / B) := by
  set F : Polynomial ℤ_[p] := Polynomial.C (B : ℤ_[p]) * Polynomial.X ^ n -
    Polynomial.C ((A : ℤ_[p]) * (Y : ℤ_[p]) ^ n)
  have hF : F.aeval (X : ℤ_[p]) = ((B * X ^ n - A * Y ^ n : ℤ) : ℤ_[p]) := by
    simp [F]
  have hF' : F.derivative.aeval (X : ℤ_[p]) =
      (B : ℤ_[p]) * ((n : ℤ_[p]) * (X : ℤ_[p]) ^ (n - 1)) := by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow,
      Polynomial.derivative_C, sub_zero]
    simp; ring
  have hnv : ‖(n : ℤ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast]; exact norm_natCast_pv n hn.ne'
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hnorm : ‖F.aeval (X : ℤ_[p])‖ < ‖F.derivative.aeval (X : ℤ_[p])‖ ^ 2 := by
    rw [hF, hF', norm_mul, norm_mul, norm_pow, norm_unit_int hB, norm_unit_int hX, hnv,
      one_pow, mul_one, one_mul]
    have h1 := (PadicInt.norm_int_le_pow_iff_dvd (p := p)
      (k := B * X ^ n - A * Y ^ n) (n := 2 * padicValNat p n + 1)).mpr (by exact_mod_cast h)
    refine h1.trans_lt ?_
    rw [← zpow_natCast, ← zpow_mul]
    apply zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt)
    push_cast; omega
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  have hz' : (B : ℚ_[p]) * (z : ℚ_[p]) ^ n = A * (Y : ℚ_[p]) ^ n := by
    have : ((F.aeval z : ℤ_[p]) : ℚ_[p]) = 0 := by rw [hz]; rfl
    simp only [F, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_self, RingHom.id_apply, PadicInt.coe_sub, PadicInt.coe_mul,
      PadicInt.coe_pow, PadicInt.coe_intCast] at this
    linear_combination this
  have hY0 : (Y : ℚ_[p]) ≠ 0 := by
    intro h0; apply hY; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have hB0 : (B : ℚ_[p]) ≠ 0 := by
    intro h0; apply hB; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have hA0 : (A : ℚ_[p]) ≠ 0 := by exact_mod_cast hA
  refine ⟨(z : ℚ_[p]) / Y, ?_, ?_⟩
  · intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rw [h0, zero_pow hn.ne', mul_zero] at hz'
      exact mul_ne_zero hA0 (pow_ne_zero _ hY0) hz'.symm
    · exact hY0 h0
  · rw [div_pow]; field_simp; linear_combination hz'

/-- Hensel's lemma when `p` does not divide `n`. -/
lemma pw_of_res {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) {A B X Y : ℤ} (hA : A ≠ 0)
    (hB : ¬ (p : ℤ) ∣ B) (hX : ¬ (p : ℤ) ∣ X) (hY : ¬ (p : ℤ) ∣ Y)
    (h : (p : ℤ) ∣ B * X ^ n - A * Y ^ n) : Pw p n ((A : ℚ_[p]) / B) :=
  pw_of_hensel hn hA hB hX hY (by rw [padicValNat.eq_zero_of_not_dvd hpn]; simpa using h)

/-- The part of an integer prime to `p`. -/
def up (p : ℕ) (A : ℤ) : ℤ := A / (p : ℤ) ^ padicValInt p A

lemma up_spec (A : ℤ) : A = (p : ℤ) ^ padicValInt p A * up p A :=
  (Int.mul_ediv_cancel' (padicValInt_dvd A)).symm

lemma up_not_dvd {A : ℤ} (hA : A ≠ 0) : ¬ (p : ℤ) ∣ up p A := by
  intro h
  have : (p : ℤ) ^ (padicValInt p A + 1) ∣ A := by
    conv_rhs => rw [up_spec (p := p) A]
    rw [pow_succ]; exact mul_dvd_mul_left _ h
  rcases (padicValInt_dvd_iff _ A).mp this with h0 | h0
  · exact hA h0
  · omega

lemma up_ne_zero {A : ℤ} (hA : A ≠ 0) : up p A ≠ 0 := by
  intro h; apply up_not_dvd (p := p) hA; rw [h]; exact dvd_zero _

lemma pv_of_eq {A u : ℤ} (k : ℕ) (hu : ¬ (p : ℤ) ∣ u) (h : A = (p : ℤ) ^ k * u) :
    padicValInt p A = k := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  rw [h, padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) hu0,
    padicValInt.eq_zero_of_not_dvd hu, add_zero]
  simp [padicValInt]

lemma up_of_eq {A u : ℤ} (k : ℕ) (hu : ¬ (p : ℤ) ∣ u) (h : A = (p : ℤ) ^ k * u) :
    up p A = u := by
  have hk := pv_of_eq k hu h
  have := up_spec (p := p) A
  rw [hk] at this
  have hp0 : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  exact (mul_left_cancel₀ hp0 (this.symm.trans h))

lemma cast_up (A : ℤ) : (A : ℚ_[p]) = (p : ℚ_[p]) ^ padicValInt p A * (up p A : ℚ_[p]) := by
  conv_lhs => rw [up_spec (p := p) A]
  push_cast; rfl

/-- What a class relation between two integers says about valuations and residues. -/
lemma rnec {n : ℕ} {A B g : ℤ} {i : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hg : ¬ (p : ℤ) ∣ g)
    (h : Pw p n ((A : ℚ_[p]) / ((p : ℚ_[p]) ^ i * g * B))) :
    (∃ k : ℤ, (padicValInt p A : ℤ) = i + padicValInt p B + n * k) ∧
    ∃ s : ZMod p, s ≠ 0 ∧ ((up p A : ℤ) : ZMod p) = g * ((up p B : ℤ) : ZMod p) * s ^ n := by
  obtain ⟨w, hw, hwn⟩ := h
  have hA0 : (A : ℚ_[p]) ≠ 0 := by exact_mod_cast hA
  have hB0 : (B : ℚ_[p]) ≠ 0 := by exact_mod_cast hB
  have hg0 : g ≠ 0 := by rintro rfl; exact hg (dvd_zero _)
  have hg0' : (g : ℚ_[p]) ≠ 0 := by exact_mod_cast hg0
  have hpi : (p : ℚ_[p]) ^ i ≠ 0 := pow_ne_zero _ p_ne_zero
  have hAeq : (A : ℚ_[p]) = (p : ℚ_[p]) ^ i * g * B * w ^ n := by
    rw [hwn]; field_simp
  set k := w.valuation
  set u : ℚ_[p] := w * (p : ℚ_[p]) ^ (-k)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hw, neg_neg]
    rw [← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]; simp [k]
  have hwu : w = (p : ℚ_[p]) ^ k * u := by
    simp only [u]; rw [mul_comm w, ← mul_assoc, ← zpow_add₀ p_ne_zero]; simp
  have hval : (padicValInt p A : ℤ) = i + padicValInt p B + n * k := by
    have h1 := congrArg Padic.valuation hAeq
    rw [Padic.valuation_intCast, Padic.valuation_mul (by simp [hpi, hg0', hB0])
      (pow_ne_zero _ hw), Padic.valuation_mul (by simp [hpi, hg0']) hB0,
      Padic.valuation_mul hpi hg0', Padic.valuation_pow, Padic.valuation_pow,
      Padic.valuation_p, Padic.valuation_intCast, Padic.valuation_intCast,
      padicValInt.eq_zero_of_not_dvd hg] at h1
    rw [h1]; push_cast; ring
  refine ⟨⟨k, hval⟩, ?_⟩
  -- unit parts
  have hcA := cast_up (p := p) A
  have hcB := cast_up (p := p) B
  have hrel : ((up p A : ℤ) : ℚ_[p]) = g * (up p B : ℚ_[p]) * u ^ n := by
    have e1 : (p : ℚ_[p]) ^ (padicValInt p A) =
        (p : ℚ_[p]) ^ i * (p : ℚ_[p]) ^ (padicValInt p B) * ((p : ℚ_[p]) ^ k) ^ n := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ p_ne_zero, ← zpow_add₀ p_ne_zero, hval]
      congr 1; ring
    have hpA : (p : ℚ_[p]) ^ (padicValInt p A) ≠ 0 := pow_ne_zero _ p_ne_zero
    apply mul_left_cancel₀ hpA
    rw [← hcA, hAeq, hcB, hwu, e1, mul_pow]; ring
  set u' : ℤ_[p] := ⟨u, hu.le⟩
  have hZ : ((up p A : ℤ) : ℤ_[p]) = g * (up p B : ℤ_[p]) * u' ^ n := by
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast]
    exact hrel
  refine ⟨PadicInt.toZMod u', ?_, ?_⟩
  · intro h0
    have : u' ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod]; exact h0
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at this
    rw [PadicInt.norm_def] at this
    exact absurd hu (ne_of_lt this)
  · have := congrArg PadicInt.toZMod hZ
    simpa using this

/-- Valuations of quotients are dense modulo `n` when the quotient set is dense. -/
lemma vnec {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (hd : Dense (ratios p (diag n a))) (j : ℕ) :
    ∃ x y : Fin r → ℤ, V n a x ≠ 0 ∧ V n a y ≠ 0 ∧
      ∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = j + padicValInt p (V n a y) + n * k := by
  obtain ⟨x, y, hx, hy, h⟩ := classes_of_dense hn a hd ((p : ℚ_[p]) ^ j * ((1 : ℤ) : ℚ_[p]))
    (mul_ne_zero (pow_ne_zero _ p_ne_zero) (by simp))
  have h1 : ¬ (p : ℤ) ∣ 1 := by
    intro h1; have := Int.eq_one_of_dvd_one (by positivity) h1
    norm_cast at this; exact hp.out.ne_one this
  exact ⟨x, y, hx, hy, (rnec hx hy h1 h).1⟩

/-- Residues: the unit-class version. -/
lemma rnec_dense {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (hd : Dense (ratios p (diag n a)))
    (j : ℕ) (g : ℤ) (hg : ¬ (p : ℤ) ∣ g) :
    ∃ x y : Fin r → ℤ, V n a x ≠ 0 ∧ V n a y ≠ 0 ∧
      (∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = j + padicValInt p (V n a y) + n * k) ∧
      ∃ s : ZMod p, s ≠ 0 ∧
        ((up p (V n a x) : ℤ) : ZMod p) = g * ((up p (V n a y) : ℤ) : ZMod p) * s ^ n := by
  have hg0 : (g : ℚ_[p]) ≠ 0 := by
    have : g ≠ 0 := by rintro rfl; exact hg (dvd_zero _)
    exact_mod_cast this
  obtain ⟨x, y, hx, hy, h⟩ := classes_of_dense hn a hd ((p : ℚ_[p]) ^ j * (g : ℚ_[p]))
    (mul_ne_zero (pow_ne_zero _ p_ne_zero) hg0)
  exact ⟨x, y, hx, hy, rnec hx hy hg h⟩

/-- Transfer of density along a map of integer vectors that preserves values. -/
lemma dense_mono {n r k : ℕ} (a : Fin r → ℤ) (b : Fin k → ℤ)
    (f : (Fin k → ℤ) → (Fin r → ℤ)) (hf : ∀ x, V n a (f x) = V n b x)
    (h : Dense (ratios p (diag n b))) : Dense (ratios p (diag n a)) := by
  refine h.mono ?_
  rintro t ⟨x, y, hx, hy, rfl⟩
  refine ⟨f x, f y, ?_, ?_, ?_⟩ <;> simp only [eval_diag, hf] at * <;> assumption

/-- Density passes to a form with more variables. -/
lemma dense_sub {n r k : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (ι : Fin k → Fin r)
    (hι : Function.Injective ι) (h : Dense (ratios p (diag n (a ∘ ι)))) :
    Dense (ratios p (diag n a)) := by
  refine dense_mono a (a ∘ ι) (fun x => Function.extend ι x 0) (fun x => ?_) h
  simp only [V, Function.comp]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨ι, hι⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hι.extend_apply]
  · intro j _ hj
    have : ¬ ∃ i, ι i = j := by
      rintro ⟨i, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    rw [Function.extend_apply' _ _ _ this]; simp [zero_pow hn.ne']

/-- Density passes from a form with coefficients `a i * c i ^ n`. -/
lemma dense_scale {n r : ℕ} (a c : Fin r → ℤ)
    (h : Dense (ratios p (diag n (fun i => a i * c i ^ n)))) :
    Dense (ratios p (diag n a)) := by
  refine dense_mono a _ (fun x i => c i * x i) (fun x => ?_) h
  simp only [V, mul_pow]; refine Finset.sum_congr rfl fun i _ => by ring

/-- A simple zero on a line gives density. -/
lemma dense_of_simple_zero {n r : ℕ} (hn : 0 < n) (a u v : Fin r → ℤ) (t0 : ℚ_[p])
    (h0 : ∑ i, (a i : ℚ_[p]) * (t0 * u i + v i) ^ n = 0)
    (h1 : ∑ i, (a i : ℚ_[p]) * ((n : ℚ_[p]) * (t0 * u i + v i) ^ (n - 1) * (1 * (u i : ℚ_[p])))
      ≠ 0)
    (y0 : Fin r → ℤ) (hy0 : V n a y0 ≠ 0) : Dense (ratios p (diag n a)) := by
  set G : ℚ_[p] → ℚ_[p] := fun t => ∑ i, (a i : ℚ_[p]) * (t * u i + v i) ^ n
  have hG : HasStrictDerivAt G
      (∑ i, (a i : ℚ_[p]) * ((n : ℚ_[p]) * (t0 * u i + v i) ^ (n - 1) * (1 * (u i : ℚ_[p]))))
      t0 := by
    simp only [G]
    apply HasStrictDerivAt.fun_sum
    intro i _
    exact ((((hasStrictDerivAt_id t0).mul_const (u i : ℚ_[p])).add_const
      (v i : ℚ_[p])).pow n).const_mul (a i : ℚ_[p])
  have hmap := hG.map_nhds_eq h1
  have hGt0 : G t0 = 0 := h0
  rw [hGt0] at hmap
  have hGc : Continuous G := by simp only [G]; fun_prop
  have hS : G '' Set.univ ∈ 𝓝 (0 : ℚ_[p]) := by
    rw [← hmap]; exact Filter.image_mem_map Filter.univ_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨δ, hδ, hδ'⟩ := pw_nhd (p := p) hn
  refine dense_of_classes' hn a fun z hz => ?_
  have hy0' : (V n a y0 : ℚ_[p]) ≠ 0 := by exact_mod_cast hy0
  set c := z * (V n a y0 : ℚ_[p])
  have hc : c ≠ 0 := mul_ne_zero hz hy0'
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (norm_pos_iff.mpr hc)) hp1
  set e := c * (p : ℚ_[p]) ^ (n * K)
  have he : e ≠ 0 := mul_ne_zero hc (pow_ne_zero _ p_ne_zero)
  have hen : ‖e‖ < ε := by
    simp only [e, norm_mul, norm_pow, Padic.norm_p]
    have h1 : ((p : ℝ)⁻¹) ^ (n * K) ≤ ((p : ℝ)⁻¹) ^ K :=
      pow_le_pow_of_le_one (by positivity) hp1.le (Nat.le_mul_of_pos_left K hn)
    calc ‖c‖ * (p : ℝ)⁻¹ ^ (n * K) ≤ ‖c‖ * (p : ℝ)⁻¹ ^ K :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left hK (norm_pos_iff.mpr hc)
      _ = ε := by field_simp
  obtain ⟨t1, -, ht1⟩ := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hen)
  have hO : IsOpen (G ⁻¹' {t : ℚ_[p] | ‖t / e - 1‖ < δ}) :=
    (isOpen_lt (by fun_prop) continuous_const).preimage hGc
  obtain ⟨q, hq⟩ := (Padic.denseRange_ratCast (p := p)).exists_mem_open hO
    ⟨t1, by simp [ht1, div_self he, hδ]⟩
  have hβ := hδ' _ hq
  have hGq : G q ≠ 0 := by
    intro h0; apply hβ.ne_zero; simp [h0]
  set x : Fin r → ℤ := fun i => q.num * u i + (q.den : ℤ) * v i
  have hd0 : ((q.den : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hVx : (V n a x : ℚ_[p]) = ((q.den : ℤ) : ℚ_[p]) ^ n * G q := by
    simp only [V, x, G]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq' : (q : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) := by
      rw [Rat.cast_def]; push_cast; rfl
    rw [hq']
    have : ((q.num : ℚ_[p]) * u i + (q.den : ℚ_[p]) * v i) =
        (q.den : ℚ_[p]) * (((q.num : ℤ) : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) * u i + v i) := by
      push_cast; field_simp
    rw [this, mul_pow]; push_cast; ring
  refine ⟨x, y0, ?_, hy0, ?_⟩
  · intro h0
    have : (V n a x : ℚ_[p]) = 0 := by exact_mod_cast h0
    rw [hVx] at this
    exact mul_ne_zero (pow_ne_zero _ hd0) hGq this
  · rw [hVx]
    have : ((q.den : ℤ) : ℚ_[p]) ^ n * G q / (z * (V n a y0 : ℚ_[p])) =
        ((q.den : ℤ) : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ (n * K) * (G q / e) := by
      simp only [e, c]; field_simp
      rw [div_self (pow_ne_zero _ p_ne_zero)]
    rw [this]
    exact ((pw_pow hd0).mul (pw_p_pow n K)).mul hβ

end OMA.P_arxiv_2201_04372_c2

-- Part 3
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

variable {p : ℕ} [hp : Fact p.Prime]

/-- Cubes in `ZMod p`. -/
def Cube (x : ZMod p) : Prop := ∃ s : ZMod p, s ^ 3 = x

lemma Cube.mul {x y : ZMod p} (hx : Cube x) (hy : Cube y) : Cube (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, mul_pow a b 3⟩

lemma Cube.inv {x : ZMod p} (hx : Cube x) : Cube x⁻¹ := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a⁻¹, inv_pow a 3⟩

lemma cube_pow3 (s : ZMod p) : Cube (s ^ 3) := ⟨s, rfl⟩

lemma cube_neg_one : Cube (-1 : ZMod p) := ⟨-1, by ring⟩

lemma Cube.div {x y : ZMod p} (hx : Cube x) (hy : Cube y) : Cube (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv

/-- Every nonzero residue lies in one of the three classes `1, b, b ^ 2` times cubes. -/
lemma cube_cover {b x : ZMod p} (hb : b ≠ 0) (hbc : ¬ Cube b) (hx : x ≠ 0) :
    Cube x ∨ Cube (x * b) ∨ Cube (x * b ^ 2) := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hγ (Units.mk0 b hb))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hγ (Units.mk0 x hx))
  have cubeU : ∀ l : ℤ, (3 : ℤ) ∣ l → Cube ((γ ^ l : (ZMod p)ˣ) : ZMod p) := by
    rintro l ⟨l', rfl⟩
    refine ⟨((γ ^ l' : (ZMod p)ˣ) : ZMod p), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; push_cast; ring_nf
  have hk3 : ¬ (3 : ℤ) ∣ k := by
    intro h; apply hbc; have := cubeU k h; rwa [hk, Units.val_mk0] at this
  have hb' : b = ((γ ^ k : (ZMod p)ˣ) : ZMod p) := by rw [hk, Units.val_mk0]
  have hx' : x = ((γ ^ m : (ZMod p)ˣ) : ZMod p) := by rw [hm, Units.val_mk0]
  have e1 : x * b = ((γ ^ (m + k) : (ZMod p)ˣ) : ZMod p) := by
    rw [hx', hb', zpow_add, Units.val_mul]
  have e2 : x * b ^ 2 = ((γ ^ (m + 2 * k) : (ZMod p)ˣ) : ZMod p) := by
    rw [hx', hb', zpow_add, Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← zpow_mul]; push_cast; ring_nf
  have : (3 : ℤ) ∣ m ∨ (3 : ℤ) ∣ m + k ∨ (3 : ℤ) ∣ m + 2 * k := by
    simp only [Int.dvd_iff_emod_eq_zero] at hk3 ⊢
    have hk' : k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hm' : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hk' with hk' | hk' <;> rcases hm' with hm' | hm' | hm' <;> omega
  rcases this with h | h | h
  · left; rw [hx']; exact cubeU m h
  · right; left; rw [e1]; exact cubeU _ h
  · right; right; rw [e2]; exact cubeU _ h

/-- For `p = 1 mod 3` there is a nonzero non-cube. -/
lemma exists_noncube (h3 : p % 3 = 1) : ∃ g : ZMod p, g ≠ 0 ∧ ¬ Cube g := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf γ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨γ, Units.ne_zero γ, ?_⟩
  rintro ⟨s, hs⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact Units.ne_zero γ hs.symm
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp (hγ (Units.mk0 s hs0))
  have : γ ^ (3 * l - 1) = 1 := by
    have h1 : ((γ ^ l : (ZMod p)ˣ) : ZMod p) ^ 3 = γ := by rw [hl, Units.val_mk0, hs]
    have h2 : (γ ^ l) ^ 3 = γ := by ext; rw [Units.val_pow_eq_pow_val, h1]
    rw [zpow_sub, zpow_mul', zpow_ofNat, h2, zpow_one, mul_inv_cancel]
  rw [← orderOf_dvd_iff_zpow_eq_one, hord] at this
  have h4 : (3 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
    have : 3 ∣ p - 1 := by omega
    exact_mod_cast this
  have := dvd_trans h4 this
  omega

/-- The cyclotomic number `(1, 2)` of order three is positive. -/
lemma cyclo {b : ZMod p} (hb : b ≠ 0) (hbc : ¬ Cube b) :
    ∃ t : ZMod p, t ≠ 0 ∧ 1 + t ≠ 0 ∧ Cube (t * b ^ 2) ∧ Cube ((1 + t) * b) := by
  classical
  have hb2 : ¬ Cube (b ^ 2) := by
    intro h; apply hbc
    have : b = b ^ 3 / b ^ 2 := by field_simp
    rw [this]; exact (cube_pow3 b).div h
  have hb4 : ¬ Cube (b ^ 4) := by
    intro h; apply hbc
    have : b = b ^ 4 / b ^ 3 := by field_simp
    rw [this]; exact h.div (cube_pow3 b)
  have hA1 : ∀ t : ZMod p, Cube (t * b ^ 2) → 1 + t ≠ 0 := by
    intro t ht h0
    have : t = -1 := by linear_combination h0
    rw [this] at ht; apply hb2
    have : b ^ 2 = (-1) * (-1 * b ^ 2) := by ring
    rw [this]; exact cube_neg_one.mul ht
  by_contra hcon
  push Not at hcon
  -- hcon : ∀ t, t ≠ 0 → 1 + t ≠ 0 → Cube (t * b ^ 2) → ¬ Cube ((1 + t) * b)
  set C := Finset.univ.filter (fun s : ZMod p => s ≠ 0 ∧ Cube s)
  set A := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ Cube (t * b ^ 2))
  set B := Finset.univ.filter (fun s : ZMod p => s ≠ 0 ∧ Cube s ∧ s ≠ -1)
  have hCA : C.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun s => s * b) ?_ ?_
    · intro s hs
      simp only [C, A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢
      refine ⟨mul_ne_zero hs.1 hb, ?_⟩
      have : s * b * b ^ 2 = s * b ^ 3 := by ring
      rw [this]; exact hs.2.mul (cube_pow3 b)
    · intro s _ t _ h; exact mul_right_cancel₀ hb h
  have hBC : B.card < C.card := by
    apply Finset.card_lt_card
    refine ⟨fun s hs => ?_, fun h => ?_⟩
    · simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.1, hs.2.1⟩
    · have : (-1 : ZMod p) ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨neg_ne_zero.mpr one_ne_zero, cube_neg_one⟩
      have := h this
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2.2 rfl
  have hAB : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => if Cube (1 + t) then -1 - t else -1 - t⁻¹) ?_ ?_
    · intro t ht
      simp only [A, B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
      have h1 := hA1 t ht.2
      by_cases hc : Cube (1 + t)
      · rw [if_pos hc]
        refine ⟨?_, ?_, ?_⟩
        · intro h0; apply h1; linear_combination -h0
        · have : -1 - t = (-1) * (1 + t) := by ring
          rw [this]; exact cube_neg_one.mul hc
        · intro h0; apply ht.1; linear_combination -h0
      · rw [if_neg hc]
        have hc2 : Cube ((1 + t) * b ^ 2) := by
          rcases cube_cover hb hbc h1 with h | h | h
          · exact absurd h hc
          · exact absurd h (hcon t ht.1 h1 ht.2)
          · exact h
        have ht0 := ht.1
        refine ⟨?_, ?_, ?_⟩
        · intro h0; apply h1
          have : (1 + t) = -(-1 - t⁻¹) * t := by field_simp; ring
          rw [this, h0]; ring
        · have : -1 - t⁻¹ = (-1) * ((1 + t) * b ^ 2 / (t * b ^ 2)) := by field_simp; ring
          rw [this]; exact cube_neg_one.mul (hc2.div ht.2)
        · intro h0; have : t⁻¹ = 0 := by linear_combination -h0
          exact ht.1 (inv_eq_zero.mp this)
    · intro t1 ht1 t2 ht2 h
      simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht1 ht2
      simp only at h
      have cross : ∀ s1 s2 : ZMod p, s1 ≠ 0 ∧ Cube (s1 * b ^ 2) → s2 ≠ 0 ∧ Cube (s2 * b ^ 2) →
          s1 = s2⁻¹ → False := by
        intro s1 s2 h1 h2 he
        have := h2.1
        apply hb4
        have : b ^ 4 = (s1 * b ^ 2) * (s2 * b ^ 2) := by rw [he]; field_simp
        rw [this]; exact h1.2.mul h2.2
      by_cases c1 : Cube (1 + t1) <;> by_cases c2 : Cube (1 + t2) <;>
        simp only [c1, c2, if_true, if_false] at h
      · linear_combination -h
      · exact (cross t1 t2 ht1 ht2 (by linear_combination -h)).elim
      · exact (cross t2 t1 ht2 ht1 (by linear_combination h)).elim
      · have : t1⁻¹ = t2⁻¹ := by linear_combination -h
        exact inv_injective this
  omega

lemma zmod_lift (x : ZMod p) : ∃ X : ℤ, (X : ZMod p) = x :=
  ⟨(x.val : ℤ), by simp⟩

/-- A binary diagonal cubic with a non-cube coefficient ratio meets every class mod `p`. -/
lemma all_classes {u0 u1 : ℤ} (h0 : ¬ (p : ℤ) ∣ u0) (h1 : ¬ (p : ℤ) ∣ u1)
    (hb : ¬ Cube (((u1 : ℤ) : ZMod p) / ((u0 : ℤ) : ZMod p))) (T : ZMod p) (hT : T ≠ 0) :
    ∃ x y : ℤ, ∃ s : ZMod p, s ≠ 0 ∧ ((u0 * x ^ 3 + u1 * y ^ 3 : ℤ) : ZMod p) = T * s ^ 3 := by
  have hu0 : (u0 : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hu1 : (u1 : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set b : ZMod p := (u1 : ZMod p) / u0
  have hb0 : b ≠ 0 := div_ne_zero hu1 hu0
  have hTu : T / u0 ≠ 0 := div_ne_zero hT hu0
  rcases cube_cover hb0 hb hTu with hcT | hcT | hcT
  · -- x = 1, y = 0
    obtain ⟨c, hc⟩ := hcT
    have hc0 : c ≠ 0 := by rintro rfl; apply hTu; rw [← hc]; ring
    refine ⟨1, 0, c⁻¹, inv_ne_zero hc0, ?_⟩
    push_cast
    rw [inv_pow, hc]; field_simp; ring
  · -- x = 1, y from the cyclotomic number
    obtain ⟨t, ht0, ht1, ⟨c, hc⟩, ⟨d, hd⟩⟩ := cyclo hb0 hb
    obtain ⟨Y, hY⟩ := zmod_lift (p := p) (c / b)
    obtain ⟨e, he⟩ := hcT
    have hd0 : d ≠ 0 := by
      rintro rfl; apply mul_ne_zero ht1 hb0; rw [← hd]; ring
    have he0 : e ≠ 0 := by
      rintro rfl; apply mul_ne_zero hTu hb0; rw [← he]; ring
    have htc : t = b * (c / b) ^ 3 := by
      field_simp; linear_combination -hc
    refine ⟨1, Y, d / e, div_ne_zero hd0 he0, ?_⟩
    push_cast
    rw [hY]
    have hu1' : (u1 : ZMod p) = u0 * b := by simp only [b]; field_simp
    have hde : (d / e) ^ 3 = (1 + t) * b / (T / u0 * b) := by rw [div_pow, hd, he]
    rw [hde, hu1', show (u0 : ZMod p) * 1 + u0 * b * (c / b) ^ 3 = u0 * (1 + b * (c / b) ^ 3)
      by ring, ← htc]
    field_simp
  · -- x = 0, y = 1
    obtain ⟨c, hc⟩ := hcT
    have hc0 : c ≠ 0 := by
      rintro rfl; apply mul_ne_zero hTu (pow_ne_zero 2 hb0); rw [← hc]; ring
    refine ⟨0, 1, b / c, div_ne_zero hb0 hc0, ?_⟩
    push_cast
    rw [div_pow, hc]
    have hu1' : (u1 : ZMod p) = u0 * b := by simp only [b]; field_simp
    rw [hu1']; field_simp; ring

/-- Every residue is a cube when `p` is not `1 mod 3`. -/
lemma all_cubes (h3 : p % 3 ≠ 1) (x : ZMod p) : Cube x := by
  by_cases h : p = 3
  · subst h; exact ⟨x, ZMod.pow_card x⟩
  · have h2 : p % 3 = 2 := by
      have := hp.out.eq_one_or_self_of_dvd 3
      have h3' : p % 3 ≠ 0 := by
        intro h0
        rcases this (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega
      omega
    refine ⟨x ^ ((2 * p - 1) / 3), ?_⟩
    by_cases hx : x = 0
    · subst hx; rw [zero_pow (by have := hp.out.two_le; omega), zero_pow (by norm_num)]
    · rw [← pow_mul]
      have : (2 * p - 1) / 3 * 3 = 1 + 2 * (p - 1) := by have := hp.out.two_le; omega
      rw [this, pow_add, pow_one, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

end OMA.P_arxiv_2201_04372_c2

-- Part 4
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

variable {p : ℕ} [hp : Fact p.Prime]

lemma int_ne_zero_of_not_dvd {U : ℤ} (h : ¬ (p : ℤ) ∣ U) : U ≠ 0 := by
  rintro rfl; exact h (dvd_zero _)

lemma prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out

lemma not_dvd_mul {A B : ℤ} (hA : ¬ (p : ℤ) ∣ A) (hB : ¬ (p : ℤ) ∣ B) :
    ¬ (p : ℤ) ∣ A * B := by
  intro h; rcases (prime_int (p := p)).dvd_or_dvd h with h | h <;> contradiction

lemma not_dvd_pow {A : ℤ} (hA : ¬ (p : ℤ) ∣ A) (n : ℕ) : ¬ (p : ℤ) ∣ A ^ n := by
  intro h; exact hA ((prime_int (p := p)).dvd_of_dvd_pow h)

lemma not_dvd_one' : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.out.ne_one (by exact_mod_cast this)

lemma zmod_ne_zero {U : ℤ} (h : ¬ (p : ℤ) ∣ U) : ((U : ℤ) : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma not_dvd_of_zmod {U : ℤ} (h : ((U : ℤ) : ZMod p) ≠ 0) : ¬ (p : ℤ) ∣ U := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at h

lemma pv_ppow (k : ℕ) : padicValInt p ((p : ℤ) ^ k) = k :=
  pv_of_eq k not_dvd_one' (by ring)

/-- Sufficient condition for density: every target class is hit by a quotient of two values. -/
lemma dense_of_hits {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ)
    (h : ∀ (i : ℕ) (g : ℤ), ¬ (p : ℤ) ∣ g → ∃ (x y : Fin r → ℤ) (e f : ℕ) (U W X k : ℤ),
      V n a x = (p : ℤ) ^ e * U ∧ V n a y = (p : ℤ) ^ f * W ∧ ¬ (p : ℤ) ∣ U ∧
      ¬ (p : ℤ) ∣ W ∧ ¬ (p : ℤ) ∣ X ∧ (e : ℤ) = i + f + n * k ∧
      (p : ℤ) ^ (2 * padicValNat p n + 1) ∣ g * W * X ^ n - U) :
    Dense (ratios p (diag n a)) := by
  refine dense_of_classes hn a fun i g hg => ?_
  obtain ⟨x, y, e, f, U, W, X, k, hx, hy, hU, hW, hX, hk, hd⟩ := h i g hg
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [hx]; exact mul_ne_zero (pow_ne_zero _ hp0) (int_ne_zero_of_not_dvd hU)
  · rw [hy]; exact mul_ne_zero (pow_ne_zero _ hp0) (int_ne_zero_of_not_dvd hW)
  have hP := pw_of_hensel (p := p) hn (A := U) (B := g * W) (X := X) (Y := 1)
    (int_ne_zero_of_not_dvd hU) (not_dvd_mul hg hW) hX not_dvd_one' (by simpa using hd)
  have he : ((p : ℚ_[p]) ^ e) =
      (p : ℚ_[p]) ^ i * (p : ℚ_[p]) ^ f * (p : ℚ_[p]) ^ ((n : ℤ) * k) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ p_ne_zero,
      ← zpow_add₀ p_ne_zero, hk]
  have hg0 : (g : ℚ_[p]) ≠ 0 := by exact_mod_cast int_ne_zero_of_not_dvd hg
  have hW0 : (W : ℚ_[p]) ≠ 0 := by exact_mod_cast int_ne_zero_of_not_dvd hW
  have hpi : (p : ℚ_[p]) ^ i ≠ 0 := pow_ne_zero _ p_ne_zero
  have hpf : (p : ℚ_[p]) ^ f ≠ 0 := pow_ne_zero _ p_ne_zero
  rw [hx, hy]
  convert (pw_p_zpow (p := p) n k).mul hP using 1
  push_cast
  rw [he]
  field_simp

lemma res_dvd {n : ℕ} (hpn : ¬ p ∣ n) {U W g : ℤ} {c : ZMod p} (hc : c ≠ 0)
    (h : ((U : ℤ) : ZMod p) = g * W * c ^ n) :
    ∃ X : ℤ, ¬ (p : ℤ) ∣ X ∧ (p : ℤ) ^ (2 * padicValNat p n + 1) ∣ g * W * X ^ n - U := by
  obtain ⟨X, hX⟩ := zmod_lift (p := p) c
  refine ⟨X, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hX]; exact hc
  · rw [padicValNat.eq_zero_of_not_dvd hpn, mul_zero, zero_add, pow_one,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hX, h]; ring

/-- The same with the residue condition modulo `p`, when `p` does not divide `n`. -/
lemma dense_of_hits' {n r : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (a : Fin r → ℤ)
    (h : ∀ (i : ℕ) (g : ℤ), ¬ (p : ℤ) ∣ g → ∃ (x y : Fin r → ℤ) (e f : ℕ) (U W k : ℤ)
      (c : ZMod p), V n a x = (p : ℤ) ^ e * U ∧ V n a y = (p : ℤ) ^ f * W ∧
      ¬ (p : ℤ) ∣ U ∧ ¬ (p : ℤ) ∣ W ∧ (e : ℤ) = i + f + n * k ∧ c ≠ 0 ∧
      ((U : ℤ) : ZMod p) = g * W * c ^ n) :
    Dense (ratios p (diag n a)) := by
  refine dense_of_hits hn a fun i g hg => ?_
  obtain ⟨x, y, e, f, U, W, k, c, hx, hy, hU, hW, hk, hc, hr⟩ := h i g hg
  obtain ⟨X, hX, hd⟩ := res_dvd hpn hc hr
  exact ⟨x, y, e, f, U, W, X, k, hx, hy, hU, hW, hX, hk, hd⟩

lemma V_single {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (j : Fin r) :
    V n a (Pi.single j 1) = a j := by
  simp only [V]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_apply, hij, zero_pow hn.ne']
  · simp

/-- A point `x` with `x j = 0` and `-V(x) / a j` an `n`-th power gives a simple zero. -/
lemma dense_of_point {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (j : Fin r) (hj : a j ≠ 0)
    (x : Fin r → ℤ) (hxj : x j = 0) (h : Pw p n (-(V n a x : ℚ_[p]) / a j)) :
    Dense (ratios p (diag n a)) := by
  obtain ⟨w, hw, hwn⟩ := h
  have haj : (a j : ℚ_[p]) ≠ 0 := by exact_mod_cast hj
  refine dense_of_simple_zero hn a (Pi.single j 1) x w ?_ ?_ (Pi.single j 1)
    (by rw [V_single hn]; exact hj)
  · have key : ∀ i, (a i : ℚ_[p]) * (w * ((Pi.single j 1 : Fin r → ℤ) i : ℚ_[p]) +
        (x i : ℚ_[p])) ^ n =
        ((a i * x i ^ n : ℤ) : ℚ_[p]) + if j = i then (a j : ℚ_[p]) * w ^ n else 0 := by
      intro i
      by_cases hij : j = i
      · subst hij; simp [hxj, zero_pow hn.ne']
      · simp [Pi.single_apply, Ne.symm hij, hij]
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    have hsum : ∑ i, ((a i * x i ^ n : ℤ) : ℚ_[p]) = (V n a x : ℚ_[p]) := by simp [V]
    rw [hsum, hwn]
    field_simp
    ring
  · have key : ∀ i, (a i : ℚ_[p]) * ((n : ℚ_[p]) * (w * ((Pi.single j 1 : Fin r → ℤ) i : ℚ_[p]) +
        (x i : ℚ_[p])) ^ (n - 1) * (1 * ((Pi.single j 1 : Fin r → ℤ) i : ℚ_[p]))) =
        if j = i then (a j : ℚ_[p]) * ((n : ℚ_[p]) * w ^ (n - 1)) else 0 := by
      intro i
      by_cases hij : j = i
      · subst hij; simp [hxj]
      · simp [Pi.single_apply, Ne.symm hij, hij]
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    refine mul_ne_zero haj (mul_ne_zero ?_ (pow_ne_zero _ hw))
    exact_mod_cast hn.ne'

/-- If `-a j / a i` is an `n`-th power for two different indices, the form is dense. -/
lemma dense_of_root {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0) {i j : Fin r}
    (hij : i ≠ j) {w : ℚ_[p]} (hw : w ^ n * (a i : ℚ_[p]) = -(a j : ℚ_[p])) :
    Dense (ratios p (diag n a)) := by
  have haj : (a j : ℚ_[p]) ≠ 0 := by exact_mod_cast ha j
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne', zero_mul] at hw; exact haj (by linear_combination hw)
  refine dense_of_point hn a j (ha j) (Pi.single i 1) (by simp [Ne.symm hij]) ?_
  rw [V_single hn]
  refine ⟨w⁻¹, inv_ne_zero hw0, ?_⟩
  rw [inv_pow, eq_div_iff haj, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hw0)]
  linear_combination hw

/-- A value whose lowest term is a unit times `p ^ m`. -/
lemma val_split {A U B : ℤ} (m : ℕ) (hU : ¬ (p : ℤ) ∣ U) (hB : (p : ℤ) ^ (m + 1) ∣ B)
    (hA : A = (p : ℤ) ^ m * U + B) :
    padicValInt p A = m ∧ ((up p A : ℤ) : ZMod p) = ((U : ℤ) : ZMod p) := by
  obtain ⟨C, hC⟩ := hB
  have hU' : ¬ (p : ℤ) ∣ U + p * C := by
    intro h; exact hU ((dvd_add_left (dvd_mul_right (p : ℤ) C)).mp h)
  have hA' : A = (p : ℤ) ^ m * (U + p * C) := by rw [hA, hC]; ring
  refine ⟨pv_of_eq m hU' hA', ?_⟩
  rw [up_of_eq m hU' hA']; push_cast; simp

lemma pv_term {n : ℕ} {A X : ℤ} :
    A * X ^ n = (p : ℤ) ^ (padicValInt p A + n * padicValInt p X) * (up p A * up p X ^ n) := by
  conv_lhs => rw [up_spec (p := p) A, up_spec (p := p) X]
  ring

lemma up_term_not_dvd {n : ℕ} {A X : ℤ} (hA : A ≠ 0) (hX : X ≠ 0) :
    ¬ (p : ℤ) ∣ up p A * up p X ^ n :=
  not_dvd_mul (up_not_dvd hA) (not_dvd_pow (up_not_dvd hX) n)

lemma pv_term_val {n : ℕ} {A X : ℤ} (hA : A ≠ 0) (hX : X ≠ 0) :
    padicValInt p (A * X ^ n) = padicValInt p A + n * padicValInt p X :=
  pv_of_eq _ (up_term_not_dvd hA hX) pv_term

/-- If the coefficients have different valuations modulo `n`, the lowest term decides the class. -/
lemma dominant {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0)
    (hd : ∀ i j, i ≠ j → padicValInt p (a i) % n ≠ padicValInt p (a j) % n)
    (x : Fin r → ℤ) (hx : V n a x ≠ 0) :
    ∃ i, (∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = padicValInt p (a i) + n * k) ∧
      ∃ c : ZMod p, c ≠ 0 ∧
        ((up p (V n a x) : ℤ) : ZMod p) = ((up p (a i) : ℤ) : ZMod p) * c ^ n := by
  classical
  have hS : (Finset.univ.filter (fun i => x i ≠ 0)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
    apply hx; simp only [V]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i = 0 := by simpa using h0 (Finset.mem_univ i)
    simp [this, zero_pow hn.ne']
  obtain ⟨i0, hi0, hmin⟩ := (Finset.univ.filter (fun i => x i ≠ 0)).exists_min_image
    (fun i => padicValInt p (a i) + n * padicValInt p (x i)) hS
  have hx0 : x i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
  have hrest : (p : ℤ) ^ (padicValInt p (a i0) + n * padicValInt p (x i0) + 1) ∣
      ∑ i ∈ Finset.univ.erase i0, a i * x i ^ n := by
    refine Finset.dvd_sum fun i hi => ?_
    have hii : i ≠ i0 := Finset.ne_of_mem_erase hi
    by_cases hxi : x i = 0
    · simp [hxi, zero_pow hn.ne']
    have hle : padicValInt p (a i0) + n * padicValInt p (x i0) ≤
        padicValInt p (a i) + n * padicValInt p (x i) :=
      hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩)
    have hfi : padicValInt p (a i0) + n * padicValInt p (x i0) <
        padicValInt p (a i) + n * padicValInt p (x i) := by
      refine lt_of_le_of_ne hle fun heq => hd i i0 hii ?_
      have := congrArg (· % n) heq
      simp only [Nat.add_mul_mod_self_left] at this
      exact this.symm
    rw [pv_term (p := p)]
    exact (pow_dvd_pow _ hfi).mul_right _
  have hV : V n a x = (p : ℤ) ^ (padicValInt p (a i0) + n * padicValInt p (x i0)) *
      (up p (a i0) * up p (x i0) ^ n) + ∑ i ∈ Finset.univ.erase i0, a i * x i ^ n := by
    rw [← pv_term, V]
    exact (Finset.add_sum_erase _ (fun i => a i * x i ^ n) (Finset.mem_univ i0)).symm
  obtain ⟨h1, h2⟩ := val_split _ (up_term_not_dvd (ha i0) hx0) hrest hV
  refine ⟨i0, ⟨padicValInt p (x i0), ?_⟩, ((up p (x i0) : ℤ) : ZMod p),
    zmod_ne_zero (up_not_dvd hx0), ?_⟩
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring

lemma V_two {n : ℕ} (a x : Fin 2 → ℤ) : V n a x = a 0 * x 0 ^ n + a 1 * x 1 ^ n := by
  simp [V, Fin.sum_univ_two]

lemma V_three {n : ℕ} (a x : Fin 3 → ℤ) :
    V n a x = a 0 * x 0 ^ n + a 1 * x 1 ^ n + a 2 * x 2 ^ n := by
  simp [V, Fin.sum_univ_three]

/-- Values of a binary form whose coefficients have equal valuations modulo `n`. -/
lemma binary_val {n : ℕ} (hn : 0 < n) (a : Fin 2 → ℤ) (ha : ∀ i, a i ≠ 0) (κ : ℤ)
    (hκ : (padicValInt p (a 1) : ℤ) = padicValInt p (a 0) + n * κ)
    (x : Fin 2 → ℤ) (hx : V n a x ≠ 0) :
    (∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = padicValInt p (a 0) + n * k) ∨
    ∃ X Y : ℤ, ¬ (p : ℤ) ∣ X ∧ ¬ (p : ℤ) ∣ Y ∧
      up p (a 0) * X ^ n + up p (a 1) * Y ^ n ≠ 0 ∧
      ∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = padicValInt p (a 0) +
        padicValInt p (up p (a 0) * X ^ n + up p (a 1) * Y ^ n) + n * k := by
  have hV := V_two (n := n) a x
  by_cases h0 : x 0 = 0
  · left
    have hx1 : x 1 ≠ 0 := by intro h1; apply hx; rw [hV, h0, h1]; simp [zero_pow hn.ne']
    have : V n a x = a 1 * x 1 ^ n := by rw [hV, h0]; simp [zero_pow hn.ne']
    refine ⟨κ + padicValInt p (x 1), ?_⟩
    rw [this, pv_term_val (ha 1) hx1]
    push_cast; rw [hκ]; ring
  by_cases h1 : x 1 = 0
  · left
    have : V n a x = a 0 * x 0 ^ n := by rw [hV, h1]; simp [zero_pow hn.ne']
    refine ⟨padicValInt p (x 0), ?_⟩
    rw [this, pv_term_val (ha 0) h0]
    push_cast; ring
  rw [pv_term (p := p) (A := a 0), pv_term (p := p) (A := a 1)] at hV
  have hf : ((padicValInt p (a 1) + n * padicValInt p (x 1) : ℕ) : ℤ) =
      ((padicValInt p (a 0) + n * padicValInt p (x 0) : ℕ) : ℤ) +
        n * (κ + padicValInt p (x 1) - padicValInt p (x 0)) := by
    push_cast; rw [hκ]; ring
  rcases lt_trichotomy (padicValInt p (a 0) + n * padicValInt p (x 0))
    (padicValInt p (a 1) + n * padicValInt p (x 1)) with hlt | heq | hgt
  · left
    have := (val_split _ (up_term_not_dvd (ha 0) h0) ((pow_dvd_pow _ hlt).mul_right _) hV).1
    exact ⟨padicValInt p (x 0), by rw [this]; push_cast; ring⟩
  · right
    refine ⟨up p (x 0), up p (x 1), up_not_dvd h0, up_not_dvd h1, ?_, ?_⟩
    · intro hz; apply hx; rw [hV, ← heq, ← mul_add, hz, mul_zero]
    · have hz : up p (a 0) * up p (x 0) ^ n + up p (a 1) * up p (x 1) ^ n ≠ 0 := by
        intro hz; apply hx; rw [hV, ← heq, ← mul_add, hz, mul_zero]
      refine ⟨padicValInt p (x 0), ?_⟩
      rw [hV, ← heq, ← mul_add, padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
        hz, pv_ppow]
      push_cast; ring
  · left
    have hV' : V n a x = (p : ℤ) ^ (padicValInt p (a 1) + n * padicValInt p (x 1)) *
        (up p (a 1) * up p (x 1) ^ n) + (p : ℤ) ^ (padicValInt p (a 0) +
          n * padicValInt p (x 0)) * (up p (a 0) * up p (x 0) ^ n) := by rw [hV]; ring
    have := (val_split _ (up_term_not_dvd (ha 1) h1) ((pow_dvd_pow _ hgt).mul_right _) hV').1
    exact ⟨κ + padicValInt p (x 1), by rw [this]; push_cast; rw [hκ]; ring⟩

/-- Obstruction to density by valuations alone. -/
lemma not_dense_of_val {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (S : Set ℤ)
    (hS : ∀ x, V n a x ≠ 0 → ∃ s ∈ S, ∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = s + n * k)
    (j : ℕ) (hj : ∀ s ∈ S, ∀ s' ∈ S, ∀ k : ℤ, (j : ℤ) ≠ s - s' + n * k) :
    ¬ Dense (ratios p (diag n a)) := by
  intro hd
  obtain ⟨x, y, hx, hy, k, hk⟩ := vnec hn a hd j
  obtain ⟨s, hs, k1, h1⟩ := hS x hx
  obtain ⟨s', hs', k2, h2⟩ := hS y hy
  exact hj s hs s' hs' (k1 - k2 - k) (by linear_combination -hk + h1 - h2)

/-- Obstruction to density by the lowest term, for coefficients with different valuations. -/
lemma not_dense_of_dominant {n r : ℕ} (hn : 0 < n) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0)
    (hd : ∀ i j, i ≠ j → padicValInt p (a i) % n ≠ padicValInt p (a j) % n)
    (g : ℤ) (hg : ¬ (p : ℤ) ∣ g) (hgn : ∀ c : ZMod p, (g : ZMod p) ≠ c ^ n) :
    ¬ Dense (ratios p (diag n a)) := by
  intro hD
  obtain ⟨x, y, hx, hy, ⟨k, hk⟩, s, hs, hr⟩ := rnec_dense hn a hD 0 g hg
  obtain ⟨i, ⟨kx, hkx⟩, cx, hcx, hrx⟩ := dominant hn a ha hd x hx
  obtain ⟨i', ⟨ky, hky⟩, cy, hcy, hry⟩ := dominant hn a ha hd y hy
  have hii : i = i' := by
    by_contra hne
    apply hd i i' hne
    have : ((padicValInt p (a i) : ℤ)) % n = ((padicValInt p (a i') : ℤ)) % n := by
      have he : (padicValInt p (a i) : ℤ) = padicValInt p (a i') + n * (ky + k - kx) := by
        linear_combination -hkx + hk + hky
      rw [he, Int.add_mul_emod_self_left]
    exact_mod_cast this
  subst hii
  have hu : ((up p (a i) : ℤ) : ZMod p) ≠ 0 := zmod_ne_zero (up_not_dvd (ha i))
  apply hgn (cx / (cy * s))
  rw [hrx, hry] at hr
  have hcs : cy * s ≠ 0 := mul_ne_zero hcy hs
  rw [div_pow, eq_div_iff (pow_ne_zero _ hcs)]
  apply mul_left_cancel₀ hu
  linear_combination -hr

/-- From an `n`-th power ratio of unit parts to a root of `w ^ n * A = -B`. -/
lemma pw_ratio {n : ℕ} {A B : ℤ} (hA : A ≠ 0) (κ : ℤ)
    (hκ : (padicValInt p B : ℤ) = padicValInt p A + n * κ)
    (h : Pw p n (-(up p B : ℚ_[p]) / (up p A : ℚ_[p]))) :
    ∃ w : ℚ_[p], w ^ n * (A : ℚ_[p]) = -(B : ℚ_[p]) := by
  obtain ⟨w, _, hwn⟩ := h
  refine ⟨(p : ℚ_[p]) ^ κ * w, ?_⟩
  have hu : (up p A : ℚ_[p]) ≠ 0 := by exact_mod_cast up_ne_zero hA
  have hpB : (p : ℚ_[p]) ^ padicValInt p B =
      ((p : ℚ_[p]) ^ κ) ^ n * (p : ℚ_[p]) ^ padicValInt p A := by
    rw [← zpow_natCast, hκ, zpow_add₀ p_ne_zero, mul_comm (n : ℤ) κ, zpow_mul, zpow_natCast,
      zpow_natCast]
    ring
  rw [cast_up A, cast_up B, mul_pow, hwn, hpB]
  field_simp

end OMA.P_arxiv_2201_04372_c2

-- Part 5
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

variable {p : ℕ} [hp : Fact p.Prime]

lemma not_dvd_three (h3 : p ≠ 3) : ¬ p ∣ 3 := by
  intro h; exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)

lemma pw_ppow_div {n : ℕ} (e f : ℕ) (κ : ℤ) (h : (e : ℤ) = f + n * κ) :
    Pw p n ((p : ℚ_[p]) ^ e / (p : ℚ_[p]) ^ f) := by
  have : (p : ℚ_[p]) ^ e / (p : ℚ_[p]) ^ f = (p : ℚ_[p]) ^ ((n : ℤ) * κ) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ p_ne_zero, h]; congr 1; ring
  rw [this]; exact pw_p_zpow n κ

/-- A cube ratio of units modulo `p` is a cube ratio in `ℚ_p` (for `p ≠ 3`), with a sign. -/
lemma pw_neg_ratio_of_cube (h3 : p ≠ 3) {u0 u1 : ℤ} (h0 : ¬ (p : ℤ) ∣ u0) (h1 : ¬ (p : ℤ) ∣ u1)
    (hc : Cube (((u1 : ℤ) : ZMod p) / ((u0 : ℤ) : ZMod p))) :
    Pw p 3 (-(u1 : ℚ_[p]) / (u0 : ℚ_[p])) := by
  obtain ⟨s, hs⟩ := hc
  obtain ⟨X, hX⟩ := zmod_lift (p := p) (-s)
  have hu0 := zmod_ne_zero h0
  have hu1 := zmod_ne_zero h1
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hu1
    have : (0 : ZMod p) ^ 3 * ((u0 : ℤ) : ZMod p) = ((u1 : ℤ) : ZMod p) := by
      rw [hs]; field_simp
    rw [← this]; ring
  have hX0 : ¬ (p : ℤ) ∣ X := not_dvd_of_zmod (by rw [hX]; exact neg_ne_zero.mpr hs0)
  have := pw_of_res (p := p) (n := 3) (by norm_num) (not_dvd_three h3) (A := -u1) (B := u0)
    (X := X) (Y := 1) (neg_ne_zero.mpr (int_ne_zero_of_not_dvd h1)) h0 hX0 not_dvd_one' ?_
  · push_cast at this; exact this
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hX, show (-s) ^ 3 = -(s ^ 3) by ring, hs]
    field_simp
    ring

/-- A root of `w ^ 3 * B0 = -B1` from a cube ratio of the unit parts. -/
lemma root_of_cube (h3 : p ≠ 3) {B0 B1 : ℤ} (h0 : B0 ≠ 0) (h1 : B1 ≠ 0)
    (hv : padicValInt p B0 % 3 = padicValInt p B1 % 3)
    (hc : Cube (((up p B1 : ℤ) : ZMod p) / ((up p B0 : ℤ) : ZMod p))) :
    ∃ w : ℚ_[p], w ^ 3 * (B0 : ℚ_[p]) = -(B1 : ℚ_[p]) :=
  pw_ratio h0 (((padicValInt p B1 : ℤ) - padicValInt p B0) / 3) (by omega)
    (pw_neg_ratio_of_cube h3 (up_not_dvd h0) (up_not_dvd h1) hc)

lemma V3_e0 {n : ℕ} (hn : 0 < n) (b : Fin 3 → ℤ) : V n b ![1, 0, 0] = b 0 := by
  simp [V_three, zero_pow hn.ne']

lemma V3_e2 {n : ℕ} (hn : 0 < n) (b : Fin 3 → ℤ) : V n b ![0, 0, 1] = b 2 := by
  simp [V_three, zero_pow hn.ne']

lemma V2_e0 {n : ℕ} (hn : 0 < n) (b : Fin 2 → ℤ) : V n b ![1, 0] = b 0 := by
  simp [V_two, zero_pow hn.ne']

lemma V2_e1 {n : ℕ} (hn : 0 < n) (b : Fin 2 → ℤ) : V n b ![0, 1] = b 1 := by
  simp [V_two, zero_pow hn.ne']

/-- Ternary diagonal cubics with two valuations equal modulo `3` are dense, for `p ≠ 3`. -/
lemma suff_three (h3 : p ≠ 3) (b : Fin 3 → ℤ) (hb : ∀ i, b i ≠ 0)
    (h01 : padicValInt p (b 0) % 3 = padicValInt p (b 1) % 3) :
    Dense (ratios p (diag 3 b)) := by
  have hp3 := not_dvd_three (p := p) h3
  have hu : ∀ i, ¬ (p : ℤ) ∣ up p (b i) := fun i => up_not_dvd (hb i)
  have hspec : ∀ i, b i = (p : ℤ) ^ padicValInt p (b i) * up p (b i) := fun i => up_spec _
  by_cases hc : ∃ w : ℚ_[p], w ^ 3 * (b 0 : ℚ_[p]) = -(b 1 : ℚ_[p])
  · obtain ⟨w, hw⟩ := hc
    exact dense_of_root (by norm_num) b hb (i := 0) (j := 1) (by decide) hw
  have hnc : ¬ Cube (((up p (b 1) : ℤ) : ZMod p) / ((up p (b 0) : ℤ) : ZMod p)) := fun hcube =>
    hc (root_of_cube h3 (hb 0) (hb 1) h01 hcube)
  have hpq : (p : ℚ_[p]) ≠ 0 := p_ne_zero
  set e0 := padicValInt p (b 0) with he0
  set e1 := padicValInt p (b 1) with he1
  set e2 := padicValInt p (b 2) with he2
  set u0 := up p (b 0) with hu0
  set u1 := up p (b 1) with hu1
  set u2 := up p (b 2) with hu2
  have hbin : ∀ X Y : ℤ, V 3 b ![(p : ℤ) ^ (e1 / 3) * X, (p : ℤ) ^ (e0 / 3) * Y, 0] =
      (p : ℤ) ^ (e0 + 3 * (e1 / 3)) * (u0 * X ^ 3 + u1 * Y ^ 3) := by
    intro X Y
    have h1 : (p : ℤ) ^ e0 * ((p : ℤ) ^ (e1 / 3)) ^ 3 = (p : ℤ) ^ (e0 + 3 * (e1 / 3)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : (p : ℤ) ^ e1 * ((p : ℤ) ^ (e0 / 3)) ^ 3 = (p : ℤ) ^ (e0 + 3 * (e1 / 3)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [V_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hspec 0, hspec 1]
    linear_combination (u0 * X ^ 3) * h1 + (u1 * Y ^ 3) * h2
  have hbinhit : ∀ T : ZMod p, T ≠ 0 → ∃ (X Y : ℤ) (s : ZMod p), s ≠ 0 ∧
      ¬ (p : ℤ) ∣ (u0 * X ^ 3 + u1 * Y ^ 3) ∧
      ((u0 * X ^ 3 + u1 * Y ^ 3 : ℤ) : ZMod p) = T * s ^ 3 := by
    intro T hT
    obtain ⟨X, Y, s, hs, hXY⟩ := all_classes (hu 0) (hu 1) hnc T hT
    refine ⟨X, Y, s, hs, not_dvd_of_zmod ?_, hXY⟩
    rw [hXY]; exact mul_ne_zero hT (pow_ne_zero _ hs)
  have hu2q : (u2 : ℚ_[p]) ≠ 0 := by exact_mod_cast int_ne_zero_of_not_dvd (hu 2)
  by_cases h02 : e2 % 3 = e0 % 3
  · obtain ⟨X, Y, s, hs, hnd, hXY⟩ :=
      hbinhit (-((u2 : ℤ) : ZMod p)) (neg_ne_zero.mpr (zmod_ne_zero (hu 2)))
    have hb2 := hbin X Y
    generalize hS : u0 * X ^ 3 + u1 * Y ^ 3 = S at hnd hXY hb2
    refine dense_of_point (by norm_num) b 2 (hb 2)
      ![(p : ℤ) ^ (e1 / 3) * X, (p : ℤ) ^ (e0 / 3) * Y, 0] (by simp) ?_
    rw [hb2]
    have hP : Pw p 3 (-(S : ℚ_[p]) / (u2 : ℚ_[p])) := by
      obtain ⟨Z, hZ⟩ := zmod_lift (p := p) s
      have := pw_of_res (p := p) (n := 3) (by norm_num) hp3 (A := -S) (B := u2) (X := Z)
        (Y := 1) (neg_ne_zero.mpr (int_ne_zero_of_not_dvd hnd)) (hu 2)
        (not_dvd_of_zmod (by rw [hZ]; exact hs)) not_dvd_one' ?_
      · push_cast at this; exact this
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hZ, hXY]; ring
    have hK : Pw p 3 ((p : ℚ_[p]) ^ (e0 + 3 * (e1 / 3)) / (p : ℚ_[p]) ^ e2) :=
      pw_ppow_div _ _ ((((e0 + 3 * (e1 / 3) : ℕ) : ℤ) - e2) / 3) (by push_cast; omega)
    convert hK.mul hP using 1
    rw [show (b 2 : ℤ) = (p : ℤ) ^ e2 * u2 from hspec 2]; push_cast; field_simp
  · refine dense_of_hits' (by norm_num) hp3 b fun i g hg => ?_
    have hg0 := zmod_ne_zero hg
    have hy0 : V 3 b ![1, 0, 0] = (p : ℤ) ^ e0 * u0 := by rw [V3_e0 (by norm_num)]; exact hspec 0
    have hy2 : V 3 b ![0, 0, 1] = (p : ℤ) ^ e2 * u2 := by rw [V3_e2 (by norm_num)]; exact hspec 2
    have hsplit : i % 3 = 0 ∨ (i + (e0 + 3 * (e1 / 3))) % 3 = e2 % 3 ∨
        (i + e2) % 3 = (e0 + 3 * (e1 / 3)) % 3 := by
      have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      have : e0 % 3 = 0 ∨ e0 % 3 = 1 ∨ e0 % 3 = 2 := by omega
      have : e2 % 3 = 0 ∨ e2 % 3 = 1 ∨ e2 % 3 = 2 := by omega
      omega
    rcases hsplit with hi | hi | hi
    · obtain ⟨X, Y, s, hs, hnd, hXY⟩ := hbinhit ((g : ZMod p) * (u0 : ZMod p))
        (mul_ne_zero hg0 (zmod_ne_zero (hu 0)))
      refine ⟨_, _, _, _, _, _, ((((e0 + 3 * (e1 / 3) : ℕ) : ℤ) - i - e0) / 3), s,
        hbin X Y, hy0, hnd, hu 0, by push_cast; omega, hs, hXY⟩
    · obtain ⟨X, Y, s, hs, hnd, hXY⟩ := hbinhit ((u2 : ZMod p) * (g : ZMod p)⁻¹)
        (mul_ne_zero (zmod_ne_zero (hu 2)) (inv_ne_zero hg0))
      refine ⟨_, _, _, _, _, _, (((e2 : ℤ) - i - ((e0 + 3 * (e1 / 3) : ℕ) : ℤ)) / 3), s⁻¹,
        hy2, hbin X Y, hu 2, hnd, by push_cast; omega, inv_ne_zero hs, ?_⟩
      rw [hXY]; field_simp
    · obtain ⟨X, Y, s, hs, hnd, hXY⟩ := hbinhit ((g : ZMod p) * (u2 : ZMod p))
        (mul_ne_zero hg0 (zmod_ne_zero (hu 2)))
      refine ⟨_, _, _, _, _, _, ((((e0 + 3 * (e1 / 3) : ℕ) : ℤ) - i - e2) / 3), s,
        hbin X Y, hy2, hnd, hu 2, by push_cast; omega, hs, hXY⟩

/-- Binary diagonal cubics are dense when every unit is a cube, `p ≠ 3`. -/
lemma suff_two (h3 : p % 3 ≠ 1) (h3' : p ≠ 3) (b : Fin 2 → ℤ) (hb : ∀ i, b i ≠ 0) :
    Dense (ratios p (diag 3 b)) := by
  have hp3 := not_dvd_three (p := p) h3'
  have hu : ∀ i, ¬ (p : ℤ) ∣ up p (b i) := fun i => up_not_dvd (hb i)
  have hspec : ∀ i, b i = (p : ℤ) ^ padicValInt p (b i) * up p (b i) := fun i => up_spec _
  by_cases h01 : padicValInt p (b 0) % 3 = padicValInt p (b 1) % 3
  · obtain ⟨w, hw⟩ := root_of_cube h3' (hb 0) (hb 1) h01 (all_cubes h3 _)
    exact dense_of_root (by norm_num) b hb (i := 0) (j := 1) (by decide) hw
  refine dense_of_hits' (by norm_num) hp3 b fun i g hg => ?_
  have hres : ∀ U W : ℤ, ¬ (p : ℤ) ∣ U → ¬ (p : ℤ) ∣ W →
      ∃ c : ZMod p, c ≠ 0 ∧ ((U : ℤ) : ZMod p) = g * W * c ^ 3 := by
    intro U W hU hW
    obtain ⟨c, hc⟩ := all_cubes h3 (((U : ℤ) : ZMod p) / (g * W))
    have hg0 := zmod_ne_zero hg
    have hW0 := zmod_ne_zero hW
    have hU0 := zmod_ne_zero hU
    refine ⟨c, ?_, ?_⟩
    · rintro rfl
      apply hU0
      have : (0 : ZMod p) ^ 3 * (g * W) = ((U : ℤ) : ZMod p) := by rw [hc]; field_simp
      rw [← this]; ring
    · rw [hc]; field_simp
  have hx0 : V 3 b ![1, 0] = (p : ℤ) ^ padicValInt p (b 0) * up p (b 0) := by
    rw [V2_e0 (by norm_num)]; exact hspec 0
  have hx1 : V 3 b ![0, 1] = (p : ℤ) ^ padicValInt p (b 1) * up p (b 1) := by
    rw [V2_e1 (by norm_num)]; exact hspec 1
  have hsplit : i % 3 = 0 ∨ (i + padicValInt p (b 0)) % 3 = padicValInt p (b 1) % 3 ∨
      (i + padicValInt p (b 1)) % 3 = padicValInt p (b 0) % 3 := by
    have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have : padicValInt p (b 0) % 3 = 0 ∨ padicValInt p (b 0) % 3 = 1 ∨
      padicValInt p (b 0) % 3 = 2 := by omega
    have : padicValInt p (b 1) % 3 = 0 ∨ padicValInt p (b 1) % 3 = 1 ∨
      padicValInt p (b 1) % 3 = 2 := by omega
    omega
  rcases hsplit with hi | hi | hi
  · obtain ⟨c, hc, hcr⟩ := hres _ _ (hu 0) (hu 0)
    exact ⟨_, _, _, _, _, _, -((i : ℤ) / 3), c, hx0, hx0, hu 0, hu 0, by omega, hc, hcr⟩
  · obtain ⟨c, hc, hcr⟩ := hres _ _ (hu 1) (hu 0)
    exact ⟨_, _, _, _, _, _, (((padicValInt p (b 1) : ℕ) : ℤ) - i - padicValInt p (b 0)) / 3,
      c, hx1, hx0, hu 1, hu 0, by omega, hc, hcr⟩
  · obtain ⟨c, hc, hcr⟩ := hres _ _ (hu 0) (hu 1)
    exact ⟨_, _, _, _, _, _, (((padicValInt p (b 0) : ℕ) : ℤ) - i - padicValInt p (b 1)) / 3,
      c, hx0, hx1, hu 0, hu 1, by omega, hc, hcr⟩

/-- For `p ≡ 1 mod 3`, coefficients with pairwise different valuations modulo `3` miss a class. -/
lemma nec_dom3 (h3 : p % 3 = 1) {r : ℕ} (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0)
    (hd : ∀ i j, i ≠ j → padicValInt p (a i) % 3 ≠ padicValInt p (a j) % 3) :
    ¬ Dense (ratios p (diag 3 a)) := by
  obtain ⟨g0, hg0, hnc⟩ := exists_noncube (p := p) h3
  obtain ⟨G, hG⟩ := zmod_lift (p := p) g0
  refine not_dense_of_dominant (by norm_num) a ha hd G
    (not_dvd_of_zmod (by rw [hG]; exact hg0)) fun c hc => hnc ⟨c, ?_⟩
  rw [← hG, hc]

/-- For `p ≡ 1 mod 3`, a binary diagonal cubic without a root of `w ^ 3 * b0 = -b1` is not dense. -/
lemma nec_two (h3 : p % 3 = 1) (b : Fin 2 → ℤ) (hb : ∀ i, b i ≠ 0)
    (hno : ¬ ∃ w : ℚ_[p], w ^ 3 * (b 0 : ℚ_[p]) = -(b 1 : ℚ_[p])) :
    ¬ Dense (ratios p (diag 3 b)) := by
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at h3
  by_cases h01 : padicValInt p (b 0) % 3 = padicValInt p (b 1) % 3
  · refine not_dense_of_val (by norm_num) b {(padicValInt p (b 0) : ℤ)} (fun x hx => ?_) 1
      (by intro s hs s' hs' k; simp only [Set.mem_singleton_iff] at hs hs'; subst hs hs'; omega)
    rcases binary_val (p := p) (by norm_num) b hb (((padicValInt p (b 1) : ℤ) - padicValInt p (b 0)) / 3)
      (by omega) x hx with ⟨k, hk⟩ | ⟨X, Y, hX, hY, hS, k, hk⟩
    · exact ⟨_, rfl, k, hk⟩
    · refine ⟨_, rfl, k, ?_⟩
      have hnd : ¬ (p : ℤ) ∣ up p (b 0) * X ^ 3 + up p (b 1) * Y ^ 3 := by
        intro hd
        apply hno
        refine pw_ratio (hb 0) (((padicValInt p (b 1) : ℤ) - padicValInt p (b 0)) / 3)
          (by omega) ?_
        have := pw_of_res (p := p) (n := 3) (by norm_num) (not_dvd_three hp3)
          (A := -up p (b 1)) (B := up p (b 0)) (X := X) (Y := Y)
          (neg_ne_zero.mpr (up_ne_zero (hb 1))) (up_not_dvd (hb 0)) hX hY
          (by convert hd using 1; ring)
        push_cast at this; exact this
      rw [hk, padicValInt.eq_zero_of_not_dvd hnd]; push_cast; ring
  · refine nec_dom3 h3 b hb fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

end OMA.P_arxiv_2201_04372_c2

-- Part 6
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

lemma unit_sq {W : ℤ} (hW : ¬ (3 : ℤ) ∣ W) : ∃ q, W ^ 2 = 1 + 3 * q := by
  obtain ⟨k, hk | hk⟩ : ∃ k, W = 3 * k + 1 ∨ W = 3 * k + 2 := ⟨W / 3, by omega⟩
  · exact ⟨3 * k ^ 2 + 2 * k, by subst hk; ring⟩
  · exact ⟨3 * k ^ 2 + 4 * k + 1, by subst hk; ring⟩

lemma cube_sub (t : ℤ) : ∃ s, t ^ 3 - t = 3 * s := by
  obtain ⟨k, hk | hk | hk⟩ : ∃ k, t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := ⟨t / 3, by omega⟩
  · exact ⟨9 * k ^ 3 - k, by subst hk; ring⟩
  · exact ⟨9 * k ^ 3 + 9 * k ^ 2 + 2 * k, by subst hk; ring⟩
  · exact ⟨9 * k ^ 3 + 18 * k ^ 2 + 11 * k + 2, by subst hk; ring⟩

lemma not_dvd3_mul {A B : ℤ} (hA : ¬ (3 : ℤ) ∣ A) (hB : ¬ (3 : ℤ) ∣ B) : ¬ (3 : ℤ) ∣ A * B := by
  intro h; rcases Int.prime_three.dvd_or_dvd h with h | h <;> contradiction

/-- Units congruent to `±W` modulo `9` are `W` times a cube modulo `27`. -/
lemma cube27 {U W : ℤ} (hW : ¬ (3 : ℤ) ∣ W) (h : (9 : ℤ) ∣ U - W ∨ (9 : ℤ) ∣ U + W) :
    ∃ X : ℤ, ¬ (3 : ℤ) ∣ X ∧ (27 : ℤ) ∣ W * X ^ 3 - U := by
  obtain ⟨q, hq⟩ := unit_sq hW
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨1 + 3 * (m * W), by omega, m * q + m ^ 2 * W ^ 3 + m ^ 3 * W ^ 4, ?_⟩
    linear_combination 9 * m * hq - hm
  · refine ⟨3 * (m * W) - 1, by omega, m * q - m ^ 2 * W ^ 3 + m ^ 3 * W ^ 4, ?_⟩
    linear_combination 9 * m * hq - hm

/-- A linear congruence modulo `9` with a sign. -/
lemma lin9 {m u c d : ℤ} (hm : ¬ (3 : ℤ) ∣ m) (hu : ¬ (3 : ℤ) ∣ u) (hc : ¬ (3 : ℤ) ∣ c)
    (hd : ¬ (3 : ℤ) ∣ d) :
    ∃ t : ℤ, (9 : ℤ) ∣ d * (m + 3 * t * u) - c ∨ (9 : ℤ) ∣ d * (m + 3 * t * u) + c := by
  have hdm := not_dvd3_mul hd hm
  obtain ⟨q, hq⟩ := unit_sq (not_dvd3_mul hu hd)
  have hs : (3 : ℤ) ∣ c - d * m ∨ (3 : ℤ) ∣ c + d * m := by
    generalize d * m = D at hdm ⊢
    have : c % 3 = 1 ∨ c % 3 = 2 := by omega
    have : D % 3 = 1 ∨ D % 3 = 2 := by omega
    omega
  rcases hs with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * u * d, Or.inl ⟨k * q, by linear_combination 3 * k * hq - hk⟩⟩
  · exact ⟨-(k * u * d), Or.inr ⟨-(k * q), by linear_combination hk - 3 * k * hq⟩⟩

variable {p : ℕ} [hp : Fact p.Prime]

/-- Density test at `p = 3`, with residues modulo `9` up to sign. -/
lemma dense_of_hits3 (h3 : p = 3) {r : ℕ} (a : Fin r → ℤ)
    (h : ∀ (i : ℕ) (g : ℤ), ¬ (3 : ℤ) ∣ g → ∃ (x y : Fin r → ℤ) (e f : ℕ) (U W k : ℤ),
      V 3 a x = (3 : ℤ) ^ e * U ∧ V 3 a y = (3 : ℤ) ^ f * W ∧ ¬ (3 : ℤ) ∣ U ∧
      ¬ (3 : ℤ) ∣ W ∧ (e : ℤ) = i + f + 3 * k ∧
      ((9 : ℤ) ∣ U - g * W ∨ (9 : ℤ) ∣ U + g * W)) :
    Dense (ratios p (diag 3 a)) := by
  subst h3
  refine dense_of_hits (by norm_num) a fun i g hg => ?_
  have hg' : ¬ (3 : ℤ) ∣ g := by simpa using hg
  obtain ⟨x, y, e, f, U, W, k, hx, hy, hU, hW, hk, hc⟩ := h i g hg'
  obtain ⟨X, hX, hd⟩ := cube27 (U := U) (W := g * W) (not_dvd3_mul hg' hW) hc
  refine ⟨x, y, e, f, U, W, X, k, by push_cast; exact hx, by push_cast; exact hy,
    by push_cast; exact hU, by push_cast; exact hW, by push_cast; exact hX, by push_cast; exact hk,
    ?_⟩
  rw [padicValNat_self]
  push_cast
  norm_num
  exact hd

lemma spec3 (A : ℤ) : A = (3 : ℤ) ^ padicValInt 3 A * up 3 A := by
  have := up_spec (p := 3) A; push_cast at this; exact this

lemma up3_not_dvd {A : ℤ} (hA : A ≠ 0) : ¬ (3 : ℤ) ∣ up 3 A := by
  have := up_not_dvd (p := 3) hA; push_cast at this; exact this

lemma split3 (i : ℕ) : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega

/-- At `p = 3`, binary diagonal cubics with valuations equal modulo `3` are dense. -/
lemma p3_eq (h3 : p = 3) (b : Fin 2 → ℤ) (hb : ∀ i, b i ≠ 0)
    (h01 : padicValInt p (b 0) % 3 = padicValInt p (b 1) % 3) :
    Dense (ratios p (diag 3 b)) := by
  subst h3
  have hu : ∀ i, ¬ (3 : ℤ) ∣ up 3 (b i) := fun i => up3_not_dvd (hb i)
  have hspec : ∀ i, b i = (3 : ℤ) ^ padicValInt 3 (b i) * up 3 (b i) := fun i => spec3 _
  by_cases hr : (9 : ℤ) ∣ -up 3 (b 1) - up 3 (b 0) ∨ (9 : ℤ) ∣ -up 3 (b 1) + up 3 (b 0)
  · obtain ⟨X, hX, hd⟩ := cube27 (U := -up 3 (b 1)) (W := up 3 (b 0)) (hu 0) hr
    have hP := pw_of_hensel (p := 3) (n := 3) (by norm_num) (A := -up 3 (b 1)) (B := up 3 (b 0))
      (X := X) (Y := 1) (neg_ne_zero.mpr (up_ne_zero (hb 1))) (up_not_dvd (hb 0))
      (by push_cast; exact hX) not_dvd_one' (by rw [padicValNat_self]; push_cast; simpa using hd)
    obtain ⟨w, hw⟩ := pw_ratio (p := 3) (n := 3) (B := b 1) (hb 0)
      (((padicValInt 3 (b 1) : ℤ) - padicValInt 3 (b 0)) / 3) (by omega)
      (by push_cast at hP; exact hP)
    exact dense_of_root (by norm_num) b hb (i := 0) (j := 1) (by decide) hw
  push Not at hr
  set e0 := padicValInt 3 (b 0) with he0
  set e1 := padicValInt 3 (b 1) with he1
  set u0 := up 3 (b 0) with hu0
  set u1 := up 3 (b 1) with hu1
  obtain ⟨σ, hσ3, m, hm, hm3⟩ : ∃ σ : ℤ, σ ^ 3 = σ ∧ ∃ m, u0 + σ * u1 = 3 * m ∧
      ¬ (3 : ℤ) ∣ m := by
    have h0 := hu 0
    have h1 := hu 1
    have : (3 : ℤ) ∣ u0 + u1 ∨ (3 : ℤ) ∣ u0 - u1 := by
      have : u0 % 3 = 1 ∨ u0 % 3 = 2 := by omega
      have : u1 % 3 = 1 ∨ u1 % 3 = 2 := by omega
      omega
    rcases this with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨1, by norm_num, m, by linarith, by omega⟩
    · exact ⟨-1, by norm_num, m, by linarith, by omega⟩
  have h1 : (3 : ℤ) ^ e0 * ((3 : ℤ) ^ (e1 / 3)) ^ 3 = (3 : ℤ) ^ (e0 + 3 * (e1 / 3)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h2 : (3 : ℤ) ^ e1 * ((3 : ℤ) ^ (e0 / 3)) ^ 3 = (3 : ℤ) ^ (e0 + 3 * (e1 / 3)) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hP : V 3 b ![(3 : ℤ) ^ (e1 / 3), 0] = (3 : ℤ) ^ (e0 + 3 * (e1 / 3)) * u0 := by
    rw [V_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hspec 0]
    linear_combination u0 * h1
  have hQ : ∀ t : ℤ, V 3 b ![(3 : ℤ) ^ (e1 / 3) * (1 + 3 * t), σ * (3 : ℤ) ^ (e0 / 3)] =
      (3 : ℤ) ^ (e0 + 3 * (e1 / 3) + 1) * (m + 3 * (t * u0) + 9 * (u0 * (t ^ 2 + t ^ 3))) := by
    intro t
    rw [V_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hspec 0, hspec 1, pow_succ]
    linear_combination (u0 * (1 + 3 * t) ^ 3) * h1 + (u1 * σ ^ 3) * h2 +
      (3 : ℤ) ^ (e0 + 3 * (e1 / 3)) * hm + ((3 : ℤ) ^ (e0 + 3 * (e1 / 3)) * u1) * hσ3
  have hUt : ∀ t : ℤ, ¬ (3 : ℤ) ∣ m + 3 * (t * u0) + 9 * (u0 * (t ^ 2 + t ^ 3)) := by
    intro t; omega
  refine dense_of_hits3 rfl b fun i g hg => ?_
  rcases split3 i with hi | hi | hi
  · obtain ⟨t, ht⟩ := lin9 (d := 1) hm3 (hu 0) (not_dvd3_mul hg hm3) (by norm_num)
    refine ⟨_, _, _, _, _, _, -((i : ℤ) / 3), hQ t, hQ 0, hUt t, hUt 0, by push_cast; omega, ?_⟩
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j + u0 * (t ^ 2 + t ^ 3), by linear_combination hj⟩
    · exact Or.inr ⟨j + u0 * (t ^ 2 + t ^ 3), by linear_combination hj⟩
  · obtain ⟨t, ht⟩ := lin9 (d := 1) hm3 (hu 0) (not_dvd3_mul hg (hu 0)) (by norm_num)
    refine ⟨_, _, _, _, _, _, (1 - (i : ℤ)) / 3, hQ t, hP, hUt t, hu 0, by push_cast; omega, ?_⟩
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j + u0 * (t ^ 2 + t ^ 3), by linear_combination hj⟩
    · exact Or.inr ⟨j + u0 * (t ^ 2 + t ^ 3), by linear_combination hj⟩
  · obtain ⟨t, ht⟩ := lin9 (d := g) hm3 (hu 0) (hu 0) hg
    refine ⟨_, _, _, _, _, _, (-1 - (i : ℤ)) / 3, hP, hQ t, hu 0, hUt t, by push_cast; omega, ?_⟩
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨-j - g * u0 * (t ^ 2 + t ^ 3), by linear_combination -hj⟩
    · exact Or.inr ⟨j + g * u0 * (t ^ 2 + t ^ 3), by linear_combination hj⟩

/-- At `p = 3`, binary diagonal cubics with `v(b1) ≡ v(b0) + 1 mod 3` are dense. -/
lemma p3_gap (h3 : p = 3) (b : Fin 2 → ℤ) (hb : ∀ i, b i ≠ 0)
    (h01 : padicValInt p (b 1) % 3 = (padicValInt p (b 0) + 1) % 3) :
    Dense (ratios p (diag 3 b)) := by
  subst h3
  have hu : ∀ i, ¬ (3 : ℤ) ∣ up 3 (b i) := fun i => up3_not_dvd (hb i)
  have hspec : ∀ i, b i = (3 : ℤ) ^ padicValInt 3 (b i) * up 3 (b i) := fun i => spec3 _
  set e0 := padicValInt 3 (b 0) with he0
  set e1 := padicValInt 3 (b 1) with he1
  set u0 := up 3 (b 0) with hu0
  set u1 := up 3 (b 1) with hu1
  have h1 : (3 : ℤ) ^ e0 * ((3 : ℤ) ^ e1) ^ 3 = (3 : ℤ) ^ (e0 + 3 * e1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have h2 : (3 : ℤ) ^ e1 * ((3 : ℤ) ^ ((e0 + 2 * e1 + 1) / 3)) ^ 3 =
      (3 : ℤ) ^ (e0 + 3 * e1) * 3 := by
    rw [← pow_mul, ← pow_add, ← pow_succ]; congr 1; omega
  have hP : V 3 b ![(3 : ℤ) ^ e1, 0] = (3 : ℤ) ^ (e0 + 3 * e1) * u0 := by
    rw [V_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hspec 0]
    linear_combination u0 * h1
  have hR : V 3 b ![0, (3 : ℤ) ^ ((e0 + 2 * e1 + 1) / 3)] = (3 : ℤ) ^ (e0 + 3 * e1 + 1) * u1 := by
    rw [V_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hspec 1, pow_succ]
    linear_combination u1 * h2
  have hM : ∀ t : ℤ, V 3 b ![(3 : ℤ) ^ e1, t * (3 : ℤ) ^ ((e0 + 2 * e1 + 1) / 3)] =
      (3 : ℤ) ^ (e0 + 3 * e1) * (u0 + 3 * (t ^ 3 * u1)) := by
    intro t
    rw [V_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [hspec 0, hspec 1]
    linear_combination u0 * h1 + (u1 * t ^ 3) * h2
  have hMt : ∀ t : ℤ, ¬ (3 : ℤ) ∣ u0 + 3 * (t ^ 3 * u1) := by
    intro t; have := hu 0; omega
  refine dense_of_hits3 rfl b fun i g hg => ?_
  rcases split3 i with hi | hi | hi
  · obtain ⟨t, ht⟩ := lin9 (d := 1) (hu 0) (hu 1) (not_dvd3_mul hg (hu 0)) (by norm_num)
    obtain ⟨s, hs⟩ := cube_sub t
    refine ⟨_, _, _, _, _, _, -((i : ℤ) / 3), hM t, hP, hMt t, hu 0, by push_cast; omega, ?_⟩
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j + s * u1, by linear_combination hj + 3 * u1 * hs⟩
    · exact Or.inr ⟨j + s * u1, by linear_combination hj + 3 * u1 * hs⟩
  · obtain ⟨t, ht⟩ := lin9 (d := g) (hu 0) (hu 1) (hu 1) hg
    obtain ⟨s, hs⟩ := cube_sub t
    refine ⟨_, _, _, _, _, _, (1 - (i : ℤ)) / 3, hR, hM t, hu 1, hMt t, by push_cast; omega, ?_⟩
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨-j - g * s * u1, by linear_combination -hj - 3 * g * u1 * hs⟩
    · exact Or.inr ⟨j + g * s * u1, by linear_combination hj + 3 * g * u1 * hs⟩
  · obtain ⟨t, ht⟩ := lin9 (d := 1) (hu 0) (hu 1) (not_dvd3_mul hg (hu 1)) (by norm_num)
    obtain ⟨s, hs⟩ := cube_sub t
    refine ⟨_, _, _, _, _, _, (-1 - (i : ℤ)) / 3, hM t, hR, hMt t, hu 1, by push_cast; omega, ?_⟩
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j + s * u1, by linear_combination hj + 3 * u1 * hs⟩
    · exact Or.inr ⟨j + s * u1, by linear_combination hj + 3 * u1 * hs⟩

/-- At `p = 3` every binary diagonal cubic is dense. -/
lemma p3_binary (h3 : p = 3) (b : Fin 2 → ℤ) (hb : ∀ i, b i ≠ 0) :
    Dense (ratios p (diag 3 b)) := by
  have : padicValInt p (b 0) % 3 = padicValInt p (b 1) % 3 ∨
      padicValInt p (b 1) % 3 = (padicValInt p (b 0) + 1) % 3 ∨
      padicValInt p (b 0) % 3 = (padicValInt p (b 1) + 1) % 3 := by omega
  rcases this with h | h | h
  · exact p3_eq h3 b hb h
  · exact p3_gap h3 b hb h
  · refine dense_sub (by norm_num) b ![1, 0] (by decide) ?_
    refine p3_gap h3 _ (fun i => by fin_cases i <;> simp [hb]) ?_
    simpa using h

end OMA.P_arxiv_2201_04372_c2

-- Part 7
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

lemma odd_sq_mod8 {A : ℤ} (hA : ¬ (2 : ℤ) ∣ A) : (8 : ℤ) ∣ A ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, A = 2 * k + 1 := ⟨A / 2, by omega⟩
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
  exact ⟨r, by linear_combination 4 * hr⟩

lemma not_two_dvd_pow {A : ℤ} (hA : ¬ (2 : ℤ) ∣ A) (m : ℕ) : ¬ (2 : ℤ) ∣ A ^ m := by
  intro h; exact hA (Int.prime_two.dvd_of_dvd_pow h)

lemma two_step {a b : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ a - b) (ha : ¬ (2 : ℤ) ∣ a)
    (hb : ¬ (2 : ℤ) ∣ b) : (2 : ℤ) ^ (k + 1) ∣ a ^ 2 - b ^ 2 := by
  have h2 : (2 : ℤ) ∣ a + b := by omega
  rw [pow_succ, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
  exact mul_dvd_mul h h2

lemma two_iter {a b : ℤ} (h : (8 : ℤ) ∣ a - b) (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b)
    (m : ℕ) : (2 : ℤ) ^ (m + 3) ∣ a ^ (2 ^ m) - b ^ (2 ^ m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := two_step ih (not_two_dvd_pow ha _) (not_two_dvd_pow hb _)
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, pow_succ (2 : ℕ) m, pow_mul, pow_mul]
    exact this

/-- All `n`-th powers of odd integers agree modulo `2 ^ (v_2(n) + 2)` when `n` is even. -/
lemma L2 {n : ℕ} (hv : 1 ≤ padicValNat 2 n) {A B : ℤ} (hA : ¬ (2 : ℤ) ∣ A)
    (hB : ¬ (2 : ℤ) ∣ B) : (2 : ℤ) ^ (padicValNat 2 n + 2) ∣ A ^ n - B ^ n := by
  obtain ⟨n', hn'⟩ := pow_padicValNat_dvd (p := 2) (n := n)
  obtain ⟨w, hw⟩ : ∃ w, padicValNat 2 n = w + 1 := ⟨padicValNat 2 n - 1, by omega⟩
  have hnn : n = 2 * n' * 2 ^ w := by rw [hn', hw, pow_succ]; ring
  have h1 : (8 : ℤ) ∣ (A ^ 2) ^ n' - 1 :=
    (odd_sq_mod8 hA).trans (by simpa using sub_dvd_pow_sub_pow (A ^ 2) 1 n')
  have h2 : (8 : ℤ) ∣ (B ^ 2) ^ n' - 1 :=
    (odd_sq_mod8 hB).trans (by simpa using sub_dvd_pow_sub_pow (B ^ 2) 1 n')
  have h8 : (8 : ℤ) ∣ (A ^ 2) ^ n' - (B ^ 2) ^ n' := by
    have := dvd_sub h1 h2; rwa [sub_sub_sub_cancel_right] at this
  have := two_iter h8 (not_two_dvd_pow (not_two_dvd_pow hA 2) n') (not_two_dvd_pow (not_two_dvd_pow hB 2) n') w
  rw [hw, show w + 1 + 2 = w + 3 from by omega]
  rw [hnn, pow_mul, pow_mul, pow_mul, pow_mul]
  exact this

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two `n`-th powers congruent modulo `p` are congruent modulo `p ^ (v_p(n) + 1)`. -/
lemma Lgen {n : ℕ} {A B : ℤ} (h : (p : ℤ) ∣ A ^ n - B ^ n) :
    (p : ℤ) ^ (padicValNat p n + 1) ∣ A ^ n - B ^ n := by
  obtain ⟨n', hn'⟩ := pow_padicValNat_dvd (p := p) (n := n)
  have e : ∀ C : ℤ, C ^ n = (C ^ n') ^ (p ^ padicValNat p n) := fun C => by
    conv_lhs => rw [hn', mul_comm, pow_mul]
  rw [e A, e B] at h ⊢
  refine dvd_sub_pow_of_dvd_sub ?_ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  rwa [ZMod.pow_card_pow, ZMod.pow_card_pow] at h

/-- Two different positive valuations of `u0 X^n + u1 Y^n` at units are both at least `τ`. -/
lemma F1 {n τ : ℕ} {u0 u1 : ℤ} (hu0 : ¬ (p : ℤ) ∣ u0)
    (hL : ∀ A B : ℤ, ¬ (p : ℤ) ∣ A → ¬ (p : ℤ) ∣ B → (p : ℤ) ∣ A ^ n - B ^ n →
      (p : ℤ) ^ τ ∣ A ^ n - B ^ n)
    {X Y X' Y' : ℤ} (hX : ¬ (p : ℤ) ∣ X) (hY : ¬ (p : ℤ) ∣ Y) (hX' : ¬ (p : ℤ) ∣ X')
    (hY' : ¬ (p : ℤ) ∣ Y')
    (hS : u0 * X ^ n + u1 * Y ^ n ≠ 0) (hS' : u0 * X' ^ n + u1 * Y' ^ n ≠ 0)
    (h1 : 0 < padicValInt p (u0 * X ^ n + u1 * Y ^ n))
    (h2 : 0 < padicValInt p (u0 * X' ^ n + u1 * Y' ^ n))
    (hne : padicValInt p (u0 * X ^ n + u1 * Y ^ n) ≠ padicValInt p (u0 * X' ^ n + u1 * Y' ^ n)) :
    τ ≤ padicValInt p (u0 * X ^ n + u1 * Y ^ n) := by
  set S := u0 * X ^ n + u1 * Y ^ n with hSd
  set S' := u0 * X' ^ n + u1 * Y' ^ n with hSd'
  have hpS : (p : ℤ) ∣ S := by
    have := (padicValInt_dvd_iff (p := p) 1 S).mpr (Or.inr h1); simpa using this
  have hpS' : (p : ℤ) ∣ S' := by
    have := (padicValInt_dvd_iff (p := p) 1 S').mpr (Or.inr h2); simpa using this
  have hdiff : S * Y' ^ n - S' * Y ^ n = u0 * ((X * Y') ^ n - (X' * Y) ^ n) := by
    rw [hSd, hSd']; ring
  have hp1 : (p : ℤ) ∣ u0 * ((X * Y') ^ n - (X' * Y) ^ n) := by
    rw [← hdiff]; exact dvd_sub (hpS.mul_right _) (hpS'.mul_right _)
  have hp2 : (p : ℤ) ∣ (X * Y') ^ n - (X' * Y) ^ n := by
    rcases (prime_int (p := p)).dvd_or_dvd hp1 with h | h
    · exact absurd h hu0
    · exact h
  have hτ : (p : ℤ) ^ τ ∣ S * Y' ^ n - S' * Y ^ n := by
    rw [hdiff]
    exact (hL _ _ (not_dvd_mul hX hY') (not_dvd_mul hX' hY) hp2).mul_left _
  have hvY : ∀ Z : ℤ, ¬ (p : ℤ) ∣ Z → ∀ T : ℤ, T ≠ 0 → padicValInt p (T * Z ^ n) = padicValInt p T :=
    fun Z hZ T hT => by
      rw [padicValInt.mul hT (pow_ne_zero _ (int_ne_zero_of_not_dvd hZ)),
        padicValInt.eq_zero_of_not_dvd (not_dvd_pow hZ n), add_zero]
  by_contra hlt
  push Not at hlt
  rcases lt_or_gt_of_ne hne with hl | hl
  · -- v S < v S'
    have hA : (p : ℤ) ^ (padicValInt p S + 1) ∣ S' * Y ^ n :=
      ((pow_dvd_pow _ hl).trans (padicValInt_dvd S')).mul_right _
    have hB : (p : ℤ) ^ (padicValInt p S + 1) ∣ S * Y' ^ n - S' * Y ^ n :=
      (pow_dvd_pow _ hlt).trans hτ
    have hC : (p : ℤ) ^ (padicValInt p S + 1) ∣ S * Y' ^ n := by
      have := dvd_add hB hA; simpa using this
    rcases (padicValInt_dvd_iff _ _).mp hC with h0 | h0
    · exact mul_ne_zero hS (pow_ne_zero _ (int_ne_zero_of_not_dvd hY')) h0
    · rw [hvY _ hY' _ hS] at h0; omega
  · -- v S' < v S
    have hA : (p : ℤ) ^ (padicValInt p S' + 1) ∣ S * Y' ^ n :=
      ((pow_dvd_pow _ hl).trans (padicValInt_dvd S)).mul_right _
    have hB : (p : ℤ) ^ (padicValInt p S' + 1) ∣ S * Y' ^ n - S' * Y ^ n :=
      (pow_dvd_pow _ (by omega)).trans hτ
    have hC : (p : ℤ) ^ (padicValInt p S' + 1) ∣ S' * Y ^ n := by
      have := dvd_sub hA hB; simpa using this
    rcases (padicValInt_dvd_iff _ _).mp hC with h0 | h0
    · exact mul_ne_zero hS' (pow_ne_zero _ (int_ne_zero_of_not_dvd hY)) h0
    · rw [hvY _ hY _ hS'] at h0; omega

lemma mod_of_eq {j n : ℕ} (hjn : j < n) {d k : ℤ} (h : (j : ℤ) = d + n * k) :
    (j : ℤ) = d % n := by
  have : (j : ℤ) % n = d % n := by rw [h, Int.add_mul_emod_self_left]
  rwa [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjn)] at this

lemma pick_j {n : ℕ} (d : ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ (j : ℤ) ≠ d % n ∧ (j : ℤ) ≠ (-d) % n := by
  generalize d % n = r
  generalize (-d) % n = r'
  by_cases h1 : (1 : ℤ) ≠ r ∧ (1 : ℤ) ≠ r'
  · exact ⟨1, le_refl _, by norm_num, by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  by_cases h2 : (2 : ℤ) ≠ r ∧ (2 : ℤ) ≠ r'
  · exact ⟨2, by norm_num, by norm_num, by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  exact ⟨3, by norm_num, le_refl _, by push_cast; omega, by push_cast; omega⟩

/-- If every value has valuation `s0` or `s0 + d` modulo `n ≥ 4`, the form is not dense. -/
lemma not_dense_two_vals {n r : ℕ} (hn : 4 ≤ n) (a : Fin r → ℤ) (s0 d : ℤ)
    (hS : ∀ x, V n a x ≠ 0 → ∃ k : ℤ, (padicValInt p (V n a x) : ℤ) = s0 + n * k ∨
      (padicValInt p (V n a x) : ℤ) = s0 + d + n * k) :
    ¬ Dense (ratios p (diag n a)) := by
  obtain ⟨j, hj1, hj3, hjd, hjd'⟩ := pick_j (n := n) d
  have hjn : j < n := by omega
  refine not_dense_of_val (by omega) a {s0, s0 + d} (fun x hx => ?_) j ?_
  · obtain ⟨k, hk | hk⟩ := hS x hx
    · exact ⟨s0, Set.mem_insert _ _, k, hk⟩
    · exact ⟨s0 + d, Set.mem_insert_of_mem _ rfl, k, hk⟩
  · intro s hs s' hs' k hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs hs'
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · have := mod_of_eq hjn (d := 0) (k := k) (by rw [hk]; ring)
      simp at this; omega
    · exact hjd' (mod_of_eq hjn (k := k) (by rw [hk]; ring))
    · exact hjd (mod_of_eq hjn (k := k) (by rw [hk]; ring))
    · have := mod_of_eq hjn (d := 0) (k := k) (by rw [hk]; ring)
      simp at this; omega

lemma mul_cases {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (n : ℤ) * k ≤ -n ∨ k = 0 ∨ (n : ℤ) * k = n ∨ 2 * (n : ℤ) ≤ n * k := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rcases lt_trichotomy k 0 with h | h | h
  · left; nlinarith
  · right; left; exact h
  · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h1 | h1
    · right; right; left; rw [← h1]; ring
    · right; right; right; nlinarith

lemma comb {n v τ : ℕ} (hn : 0 < n) (D : Set ℕ) (hD : ∀ δ ∈ D, τ ≤ δ ∧ δ ≤ 2 * v)
    (hτ : v + 1 ≤ τ) (hτ2 : τ + 1 ≤ 2 * v) (hn1 : 2 * v ≤ n) (hn2 : n < 2 * τ - 1 ∨ τ - 1 + 2 * v < n)
    (hn3 : τ - 1 + 2 * v < 2 * n) :
    ∀ δ : ℕ, (δ = 0 ∨ δ ∈ D) → ∀ δ' : ℕ, (δ' = 0 ∨ δ' ∈ D) → ∀ k : ℤ,
      (((τ - 1 : ℕ) : ℤ)) ≠ (δ : ℤ) - δ' + n * k := by
  intro δ hδ δ' hδ' k hk
  rcases mul_cases hn k with h | h | h | h
  · generalize (n : ℤ) * k = M at hk h
    rcases hδ with rfl | hδ <;> rcases hδ' with rfl | hδ'
    · omega
    · have := hD _ hδ'; omega
    · have := hD _ hδ; omega
    · have := hD _ hδ; have := hD _ hδ'; omega
  · subst h
    rcases hδ with rfl | hδ <;> rcases hδ' with rfl | hδ'
    · simp at hk; omega
    · have := hD _ hδ'; simp at hk; omega
    · have := hD _ hδ; simp at hk; omega
    · have := hD _ hδ; have := hD _ hδ'; simp at hk; omega
  · generalize (n : ℤ) * k = M at hk h
    rcases hδ with rfl | hδ <;> rcases hδ' with rfl | hδ'
    · omega
    · have := hD _ hδ'; omega
    · have := hD _ hδ; omega
    · have := hD _ hδ; have := hD _ hδ'; omega
  · generalize (n : ℤ) * k = M at hk h
    rcases hδ with rfl | hδ <;> rcases hδ' with rfl | hδ'
    · omega
    · have := hD _ hδ'; omega
    · have := hD _ hδ; omega
    · have := hD _ hδ; have := hD _ hδ'; omega

lemma three_pow_gt (v : ℕ) (hv : 2 ≤ v) : 3 * v < 3 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih => rw [pow_succ]; omega

lemma two_pow_ge (v : ℕ) (hv : 4 ≤ v) : 3 * v + 2 ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih => rw [pow_succ]; omega

/-- The constant `τ` of the lifting lemma, with the inequalities the choice of target needs. -/
lemma tau_exists {n : ℕ} (hn : 4 ≤ n) (hv : 1 ≤ padicValNat p n) :
    ∃ τ : ℕ, (∀ A B : ℤ, ¬ (p : ℤ) ∣ A → ¬ (p : ℤ) ∣ B → (p : ℤ) ∣ A ^ n - B ^ n →
      (p : ℤ) ^ τ ∣ A ^ n - B ^ n) ∧ padicValNat p n + 1 ≤ τ ∧
      (τ + 1 ≤ 2 * padicValNat p n → 2 * padicValNat p n ≤ n ∧
        (n < 2 * τ - 1 ∨ τ - 1 + 2 * padicValNat p n < n) ∧
        τ - 1 + 2 * padicValNat p n < 2 * n) := by
  have hn0 : n ≠ 0 := by omega
  have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨padicValNat 2 n + 2, fun A B hA hB _ => ?_, by omega, fun hvv => ?_⟩
    · have := L2 hv (A := A) (B := B) (by exact_mod_cast hA) (by exact_mod_cast hB)
      push_cast; exact this
    · have hv3 : 3 ≤ padicValNat 2 n := by omega
      rcases eq_or_lt_of_le hv3 with h3 | h4
      · obtain ⟨n', hn'⟩ := pow_padicValNat_dvd (p := 2) (n := n)
        have hnd := pow_succ_padicValNat_not_dvd (p := 2) hn0
        rw [← h3] at hn' hnd ⊢
        have hodd : ¬ 2 ∣ n' := by
          rintro ⟨q, rfl⟩; apply hnd; exact ⟨q, by rw [hn']; ring⟩
        norm_num at hn'
        omega
      · have := two_pow_ge _ (show 4 ≤ padicValNat 2 n by omega)
        omega
  · have hp3 : 3 ≤ p := by
      have := hp.out.two_le; omega
    refine ⟨padicValNat p n + 1, fun A B _ _ h => Lgen h, le_refl _, fun hvv => ?_⟩
    have h3 : 3 ^ padicValNat p n ≤ p ^ padicValNat p n := Nat.pow_le_pow_left hp3 _
    have := three_pow_gt _ (show 2 ≤ padicValNat p n by omega)
    omega

/-- For `n ≥ 4`, a binary form `c0 X^n + c1 Y^n` without a root of `w^n c0 = -c1` is not dense. -/
lemma nec_B {n : ℕ} (hn : 4 ≤ n) (c : Fin 2 → ℤ) (hc : ∀ i, c i ≠ 0)
    (hno : ¬ ∃ w : ℚ_[p], w ^ n * (c 0 : ℚ_[p]) = -(c 1 : ℚ_[p])) :
    ¬ Dense (ratios p (diag n c)) := by
  have hn0 : 0 < n := by omega
  by_cases hval : padicValInt p (c 0) % n = padicValInt p (c 1) % n
  swap
  · have hd : ∀ i j : Fin 2, i ≠ j → padicValInt p (c i) % n ≠ padicValInt p (c j) % n := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    refine not_dense_two_vals hn c (padicValInt p (c 0))
      ((padicValInt p (c 1) : ℤ) - padicValInt p (c 0)) fun x hx => ?_
    obtain ⟨i, ⟨k, hk⟩, -⟩ := dominant hn0 c hc hd x hx
    fin_cases i
    · exact ⟨k, Or.inl (by simpa using hk)⟩
    · exact ⟨k, Or.inr (by simp at hk; linarith)⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, (padicValInt p (c 1) : ℤ) = padicValInt p (c 0) + n * κ := by
    have h' : (padicValInt p (c 0) : ℤ) % n = (padicValInt p (c 1) : ℤ) % n := by
      rw [← Int.natCast_mod, ← Int.natCast_mod, hval]
    obtain ⟨κ, hκ⟩ := Int.ModEq.dvd h'
    exact ⟨κ, by linarith⟩
  have hbound : ∀ X Y : ℤ, ¬ (p : ℤ) ∣ X → ¬ (p : ℤ) ∣ Y →
      up p (c 0) * X ^ n + up p (c 1) * Y ^ n ≠ 0 →
      padicValInt p (up p (c 0) * X ^ n + up p (c 1) * Y ^ n) ≤ 2 * padicValNat p n := by
    intro X Y hX hY hS
    by_contra hlt
    push Not at hlt
    apply hno
    refine pw_ratio (hc 0) κ hκ ?_
    have hdvd : (p : ℤ) ^ (2 * padicValNat p n + 1) ∣ up p (c 0) * X ^ n + up p (c 1) * Y ^ n :=
      (padicValInt_dvd_iff _ _).mpr (Or.inr hlt)
    have := pw_of_hensel hn0 (A := -up p (c 1)) (B := up p (c 0)) (X := X) (Y := Y)
      (neg_ne_zero.mpr (up_ne_zero (hc 1))) (up_not_dvd (hc 0)) hX hY
      (by convert hdvd using 1; ring)
    push_cast at this; exact this
  set D : Set ℕ := {δ | 0 < δ ∧ ∃ X Y : ℤ, ¬ (p : ℤ) ∣ X ∧ ¬ (p : ℤ) ∣ Y ∧
    up p (c 0) * X ^ n + up p (c 1) * Y ^ n ≠ 0 ∧
    δ = padicValInt p (up p (c 0) * X ^ n + up p (c 1) * Y ^ n)} with hDdef
  have hvals : ∀ x, V n c x ≠ 0 → ∃ δ : ℕ, (δ = 0 ∨ δ ∈ D) ∧ ∃ k : ℤ,
      (padicValInt p (V n c x) : ℤ) = padicValInt p (c 0) + δ + n * k := by
    intro x hx
    rcases binary_val hn0 c hc κ hκ x hx with ⟨k, hk⟩ | ⟨X, Y, hX, hY, hS, k, hk⟩
    · exact ⟨0, Or.inl rfl, k, by rw [hk]; ring⟩
    · by_cases hpos : 0 < padicValInt p (up p (c 0) * X ^ n + up p (c 1) * Y ^ n)
      · exact ⟨_, Or.inr ⟨hpos, X, Y, hX, hY, hS, rfl⟩, k, hk⟩
      · refine ⟨0, Or.inl rfl, k, ?_⟩
        rw [hk, show padicValInt p (up p (c 0) * X ^ n + up p (c 1) * Y ^ n) = 0 by omega]
  by_cases hB : ∃ δ1 ∈ D, ∃ δ2 ∈ D, δ1 ≠ δ2
  swap
  · push Not at hB
    by_cases hne : ∃ s, s ∈ D
    · obtain ⟨s, hs⟩ := hne
      refine not_dense_two_vals hn c (padicValInt p (c 0)) s fun x hx => ?_
      obtain ⟨δ, hδ, k, hk⟩ := hvals x hx
      rcases hδ with rfl | hδ
      · exact ⟨k, Or.inl (by simpa using hk)⟩
      · rw [hB δ hδ s hs] at hk; exact ⟨k, Or.inr hk⟩
    · push Not at hne
      refine not_dense_two_vals hn c (padicValInt p (c 0)) 0 fun x hx => ?_
      obtain ⟨δ, hδ, k, hk⟩ := hvals x hx
      rcases hδ with rfl | hδ
      · exact ⟨k, Or.inl (by simpa using hk)⟩
      · exact absurd hδ (hne δ)
  obtain ⟨δ1, hδ1, δ2, hδ2, h12⟩ := hB
  have hDb : ∀ δ ∈ D, 0 < δ ∧ δ ≤ 2 * padicValNat p n := by
    rintro δ ⟨hpos, X, Y, hX, hY, hS, rfl⟩
    exact ⟨hpos, hbound X Y hX hY hS⟩
  have hv1 : 1 ≤ padicValNat p n := by
    have := hDb δ1 hδ1; omega
  obtain ⟨τ, hL, hτv, hnum⟩ := tau_exists (p := p) hn hv1
  have hF : ∀ δ ∈ D, ∀ δ' ∈ D, δ ≠ δ' → τ ≤ δ := by
    rintro δ ⟨hpos, X, Y, hX, hY, hS, rfl⟩ δ' ⟨hpos', X', Y', hX', hY', hS', rfl⟩ hne
    exact F1 (up_not_dvd (hc 0)) hL hX hY hX' hY' hS hS' hpos hpos' hne
  have hDτ : ∀ δ ∈ D, τ ≤ δ ∧ δ ≤ 2 * padicValNat p n := by
    intro δ hδ
    refine ⟨?_, (hDb δ hδ).2⟩
    by_cases h1 : δ = δ1
    · subst h1; exact hF _ hδ _ hδ2 h12
    · exact hF _ hδ _ hδ1 h1
  have hτ2 : τ + 1 ≤ 2 * padicValNat p n := by
    have a1 := hDτ δ1 hδ1; have a2 := hDτ δ2 hδ2; omega
  obtain ⟨hn1, hn2, hn3⟩ := hnum hτ2
  refine not_dense_of_val hn0 c {s | ∃ δ : ℕ, (δ = 0 ∨ δ ∈ D) ∧ s = padicValInt p (c 0) + δ}
    (fun x hx => ?_) (τ - 1) ?_
  · obtain ⟨δ, hδ, k, hk⟩ := hvals x hx
    exact ⟨_, ⟨δ, hδ, rfl⟩, k, hk⟩
  · rintro s ⟨δ, hδ, rfl⟩ s' ⟨δ', hδ', rfl⟩ k hk
    exact comb hn0 D hDτ hτv hτ2 hn1 hn2 hn3 δ hδ δ' hδ' k (by rw [hk]; ring)

end OMA.P_arxiv_2201_04372_c2

-- Part 8
open MvPolynomial Filter Topology Metric OMA.S_arxiv_2201_04372_c2

namespace OMA.P_arxiv_2201_04372_c2

variable {p : ℕ} [hp : Fact p.Prime]

/-- Forms in at most one variable are never dense. -/
lemma not_dense_small {r : ℕ} (hr : r ≤ 1) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0) :
    ¬ Dense (ratios p (diag 3 a)) := by
  have hd : ∀ i j : Fin r, i ≠ j → padicValInt p (a i) % 3 ≠ padicValInt p (a j) % 3 := by
    intro i j hij; exact absurd (Fin.ext (by omega)) hij
  refine not_dense_of_val (by norm_num) a {s | ∃ i, s = (padicValInt p (a i) : ℤ)}
    (fun x hx => ?_) 1 ?_
  · obtain ⟨i, ⟨k, hk⟩, -⟩ := dominant (by norm_num) a ha hd x hx
    exact ⟨_, ⟨i, rfl⟩, k, hk⟩
  · rintro s ⟨i, rfl⟩ s' ⟨i', rfl⟩ k hk
    have : i = i' := Fin.ext (by omega)
    subst this
    omega

lemma inj3 {r : ℕ} {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective ![i, j, k] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;>
    first
    | exact hij hxy | exact hij hxy.symm | exact hik hxy | exact hik hxy.symm
    | exact hjk hxy | exact hjk hxy.symm

/-- Three distinct indices, two of them with valuations equal modulo `3`, give density. -/
lemma suff_idx (h3 : p ≠ 3) {r : ℕ} (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0) (i j k : Fin r)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hv : padicValInt p (a i) % 3 = padicValInt p (a j) % 3) :
    Dense (ratios p (diag 3 a)) :=
  dense_sub (by norm_num) a ![i, j, k] (inj3 hij hik hjk)
    (suff_three h3 _ (fun _ => ha _) (by simpa using hv))

lemma suff_ge4 (h3 : p ≠ 3) {r : ℕ} (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0) (hr : 4 ≤ r) :
    Dense (ratios p (diag 3 a)) := by
  let f : Fin 4 → Fin r := fun t => ⟨t, by omega⟩
  have hf : Function.Injective f := fun x y h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  obtain ⟨s, t, hst, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin 4 => (⟨padicValInt p (a (f s)) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3))
    (by simp)
  have hv : padicValInt p (a (f s)) % 3 = padicValInt p (a (f t)) % 3 := congrArg Fin.val heq
  obtain ⟨u, hsu, htu⟩ : ∃ u : Fin 4, s ≠ u ∧ t ≠ u := by
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide
  exact suff_idx h3 a ha (f s) (f t) (f u) (hf.ne hst) (hf.ne hsu) (hf.ne htu) hv

lemma inj2 {r : ℕ} (hr : 2 ≤ r) :
    Function.Injective (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin r) := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp [Fin.ext_iff] at hxy ⊢

/-- Part (A): the criterion for diagonal cubic forms. -/
lemma partA (r : ℕ) (a : Fin r → ℤ) (ha : ∀ i, a i ≠ 0) :
    (Dense (ratios p (diag 3 a)) ↔
      (2 ≤ r ∧ p % 3 ≠ 1) ∨
      (p % 3 = 1 ∧ (4 ≤ r ∨
        (r = 3 ∧ ∃ i j, i ≠ j ∧ padicValInt p (a i) % 3 = padicValInt p (a j) % 3) ∨
        (r = 2 ∧ ∃ i j, i ≠ j ∧ ∃ w : ℚ_[p], w ^ 3 * (a i : ℚ_[p]) = -(a j : ℚ_[p]))))) := by
  by_cases h1 : p % 3 = 1
  · have hp3 : p ≠ 3 := by rintro rfl; norm_num at h1
    constructor
    · intro hd
      right
      refine ⟨h1, ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨h4, h3', h2'⟩ := hcon
      have : r ≤ 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with hr | rfl | rfl
      · exact not_dense_small hr a ha hd
      · refine nec_two h1 a ha ?_ hd
        rintro ⟨w, hw⟩
        exact h2' rfl 0 1 (by decide) w hw
      · exact nec_dom3 h1 a ha (fun i j hij => h3' rfl i j hij) hd
    · rintro (⟨_, h⟩ | ⟨_, h4 | ⟨rfl, i, j, hij, hv⟩ | ⟨rfl, i, j, hij, w, hw⟩⟩)
      · exact absurd h1 h
      · exact suff_ge4 hp3 a ha h4
      · obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
        exact suff_idx hp3 a ha i j k hij hik hjk hv
      · exact dense_of_root (by norm_num) a ha hij hw
  · constructor
    · intro hd
      left
      refine ⟨?_, h1⟩
      by_contra hr
      exact not_dense_small (by omega) a ha hd
    · rintro (⟨hr, _⟩ | ⟨h, _⟩)
      · refine dense_sub (by norm_num) a _ (inj2 hr) ?_
        by_cases hp3 : p = 3
        · exact p3_binary hp3 _ (fun _ => ha _)
        · exact suff_two h1 hp3 _ (fun _ => ha _)
      · exact absurd h h1

/-- Part (B): the criterion for diagonal binary forms of degree at least `3`. -/
lemma partB (n : ℕ) (a b : ℤ) (hn : 3 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Dense (ratios p (diag n ![a, b])) ↔
      (∃ w : ℚ_[p], w ^ n * (a : ℚ_[p]) = -(b : ℚ_[p])) ∨ (n = 3 ∧ p % 3 ≠ 1)) := by
  have hc : ∀ i, (![a, b] : Fin 2 → ℤ) i ≠ 0 := fun i => by fin_cases i <;> simp [ha, hb]
  constructor
  · intro hd
    by_cases h3 : n = 3
    · subst h3
      by_cases h1 : p % 3 = 1
      · left
        by_contra hno
        exact nec_two h1 _ hc (by simpa using hno) hd
      · exact Or.inr ⟨rfl, h1⟩
    · left
      by_contra hno
      exact nec_B (by omega) _ hc (by simpa using hno) hd
  · rintro (⟨w, hw⟩ | ⟨rfl, h1⟩)
    · exact dense_of_root (by omega) _ hc (i := 0) (j := 1) (by decide) (by simpa using hw)
    · by_cases hp3 : p = 3
      · exact p3_binary hp3 _ hc
      · exact suff_two h1 hp3 _ hc

lemma partC1 : Dense (@ratios 5 ⟨by norm_num⟩ 2 (diag 3 ![1, 5])) :=
  @suff_two 5 ⟨by norm_num⟩ (by norm_num) (by norm_num) ![1, 5]
    (fun i => by fin_cases i <;> simp)

lemma partC2 : Dense (@ratios 3 ⟨by norm_num⟩ 2 (diag 3 ![1, 2])) :=
  @p3_binary 3 ⟨by norm_num⟩ rfl ![1, 2] (fun i => by fin_cases i <;> simp)

end OMA.P_arxiv_2201_04372_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04372_c2.main :=
  ⟨fun p hp r a ha => @OMA.P_arxiv_2201_04372_c2.partA p hp r a ha,
    fun p hp n a b hn ha hb => @OMA.P_arxiv_2201_04372_c2.partB p hp n a b hn ha hb,
    OMA.P_arxiv_2201_04372_c2.partC1, OMA.P_arxiv_2201_04372_c2.partC2⟩
