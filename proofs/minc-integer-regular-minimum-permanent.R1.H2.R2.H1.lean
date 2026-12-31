import OMAReductions.R_minc_integer_regular_minimum_permanent_R1_H2_R2

/-!
# Partial capacity bound on an arbitrary set of rows

The analytic part (Schrijver's inequality by way of Anari and Oveis Gharan, Gurvits's Bethe
entropy bound by replication, Gurvits's capacity theorem, and the entrywise entropy estimate) is
taken unchanged from the merged proof of step `R3.H1` of this problem by @ordinarybob:
`proofs/minc-integer-regular-minimum-permanent.R3.H1.lean` in this repository.
New here: the final theorem, for any number `r < n` of selected lines and for rows
instead of columns (by transposing).
-/

-- Credit: @ordinarybob (analytic part), @GusEllerm (this step)

open scoped BigOperators
open Finset Real Polynomial Filter Topology

namespace P_minc_partial_capacity

/- ## Part 1: Elementary Bistable Inequality and Schrijver's Theorem -/

/-- A complex-coefficient multilinear polynomial over `ι`. -/
abbrev MLPolyC (ι : Type*) := Finset ι → ℂ

/-- A real-coefficient multilinear polynomial over `ι`. -/
abbrev MLPolyR (ι : Type*) := Finset ι → ℝ

/-- Evaluation of a complex multilinear polynomial at `z : ι → ℂ`. -/
noncomputable def MLPolyC.eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : MLPolyC ι) (z : ι → ℂ) : ℂ :=
  ∑ s : Finset ι, F s * ∏ i ∈ s, z i

/-- Evaluation of a real multilinear polynomial at `x : ι → ℝ`. -/
noncomputable def MLPolyR.eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MLPolyR ι) (x : ι → ℝ) : ℝ :=
  ∑ s : Finset ι, P s * ∏ i ∈ s, x i

/-- Closed upper half-plane stability: no zero with all imaginary parts `≥ 0`. -/
def MLPolyC.ClosedUHPStable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : MLPolyC ι) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 ≤ (z i).im) → F.eval z ≠ 0

/-- Negating the right-half variables of a real multilinear polynomial on `ι ⊕ ι` and casting to `ℂ`. -/
noncomputable def negateR {ι : Type*} [DecidableEq ι] (P : MLPolyR (ι ⊕ ι)) : MLPolyC (ι ⊕ ι) :=
  fun s => (((-1 : ℝ) ^ (s.filter (fun x => x.isRight)).card * P s : ℝ) : ℂ)

/-- Shifting every variable by `+ ε * I` on a complex multilinear polynomial. -/
noncomputable def shiftI {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ) (F : MLPolyC ι) :
    MLPolyC ι :=
  fun t => ∑ s ∈ univ.filter (fun s => t ⊆ s),
    F s * ((ε : ℂ) * Complex.I) ^ (s.card - t.card)

lemma shiftI_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ) (F : MLPolyC ι) (z : ι → ℂ) :
    (shiftI ε F).eval z = F.eval (fun i => z i + (ε : ℂ) * Complex.I) := by
  unfold MLPolyC.eval shiftI
  calc
    ∑ t : Finset ι, (∑ s ∈ univ.filter (fun s => t ⊆ s),
        F s * ((ε : ℂ) * Complex.I) ^ (s.card - t.card)) * ∏ i ∈ t, z i
      = ∑ t : Finset ι, ∑ s ∈ univ.filter (fun s => t ⊆ s),
          F s * (((ε : ℂ) * Complex.I) ^ (s.card - t.card) * ∏ i ∈ t, z i) := by
        refine sum_congr rfl fun t _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun s _ => by ring
    _ = ∑ s : Finset ι, ∑ t ∈ s.powerset,
          F s * (((ε : ℂ) * Complex.I) ^ (s.card - t.card) * ∏ i ∈ t, z i) := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun t _ => rfl
        ext t; simp [mem_powerset]
    _ = ∑ s : Finset ι, F s * ∏ i ∈ s, (z i + (ε : ℂ) * Complex.I) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum]
        congr 1
        rw [Finset.prod_add]
        refine sum_congr rfl fun t ht => ?_
        rw [mem_powerset] at ht
        have hcard : (s \ t).card = s.card - t.card := by
          have := card_sdiff_add_card_eq_card ht
          omega
        rw [Finset.prod_const, hcard, mul_comm]

lemma shiftI_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] (F : MLPolyC ι) (t : Finset ι) :
    Tendsto (fun ε : ℝ => shiftI ε F t) (𝓝[>] 0) (𝓝 (F t)) := by
  have hcont : Continuous (fun ε : ℝ => shiftI ε F t) := by
    unfold shiftI
    refine continuous_finsetSum _ fun s _ => ?_
    exact continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).pow _)
  have h0 : shiftI 0 F t = F t := by
    unfold shiftI
    rw [sum_eq_single t]
    · simp
    · intro s hs hne
      have hsub : t ⊆ s := (mem_filter.mp hs).2
      have hpos : 0 < s.card - t.card := by
        have hlt : t.card < s.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
        omega
      simp [zero_pow (Nat.ne_of_gt hpos)]
    · intro ht
      exact absurd (mem_filter.mpr ⟨mem_univ t, Subset.refl t⟩) ht
  rw [← h0]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- If `A * z^2 + S * z + A ≠ 0` for all `z : ℂ` with `0 ≤ z.im`, then `A = 0`. -/
lemma no_closed_uhp_root_implies_zero {A S : ℂ}
    (h : ∀ z : ℂ, 0 ≤ z.im → A * z ^ 2 + S * z + A ≠ 0) : A = 0 := by
  by_contra hA
  let p : Polynomial ℂ := C A * X ^ 2 + C S * X + C A
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      dsimp only [p]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat), hnat]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  have hr_eq : A * r ^ 2 + S * r + A = 0 := by
    simpa [p, Polynomial.IsRoot] using hr
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0] at hr_eq
    simp [hA] at hr_eq
  have hr_neg : r.im < 0 := by
    by_contra hge
    push Not at hge
    exact h r hge hr_eq
  have hinv_eq : A * (r⁻¹) ^ 2 + S * r⁻¹ + A = 0 := by
    have hmul : r ^ 2 * (A * (r⁻¹) ^ 2 + S * r⁻¹ + A) = A * r ^ 2 + S * r + A := by
      field_simp [hr_ne]
      ring
    have h0 : r ^ 2 * (A * (r⁻¹) ^ 2 + S * r⁻¹ + A) = 0 := hmul.trans hr_eq
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hr_ne)
  have hinv_im : 0 ≤ (r⁻¹).im := by
    rw [Complex.inv_im]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg r)
  exact h r⁻¹ hinv_im hinv_eq

/-- If `a, b, c, d : ℝ` satisfy `b * c < a * d`, there exists `(y, z)` in the open upper half-plane
with `a * y * z + b * y + c * z + d = 0` and `a * y + c ≠ 0`. -/
lemma bivariate_uhp_root_of_det_gt {a b c d : ℝ} (hlt : b * c < a * d) :
    ∃ y z : ℂ, 0 < y.im ∧ 0 < z.im ∧
      (a : ℂ) * y + (c : ℂ) ≠ 0 ∧
      (a : ℂ) * y * z + (b : ℂ) * y + (c : ℂ) * z + (d : ℂ) = 0 := by
  have hpos : 0 < a * d - b * c := by linarith
  by_cases ha : a = 0
  · subst ha
    have hbc : b * c < 0 := by linarith
    have hc : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hbc; linarith
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    let y : ℂ := Complex.I
    let z : ℂ := -((b : ℂ) * Complex.I + (d : ℂ)) / (c : ℂ)
    refine ⟨y, z, by simp [y], ?_, by simp [hc'], ?_⟩
    · have him : z.im = -b / c := by
        dsimp only [z]
        rw [div_eq_mul_inv, ← Complex.ofReal_inv]
        simp [Complex.mul_im, Complex.add_im, Complex.neg_im]
        ring
      rw [him]
      rcases lt_or_gt_of_ne hc with hcn | hcp
      · exact div_pos_of_neg_of_neg (by nlinarith) hcn
      · exact div_pos (by nlinarith) hcp
    · dsimp only [y, z]
      push_cast
      simp only [zero_mul, zero_add]
      field_simp [hc']
      ring
  · have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    let y : ℂ := ((-(c / a) : ℝ) : ℂ) + Complex.I
    let z : ℂ := ((-(b / a) : ℝ) : ℂ) + (((a * d - b * c) / a ^ 2 : ℝ) : ℂ) * Complex.I
    refine ⟨y, z, by simp [y], ?_, ?_, ?_⟩
    · have him : z.im = (a * d - b * c) / a ^ 2 := by
        dsimp only [z]
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [him]
      exact div_pos hpos (sq_pos_of_ne_zero ha)
    · have hlin : (a : ℂ) * y + (c : ℂ) = (a : ℂ) * Complex.I := by
        dsimp only [y]
        push_cast
        field_simp [ha']
        ring
      rw [hlin]
      exact mul_ne_zero ha' Complex.I_ne_zero
    · dsimp only [y, z]
      push_cast
      field_simp [ha']
      ring_nf
      rw [Complex.I_sq]
      ring

/-- Perturbed bivariate closed-UHP stability implies `a * d ≤ b * c` in the limit. -/
lemma limit_bivariate_det_le {a b c d : ℝ} {A B C D : ℝ → ℂ}
    (hA : Tendsto A (𝓝[>] 0) (𝓝 (a : ℂ)))
    (hB : Tendsto B (𝓝[>] 0) (𝓝 (b : ℂ)))
    (hC : Tendsto C (𝓝[>] 0) (𝓝 (c : ℂ)))
    (hD : Tendsto D (𝓝[>] 0) (𝓝 (d : ℂ)))
    (hstab : ∀ ε > 0, ∀ y z : ℂ, 0 ≤ y.im → 0 ≤ z.im →
      A ε * y * z + B ε * y + C ε * z + D ε ≠ 0) :
    a * d ≤ b * c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y₀, z₀, hy₀, hz₀, hden, hzero⟩ := bivariate_uhp_root_of_det_gt hlt
  have hden_tend : Tendsto (fun ε => A ε * y₀ + C ε) (𝓝[>] 0) (𝓝 ((a : ℂ) * y₀ + (c : ℂ))) :=
    (hA.mul_const y₀).add hC
  have hnum_tend : Tendsto (fun ε => -(B ε * y₀ + D ε)) (𝓝[>] 0) (𝓝 (-((b : ℂ) * y₀ + (d : ℂ)))) :=
    ((hB.mul_const y₀).add hD).neg
  have hz_eq : -((b : ℂ) * y₀ + (d : ℂ)) / ((a : ℂ) * y₀ + (c : ℂ)) = z₀ := by
    rw [div_eq_iff hden]
    linear_combination -hzero
  have hz_tend : Tendsto (fun ε => -(B ε * y₀ + D ε) / (A ε * y₀ + C ε)) (𝓝[>] 0) (𝓝 z₀) := by
    rw [← hz_eq]
    exact hnum_tend.div hden_tend hden
  have him_tend : Tendsto (fun ε => (-(B ε * y₀ + D ε) / (A ε * y₀ + C ε)).im)
      (𝓝[>] 0) (𝓝 z₀.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hz_tend
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hev_den : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε * y₀ + C ε ≠ 0 :=
    hden_tend.eventually_ne hden
  have hev_im : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (-(B ε * y₀ + D ε) / (A ε * y₀ + C ε)).im :=
    him_tend.eventually (lt_mem_nhds hz₀)
  obtain ⟨ε, hεpos, hεden, hεim⟩ := (hev_pos.and (hev_den.and hev_im)).exists
  let zε := -(B ε * y₀ + D ε) / (A ε * y₀ + C ε)
  have h0 : A ε * y₀ * zε + B ε * y₀ + C ε * zε + D ε = 0 := by
    have : (A ε * y₀ + C ε) * zε + (B ε * y₀ + D ε) = 0 := by
      dsimp only [zε]
      rw [mul_div_cancel₀ _ hεden]
      ring
    linear_combination this
  exact hstab ε hεpos y₀ zε hy₀.le hεim.le h0

/-- Embedding `Fin N ⊕ Fin N ↪ Fin (N + 1) ⊕ Fin (N + 1)` skipping index `0` on both sides. -/
def pairEmb (N : ℕ) : (Fin N ⊕ Fin N) ↪ (Fin (N + 1) ⊕ Fin (N + 1)) :=
  ⟨Sum.map Fin.succ Fin.succ, by
    intro x y h
    cases x <;> cases y <;> simp_all [(Fin.succ_injective N).eq_iff]⟩

/-- Extend a vector on `Fin N ⊕ Fin N` by prepending `(u, v)` at `(inl 0, inr 0)`. -/
def pairCons {α : Type*} {N : ℕ} (u v : α) (w : Fin N ⊕ Fin N → α) :
    Fin (N + 1) ⊕ Fin (N + 1) → α :=
  Sum.elim (Fin.cons u (fun i => w (Sum.inl i))) (Fin.cons v (fun i => w (Sum.inr i)))

lemma pairCons_map {α : Type*} {N : ℕ} (u v : α) (w : Fin N ⊕ Fin N → α) (x : Fin N ⊕ Fin N) :
    pairCons u v w (pairEmb N x) = w x := by
  cases x <;> rfl

/-- Decomposition of a function on `Finset (Fin (N + 1) ⊕ Fin (N + 1))` into its 4 blocks
according to membership of `inl 0` and `inr 0`. -/
def block00 {α : Type*} {N : ℕ} (F : Finset (Fin (N + 1) ⊕ Fin (N + 1)) → α) :
    Finset (Fin N ⊕ Fin N) → α :=
  fun t => F (t.map (pairEmb N))

def block10 {α : Type*} {N : ℕ} (F : Finset (Fin (N + 1) ⊕ Fin (N + 1)) → α) :
    Finset (Fin N ⊕ Fin N) → α :=
  fun t => F (insert (Sum.inl 0) (t.map (pairEmb N)))

def block01 {α : Type*} {N : ℕ} (F : Finset (Fin (N + 1) ⊕ Fin (N + 1)) → α) :
    Finset (Fin N ⊕ Fin N) → α :=
  fun t => F (insert (Sum.inr 0) (t.map (pairEmb N)))

def block11 {α : Type*} {N : ℕ} (F : Finset (Fin (N + 1) ⊕ Fin (N + 1)) → α) :
    Finset (Fin N ⊕ Fin N) → α :=
  fun t => F (insert (Sum.inl 0) (insert (Sum.inr 0) (t.map (pairEmb N))))

lemma inl0_notMem_map {N : ℕ} (t : Finset (Fin N ⊕ Fin N)) :
    Sum.inl (0 : Fin (N + 1)) ∉ t.map (pairEmb N) := by
  simp only [Finset.mem_map, pairEmb]
  rintro ⟨x, _, hx⟩
  cases x with
  | inl i => simp [Sum.map, Fin.succ_ne_zero] at hx
  | inr i => simp [Sum.map] at hx

lemma inr0_notMem_map {N : ℕ} (t : Finset (Fin N ⊕ Fin N)) :
    Sum.inr (0 : Fin (N + 1)) ∉ t.map (pairEmb N) := by
  simp only [Finset.mem_map, pairEmb]
  rintro ⟨x, _, hx⟩
  cases x with
  | inl i => simp [Sum.map] at hx
  | inr i => simp [Sum.map, Fin.succ_ne_zero] at hx

/-- Bijection between `Finset (Fin (N+1) ⊕ Fin (N+1))` and `Bool × Bool × Finset (Fin N ⊕ Fin N)`. -/
def finsetPairEquiv (N : ℕ) :
    (Bool × Bool × Finset (Fin N ⊕ Fin N)) ≃ Finset (Fin (N + 1) ⊕ Fin (N + 1)) where
  toFun := fun ⟨b1, b2, t⟩ =>
    let s1 := if b2 then insert (Sum.inr 0) (t.map (pairEmb N)) else t.map (pairEmb N)
    if b1 then insert (Sum.inl 0) s1 else s1
  invFun := fun s =>
    (decide (Sum.inl 0 ∈ s), decide (Sum.inr 0 ∈ s),
      univ.filter (fun x => pairEmb N x ∈ s))
  left_inv := by
    rintro ⟨b1, b2, t⟩
    have h1 := inl0_notMem_map t
    have h2 := inr0_notMem_map t
    have hne : (Sum.inl (0 : Fin (N + 1)) : Fin (N + 1) ⊕ Fin (N + 1)) ≠ Sum.inr 0 := by simp
    have hx1 : ∀ x, pairEmb N x ≠ Sum.inl 0 := fun x => by
      cases x <;> simp [pairEmb, Sum.map, Fin.succ_ne_zero]
    have hx2 : ∀ x, pairEmb N x ≠ Sum.inr 0 := fun x => by
      cases x <;> simp [pairEmb, Sum.map, Fin.succ_ne_zero]
    cases b1 <;> cases b2 <;> refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [h1]
    · simp [h2]
    · ext x; simp
    · simp [mem_insert, h1, hne]
    · simp
    · ext x; simp [mem_insert, hx2 x]
    · simp
    · simp [mem_insert, h2, hne.symm]
    · ext x; simp [mem_insert, hx1 x]
    · simp
    · simp
    · ext x; simp [mem_insert, hx1 x, hx2 x]
  right_inv := by
    intro s
    ext y
    have hy : ∀ y : Fin (N + 1) ⊕ Fin (N + 1),
        y = Sum.inl 0 ∨ y = Sum.inr 0 ∨ ∃ x, pairEmb N x = y := by
      rintro (i | j)
      · refine Fin.cases (Or.inl rfl) (fun k => Or.inr (Or.inr ⟨Sum.inl k, rfl⟩)) i
      · refine Fin.cases (Or.inr (Or.inl rfl)) (fun k => Or.inr (Or.inr ⟨Sum.inr k, rfl⟩)) j
    have hx1 : ∀ x, pairEmb N x ≠ Sum.inl 0 := fun x => by
      cases x <;> simp [pairEmb, Sum.map, Fin.succ_ne_zero]
    have hx2 : ∀ x, pairEmb N x ≠ Sum.inr 0 := fun x => by
      cases x <;> simp [pairEmb, Sum.map, Fin.succ_ne_zero]
    by_cases h1 : Sum.inl (0 : Fin (N + 1)) ∈ s <;>
    by_cases h2 : Sum.inr (0 : Fin (N + 1)) ∈ s <;>
    rcases hy y with rfl | rfl | ⟨x, rfl⟩ <;>
    simp [h1, h2, hx1, hx2]

lemma MLPolyC.eval_pairCons {N : ℕ} (F : MLPolyC (Fin (N + 1) ⊕ Fin (N + 1)))
    (u v : ℂ) (w : Fin N ⊕ Fin N → ℂ) :
    MLPolyC.eval F (pairCons u v w) =
      MLPolyC.eval (block11 F) w * u * v + MLPolyC.eval (block10 F) w * u +
      MLPolyC.eval (block01 F) w * v + MLPolyC.eval (block00 F) w := by
  unfold MLPolyC.eval
  rw [← Equiv.sum_comp (finsetPairEquiv N)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hprod : ∀ t : Finset (Fin N ⊕ Fin N),
      ∏ i ∈ t.map (pairEmb N), pairCons u v w i = ∏ i ∈ t, w i := by
    intro t
    rw [Finset.prod_map]
    refine prod_congr rfl fun x _ => pairCons_map u v w x
  have h00 : ∑ t : Finset (Fin N ⊕ Fin N),
      F (finsetPairEquiv N (false, false, t)) *
        ∏ i ∈ finsetPairEquiv N (false, false, t), pairCons u v w i =
      ∑ t, block00 F t * ∏ i ∈ t, w i := by
    refine sum_congr rfl fun t _ => by simp [finsetPairEquiv, block00, hprod]
  have h01 : ∑ t : Finset (Fin N ⊕ Fin N),
      F (finsetPairEquiv N (false, true, t)) *
        ∏ i ∈ finsetPairEquiv N (false, true, t), pairCons u v w i =
      (∑ t, block01 F t * ∏ i ∈ t, w i) * v := by
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [finsetPairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, block01]
    rw [prod_insert (inr0_notMem_map t), hprod]
    simp [pairCons]; ring
  have h10 : ∑ t : Finset (Fin N ⊕ Fin N),
      F (finsetPairEquiv N (true, false, t)) *
        ∏ i ∈ finsetPairEquiv N (true, false, t), pairCons u v w i =
      (∑ t, block10 F t * ∏ i ∈ t, w i) * u := by
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [finsetPairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, block10]
    rw [prod_insert (inl0_notMem_map t), hprod]
    simp [pairCons]; ring
  have h11 : ∑ t : Finset (Fin N ⊕ Fin N),
      F (finsetPairEquiv N (true, true, t)) *
        ∏ i ∈ finsetPairEquiv N (true, true, t), pairCons u v w i =
      (∑ t, block11 F t * ∏ i ∈ t, w i) * u * v := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [finsetPairEquiv, Equiv.coe_fn_mk, ↓reduceIte, block11]
    have hnot : Sum.inl (0 : Fin (N + 1)) ∉ insert (Sum.inr 0) (t.map (pairEmb N)) := by
      simp [inl0_notMem_map t]
    rw [prod_insert hnot, prod_insert (inr0_notMem_map t), hprod]
    simp [pairCons]; ring
  rw [h00, h01, h10, h11]
  ring

lemma MLPolyR.eval_pairCons {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1)))
    (u v : ℝ) (w : Fin N ⊕ Fin N → ℝ) :
    MLPolyR.eval P (pairCons u v w) =
      MLPolyR.eval (block11 P) w * u * v + MLPolyR.eval (block10 P) w * u +
      MLPolyR.eval (block01 P) w * v + MLPolyR.eval (block00 P) w := by
  unfold MLPolyR.eval
  rw [← Equiv.sum_comp (finsetPairEquiv N)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hprod : ∀ t : Finset (Fin N ⊕ Fin N),
      ∏ i ∈ t.map (pairEmb N), pairCons u v w i = ∏ i ∈ t, w i := by
    intro t
    rw [Finset.prod_map]
    refine prod_congr rfl fun x _ => pairCons_map u v w x
  have h00 : ∑ t : Finset (Fin N ⊕ Fin N),
      P (finsetPairEquiv N (false, false, t)) *
        ∏ i ∈ finsetPairEquiv N (false, false, t), pairCons u v w i =
      ∑ t, block00 P t * ∏ i ∈ t, w i := by
    refine sum_congr rfl fun t _ => by simp [finsetPairEquiv, block00, hprod]
  have h01 : ∑ t : Finset (Fin N ⊕ Fin N),
      P (finsetPairEquiv N (false, true, t)) *
        ∏ i ∈ finsetPairEquiv N (false, true, t), pairCons u v w i =
      (∑ t, block01 P t * ∏ i ∈ t, w i) * v := by
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [finsetPairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, block01]
    rw [prod_insert (inr0_notMem_map t), hprod]
    simp [pairCons]; ring
  have h10 : ∑ t : Finset (Fin N ⊕ Fin N),
      P (finsetPairEquiv N (true, false, t)) *
        ∏ i ∈ finsetPairEquiv N (true, false, t), pairCons u v w i =
      (∑ t, block10 P t * ∏ i ∈ t, w i) * u := by
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [finsetPairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, block10]
    rw [prod_insert (inl0_notMem_map t), hprod]
    simp [pairCons]; ring
  have h11 : ∑ t : Finset (Fin N ⊕ Fin N),
      P (finsetPairEquiv N (true, true, t)) *
        ∏ i ∈ finsetPairEquiv N (true, true, t), pairCons u v w i =
      (∑ t, block11 P t * ∏ i ∈ t, w i) * u * v := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [finsetPairEquiv, Equiv.coe_fn_mk, ↓reduceIte, block11]
    have hnot : Sum.inl (0 : Fin (N + 1)) ∉ insert (Sum.inr 0) (t.map (pairEmb N)) := by
      simp [inl0_notMem_map t]
    rw [prod_insert hnot, prod_insert (inr0_notMem_map t), hprod]
    simp [pairCons]; ring
  rw [h00, h01, h10, h11]
  ring

/-- Complex contraction `(1 - ∂_{inl 0} ∂_{inr 0}) F|_{0}` preserves `ClosedUHPStable`. -/
def contractC {N : ℕ} (F : MLPolyC (Fin (N + 1) ⊕ Fin (N + 1))) : MLPolyC (Fin N ⊕ Fin N) :=
  fun t => block00 F t - block11 F t

lemma contractC_eval {N : ℕ} (F : MLPolyC (Fin (N + 1) ⊕ Fin (N + 1))) (w : Fin N ⊕ Fin N → ℂ) :
    MLPolyC.eval (contractC F) w = MLPolyC.eval (block00 F) w - MLPolyC.eval (block11 F) w := by
  unfold contractC MLPolyC.eval
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t _ => by ring

lemma contractC_closedUHPStable {N : ℕ} {F : MLPolyC (Fin (N + 1) ⊕ Fin (N + 1))}
    (hF : F.ClosedUHPStable) : (contractC F).ClosedUHPStable := by
  intro w hw hzero
  rw [contractC_eval] at hzero
  have hDA : MLPolyC.eval (block00 F) w = MLPolyC.eval (block11 F) w := sub_eq_zero.mp hzero
  have hquad : ∀ u : ℂ, 0 ≤ u.im →
      MLPolyC.eval (block11 F) w * u ^ 2 +
        (MLPolyC.eval (block10 F) w + MLPolyC.eval (block01 F) w) * u +
        MLPolyC.eval (block11 F) w ≠ 0 := by
    intro u hu
    have hnz := hF (pairCons u u w) (by
      rintro (i | j)
      · refine Fin.cases hu (fun k => hw (Sum.inl k)) i
      · refine Fin.cases hu (fun k => hw (Sum.inr k)) j)
    rw [MLPolyC.eval_pairCons, hDA] at hnz
    convert hnz using 1
    ring
  have hA0 : MLPolyC.eval (block11 F) w = 0 := no_closed_uhp_root_implies_zero hquad
  have hD0 : MLPolyC.eval (block00 F) w = 0 := hDA.trans hA0
  have h00 := hF (pairCons 0 0 w) (by
    rintro (i | j)
    · refine Fin.cases (by dsimp [pairCons]; simp) (fun k => hw (Sum.inl k)) i
    · refine Fin.cases (by dsimp [pairCons]; simp) (fun k => hw (Sum.inr k)) j)
  rw [MLPolyC.eval_pairCons] at h00
  simp [hD0] at h00

/-- Real pair contraction `P ↦ P_{00} + P_{11}`. -/
def contractR {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))) : MLPolyR (Fin N ⊕ Fin N) :=
  fun t => block00 P t + block11 P t

lemma filter_isRight_map {N : ℕ} (t : Finset (Fin N ⊕ Fin N)) :
    ((t.map (pairEmb N)).filter (fun x => x.isRight)).card =
      (t.filter (fun x => x.isRight)).card := by
  have heq : (t.map (pairEmb N)).filter (fun x => x.isRight) =
      (t.filter (fun x => x.isRight)).map (pairEmb N) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hr⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      cases x <;> simp [pairEmb, Sum.map] at hr ⊢
    · rintro ⟨x, ⟨hx, hr⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      cases x <;> simp [pairEmb, Sum.map] at hr ⊢
  rw [heq, card_map]

lemma negateR_block00 {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))) :
    block00 (negateR P) = negateR (block00 P) := by
  ext t
  simp [block00, negateR, filter_isRight_map]

lemma negateR_block10 {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))) :
    block10 (negateR P) = negateR (block10 P) := by
  ext t
  have hfilt : (insert (Sum.inl (0 : Fin (N + 1))) (t.map (pairEmb N))).filter
      (fun x => x.isRight) = (t.map (pairEmb N)).filter (fun x => x.isRight) := by
    rw [filter_insert]; simp
  simp [block10, negateR, hfilt, filter_isRight_map]

lemma negateR_block01 {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))) :
    block01 (negateR P) = fun t => -(negateR (block01 P) t) := by
  ext t
  have hfilt : (insert (Sum.inr (0 : Fin (N + 1))) (t.map (pairEmb N))).filter
      (fun x => x.isRight) =
      insert (Sum.inr 0) ((t.map (pairEmb N)).filter (fun x => x.isRight)) := by
    rw [filter_insert]; simp
  have hnot : Sum.inr (0 : Fin (N + 1)) ∉ (t.map (pairEmb N)).filter (fun x => x.isRight) :=
    fun h => inr0_notMem_map t (Finset.mem_filter.mp h).1
  simp only [block01, negateR, hfilt, card_insert_of_notMem hnot, filter_isRight_map,
    pow_succ]
  push_cast
  ring

lemma negateR_block11 {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))) :
    block11 (negateR P) = fun t => -(negateR (block11 P) t) := by
  ext t
  have hfilt : (insert (Sum.inl (0 : Fin (N + 1)))
      (insert (Sum.inr 0) (t.map (pairEmb N)))).filter (fun x => x.isRight) =
      insert (Sum.inr 0) ((t.map (pairEmb N)).filter (fun x => x.isRight)) := by
    rw [filter_insert, filter_insert]; simp
  have hnot : Sum.inr (0 : Fin (N + 1)) ∉ (t.map (pairEmb N)).filter (fun x => x.isRight) :=
    fun h => inr0_notMem_map t (Finset.mem_filter.mp h).1
  simp only [block11, negateR, hfilt, card_insert_of_notMem hnot, filter_isRight_map,
    pow_succ]
  push_cast
  ring

lemma negateR_eval_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MLPolyR (ι ⊕ ι)) (x : ι ⊕ ι → ℝ) :
    (negateR P).eval (Sum.elim (fun i => (x (Sum.inl i) : ℂ)) (fun j => -(x (Sum.inr j) : ℂ))) =
      (P.eval x : ℂ) := by
  unfold MLPolyC.eval MLPolyR.eval negateR
  push_cast
  refine sum_congr rfl fun s _ => ?_
  have hprod : ∏ i ∈ s, Sum.elim (fun i => (x (Sum.inl i) : ℂ))
      (fun j => -(x (Sum.inr j) : ℂ)) i =
      ((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card) * ∏ i ∈ s, (x i : ℂ) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not s (fun y : ι ⊕ ι => y.isRight)
      (fun i => Sum.elim (fun a => (x (Sum.inl a) : ℂ)) (fun b => -(x (Sum.inr b) : ℂ)) i)
    rw [← hsplit]
    have hR : ∏ i ∈ s.filter (fun y => y.isRight),
        Sum.elim (fun a => (x (Sum.inl a) : ℂ)) (fun b => -(x (Sum.inr b) : ℂ)) i =
        (-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card *
          ∏ i ∈ s.filter (fun y => y.isRight), (x i : ℂ) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine prod_congr rfl fun y hy => ?_
      have hr : y.isRight = true := (mem_filter.mp hy).2
      cases y with
      | inl _ => simp at hr
      | inr b => simp
    have hL : ∏ i ∈ s.filter (fun y => ¬ y.isRight),
        Sum.elim (fun a => (x (Sum.inl a) : ℂ)) (fun b => -(x (Sum.inr b) : ℂ)) i =
        ∏ i ∈ s.filter (fun y => ¬ y.isRight), (x i : ℂ) := by
      refine prod_congr rfl fun y hy => ?_
      have hl : ¬ (y.isRight = true) := (mem_filter.mp hy).2
      cases y with
      | inl a => simp
      | inr _ => simp at hl
    rw [hR, hL, mul_assoc]
    congr 1
    exact Finset.prod_filter_mul_prod_filter_not s (fun y : ι ⊕ ι => y.isRight) (fun i => (x i : ℂ))
  rw [hprod]
  have hsq : ((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card) *
      ((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    ((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card * (P s : ℂ)) *
        ((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card * ∏ i ∈ s, (x i : ℂ))
      = (((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card) *
          ((-1 : ℂ) ^ (s.filter (fun y => y.isRight)).card)) *
          ((P s : ℂ) * ∏ i ∈ s, (x i : ℂ)) := by ring
    _ = (P s : ℂ) * ∏ i ∈ s, (x i : ℂ) := by rw [hsq, one_mul]

/-- A real multilinear polynomial on `Fin N ⊕ Fin N` is bistable if it has nonnegative coefficients
and `negateR P` is the `ε → 0+` limit of closed-UHP stable complex multilinear polynomials. -/
def IsBistable {N : ℕ} (P : MLPolyR (Fin N ⊕ Fin N)) : Prop :=
  (∀ s, 0 ≤ P s) ∧
  ∃ F : ℝ → MLPolyC (Fin N ⊕ Fin N),
    (∀ ε > 0, (F ε).ClosedUHPStable) ∧
    (∀ s, Tendsto (fun ε => F ε s) (𝓝[>] 0) (𝓝 (negateR P s)))

lemma isBistable_of_openUHP {N : ℕ} (P : MLPolyR (Fin N ⊕ Fin N))
    (hnonneg : ∀ s, 0 ≤ P s)
    (hopen : ∀ z : Fin N ⊕ Fin N → ℂ, (∀ i, 0 < (z i).im) → (negateR P).eval z ≠ 0) :
    IsBistable P := by
  refine ⟨hnonneg, fun ε => shiftI ε (negateR P), ?_, fun s => shiftI_tendsto (negateR P) s⟩
  intro ε hε z hz
  rw [shiftI_eval]
  apply hopen
  intro i
  have hi := hz i
  simp [Complex.add_im]
  linarith

lemma isBistable_contractR {N : ℕ} {P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))}
    (hP : IsBistable P) : IsBistable (contractR P) := by
  obtain ⟨hnn, F, hFstab, hFtend⟩ := hP
  refine ⟨fun t => add_nonneg (hnn _) (hnn _), fun ε => contractC (F ε),
    fun ε hε => contractC_closedUHPStable (hFstab ε hε), ?_⟩
  intro t
  have hlim : Tendsto (fun ε => contractC (F ε) t) (𝓝[>] 0)
      (𝓝 (block00 (negateR P) t - block11 (negateR P) t)) :=
    (hFtend _).sub (hFtend _)
  convert hlim using 2
  rw [negateR_block00, negateR_block11]
  simp [contractR, negateR]
  ring

lemma isBistable_det_le {N : ℕ} {P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))}
    (hP : IsBistable P) (x : Fin N ⊕ Fin N → ℝ) :
    MLPolyR.eval (block10 P) x * MLPolyR.eval (block01 P) x ≤
      MLPolyR.eval (block11 P) x * MLPolyR.eval (block00 P) x := by
  obtain ⟨_, F, hFstab, hFtend⟩ := hP
  let w : Fin N ⊕ Fin N → ℂ :=
    Sum.elim (fun i => (x (Sum.inl i) : ℂ)) (fun j => -(x (Sum.inr j) : ℂ))
  have hw : ∀ i, 0 ≤ (w i).im := by
    rintro (i | j) <;> simp [w]
  have heval_tend : ∀ (B : MLPolyC (Fin (N + 1) ⊕ Fin (N + 1)) → MLPolyC (Fin N ⊕ Fin N))
      (g : Finset (Fin N ⊕ Fin N) → Finset (Fin (N + 1) ⊕ Fin (N + 1))),
      (∀ G t, B G t = G (g t)) →
      Tendsto (fun ε => MLPolyC.eval (B (F ε)) w) (𝓝[>] 0) (𝓝 (MLPolyC.eval (B (negateR P)) w)) := by
    intro B g hB
    unfold MLPolyC.eval
    refine tendsto_finsetSum _ fun t _ => ?_
    simpa [hB] using (hFtend (g t)).mul_const (∏ i ∈ t, w i)
  have hA : Tendsto (fun ε => MLPolyC.eval (block11 (F ε)) w) (𝓝[>] 0)
      (𝓝 (-(MLPolyR.eval (block11 P) x : ℂ))) := by
    have h1 := heval_tend block11 _ (fun _ _ => rfl)
    have h2 : MLPolyC.eval (block11 (negateR P)) w = -(MLPolyR.eval (block11 P) x : ℂ) := by
      rw [negateR_block11]
      unfold MLPolyC.eval
      simp only [neg_mul, sum_neg_distrib]
      exact congrArg Neg.neg (negateR_eval_signed (block11 P) x)
    rwa [h2] at h1
  have hB : Tendsto (fun ε => MLPolyC.eval (block10 (F ε)) w) (𝓝[>] 0)
      (𝓝 (MLPolyR.eval (block10 P) x : ℂ)) := by
    have h1 := heval_tend block10 _ (fun _ _ => rfl)
    have h2 : MLPolyC.eval (block10 (negateR P)) w = (MLPolyR.eval (block10 P) x : ℂ) := by
      rw [negateR_block10]
      exact negateR_eval_signed (block10 P) x
    rwa [h2] at h1
  have hC : Tendsto (fun ε => MLPolyC.eval (block01 (F ε)) w) (𝓝[>] 0)
      (𝓝 (-(MLPolyR.eval (block01 P) x : ℂ))) := by
    have h1 := heval_tend block01 _ (fun _ _ => rfl)
    have h2 : MLPolyC.eval (block01 (negateR P)) w = -(MLPolyR.eval (block01 P) x : ℂ) := by
      rw [negateR_block01]
      unfold MLPolyC.eval
      simp only [neg_mul, sum_neg_distrib]
      exact congrArg Neg.neg (negateR_eval_signed (block01 P) x)
    rwa [h2] at h1
  have hD : Tendsto (fun ε => MLPolyC.eval (block00 (F ε)) w) (𝓝[>] 0)
      (𝓝 (MLPolyR.eval (block00 P) x : ℂ)) := by
    have h1 := heval_tend block00 _ (fun _ _ => rfl)
    have h2 : MLPolyC.eval (block00 (negateR P)) w = (MLPolyR.eval (block00 P) x : ℂ) := by
      rw [negateR_block00]
      exact negateR_eval_signed (block00 P) x
    rwa [h2] at h1
  have hdet := limit_bivariate_det_le
    (a := -(MLPolyR.eval (block11 P) x)) (b := MLPolyR.eval (block10 P) x)
    (c := -(MLPolyR.eval (block01 P) x)) (d := MLPolyR.eval (block00 P) x)
    (by simpa using hA) hB (by simpa using hC) hD
    (fun ε hε u v hu hv => by
      have hnz := hFstab ε hε (pairCons u v w) (by
        rintro (i | j)
        · refine Fin.cases hu (fun k => hw (Sum.inl k)) i
        · refine Fin.cases hv (fun k => hw (Sum.inr k)) j)
      rwa [MLPolyC.eval_pairCons] at hnz)
  linarith

/-- Anari–Oveis Gharan two-variable bistable inequality (Lemma 2.3): for `a, b, c, d ≥ 0`
with `b * c ≤ a * d` and `0 < α < 1`, if `M * (y * z)^α ≤ a*y*z + b*y + c*z + d` for all `y, z > 0`,
then `M * α^α * (1 - α)^(1 - α) ≤ a + d`. -/
lemma twovarbistable {a b c d α M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdet : b * c ≤ a * d) (hα0 : 0 < α) (hα1 : α < 1)
    (hM : ∀ y > 0, ∀ z > 0, M * (y * z) ^ α ≤ a * y * z + b * y + c * z + d) :
    M * (α ^ α * (1 - α) ^ (1 - α)) ≤ a + d := by
  have h1α : 0 < 1 - α := by linarith
  have hCpos : 0 < α ^ α * (1 - α) ^ (1 - α) :=
    mul_pos (rpow_pos_of_pos hα0 α) (rpow_pos_of_pos h1α (1 - α))
  -- First handle degenerate cases where `a = 0` or `d = 0`: then `M ≤ 0`.
  by_cases had : a = 0 ∨ d = 0
  · have hM0 : M ≤ 0 := by
      have hbc0 : b * c = 0 := le_antisymm (by rcases had with rfl | rfl <;> simpa using hdet)
        (mul_nonneg hb hc)
      rcases had with rfl | rfl
      · rcases mul_eq_zero.mp hbc0 with rfl | rfl
        · -- a = 0, b = 0: M * y^α ≤ c + d for all y > 0
          by_contra hpos; push Not at hpos
          let y : ℝ := ((c + d + 1) / M) ^ (1 / α)
          have hy : 0 < y := rpow_pos_of_pos (div_pos (by linarith) hpos) _
          have h1 := hM y hy 1 zero_lt_one
          rw [mul_one, show y ^ α = (c + d + 1) / M by
            dsimp only [y]
            rw [← rpow_mul (div_pos (by linarith) hpos).le, one_div_mul_cancel hα0.ne',
              rpow_one]] at h1
          rw [mul_div_cancel₀ _ hpos.ne'] at h1
          linarith
        · -- a = 0, c = 0: M * z^α ≤ b + d for all z > 0
          by_contra hpos; push Not at hpos
          let z : ℝ := ((b + d + 1) / M) ^ (1 / α)
          have hz : 0 < z := rpow_pos_of_pos (div_pos (by linarith) hpos) _
          have h1 := hM 1 zero_lt_one z hz
          rw [one_mul, show z ^ α = (b + d + 1) / M by
            dsimp only [z]
            rw [← rpow_mul (div_pos (by linarith) hpos).le, one_div_mul_cancel hα0.ne',
              rpow_one]] at h1
          rw [mul_div_cancel₀ _ hpos.ne'] at h1
          linarith
      · rcases mul_eq_zero.mp hbc0 with rfl | rfl
        · -- d = 0, b = 0: M * z^α ≤ (a + c) * z, i.e., M ≤ (a + c) * z^(1 - α)
          by_contra hpos; push Not at hpos
          let z : ℝ := (M / (a + c + 1)) ^ (1 / (1 - α))
          have hz : 0 < z := rpow_pos_of_pos (div_pos hpos (by linarith)) _
          have h1 := hM 1 zero_lt_one z hz
          rw [one_mul] at h1
          have hpow : z = z ^ α * z ^ (1 - α) := by
            rw [← rpow_add hz]; simp
          have hz1α : z ^ (1 - α) = M / (a + c + 1) := by
            dsimp only [z]
            rw [← rpow_mul (div_pos hpos (by linarith)).le, one_div_mul_cancel h1α.ne', rpow_one]
          have hle : M * z ^ α ≤ (a + c) * (z ^ α * (M / (a + c + 1))) := by
            calc M * z ^ α ≤ a * 1 * z + 0 * 1 + c * z + 0 := h1
              _ = (a + c) * z := by ring
              _ = (a + c) * (z ^ α * z ^ (1 - α)) := by rw [← hpow]
              _ = (a + c) * (z ^ α * (M / (a + c + 1))) := by rw [hz1α]
          have hza : 0 < z ^ α := rpow_pos_of_pos hz α
          have hle2 : M ≤ (a + c) * (M / (a + c + 1)) := by
            nlinarith
          have hlt2 : (a + c) * (M / (a + c + 1)) < M := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < a + c + 1)]
            nlinarith
          linarith
        · -- d = 0, c = 0: M * y^α ≤ (a + b) * y
          by_contra hpos; push Not at hpos
          let y : ℝ := (M / (a + b + 1)) ^ (1 / (1 - α))
          have hy : 0 < y := rpow_pos_of_pos (div_pos hpos (by linarith)) _
          have h1 := hM y hy 1 zero_lt_one
          rw [mul_one] at h1
          have hpow : y = y ^ α * y ^ (1 - α) := by
            rw [← rpow_add hy]; simp
          have hy1α : y ^ (1 - α) = M / (a + b + 1) := by
            dsimp only [y]
            rw [← rpow_mul (div_pos hpos (by linarith)).le, one_div_mul_cancel h1α.ne', rpow_one]
          have hle : M * y ^ α ≤ (a + b) * (y ^ α * (M / (a + b + 1))) := by
            calc M * y ^ α ≤ a * y * 1 + b * y + 0 * 1 + 0 := h1
              _ = (a + b) * y := by ring
              _ = (a + b) * (y ^ α * y ^ (1 - α)) := by rw [← hpow]
              _ = (a + b) * (y ^ α * (M / (a + b + 1))) := by rw [hy1α]
          have hya : 0 < y ^ α := rpow_pos_of_pos hy α
          have hle2 : M ≤ (a + b) * (M / (a + b + 1)) := by
            nlinarith
          have hlt2 : (a + b) * (M / (a + b + 1)) < M := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < a + b + 1)]
            nlinarith
          linarith
    have : M * (α ^ α * (1 - α) ^ (1 - α)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0 hCpos.le
    linarith
  -- Non-degenerate case: `a > 0` and `d > 0`.
  push Not at had
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm had.1)
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm had.2)
  -- Increase `(b, c)` to `(b₁, c₁)` with `b₁ > 0, c₁ > 0, b₁ * c₁ = a * d`.
  let b₁ : ℝ := if b = 0 then a * d / (c + 1) else b
  let c₁ : ℝ := a * d / b₁
  have hb₁_pos : 0 < b₁ := by
    dsimp only [b₁]
    split_ifs with hb0
    · exact div_pos (mul_pos hapos hdpos) (by linarith)
    · exact lt_of_le_of_ne hb (Ne.symm hb0)
  have hc₁_pos : 0 < c₁ := div_pos (mul_pos hapos hdpos) hb₁_pos
  have hb_le : b ≤ b₁ := by
    dsimp only [b₁]
    split_ifs with hb0
    · rw [hb0]; exact (div_pos (mul_pos hapos hdpos) (by linarith)).le
    · exact le_rfl
  have hc_le : c ≤ c₁ := by
    dsimp only [c₁, b₁]
    split_ifs with hb0
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (mul_pos hapos hdpos).ne']
      linarith
    · rw [le_div_iff₀ (lt_of_le_of_ne hb (Ne.symm hb0))]
      linarith
  have hbc₁ : b₁ * c₁ = a * d := mul_div_cancel₀ _ hb₁_pos.ne'
  -- Plug in `y = (α / (1 - α)) * (d / b₁)` and `z = (α / (1 - α)) * (d / c₁)`.
  let r : ℝ := α / (1 - α)
  have hrpos : 0 < r := div_pos hα0 h1α
  let y : ℝ := r * (d / b₁)
  let z : ℝ := r * (d / c₁)
  have hy : 0 < y := mul_pos hrpos (div_pos hdpos hb₁_pos)
  have hz : 0 < z := mul_pos hrpos (div_pos hdpos hc₁_pos)
  have hyz : y * z = r ^ 2 * (d / a) := by
    dsimp only [y, z]
    have hmul : d / b₁ * (d / c₁) = d ^ 2 / (b₁ * c₁) := by ring
    calc r * (d / b₁) * (r * (d / c₁))
        = r ^ 2 * (d / b₁ * (d / c₁)) := by ring
      _ = r ^ 2 * (d ^ 2 / (b₁ * c₁)) := by rw [hmul]
      _ = r ^ 2 * (d ^ 2 / (a * d)) := by rw [hbc₁]
      _ = r ^ 2 * (d / a) := by field_simp [hapos.ne', hdpos.ne']
  have hval : a * y * z + b₁ * y + c₁ * z + d = d / (1 - α) ^ 2 := by
    have h1 : a * y * z = d * r ^ 2 := by
      rw [mul_assoc, hyz]; field_simp [hapos.ne']
    have h2 : b₁ * y = d * r := by
      dsimp only [y]; field_simp [hb₁_pos.ne']
    have h3 : c₁ * z = d * r := by
      dsimp only [z]; field_simp [hc₁_pos.ne']
    rw [h1, h2, h3]
    dsimp only [r]
    field_simp [h1α.ne']
    ring
  have hM_step : M * (y * z) ^ α ≤ d / (1 - α) ^ 2 := by
    calc M * (y * z) ^ α ≤ a * y * z + b * y + c * z + d := hM y hy z hz
      _ ≤ a * y * z + b₁ * y + c₁ * z + d := by nlinarith
      _ = d / (1 - α) ^ 2 := hval
  -- Compute `(y * z)^α = r^(2*α) * d^α / a^α`, and deduce `M * C_α ≤ (a/α)^α * (d/(1-α))^(1-α) ≤ a + d`.
  have hyz_pow : (y * z) ^ α = (α ^ (2 * α) / (1 - α) ^ (2 * α)) * (d ^ α / a ^ α) := by
    rw [hyz, mul_rpow (sq_nonneg r) (div_nonneg hdpos.le hapos.le),
      div_rpow hdpos.le hapos.le]
    congr 1
    rw [← rpow_natCast r 2, ← rpow_mul hrpos.le, Nat.cast_ofNat]
    dsimp only [r]
    rw [div_rpow hα0.le h1α.le]
  have hCsq : (α ^ α * (1 - α) ^ (1 - α)) ^ 2 = α ^ (2 * α) * (1 - α) ^ (2 * (1 - α)) := by
    rw [mul_pow, ← rpow_natCast (α ^ α) 2, ← rpow_mul hα0.le,
      ← rpow_natCast ((1 - α) ^ (1 - α)) 2, ← rpow_mul h1α.le]
    norm_num [mul_comm]
  have h1α_pow : (1 - α) ^ (2 * α) * (1 - α) ^ (2 * (1 - α)) = (1 - α) ^ 2 := by
    rw [← rpow_add h1α]
    have : 2 * α + 2 * (1 - α) = (2 : ℕ) := by norm_num; ring
    rw [this, rpow_natCast]
  have hdd : d / d ^ α = d ^ (1 - α) := by
    rw [rpow_sub hdpos, rpow_one]
  have hM_bound : M * (α ^ α * (1 - α) ^ (1 - α)) ≤
      (a / α) ^ α * (d / (1 - α)) ^ (1 - α) := by
    have hden_pos : 0 < (y * z) ^ α := rpow_pos_of_pos (mul_pos hy hz) α
    have hM_le : M ≤ (d / (1 - α) ^ 2) / (y * z) ^ α := (le_div_iff₀ hden_pos).mpr hM_step
    have hmul := mul_le_mul_of_nonneg_right hM_le hCpos.le
    refine hmul.trans_eq ?_
    rw [hyz_pow, div_rpow hapos.le hα0.le, div_rpow hdpos.le h1α.le]
    have hα2 : α ^ (2 * α) = α ^ α * α ^ α := by
      rw [← rpow_add hα0]; ring_nf
    have h12 : (1 - α) ^ (2 * (1 - α)) = (1 - α) ^ (1 - α) * (1 - α) ^ (1 - α) := by
      rw [← rpow_add h1α]; ring_nf
    have h1α2 : (1 - α) ^ 2 = (1 - α) ^ (2 * α) * ((1 - α) ^ (1 - α) * (1 - α) ^ (1 - α)) := by
      rw [← h12, h1α_pow]
    have hda : d = d ^ α * d ^ (1 - α) := by
      rw [← rpow_add hdpos]; simp
    have hαne : α ^ α ≠ 0 := (rpow_pos_of_pos hα0 α).ne'
    have h1ne : (1 - α) ^ (1 - α) ≠ 0 := (rpow_pos_of_pos h1α (1 - α)).ne'
    have h12ne : (1 - α) ^ (2 * α) ≠ 0 := (rpow_pos_of_pos h1α (2 * α)).ne'
    have hane : a ^ α ≠ 0 := (rpow_pos_of_pos hapos α).ne'
    have hdne : d ^ α ≠ 0 := (rpow_pos_of_pos hdpos α).ne'
    rw [hα2, h1α2]
    nth_rw 1 [hda]
    field_simp [hαne, h1ne, h12ne, hane, hdne]
  have hamgm : (a / α) ^ α * (d / (1 - α)) ^ (1 - α) ≤ a + d := by
    have h := Real.geom_mean_le_arith_mean2_weighted hα0.le h1α.le
      (div_nonneg hapos.le hα0.le) (div_nonneg hdpos.le h1α.le) (by ring)
    calc (a / α) ^ α * (d / (1 - α)) ^ (1 - α)
        ≤ α * (a / α) + (1 - α) * (d / (1 - α)) := h
      _ = a + d := by
        rw [mul_div_cancel₀ _ hα0.ne', mul_div_cancel₀ _ h1α.ne']
  exact hM_bound.trans hamgm

/-- Diagonal sum of a real multilinear polynomial on `Fin N ⊕ Fin N`: sum over all `s : Finset (Fin N)`
of `P (s_L ∪ s_R)`. -/
noncomputable def diagSum {N : ℕ} (P : MLPolyR (Fin N ⊕ Fin N)) : ℝ :=
  ∑ s : Finset (Fin N), P (s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s.map ⟨Sum.inr, Sum.inr_injective⟩)

lemma diagSum_zero (P : MLPolyR (Fin 0 ⊕ Fin 0)) : diagSum P = P ∅ := by
  unfold diagSum
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro s _ hs; exact absurd (Subsingleton.elim s ∅) hs
  · intro h; exact absurd (mem_univ ∅) h

lemma diagSum_contractR {N : ℕ} (P : MLPolyR (Fin (N + 1) ⊕ Fin (N + 1))) :
    diagSum (contractR P) = diagSum P := by
  unfold diagSum contractR
  rw [sum_add_distrib]
  -- Partition `Finset (Fin (N + 1))` by `0 ∈ s` via `Fin.succ`!
  let embF : Fin N ↪ Fin (N + 1) := ⟨Fin.succ, Fin.succ_injective N⟩
  let e : (Bool × Finset (Fin N)) ≃ Finset (Fin (N + 1)) :=
    { toFun := fun ⟨b, t⟩ => if b then insert 0 (t.map embF) else t.map embF
      invFun := fun s => (decide ((0 : Fin (N + 1)) ∈ s), univ.filter (fun k => Fin.succ k ∈ s))
      left_inv := by
        rintro ⟨b, t⟩
        have h0 : (0 : Fin (N + 1)) ∉ t.map embF := by
          simp [embF, Fin.succ_ne_zero]
        cases b <;> refine Prod.ext ?_ ?_
        · simp [h0]
        · ext k; simp [embF]
        · simp
        · ext k; simp [mem_insert, embF, Fin.succ_ne_zero]
      right_inv := by
        intro s
        ext i
        by_cases h0 : (0 : Fin (N + 1)) ∈ s <;>
        refine Fin.cases (by simp [h0, embF, Fin.succ_ne_zero]) (fun k => ?_) i <;>
        simp [h0, embF, Fin.succ_ne_zero] }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [add_comm]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    simp only [e, Equiv.coe_fn_mk, ↓reduceIte, block11]
    congr 1
    ext x
    cases x with
    | inl i =>
      simp only [mem_insert, Finset.mem_map, mem_union, pairEmb, embF, Function.Embedding.coeFn_mk]
      constructor
      · rintro (h | h | ⟨(k | k), hk, h⟩)
        · simp at h; subst h; left; exact ⟨0, Or.inl rfl, rfl⟩
        · simp at h
        · simp [Sum.map] at h; subst h; left; exact ⟨Fin.succ k, Or.inr ⟨k, by simpa using hk, rfl⟩, rfl⟩
        · simp [Sum.map] at h
      · rintro (⟨a, (rfl | ⟨k, hk, rfl⟩), h⟩ | ⟨a, _, h⟩)
        · simp at h; subst h; left; rfl
        · simp at h; subst h; right; right; exact ⟨Sum.inl k, by simp [hk], rfl⟩
        · simp at h
    | inr j =>
      simp only [mem_insert, Finset.mem_map, mem_union, pairEmb, embF, Function.Embedding.coeFn_mk]
      constructor
      · rintro (h | h | ⟨(k | k), hk, h⟩)
        · simp at h
        · simp at h; subst h; right; exact ⟨0, Or.inl rfl, rfl⟩
        · simp [Sum.map] at h
        · simp [Sum.map] at h; subst h; right; exact ⟨Fin.succ k, Or.inr ⟨k, by simpa using hk, rfl⟩, rfl⟩
      · rintro (⟨a, _, h⟩ | ⟨a, (rfl | ⟨k, hk, rfl⟩), h⟩)
        · simp at h
        · simp at h; subst h; right; left; rfl
        · simp at h; subst h; right; right; exact ⟨Sum.inr k, by simp [hk], rfl⟩
  · refine sum_congr rfl fun t _ => ?_
    simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, block00]
    congr 1
    ext x
    cases x with
    | inl i =>
      simp only [Finset.mem_map, mem_union, pairEmb, embF, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨(k | k), hk, h⟩
        · simp [Sum.map] at h; subst h; left; exact ⟨Fin.succ k, ⟨k, by simpa using hk, rfl⟩, rfl⟩
        · simp [Sum.map] at h
      · rintro (⟨a, ⟨k, hk, rfl⟩, h⟩ | ⟨a, _, h⟩)
        · simp at h; subst h; exact ⟨Sum.inl k, by simp [hk], rfl⟩
        · simp at h
    | inr j =>
      simp only [Finset.mem_map, mem_union, pairEmb, embF, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨(k | k), hk, h⟩
        · simp [Sum.map] at h
        · simp [Sum.map] at h; subst h; right; exact ⟨Fin.succ k, ⟨k, by simpa using hk, rfl⟩, rfl⟩
      · rintro (⟨a, _, h⟩ | ⟨a, ⟨k, hk, rfl⟩, h⟩)
        · simp at h
        · simp at h; subst h; exact ⟨Sum.inr k, by simp [hk], rfl⟩

/-- Anari–Oveis Gharan multilinear bistable inequality (Theorem 2.1):
if `P : MLPolyR (Fin N ⊕ Fin N)` is bistable, `α : Fin N → ℝ` satisfies `0 < α k < 1`, and
`M * ∏ k, (y k * z k)^(α k) ≤ P.eval (Sum.elim y z)` for all positive `y, z`, then
`M * ∏ k, (α k)^(α k) * (1 - α k)^(1 - α k) ≤ diagSum P`. -/
theorem multilinear_bistable_bound {N : ℕ} (P : MLPolyR (Fin N ⊕ Fin N))
    (hP : IsBistable P) (α : Fin N → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1)
    {M : ℝ}
    (hM : ∀ y z : Fin N → ℝ, (∀ k, 0 < y k) → (∀ k, 0 < z k) →
      M * ∏ k, (y k * z k) ^ (α k) ≤ P.eval (Sum.elim y z)) :
    M * ∏ k, ((α k) ^ (α k) * (1 - α k) ^ (1 - α k)) ≤ diagSum P := by
  induction N generalizing M with
  | zero =>
    rw [diagSum_zero]
    have h0 := hM Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun k => k.elim0)
    have hev : P.eval (Sum.elim Fin.elim0 Fin.elim0) = P ∅ := by
      unfold MLPolyR.eval
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro s _ hs; exact absurd (Subsingleton.elim s ∅) hs
      · intro h; exact absurd (mem_univ ∅) h
    simpa [hev] using h0
  | succ N ih =>
    rw [← diagSum_contractR]
    let α' : Fin N → ℝ := fun k => α k.succ
    let c₀ : ℝ := (α 0) ^ (α 0) * (1 - α 0) ^ (1 - α 0)
    have hprod_split :
        ∏ k : Fin (N + 1), ((α k) ^ (α k) * (1 - α k) ^ (1 - α k)) =
          c₀ * ∏ k : Fin N, ((α' k) ^ (α' k) * (1 - α' k) ^ (1 - α' k)) := by
      rw [Fin.prod_univ_succ]
    rw [hprod_split, ← mul_assoc]
    refine ih (contractR P) (isBistable_contractR hP) α'
      (fun k => hα0 k.succ) (fun k => hα1 k.succ) (M := M * c₀) ?_
    intro y' z' hy' hz'
    let w : Fin N ⊕ Fin N → ℝ := Sum.elim y' z'
    have hw_nn : ∀ i, 0 ≤ w i := by rintro (i | j) <;> [exact (hy' i).le; exact (hz' j).le]
    have heval_nn : ∀ (Q : MLPolyR (Fin N ⊕ Fin N)), (∀ s, 0 ≤ Q s) → 0 ≤ Q.eval w := by
      intro Q hQ
      exact sum_nonneg fun s _ => mul_nonneg (hQ s) (prod_nonneg fun i _ => hw_nn i)
    have h_two := twovarbistable
      (a := MLPolyR.eval (block11 P) w) (b := MLPolyR.eval (block10 P) w)
      (c := MLPolyR.eval (block01 P) w) (d := MLPolyR.eval (block00 P) w)
      (α := α 0) (M := M * ∏ k : Fin N, (y' k * z' k) ^ (α' k))
      (heval_nn _ (fun t => hP.1 _)) (heval_nn _ (fun t => hP.1 _))
      (heval_nn _ (fun t => hP.1 _)) (heval_nn _ (fun t => hP.1 _))
      (isBistable_det_le hP w) (hα0 0) (hα1 0) ?_
    · have hcr : MLPolyR.eval (contractR P) w =
          MLPolyR.eval (block00 P) w + MLPolyR.eval (block11 P) w := by
        unfold contractR MLPolyR.eval
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t _ => by ring
      rw [hcr]
      have hcomm : M * c₀ * ∏ k : Fin N, (y' k * z' k) ^ (α' k) =
          (M * ∏ k : Fin N, (y' k * z' k) ^ (α' k)) * c₀ := by ring
      rw [hcomm]
      linarith
    · intro u hu v hv
      have h1 := hM (Fin.cons u y') (Fin.cons v z')
        (Fin.cases hu hy') (Fin.cases hv hz')
      have hsum_eq : Sum.elim (Fin.cons u y') (Fin.cons v z') = pairCons u v w := by
        ext x; cases x <;> rfl
      rw [hsum_eq, MLPolyR.eval_pairCons, Fin.prod_univ_succ] at h1
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      linarith

/-- Helper: a doubly stochastic matrix on `Fin n`. -/
def IsDoublyStochastic {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 1) ∧ (∀ j, ∑ i, Q i j = 1)

/-- Schrijver's 1998 inequality for strictly interior doubly stochastic matrices `0 < Q i j < 1`. -/
lemma schrijver_ineq_strict {n : ℕ} (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, Q i j = 1) (hcol : ∀ j, ∑ i, Q i j = 1)
    (h0 : ∀ i j, 0 < Q i j) (h1 : ∀ i j, Q i j < 1) :
    ∏ i, ∏ j, (1 - Q i j) ≤ Matrix.permanent (Matrix.of fun i j => Q i j * (1 - Q i j)) := by
  classical
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  -- Build the real multilinear polynomial `P` on `Fin (n*n) ⊕ Fin (n*n)` whose evaluation at `(y, z)`
  -- is `(∏ i, ∑ j, Q i j * y (e (i, j))) * (∏ j, ∑ i, (1 - Q i j) * z (e (i, j)))`.
  let rowSet (f : Fin n → Fin n) : Finset (Fin (n * n)) :=
    univ.image (fun i => e (i, f i))
  let colSet (g : Fin n → Fin n) : Finset (Fin (n * n)) :=
    univ.image (fun j => e (g j, j))
  let pCoeff (s : Finset (Fin (n * n))) : ℝ :=
    ∑ f ∈ univ.filter (fun f : Fin n → Fin n => rowSet f = s), ∏ i, Q i (f i)
  let qCoeff (t : Finset (Fin (n * n))) : ℝ :=
    ∑ g ∈ univ.filter (fun g : Fin n → Fin n => colSet g = t), ∏ j, (1 - Q (g j) j)
  let splitL (u : Finset (Fin (n * n) ⊕ Fin (n * n))) : Finset (Fin (n * n)) :=
    univ.filter (fun k => Sum.inl k ∈ u)
  let splitR (u : Finset (Fin (n * n) ⊕ Fin (n * n))) : Finset (Fin (n * n)) :=
    univ.filter (fun k => Sum.inr k ∈ u)
  let P : MLPolyR (Fin (n * n) ⊕ Fin (n * n)) :=
    fun u => pCoeff (splitL u) * qCoeff (splitR u)
  have hp_nn : ∀ s, 0 ≤ pCoeff s := fun s =>
    sum_nonneg fun f _ => prod_nonneg fun i _ => (h0 i (f i)).le
  have hq_nn : ∀ t, 0 ≤ qCoeff t := fun t =>
    sum_nonneg fun g _ => prod_nonneg fun j _ => by linarith [h1 (g j) j]
  have hP_nn : ∀ u, 0 ≤ P u := fun u => mul_nonneg (hp_nn _) (hq_nn _)
  -- Row/col sets have injective `i ↦ e (i, f i)` and `j ↦ e (g j, j)`.
  have hrow_inj : ∀ f : Fin n → Fin n, Function.Injective (fun i => e (i, f i)) := by
    intro f i₁ i₂ h
    exact (Prod.mk.inj (e.injective h)).1
  have hcol_inj : ∀ g : Fin n → Fin n, Function.Injective (fun j => e (g j, j)) := by
    intro g j₁ j₂ h
    exact (Prod.mk.inj (e.injective h)).2
  -- Key evaluation identity for `P` over `ℂ` (both `MLPolyR.eval` and `(negateR P).eval`).
  have hP_evalC : ∀ (y z : Fin (n * n) → ℂ),
      (negateR P).eval (Sum.elim y z) =
        (∏ i : Fin n, ∑ j : Fin n, (Q i j : ℂ) * y (e (i, j))) *
        (∏ j : Fin n, ∑ i : Fin n, ((1 - Q i j : ℝ) : ℂ) * (-z (e (i, j)))) := by
    intro y z
    -- Expand the two Fintype.prod_sum factors!
    rw [Fintype.prod_sum, Fintype.prod_sum, sum_mul_sum]
    -- Re-index `Finset (Fin (n*n) ⊕ Fin (n*n))` as `Finset (Fin (n*n)) × Finset (Fin (n*n))`.
    let eU : (Finset (Fin (n * n)) × Finset (Fin (n * n))) ≃
        Finset (Fin (n * n) ⊕ Fin (n * n)) :=
      { toFun := fun ⟨s, t⟩ =>
          s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ t.map ⟨Sum.inr, Sum.inr_injective⟩
        invFun := fun u => (splitL u, splitR u)
        left_inv := by
          rintro ⟨s, t⟩
          ext k <;> simp [splitL, splitR]
        right_inv := by
          intro u
          ext x
          cases x <;> simp [splitL, splitR] }
    unfold MLPolyC.eval
    rw [← Equiv.sum_comp eU]
    simp only [Fintype.sum_prod_type]
    -- Group `(f, g)` by `(rowSet f, colSet g)`.
    have hsplit_fg :
        ∑ f : Fin n → Fin n, ∑ g : Fin n → Fin n,
          (∏ i : Fin n, (Q i (f i) : ℂ) * y (e (i, f i))) *
          (∏ j : Fin n, ((1 - Q (g j) j : ℝ) : ℂ) * (-z (e (g j, j)))) =
        ∑ s : Finset (Fin (n * n)), ∑ t : Finset (Fin (n * n)),
          ∑ f ∈ univ.filter (fun f => rowSet f = s),
          ∑ g ∈ univ.filter (fun g => colSet g = t),
            (∏ i : Fin n, (Q i (f i) : ℂ) * y (e (i, f i))) *
            (∏ j : Fin n, ((1 - Q (g j) j : ℝ) : ℂ) * (-z (e (g j, j)))) := by
      have h1 : ∀ F : (Fin n → Fin n) → (Fin n → Fin n) → ℂ,
          ∑ f, ∑ g, F f g =
          ∑ s : Finset (Fin (n * n)), ∑ f ∈ univ.filter (fun f => rowSet f = s),
            ∑ t : Finset (Fin (n * n)), ∑ g ∈ univ.filter (fun g => colSet g = t), F f g := by
        intro F
        rw [← Finset.sum_fiberwise_of_maps_to (g := rowSet) (t := univ) (fun _ _ => mem_univ _)]
        refine sum_congr rfl fun s _ => sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := colSet) (t := univ) (fun _ _ => mem_univ _)]
      rw [h1]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
    rw [hsplit_fg]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    -- Check `eU (s, t)` on LHS!
    have hL : splitL (eU (s, t)) = s := by
      ext k; simp [eU, splitL]
    have hR : splitR (eU (s, t)) = t := by
      ext k; simp [eU, splitR]
    have hfiltR : ((eU (s, t)).filter (fun x => x.isRight)).card = t.card := by
      have heq : (eU (s, t)).filter (fun x => x.isRight) = t.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [eU]
      rw [heq, card_map]
    have hprod_eU : ∏ x ∈ eU (s, t), Sum.elim y z x = (∏ k ∈ s, y k) * (∏ k ∈ t, z k) := by
      change ∏ x ∈ s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ t.map ⟨Sum.inr, Sum.inr_injective⟩,
        Sum.elim y z x = _
      rw [Finset.prod_union (by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_map] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1
        obtain ⟨b, _, hb⟩ := hx2
        simp at hb)]
      rw [Finset.prod_map, Finset.prod_map]
      simp
    simp only [negateR, P, hL, hR, hfiltR, hprod_eU]
    simp only [pCoeff, qCoeff]
    push_cast
    have hRHS_f : ∀ f ∈ univ.filter (fun f => rowSet f = s),
        ∏ i : Fin n, (Q i (f i) : ℂ) * y (e (i, f i)) =
          (∏ i : Fin n, (Q i (f i) : ℂ)) * (∏ k ∈ s, y k) := by
      intro f hf
      rw [Finset.prod_mul_distrib]
      congr 1
      have hs : rowSet f = s := (mem_filter.mp hf).2
      rw [← hs, Finset.prod_image (fun i _ j _ h => hrow_inj f h)]
    have hRHS_g : ∀ g ∈ univ.filter (fun g => colSet g = t),
        ∏ j : Fin n, (1 - (Q (g j) j : ℂ)) * (-z (e (g j, j))) =
          ((-1 : ℂ) ^ t.card * ∏ j : Fin n, (1 - (Q (g j) j : ℂ))) * (∏ k ∈ t, z k) := by
      intro g hg
      have ht : colSet g = t := (mem_filter.mp hg).2
      have hcard : t.card = n := by
        rw [← ht, card_image_of_injective _ (hcol_inj g), card_univ, Fintype.card_fin]
      rw [Finset.prod_mul_distrib]
      have hneg : ∏ j : Fin n, -z (e (g j, j)) = (-1 : ℂ) ^ t.card * ∏ k ∈ t, z k := by
        rw [Finset.prod_neg, hcard, card_univ, Fintype.card_fin]
        congr 1
        rw [← ht, Finset.prod_image (fun i _ j _ h => hcol_inj g h)]
      rw [hneg]; ring
    trans (∑ f ∈ univ.filter (fun f => rowSet f = s),
      ∑ g ∈ univ.filter (fun g => colSet g = t),
        (((-1 : ℂ) ^ t.card * ((∏ i, (Q i (f i) : ℂ)) * (∏ j, (1 - (Q (g j) j : ℂ))))) *
          ((∏ k ∈ s, y k) * (∏ k ∈ t, z k))))
    · rw [sum_mul, mul_sum, sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [mul_sum, mul_sum, sum_mul]
    · refine sum_congr rfl fun f hf => sum_congr rfl fun g hg => ?_
      rw [hRHS_f f hf, hRHS_g g hg]
      ring
  -- Real evaluation identity `P.eval (Sum.elim y z)`!
  have hP_evalR : ∀ (y z : Fin (n * n) → ℝ),
      P.eval (Sum.elim y z) =
        (∏ i : Fin n, ∑ j : Fin n, Q i j * y (e (i, j))) *
        (∏ j : Fin n, ∑ i : Fin n, (1 - Q i j) * z (e (i, j))) := by
    intro y z
    have hc := hP_evalC (fun k => (y k : ℂ)) (fun k => -(z k : ℂ))
    have hleft : (negateR P).eval (Sum.elim (fun k => (y k : ℂ)) (fun k => -(z k : ℂ))) =
        (P.eval (Sum.elim y z) : ℂ) := by
      simpa using negateR_eval_signed P (Sum.elim y z)
    rw [hleft] at hc
    have hright : (∏ i : Fin n, ∑ j : Fin n, (Q i j : ℂ) * (y (e (i, j)) : ℂ)) *
        (∏ j : Fin n, ∑ i : Fin n, ((1 - Q i j : ℝ) : ℂ) * (- -(z (e (i, j)) : ℂ))) =
        (((∏ i : Fin n, ∑ j : Fin n, Q i j * y (e (i, j))) *
          (∏ j : Fin n, ∑ i : Fin n, (1 - Q i j) * z (e (i, j))) : ℝ) : ℂ) := by
      simp
    rw [hright] at hc
    exact Complex.ofReal_injective hc
  -- Prove `P` is `IsBistable`!
  have hP_bistable : IsBistable P := by
    apply isBistable_of_openUHP P hP_nn
    intro w hw
    have hw' : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      ext x; cases x <;> rfl
    rw [hw', hP_evalC]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · intro hzero
      have him := congrArg Complex.im hzero
      simp only [Complex.zero_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Function.comp_apply] at him
      have hpos : 0 < ∑ j : Fin n, Q i j * (w (Sum.inl (e (i, j)))).im :=
        Finset.sum_pos (fun j _ => mul_pos (h0 i j) (hw (Sum.inl (e (i, j)))))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      linarith
    · intro hzero
      have him := congrArg Complex.im hzero
      simp only [Complex.zero_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_im, zero_mul, add_zero, mul_neg, sum_neg_distrib,
        Function.comp_apply] at him
      have hpos : 0 < ∑ i : Fin n, (1 - Q i j) * (w (Sum.inr (e (i, j)))).im :=
        Finset.sum_pos (fun i _ => mul_pos (by linarith [h1 i j]) (hw (Sum.inr (e (i, j)))))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      linarith
  -- Compute `diagSum P = Matrix.permanent (Q * (1 - Q))`!
  have hdiag : diagSum P = Matrix.permanent (Matrix.of fun i j => Q i j * (1 - Q i j)) := by
    unfold diagSum
    -- Each `s` gets `pCoeff s * qCoeff s = ∑_{rowSet f = s} ∑_{colSet g = s} ...`
    have hsplit : ∀ s : Finset (Fin (n * n)),
        P (s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s.map ⟨Sum.inr, Sum.inr_injective⟩) =
          pCoeff s * qCoeff s := by
      intro s
      have hL : splitL (s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s.map ⟨Sum.inr, Sum.inr_injective⟩) = s := by
        ext k; simp [splitL]
      have hR : splitR (s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s.map ⟨Sum.inr, Sum.inr_injective⟩) = s := by
        ext k; simp [splitR]
      simp [P, hL, hR]
    simp_rw [hsplit]
    -- `∑ s, pCoeff s * qCoeff s = ∑_{(f, g) : rowSet f = colSet g} (∏ Q i (f i)) * (∏ (1 - Q (g j) j))`
    have hpair : ∑ s : Finset (Fin (n * n)), pCoeff s * qCoeff s =
        ∑ f : Fin n → Fin n, ∑ g : Fin n → Fin n,
          if rowSet f = colSet g then (∏ i, Q i (f i)) * (∏ j, (1 - Q (g j) j)) else 0 := by
      calc ∑ s : Finset (Fin (n * n)), pCoeff s * qCoeff s
          = ∑ s : Finset (Fin (n * n)),
              ∑ f ∈ univ.filter (fun f => rowSet f = s),
              ∑ g ∈ univ.filter (fun g => colSet g = s),
                (∏ i, Q i (f i)) * (∏ j, (1 - Q (g j) j)) := by
            refine sum_congr rfl fun s _ => ?_
            simp only [pCoeff, qCoeff]
            rw [sum_mul]
            refine sum_congr rfl fun f _ => ?_
            rw [mul_sum]
        _ = ∑ s : Finset (Fin (n * n)), ∑ f : Fin n → Fin n, ∑ g : Fin n → Fin n,
              if rowSet f = s ∧ colSet g = s then
                (∏ i, Q i (f i)) * (∏ j, (1 - Q (g j) j)) else 0 := by
            refine sum_congr rfl fun s _ => ?_
            simp only [sum_filter]
            refine sum_congr rfl fun f _ => ?_
            by_cases hf : rowSet f = s
            · simp [hf]
            · simp [hf]
        _ = ∑ f : Fin n → Fin n, ∑ g : Fin n → Fin n, ∑ s : Finset (Fin (n * n)),
              if rowSet f = s ∧ colSet g = s then
                (∏ i, Q i (f i)) * (∏ j, (1 - Q (g j) j)) else 0 := by
            rw [sum_comm]
            refine sum_congr rfl fun f _ => sum_comm
        _ = _ := by
            refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
            by_cases hfg : rowSet f = colSet g
            · rw [if_pos hfg, Finset.sum_eq_single (rowSet f)]
              · simp [hfg]
              · intro s _ hs; simp [Ne.symm hs]
              · intro h; exact absurd (mem_univ _) h
            · rw [if_neg hfg]
              refine Finset.sum_eq_zero fun s _ => ?_
              have : ¬ (rowSet f = s ∧ colSet g = s) := by
                rintro ⟨h1, h2⟩; exact hfg (h1.trans h2.symm)
              simp [this]
    rw [hpair]
    unfold Matrix.permanent
    symm
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun σ _ => ((σ.symm : Fin n → Fin n), (σ : Fin n → Fin n)))
      ?_ ?_ ?_ ?_
    · intro σ _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext k
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
      simp only [rowSet, colSet, mem_image, mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨i', rfl, rfl⟩; exact ⟨σ.symm i', by simp, rfl⟩
      · rintro ⟨j', rfl, rfl⟩; exact ⟨σ j', rfl, by simp⟩
    · intro σ₁ _ σ₂ _ h
      exact Equiv.ext (congrFun (Prod.mk.inj h).2)
    · intro fg hfg
      have heq : rowSet fg.1 = colSet fg.2 := (mem_filter.mp hfg).2
      have hgf : Function.LeftInverse fg.1 fg.2 := by
        intro j
        have hmem : e (fg.2 j, j) ∈ rowSet fg.1 := heq.symm ▸ mem_image.mpr ⟨j, mem_univ j, rfl⟩
        obtain ⟨i, _, hi⟩ := mem_image.mp hmem
        obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective hi)
        rwa [← h1]
      have hfg_inv : Function.RightInverse fg.1 fg.2 := by
        intro i
        have hmem : e (i, fg.1 i) ∈ colSet fg.2 := heq ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩
        obtain ⟨j, _, hj⟩ := mem_image.mp hmem
        obtain ⟨h1, h2⟩ := Prod.mk.inj (e.injective hj)
        rwa [← h2]
      exact ⟨⟨fg.2, fg.1, hgf, hfg_inv⟩, mem_univ _, rfl⟩
    · intro σ _
      simp only [Matrix.of_apply]
      rw [Finset.prod_mul_distrib]
      congr 1
      symm
      rw [← Equiv.prod_comp σ]
      refine prod_congr rfl fun j _ => by simp
  -- Apply `multilinear_bistable_bound` with `α k = Q (e.symm k).1 (e.symm k).2`!
  let α : Fin (n * n) → ℝ := fun k => Q (e.symm k).1 (e.symm k).2
  let M : ℝ := ∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) / Q i j) ^ (Q i j)
  have hmain := multilinear_bistable_bound P hP_bistable α
    (fun k => h0 _ _) (fun k => h1 _ _) (M := M) ?_
  · rw [hdiag] at hmain
    refine le_trans ?_ hmain
    apply le_of_eq
    have hprod_α : ∏ k : Fin (n * n), ((α k) ^ (α k) * (1 - α k) ^ (1 - α k)) =
        ∏ i : Fin n, ∏ j : Fin n, ((Q i j) ^ (Q i j) * (1 - Q i j) ^ (1 - Q i j)) := by
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
      refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => by simp [α]
    rw [hprod_α]
    dsimp only [M]
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have hq0 : 0 < Q i j := h0 i j
    have h1q : 0 < 1 - Q i j := by linarith [h1 i j]
    rw [div_rpow h1q.le hq0.le]
    have hqne : (Q i j) ^ (Q i j) ≠ 0 := (rpow_pos_of_pos hq0 _).ne'
    calc 1 - Q i j
        = (1 - Q i j) ^ (1 - Q i j + Q i j) := by rw [sub_add_cancel, rpow_one]
      _ = (1 - Q i j) ^ (1 - Q i j) * (1 - Q i j) ^ (Q i j) := rpow_add h1q _ _
      _ = (1 - Q i j) ^ (Q i j) / (Q i j) ^ (Q i j) *
            ((Q i j) ^ (Q i j) * (1 - Q i j) ^ (1 - Q i j)) := by field_simp [hqne]
  · intro y z hy hz
    rw [hP_evalR]
    -- Apply weighted AM-GM to each row `i` of `y` and each col `j` of `z`!
    have hrow_amgm : ∏ i : Fin n, ∏ j : Fin n, (y (e (i, j))) ^ (Q i j) ≤
        ∏ i : Fin n, ∑ j : Fin n, Q i j * y (e (i, j)) := by
      refine Finset.prod_le_prod (fun i _ => prod_nonneg fun j _ => rpow_nonneg (hy _).le _)
        fun i _ => ?_
      exact Real.geom_mean_le_arith_mean_weighted univ (fun j => Q i j)
        (fun j => y (e (i, j))) (fun j _ => (h0 i j).le) (hrow i) (fun j _ => (hy _).le)
    have hcol_amgm : M * ∏ i : Fin n, ∏ j : Fin n, (z (e (i, j))) ^ (Q i j) ≤
        ∏ j : Fin n, ∑ i : Fin n, (1 - Q i j) * z (e (i, j)) := by
      have hcomm : M * ∏ i : Fin n, ∏ j : Fin n, (z (e (i, j))) ^ (Q i j) =
          ∏ j : Fin n, ∏ i : Fin n, (((1 - Q i j) / Q i j) * z (e (i, j))) ^ (Q i j) := by
        dsimp only [M]
        rw [Finset.prod_comm (f := fun i j => ((1 - Q i j) / Q i j) ^ (Q i j)),
          Finset.prod_comm (f := fun i j => (z (e (i, j))) ^ (Q i j)),
          ← Finset.prod_mul_distrib]
        refine prod_congr rfl fun j _ => ?_
        rw [← Finset.prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [mul_rpow (div_nonneg (by linarith [h1 i j]) (h0 i j).le) (hz _).le]
      rw [hcomm]
      refine Finset.prod_le_prod
        (fun j _ => prod_nonneg fun i _ =>
          rpow_nonneg (mul_nonneg (div_nonneg (by linarith [h1 i j]) (h0 i j).le) (hz _).le) _)
        fun j _ => ?_
      have hstep := Real.geom_mean_le_arith_mean_weighted univ (fun i => Q i j)
        (fun i => ((1 - Q i j) / Q i j) * z (e (i, j)))
        (fun i _ => (h0 i j).le) (hcol j)
        (fun i _ => mul_nonneg (div_nonneg (by linarith [h1 i j]) (h0 i j).le) (hz _).le)
      refine hstep.trans_eq ?_
      refine sum_congr rfl fun i _ => ?_
      have hqne : Q i j ≠ 0 := (h0 i j).ne'
      field_simp [hqne]
    have hprod_yz : ∏ k : Fin (n * n), (y k * z k) ^ (α k) =
        (∏ i : Fin n, ∏ j : Fin n, (y (e (i, j))) ^ (Q i j)) *
        (∏ i : Fin n, ∏ j : Fin n, (z (e (i, j))) ^ (Q i j)) := by
      rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
      simp only [α, Equiv.symm_apply_apply]
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun j _ => mul_rpow (hy _).le (hz _).le
    rw [hprod_yz]
    calc M * ((∏ i, ∏ j, y (e (i, j)) ^ Q i j) * (∏ i, ∏ j, z (e (i, j)) ^ Q i j))
        = (∏ i, ∏ j, y (e (i, j)) ^ Q i j) * (M * ∏ i, ∏ j, z (e (i, j)) ^ Q i j) := by ring
      _ ≤ (∏ i, ∑ j, Q i j * y (e (i, j))) * (∏ j, ∑ i, (1 - Q i j) * z (e (i, j))) :=
          mul_le_mul hrow_amgm hcol_amgm
            (mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun j _ =>
              rpow_nonneg (div_nonneg (by linarith [h1 i j]) (h0 i j).le) _)
              (prod_nonneg fun i _ => prod_nonneg fun j _ => rpow_nonneg (hz _).le _))
            (prod_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (h0 i j).le (hy _).le)

/-- Schrijver's 1998 inequality for any doubly stochastic matrix `Q`. -/
theorem schrijver_ineq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsDoublyStochastic Q) :
    ∏ i, ∏ j, (1 - Q i j) ≤ Matrix.permanent (Matrix.of fun i j => Q i j * (1 - Q i j)) := by
  obtain ⟨hnn, hrow, hcol⟩ := hQ
  match n with
  | 0 => simp [Matrix.permanent]
  | 1 =>
    have h00 : Q 0 0 = 1 := by simpa using hrow 0
    simp [Matrix.permanent, h00]
  | m + 2 =>
    have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    let Qδ (δ : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      Matrix.of fun i j => (1 - δ) * Q i j + δ / ((m + 2 : ℕ) : ℝ)
    have hle_δ : ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∏ i, ∏ j, (1 - Qδ δ i j) ≤
          Matrix.permanent (Matrix.of fun i j => Qδ δ i j * (1 - Qδ δ i j)) := by
      intro δ hδ0 hδ1
      have hQ_le1 : ∀ i j, Q i j ≤ 1 := fun i j => by
        rw [← hrow i]
        exact single_le_sum (fun j' _ => hnn i j') (mem_univ j)
      refine schrijver_ineq_strict (by omega) (Qδ δ) ?_ ?_ ?_ ?_
      · intro i
        simp only [Qδ, Matrix.of_apply, sum_add_distrib, ← mul_sum, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hrow i]
        field_simp [hn_pos.ne']
        ring
      · intro j
        simp only [Qδ, Matrix.of_apply, sum_add_distrib, ← mul_sum, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hcol j]
        field_simp [hn_pos.ne']
        ring
      · intro i j
        simp only [Qδ, Matrix.of_apply]
        have : 0 ≤ (1 - δ) * Q i j := mul_nonneg (by linarith) (hnn i j)
        have : 0 < δ / ((m + 2 : ℕ) : ℝ) := div_pos hδ0 hn_pos
        linarith
      · intro i j
        simp only [Qδ, Matrix.of_apply]
        have h1 : (1 - δ) * Q i j ≤ 1 - δ := by nlinarith [hQ_le1 i j]
        have h2 : δ / ((m + 2 : ℕ) : ℝ) < δ := by
          rw [div_lt_iff₀ hn_pos]
          have : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
            have : 1 < m + 2 := by omega
            exact_mod_cast this
          nlinarith
        linarith
    have hcontL : Continuous (fun δ : ℝ => ∏ i : Fin (m + 2), ∏ j : Fin (m + 2), (1 - Qδ δ i j)) := by
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      dsimp only [Qδ, Matrix.of_apply]
      fun_prop
    have hcontR : Continuous (fun δ : ℝ =>
        Matrix.permanent (Matrix.of fun i j => Qδ δ i j * (1 - Qδ δ i j))) := by
      unfold Matrix.permanent
      refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => ?_
      dsimp only [Qδ, Matrix.of_apply]
      fun_prop
    have hL0 : (∏ i : Fin (m + 2), ∏ j : Fin (m + 2), (1 - Qδ 0 i j)) =
        ∏ i, ∏ j, (1 - Q i j) := by
      simp [Qδ]
    have hR0 : Matrix.permanent (Matrix.of fun i j => Qδ 0 i j * (1 - Qδ 0 i j)) =
        Matrix.permanent (Matrix.of fun i j => Q i j * (1 - Q i j)) := by
      simp [Qδ]
    rw [← hL0, ← hR0]
    have hTL : Tendsto (fun δ : ℝ => ∏ i : Fin (m + 2), ∏ j : Fin (m + 2), (1 - Qδ δ i j))
        (𝓝[>] 0) (𝓝 (∏ i : Fin (m + 2), ∏ j : Fin (m + 2), (1 - Qδ 0 i j))) :=
      hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hTR : Tendsto (fun δ : ℝ =>
        Matrix.permanent (Matrix.of fun i j => Qδ δ i j * (1 - Qδ δ i j)))
        (𝓝[>] 0) (𝓝 (Matrix.permanent (Matrix.of fun i j => Qδ 0 i j * (1 - Qδ 0 i j)))) :=
      hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hTL hTR ?_
    have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    exact (hev1.and hev2).mono fun δ ⟨h1, h2⟩ => hle_δ δ h1 h2

/- ## Part 2: Gurvits's 2011 Bethe Entropy Inequality and `t`-fold Replication -/

/-- Auxiliary `t * log t` (continuous on `ℝ`, `0` at `0` and `1`). -/
noncomputable def xlogx (t : ℝ) : ℝ := t * Real.log t

lemma continuous_xlogx : Continuous xlogx := Real.continuous_mul_log

/-- Bethe free energy functional `Φ(P, V) = ∑_{i,j} ((1 - V_{ij}) log(1 - V_{ij}) - V_{ij} log V_{ij} + V_{ij} log P_{ij})`. -/
noncomputable def betheObj {n : ℕ} (P V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (xlogx (1 - V i j) - xlogx (V i j) + V i j * Real.log (P i j))

lemma exp_betheObj_entry {p v : ℝ} (hp : 0 < p) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.exp (xlogx (1 - v) - xlogx v + v * Real.log p) =
      (1 - v) ^ (1 - v) * (p / v) ^ v := by
  rcases hv0.eq_or_lt with rfl | hvpos
  · simp [xlogx]
  rcases hv1.eq_or_lt with rfl | hvlt1
  · simp [xlogx, Real.exp_log hp]
  have h1v : 0 < 1 - v := by linarith
  have hpv : 0 < p / v := div_pos hp hvpos
  rw [rpow_def_of_pos h1v, rpow_def_of_pos hpv, ← Real.exp_add]
  congr 1
  rw [Real.log_div hp.ne' hvpos.ne']
  unfold xlogx
  ring

lemma exp_betheObj {n : ℕ} {P V : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, 0 < P i j) (hV : IsDoublyStochastic V) :
    Real.exp (betheObj P V) =
      ∏ i : Fin n, ∏ j : Fin n, ((1 - V i j) ^ (1 - V i j) * (P i j / V i j) ^ (V i j)) := by
  unfold betheObj
  simp only [Real.exp_sum]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have hle1 : V i j ≤ 1 := by
    rw [← hV.2.1 i]
    exact single_le_sum (fun j' _ => hV.1 i j') (mem_univ j)
  exact exp_betheObj_entry (hP i j) (hV.1 i j) hle1

lemma permanent_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.permanent A ≤ Matrix.permanent B := by
  unfold Matrix.permanent
  refine sum_le_sum fun σ _ => prod_le_prod (fun i _ => hA (σ i) i) (fun i _ => hAB (σ i) i)

lemma permanent_scale {n : ℕ} (a b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.permanent (Matrix.of fun i j => a i * b j * M i j) =
      (∏ i, a i) * (∏ j, b j) * Matrix.permanent M := by
  unfold Matrix.permanent
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib]
  have hσ : ∏ j : Fin n, a (σ j) = ∏ i : Fin n, a i := Equiv.prod_comp σ a
  rw [hσ]

lemma permanent_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℝ) :
    Matrix.permanent (Matrix.of fun i j => M (e i) (e j)) = Matrix.permanent M := by
  unfold Matrix.permanent
  let ePerm : Equiv.Perm α ≃ Equiv.Perm β := Equiv.permCongr e
  rw [← Equiv.sum_comp ePerm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [← Equiv.prod_comp e]
  refine prod_congr rfl fun i _ => ?_
  simp [ePerm, Equiv.permCongr_apply]

/-- Equivalence between `Fin m` and `{x : Fin (m + 1) // x ≠ i₀}` via `Fin.succAbove`. -/
noncomputable def succAboveEquiv {m : ℕ} (i₀ : Fin (m + 1)) : Fin m ≃ {x : Fin (m + 1) // x ≠ i₀} :=
  Equiv.ofBijective (fun k => ⟨i₀.succAbove k, Fin.succAbove_ne i₀ k⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ => by
       obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hy
       exact ⟨k, Subtype.ext hk⟩⟩

/-- Removing row `i₀` and column `j₀` gives a lower bound `P i₀ j₀ * per(P') ≤ per(P)`
for nonnegative `P`. -/
lemma permanent_minor_le {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (i₀ j₀ : Fin (m + 1)) :
    P i₀ j₀ * Matrix.permanent (Matrix.of fun i j => P (i₀.succAbove i) (j₀.succAbove j)) ≤
      Matrix.permanent P := by
  unfold Matrix.permanent
  rw [mul_sum]
  let eqI : {x : Fin (m + 1) // x ≠ i₀} ≃ Fin m := (succAboveEquiv i₀).symm
  let eqJ : {x : Fin (m + 1) // x ≠ j₀} ≃ Fin m := (succAboveEquiv j₀).symm
  let liftPerm (σ' : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun j =>
        if h : j = j₀ then i₀ else i₀.succAbove (σ' (eqJ ⟨j, h⟩))
      invFun := fun i =>
        if h : i = i₀ then j₀ else j₀.succAbove (σ'.symm (eqI ⟨i, h⟩))
      left_inv := by
        intro j
        by_cases hj : j = j₀
        · simp [hj]
        · have hne : i₀.succAbove (σ' (eqJ ⟨j, hj⟩)) ≠ i₀ := Fin.succAbove_ne i₀ _
          simp only [dif_neg hj, dif_neg hne]
          have h1 : eqI ⟨i₀.succAbove (σ' (eqJ ⟨j, hj⟩)), hne⟩ = σ' (eqJ ⟨j, hj⟩) := by
            dsimp only [eqI]
            exact (succAboveEquiv i₀).symm_apply_apply _
          rw [h1, Equiv.symm_apply_apply]
          have h2 : j₀.succAbove (eqJ ⟨j, hj⟩) = j := by
            dsimp only [eqJ]
            exact congrArg Subtype.val ((succAboveEquiv j₀).apply_symm_apply ⟨j, hj⟩)
          exact h2
      right_inv := by
        intro i
        by_cases hi : i = i₀
        · simp [hi]
        · have hne : j₀.succAbove (σ'.symm (eqI ⟨i, hi⟩)) ≠ j₀ := Fin.succAbove_ne j₀ _
          simp only [dif_neg hi, dif_neg hne]
          have h1 : eqJ ⟨j₀.succAbove (σ'.symm (eqI ⟨i, hi⟩)), hne⟩ = σ'.symm (eqI ⟨i, hi⟩) := by
            dsimp only [eqJ]
            exact (succAboveEquiv j₀).symm_apply_apply _
          rw [h1, Equiv.apply_symm_apply]
          have h2 : i₀.succAbove (eqI ⟨i, hi⟩) = i := by
            dsimp only [eqI]
            exact congrArg Subtype.val ((succAboveEquiv i₀).apply_symm_apply ⟨i, hi⟩)
          exact h2 }
  have hlift_inj : Function.Injective liftPerm := by
    intro σ₁ σ₂ h
    refine Equiv.ext fun k => ?_
    have hk := Equiv.congr_fun h (j₀.succAbove k)
    have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
    simp only [liftPerm, Equiv.coe_fn_mk, dif_neg hne] at hk
    have hjk : eqJ ⟨j₀.succAbove k, hne⟩ = k := (succAboveEquiv j₀).symm_apply_apply k
    rw [hjk] at hk
    exact Fin.succAbove_right_injective hk
  have hterm : ∀ σ' : Equiv.Perm (Fin m),
      P i₀ j₀ * ∏ k : Fin m, P (i₀.succAbove (σ' k)) (j₀.succAbove k) =
        ∏ j : Fin (m + 1), P (liftPerm σ' j) j := by
    intro σ'
    rw [Fin.prod_univ_succAbove _ j₀]
    congr 1
    · simp [liftPerm]
    · refine prod_congr rfl fun k _ => ?_
      have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
      have hjk : eqJ ⟨j₀.succAbove k, hne⟩ = k := (succAboveEquiv j₀).symm_apply_apply k
      simp [liftPerm, hjk]
  calc ∑ σ' : Equiv.Perm (Fin m), P i₀ j₀ * ∏ k : Fin m, (Matrix.of fun i j =>
          P (i₀.succAbove i) (j₀.succAbove j)) (σ' k) k
      = ∑ σ' : Equiv.Perm (Fin m), ∏ j : Fin (m + 1), P (liftPerm σ' j) j := by
        refine sum_congr rfl fun σ' _ => by simpa [Matrix.of_apply] using hterm σ'
    _ = ∑ σ ∈ univ.image liftPerm, ∏ j : Fin (m + 1), P (σ j) j := by
        rw [Finset.sum_image (fun a _ b _ h => hlift_inj h)]
    _ ≤ ∑ σ : Equiv.Perm (Fin (m + 1)), ∏ j : Fin (m + 1), P (σ j) j :=
        sum_le_univ_sum_of_nonneg fun σ => prod_nonneg fun j _ => hP (σ j) j

/-- Lagrange multipliers via the first isomorphism theorem + linear extension:
if a linear functional `φ` vanishes on `ker L`, then `φ = ψ ∘ L` for some `ψ`. -/
lemma linear_factor_of_ker_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker L ≤ LinearMap.ker φ) :
    ∃ ψ : F →ₗ[ℝ] ℝ, ∀ x : E, ψ (L x) = φ x := by
  let φQ : (E ⧸ LinearMap.ker L) →ₗ[ℝ] ℝ := Submodule.liftQ (LinearMap.ker L) φ hker
  let ψ₀ : LinearMap.range L →ₗ[ℝ] ℝ := φQ.comp (LinearMap.quotKerEquivRange L).symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ψ₀
  refine ⟨ψ, fun x => ?_⟩
  have hmem : L x ∈ LinearMap.range L := ⟨x, rfl⟩
  have h1 : ψ (L x) = ψ₀ ⟨L x, hmem⟩ := by
    have := LinearMap.congr_fun hψ ⟨L x, hmem⟩
    simpa [LinearMap.comp_apply, Submodule.coe_subtype] using this
  rw [h1]
  have h2 : (LinearMap.quotKerEquivRange L).symm ⟨L x, hmem⟩ = Submodule.Quotient.mk x := by
    apply (LinearMap.quotKerEquivRange L).injective
    simp
  simp [ψ₀, h2, φQ]

/-- Gurvits's 2011 Bethe entropy inequality for strictly positive `P` (`∀ i j, 0 < P i j`). -/
lemma bethe_ineq_pos : ∀ {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 < P i j) → IsDoublyStochastic Q →
    Real.exp (betheObj P Q) ≤ Matrix.permanent P := by
  intro n
  induction n with
  | zero =>
    intro P Q _ _
    simp [betheObj, Matrix.permanent]
  | succ m ih =>
    intro P Q hP hQ
    -- Compactness of the Birkhoff polytope `Ω` in `Matrix (Fin (m+1)) (Fin (m+1)) ℝ`.
    let Ω : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := {V | IsDoublyStochastic V}
    have hΩ_comp : IsCompact Ω := by
      let box : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
        Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
      have hbox : IsCompact box :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hsub : Ω ⊆ box := by
        intro V hV i _ j _
        refine ⟨hV.1 i j, ?_⟩
        rw [← hV.2.1 i]
        exact single_le_sum (fun j' _ => hV.1 i j') (mem_univ j)
      have hclosed : IsClosed Ω := by
        have h1 : IsClosed {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | ∀ i j, 0 ≤ V i j} := by
          have : {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | ∀ i j, 0 ≤ V i j} =
              ⋂ i, ⋂ j, {V | 0 ≤ V i j} := by ext V; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_iInter fun j =>
            isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
        have h2 : IsClosed {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | ∀ i, ∑ j, V i j = 1} := by
          have : {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | ∀ i, ∑ j, V i j = 1} =
              ⋂ i, {V | ∑ j, V i j = 1} := by ext V; simp
          rw [this]
          exact isClosed_iInter fun i =>
            isClosed_eq (continuous_finsetSum _ fun j _ =>
              (continuous_apply j).comp (continuous_apply i)) continuous_const
        have h3 : IsClosed {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | ∀ j, ∑ i, V i j = 1} := by
          have : {V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ | ∀ j, ∑ i, V i j = 1} =
              ⋂ j, {V | ∑ i, V i j = 1} := by ext V; simp
          rw [this]
          exact isClosed_iInter fun j =>
            isClosed_eq (continuous_finsetSum _ fun i _ =>
              (continuous_apply j).comp (continuous_apply i)) continuous_const
        have heq : Ω = {V | ∀ i j, 0 ≤ V i j} ∩ ({V | ∀ i, ∑ j, V i j = 1} ∩
            {V | ∀ j, ∑ i, V i j = 1}) := by
          ext V; simp [Ω, IsDoublyStochastic]
        rw [heq]
        exact h1.inter (h2.inter h3)
      exact hbox.of_isClosed_subset hclosed hsub
    have hcont : Continuous (fun V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => betheObj P V) := by
      unfold betheObj
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hVij : Continuous (fun V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => V i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact ((continuous_xlogx.comp (continuous_const.sub hVij)).sub
        (continuous_xlogx.comp hVij)).add (hVij.mul continuous_const)
    obtain ⟨V, hVΩ, hVmax⟩ := hΩ_comp.exists_isMaxOn ⟨Q, hQ⟩ hcont.continuousOn
    have hV : IsDoublyStochastic V := hVΩ
    have hQleV : betheObj P Q ≤ betheObj P V := hVmax hQ
    refine (Real.exp_le_exp.mpr hQleV).trans ?_
    have hV_le1 : ∀ i j, V i j ≤ 1 := fun i j => by
      rw [← hV.2.1 i]
      exact single_le_sum (fun j' _ => hV.1 i j') (mem_univ j)
    -- Case 1: Some entry `V i₀ j₀ = 1` -> reduce to `m × m` minor!
    by_cases h1 : ∃ i₀ j₀ : Fin (m + 1), V i₀ j₀ = 1
    · obtain ⟨i₀, j₀, hV1⟩ := h1
      have hrow0 : ∀ j, j ≠ j₀ → V i₀ j = 0 := by
        intro j hj
        have hsum := hV.2.1 i₀
        have hsplit : ∑ k : Fin (m + 1), V i₀ k = V i₀ j₀ + ∑ k ∈ univ.erase j₀, V i₀ k :=
          (Finset.add_sum_erase univ (fun k => V i₀ k) (mem_univ j₀)).symm
        rw [hsplit, hV1] at hsum
        have hrest0 : ∑ k ∈ univ.erase j₀, V i₀ k = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hV.1 i₀ k)).mp hrest0 j
          (mem_erase.mpr ⟨hj, mem_univ j⟩)
      have hcol0 : ∀ i, i ≠ i₀ → V i j₀ = 0 := by
        intro i hi
        have hsum := hV.2.2 j₀
        have hsplit : ∑ k : Fin (m + 1), V k j₀ = V i₀ j₀ + ∑ k ∈ univ.erase i₀, V k j₀ :=
          (Finset.add_sum_erase univ (fun k => V k j₀) (mem_univ i₀)).symm
        rw [hsplit, hV1] at hsum
        have hrest0 : ∑ k ∈ univ.erase i₀, V k j₀ = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hV.1 k j₀)).mp hrest0 i
          (mem_erase.mpr ⟨hi, mem_univ i⟩)
      let P' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => P (i₀.succAbove i) (j₀.succAbove j)
      let V' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => V (i₀.succAbove i) (j₀.succAbove j)
      have hP' : ∀ i j, 0 < P' i j := fun i j => hP _ _
      have hV' : IsDoublyStochastic V' := by
        refine ⟨fun i j => hV.1 _ _, fun i => ?_, fun j => ?_⟩
        · have hs := hV.2.1 (i₀.succAbove i)
          rw [Fin.sum_univ_succAbove _ j₀] at hs
          rw [hcol0 (i₀.succAbove i) (Fin.succAbove_ne i₀ i), zero_add] at hs
          simpa [V'] using hs
        · have hs := hV.2.2 (j₀.succAbove j)
          rw [Fin.sum_univ_succAbove _ i₀] at hs
          rw [hrow0 (j₀.succAbove j) (Fin.succAbove_ne j₀ j), zero_add] at hs
          simpa [V'] using hs
      have hobj_split : betheObj P V = Real.log (P i₀ j₀) + betheObj P' V' := by
        unfold betheObj
        rw [Fin.sum_univ_succAbove _ i₀]
        have hrow_i0 : ∑ j : Fin (m + 1),
            (xlogx (1 - V i₀ j) - xlogx (V i₀ j) + V i₀ j * Real.log (P i₀ j)) =
            Real.log (P i₀ j₀) := by
          rw [Fin.sum_univ_succAbove _ j₀]
          have hzero : ∑ k : Fin m, (xlogx (1 - V i₀ (j₀.succAbove k)) -
              xlogx (V i₀ (j₀.succAbove k)) + V i₀ (j₀.succAbove k) * Real.log (P i₀ (j₀.succAbove k))) = 0 := by
            refine sum_eq_zero fun k _ => ?_
            rw [hrow0 _ (Fin.succAbove_ne j₀ k)]
            simp [xlogx]
          rw [hzero, add_zero, hV1]
          simp [xlogx]
        rw [hrow_i0]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succAbove _ j₀]
        have hcol_j0 : xlogx (1 - V (i₀.succAbove i) j₀) - xlogx (V (i₀.succAbove i) j₀) +
            V (i₀.succAbove i) j₀ * Real.log (P (i₀.succAbove i) j₀) = 0 := by
          rw [hcol0 _ (Fin.succAbove_ne i₀ i)]
          simp [xlogx]
        rw [hcol_j0, zero_add]
        simp [P', V']
      rw [hobj_split, Real.exp_add, Real.exp_log (hP i₀ j₀)]
      exact (mul_le_mul_of_nonneg_left (ih P' V' hP' hV') (hP i₀ j₀).le).trans
        (permanent_minor_le P (fun i j => (hP i j).le) i₀ j₀)
    -- Case 2: Every entry satisfies `V i j < 1`!
    push Not at h1
    have hV_lt1 : ∀ i j, V i j < 1 := fun i j => lt_of_le_of_ne (hV_le1 i j) (h1 i j)
    let S : Finset (Fin (m + 1) × Fin (m + 1)) := univ.filter (fun p => 0 < V p.1 p.2)
    -- Linear constraint map `L : ({p // p ∈ S} → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)`.
    let extH (h : {p // p ∈ S} → ℝ) (i j : Fin (m + 1)) : ℝ :=
      if hp : (i, j) ∈ S then h ⟨(i, j), hp⟩ else 0
    let L : ({p // p ∈ S} → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
      { toFun := fun h => (fun i => ∑ j, extH h i j, fun j => ∑ i, extH h i j)
        map_add' := fun h₁ h₂ => by
          ext i
          · simp only [Prod.fst_add, Pi.add_apply, ← sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            dsimp only [extH]; split_ifs <;> simp
          · simp only [Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            dsimp only [extH]; split_ifs <;> simp
        map_smul' := fun c h => by
          ext i
          · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
            refine sum_congr rfl fun j _ => ?_
            dsimp only [extH]; split_ifs <;> simp
          · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            dsimp only [extH]; split_ifs <;> simp }
    let g (i j : Fin (m + 1)) : ℝ :=
      Real.log (P i j) - Real.log (V i j) - Real.log (1 - V i j) - 2
    let φ : ({p // p ∈ S} → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun h => ∑ x : {p // p ∈ S}, h x * g x.1.1 x.1.2
        map_add' := fun h₁ h₂ => by
          simp only [Pi.add_apply, add_mul, sum_add_distrib]
        map_smul' := fun c h => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum] }
    -- Prove `ker L ≤ ker φ` by first-order optimality of `t ↦ betheObj P (V + t • extH h)` at `t = 0`!
    have hker : LinearMap.ker L ≤ LinearMap.ker φ := by
      intro h hh
      rw [LinearMap.mem_ker] at hh ⊢
      have hrowH : ∀ i, ∑ j, extH h i j = 0 := fun i => congrFun (congrArg Prod.fst hh) i
      have hcolH : ∀ j, ∑ i, extH h i j = 0 := fun j => congrFun (congrArg Prod.snd hh) j
      -- Find `ε > 0` so that `V + t • extH h ∈ Ω` for all `|t| < ε`.
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
          (Matrix.of fun i j => V i j + t * extH h i j) ∈ Ω := by
        let M : ℝ := 1 + ∑ x : {p // p ∈ S}, |h x|
        have hMpos : 0 < M := by
          have : 0 ≤ ∑ x : {p // p ∈ S}, |h x| := sum_nonneg fun _ _ => abs_nonneg _
          linarith
        have hbd : ∀ i j, |extH h i j| ≤ M := by
          intro i j
          dsimp only [extH]
          split_ifs with hp
          · have hle : |h ⟨(i, j), hp⟩| ≤ ∑ x : {p // p ∈ S}, |h x| :=
              single_le_sum (f := fun x : {p // p ∈ S} => |h x|) (fun _ _ => abs_nonneg _)
                (mem_univ (⟨(i, j), hp⟩ : {p // p ∈ S}))
            linarith
          · simp [hMpos.le]
        by_cases hS : S.Nonempty
        · let δ : ℝ := (S.image (fun p => min (V p.1 p.2) (1 - V p.1 p.2))).min'
            (hS.image _)
          have hδpos : 0 < δ := by
            have hmem := Finset.min'_mem (S.image (fun p => min (V p.1 p.2) (1 - V p.1 p.2)))
              (hS.image _)
            obtain ⟨p, hp, hpEq⟩ := mem_image.mp hmem
            dsimp only [δ]
            rw [← hpEq]
            exact lt_min (mem_filter.mp hp).2 (by linarith [hV_lt1 p.1 p.2])
          refine ⟨δ / M, div_pos hδpos hMpos, fun t ht => ?_⟩
          refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
          · simp only [Matrix.of_apply]
            by_cases hp : (i, j) ∈ S
            · have hδle : δ ≤ min (V i j) (1 - V i j) :=
                Finset.min'_le _ _ (mem_image.mpr ⟨(i, j), hp, rfl⟩)
              have hleV : δ ≤ V i j := hδle.trans (min_le_left _ _)
              have habs : |t * extH h i j| < δ := by
                rw [abs_mul]
                have h1 : |t| * |extH h i j| ≤ |t| * M :=
                  mul_le_mul_of_nonneg_left (hbd i j) (abs_nonneg t)
                have h2 : |t| * M < δ := (lt_div_iff₀ hMpos).mp ht
                linarith
              linarith [(abs_lt.mp habs).1]
            · simp [extH, hp, hV.1 i j]
          · simp only [Matrix.of_apply, sum_add_distrib, ← mul_sum, hV.2.1 i, hrowH i, mul_zero,
              add_zero]
          · simp only [Matrix.of_apply, sum_add_distrib, ← mul_sum, hV.2.2 j, hcolH j, mul_zero,
              add_zero]
        · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
          have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          have hzero : ∀ i j, extH h i j = 0 := fun i j => by simp [extH, hSempty]
          refine ⟨fun i j => by simp [hzero, hV.1], fun i => by simp [hzero, hV.2.1],
            fun j => by simp [hzero, hV.2.2]⟩
      obtain ⟨ε, hεpos, hεΩ⟩ := hex_eps
      let f (t : ℝ) : ℝ := betheObj P (Matrix.of fun i j => V i j + t * extH h i j)
      have hmax : IsLocalMax f 0 := by
        refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hεpos) ?_
        intro t ht
        have ht' : |t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        have h0 : f 0 = betheObj P V := by
          dsimp only [f]
          congr 1; ext i j; simp
        rw [h0]
        exact hVmax (hεΩ t ht')
      -- Compute `HasDerivAt f (φ h) 0`!
      have hderiv_entry : ∀ i j : Fin (m + 1),
          HasDerivAt (fun t : ℝ =>
            xlogx (1 - (V i j + t * extH h i j)) - xlogx (V i j + t * extH h i j) +
              (V i j + t * extH h i j) * Real.log (P i j))
            (extH h i j * g i j) 0 := by
        intro i j
        by_cases hp : (i, j) ∈ S
        · have hv0 : 0 < V i j := (mem_filter.mp hp).2
          have hv1 : 0 < 1 - V i j := by linarith [hV_lt1 i j]
          have hlin : HasDerivAt (fun t : ℝ => V i j + t * extH h i j) (extH h i j) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).mul_const (extH h i j)).const_add (V i j)
            simpa using this
          have h1lin : HasDerivAt (fun t : ℝ => 1 - (V i j + t * extH h i j)) (-extH h i j) 0 := by
            simpa using hlin.const_sub 1
          have hd1 : HasDerivAt (fun t : ℝ => xlogx (1 - (V i j + t * extH h i j)))
              ((Real.log (1 - V i j) + 1) * (-extH h i j)) 0 := by
            have h0 : 1 - (V i j + 0 * extH h i j) = 1 - V i j := by ring
            have hmul := h1lin.mul (h1lin.log (by rw [h0]; exact hv1.ne'))
            have hval : -extH h i j * Real.log (1 - (V i j + 0 * extH h i j)) +
                (1 - (V i j + 0 * extH h i j)) * (-extH h i j / (1 - (V i j + 0 * extH h i j))) =
                (Real.log (1 - V i j) + 1) * (-extH h i j) := by
              rw [h0, mul_div_cancel₀ _ hv1.ne']; ring
            rwa [hval] at hmul
          have hd2 : HasDerivAt (fun t : ℝ => xlogx (V i j + t * extH h i j))
              ((Real.log (V i j) + 1) * extH h i j) 0 := by
            have h0 : V i j + 0 * extH h i j = V i j := by ring
            have hmul := hlin.mul (hlin.log (by rw [h0]; exact hv0.ne'))
            have hval : extH h i j * Real.log (V i j + 0 * extH h i j) +
                (V i j + 0 * extH h i j) * (extH h i j / (V i j + 0 * extH h i j)) =
                (Real.log (V i j) + 1) * extH h i j := by
              rw [h0, mul_div_cancel₀ _ hv0.ne']; ring
            rwa [hval] at hmul
          have hd3 : HasDerivAt (fun t : ℝ => (V i j + t * extH h i j) * Real.log (P i j))
              (extH h i j * Real.log (P i j)) 0 := hlin.mul_const _
          have htot := (hd1.sub hd2).add hd3
          have hval : (Real.log (1 - V i j) + 1) * -extH h i j -
              (Real.log (V i j) + 1) * extH h i j + extH h i j * Real.log (P i j) =
              extH h i j * g i j := by
            dsimp only [g]; ring
          rwa [hval] at htot
        · have hz : extH h i j = 0 := by simp [extH, hp]
          simp only [hz, mul_zero, add_zero, zero_mul]
          exact hasDerivAt_const 0 _
      have hderiv_f : HasDerivAt f (∑ i, ∑ j, extH h i j * g i j) 0 := by
        unfold f betheObj
        simp only [Matrix.of_apply]
        exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hderiv_entry i j
      have hsum_eq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), extH h i j * g i j = φ h := by
        rw [← Fintype.sum_prod_type']
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        have hsub : ∑ p : Fin (m + 1) × Fin (m + 1), extH h p.1 p.2 * g p.1 p.2 =
            ∑ p ∈ S, extH h p.1 p.2 * g p.1 p.2 := by
          symm
          refine Finset.sum_subset (subset_univ S) fun p _ hp => ?_
          simp [extH, hp]
        rw [hsub, ← Finset.sum_coe_sort S]
        refine sum_congr rfl fun x _ => ?_
        simp [extH, x.2]
      have h0 := hmax.hasDerivAt_eq_zero hderiv_f
      rw [← hsum_eq]
      exact h0
    -- Factor `φ = ψ ∘ L` and extract `u_i, v_j`!
    obtain ⟨ψ, hψ⟩ := linear_factor_of_ker_le L φ hker
    let u : Fin (m + 1) → ℝ := fun i => ψ (Pi.single i 1, 0)
    let v : Fin (m + 1) → ℝ := fun j => ψ (0, Pi.single j 1)
    have hmult : ∀ i j, (i, j) ∈ S → g i j = u i + v j := by
      intro i j hp
      let e : {p // p ∈ S} → ℝ := Pi.single ⟨(i, j), hp⟩ 1
      have hφe : φ e = g i j := by
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, e]
        rw [Finset.sum_eq_single ⟨(i, j), hp⟩]
        · simp
        · intro x _ hx; simp [Pi.single_eq_of_ne hx]
        · intro hmem; exact absurd (mem_univ _) hmem
      have hLe : L e = (Pi.single i 1, Pi.single j 1) := by
        ext k
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hki : k = i
          · subst hki
            rw [Pi.single_eq_same, Finset.sum_eq_single j]
            · simp [extH, hp, e]
            · intro j' _ hj'
              dsimp only [extH]
              split_ifs with hp'
              · have hne : (⟨(k, j'), hp'⟩ : {p // p ∈ S}) ≠ ⟨(k, j), hp⟩ := by
                  intro heq; exact hj' (Prod.mk.inj (congrArg Subtype.val heq)).2
                simp [e, Pi.single_eq_of_ne hne]
              · rfl
            · intro hmem; exact absurd (mem_univ _) hmem
          · rw [Pi.single_eq_of_ne hki]
            refine sum_eq_zero fun j' _ => ?_
            dsimp only [extH]
            split_ifs with hp'
            · have hne : (⟨(k, j'), hp'⟩ : {p // p ∈ S}) ≠ ⟨(i, j), hp⟩ := by
                intro heq; exact hki (Prod.mk.inj (congrArg Subtype.val heq)).1
              simp [e, Pi.single_eq_of_ne hne]
            · rfl
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hkj : k = j
          · subst hkj
            rw [Pi.single_eq_same, Finset.sum_eq_single i]
            · simp [extH, hp, e]
            · intro i' _ hi'
              dsimp only [extH]
              split_ifs with hp'
              · have hne : (⟨(i', k), hp'⟩ : {p // p ∈ S}) ≠ ⟨(i, k), hp⟩ := by
                  intro heq; exact hi' (Prod.mk.inj (congrArg Subtype.val heq)).1
                simp [e, Pi.single_eq_of_ne hne]
              · rfl
            · intro hmem; exact absurd (mem_univ _) hmem
          · rw [Pi.single_eq_of_ne hkj]
            refine sum_eq_zero fun i' _ => ?_
            dsimp only [extH]
            split_ifs with hp'
            · have hne : (⟨(i', k), hp'⟩ : {p // p ∈ S}) ≠ ⟨(i, j), hp⟩ := by
                intro heq; exact hkj (Prod.mk.inj (congrArg Subtype.val heq)).2
              simp [e, Pi.single_eq_of_ne hne]
            · rfl
      have hpair : ((Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ), (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ)) =
          (Pi.single i 1, 0) + (0, Pi.single j 1) := by ext <;> simp
      have h1 := hψ e
      rw [hLe, hpair, map_add, hφe] at h1
      exact h1.symm
    -- Now exponentiate: `a i = exp (u i + 2)`, `b j = exp (v j)`!
    let a : Fin (m + 1) → ℝ := fun i => Real.exp (u i + 2)
    let b : Fin (m + 1) → ℝ := fun j => Real.exp (v j)
    have hscale_le : ∀ i j, a i * b j * (V i j * (1 - V i j)) ≤ P i j := by
      intro i j
      by_cases hp : (i, j) ∈ S
      · apply le_of_eq
        have hv0 : 0 < V i j := (mem_filter.mp hp).2
        have hv1 : 0 < 1 - V i j := by linarith [hV_lt1 i j]
        have hguv := hmult i j hp
        dsimp only [g] at hguv
        have hlogP : Real.log (P i j) = (u i + 2) + v j + Real.log (V i j) + Real.log (1 - V i j) := by
          linarith
        dsimp only [a, b]
        calc Real.exp (u i + 2) * Real.exp (v j) * (V i j * (1 - V i j))
            = Real.exp (u i + 2) * Real.exp (v j) *
                (Real.exp (Real.log (V i j)) * Real.exp (Real.log (1 - V i j))) := by
              rw [Real.exp_log hv0, Real.exp_log hv1]
          _ = Real.exp ((u i + 2) + v j + Real.log (V i j) + Real.log (1 - V i j)) := by
              simp only [Real.exp_add]; ring
          _ = Real.exp (Real.log (P i j)) := by rw [← hlogP]
          _ = P i j := Real.exp_log (hP i j)
      · have hv0 : V i j = 0 := by
          have hnot : ¬ 0 < V i j := fun hpos => hp (mem_filter.mpr ⟨mem_univ _, hpos⟩)
          linarith [hV.1 i j]
        rw [hv0]
        simp [(hP i j).le]
    have hper_lower :
        (∏ i, a i) * (∏ j, b j) * ∏ i, ∏ j, (1 - V i j) ≤ Matrix.permanent P := by
      have h1 := permanent_mono
        (A := Matrix.of fun i j => a i * b j * (V i j * (1 - V i j))) (B := P)
        (fun i j => by
          simp only [Matrix.of_apply]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg (hV.1 i j) (by linarith [hV_le1 i j])))
        (fun i j => by simpa [Matrix.of_apply] using hscale_le i j)
      have hsc := permanent_scale a b (Matrix.of fun i j => V i j * (1 - V i j))
      simp only [Matrix.of_apply] at hsc
      rw [hsc] at h1
      have h2 := schrijver_ineq V hV
      exact (mul_le_mul_of_nonneg_left h2
        (mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le)
          (prod_nonneg fun _ _ => (Real.exp_pos _).le))).trans h1
    refine le_trans ?_ hper_lower
    apply le_of_eq
    have hprod_eq : (∏ i, a i) * (∏ j, b j) * ∏ i, ∏ j, (1 - V i j) =
        Real.exp (∑ i, (u i + 2) + ∑ j, v j + ∑ i, ∑ j, Real.log (1 - V i j)) := by
      simp only [a, b, Real.exp_add, Real.exp_sum]
      congr 1
      refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
      exact (Real.exp_log (by linarith [hV_lt1 i j])).symm
    rw [hprod_eq]
    congr 1
    have hrow_u : ∑ i, (u i + 2) = ∑ i, ∑ j, V i j * (u i + 2) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul, hV.2.1 i, one_mul]
    have hcol_v : ∑ j, v j = ∑ i, ∑ j, V i j * v j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, hV.2.2 j, one_mul]
    rw [hrow_u, hcol_v]
    unfold betheObj xlogx
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hp : (i, j) ∈ S
    · have hguv := hmult i j hp
      dsimp only [g] at hguv
      linear_combination V i j * hguv
    · have hv0 : V i j = 0 := by
        have hnot : ¬ 0 < V i j := fun hpos => hp (mem_filter.mpr ⟨mem_univ _, hpos⟩)
        linarith [hV.1 i j]
      simp [hv0]

/-- Gurvits's 2011 Bethe entropy inequality for all nonnegative `P` and doubly stochastic `Q`. -/
theorem bethe_ineq {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : IsDoublyStochastic Q) :
    ∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (P i j / Q i j) ^ (Q i j)) ≤
      Matrix.permanent P := by
  let Pε (ε : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => P i j + ε
  have hle_ε : ∀ ε : ℝ, 0 < ε →
      ∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (Pε ε i j / Q i j) ^ (Q i j)) ≤
        Matrix.permanent (Pε ε) := by
    intro ε hε
    have hpos : ∀ i j, 0 < Pε ε i j := fun i j => by
      simp only [Pε, Matrix.of_apply]; linarith [hP i j]
    rw [← exp_betheObj hpos hQ]
    exact bethe_ineq_pos (Pε ε) Q hpos hQ
  have hcontL : ContinuousOn (fun ε : ℝ =>
      ∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (Pε ε i j / Q i j) ^ (Q i j)))
      (Set.Ici 0) := by
    refine continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ => ?_
    refine continuousOn_const.mul ?_
    have hq := hQ.1 i j
    rcases hq.eq_or_lt with hq0 | hqpos
    · rw [← hq0]
      simp only [rpow_zero]
      exact continuousOn_const
    · have hinner : ContinuousOn (fun ε : ℝ => (P i j + ε) / Q i j) (Set.Ici 0) :=
        (continuous_const.add continuous_id).continuousOn.div_const _
      have hpow : Continuous (fun x : ℝ => x ^ (Q i j)) :=
        Real.continuous_rpow_const hqpos.le
      exact hpow.comp_continuousOn hinner
  have hcontR : Continuous (fun ε : ℝ => Matrix.permanent (Pε ε)) := by
    unfold Matrix.permanent
    refine continuous_finsetSum _ fun σ _ => continuous_finsetProd _ fun i _ => ?_
    dsimp only [Pε, Matrix.of_apply]
    fun_prop
  have hTL : Tendsto (fun ε : ℝ =>
      ∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (Pε ε i j / Q i j) ^ (Q i j)))
      (𝓝[>] 0)
      (𝓝 (∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (P i j / Q i j) ^ (Q i j)))) := by
    have h0 : (∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (Pε 0 i j / Q i j) ^ (Q i j))) =
        ∏ i : Fin n, ∏ j : Fin n, ((1 - Q i j) ^ (1 - Q i j) * (P i j / Q i j) ^ (Q i j)) := by
      simp [Pε]
    rw [← h0]
    exact (hcontL 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hTR : Tendsto (fun ε : ℝ => Matrix.permanent (Pε ε)) (𝓝[>] 0) (𝓝 (Matrix.permanent P)) := by
    have h0 : Matrix.permanent (Pε 0) = Matrix.permanent P := by
      congr 1; ext i j; simp [Pε]
    rw [← h0]
    exact hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hTL hTR ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact hev.mono fun ε hε => hle_ε ε hε

/- ## Part 2B: `t`-fold Replication Capacity Lower Bound -/

noncomputable def Gfac (i : ℕ) : ℝ := ((i : ℝ) / (i + 1)) ^ i

noncomputable def vdw (n : ℕ) : ℝ := (n.factorial : ℝ) / (n : ℝ) ^ n

lemma Gfac_nonneg (i : ℕ) : 0 ≤ Gfac i := by unfold Gfac; positivity

lemma vdw_nonneg (n : ℕ) : 0 ≤ vdw n := by unfold vdw; positivity

lemma Gfac_telescopes (n : ℕ) : (∏ i ∈ range n, Gfac i) = vdw n := by
  induction n with
  | zero => simp [vdw]
  | succ n ih =>
    rw [prod_range_succ, ih]
    obtain rfl | h := Nat.eq_zero_or_pos n
    · norm_num [vdw, Gfac]
    unfold Gfac vdw
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ, div_pow]
    field_simp

lemma Gfac_one_step (n : ℕ) : Gfac n * (n : ℝ) * Real.exp 1 ≤ n + 1 := by
  have ho : (0 : ℝ) < n + 1 := by positivity
  have he : (n : ℝ) / (n + 1) ≤ Real.exp (-1 / ((n : ℝ) + 1)) := by
    convert Real.add_one_le_exp (-1 / ((n : ℝ) + 1)) using 1
    field_simp
    ring
  have hh := pow_le_pow_left₀ (by positivity) he (n + 1)
  rw [← Real.exp_nat_mul, Nat.cast_add_one, mul_div_cancel₀ _ ho.ne', Real.exp_neg,
    pow_succ, ← mul_div_assoc, div_le_iff₀ ho, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)] at hh
  exact hh

lemma vdw_budget (n : ℕ) (hn : 0 < n) : vdw n * Real.exp n ≤ Real.exp 1 * n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · norm_num [h, vdw]
    rw [← Gfac_telescopes, prod_range_succ, Gfac_telescopes, Nat.cast_add_one, Real.exp_add]
    calc
      _ = (vdw n * Real.exp n) * (Gfac n * Real.exp 1) := by ring
      _ ≤ (Real.exp 1 * n) * (Gfac n * Real.exp 1) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (mul_nonneg (Gfac_nonneg _) (Real.exp_pos _).le)
      _ = Real.exp 1 * (Gfac n * n * Real.exp 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Gfac_one_step n) (Real.exp_pos _).le

lemma remove_linear (x y C : ℝ) (hx : 0 ≤ x)
    (h : ∀ t : ℕ, 0 < t → y ^ t ≤ C * t * x ^ t) : y ≤ x := by
  by_contra! e
  have hy : 0 < y := lt_of_le_of_lt hx e
  have l := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (div_nonneg hx hy.le) ((div_lt_one hy).mpr e)
  have hn : Tendsto (fun t : ℕ => C * ((t : ℝ) * (x / y) ^ t)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using l.const_mul C
  obtain ⟨t, ht, gt⟩ := ((hn.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  change C * ((t : ℝ) * (x / y) ^ t) < 1 at ht
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity), ← mul_assoc] at ht
  exact (not_lt_of_ge (h t gt)) ht

lemma replication_elim {m : ℕ} (hm : 0 < m) {x y : ℝ} (hx : 0 ≤ x)
    (h : ∀ t : ℕ, 0 < t → y ^ t ≤ x ^ t * (vdw (m * t) * Real.exp ((m * t : ℕ) : ℝ))) :
    y ≤ x := by
  apply remove_linear x y (Real.exp 1 * (m : ℝ)) hx
  intro t ht
  apply (h t ht).trans
  have hw := mul_le_mul_of_nonneg_left (vdw_budget (m * t) (by positivity)) (pow_nonneg hx t)
  rw [Nat.cast_mul, ← mul_assoc (Real.exp 1)] at hw
  rw [Nat.cast_mul, mul_comm (Real.exp 1 * (m : ℝ) * t)]
  exact hw

lemma exp_neg_le_one_sub_rpow {q : ℝ} (hq : q ≤ 1) : Real.exp (-q) ≤ (1 - q) ^ (1 - q) := by
  rcases hq.eq_or_lt with rfl | h
  · simp
  have hp : 0 < 1 - q := by linarith
  rw [rpow_def_of_pos hp, Real.exp_le_exp]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h1
  have hh := mul_le_mul_of_nonneg_right h1 hp.le
  rw [sub_mul, inv_mul_cancel₀ hp.ne'] at hh
  linarith

lemma exp_neg_sum_le_prod {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : ∀ j, q j ≤ 1) :
    Real.exp (-(∑ j, q j)) ≤ ∏ j, (1 - q j) ^ (1 - q j) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun j _ => exp_neg_le_one_sub_rpow (hq j))

/-- The residual polynomial `F_S(Q, x) = (∏_{j ∈ S} ∂_{z_j}) (∏_i ∑_j Q_{ij} z_j)|_{z_S = 0, z_{Sᶜ} = x}`. -/
noncomputable def Fsub {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (x : Fin n → ℝ) : ℝ :=
  ∑ f : {j // j ∈ S} ↪ Fin n,
    (∏ j : {j // j ∈ S}, Q (f j) j.1) *
    (∏ i ∈ (univ.image f)ᶜ, ∑ j ∈ Sᶜ, Q i j * x j)

lemma Fsub_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    (S : Finset (Fin n)) {x : Fin n → ℝ} (hx : ∀ j ∈ Sᶜ, 0 ≤ x j) :
    0 ≤ Fsub Q S x := by
  unfold Fsub
  refine sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun j _ => hQ _ _) ?_
  exact prod_nonneg fun i _ => sum_nonneg fun j hj => mul_nonneg (hQ i j) (hx j hj)

/-- `t`-fold replication lower bound on `Fsub Q S x`:
for doubly stochastic `Q`, `S : Finset (Fin n)` with `Sᶜ.card > 0`, and `x > 0` on `Sᶜ`,
`(∏ j ∈ S, ∏ i, (1 - Q i j)^(1 - Q i j)) * ∏ j ∈ Sᶜ, x j ≤ Fsub Q S x`. -/
theorem replication_cap_bound {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsDoublyStochastic Q)
    (S : Finset (Fin n)) (hm : 0 < Sᶜ.card) (x : Fin n → ℝ) (hx : ∀ j ∈ Sᶜ, 0 < x j) :
    (∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) * (∏ j ∈ Sᶜ, x j) ≤ Fsub Q S x := by
  classical
  set m : ℕ := Sᶜ.card with hm_def
  have hQ_le1 : ∀ i j, Q i j ≤ 1 := fun i j => by
    rw [← hQ.2.1 i]
    exact single_le_sum (fun j' _ => hQ.1 i j') (mem_univ j)
  apply replication_elim hm (Fsub_nonneg hQ.1 S (fun j hj => (hx j hj).le))
  intro t ht
  set L : ℕ := m * t with hL_def
  have hL_pos : 0 < L := Nat.mul_pos hm ht
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  -- Build `(t * n) × (t * n)` matrices `BM` and `QBM` indexed by `Row = Fin t × Fin n` and
  -- `Col = (Fin t × {j // j ∈ S}) ⊕ Fin L`.
  let Row := Fin t × Fin n
  let Col := (Fin t × {j // j ∈ S}) ⊕ Fin L
  have hcard_Row : Fintype.card Row = t * n := by simp [Row]
  have hcard_Col : Fintype.card Col = t * n := by
    have hSc : S.card + m = n := by
      rw [hm_def]
      have h1 := Finset.card_add_card_compl S
      simp only [Fintype.card_fin] at h1
      exact h1
    simp only [Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    rw [hL_def]
    nlinarith [hSc]
  let eRow : Row ≃ Fin (t * n) := Fintype.equivOfCardEq (by rw [hcard_Row, Fintype.card_fin])
  let eCol : Col ≃ Fin (t * n) := Fintype.equivOfCardEq (by rw [hcard_Col, Fintype.card_fin])
  let b : Fin n → ℝ := fun i => ∑ j ∈ Sᶜ, Q i j * x j
  let r : Fin n → ℝ := fun i => ∑ j ∈ Sᶜ, Q i j
  have hb_nn : ∀ i, 0 ≤ b i := fun i => sum_nonneg fun j hj => mul_nonneg (hQ.1 i j) (hx j hj).le
  have hr_nn : ∀ i, 0 ≤ r i := fun i => sum_nonneg fun j _ => hQ.1 i j
  have hr_le1 : ∀ i, r i ≤ 1 := fun i => by
    rw [← hQ.2.1 i]
    exact sum_le_univ_sum_of_nonneg (fun j => hQ.1 i j)
  have hsum_r : ∑ i : Fin n, r i = m := by
    change ∑ i ∈ (univ : Finset (Fin n)), ∑ j ∈ Sᶜ, Q i j = (m : ℝ)
    rw [Finset.sum_comm (f := fun i j => Q i j)]
    have : ∀ j ∈ Sᶜ, ∑ i : Fin n, Q i j = 1 := fun j _ => hQ.2.2 j
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, hm_def]
  let B : Row → Col → ℝ := fun ⟨α, i⟩ c =>
    match c with
    | Sum.inl ⟨β, j⟩ => if α = β then Q i j.1 else 0
    | Sum.inr _ => b i / (L : ℝ)
  let QB : Row → Col → ℝ := fun ⟨α, i⟩ c =>
    match c with
    | Sum.inl ⟨β, j⟩ => if α = β then Q i j.1 else 0
    | Sum.inr _ => r i / (L : ℝ)
  let BM : Matrix (Fin (t * n)) (Fin (t * n)) ℝ := Matrix.of fun a c => B (eRow.symm a) (eCol.symm c)
  let QBM : Matrix (Fin (t * n)) (Fin (t * n)) ℝ := Matrix.of fun a c => QB (eRow.symm a) (eCol.symm c)
  have hBM_nn : ∀ a c, 0 ≤ BM a c := by
    intro a c
    simp only [BM, Matrix.of_apply]
    rcases eRow.symm a with ⟨α, i⟩
    rcases eCol.symm c with (⟨β, j⟩ | l)
    · dsimp only [B]; split_ifs <;> [exact hQ.1 i j.1; exact le_rfl]
    · exact div_nonneg (hb_nn i) hL_rpos.le
  have hQBM_ds : IsDoublyStochastic QBM := by
    refine ⟨?_, ?_, ?_⟩
    · intro a c
      simp only [QBM, Matrix.of_apply]
      rcases eRow.symm a with ⟨α, i⟩
      rcases eCol.symm c with (⟨β, j⟩ | l)
      · dsimp only [QB]; split_ifs <;> [exact hQ.1 i j.1; exact le_rfl]
      · exact div_nonneg (hr_nn i) hL_rpos.le
    · intro a
      simp only [QBM, Matrix.of_apply]
      rw [← Equiv.sum_comp eCol]
      simp only [Equiv.symm_apply_apply]
      rcases eRow.symm a with ⟨α, i⟩
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h1 : ∑ β : Fin t, ∑ j : {j // j ∈ S}, QB (α, i) (Sum.inl (β, j)) = ∑ j ∈ S, Q i j := by
        rw [Finset.sum_eq_single α]
        · simp only [QB, ↓reduceIte]
          exact Finset.sum_coe_sort S (fun j => Q i j)
        · intro β _ hβ
          refine sum_eq_zero fun j _ => by simp [QB, Ne.symm hβ]
        · intro h; exact absurd (mem_univ α) h
      have h2 : ∑ _l : Fin L, QB (α, i) (Sum.inr _l) = r i := by
        simp only [QB, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hL_rpos.ne'
      rw [h1, h2]
      dsimp only [r]
      rw [Finset.sum_add_sum_compl S (fun j => Q i j)]
      exact hQ.2.1 i
    · intro c
      simp only [QBM, Matrix.of_apply]
      rw [← Equiv.sum_comp eRow]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      rcases eCol.symm c with (⟨β, j⟩ | l)
      · rw [Finset.sum_eq_single β]
        · simp only [QB, ↓reduceIte]; exact hQ.2.2 j.1
        · intro α _ hα
          refine sum_eq_zero fun i _ => by simp [QB, hα]
        · intro h; exact absurd (mem_univ β) h
      · simp only [QB, ← sum_div, hsum_r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hL_def, Nat.cast_mul]
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
        field_simp [hm_ne, ht_ne]
  -- Step 1: Compute `Matrix.permanent BM = Fsub Q S x ^ t * vdw L`!
  have hper_BM : Matrix.permanent BM = Fsub Q S x ^ t * vdw L := by
    unfold Matrix.permanent
    -- Reindex `σ : Equiv.Perm (Fin (t * n))` to `φ : Col ≃ Row` via `φ = eRow.symm ∘ σ ∘ eCol`.
    let ePerm : (Col ≃ Row) ≃ Equiv.Perm (Fin (t * n)) :=
      { toFun := fun φ => (eCol.symm.trans φ).trans eRow
        invFun := fun σ => (eCol.trans σ).trans eRow.symm
        left_inv := fun φ => Equiv.ext fun c => by simp
        right_inv := fun σ => Equiv.ext fun c => by simp }
    rw [← Equiv.sum_comp ePerm]
    have hterm_eq : ∀ φ : Col ≃ Row,
        ∏ c : Fin (t * n), BM (ePerm φ c) c = ∏ c : Col, B (φ c) c := by
      intro φ
      rw [← Equiv.prod_comp eCol]
      refine prod_congr rfl fun c _ => ?_
      simp [BM, ePerm]
    simp_rw [hterm_eq]
    -- Restrict sum to block-preserving bijections `Good := {φ : Col ≃ Row | ∀ β j, (φ (inl (β, j))).1 = β}`.
    let Good : Finset (Col ≃ Row) :=
      univ.filter (fun φ => ∀ (β : Fin t) (j : {j // j ∈ S}), (φ (Sum.inl (β, j))).1 = β)
    have hsum_good : ∑ φ : Col ≃ Row, ∏ c : Col, B (φ c) c =
        ∑ φ ∈ Good, ∏ c : Col, B (φ c) c := by
      symm
      refine Finset.sum_subset (subset_univ Good) fun φ _ hφ => ?_
      have hnot : ¬ ∀ (β : Fin t) (j : {j // j ∈ S}), (φ (Sum.inl (β, j))).1 = β := by
        intro hall; exact hφ (mem_filter.mpr ⟨mem_univ φ, hall⟩)
      push Not at hnot
      obtain ⟨β, j, hne⟩ := hnot
      refine Finset.prod_eq_zero (mem_univ (Sum.inl (β, j))) ?_
      have hB0 : B (φ (Sum.inl (β, j))) (Sum.inl (β, j)) = 0 := by
        cases hφval : φ (Sum.inl (β, j)) with
        | mk α i =>
          rw [hφval] at hne
          simp [B, hne]
      exact hB0
    rw [hsum_good]
    -- Biject `Good` with `Σ f : Fin t → ({j // j ∈ S} ↪ Fin n), (Fin L ≃ Rest f)`!
    let Rest (f : Fin t → ({j // j ∈ S} ↪ Fin n)) : Type :=
      {p : Row // p.2 ∉ univ.image (f p.1)}
    let SigmaT := Σ f : Fin t → ({j // j ∈ S} ↪ Fin n), (Fin L ≃ Rest f)
    have hRest_card : ∀ f : Fin t → ({j // j ∈ S} ↪ Fin n), Fintype.card (Rest f) = L := by
      intro f
      have h1 : Fintype.card (Rest f) =
          (univ.filter (fun p : Row => p.2 ∉ univ.image (f p.1))).card :=
        Fintype.card_subtype _
      rw [h1]
      have h2 : (univ.filter (fun p : Row => p.2 ∉ univ.image (f p.1))).card =
          ∑ α : Fin t, ((univ.image (f α))ᶜ).card := by
        rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun α _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp
      rw [h2]
      have h3 : ∀ α : Fin t, ((univ.image (f α))ᶜ).card = m := by
        intro α
        have hcomp := Finset.card_add_card_compl (univ.image (f α))
        rw [card_image_of_injective _ (f α).injective, card_univ, Fintype.card_coe] at hcomp
        have hSm := Finset.card_add_card_compl S
        rw [hm_def]; omega
      simp_rw [h3]
      simp [hL_def, mul_comm]
    -- Build the bijection `fromSigma : SigmaT → Col ≃ Row` landing in `Good`.
    let fromSigma (z : SigmaT) : Col ≃ Row :=
      let f := z.1
      let τ := z.2
      Equiv.ofBijective
        (fun c => match c with
          | Sum.inl ⟨β, j⟩ => (β, f β j)
          | Sum.inr l => (τ l).1)
        (by
          have hinj : Function.Injective (fun c : Col => match c with
              | Sum.inl ⟨β, j⟩ => (β, f β j)
              | Sum.inr l => (τ l).1) := by
            intro c₁ c₂ h
            rcases c₁ with (⟨β₁, j₁⟩ | l₁) <;> rcases c₂ with (⟨β₂, j₂⟩ | l₂)
            · simp only [Prod.mk.injEq] at h
              rcases h with ⟨rfl, h2⟩
              exact congrArg Sum.inl (Prod.ext rfl ((f β₁).injective h2))
            · have h1 : (τ l₂).1.1 = β₁ := (congrArg Prod.fst h).symm
              have h2 : (τ l₂).1.2 = f β₁ j₁ := (congrArg Prod.snd h).symm
              have hmem : (τ l₂).1.2 ∈ univ.image (f (τ l₂).1.1) := by
                rw [h1, h2]; exact mem_image.mpr ⟨j₁, mem_univ j₁, rfl⟩
              exact absurd hmem (τ l₂).2
            · have h1 : (τ l₁).1.1 = β₂ := congrArg Prod.fst h
              have h2 : (τ l₁).1.2 = f β₂ j₂ := congrArg Prod.snd h
              have hmem : (τ l₁).1.2 ∈ univ.image (f (τ l₁).1.1) := by
                rw [h1, h2]; exact mem_image.mpr ⟨j₂, mem_univ j₂, rfl⟩
              exact absurd hmem (τ l₁).2
            · exact congrArg Sum.inr (τ.injective (Subtype.ext h))
          exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hcard_Col, hcard_Row]⟩)
    rw [← Finset.sum_bij (s := univ) (t := Good) (i := fun z _ => fromSigma z)
      (hi := fun z _ => by
        refine mem_filter.mpr ⟨mem_univ _, fun β j => ?_⟩
        simp [fromSigma])
      (i_inj := fun z₁ _ z₂ _ h => by
        rcases z₁ with ⟨f₁, τ₁⟩
        rcases z₂ with ⟨f₂, τ₂⟩
        have hf : f₁ = f₂ := by
          funext β
          refine DFunLike.ext _ _ fun j => ?_
          have := congrArg Prod.snd (Equiv.congr_fun h (Sum.inl (β, j)))
          simpa [fromSigma] using this
        subst hf
        congr 1
        refine Equiv.ext fun l => Subtype.ext ?_
        have := Equiv.congr_fun h (Sum.inr l)
        simpa [fromSigma] using this)
      (i_surj := fun φ hφ => by
        have hgood : ∀ (β : Fin t) (j : {j // j ∈ S}), (φ (Sum.inl (β, j))).1 = β :=
          (mem_filter.mp hφ).2
        let f : Fin t → ({j // j ∈ S} ↪ Fin n) := fun β =>
          ⟨fun j => (φ (Sum.inl (β, j))).2, fun j₁ j₂ hj => by
            have heq : φ (Sum.inl (β, j₁)) = φ (Sum.inl (β, j₂)) :=
              Prod.ext ((hgood β j₁).trans (hgood β j₂).symm) hj
            exact (Prod.mk.inj (Sum.inl.inj (φ.injective heq))).2⟩
        have hnotmem : ∀ l : Fin L, (φ (Sum.inr l)).2 ∉ univ.image (f (φ (Sum.inr l)).1) := by
          intro l hmem
          obtain ⟨j, _, hj⟩ := mem_image.mp hmem
          have heq : φ (Sum.inl ((φ (Sum.inr l)).1, j)) = φ (Sum.inr l) :=
            Prod.ext (hgood _ j) hj
          exact Sum.inl_ne_inr (φ.injective heq)
        let τ : Fin L ≃ Rest f :=
          Equiv.ofBijective (fun l => ⟨φ (Sum.inr l), hnotmem l⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun l₁ l₂ h => Sum.inr.inj (φ.injective (congrArg Subtype.val h)),
               by rw [Fintype.card_fin, hRest_card f]⟩)
        refine ⟨⟨f, τ⟩, mem_univ _, Equiv.ext fun c => ?_⟩
        rcases c with (⟨β, j⟩ | l)
        · simp only [fromSigma, Equiv.ofBijective_apply]
          exact Prod.ext (hgood β j).symm rfl
        · simp only [fromSigma, τ, Equiv.ofBijective_apply])
      (h := fun _ _ => rfl)]
    -- Now evaluate `∑ z : SigmaT, ∏ c : Col, B (fromSigma z c) c`!
    rw [Fintype.sum_sigma]
    have hinner : ∀ f : Fin t → ({j // j ∈ S} ↪ Fin n),
        ∑ τ : Fin L ≃ Rest f, ∏ c : Col, B (fromSigma ⟨f, τ⟩ c) c =
          vdw L * ∏ β : Fin t, ((∏ j : {j // j ∈ S}, Q (f β j) j.1) *
            ∏ i ∈ (univ.image (f β))ᶜ, b i) := by
      intro f
      have hterm_τ : ∀ τ : Fin L ≃ Rest f,
          ∏ c : Col, B (fromSigma ⟨f, τ⟩ c) c =
            (1 / (L : ℝ) ^ L) * ∏ β : Fin t, ((∏ j : {j // j ∈ S}, Q (f β j) j.1) *
              ∏ i ∈ (univ.image (f β))ᶜ, b i) := by
        intro τ
        rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
        have hLprod : ∏ β : Fin t, ∏ j : {j // j ∈ S}, B (fromSigma ⟨f, τ⟩ (Sum.inl (β, j))) (Sum.inl (β, j)) =
            ∏ β : Fin t, ∏ j : {j // j ∈ S}, Q (f β j) j.1 := by
          refine prod_congr rfl fun β _ => prod_congr rfl fun j _ => by simp [fromSigma, B]
        have hRprod : ∏ l : Fin L, B (fromSigma ⟨f, τ⟩ (Sum.inr l)) (Sum.inr l) =
            (1 / (L : ℝ) ^ L) * ∏ β : Fin t, ∏ i ∈ (univ.image (f β))ᶜ, b i := by
          have hstep : ∏ l : Fin L, B (fromSigma ⟨f, τ⟩ (Sum.inr l)) (Sum.inr l) =
              ∏ l : Fin L, (b (τ l).1.2 / (L : ℝ)) := by
            refine prod_congr rfl fun l _ => ?_
            simp only [fromSigma, Equiv.ofBijective_apply]
            rcases htl : (τ l).1 with ⟨α, i⟩
            simp [B]
          rw [hstep, Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
          rw [Equiv.prod_comp τ (fun p : Rest f => b p.1.2)]
          have hrest_prod : ∏ p : Rest f, b p.1.2 =
              ∏ β : Fin t, ∏ i ∈ (univ.image (f β))ᶜ, b i := by
            have h1 : ∏ p : Rest f, b p.1.2 =
                ∏ p ∈ univ.filter (fun p : Row => p.2 ∉ univ.image (f p.1)), b p.2 := by
              rw [← Finset.prod_coe_sort (univ.filter (fun p : Row => p.2 ∉ univ.image (f p.1)))]
              let eqR : Rest f ≃ {p : Row // p ∈ univ.filter (fun p : Row => p.2 ∉ univ.image (f p.1))} :=
                Equiv.subtypeEquivRight fun p => by simp
              exact Fintype.prod_equiv eqR (fun p : Rest f => b p.1.2)
                (fun p => b p.1.2) (fun _ => rfl)
            rw [h1, Finset.prod_filter, Fintype.prod_prod_type]
            refine prod_congr rfl fun β _ => ?_
            rw [← Finset.prod_filter]
            refine prod_congr ?_ fun _ _ => rfl
            ext i; simp
          rw [hrest_prod]; ring
        rw [hLprod, hRprod, Finset.prod_mul_distrib]; ring
      simp_rw [hterm_τ]
      rw [sum_const, card_univ, nsmul_eq_mul]
      have hcard_eq : Fintype.card (Fin L ≃ Rest f) = L.factorial := by
        rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hRest_card f]))]
        simp
      rw [hcard_eq]
      unfold vdw
      ring
    simp_rw [hinner, ← mul_sum]
    rw [mul_comm]
    congr 1
    symm
    calc Fsub Q S x ^ t
        = ∏ _β : Fin t, Fsub Q S x := by simp
      _ = ∑ f : Fin t → ({j // j ∈ S} ↪ Fin n),
            ∏ β : Fin t, ((∏ j : {j // j ∈ S}, Q (f β j) j.1) *
              ∏ i ∈ (univ.image (f β))ᶜ, b i) := by
          unfold Fsub
          rw [Fintype.prod_sum]
  -- Step 2: Apply `bethe_ineq BM QBM` and bound the LHS from below!
  have hbethe := bethe_ineq BM QBM hBM_nn hQBM_ds
  rw [hper_BM] at hbethe
  -- Reindex the double product on LHS of `hbethe` from `Fin (t*n) × Fin (t*n)` to `Row × Col`!
  have hLHS_reindex :
      ∏ a : Fin (t * n), ∏ c : Fin (t * n),
        ((1 - QBM a c) ^ (1 - QBM a c) * (BM a c / QBM a c) ^ (QBM a c)) =
      ∏ p : Row, ∏ c : Col,
        ((1 - QB p c) ^ (1 - QB p c) * (B p c / QB p c) ^ (QB p c)) := by
    rw [← Equiv.prod_comp eRow]
    refine prod_congr rfl fun p _ => ?_
    rw [← Equiv.prod_comp eCol]
    refine prod_congr rfl fun c _ => by simp [BM, QBM]
  rw [hLHS_reindex] at hbethe
  -- Split `∏ c : Col` into `Sum.inl` (the `S`-columns) and `Sum.inr` (the `L` common columns)!
  have hLHS_split :
      ∏ p : Row, ∏ c : Col, ((1 - QB p c) ^ (1 - QB p c) * (B p c / QB p c) ^ (QB p c)) =
      (∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) ^ t *
      (∏ p : Row, ∏ _l : Fin L, (1 - r p.2 / (L : ℝ)) ^ (1 - r p.2 / (L : ℝ))) *
      (∏ p : Row, ∏ _l : Fin L, ((b p.2 / (L : ℝ)) / (r p.2 / (L : ℝ))) ^ (r p.2 / (L : ℝ))) := by
    have hsplit_c : ∀ p : Row,
        ∏ c : Col, ((1 - QB p c) ^ (1 - QB p c) * (B p c / QB p c) ^ (QB p c)) =
        (∏ c : Fin t × {j // j ∈ S},
          ((1 - QB p (Sum.inl c)) ^ (1 - QB p (Sum.inl c)) *
            (B p (Sum.inl c) / QB p (Sum.inl c)) ^ (QB p (Sum.inl c)))) *
        (∏ l : Fin L,
          ((1 - QB p (Sum.inr l)) ^ (1 - QB p (Sum.inr l)) *
            (B p (Sum.inr l) / QB p (Sum.inr l)) ^ (QB p (Sum.inr l)))) :=
      fun p => Fintype.prod_sum_type _
    simp_rw [hsplit_c]
    rw [Finset.prod_mul_distrib]
    have hS_part : ∏ p : Row, ∏ c : Fin t × {j // j ∈ S},
        ((1 - QB p (Sum.inl c)) ^ (1 - QB p (Sum.inl c)) *
          (B p (Sum.inl c) / QB p (Sum.inl c)) ^ (QB p (Sum.inl c))) =
        (∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) ^ t := by
      rw [Fintype.prod_prod_type]
      have hα : ∀ α : Fin t, ∏ i : Fin n, ∏ c : Fin t × {j // j ∈ S},
          ((1 - QB (α, i) (Sum.inl c)) ^ (1 - QB (α, i) (Sum.inl c)) *
            (B (α, i) (Sum.inl c) / QB (α, i) (Sum.inl c)) ^ (QB (α, i) (Sum.inl c))) =
          ∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j) := by
        intro α
        have h1 : ∀ i : Fin n, ∏ c : Fin t × {j // j ∈ S},
            ((1 - QB (α, i) (Sum.inl c)) ^ (1 - QB (α, i) (Sum.inl c)) *
              (B (α, i) (Sum.inl c) / QB (α, i) (Sum.inl c)) ^ (QB (α, i) (Sum.inl c))) =
            ∏ j ∈ S, (1 - Q i j) ^ (1 - Q i j) := by
          intro i
          rw [Fintype.prod_prod_type, Finset.prod_eq_single α]
          · rw [← Finset.prod_coe_sort S]
            refine prod_congr rfl fun j _ => ?_
            simp only [B, QB, ↓reduceIte]
            by_cases hq0 : Q i j.1 = 0
            · simp [hq0]
            · rw [div_self hq0, one_rpow, mul_one]
          · intro β _ hβ
            refine prod_eq_one fun j _ => by simp [B, QB, Ne.symm hβ]
          · intro h; exact absurd (mem_univ α) h
        trans ∏ i : Fin n, ∏ j ∈ S, (1 - Q i j) ^ (1 - Q i j)
        · exact prod_congr rfl fun i _ => h1 i
        · exact Finset.prod_comm
      trans ∏ _α : Fin t, (∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j))
      · exact prod_congr rfl fun α _ => hα α
      · simp
    have hR_part : ∏ p : Row, ∏ l : Fin L,
        ((1 - QB p (Sum.inr l)) ^ (1 - QB p (Sum.inr l)) *
          (B p (Sum.inr l) / QB p (Sum.inr l)) ^ (QB p (Sum.inr l))) =
        (∏ p : Row, ∏ _l : Fin L, (1 - r p.2 / (L : ℝ)) ^ (1 - r p.2 / (L : ℝ))) *
        (∏ p : Row, ∏ _l : Fin L, ((b p.2 / (L : ℝ)) / (r p.2 / (L : ℝ))) ^ (r p.2 / (L : ℝ))) := by
      simp_rw [Finset.prod_mul_distrib]
      rfl
    rw [hS_part, hR_part, mul_assoc]
  rw [hLHS_split] at hbethe
  -- Bound the entropy factor `∏ p, ∏ l, (1 - r p.2 / L)^(1 - r p.2 / L) ≥ exp (-L)` via `exp_neg_sum_le_prod`!
  have hent_bound : Real.exp (-((L : ℕ) : ℝ)) ≤
      ∏ p : Row, ∏ _l : Fin L, (1 - r p.2 / (L : ℝ)) ^ (1 - r p.2 / (L : ℝ)) := by
    have hsum_q : ∑ pl : Row × Fin L, r pl.1.2 / (L : ℝ) = (L : ℝ) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hL_rpos.ne', hsum_r]
      rw [hL_def, Nat.cast_mul]; ring
    have hle := exp_neg_sum_le_prod (fun pl : Row × Fin L => r pl.1.2 / (L : ℝ)) (fun pl => by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      exact (div_le_one hL_rpos).mpr ((hr_le1 pl.1.2).trans hL1))
    rw [hsum_q, Fintype.prod_prod_type] at hle
    exact hle
  -- Bound the ratio factor `∏ p, ∏ l, ((b/L)/(r/L))^(r/L) ≥ (∏ j ∈ Sᶜ, x j)^t` by weighted AM-GM!
  have hrat_bound : (∏ j ∈ Sᶜ, x j) ^ t ≤
      ∏ p : Row, ∏ _l : Fin L, ((b p.2 / (L : ℝ)) / (r p.2 / (L : ℝ))) ^ (r p.2 / (L : ℝ)) := by
    have hrow_i : ∀ i : Fin n, ∏ j ∈ Sᶜ, (x j) ^ (Q i j) ≤
        ∏ _l : Fin L, ((b i / (L : ℝ)) / (r i / (L : ℝ))) ^ (r i / (L : ℝ)) := by
      intro i
      rw [Finset.prod_const, card_univ, Fintype.card_fin]
      rw [div_div_div_cancel_right₀ hL_rpos.ne']
      rw [← rpow_natCast, ← rpow_mul (div_nonneg (hb_nn i) (hr_nn i)),
        div_mul_cancel₀ _ hL_rpos.ne']
      rcases (hr_nn i).eq_or_lt with hri0 | hri_pos
      · rw [← hri0, rpow_zero]
        have hq0 : ∀ j ∈ Sᶜ, Q i j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hQ.1 i j)).mp hri0.symm
        apply le_of_eq
        refine prod_eq_one fun j hj => by rw [hq0 j hj, rpow_zero]
      · have hamgm := Real.geom_mean_le_arith_mean_weighted Sᶜ (fun j => Q i j / r i) x
          (fun j _ => div_nonneg (hQ.1 i j) hri_pos.le)
          (by rw [← sum_div, div_self hri_pos.ne'])
          (fun j hj => (hx j hj).le)
        have hsum_eq : ∑ j ∈ Sᶜ, (Q i j / r i) * x j = b i / r i := by
          dsimp only [b]
          rw [sum_div]
          refine sum_congr rfl fun j _ => by ring
        rw [hsum_eq] at hamgm
        have hpow := Real.rpow_le_rpow
          (prod_nonneg fun j hj => rpow_nonneg (hx j hj).le _) hamgm hri_pos.le
        refine le_trans ?_ hpow
        apply le_of_eq
        rw [← Real.finsetProd_rpow Sᶜ (fun j => x j ^ (Q i j / r i))
          (fun j hj => rpow_nonneg (hx j hj).le _)]
        refine prod_congr rfl fun j hj => ?_
        rw [← rpow_mul (hx j hj).le, div_mul_cancel₀ _ hri_pos.ne']
    have hprod_i : ∏ j ∈ Sᶜ, x j ≤
        ∏ i : Fin n, ∏ _l : Fin L, ((b i / (L : ℝ)) / (r i / (L : ℝ))) ^ (r i / (L : ℝ)) := by
      have hswap : ∏ j ∈ Sᶜ, x j = ∏ i : Fin n, ∏ j ∈ Sᶜ, (x j) ^ (Q i j) := by
        rw [Finset.prod_comm]
        refine prod_congr rfl fun j hj => ?_
        rw [← Real.rpow_sum_of_pos (hx j hj), hQ.2.2 j, rpow_one]
      rw [hswap]
      exact prod_le_prod (fun i _ => prod_nonneg fun j hj => rpow_nonneg (hx j hj).le _)
        fun i _ => hrow_i i
    rw [Fintype.prod_prod_type]
    have hconst : (∏ _α : Fin t, ∏ i : Fin n,
        ∏ _l : Fin L, ((b i / (L : ℝ)) / (r i / (L : ℝ))) ^ (r i / (L : ℝ))) =
        (∏ i : Fin n, ∏ _l : Fin L, ((b i / (L : ℝ)) / (r i / (L : ℝ))) ^ (r i / (L : ℝ))) ^ t := by
      simp
    rw [hconst]
    exact pow_le_pow_left₀ (prod_nonneg fun j hj => (hx j hj).le) hprod_i t
  -- Combine `hent_bound`, `hrat_bound`, and `hbethe`!
  have hW_nn : 0 ≤ (∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) ^ t :=
    pow_nonneg (prod_nonneg fun j _ => prod_nonneg fun i _ =>
      rpow_nonneg (by linarith [hQ_le1 i j]) _) t
  have hstep :
      ((∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) * (∏ j ∈ Sᶜ, x j)) ^ t *
        Real.exp (-((L : ℕ) : ℝ)) ≤ Fsub Q S x ^ t * vdw L := by
    rw [mul_pow]
    have h1 := mul_le_mul hent_bound hrat_bound
      (pow_nonneg (prod_nonneg fun j hj => (hx j hj).le) t)
      (prod_nonneg fun p _ => prod_nonneg fun _ _ => rpow_nonneg (by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        have := (div_le_one hL_rpos).mpr ((hr_le1 p.2).trans hL1)
        linarith) _)
    have h2 := mul_le_mul_of_nonneg_left h1 hW_nn
    calc (∏ j ∈ S, ∏ i, (1 - Q i j) ^ (1 - Q i j)) ^ t * (∏ j ∈ Sᶜ, x j) ^ t * Real.exp (-((L : ℕ) : ℝ))
        = (∏ j ∈ S, ∏ i, (1 - Q i j) ^ (1 - Q i j)) ^ t *
            (Real.exp (-((L : ℕ) : ℝ)) * (∏ j ∈ Sᶜ, x j) ^ t) := by ring
      _ ≤ (∏ j ∈ S, ∏ i, (1 - Q i j) ^ (1 - Q i j)) ^ t *
            ((∏ p : Row, ∏ _l : Fin L, (1 - r p.2 / (L : ℝ)) ^ (1 - r p.2 / (L : ℝ))) *
            (∏ p : Row, ∏ _l : Fin L, ((b p.2 / (L : ℝ)) / (r p.2 / (L : ℝ))) ^ (r p.2 / (L : ℝ)))) := h2
      _ ≤ Fsub Q S x ^ t * vdw L := by linarith
  have hexp_pos : 0 < Real.exp ((L : ℕ) : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hstep hexp_pos.le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  simpa [hL_def, mul_assoc] using hmul

/- ## Part 3: Gurvits's 2008 H-Stable Capacity Theorem -/

lemma Gfac_antitone : Antitone Gfac := by
  apply antitone_nat_of_succ_le
  intro i
  unfold Gfac
  rw [Nat.cast_add_one, pow_succ]
  set x := (i : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have ha : -2 ≤ -1 / (x + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hb := one_add_mul_le_pow ha i
  have hc : (x + 1) / (x + 1 + 1) ≤ 1 + (i : ℝ) * (-1 / (x + 1) ^ 2) := by
    change (x + 1) / (x + 1 + 1) ≤ 1 + x * (-1 / (x + 1) ^ 2)
    field_simp
    linarith
  have hd : (x + 1) / (x + 1 + 1) * (1 + -1 / (x + 1) ^ 2) = x / (x + 1) := by
    field_simp
    ring
  apply le_trans (mul_le_mul_of_nonneg_left (hc.trans hb) (by positivity))
  rw [← mul_pow, hd]

/-- Derivative at `0` of a product `∏ (X - C a)` over a list of nonzero complex roots. -/
lemma list_linear_prod_deriv_zero (l : List ℂ) (hl : ∀ a ∈ l, a ≠ 0) :
    (l.map fun a => Polynomial.X - Polynomial.C a).prod.derivative.eval 0 =
      (l.map fun a => -a).prod * (l.map fun a => -a⁻¹).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≠ 0 := hl a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hprod_eval0 : ∀ s : List ℂ,
        (s.map fun b => Polynomial.X - Polynomial.C b).prod.eval 0 = (s.map fun b => -b).prod := by
      intro s
      induction s with
      | nil => simp
      | cons b u ihu =>
        simp [Polynomial.eval_mul, ihu]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, hprod_eval0 t, ih ht]
    field_simp [ha]
    ring

/-- Evaluation of a real polynomial mapped to `ℂ` at a real point `t`. -/
lemma eval_map_ofReal (Q : Polynomial ℝ) (t : ℝ) :
    (Q.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((Q.eval t : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.eval₂_add, Polynomial.eval_add, ihp, ihq]
  | monomial n a => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

/-- Gauss–Lucas theorem at `0`: if a complex polynomial `R` of positive degree has no root
in `{z | 0 ≤ z.re}`, then `R'(0) ≠ 0`. -/
lemma gauss_lucas_at_zero {R : Polynomial ℂ} (hdeg : 0 < R.natDegree)
    (hR : ∀ z : ℂ, 0 ≤ z.re → R.eval z ≠ 0) :
    R.derivative.eval 0 ≠ 0 := by
  have hRne : R ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hsplits : R.Splits := IsAlgClosed.splits R
  have hcard : R.roots.card = R.natDegree := Polynomial.splits_iff_card_roots.mp hsplits
  have hfac : R = Polynomial.C R.leadingCoeff * (R.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  obtain ⟨l, hl_eq⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = R.roots := Quotient.exists_rep R.roots
  have hroot_re : ∀ a ∈ l, a.re < 0 := by
    intro a ha
    have hmem : a ∈ R.roots := by rw [← hl_eq]; exact ha
    have hisroot : R.eval a = 0 := (Polynomial.mem_roots hRne).mp hmem
    by_contra hge
    push Not at hge
    exact hR a hge hisroot
  have hroot_ne : ∀ a ∈ l, a ≠ 0 := fun a ha h0 => by
    have := hroot_re a ha
    rw [h0, Complex.zero_re] at this
    linarith
  have hR_list : R = Polynomial.C R.leadingCoeff * (l.map fun a => Polynomial.X - Polynomial.C a).prod := by
    conv_lhs => rw [hfac, ← hl_eq]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [hR_list, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    list_linear_prod_deriv_zero l hroot_ne]
  refine mul_ne_zero hlc (mul_ne_zero ?_ ?_)
  · refine List.prod_ne_zero ?_
    intro h0
    obtain ⟨a, ha, hneg⟩ := List.mem_map.mp h0
    exact hroot_ne a ha (neg_eq_zero.mp hneg)
  · intro hsum0
    have hre := congrArg Complex.re hsum0
    rw [Complex.zero_re] at hre
    have hpos_list : ∀ s : List ℂ, (∀ a ∈ s, 0 < (-a⁻¹).re) → s ≠ [] →
        0 < (s.map fun a => -a⁻¹).sum.re := by
      intro s hs hne
      induction s with
      | nil => exact absurd rfl hne
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        have ha : 0 < (-a⁻¹).re := hs a (List.mem_cons_self ..)
        cases t with
        | nil => simpa using ha
        | cons b u =>
          have ht : 0 < ((b :: u).map fun c => -c⁻¹).sum.re :=
            iht (fun c hc => hs c (List.mem_cons_of_mem a hc)) (List.cons_ne_nil b u)
          linarith
    have hne_l : l ≠ [] := by
      intro hnil
      rw [hnil] at hl_eq
      have : R.roots.card = 0 := by rw [← hl_eq]; simp
      omega
    have hall_pos : ∀ a ∈ l, 0 < (-a⁻¹).re := by
      intro a ha
      rw [Complex.neg_re, Complex.inv_re]
      have hre_neg : a.re < 0 := hroot_re a ha
      have hns : 0 < Complex.normSq a := Complex.normSq_pos.mpr (hroot_ne a ha)
      have : a.re / Complex.normSq a < 0 := div_neg_of_neg_of_pos hre_neg hns
      linarith
    have hgt := hpos_list l hall_pos hne_l
    linarith

/-- Gurvits's univariate derivative estimate (Lemma `derest`):
if `Q : Polynomial ℝ` has nonnegative coefficients, `Q.natDegree ≤ d` (`d ≥ 1`), all complex roots
real, and `C ≥ 0` satisfies `∀ t > 0, C * t ≤ Q.eval t`, then `C * Gfac (d - 1) ≤ Q.coeff 1`. -/
lemma univariate_derest {Q : Polynomial ℝ} {d : ℕ} (hd : 1 ≤ d) (hdeg : Q.natDegree ≤ d)
    (hnn : ∀ i, 0 ≤ Q.coeff i)
    (hreal : ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ t : ℝ, 0 < t → C * t ≤ Q.eval t) :
    C * Gfac (d - 1) ≤ Q.coeff 1 := by
  have hG_le1 : Gfac (d - 1) ≤ 1 := by
    have := Gfac_antitone (Nat.zero_le (d - 1))
    simpa [Gfac] using this
  -- Case 1: `Q.coeff 0 = 0` -> `Q = X * Q₁`, so `C ≤ Q₁.eval t → Q.coeff 1`!
  by_cases hQ0 : Q.coeff 0 = 0
  · have hC_le : C ≤ Q.coeff 1 := by
      have hdiv : ∀ t : ℝ, 0 < t → C ≤ (Q.eval t) / t := fun t ht =>
        (le_div_iff₀ ht).mpr (hbound t ht)
      -- Write `Q = X * Q.divX`!
      have hQX : Q = Polynomial.X * Q.divX := by
        have := Polynomial.X_mul_divX_add Q
        rw [hQ0, map_zero, add_zero] at this
        exact this.symm
      have heval_div : ∀ t : ℝ, 0 < t → Q.eval t / t = Q.divX.eval t := by
        intro t ht
        conv_lhs => rw [hQX]
        rw [Polynomial.eval_mul, Polynomial.eval_X, mul_div_cancel_left₀ _ ht.ne']
      have hle_divX : ∀ t : ℝ, 0 < t → C ≤ Q.divX.eval t := fun t ht => by
        rw [← heval_div t ht]; exact hdiv t ht
      have hcont : Continuous (fun t : ℝ => Q.divX.eval t) := Q.divX.continuous
      have hT : Tendsto (fun t : ℝ => Q.divX.eval t) (𝓝[>] 0) (𝓝 (Q.divX.eval 0)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hle0 : C ≤ Q.divX.eval 0 := by
        refine ge_of_tendsto hT ?_
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        exact hev.mono fun t ht => hle_divX t ht
      have hcoeff1 : Q.divX.eval 0 = Q.coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
      rwa [hcoeff1] at hle0
    calc C * Gfac (d - 1) ≤ C * 1 := mul_le_mul_of_nonneg_left hG_le1 hC
      _ = C := mul_one C
      _ ≤ Q.coeff 1 := hC_le
  -- Case 2: `Q.coeff 0 > 0`.
  have hQ0_pos : 0 < Q.coeff 0 := lt_of_le_of_ne (hnn 0) (Ne.symm hQ0)
  have hQne : Q ≠ 0 := by intro h0; rw [h0] at hQ0_pos; simp at hQ0_pos
  -- Subcase 2a: `Q.natDegree = 0` -> `C = 0`.
  by_cases hk0 : Q.natDegree = 0
  · have hC0 : C = 0 := by
      by_contra hCne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hCne)
      have hQconst : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
      have hval : Q.eval ((Q.coeff 0 + 1) / C) = Q.coeff 0 := by
        conv_lhs => rw [hQconst]
        simp
      have h1 := hbound ((Q.coeff 0 + 1) / C) (div_pos (by linarith) hCpos)
      rw [hval, mul_div_cancel₀ _ hCpos.ne'] at h1
      linarith
    rw [hC0, zero_mul]
    exact hnn 1
  -- Subcase 2b: `Q.natDegree = 1` -> `C ≤ Q.coeff 1`.
  by_cases hk1 : Q.natDegree = 1
  · have hC_le : C ≤ Q.coeff 1 := by
      by_contra hlt; push Not at hlt
      have hQlin : ∀ t : ℝ, Q.eval t = Q.coeff 0 + Q.coeff 1 * t := by
        intro t
        rw [Polynomial.eval_eq_sum_range, hk1]
        simp [Finset.sum_range_succ, mul_comm]
      let t : ℝ := (Q.coeff 0 + 1) / (C - Q.coeff 1)
      have ht : 0 < t := div_pos (by linarith) (by linarith)
      have h1 := hbound t ht
      rw [hQlin t] at h1
      have h2 : (C - Q.coeff 1) * t = Q.coeff 0 + 1 := mul_div_cancel₀ _ (by linarith)
      linarith
    calc C * Gfac (d - 1) ≤ C * 1 := mul_le_mul_of_nonneg_left hG_le1 hC
      _ = C := mul_one C
      _ ≤ Q.coeff 1 := hC_le
  -- Subcase 2c: `k := Q.natDegree ≥ 2` and `k ≤ d`.
  set k : ℕ := Q.natDegree with hk_def
  have hk2 : 2 ≤ k := by omega
  have hQ_eval_pos : ∀ t : ℝ, 0 ≤ t → 0 < Q.eval t := by
    intro t ht
    rw [Polynomial.eval_eq_sum_range]
    have h0mem : 0 ∈ range (Q.natDegree + 1) := mem_range.mpr (Nat.succ_pos _)
    have hsum : Q.coeff 0 * t ^ 0 ≤ ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * t ^ i :=
      single_le_sum (fun i _ => mul_nonneg (hnn i) (pow_nonneg ht i)) h0mem
    have h0pos : 0 < Q.coeff 0 * t ^ 0 := by simpa using hQ0_pos
    exact lt_of_lt_of_le h0pos hsum
  -- Factor `Q.map ofReal` over `ℂ` into real negative roots!
  let QC : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
  have hQCne : QC ≠ 0 := Polynomial.map_ne_zero hQne
  have hQC_deg : QC.natDegree = k := by
    dsimp only [QC]
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hk_def]
  have hsplits : QC.Splits := IsAlgClosed.splits QC
  have hcard : QC.roots.card = k := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hQC_deg]
  have hfac : QC = Polynomial.C QC.leadingCoeff * (QC.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (Polynomial.splits_iff_card_roots.mp hsplits)).symm
  obtain ⟨l, hl_eq⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = QC.roots := Quotient.exists_rep QC.roots
  have hl_len : l.length = k := by
    have : (l : Multiset ℂ).card = k := by rw [hl_eq, hcard]
    simpa using this
  -- Every root `r ∈ l` is real (`r.im = 0`) and strictly negative (`r.re < 0`)!
  have hr_im : ∀ r ∈ l, r.im = 0 := fun r hr =>
    hreal r ((Polynomial.mem_roots hQCne).mp (by rw [← hl_eq]; exact hr))
  have hr_neg : ∀ r ∈ l, r.re < 0 := by
    intro r hr
    have heval0 : QC.eval r = 0 := (Polynomial.mem_roots hQCne).mp (by rw [← hl_eq]; exact hr)
    have hr_real : r = (r.re : ℂ) := Complex.ext rfl (by simp [hr_im r hr])
    rw [hr_real] at heval0
    have hQre0 : Q.eval r.re = 0 := by
      have : ((Q.eval r.re : ℝ) : ℂ) = 0 := by
        rw [← eval_map_ofReal Q r.re]; exact heval0
      exact Complex.ofReal_eq_zero.mp this
    by_contra hge; push Not at hge
    exact (hQ_eval_pos r.re hge).ne' hQre0
  -- Define positive real weights `a_r = -1 / r.re > 0` for `r ∈ l` (list `as : List ℝ`)!
  let as : List ℝ := l.map fun r => -1 / r.re
  have has_pos : ∀ a ∈ as, 0 < a := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact div_pos_of_neg_of_neg (by norm_num) (hr_neg r hr)
  have has_len : as.length = k := by simp [as, hl_len]
  -- Prove `Q.eval t = Q.coeff 0 * (as.map fun a => 1 + a * t).prod` for all `t : ℝ`!
  have hQ_prod : ∀ t : ℝ, Q.eval t = Q.coeff 0 * (as.map fun a => 1 + a * t).prod := by
    intro t
    have hQC_list : QC = Polynomial.C QC.leadingCoeff *
        (l.map fun r => Polynomial.X - Polynomial.C r).prod := by
      conv_lhs => rw [hfac, ← hl_eq]
      rw [Multiset.map_coe, Multiset.prod_coe]
    have hprod_eval : ∀ s : List ℂ, ∀ z : ℂ,
        (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval z =
          (s.map fun r => z - r).prod := by
      intro s z
      induction s with
      | nil => simp
      | cons r u ihu => simp [Polynomial.eval_mul, ihu]
    have hQC_t : ((Q.eval t : ℝ) : ℂ) = QC.leadingCoeff * (l.map fun r => (t : ℂ) - r).prod := by
      rw [← eval_map_ofReal Q t]
      change QC.eval (t : ℂ) = _
      conv_lhs => rw [hQC_list]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval]
    have hQC_0 : ((Q.coeff 0 : ℝ) : ℂ) = QC.leadingCoeff * (l.map fun r => -r).prod := by
      have h0 : ((Q.eval 0 : ℝ) : ℂ) = QC.leadingCoeff * (l.map fun r => (0 : ℂ) - r).prod := by
        rw [← eval_map_ofReal Q 0]
        change QC.eval ((0 : ℝ) : ℂ) = _
        rw [Complex.ofReal_zero]
        conv_lhs => rw [hQC_list]
        rw [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval]
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
      simpa only [zero_sub] using h0
    have hprod_ratio : (l.map fun r => (t : ℂ) - r).prod =
        (l.map fun r => -r).prod * ((as.map fun a => 1 + a * t).prod : ℂ) := by
      dsimp only [as]
      rw [List.map_map]
      have hgen : ∀ s : List ℂ, (∀ r ∈ s, r.im = 0 ∧ r.re < 0) →
          (s.map fun r => (t : ℂ) - r).prod =
            (s.map fun r => -r).prod * ((s.map fun r => 1 + (-1 / r.re) * t).prod : ℂ) := by
        intro s hs
        induction s with
        | nil => simp
        | cons r u ihu =>
          have ⟨hri, hrn⟩ := hs r (List.mem_cons_self ..)
          have hrr : r = (r.re : ℂ) := Complex.ext rfl (by simp [hri])
          simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul]
          rw [ihu (fun x hx => hs x (List.mem_cons_of_mem r hx))]
          have h1 : (t : ℂ) - r = (-r) * ((1 + (-1 / r.re) * t : ℝ) : ℂ) := by
            conv_lhs => rw [hrr]
            conv_rhs => rw [hrr]
            simp only [Complex.ofReal_re]
            push_cast
            have hrne : (r.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn.ne
            field_simp [hrne]
            ring
          rw [h1]; ring
      exact hgen l (fun r hr => ⟨hr_im r hr, hr_neg r hr⟩)
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, hQC_t, hprod_ratio, ← mul_assoc, ← hQC_0]
  -- Prove `Q.coeff 1 = Q.coeff 0 * as.sum` by comparing derivatives at `0`!
  have hQ_coeff1 : Q.coeff 1 = Q.coeff 0 * as.sum := by
    have hderiv_prod : ∀ s : List ℝ,
        HasDerivAt (fun t : ℝ => (s.map fun a => 1 + a * t).prod) s.sum 0 := by
      intro s
      induction s with
      | nil => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      | cons a u ihu =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        have h1 : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add 1
        have hmul := h1.mul ihu
        have hval0 : (u.map fun b => 1 + b * 0).prod = 1 := by
          clear hmul ihu h1
          induction u with
          | nil => simp
          | cons b v ihv => simp
        have hderiv_eq : a * (u.map fun b => 1 + b * 0).prod + (1 + a * 0) * u.sum = a + u.sum := by
          rw [hval0]; ring
        rwa [hderiv_eq] at hmul
    have hd1 : HasDerivAt (fun t : ℝ => Q.eval t) (Q.coeff 1) 0 := by
      have h := Q.hasDerivAt 0
      have hq1 : Q.derivative.eval 0 = Q.coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
        simp
      rwa [hq1] at h
    have hd2 : HasDerivAt (fun t : ℝ => Q.eval t) (Q.coeff 0 * as.sum) 0 := by
      have h := (hderiv_prod as).const_mul (Q.coeff 0)
      have hfun : (fun t : ℝ => Q.coeff 0 * (as.map fun a => 1 + a * t).prod) =
          (fun t : ℝ => Q.eval t) := funext fun t => (hQ_prod t).symm
      rwa [hfun] at h
    exact hd1.unique hd2
  have has_sum_pos : 0 < as.sum := by
    have hne : as ≠ [] := by intro h; rw [h] at has_len; simp at has_len; omega
    cases has_eq : as with
    | nil => exact absurd has_eq hne
    | cons a u =>
      simp only [List.sum_cons]
      have ha : 0 < a := has_pos a (by rw [has_eq]; exact List.mem_cons_self ..)
      have hu : 0 ≤ u.sum := List.sum_nonneg fun b hb =>
        (has_pos b (by rw [has_eq]; exact List.mem_cons_of_mem a hb)).le
      linarith
  have hQ1_pos : 0 < Q.coeff 1 := by rw [hQ_coeff1]; exact mul_pos hQ0_pos has_sum_pos
  -- AM-GM bound: for all `t > 0`, `(as.map fun a => 1 + a * t).prod ≤ (1 + (as.sum / k) * t)^k`!
  have hamgm : ∀ t : ℝ, 0 < t →
      (as.map fun a => 1 + a * t).prod ≤ (1 + (as.sum / (k : ℝ)) * t) ^ k := by
    intro t ht
    have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let f : Fin as.length → ℝ := fun i => 1 + as[i] * t
    have hprod_eq : (as.map fun a => 1 + a * t).prod = ∏ i : Fin as.length, f i := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [f]
    have hsum_eq : ∑ i : Fin as.length, f i = (k : ℝ) + as.sum * t := by
      have hsum_as : ∑ i : Fin as.length, as[i] = as.sum := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2; simp
      simp only [f, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, has_len, hsum_as]
    have hw := Real.geom_mean_le_arith_mean_weighted univ
      (fun _ : Fin as.length => (1 : ℝ) / (k : ℝ)) f
      (fun _ _ => by positivity)
      (by simp [has_len, hk_rpos.ne'])
      (fun i _ => by
        have ha : 0 < as[i] := has_pos as[i] (List.getElem_mem _)
        dsimp only [f]; positivity)
    have hpow := pow_le_pow_left₀
      (prod_nonneg fun i _ => rpow_nonneg (by
        have ha : 0 < as[i] := has_pos as[i] (List.getElem_mem _)
        dsimp only [f]; positivity) _)
      hw k
    have hLHS : (∏ i : Fin as.length, f i ^ ((1 : ℝ) / (k : ℝ))) ^ k = ∏ i : Fin as.length, f i := by
      rw [← Finset.prod_pow]
      refine prod_congr rfl fun i _ => ?_
      have hf : 0 ≤ f i := by
        have ha : 0 < as[i] := has_pos as[i] (List.getElem_mem _)
        dsimp only [f]; positivity
      rw [← rpow_natCast, ← rpow_mul hf, one_div_mul_cancel hk_rpos.ne', rpow_one]
    have hRHS : ∑ i : Fin as.length, (1 : ℝ) / (k : ℝ) * f i = 1 + (as.sum / (k : ℝ)) * t := by
      rw [← mul_sum, hsum_eq]
      field_simp [hk_rpos.ne']
    rw [hprod_eq, ← hLHS, ← hRHS]
    exact hpow
  -- Evaluate at `t₀ = k / ((k - 1) * as.sum) > 0`!
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let t₀ : ℝ := (k : ℝ) / (((k : ℝ) - 1) * as.sum)
  have ht₀ : 0 < t₀ := div_pos hk_rpos (mul_pos hk1_pos has_sum_pos)
  have h1 : C * t₀ ≤ Q.coeff 0 * (1 + (as.sum / (k : ℝ)) * t₀) ^ k :=
    calc C * t₀ ≤ Q.eval t₀ := hbound t₀ ht₀
      _ = Q.coeff 0 * (as.map fun a => 1 + a * t₀).prod := hQ_prod t₀
      _ ≤ Q.coeff 0 * (1 + (as.sum / (k : ℝ)) * t₀) ^ k :=
          mul_le_mul_of_nonneg_left (hamgm t₀ ht₀) hQ0_pos.le
  have hbase : 1 + (as.sum / (k : ℝ)) * t₀ = (k : ℝ) / ((k : ℝ) - 1) := by
    dsimp only [t₀]
    field_simp [hk_rpos.ne', hk1_pos.ne', has_sum_pos.ne']
    ring
  rw [hbase] at h1
  -- Deduce `C * Gfac (k - 1) ≤ Q.coeff 1`, then use `Gfac (d - 1) ≤ Gfac (k - 1)`!
  have hCk : C * Gfac (k - 1) ≤ Q.coeff 1 := by
    have hGeq : Gfac (k - 1) = (((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1) := by
      unfold Gfac
      have h1k : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) h1k
      rw [hcast]
      congr 1
      ring
    rw [hGeq, hQ_coeff1]
    have hpow_split : ((k : ℝ) / ((k : ℝ) - 1)) ^ k =
        ((k : ℝ) / ((k : ℝ) - 1)) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hgen : ∀ x : ℝ, x ^ k = x * x ^ (k - 1) := fun x => by
        conv_lhs => rw [hk_eq, pow_succ']
      exact hgen _
    rw [hpow_split] at h1
    have hfactor : C * ((k : ℝ) / (((k : ℝ) - 1) * as.sum)) =
        (C / as.sum) * ((k : ℝ) / ((k : ℝ) - 1)) := by
      field_simp [hk1_pos.ne', has_sum_pos.ne']
    dsimp only [t₀] at h1
    rw [hfactor] at h1
    have hratio_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos hk_rpos hk1_pos
    have h2 : C / as.sum ≤ Q.coeff 0 * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) := by
      have : (C / as.sum) * ((k : ℝ) / ((k : ℝ) - 1)) ≤
          (Q.coeff 0 * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1)) * ((k : ℝ) / ((k : ℝ) - 1)) := by
        linarith
      exact le_of_mul_le_mul_right this hratio_pos
    have hinv : (((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1) = 1 := by
      rw [← mul_pow]
      have : ((k : ℝ) - 1) / (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) = 1 := by
        field_simp [hk_rpos.ne', hk1_pos.ne']
      rw [this, one_pow]
    have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_nonneg hk1_pos.le hk_rpos.le) (k - 1))
    have h4 : (((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1) *
        (Q.coeff 0 * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1)) = Q.coeff 0 := by
      calc (((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1) * (Q.coeff 0 * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1))
          = Q.coeff 0 * ((((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1) * ((k : ℝ) / ((k : ℝ) - 1)) ^ (k - 1)) := by ring
        _ = Q.coeff 0 * 1 := by rw [hinv]
        _ = Q.coeff 0 := mul_one _
    rw [h4] at h3
    have h5 := mul_le_mul_of_nonneg_right h3 has_sum_pos.le
    calc C * (((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1)
        = (((k : ℝ) - 1) / (k : ℝ)) ^ (k - 1) * (C / as.sum) * as.sum := by
          field_simp [has_sum_pos.ne']
      _ ≤ Q.coeff 0 * as.sum := h5
  have hmono : Gfac (d - 1) ≤ Gfac (k - 1) := Gfac_antitone (by omega)
  exact (mul_le_mul_of_nonneg_left hmono hC).trans hCk

/- ## Part 3B: Multivariate H-Stable Polynomials and Gurvits's Capacity Theorem -/

/-- Complex evaluation of a real multivariate polynomial `p : MvPolynomial (Fin n) ℝ`. -/
noncomputable def mvEvalC {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℝ ℂ) z p

/-- Real evaluation of `p : MvPolynomial (Fin n) ℝ`. -/
noncomputable def mvEvalR {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval x p

lemma mvEvalC_ofReal {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    mvEvalC p (fun j => (x j : ℂ)) = (mvEvalR p x : ℂ) := by
  unfold mvEvalC mvEvalR
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    simp [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial]
  | add p q ihp ihq =>
    simp [MvPolynomial.eval₂_add, map_add, ihp, ihq]

lemma isHomogeneous_sum_univ {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) :
    ∑ j : Fin n, m j = d := by
  have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1

lemma isHomogeneous_finsetSum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    (∑ i ∈ s, f i).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin n) ℝ d
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma isHomogeneous_finsetProd {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous (deg i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin n) ℝ
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma poly_coeff_mul_top {R : Type*} [CommRing R] {P Q : Polynomial R} {m k : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ k) :
    (P * Q).coeff (m + k) = P.coeff m * Q.coeff k := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, k)]
  · intro x hx hne
    have hadd : x.1 + x.2 = m + k := by simpa using hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1), zero_mul]
    · by_cases h2 : k < x.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
      · exfalso; apply hne; ext <;> omega
  · intro hnot
    exfalso; apply hnot; simp

lemma mvEvalC_smul {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (c : ℂ) (z : Fin n → ℂ) :
    mvEvalC p (fun j => c * z j) = c ^ d * mvEvalC p z := by
  unfold mvEvalC
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hdeg : ∑ j : Fin n, m j = d := isHomogeneous_sum_univ hp hm
  have hprod : ∏ j : Fin n, (c * z j) ^ m j = c ^ d * ∏ j : Fin n, z j ^ m j := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Support predicate: `p` only depends on variables in `T`. -/
def SupportedOn {n : ℕ} (T : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ p.support, ∀ j, m j ≠ 0 → j ∈ T

lemma mvEvalC_congr_supportedOn {n : ℕ} {T : Finset (Fin n)} {p : MvPolynomial (Fin n) ℝ}
    (hT : SupportedOn T p) {z₁ z₂ : Fin n → ℂ} (hz : ∀ j ∈ T, z₁ j = z₂ j) :
    mvEvalC p z₁ = mvEvalC p z₂ := by
  unfold mvEvalC
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hmj : m j = 0
  · simp [hmj]
  · rw [hz j (hT m hm j hmj)]

lemma mvEvalR_congr_supportedOn {n : ℕ} {T : Finset (Fin n)} {p : MvPolynomial (Fin n) ℝ}
    (hT : SupportedOn T p) {x₁ x₂ : Fin n → ℝ} (hx : ∀ j ∈ T, x₁ j = x₂ j) :
    mvEvalR p x₁ = mvEvalR p x₂ := by
  apply Complex.ofReal_injective
  rw [← mvEvalC_ofReal, ← mvEvalC_ofReal]
  exact mvEvalC_congr_supportedOn hT (fun j hj => congrArg Complex.ofReal (hx j hj))

/-- H-stability on active variable set `T`: `p(z) ≠ 0` whenever `Re(z j) > 0` for all `j ∈ T`. -/
def HStableOn {n : ℕ} (T : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ j ∈ T, 0 < (z j).re) → mvEvalC p z ≠ 0

/-- Univariate restriction `t ↦ p(t * a + b)` as a `Polynomial ℂ`. -/
noncomputable def linePolyC {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℝ ℂ))
    (fun j => Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) p

/-- Univariate restriction `t ↦ p(t * a + b)` as a `Polynomial ℝ`. -/
noncomputable def linePolyR {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ) :
    Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun j => Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) p

lemma linePolyC_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℂ) (t : ℂ) :
    (linePolyC p a b).eval t = mvEvalC p (fun j => a j * t + b j) := by
  unfold linePolyC mvEvalC
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [MvPolynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, Polynomial.eval_prod]
    refine prod_congr rfl fun j _ => by simp
  | add p q ihp ihq =>
    simp [MvPolynomial.eval₂_add, Polynomial.eval_add, ihp, ihq]

lemma linePolyR_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ) (t : ℝ) :
    (linePolyR p a b).eval t = mvEvalR p (fun j => a j * t + b j) := by
  unfold linePolyR mvEvalR
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, Polynomial.eval_prod]
    refine prod_congr rfl fun j _ => by simp
  | add p q ihp ihq =>
    simp [MvPolynomial.eval₂_add, map_add, Polynomial.eval_add, ihp, ihq]

lemma linePolyR_map {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ) :
    (linePolyR p a b).map (algebraMap ℝ ℂ) =
      linePolyC p (fun j => (a j : ℂ)) (fun j => (b j : ℂ)) := by
  unfold linePolyR linePolyC
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [MvPolynomial.eval₂_monomial, Polynomial.map_mul, Polynomial.map_C,
      RingHom.comp_apply]
    congr 1
    rw [Finsupp.prod, Finsupp.prod, Polynomial.map_prod]
    refine prod_congr rfl fun j _ => by simp
  | add p q ihp ihq =>
    simp [MvPolynomial.eval₂_add, Polynomial.map_add, ihp, ihq]

lemma linePolyC_natDegree_le_and_coeff_top {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (a b : Fin n → ℂ) :
    (linePolyC p a b).natDegree ≤ d ∧ (linePolyC p a b).coeff d = mvEvalC p a := by
  have hprod_lin : ∀ (s : Finset (Fin n)) (m : Fin n → ℕ),
      (∏ j ∈ s, (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) ^ m j).natDegree ≤
        ∑ j ∈ s, m j ∧
      (∏ j ∈ s, (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) ^ m j).coeff (∑ j ∈ s, m j) =
        ∏ j ∈ s, (a j) ^ m j := by
    intro s m
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, prod_insert hj]
      have h1 : ∀ k : ℕ, ((Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) ^ k).natDegree ≤ k ∧
          ((Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) ^ k).coeff k = a j ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ]
          have hlin_deg : (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)).natDegree ≤ 1 := by
            compute_degree!
          have hlin_c1 : (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)).coeff 1 = a j := by
            simp
          refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add ihk.1 hlin_deg), ?_⟩
          rw [poly_coeff_mul_top ihk.1 hlin_deg, ihk.2, hlin_c1]
      have hj1 := h1 (m j)
      refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hj1.1 ih.1), ?_⟩
      rw [poly_coeff_mul_top hj1.1 ih.1, hj1.2, ih.2]
  unfold linePolyC mvEvalC
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hdeg : ∑ j : Fin n, m j = d := isHomogeneous_sum_univ hp hm
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [← hdeg]
    exact (hprod_lin univ m).1
  · rw [Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j : Fin n, m j = d := isHomogeneous_sum_univ hp hm
    simp only [RingHom.comp_apply, Polynomial.coeff_C_mul]
    rw [← hdeg, (hprod_lin univ m).2]

lemma linePolyR_natDegree_le {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (a b : Fin n → ℝ) :
    (linePolyR p a b).natDegree ≤ d := by
  have h := (linePolyC_natDegree_le_and_coeff_top hp (fun j => (a j : ℂ)) (fun j => (b j : ℂ))).1
  rw [← linePolyR_map] at h
  rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))] at h

lemma linePolyR_coeff_nonneg {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) {a b : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∀ k : ℕ, 0 ≤ (linePolyR p a b).coeff k := by
  have hmul_nn : ∀ {P Q : Polynomial ℝ}, (∀ k, 0 ≤ P.coeff k) → (∀ k, 0 ≤ Q.coeff k) →
      ∀ k, 0 ≤ (P * Q).coeff k := by
    intro P Q hP hQ k
    rw [Polynomial.coeff_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hP x.1) (hQ x.2)
  have hpow_nn : ∀ {P : Polynomial ℝ}, (∀ k, 0 ≤ P.coeff k) → ∀ r k, 0 ≤ (P ^ r).coeff k := by
    intro P hP r
    induction r with
    | zero =>
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Polynomial.coeff_one, hk]
    | succ r ihr => rw [pow_succ]; exact hmul_nn ihr hP
  have hprod_nn : ∀ (s : Finset (Fin n)) (m : Fin n → ℕ),
      ∀ k, 0 ≤ (∏ j ∈ s, (Polynomial.C (a j) * Polynomial.X + Polynomial.C (b j)) ^ m j).coeff k := by
    intro s m
    induction s using Finset.induction_on with
    | empty =>
      intro k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Polynomial.coeff_one, hk]
    | insert j s hj ih =>
      rw [prod_insert hj]
      refine hmul_nn (hpow_nn ?_ (m j)) ih
      intro k
      rcases k with _ | _ | k
      · simp [hb j]
      · simp [ha j]
      · simp [Polynomial.coeff_add]
  unfold linePolyR
  rw [MvPolynomial.eval₂_eq']
  intro k
  rw [Polynomial.finsetSum_coeff]
  refine sum_nonneg fun m _ => ?_
  rw [Polynomial.coeff_C_mul]
  exact mul_nonneg (hp m) (hprod_nn univ m k)

/-- Extract the coefficient polynomial of `X j₀ ^ 1` (i.e., `∂_{j₀} p |_{x_{j₀} = 0}`). -/
noncomputable def extractVar {n : ℕ} (j₀ : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ m ∈ p.support.filter (fun m => m j₀ = 1),
    MvPolynomial.monomial (m - Finsupp.single j₀ 1) (p.coeff m)

lemma extractVar_coeff {n : ℕ} (j₀ : Fin n) (p : MvPolynomial (Fin n) ℝ) (m' : Fin n →₀ ℕ) :
    (extractVar j₀ p).coeff m' =
      if m' j₀ = 0 then p.coeff (m' + Finsupp.single j₀ 1) else 0 := by
  unfold extractVar
  rw [MvPolynomial.coeff_sum]
  by_cases hm'0 : m' j₀ = 0
  · rw [if_pos hm'0]
    let m₀ : Fin n →₀ ℕ := m' + Finsupp.single j₀ 1
    have hm₀_j : m₀ j₀ = 1 := by simp [m₀, hm'0]
    have hm₀_sub : m₀ - Finsupp.single j₀ 1 = m' := by
      ext j; simp [m₀]
    by_cases hmem : m₀ ∈ p.support
    · rw [Finset.sum_eq_single m₀]
      · simp [hm₀_sub, m₀]
      · intro m hm hne
        rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          have hmj : m j₀ = 1 := (mem_filter.mp hm).2
          ext j
          have hj := Finsupp.ext_iff.mp heq j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
          by_cases hjj : j = j₀
          · subst hjj; simp [hmj, hm₀_j]
          · simp [m₀, hjj, Ne.symm hjj] at hj ⊢; exact hj
        · rfl
      · intro hnot
        exact absurd (mem_filter.mpr ⟨hmem, hm₀_j⟩) hnot
    · have hc0 : p.coeff m₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have hmj : m j₀ = 1 := (mem_filter.mp hm).2
        have hmeq : m = m₀ := by
          ext j
          have hj := Finsupp.ext_iff.mp heq j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hj
          by_cases hjj : j = j₀
          · subst hjj; simp [hmj, hm₀_j]
          · simp [m₀, hjj, Ne.symm hjj] at hj ⊢; exact hj
        rw [hmeq, hc0]
      · rfl
  · rw [if_neg hm'0]
    refine sum_eq_zero fun m hm => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso
      have hmj : m j₀ = 1 := (mem_filter.mp hm).2
      have hj := Finsupp.ext_iff.mp heq j₀
      simp [hmj] at hj
      exact hm'0 hj.symm
    · rfl

lemma extractVar_coeff_nonneg {n : ℕ} (j₀ : Fin n) {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (m' : Fin n →₀ ℕ) :
    0 ≤ (extractVar j₀ p).coeff m' := by
  rw [extractVar_coeff]
  split_ifs <;> [exact hp _; exact le_rfl]

lemma extractVar_supportedOn {n : ℕ} {T : Finset (Fin n)} (j₀ : Fin n)
    {p : MvPolynomial (Fin n) ℝ} (hT : SupportedOn T p) :
    SupportedOn (T.erase j₀) (extractVar j₀ p) := by
  intro m' hm' j hj
  have hcne : (extractVar j₀ p).coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
  rw [extractVar_coeff] at hcne
  split_ifs at hcne with hm'0
  · have hne : j ≠ j₀ := fun h => hj (h ▸ hm'0)
    refine mem_erase.mpr ⟨hne, hT (m' + Finsupp.single j₀ 1)
      (MvPolynomial.mem_support_iff.mpr hcne) j ?_⟩
    simp [hne, hj]
  · exact absurd rfl hcne

lemma extractVar_homogeneous {n d : ℕ} (j₀ : Fin n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (d + 1)) :
    (extractVar j₀ p).IsHomogeneous d := by
  intro m' hm'
  rw [extractVar_coeff] at hm'
  split_ifs at hm' with hm'0
  · have hdeg := isHomogeneous_sum_univ hp (MvPolynomial.mem_support_iff.mpr hm')
    have hsum : ∑ j : Fin n, (m' + Finsupp.single j₀ (1 : ℕ)) j = (∑ j : Fin n, m' j) + 1 := by
      have h1 : ∀ j : Fin n, (m' + Finsupp.single j₀ (1 : ℕ)) j = m' j + (Finsupp.single j₀ (1 : ℕ)) j :=
        fun j => by simp
      simp_rw [h1]
      rw [sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro k _ hk; exact Finsupp.single_eq_of_ne hk
      · intro h; exact absurd (mem_univ j₀) h
    have hm'_sum : ∑ j : Fin n, m' j = d := by omega
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hm'_sum
  · exact absurd rfl hm'

/-- `(linePolyC p (Pi.single j₀ 1) z).coeff 1 = mvEvalC (extractVar j₀ p) z` when `z j₀ = 0`. -/
lemma linePolyC_coeff_one_eq_extractVar {n : ℕ} (j₀ : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℂ) (hz0 : z j₀ = 0) :
    (linePolyC p (Pi.single j₀ 1) z).coeff 1 = mvEvalC (extractVar j₀ p) z := by
  have hsingle : ∀ m : Fin n →₀ ℕ,
      (∏ j : Fin n, (Polynomial.C ((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) j) * Polynomial.X + Polynomial.C (z j)) ^ m j) =
        Polynomial.C (∏ j ∈ univ.erase j₀, (z j) ^ m j) * Polynomial.X ^ (m j₀) := by
    intro m
    rw [← Finset.mul_prod_erase univ _ (mem_univ j₀)]
    have h0 : (Polynomial.C ((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) j₀) * Polynomial.X + Polynomial.C (z j₀)) ^ m j₀ =
        Polynomial.X ^ m j₀ := by simp [hz0]
    have hrest : ∏ j ∈ univ.erase j₀,
        (Polynomial.C ((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) j) * Polynomial.X + Polynomial.C (z j)) ^ m j =
        Polynomial.C (∏ j ∈ univ.erase j₀, (z j) ^ m j) := by
      rw [map_prod]
      refine prod_congr rfl fun j hje => ?_
      have hne : j ≠ j₀ := (mem_erase.mp hje).1
      simp [Pi.single_eq_of_ne hne]
    rw [h0, hrest, mul_comm]
  unfold linePolyC
  rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  unfold extractVar mvEvalC
  rw [MvPolynomial.eval₂_sum, Finset.sum_filter]
  refine sum_congr rfl fun m _ => ?_
  simp only [RingHom.comp_apply, hsingle m, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : m j₀ = 1
  · simp only [h1, ↓reduceIte, MvPolynomial.eval₂_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset (m - Finsupp.single j₀ (1 : ℕ)) (subset_univ _)
      (fun j k => z j ^ k) (fun _ _ => pow_zero _)]
    rw [← Finset.mul_prod_erase univ _ (mem_univ j₀)]
    have h0 : z j₀ ^ (m - Finsupp.single j₀ (1 : ℕ)) j₀ = 1 := by
      have : (m - Finsupp.single j₀ (1 : ℕ)) j₀ = 0 := by simp [h1]
      rw [this, pow_zero]
    rw [h0, one_mul]
    refine prod_congr rfl fun j hje => ?_
    have hne : j ≠ j₀ := (mem_erase.mp hje).1
    have : (m - Finsupp.single j₀ (1 : ℕ)) j = m j := by simp [hne]
    rw [this]
  · simp [h1, Ne.symm h1]

lemma linePolyR_coeff_one_eq_extractVar {n : ℕ} (j₀ : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (hx0 : x j₀ = 0) :
    (linePolyR p (Pi.single j₀ 1) x).coeff 1 = mvEvalR (extractVar j₀ p) x := by
  apply Complex.ofReal_injective
  rw [← mvEvalC_ofReal]
  have h1 : ((linePolyR p (Pi.single j₀ 1) x).coeff 1 : ℂ) =
      ((linePolyR p (Pi.single j₀ 1) x).map (algebraMap ℝ ℂ)).coeff 1 := by
    simp
  rw [h1, linePolyR_map]
  have hsing : (fun j => (((Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j : ℝ) : ℂ)) = Pi.single j₀ (1 : ℂ) := by
    ext j; by_cases h : j = j₀ <;> simp [h]
  rw [hsing]
  exact linePolyC_coeff_one_eq_extractVar j₀ p (fun j => (x j : ℂ)) (by simp [hx0])

/-- Real-rootedness of `t ↦ p(t * x - y)` for H-stable `p` when `x > 0` on `T`. -/
lemma hstable_real_roots_sub {n d : ℕ} {T : Finset (Fin n)} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hstab : HStableOn T p)
    (x y : Fin n → ℝ) (hx : ∀ j ∈ T, 0 < x j) :
    ∀ z : ℂ, mvEvalC p (fun j => z * (x j : ℂ) - (y j : ℂ)) = 0 → z.im = 0 := by
  intro z hz
  by_contra him
  set a : ℝ := z.re
  set b : ℝ := z.im
  have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him
  let w : Fin n → ℂ := fun j => (x j : ℂ) - Complex.I * (((a * x j - y j) / b : ℝ) : ℂ)
  have hw_re : ∀ j ∈ T, 0 < (w j).re := by
    intro j hj
    have : (w j).re = x j := by
      dsimp only [w]
      simp [Complex.sub_re, Complex.mul_re]
    rw [this]; exact hx j hj
  have heq : (fun j => z * (x j : ℂ) - (y j : ℂ)) =
      (fun j => ((b : ℂ) * Complex.I) * w j) := by
    funext j
    have hz_eq : z = (a : ℂ) + (b : ℂ) * Complex.I := (Complex.re_add_im z).symm
    dsimp only [w]
    rw [hz_eq]
    push_cast
    field_simp [hbne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heq, mvEvalC_smul hp] at hz
  have hbi_ne : ((b : ℂ) * Complex.I) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero hbne Complex.I_ne_zero)
  exact hstab w hw_re ((mul_eq_zero.mp hz).resolve_left hbi_ne)

/-- Real-rootedness of `t ↦ p(t * a + b)` when `a + b > 0` on `T` (Gurvits Corollary `two-vect`). -/
lemma hstable_real_roots_add {n d : ℕ} {T : Finset (Fin n)} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hstab : HStableOn T p)
    (a b : Fin n → ℝ) (hab : ∀ j ∈ T, 0 < a j + b j) :
    ∀ z : ℂ, mvEvalC p (fun j => (a j : ℂ) * z + (b j : ℂ)) = 0 → z.im = 0 := by
  intro z hz
  have hz1 : z - 1 ≠ 0 := by
    intro h0
    have hzeq : z = 1 := sub_eq_zero.mp h0
    rw [hzeq] at hz
    have hre : ∀ j ∈ T, 0 < ((a j : ℂ) * 1 + (b j : ℂ)).re := by
      intro j hj; simp [hab j hj]
    exact hstab _ hre hz
  have heq : (fun j => (a j : ℂ) * z + (b j : ℂ)) =
      (fun j => (z - 1) * ((1 / (z - 1)) * ((a j + b j : ℝ) : ℂ) - ((-a j : ℝ) : ℂ))) := by
    funext j
    push_cast
    field_simp [hz1]
    ring
  rw [heq, mvEvalC_smul hp] at hz
  have hroot : mvEvalC p (fun j => (1 / (z - 1)) * ((a j + b j : ℝ) : ℂ) - ((-a j : ℝ) : ℂ)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero d hz1)
  have him0 : (1 / (z - 1)).im = 0 := hstable_real_roots_sub hp hstab (fun j => a j + b j)
    (fun j => -a j) hab (1 / (z - 1)) hroot
  rw [one_div, Complex.inv_im] at him0
  have hns : Complex.normSq (z - 1) ≠ 0 := (Complex.normSq_pos.mpr hz1).ne'
  have hsub_im : (z - 1).im = 0 := by
    have := (div_eq_zero_iff.mp him0).resolve_right hns
    linarith
  simpa using hsub_im

/-- Modulus lower bound `|p(z)| ≥ |p(Re z)|` for H-stable `p` when `Re z > 0` on `T`
(Gurvits Corollary `max-prin`). -/
lemma hstable_abs_ge_re {n d : ℕ} {T : Finset (Fin n)} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hstab : HStableOn T p)
    (z : Fin n → ℂ) (hz : ∀ j ∈ T, 0 < (z j).re) :
    |mvEvalR p (fun j => (z j).re)| ≤ ‖mvEvalC p z‖ := by
  let x : Fin n → ℝ := fun j => (z j).re
  let y : Fin n → ℝ := fun j => (z j).im
  let L : Polynomial ℂ := linePolyC p (fun j => (x j : ℂ)) (fun j => -(y j : ℂ))
  have hL_info := linePolyC_natDegree_le_and_coeff_top hp (fun j => (x j : ℂ)) (fun j => -(y j : ℂ))
  have hlead_ne : mvEvalC p (fun j => (x j : ℂ)) ≠ 0 := hstab _ (by intro j hj; simpa [x] using hz j hj)
  have hL_deg : L.natDegree = d := by
    apply le_antisymm hL_info.1
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hL_info.2]; exact hlead_ne)
  have hL_lc : L.leadingCoeff = mvEvalC p (fun j => (x j : ℂ)) := by
    rw [Polynomial.leadingCoeff, hL_deg, hL_info.2]
  have hLne : L ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hL_lc; exact hlead_ne hL_lc.symm
  have hsplits : L.Splits := IsAlgClosed.splits L
  have hcard : L.roots.card = d := by rw [Polynomial.splits_iff_card_roots.mp hsplits, hL_deg]
  have hfac : L = Polynomial.C L.leadingCoeff * (L.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (Polynomial.splits_iff_card_roots.mp hsplits)).symm
  obtain ⟨l, hl_eq⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = L.roots := Quotient.exists_rep L.roots
  have hL_list : L = Polynomial.C L.leadingCoeff * (l.map fun r => Polynomial.X - Polynomial.C r).prod := by
    conv_lhs => rw [hfac, ← hl_eq]
    rw [Multiset.map_coe, Multiset.prod_coe]
  -- Evaluate `L` at `t = I`!
  have hL_posI : L.eval Complex.I = Complex.I ^ d * mvEvalC p z := by
    rw [linePolyC_eval]
    have hvec : (fun j => (x j : ℂ) * Complex.I + -(y j : ℂ)) =
        (fun j => Complex.I * z j) := by
      funext j
      have hzj : z j = (x j : ℂ) + (y j : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
      rw [hzj]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hvec, mvEvalC_smul hp]
  have hprod_eval : ∀ s : List ℂ,
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval Complex.I =
        (s.map fun r => Complex.I - r).prod := by
    intro s
    induction s with
    | nil => simp
    | cons r u ihu => simp [Polynomial.eval_mul, ihu]
  have hnorm_prod : 1 ≤ ‖(l.map fun r => Complex.I - r).prod‖ := by
    have hreal : ∀ r ∈ l, r.im = 0 := by
      intro r hr
      have h0 : L.eval r = 0 := (Polynomial.mem_roots hLne).mp (by rw [← hl_eq]; exact hr)
      rw [linePolyC_eval] at h0
      have h0' : mvEvalC p (fun j => r * (x j : ℂ) - (y j : ℂ)) = 0 := by
        convert h0 using 2; funext j; ring
      exact hstable_real_roots_sub hp hstab x y hz r h0'
    clear hL_list hL_posI hfac hsplits hcard hL_lc hL_deg hL_info hLne hl_eq
    induction l with
    | nil => simp
    | cons r u ihu =>
      simp only [List.map_cons, List.prod_cons, norm_mul]
      have h1 : 1 ≤ ‖Complex.I - r‖ := by
        have hrim : r.im = 0 := hreal r (List.mem_cons_self ..)
        have hsq : 1 ≤ ‖Complex.I - r‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre : (Complex.I - r).re = -r.re := by simp [Complex.sub_re]
          have him : (Complex.I - r).im = 1 := by simp [Complex.sub_im, hrim]
          rw [hre, him]
          nlinarith
        nlinarith [norm_nonneg (Complex.I - r)]
      have h2 : 1 ≤ ‖(u.map fun r => Complex.I - r).prod‖ :=
        ihu (fun a ha => hreal a (List.mem_cons_of_mem r ha))
      nlinarith [norm_nonneg (Complex.I - r)]
  have hnorm_eq : ‖mvEvalC p z‖ = |mvEvalR p x| * ‖(l.map fun r => Complex.I - r).prod‖ := by
    have h1 : ‖L.eval Complex.I‖ = ‖mvEvalC p z‖ := by
      rw [hL_posI, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [← h1]
    conv_lhs => rw [hL_list]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval, norm_mul, hL_lc, mvEvalC_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have habs : 0 ≤ |mvEvalR p x| := abs_nonneg _
  nlinarith

/-- Continuity of `ε ↦ (linePolyC p (a ε) (b ε)).coeff k` for continuous `a, b`. -/
lemma continuous_linePolyC_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {a b : ℝ → Fin n → ℂ} (ha : ∀ j, Continuous (fun ε => a ε j))
    (hb : ∀ j, Continuous (fun ε => b ε j)) (k : ℕ) :
    Continuous (fun ε : ℝ => (linePolyC p (a ε) (b ε)).coeff k) := by
  have hmul : ∀ {F G : ℝ → Polynomial ℂ},
      (∀ i, Continuous (fun ε => (F ε).coeff i)) →
      (∀ i, Continuous (fun ε => (G ε).coeff i)) →
      ∀ i, Continuous (fun ε => (F ε * G ε).coeff i) := by
    intro F G hF hG i
    simp_rw [Polynomial.coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hF x.1).mul (hG x.2)
  have hpow : ∀ {F : ℝ → Polynomial ℂ},
      (∀ i, Continuous (fun ε => (F ε).coeff i)) →
      ∀ r i, Continuous (fun ε => (F ε ^ r).coeff i) := by
    intro F hF r
    induction r with
    | zero => intro i; simp only [pow_zero]; exact continuous_const
    | succ r ihr => simp_rw [pow_succ]; exact hmul ihr hF
  have hprod : ∀ (s : Finset (Fin n)) (m : Fin n → ℕ),
      ∀ i, Continuous (fun ε =>
        (∏ j ∈ s, (Polynomial.C (a ε j) * Polynomial.X + Polynomial.C (b ε j)) ^ m j).coeff i) := by
    intro s m
    induction s using Finset.induction_on with
    | empty => intro i; simp only [prod_empty]; exact continuous_const
    | insert j s hj ih =>
      simp_rw [prod_insert hj]
      refine hmul (hpow ?_ (m j)) ih
      intro i
      rcases i with _ | _ | i
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C_zero, zero_add]
        exact hb j
      · have h1 : (fun ε => (Polynomial.C (a ε j) * Polynomial.X + Polynomial.C (b ε j)).coeff 1) =
            fun ε => a ε j := funext fun ε => by simp
        exact h1 ▸ ha j
      · have h2 : (fun ε => (Polynomial.C (a ε j) * Polynomial.X + Polynomial.C (b ε j)).coeff (i + 2)) =
            fun _ => 0 := funext fun ε => by simp
        exact h2 ▸ continuous_const
  unfold linePolyC
  simp_rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine continuous_finsetSum _ fun m _ => ?_
  simp only [RingHom.comp_apply, Polynomial.coeff_C_mul]
  exact continuous_const.mul (hprod univ m k)

/-- Gurvits `Fact Recur`: `extractVar j₀ p` is either `0` or `HStableOn (T.erase j₀)`! -/
lemma hstable_extractVar {n d : ℕ} {T : Finset (Fin n)} (j₀ : Fin n) (hj₀ : j₀ ∈ T)
    {p : MvPolynomial (Fin n) ℝ} (hp_hom : p.IsHomogeneous (d + 1))
    (hp_supp : SupportedOn T p) (hp_nn : ∀ m, 0 ≤ p.coeff m) (hp_stab : HStableOn T p) :
    extractVar j₀ p = 0 ∨ HStableOn (T.erase j₀) (extractVar j₀ p) := by
  by_cases hq0 : extractVar j₀ p = 0
  · exact Or.inl hq0
  right
  set q := extractVar j₀ p with hq_def
  have hq_hom : q.IsHomogeneous d := extractVar_homogeneous j₀ hp_hom
  have hq_supp : SupportedOn (T.erase j₀) q := extractVar_supportedOn j₀ hp_supp
  have hq_nn : ∀ m, 0 ≤ q.coeff m := extractVar_coeff_nonneg j₀ hp_nn
  -- If `T.erase j₀ = ∅`, then `d = 0` and `q = C c ≠ 0`!
  by_cases hTe : T.erase j₀ = ∅
  · intro z _
    have hq_pos : 0 < mvEvalR q (fun _ => 1) := by
      have hex : ∃ m, q.coeff m ≠ 0 := by
        by_contra hall; push Not at hall
        exact hq0 (MvPolynomial.ext_iff.mpr fun m => by simp [hall m])
      obtain ⟨m₀, hm₀⟩ := hex
      have hpos : 0 < q.coeff m₀ := lt_of_le_of_ne (hq_nn m₀) (Ne.symm hm₀)
      unfold mvEvalR
      rw [MvPolynomial.eval_eq']
      have hmem : m₀ ∈ q.support := MvPolynomial.mem_support_iff.mpr hm₀
      have hle : q.coeff m₀ * ∏ i : Fin n, (1 : ℝ) ^ m₀ i ≤
          ∑ m ∈ q.support, q.coeff m * ∏ i : Fin n, (1 : ℝ) ^ m i :=
        single_le_sum (f := fun m => q.coeff m * ∏ i : Fin n, (1 : ℝ) ^ m i)
          (fun m _ => mul_nonneg (hq_nn m) (prod_nonneg fun _ _ => by positivity)) hmem
      have hpos' : 0 < q.coeff m₀ * ∏ i : Fin n, (1 : ℝ) ^ m₀ i := by simpa using hpos
      exact lt_of_lt_of_le hpos' hle
    have heq : mvEvalC q z = (mvEvalR q (fun _ => 1) : ℂ) := by
      rw [← mvEvalC_ofReal]
      exact mvEvalC_congr_supportedOn hq_supp (fun j hj => by rw [hTe] at hj; simp at hj)
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hq_pos.ne'
  -- Nonempty `T.erase j₀`! Perturb `p` to `p_ε(Z) = p((I + ε J_T) Z)` which is H-SStable!
  have hTne : (T.erase j₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
  let perturb (ε : ℝ) : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.bind₁ (fun j =>
      if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) p
  have hpert_evalC_gen : ∀ (q' : MvPolynomial (Fin n) ℝ) (ε : ℝ) (z : Fin n → ℂ),
      mvEvalC (MvPolynomial.bind₁ (fun j =>
        if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) q') z =
        mvEvalC q' (fun j => if j ∈ T then z j + (ε : ℂ) * ∑ k ∈ T, z k else 0) := by
    intro q' ε z
    unfold mvEvalC
    induction q' using MvPolynomial.induction_on' with
    | monomial m c =>
      simp only [MvPolynomial.bind₁_monomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_monomial]
      congr 1
      change MvPolynomial.eval₂ (algebraMap ℝ ℂ) z
        (∏ j ∈ m.support, (if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) ^ m j) =
        ∏ j ∈ m.support, (if j ∈ T then z j + (ε : ℂ) * ∑ k ∈ T, z k else 0) ^ m j
      rw [MvPolynomial.eval₂_prod]
      refine prod_congr rfl fun j _ => ?_
      rw [MvPolynomial.eval₂_pow]
      congr 1
      split_ifs <;> simp [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum]
    | add p₁ p₂ ih₁ ih₂ =>
      simp [map_add, MvPolynomial.eval₂_add, ih₁, ih₂]
  have hpert_evalC : ∀ (ε : ℝ) (z : Fin n → ℂ),
      mvEvalC (perturb ε) z =
        mvEvalC p (fun j => if j ∈ T then z j + (ε : ℂ) * ∑ k ∈ T, z k else 0) :=
    fun ε z => hpert_evalC_gen p ε z
  have hpert_lineC : ∀ (ε : ℝ) (a b : Fin n → ℂ),
      linePolyC (perturb ε) a b =
        linePolyC p
          (fun j => if j ∈ T then a j + (ε : ℂ) * ∑ k ∈ T, a k else 0)
          (fun j => if j ∈ T then b j + (ε : ℂ) * ∑ k ∈ T, b k else 0) := by
    intro ε a b
    apply Polynomial.funext
    intro t
    rw [linePolyC_eval, linePolyC_eval, hpert_evalC]
    congr 1
    funext j
    split_ifs
    · simp only [add_mul, sum_add_distrib, mul_add, mul_sum, sum_mul]
      have h1 : ∑ x ∈ T, (ε : ℂ) * (a x * t) = ∑ x ∈ T, (ε : ℂ) * a x * t :=
        sum_congr rfl fun x _ => by ring
      rw [h1]; ring
    · simp
  have hpert_hom : ∀ ε : ℝ, (perturb ε).IsHomogeneous (d + 1) := by
    intro ε
    have hlin : ∀ j, (if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else (0 : MvPolynomial (Fin n) ℝ)).IsHomogeneous 1 := by
      intro j
      split_ifs
      · refine (MvPolynomial.isHomogeneous_X ℝ j).add ?_
        have hsum : (∑ k ∈ T, (MvPolynomial.X k : MvPolynomial (Fin n) ℝ)).IsHomogeneous 1 :=
          isHomogeneous_finsetSum T _ (fun k _ => MvPolynomial.isHomogeneous_X ℝ k)
        simpa using (MvPolynomial.isHomogeneous_C (Fin n) ε).mul hsum
      · exact MvPolynomial.isHomogeneous_zero (Fin n) ℝ 1
    have hbind_hom : ∀ (q' : MvPolynomial (Fin n) ℝ) (r : ℕ), q'.IsHomogeneous r →
        (MvPolynomial.bind₁ (fun j =>
          if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) q').IsHomogeneous r := by
      intro q' r hq'
      rw [MvPolynomial.as_sum q', map_sum]
      refine isHomogeneous_finsetSum q'.support _ fun m hm => ?_
      rw [MvPolynomial.bind₁_monomial]
      have hdeg : ∑ j : Fin n, m j = r := isHomogeneous_sum_univ hq' hm
      have hprod_hom : (∏ j ∈ m.support,
          (if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) ^ m j).IsHomogeneous r := by
        have h1 : (∏ j ∈ m.support,
            (if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) ^ m j) =
            ∏ j : Fin n, (if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) ^ m j := by
          refine Finset.prod_subset (subset_univ _) fun j _ hj => ?_
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        rw [h1, ← hdeg]
        exact isHomogeneous_finsetProd univ _ m (fun j _ => by
          simpa using (hlin j).pow (m j))
      change (MvPolynomial.C (q'.coeff m) * ∏ j ∈ m.support,
        (if j ∈ T then MvPolynomial.X j + MvPolynomial.C ε * ∑ k ∈ T, MvPolynomial.X k else 0) ^ m j).IsHomogeneous r
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (q'.coeff m)).mul hprod_hom
    exact hbind_hom p (d + 1) hp_hom
  -- For EVERY `ε > 0`, `q_ε := extractVar j₀ (perturb ε)` is `HStableOn (T.erase j₀)` by Gauss-Lucas!
  have hqε_stab : ∀ ε : ℝ, 0 < ε → HStableOn (T.erase j₀) (extractVar j₀ (perturb ε)) := by
    intro ε hε z hz
    let z0 : Fin n → ℂ := Function.update z j₀ 0
    have hz0_eq : mvEvalC (extractVar j₀ (perturb ε)) z =
        mvEvalC (extractVar j₀ (perturb ε)) z0 := by
      unfold mvEvalC
      rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
      refine sum_congr rfl fun m hm => ?_
      congr 1
      refine prod_congr rfl fun j _ => ?_
      by_cases hjj : j = j₀
      · subst hjj
        have hc := MvPolynomial.mem_support_iff.mp hm
        rw [extractVar_coeff] at hc
        have hm0 : m j = 0 := by
          by_contra hne; simp [hne] at hc
        simp [hm0]
      · simp [z0, Function.update_of_ne hjj]
    rw [hz0_eq, ← linePolyC_coeff_one_eq_extractVar j₀ (perturb ε) z0 (by simp [z0])]
    have hcoeff1_eq : (linePolyC (perturb ε) (Pi.single j₀ 1) z0).coeff 1 =
        (linePolyC (perturb ε) (Pi.single j₀ 1) z0).derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    rw [hcoeff1_eq]
    refine gauss_lucas_at_zero ?_ ?_
    · -- `natDegree = d + 1 > 0` because top coeff = `evalC (perturb ε) (Pi.single j₀ 1) ≠ 0`!
      have htop := (linePolyC_natDegree_le_and_coeff_top (hpert_hom ε) (Pi.single j₀ 1) z0).2
      have hne : mvEvalC (perturb ε) (Pi.single j₀ 1) ≠ 0 := by
        rw [hpert_evalC]
        refine hp_stab _ fun j hj => ?_
        have hsum1 : ∑ k ∈ T, ((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k) = 1 := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd hj₀ h
        simp only [hj, ↓reduceIte, hsum1, mul_one, Complex.add_re, Complex.ofReal_re]
        have h0 : 0 ≤ ((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) j).re := by
          by_cases hjj : j = j₀ <;> simp [hjj]
        linarith
      have hdeg_ge : d + 1 ≤ (linePolyC (perturb ε) (Pi.single j₀ 1) z0).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact hne)
      omega
    · -- Hurwitz: for all `t` with `0 ≤ t.re`, `evalC (perturb ε) (t * e_{j₀} + z0) ≠ 0`!
      intro t ht
      rw [linePolyC_eval, hpert_evalC]
      refine hp_stab _ fun j hj => ?_
      simp only [hj, ↓reduceIte, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hre_nn : ∀ k ∈ T, 0 ≤ (((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k) * t + z0 k).re := by
        intro k hk
        by_cases hkj : k = j₀
        · subst hkj; simpa [z0] using ht
        · simp only [Pi.single_eq_of_ne hkj, zero_mul, zero_add, z0,
            Function.update_of_ne hkj]
          exact (hz k (mem_erase.mpr ⟨hkj, hk⟩)).le
      have hre_sum_pos : 0 < ∑ k ∈ T, (((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k) * t + z0 k).re := by
        obtain ⟨k₀, hk₀⟩ := hTne
        have hk₀T : k₀ ∈ T := (mem_erase.mp hk₀).2
        have hk₀ne : k₀ ≠ j₀ := (mem_erase.mp hk₀).1
        have hpos_k₀ : 0 < (((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k₀) * t + z0 k₀).re := by
          simp only [Pi.single_eq_of_ne hk₀ne, zero_mul, zero_add, z0,
            Function.update_of_ne hk₀ne]
          exact hz k₀ hk₀
        exact lt_of_lt_of_le hpos_k₀ (single_le_sum hre_nn hk₀T)
      have hsum_re : (∑ k ∈ T, (((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k) * t + z0 k)).re =
          ∑ k ∈ T, (((Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k) * t + z0 k).re := by
        simp [Complex.re_sum]
      rw [hsum_re]
      have h1 := hre_nn j hj
      simp only [Complex.add_re, Complex.mul_re] at h1
      have h2 := mul_pos hε hre_sum_pos
      linarith
  -- Now prove `mvEvalC q z ≠ 0` for any `z` with `∀ j ∈ T.erase j₀, 0 < (z j).re` by `ε → 0+`!
  intro z hz
  let x : Fin n → ℝ := fun j => (z j).re
  have hqx_pos : 0 < mvEvalR q x := by
    have hex : ∃ m, q.coeff m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq0 (MvPolynomial.ext_iff.mpr fun m => by simp [hall m])
    obtain ⟨m₀, hm₀⟩ := hex
    have hpos : 0 < q.coeff m₀ := lt_of_le_of_ne (hq_nn m₀) (Ne.symm hm₀)
    have hprod_pos : 0 < ∏ j : Fin n, (x j) ^ m₀ j := by
      refine prod_pos fun j _ => ?_
      by_cases hmj : m₀ j = 0
      · rw [hmj, pow_zero]; exact zero_lt_one
      · exact pow_pos (hz j (hq_supp m₀ (MvPolynomial.mem_support_iff.mpr hm₀) j hmj)) _
    unfold mvEvalR
    rw [MvPolynomial.eval_eq']
    have hle : q.coeff m₀ * ∏ j : Fin n, (x j) ^ m₀ j ≤
        ∑ m ∈ q.support, q.coeff m * ∏ j : Fin n, (x j) ^ m j :=
      single_le_sum (f := fun m => q.coeff m * ∏ j : Fin n, (x j) ^ m j)
        (fun m hm => mul_nonneg (hq_nn m) (prod_nonneg fun j _ => by
          by_cases hmj : m j = 0
          · rw [hmj, pow_zero]; exact zero_le_one
          · exact pow_nonneg (hz j (hq_supp m hm j hmj)).le _)) (MvPolynomial.mem_support_iff.mpr hm₀)
    exact lt_of_lt_of_le (mul_pos hpos hprod_pos) hle
  -- For every `ε > 0`, `|mvEvalR (q_ε) x| ≤ ‖mvEvalC (q_ε) z‖` by `hstable_abs_ge_re`!
  have hle_ε : ∀ ε : ℝ, 0 < ε →
      |mvEvalR (extractVar j₀ (perturb ε)) x| ≤ ‖mvEvalC (extractVar j₀ (perturb ε)) z‖ :=
    fun ε hε => hstable_abs_ge_re (extractVar_homogeneous j₀ (hpert_hom ε)) (hqε_stab ε hε) z hz
  -- Take `ε → 0+` using `continuous_linePolyC_coeff`!
  have hcont_eval : ∀ w : Fin n → ℂ,
      Continuous (fun ε : ℝ => mvEvalC (extractVar j₀ (perturb ε)) w) ∧
      mvEvalC (extractVar j₀ (perturb 0)) w = mvEvalC q w := by
    intro w
    let w0 : Fin n → ℂ := Function.update w j₀ 0
    have hweq : ∀ ε : ℝ, mvEvalC (extractVar j₀ (perturb ε)) w =
        (linePolyC p
          (fun j => if j ∈ T then (Pi.single j₀ (1 : ℂ) : Fin n → ℂ) j + (ε : ℂ) * ∑ k ∈ T, (Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k else 0)
          (fun j => if j ∈ T then w0 j + (ε : ℂ) * ∑ k ∈ T, w0 k else 0)).coeff 1 := by
      intro ε
      have h1 : mvEvalC (extractVar j₀ (perturb ε)) w = mvEvalC (extractVar j₀ (perturb ε)) w0 := by
        unfold mvEvalC
        rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
        refine sum_congr rfl fun m hm => ?_
        congr 1
        refine prod_congr rfl fun j _ => ?_
        by_cases hjj : j = j₀
        · subst hjj
          have hc := MvPolynomial.mem_support_iff.mp hm
          rw [extractVar_coeff] at hc
          have hm0 : m j = 0 := by
            by_contra hne; simp [hne] at hc
          simp [hm0]
        · simp [w0, Function.update_of_ne hjj]
      rw [h1, ← linePolyC_coeff_one_eq_extractVar j₀ (perturb ε) w0 (by simp [w0]), hpert_lineC]
    simp_rw [hweq]
    constructor
    · refine continuous_linePolyC_coeff p (fun j => ?_) (fun j => ?_) 1
      · split_ifs
        · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        · exact continuous_const
      · split_ifs
        · exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        · exact continuous_const
    · have h0 : linePolyC p
          (fun j => if j ∈ T then (Pi.single j₀ (1 : ℂ) : Fin n → ℂ) j + ((0 : ℝ) : ℂ) * ∑ k ∈ T, (Pi.single j₀ (1 : ℂ) : Fin n → ℂ) k else 0)
          (fun j => if j ∈ T then w0 j + ((0 : ℝ) : ℂ) * ∑ k ∈ T, w0 k else 0) =
          linePolyC p (Pi.single j₀ 1) w0 := by
        apply Polynomial.funext; intro t
        rw [linePolyC_eval, linePolyC_eval]
        exact mvEvalC_congr_supportedOn hp_supp (fun j hj => by simp [hj])
      rw [h0, linePolyC_coeff_one_eq_extractVar j₀ p w0 (by simp [w0])]
      exact mvEvalC_congr_supportedOn hq_supp (fun j hj => by
        simp [w0, Function.update_of_ne (mem_erase.mp hj).1])
  have hcontL : Continuous (fun ε : ℝ => |mvEvalR (extractVar j₀ (perturb ε)) x|) := by
    have hnorm : ∀ ε : ℝ, |mvEvalR (extractVar j₀ (perturb ε)) x| =
        ‖mvEvalC (extractVar j₀ (perturb ε)) (fun j => (x j : ℂ))‖ := fun ε => by
      rw [mvEvalC_ofReal, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hnorm]
    exact (hcont_eval (fun j => (x j : ℂ))).1.norm
  have hcontR : Continuous (fun ε : ℝ => ‖mvEvalC (extractVar j₀ (perturb ε)) z‖) :=
    (hcont_eval z).1.norm
  have hTL : Tendsto (fun ε : ℝ => |mvEvalR (extractVar j₀ (perturb ε)) x|) (𝓝[>] 0)
      (𝓝 |mvEvalR q x|) := by
    have h0 : |mvEvalR (extractVar j₀ (perturb 0)) x| = |mvEvalR q x| := by
      have := (hcont_eval (fun j => (x j : ℂ))).2
      rw [mvEvalC_ofReal, mvEvalC_ofReal] at this
      rw [Complex.ofReal_injective this]
    rw [← h0]
    exact hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hTR : Tendsto (fun ε : ℝ => ‖mvEvalC (extractVar j₀ (perturb ε)) z‖) (𝓝[>] 0)
      (𝓝 ‖mvEvalC q z‖) := by
    have h0 : ‖mvEvalC (extractVar j₀ (perturb 0)) z‖ = ‖mvEvalC q z‖ := by
      rw [(hcont_eval z).2]
    rw [← h0]
    exact hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlim : |mvEvalR q x| ≤ ‖mvEvalC q z‖ :=
    le_of_tendsto_of_tendsto hTL hTR (hev_pos.mono hle_ε)
  have hpos_norm : 0 < ‖mvEvalC q z‖ := lt_of_lt_of_le (abs_pos.mpr hqx_pos.ne') hlim
  exact norm_pos_iff.mp hpos_norm

/-- Indicator multi-index `1_T` on `Fin n`. -/
noncomputable def indFinsupp {n : ℕ} (T : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ j ∈ T, Finsupp.single j 1

lemma indFinsupp_apply {n : ℕ} (T : Finset (Fin n)) (j : Fin n) :
    indFinsupp T j = if j ∈ T then 1 else 0 := by
  unfold indFinsupp
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ∈ T
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Finsupp.single_eq_of_ne hk.symm]
    · intro h; exact absurd hj h
  · rw [if_neg hj]
    refine sum_eq_zero fun k hk => ?_
    have hne : k ≠ j := fun h => hj (h ▸ hk)
    exact Finsupp.single_eq_of_ne hne.symm

lemma indFinsupp_insert {n : ℕ} {T : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∉ T) :
    indFinsupp (insert j₀ T) = indFinsupp T + Finsupp.single j₀ 1 := by
  unfold indFinsupp
  rw [Finset.sum_insert hj₀, add_comm]

/-- Gurvits's 2008 H-stable capacity theorem:
for any `d`-homogeneous polynomial `p` supported on `T` (`T.card = d`) with nonnegative
coefficients and `HStableOn T p`, if `M ≥ 0` satisfies `M * ∏ j ∈ T, x j ≤ p(x)` for all `x > 0`
on `T`, then `M * vdw d ≤ p.coeff (indFinsupp T)`. -/
theorem gurvits_cap_theorem {n d : ℕ} :
    ∀ (T : Finset (Fin n)) (_hcard : T.card = d) (p : MvPolynomial (Fin n) ℝ),
      p.IsHomogeneous d → SupportedOn T p → (∀ m, 0 ≤ p.coeff m) → HStableOn T p →
      ∀ (M : ℝ), 0 ≤ M →
        (∀ x : Fin n → ℝ, (∀ j ∈ T, 0 < x j) → M * (∏ j ∈ T, x j) ≤ mvEvalR p x) →
        M * vdw d ≤ p.coeff (indFinsupp T) := by
  induction d with
  | zero =>
    intro T hcard p hp_hom hT _ _ M _ hM
    have hT0 : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT0
    have h1 := hM (fun _ => 1) (fun j hj => by simp at hj)
    have hev : mvEvalR p (fun _ => 1) = p.coeff 0 := by
      unfold mvEvalR
      rw [MvPolynomial.eval_eq']
      by_cases h0 : (0 : Fin n →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro m hm hne
          exfalso
          have hdeg : ∑ j : Fin n, m j = 0 := isHomogeneous_sum_univ hp_hom hm
          apply hne
          ext j
          exact Finset.sum_eq_zero_iff.mp hdeg j (mem_univ j)
        · intro h; exact absurd h0 h
      · have hc0 : p.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
        rw [hc0]
        refine sum_eq_zero fun m hm => ?_
        have hdeg : ∑ j : Fin n, m j = 0 := isHomogeneous_sum_univ hp_hom hm
        have hm0 : m = 0 := by
          ext j
          exact Finset.sum_eq_zero_iff.mp hdeg j (mem_univ j)
        rw [hm0, hc0, zero_mul]
    rw [prod_empty, mul_one, hev] at h1
    have hvdw0 : vdw 0 = 1 := by unfold vdw; norm_num
    rw [hvdw0, mul_one, indFinsupp, Finset.sum_empty]
    exact h1
  | succ d ih =>
    intro T hcard p hp_hom hT hp_nn hp_stab M hM_nn hM
    rcases hM_nn.eq_or_lt with rfl | hM_pos
    · rw [zero_mul]; exact hp_nn _
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hTne
    let T' : Finset (Fin n) := T.erase j₀
    have hcard' : T'.card = d := by
      have h1 : T'.card = T.card - 1 := Finset.card_erase_of_mem hj₀
      omega
    let q : MvPolynomial (Fin n) ℝ := extractVar j₀ p
    have hq_hom : q.IsHomogeneous d := extractVar_homogeneous j₀ hp_hom
    have hq_supp : SupportedOn T' q := extractVar_supportedOn j₀ hT
    have hq_nn : ∀ m, 0 ≤ q.coeff m := extractVar_coeff_nonneg j₀ hp_nn
    -- Prove capacity bound for `q` on `T'` with constant `M * Gfac d`!
    have hq_bound : ∀ x : Fin n → ℝ, (∀ j ∈ T', 0 < x j) →
        (M * Gfac d) * (∏ j ∈ T', x j) ≤ mvEvalR q x := by
      intro x hx
      let x0 : Fin n → ℝ := fun j => if j ∈ T' then x j else 0
      have hx0_j₀ : x0 j₀ = 0 := by simp [x0, T']
      have hqx0 : mvEvalR q x = mvEvalR q x0 :=
        mvEvalR_congr_supportedOn hq_supp (fun j hj => by simp [x0, hj])
      rw [hqx0, ← linePolyR_coeff_one_eq_extractVar j₀ p x0 hx0_j₀]
      let Q : Polynomial ℝ := linePolyR p (Pi.single j₀ 1) x0
      have hQ_deg : Q.natDegree ≤ d + 1 := linePolyR_natDegree_le hp_hom _ _
      have hQ_nn : ∀ i, 0 ≤ Q.coeff i := linePolyR_coeff_nonneg hp_nn
        (fun j => by by_cases h : j = j₀ <;> simp [h])
        (fun j => by
          dsimp only [x0]
          split_ifs with hj
          · exact (hx j hj).le
          · exact le_rfl)
      have hQ_real : ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0 := by
        intro z hz
        rw [linePolyR_map, linePolyC_eval] at hz
        refine hstable_real_roots_add hp_hom hp_stab (Pi.single j₀ 1) x0 ?_ z hz
        intro j hj
        by_cases hjj : j = j₀
        · subst hjj; simp [hx0_j₀]
        · have hj' : j ∈ T' := mem_erase.mpr ⟨hjj, hj⟩
          simp [Pi.single_eq_of_ne hjj, x0, hj', hx j hj']
      have hC_nn : 0 ≤ M * (∏ j ∈ T', x j) :=
        mul_nonneg hM_pos.le (prod_nonneg fun j hj => (hx j hj).le)
      have hQ_bound : ∀ t : ℝ, 0 < t → (M * (∏ j ∈ T', x j)) * t ≤ Q.eval t := by
        intro t ht
        rw [linePolyR_eval]
        have hpos : ∀ j ∈ T, 0 < (Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j * t + x0 j := by
          intro j hj
          by_cases hjj : j = j₀
          · subst hjj; simp [hx0_j₀, ht]
          · have hj' : j ∈ T' := mem_erase.mpr ⟨hjj, hj⟩
            simp [Pi.single_eq_of_ne hjj, x0, hj', hx j hj']
        have hprod : ∏ j ∈ T, ((Pi.single j₀ (1 : ℝ) : Fin n → ℝ) j * t + x0 j) = t * ∏ j ∈ T', x j := by
          rw [← Finset.mul_prod_erase T _ hj₀]
          congr 1
          · simp [hx0_j₀]
          · refine prod_congr rfl fun j hj => ?_
            have hne : j ≠ j₀ := (mem_erase.mp hj).1
            simp [Pi.single_eq_of_ne hne, x0, hj]
        have h1 := hM _ hpos
        rw [hprod] at h1
        linarith
      have hder := univariate_derest (d := d + 1) (by omega) hQ_deg hQ_nn hQ_real hC_nn hQ_bound
      simp only [Nat.add_sub_cancel] at hder
      calc (M * Gfac d) * (∏ j ∈ T', x j)
          = (M * (∏ j ∈ T', x j)) * Gfac d := by ring
        _ ≤ Q.coeff 1 := hder
    -- Show `q ≠ 0`, hence `HStableOn T' q`, and apply `ih`!
    have hq_ne : q ≠ 0 := by
      intro hq0
      have h1 := hq_bound (fun _ => 1) (fun _ _ => zero_lt_one)
      rw [hq0] at h1
      have hGpos : 0 < Gfac d := by
        unfold Gfac
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · simp
        · positivity
      have hev0 : mvEvalR (0 : MvPolynomial (Fin n) ℝ) (fun _ => 1) = 0 := by simp [mvEvalR]
      rw [hev0] at h1
      simp only [prod_const_one, mul_one] at h1
      linarith [mul_pos hM_pos hGpos]
    have hq_stab : HStableOn T' q := (hstable_extractVar j₀ hj₀ hp_hom hT hp_nn hp_stab).resolve_left hq_ne
    have hih := ih T' hcard' q hq_hom hq_supp hq_nn hq_stab (M * Gfac d)
      (mul_nonneg hM_pos.le (Gfac_nonneg d)) hq_bound
    have hvdw : Gfac d * vdw d = vdw (d + 1) := by
      rw [← Gfac_telescopes, ← Gfac_telescopes, prod_range_succ, mul_comm]
    have hcoeff_eq : q.coeff (indFinsupp T') = p.coeff (indFinsupp T) := by
      dsimp only [q]
      rw [extractVar_coeff]
      have hnot : j₀ ∉ T' := Finset.notMem_erase j₀ T
      have h0 : indFinsupp T' j₀ = 0 := by rw [indFinsupp_apply, if_neg hnot]
      rw [if_pos h0, ← indFinsupp_insert hnot, Finset.insert_erase hj₀]
    rw [hcoeff_eq] at hih
    calc M * vdw (d + 1)
        = M * (Gfac d * vdw d) := by rw [hvdw]
      _ = M * Gfac d * vdw d := by ring
      _ ≤ p.coeff (indFinsupp T) := hih

/- ## Part 3C: Applying Gurvits's Capacity Theorem to `FsubPoly` -/

/-- Multivariate polynomial representation of `Fsub Q S`. -/
noncomputable def FsubPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ f : {j // j ∈ S} ↪ Fin n,
    MvPolynomial.C (∏ j : {j // j ∈ S}, Q (f j) j.1) *
    ∏ i ∈ (univ.image f)ᶜ, ∑ j ∈ Sᶜ, MvPolynomial.C (Q i j) * MvPolynomial.X j

lemma FsubPoly_evalR {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (x : Fin n → ℝ) :
    mvEvalR (FsubPoly Q S) x = Fsub Q S x := by
  unfold FsubPoly mvEvalR Fsub
  simp [map_sum, map_mul, map_prod]

lemma supportedOn_add {n : ℕ} {T : Finset (Fin n)} {p q : MvPolynomial (Fin n) ℝ}
    (hp : SupportedOn T p) (hq : SupportedOn T q) : SupportedOn T (p + q) := by
  intro m hm j hj
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h j hj
  · exact hq m h j hj

lemma supportedOn_sum {n : ℕ} {ι : Type*} {T : Finset (Fin n)} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (hf : ∀ i ∈ s, SupportedOn T (f i)) :
    SupportedOn T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact supportedOn_add (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma supportedOn_mul {n : ℕ} {T : Finset (Fin n)} {p q : MvPolynomial (Fin n) ℝ}
    (hp : SupportedOn T p) (hq : SupportedOn T q) : SupportedOn T (p * q) := by
  intro m hm j hj
  have hmem := MvPolynomial.support_mul p q hm
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hmem
  rw [← hab] at hj
  have hor : a j ≠ 0 ∨ b j ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hj (by simp [hboth.1, hboth.2])
  rcases hor with ha' | hb'
  · exact hp a ha j ha'
  · exact hq b hb j hb'

lemma supportedOn_prod {n : ℕ} {ι : Type*} {T : Finset (Fin n)} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (hf : ∀ i ∈ s, SupportedOn T (f i)) :
    SupportedOn T (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm j hj
    have h0 : m = 0 := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp (by simpa using hm : m ∈ (1 : MvPolynomial (Fin n) ℝ).support)
      rw [MvPolynomial.coeff_one] at hc
      split_ifs at hc with h
      · exact hne h.symm
      · exact hc rfl
    subst h0; simp at hj
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact supportedOn_mul (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma coeff_nonneg_mul {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) (m : Fin n →₀ ℕ) :
    0 ≤ (p * q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma coeff_nonneg_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (hf : ∀ i ∈ s, ∀ m, 0 ≤ (f i).coeff m) : ∀ m, 0 ≤ (∏ i ∈ s, f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m; simp only [prod_empty]
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_one]
    · rw [MvPolynomial.coeff_one]
      split_ifs with h
      · exact absurd h.symm hm
      · exact le_rfl
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact coeff_nonneg_mul (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma FsubPoly_hom {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    (FsubPoly Q S).IsHomogeneous Sᶜ.card := by
  unfold FsubPoly
  refine isHomogeneous_finsetSum univ _ fun f _ => ?_
  have hcard_f : ((univ.image f)ᶜ).card = Sᶜ.card := by
    have h1 := Finset.card_add_card_compl (univ.image f)
    have h2 := Finset.card_add_card_compl S
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_coe] at h1
    omega
  have hlin : ∀ i : Fin n, (∑ j ∈ Sᶜ, MvPolynomial.C (Q i j) * MvPolynomial.X j).IsHomogeneous 1 :=
    fun i => isHomogeneous_finsetSum Sᶜ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) (Q i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  have hprod := isHomogeneous_finsetProd (univ.image f)ᶜ _ (fun _ => 1) (fun i _ => hlin i)
  simp only [sum_const, smul_eq_mul, mul_one, hcard_f] at hprod
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (∏ j : {j // j ∈ S}, Q (f j) j.1)).mul hprod

lemma FsubPoly_supp {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    SupportedOn Sᶜ (FsubPoly Q S) := by
  unfold FsubPoly
  refine supportedOn_sum univ _ fun f _ => supportedOn_mul ?_ (supportedOn_prod _ _ fun i _ =>
    supportedOn_sum Sᶜ _ fun j hj => supportedOn_mul ?_ ?_)
  · intro m hm j hj
    have h0 : m = 0 := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_C] at hc
      split_ifs at hc with h
      · exact hne h.symm
      · exact hc rfl
    subst h0; simp at hj
  · intro m hm j' hj'
    have h0 : m = 0 := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_C] at hc
      split_ifs at hc with h
      · exact hne h.symm
      · exact hc rfl
    subst h0; simp at hj'
  · intro m hm j' hj'
    have h1 : m = Finsupp.single j 1 := by
      have : m ∈ (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).support := hm
      rw [MvPolynomial.support_X] at this
      exact Finset.mem_singleton.mp this
    subst h1
    by_cases hjj : j' = j
    · rwa [hjj]
    · exfalso; exact hj' (Finsupp.single_eq_of_ne hjj)

lemma FsubPoly_coeff_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 ≤ Q i j)
    (S : Finset (Fin n)) : ∀ m, 0 ≤ (FsubPoly Q S).coeff m := by
  unfold FsubPoly
  intro m
  rw [MvPolynomial.coeff_sum]
  refine sum_nonneg fun f _ => coeff_nonneg_mul ?_ (coeff_nonneg_prod _ _ fun i _ m' => ?_) m
  · intro m'
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact prod_nonneg fun j _ => hQ _ _
    · exact le_rfl
  · rw [MvPolynomial.coeff_sum]
    refine sum_nonneg fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul]
    refine mul_nonneg (hQ i j) ?_
    rw [MvPolynomial.coeff_X]
    split_ifs <;> norm_num

/-- Extend an injection `f : S ↪ Fin n` to `insert j₀ S ↪ Fin n` by mapping `j₀` to `i₀ ∉ image f`. -/
def extendEmb {n : ℕ} {S : Finset (Fin n)} (j₀ : Fin n)
    (f : {j // j ∈ S} ↪ Fin n) (i₀ : {i // i ∈ (univ.image f)ᶜ}) :
    {j // j ∈ insert j₀ S} ↪ Fin n :=
  ⟨fun j => if h : j.1 = j₀ then i₀.1 else f ⟨j.1, (mem_insert.mp j.2).resolve_left h⟩,
   by
     intro a b hab
     apply Subtype.ext
     by_cases ha : a.1 = j₀ <;> by_cases hb : b.1 = j₀
     · exact ha.trans hb.symm
     · simp only [dif_pos ha, dif_neg hb] at hab
       have hmem : i₀.1 ∈ univ.image f := by
         rw [hab]; exact mem_image.mpr ⟨⟨b.1, _⟩, mem_univ _, rfl⟩
       exact absurd hmem (mem_compl.mp i₀.2)
     · simp only [dif_neg ha, dif_pos hb] at hab
       have hmem : i₀.1 ∈ univ.image f := by
         rw [← hab]; exact mem_image.mpr ⟨⟨a.1, _⟩, mem_univ _, rfl⟩
       exact absurd hmem (mem_compl.mp i₀.2)
     · simp only [dif_neg ha, dif_neg hb] at hab
       exact congrArg (Subtype.val : {j // j ∈ S} → Fin n) (f.injective hab)⟩

lemma extendEmb_self {n : ℕ} {S : Finset (Fin n)} (j₀ : Fin n)
    (f : {j // j ∈ S} ↪ Fin n) (i₀ : {i // i ∈ (univ.image f)ᶜ}) :
    extendEmb j₀ f i₀ ⟨j₀, mem_insert_self j₀ S⟩ = i₀.1 := by
  dsimp [extendEmb]
  exact dif_pos rfl

lemma extendEmb_of_mem {n : ℕ} {S : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∉ S)
    (f : {j // j ∈ S} ↪ Fin n) (i₀ : {i // i ∈ (univ.image f)ᶜ}) (j : {j // j ∈ S}) :
    extendEmb j₀ f i₀ ⟨j.1, mem_insert_of_mem j.2⟩ = f j := by
  have hne : j.1 ≠ j₀ := fun h => hj₀ (h ▸ j.2)
  dsimp [extendEmb]
  exact dif_neg hne

/-- Extracting variable `j₀ ∉ S` from `FsubPoly Q S` produces `FsubPoly Q (insert j₀ S)`. -/
lemma extractVar_FsubPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) {S : Finset (Fin n)}
    {j₀ : Fin n} (hj₀ : j₀ ∉ S) :
    extractVar j₀ (FsubPoly Q S) = FsubPoly Q (insert j₀ S) := by
  classical
  -- Prove `mvEvalR` agrees for all `x : Fin n → ℝ`, then apply `MvPolynomial.funext`!
  apply MvPolynomial.funext
  intro x
  let x0 : Fin n → ℝ := Function.update x j₀ 0
  have hL : mvEvalR (extractVar j₀ (FsubPoly Q S)) x =
      (linePolyR (FsubPoly Q S) (Pi.single j₀ 1) x0).coeff 1 := by
    have hsupp := extractVar_supportedOn j₀ (FsubPoly_supp Q S)
    have heq : mvEvalR (extractVar j₀ (FsubPoly Q S)) x =
        mvEvalR (extractVar j₀ (FsubPoly Q S)) x0 :=
      mvEvalR_congr_supportedOn hsupp fun j hj => by
        simp [x0, Function.update_of_ne (mem_erase.mp hj).1]
    rw [heq, linePolyR_coeff_one_eq_extractVar j₀ _ x0 (by simp [x0])]
  have hR : mvEvalR (FsubPoly Q (insert j₀ S)) x = Fsub Q (insert j₀ S) x0 := by
    have heq : mvEvalR (FsubPoly Q (insert j₀ S)) x =
        mvEvalR (FsubPoly Q (insert j₀ S)) x0 :=
      mvEvalR_congr_supportedOn (FsubPoly_supp Q (insert j₀ S)) fun j hj => by
        have hne : j ≠ j₀ := by
          intro h; subst h; simp at hj
        simp [x0, Function.update_of_ne hne]
    rw [heq, FsubPoly_evalR]
  change mvEvalR (extractVar j₀ (FsubPoly Q S)) x = mvEvalR (FsubPoly Q (insert j₀ S)) x
  rw [hL, hR]
  -- Compute `(linePolyR (FsubPoly Q S) (Pi.single j₀ 1) x0).coeff 1`!
  have hprod_coeff1 : ∀ (U : Finset (Fin n)) (a b : Fin n → ℝ),
      (∏ i ∈ U, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff 1 =
        ∑ i₀ ∈ U, a i₀ * ∏ i ∈ U.erase i₀, b i := by
    intro U a b
    have hprod_coeff0 : ∀ (V : Finset (Fin n)),
        (∏ i ∈ V, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff 0 =
          ∏ i ∈ V, b i := by
      intro V
      induction V using Finset.induction_on with
      | empty => simp
      | insert u V hu ihV =>
        rw [prod_insert hu, prod_insert hu, Polynomial.mul_coeff_zero, ihV]
        simp
    induction U using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | insert u U hu ihU =>
      rw [prod_insert hu, sum_insert hu, erase_insert hu]
      have hstep : ((Polynomial.C (a u) * Polynomial.X + Polynomial.C (b u)) *
          ∏ i ∈ U, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff (0 + 1) =
          a u * (∏ i ∈ U, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff 0 +
          b u * (∏ i ∈ U, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff 1 := by
        rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul]
      change ((Polynomial.C (a u) * Polynomial.X + Polynomial.C (b u)) *
          ∏ i ∈ U, (Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).coeff (0 + 1) = _
      rw [hstep, hprod_coeff0 U, ihU, mul_sum]
      congr 1
      refine sum_congr rfl fun i₀ hi₀ => ?_
      have hne : u ≠ i₀ := fun h => hu (h ▸ hi₀)
      have herase : (insert u U).erase i₀ = insert u (U.erase i₀) :=
        Finset.erase_insert_of_ne hne
      rw [herase, prod_insert (fun h => hu (mem_erase.mp h).2)]
      ring
  have hline_Fsub : linePolyR (FsubPoly Q S) (Pi.single j₀ 1) x0 =
      ∑ f : {j // j ∈ S} ↪ Fin n,
        Polynomial.C (∏ j : {j // j ∈ S}, Q (f j) j.1) *
        ∏ i ∈ (univ.image f)ᶜ,
          (Polynomial.C (Q i j₀) * Polynomial.X +
            Polynomial.C (∑ j ∈ (insert j₀ S)ᶜ, Q i j * x0 j)) := by
    unfold linePolyR FsubPoly
    rw [MvPolynomial.eval₂_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [MvPolynomial.eval₂_sum]
    have hj₀c : j₀ ∈ Sᶜ := mem_compl.mpr hj₀
    rw [← Finset.add_sum_erase Sᶜ _ hj₀c]
    have hcompl : Sᶜ.erase j₀ = (insert j₀ S)ᶜ := by ext j; simp
    rw [hcompl]
    congr 1
    · simp [x0]
    · rw [map_sum]
      refine sum_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := by intro h; subst h; simp at hj
      simp [Pi.single_eq_of_ne hne]
  rw [hline_Fsub, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, hprod_coeff1]
  simp_rw [mul_sum]
  -- Biject `Σ f : {j // j ∈ S} ↪ Fin n, {i₀ // i₀ ∈ (univ.image f)ᶜ}` with `{j // j ∈ insert j₀ S} ↪ Fin n`!
  unfold Fsub
  have hsum_sigma :
      ∑ f : {j // j ∈ S} ↪ Fin n, ∑ i₀ ∈ (univ.image f)ᶜ,
        (∏ j : {j // j ∈ S}, Q (f j) j.1) *
          (Q i₀ j₀ * ∏ i ∈ ((univ.image f)ᶜ).erase i₀, ∑ j ∈ (insert j₀ S)ᶜ, Q i j * x0 j) =
      ∑ z : (Σ f : {j // j ∈ S} ↪ Fin n, {i₀ // i₀ ∈ (univ.image f)ᶜ}),
        (∏ j : {j // j ∈ S}, Q (z.1 j) j.1) *
          (Q z.2.1 j₀ * ∏ i ∈ ((univ.image z.1)ᶜ).erase z.2.1, ∑ j ∈ (insert j₀ S)ᶜ, Q i j * x0 j) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun f _ => (Finset.sum_coe_sort ((univ.image f)ᶜ) _).symm
  rw [hsum_sigma]
  refine Finset.sum_bij (fun z _ => extendEmb j₀ z.1 z.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro z₁ _ z₂ _ h
    rcases z₁ with ⟨f₁, ⟨i₁, hi₁⟩⟩
    rcases z₂ with ⟨f₂, ⟨i₂, hi₂⟩⟩
    have hf : f₁ = f₂ := by
      refine DFunLike.ext _ _ fun j => ?_
      have h1 := DFunLike.congr_fun h ⟨j.1, mem_insert_of_mem j.2⟩
      rwa [extendEmb_of_mem hj₀, extendEmb_of_mem hj₀] at h1
    subst hf
    congr 1
    apply Subtype.ext
    have h2 := DFunLike.congr_fun h ⟨j₀, mem_insert_self j₀ S⟩
    rwa [extendEmb_self, extendEmb_self] at h2
  · intro g _
    let f : {j // j ∈ S} ↪ Fin n :=
      ⟨fun j => g ⟨j.1, mem_insert_of_mem j.2⟩,
       fun a b hab => Subtype.ext (congrArg (Subtype.val : {j // j ∈ insert j₀ S} → Fin n) (g.injective hab))⟩
    let i₀ : Fin n := g ⟨j₀, mem_insert_self j₀ S⟩
    have hi₀ : i₀ ∈ (univ.image f)ᶜ := by
      rw [mem_compl, mem_image]
      rintro ⟨j, _, hj⟩
      have heq : j.1 = j₀ := congrArg (Subtype.val : {j // j ∈ insert j₀ S} → Fin n) (g.injective hj)
      exact hj₀ (heq ▸ j.2)
    refine ⟨⟨f, ⟨i₀, hi₀⟩⟩, mem_univ _, DFunLike.ext _ _ fun j => ?_⟩
    by_cases hjj : j.1 = j₀
    · have hj_eq : j = ⟨j₀, mem_insert_self j₀ S⟩ := Subtype.ext hjj
      rw [hj_eq, extendEmb_self]
    · have hj_mem : j.1 ∈ S := (mem_insert.mp j.2).resolve_left hjj
      have hj_eq : j = ⟨j.1, mem_insert_of_mem hj_mem⟩ := Subtype.ext rfl
      rw [hj_eq, extendEmb_of_mem hj₀ f ⟨i₀, hi₀⟩ ⟨j.1, hj_mem⟩]
      rfl
  · intro z _
    rcases z with ⟨f, ⟨i₀, hi₀⟩⟩
    let e : Option {j // j ∈ S} ≃ {j // j ∈ insert j₀ S} :=
      { toFun := fun o => match o with
          | none => ⟨j₀, mem_insert_self j₀ S⟩
          | some j => ⟨j.1, mem_insert_of_mem j.2⟩
        invFun := fun j => if h : j.1 = j₀ then none else some ⟨j.1, (mem_insert.mp j.2).resolve_left h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some j =>
            have hne : j.1 ≠ j₀ := fun h => hj₀ (h ▸ j.2)
            simp [dif_neg hne]
        right_inv := fun j => by
          by_cases h : j.1 = j₀
          · simp only [dif_pos h]; exact Subtype.ext h.symm
          · simp [dif_neg h] }
    have hprod_S : ∏ j : {j // j ∈ insert j₀ S}, Q (extendEmb j₀ f ⟨i₀, hi₀⟩ j) j.1 =
        Q i₀ j₀ * ∏ j : {j // j ∈ S}, Q (f j) j.1 := by
      rw [← Equiv.prod_comp e, Fintype.prod_option]
      congr 1
      · change Q (extendEmb j₀ f ⟨i₀, hi₀⟩ ⟨j₀, mem_insert_self j₀ S⟩) j₀ = Q i₀ j₀
        rw [extendEmb_self]
      · refine Finset.prod_congr rfl fun j _ => ?_
        change Q (extendEmb j₀ f ⟨i₀, hi₀⟩ ⟨j.1, mem_insert_of_mem j.2⟩) j.1 = Q (f j) j.1
        rw [extendEmb_of_mem hj₀]
    have hcompl_eq : (univ.image (extendEmb j₀ f ⟨i₀, hi₀⟩))ᶜ = ((univ.image f)ᶜ).erase i₀ := by
      ext i
      simp only [mem_compl, mem_erase, mem_image, mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun heq => h ⟨⟨j₀, mem_insert_self j₀ S⟩, by rw [extendEmb_self, heq]⟩, ?_⟩
        rintro ⟨j, hj⟩
        exact h ⟨⟨j.1, mem_insert_of_mem j.2⟩, by rw [extendEmb_of_mem hj₀, hj]⟩
      · rintro ⟨hne, hnotf⟩ ⟨j, hj⟩
        by_cases hjj : j.1 = j₀
        · have hj_eq : j = ⟨j₀, mem_insert_self j₀ S⟩ := Subtype.ext hjj
          rw [hj_eq, extendEmb_self] at hj
          exact hne hj.symm
        · have hj_mem : j.1 ∈ S := (mem_insert.mp j.2).resolve_left hjj
          have hj_eq : j = ⟨j.1, mem_insert_of_mem hj_mem⟩ := Subtype.ext rfl
          rw [hj_eq, extendEmb_of_mem hj₀ f ⟨i₀, hi₀⟩ ⟨j.1, hj_mem⟩] at hj
          exact hnotf ⟨⟨j.1, hj_mem⟩, hj⟩
    rw [hprod_S, hcompl_eq, ← mul_assoc, mul_comm (∏ j : {j // j ∈ S}, Q (f j) j.1) (Q i₀ j₀)]

/-- `FsubPoly Q univ = C (Matrix.permanent Q)`. -/
lemma FsubPoly_univ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    FsubPoly Q univ = MvPolynomial.C (Matrix.permanent Q) := by
  unfold FsubPoly
  have hterms : ∀ f : {j // j ∈ (univ : Finset (Fin n))} ↪ Fin n,
      (univ.image f)ᶜ = ∅ := by
    intro f
    have hcard : (univ.image f).card = n := by
      rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_coe, card_univ, Fintype.card_fin]
    have heq : univ.image f = univ := Finset.eq_univ_of_card _ (by simpa using hcard)
    rw [heq, compl_univ]
  simp_rw [hterms, prod_empty, mul_one]
  rw [← map_sum]
  congr 1
  unfold Matrix.permanent
  let toPerm (f : {j // j ∈ (univ : Finset (Fin n))} ↪ Fin n) : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun j => f ⟨j, mem_univ j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h => congrArg Subtype.val (f.injective h), rfl⟩)
  refine Finset.sum_bij (fun f _ => toPerm f) (fun _ _ => mem_univ _)
    (fun f₁ _ f₂ _ h => DFunLike.ext _ _ fun j => by simpa [toPerm] using Equiv.congr_fun h j.1)
    (fun σ _ => ⟨⟨fun j => σ j.1, fun a b h => Subtype.ext (σ.injective h)⟩, mem_univ _,
      Equiv.ext fun j => rfl⟩)
    (fun f _ => by
      have h := Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun x : Fin n => mem_univ x)).symm
        (fun j : {j // j ∈ (univ : Finset (Fin n))} => Q (f j) j.1)
      rw [← h]
      rfl)

/-- `(FsubPoly Q S).coeff (indFinsupp Sᶜ) = Matrix.permanent Q` for any `S : Finset (Fin n)`. -/
lemma FsubPoly_coeff_ind {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    (FsubPoly Q S).coeff (indFinsupp Sᶜ) = Matrix.permanent Q := by
  classical
  -- Induct on `m = Sᶜ.card`!
  generalize hm : Sᶜ.card = m
  induction m generalizing S with
  | zero =>
    have hSc : Sᶜ = ∅ := Finset.card_eq_zero.mp hm
    have hSu : S = univ := by ext j; have := Finset.notMem_empty j; rw [← hSc] at this; simpa using this
    subst hSu
    rw [FsubPoly_univ, hSc, indFinsupp, Finset.sum_empty, MvPolynomial.coeff_C, if_pos rfl]
  | succ m ih =>
    have hne : Sᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    have hj₀_not : j₀ ∉ S := mem_compl.mp hj₀
    let S' : Finset (Fin n) := insert j₀ S
    have hS'c : S'ᶜ = Sᶜ.erase j₀ := by ext j; simp [S']
    have hcard' : S'ᶜ.card = m := by
      rw [hS'c, Finset.card_erase_of_mem hj₀, hm]; omega
    have hrec := ih S' hcard'
    rw [← extractVar_FsubPoly Q hj₀_not, extractVar_coeff] at hrec
    have hj₀_not' : j₀ ∉ S'ᶜ := by simp [hS'c]
    have h0 : indFinsupp S'ᶜ j₀ = 0 := by rw [indFinsupp_apply, if_neg hj₀_not']
    rw [if_pos h0, ← indFinsupp_insert hj₀_not', hS'c, Finset.insert_erase hj₀] at hrec
    exact hrec

/-- Every `FsubPoly Q S` for doubly stochastic `Q` is either `0` or `HStableOn Sᶜ`. -/
lemma FsubPoly_hstable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsDoublyStochastic Q)
    (S : Finset (Fin n)) :
    FsubPoly Q S = 0 ∨ HStableOn Sᶜ (FsubPoly Q S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    right
    intro z hz
    have h0 : FsubPoly Q ∅ = ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j := by
      unfold FsubPoly
      rw [Finset.sum_eq_single (Function.Embedding.ofIsEmpty : {j // j ∈ (∅ : Finset (Fin n))} ↪ Fin n)]
      · simp
      · intro f _ hf; exact absurd (DFunLike.ext _ _ fun j => absurd j.2 (Finset.notMem_empty j.1)) hf
      · intro h; exact absurd (mem_univ _) h
    rw [h0]
    unfold mvEvalC
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [MvPolynomial.eval₂_sum]
    intro hzero
    have hre := congrArg Complex.re hzero
    have halg : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ => rfl
    simp only [Complex.zero_re, Complex.re_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    -- Since `∑ j, Q i j = 1` and `∀ j, 0 ≤ Q i j`, some `Q i j > 0`!
    have hex : ∃ j : Fin n, 0 < Q i j := by
      by_contra hall; push Not at hall
      have h0sum : ∑ j : Fin n, Q i j = 0 := sum_eq_zero fun j _ => le_antisymm (hall j) (hQ.1 i j)
      linarith [hQ.2.1 i]
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos : 0 < Q i j₀ * (z j₀).re := mul_pos hj₀ (hz j₀ (by simp))
    have hle : Q i j₀ * (z j₀).re ≤ ∑ j : Fin n, Q i j * (z j).re :=
      single_le_sum (f := fun j => Q i j * (z j).re)
        (fun j _ => mul_nonneg (hQ.1 i j) (hz j (by simp)).le) (mem_univ j₀)
    linarith
  | insert j₀ S hj₀ ih =>
    rw [← extractVar_FsubPoly Q hj₀]
    rcases ih with h0 | hstab
    · left; rw [h0]; simp [extractVar]
    · have hj₀c : j₀ ∈ Sᶜ := mem_compl.mpr hj₀
      have hS'c : (insert j₀ S)ᶜ = Sᶜ.erase j₀ := by ext j; simp
      have hcard_pos : 0 < Sᶜ.card := Finset.card_pos.mpr ⟨j₀, hj₀c⟩
      have hhom : (FsubPoly Q S).IsHomogeneous ((Sᶜ.card - 1) + 1) := by
        have := FsubPoly_hom Q S
        rwa [Nat.sub_add_cancel hcard_pos]
      have hres := hstable_extractVar j₀ hj₀c hhom (FsubPoly_supp Q S) (FsubPoly_coeff_nonneg hQ.1 S) hstab
      rwa [← hS'c] at hres

/-- Main analytic inequality combining Stages 1, 2, and 3:
for any doubly stochastic `Q` and subset `S` with `Sᶜ.card > 0`,
`vdw Sᶜ.card * ∏ j ∈ S, ∏ i, (1 - Q i j)^(1 - Q i j) ≤ Matrix.permanent Q`. -/
theorem permanent_ge_vdw_mul_W {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsDoublyStochastic Q)
    (S : Finset (Fin n)) (hm : 0 < Sᶜ.card) :
    (∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) * vdw Sᶜ.card ≤ Matrix.permanent Q := by
  let W : ℝ := ∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)
  have hQ_le1 : ∀ i j, Q i j ≤ 1 := fun i j => by
    rw [← hQ.2.1 i]
    exact single_le_sum (fun j' _ => hQ.1 i j') (mem_univ j)
  have hW_nn : 0 ≤ W :=
    prod_nonneg fun j _ => prod_nonneg fun i _ => rpow_nonneg (by linarith [hQ_le1 i j]) _
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · change W * vdw Sᶜ.card ≤ Matrix.permanent Q
    rw [← hW0, zero_mul]
    unfold Matrix.permanent
    exact sum_nonneg fun σ _ => prod_nonneg fun i _ => hQ.1 (σ i) i
  have hbound : ∀ x : Fin n → ℝ, (∀ j ∈ Sᶜ, 0 < x j) →
      W * (∏ j ∈ Sᶜ, x j) ≤ mvEvalR (FsubPoly Q S) x := by
    intro x hx
    rw [FsubPoly_evalR]
    exact replication_cap_bound Q hQ S hm x hx
  have hne : FsubPoly Q S ≠ 0 := by
    intro h0
    have h1 := hbound (fun _ => 1) (fun _ _ => zero_lt_one)
    rw [h0] at h1
    have hev0 : mvEvalR (0 : MvPolynomial (Fin n) ℝ) (fun _ => 1) = 0 := by simp [mvEvalR]
    rw [hev0, prod_const_one, mul_one] at h1
    linarith
  have hstab : HStableOn Sᶜ (FsubPoly Q S) := (FsubPoly_hstable Q hQ S).resolve_left hne
  have hcap := gurvits_cap_theorem Sᶜ rfl (FsubPoly Q S) (FsubPoly_hom Q S)
    (FsubPoly_supp Q S) (FsubPoly_coeff_nonneg hQ.1 S) hstab W hW_nn hbound
  rwa [FsubPoly_coeff_ind] at hcap

/- ## Part 4: Unit Second-Difference Convexity and Assembly of `H1` -/

/-- Second-difference ratio `R(m) = m^m * (m - 2)^(m - 2) / (m - 1)^(2*(m - 1))` for `m ≥ 2`. -/
noncomputable def ratioR (m : ℕ) : ℝ :=
  ((m : ℝ) ^ m * ((m - 2 : ℕ) : ℝ) ^ (m - 2)) / (((m - 1 : ℕ) : ℝ) ^ (m - 1) * ((m - 1 : ℕ) : ℝ) ^ (m - 1))

lemma ratioR_ge_one {m : ℕ} (hm : 2 ≤ m) : 1 ≤ ratioR m := by
  unfold ratioR
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hden_pos : 0 < ((m - 1 : ℕ) : ℝ) ^ (m - 1) * ((m - 1 : ℕ) : ℝ) ^ (m - 1) := by positivity
  rw [one_le_div hden_pos]
  by_cases hm2 : m = 2
  · subst hm2; norm_num
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 2)
  -- `0 ≤ m * log(m / (m - 1)) + (m - 2) * log((m - 2) / (m - 1))` via `1 - 1/u ≤ log u`!
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm_pos hm1_pos)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hm2_pos hm1_pos)
  have h1' := mul_le_mul_of_nonneg_left h1 hm_pos.le
  have h2' := mul_le_mul_of_nonneg_left h2 hm2_pos.le
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
  have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ m)
  have hl1 : (m : ℝ) * (1 - ((m : ℝ) / ((m - 1 : ℕ) : ℝ))⁻¹) = 1 := by
    rw [hm1_cast]; field_simp [hm_pos.ne', (by linarith : (m : ℝ) - 1 ≠ 0)]; ring
  have hl2 : ((m - 2 : ℕ) : ℝ) * (1 - (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ))⁻¹) = -1 := by
    rw [hm1_cast, hm2_cast]
    field_simp [(by linarith : (m : ℝ) - 2 ≠ 0), (by linarith : (m : ℝ) - 1 ≠ 0)]; ring
  have hsum : 0 ≤ (m : ℝ) * Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) +
      ((m - 2 : ℕ) : ℝ) * Real.log (((m - 2 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by linarith
  have hexp := Real.exp_le_exp.mpr hsum
  rw [Real.exp_zero, Real.exp_add, Real.log_div hm_pos.ne' hm1_pos.ne',
    Real.log_div hm2_pos.ne' hm1_pos.ne'] at hexp
  have hlog_eq : Real.exp ((m : ℝ) * (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ))) *
      Real.exp (((m - 2 : ℕ) : ℝ) * (Real.log ((m - 2 : ℕ) : ℝ) - Real.log ((m - 1 : ℕ) : ℝ))) =
      ((m : ℝ) ^ m * ((m - 2 : ℕ) : ℝ) ^ (m - 2)) /
        (((m - 1 : ℕ) : ℝ) ^ (m - 1) * ((m - 1 : ℕ) : ℝ) ^ (m - 1)) := by
    rw [← Real.exp_add]
    have hlin : (m : ℝ) * (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) +
        ((m - 2 : ℕ) : ℝ) * (Real.log ((m - 2 : ℕ) : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        (m : ℝ) * Real.log (m : ℝ) + ((m - 2 : ℕ) : ℝ) * Real.log ((m - 2 : ℕ) : ℝ) -
        (((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ) +
          ((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ)) := by
      rw [hm1_cast, hm2_cast]; ring
    rw [hlin, Real.exp_sub, Real.exp_add, Real.exp_add]
    simp only [Real.exp_nat_mul, Real.exp_log hm_pos, Real.exp_log hm2_pos, Real.exp_log hm1_pos]
  rw [hlog_eq, one_le_div hden_pos] at hexp
  exact hexp

lemma ratioR_anti_step {m : ℕ} (hm : 2 ≤ m) : ratioR (m + 1) ≤ ratioR m := by
  by_cases hm2 : m = 2
  · subst hm2; unfold ratioR; norm_num
  have hm3 : 3 ≤ m := by omega
  -- `φ(t) = (t + 1) log (t + 1) - 2 t log t + (t - 1) log (t - 1)` is antitone on `(1, ∞)`.
  let φ (t : ℝ) : ℝ := (t + 1) * Real.log (t + 1) - 2 * (t * Real.log t) + (t - 1) * Real.log (t - 1)
  have hanti : AntitoneOn φ (Set.Ioi 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
    · refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
      · exact (continuous_xlogx.comp (continuous_id.add continuous_const)).continuousOn
      · exact (continuous_const.mul continuous_xlogx).continuousOn
      · exact (continuous_xlogx.comp (continuous_id.sub continuous_const)).continuousOn
    · intro t ht
      rw [interior_Ioi, Set.mem_Ioi] at ht
      have ht0 : t ≠ 0 := by linarith
      have ht1 : t + 1 ≠ 0 := by linarith
      have htm1 : t - 1 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log (x + 1)) (Real.log (t + 1) + 1) t := by
        have hlin : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const 1
        have hmul := hlin.mul (hlin.log ht1)
        have : 1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1)) = Real.log (t + 1) + 1 := by
          rw [one_mul, one_div, mul_inv_cancel₀ ht1]
        rwa [this] at hmul
      have hd2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
        have hlin : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
        have hmul := hlin.mul (hlin.log ht0)
        have : 1 * Real.log t + t * (1 / t) = Real.log t + 1 := by
          rw [one_mul, one_div, mul_inv_cancel₀ ht0]
        rwa [this] at hmul
      have hd3 : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (x - 1)) (Real.log (t - 1) + 1) t := by
        have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
        have hmul := hlin.mul (hlin.log htm1)
        have : 1 * Real.log (t - 1) + (t - 1) * (1 / (t - 1)) = Real.log (t - 1) + 1 := by
          rw [one_mul, one_div, mul_inv_cancel₀ htm1]
        rwa [this] at hmul
      exact ((hd1.sub (hd2.const_mul 2)).add hd3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi, Set.mem_Ioi] at ht
      have ht_pos : 0 < t := by linarith
      have ht1_pos : 0 < t + 1 := by linarith
      have htm1_pos : 0 < t - 1 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log (x + 1)) (Real.log (t + 1) + 1) t := by
        have hlin : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const 1
        have hmul := hlin.mul (hlin.log ht1_pos.ne')
        have : 1 * Real.log (t + 1) + (t + 1) * (1 / (t + 1)) = Real.log (t + 1) + 1 := by
          rw [one_mul, one_div, mul_inv_cancel₀ ht1_pos.ne']
        rwa [this] at hmul
      have hd2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
        have hlin : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
        have hmul := hlin.mul (hlin.log ht_pos.ne')
        have : 1 * Real.log t + t * (1 / t) = Real.log t + 1 := by
          rw [one_mul, one_div, mul_inv_cancel₀ ht_pos.ne']
        rwa [this] at hmul
      have hd3 : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (x - 1)) (Real.log (t - 1) + 1) t := by
        have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
        have hmul := hlin.mul (hlin.log htm1_pos.ne')
        have : 1 * Real.log (t - 1) + (t - 1) * (1 / (t - 1)) = Real.log (t - 1) + 1 := by
          rw [one_mul, one_div, mul_inv_cancel₀ htm1_pos.ne']
        rwa [this] at hmul
      have hderiv := ((hd1.sub (hd2.const_mul 2)).add hd3).deriv
      have hfun : φ = ((fun x : ℝ => (x + 1) * Real.log (x + 1)) - fun y => 2 * (y * Real.log y)) +
          fun x => (x - 1) * Real.log (x - 1) := rfl
      rw [hfun, hderiv]
      have hlog_eq : Real.log (t + 1) + 1 - 2 * (Real.log t + 1) + (Real.log (t - 1) + 1) =
          Real.log (((t + 1) * (t - 1)) / (t * t)) := by
        rw [Real.log_div (mul_pos ht1_pos htm1_pos).ne' (mul_pos ht_pos ht_pos).ne',
          Real.log_mul ht1_pos.ne' htm1_pos.ne', Real.log_mul ht_pos.ne' ht_pos.ne']
        ring
      rw [hlog_eq]
      refine Real.log_nonpos (div_pos (mul_pos ht1_pos htm1_pos) (mul_pos ht_pos ht_pos)).le ?_
      rw [div_le_one (mul_pos ht_pos ht_pos)]
      nlinarith
  have hexp_eq : ∀ r : ℕ, 3 ≤ r → Real.exp (φ ((r - 1 : ℕ) : ℝ)) = ratioR r := by
    intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
    have hr2_pos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 2)
    have h1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
      have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ r)
      norm_num at this; linarith
    have h2 : ((r - 1 : ℕ) : ℝ) - 1 = ((r - 2 : ℕ) : ℝ) := by
      have h1' := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ r)
      have h2' := Nat.cast_sub (R := ℝ) (by omega : 2 ≤ r)
      norm_num at h1' h2'; linarith
    dsimp only [φ]
    rw [h1, h2]
    have hlin : (r : ℝ) * Real.log (r : ℝ) - 2 * (((r - 1 : ℕ) : ℝ) * Real.log ((r - 1 : ℕ) : ℝ)) +
        ((r - 2 : ℕ) : ℝ) * Real.log ((r - 2 : ℕ) : ℝ) =
        ((r : ℝ) * Real.log (r : ℝ) + ((r - 2 : ℕ) : ℝ) * Real.log ((r - 2 : ℕ) : ℝ)) -
        (((r - 1 : ℕ) : ℝ) * Real.log ((r - 1 : ℕ) : ℝ) +
          ((r - 1 : ℕ) : ℝ) * Real.log ((r - 1 : ℕ) : ℝ)) := by ring
    rw [hlin, Real.exp_sub, Real.exp_add, Real.exp_add]
    simp only [Real.exp_nat_mul, Real.exp_log hr_pos, Real.exp_log hr1_pos, Real.exp_log hr2_pos]
    rfl
  rw [← hexp_eq (m + 1) (by omega), ← hexp_eq m hm3]
  refine Real.exp_le_exp.mpr (hanti ?_ ?_ ?_)
  · show (1 : ℝ) < ((m - 1 : ℕ) : ℝ); exact_mod_cast (by omega : 1 < m - 1)
  · show (1 : ℝ) < ((m + 1 - 1 : ℕ) : ℝ); exact_mod_cast (by omega : 1 < m + 1 - 1)
  · exact_mod_cast (by omega : m - 1 ≤ m + 1 - 1)

lemma ratioR_le_of_le {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) : ratioR k ≤ ratioR m := by
  induction hmk with
  | refl => exact le_rfl
  | @step j hmj ih => exact (ratioR_anti_step (le_trans hm hmj)).trans ih

/-- Per-entry convexity bound (raised to power `k`):
for `2 ≤ k` and `0 ≤ a ≤ k`, `(c / k^(k-1))^a * (b / c^2)^(choose a 2) ≤ ((1 - a/k)^(1 - a/k))^k`. -/
lemma entry_entropy_bound {k a : ℕ} (hk : 2 ≤ k) (ha : a ≤ k) :
    let c : ℝ := ((k - 1 : ℕ) : ℝ) ^ (k - 1)
    let b : ℝ := (k : ℝ) ^ k * ((k - 2 : ℕ) : ℝ) ^ (k - 2)
    ((c / (k : ℝ) ^ (k - 1)) ^ a) * (b / (c * c)) ^ (Nat.choose a 2) ≤
      ((1 - (a : ℝ) / (k : ℝ)) ^ (1 - (a : ℝ) / (k : ℝ))) ^ k := by
  intro c b
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc_pos : 0 < c := by
    dsimp only [c]
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have hb_pos : 0 < b := by
    dsimp only [b]
    by_cases hk2 : k = 2
    · subst hk2; norm_num
    · have : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 2)
      positivity
  -- Define `f u = ((k - u : ℕ) / k) ^ (k - u)` and `g u = (c / k^(k-1))^u * (b / c^2)^(choose u 2)`.
  let f : ℕ → ℝ := fun u => (((k - u : ℕ) : ℝ) / (k : ℝ)) ^ (k - u)
  let g : ℕ → ℝ := fun u => (c / (k : ℝ) ^ (k - 1)) ^ u * (b / (c * c)) ^ (Nat.choose u 2)
  have hf_eq : ∀ u ≤ k, ((1 - (u : ℝ) / (k : ℝ)) ^ (1 - (u : ℝ) / (k : ℝ))) ^ k = f u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hlt
    · simp [f, div_self hk_pos.ne']
    · have h1u : 1 - (u : ℝ) / (k : ℝ) = ((k - u : ℕ) : ℝ) / (k : ℝ) := by
        have hsub : ((k - u : ℕ) : ℝ) = (k : ℝ) - (u : ℝ) := Nat.cast_sub hu
        rw [hsub]; field_simp [hk_pos.ne']
      have hpos : 0 < ((k - u : ℕ) : ℝ) / (k : ℝ) :=
        div_pos (by exact_mod_cast (by omega : 0 < k - u)) hk_pos
      rw [h1u, ← rpow_natCast, ← rpow_mul hpos.le, div_mul_cancel₀ _ hk_pos.ne', rpow_natCast]
  rw [hf_eq a ha]
  have hf_pos : ∀ u ≤ k, 0 < f u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hlt
    · simp [f]
    · dsimp only [f]
      have : (0 : ℝ) < ((k - u : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - u)
      positivity
  have hg_pos : ∀ u, 0 < g u := fun u => by
    dsimp only [g]
    exact mul_pos (pow_pos (div_pos hc_pos (pow_pos hk_pos _)) u)
      (pow_pos (div_pos hb_pos (mul_pos hc_pos hc_pos)) _)
  -- Step 1: First-ratio bound `g (u + 1) / g u ≤ f (u + 1) / f u` for all `u < k`!
  have hratio : ∀ u, u < k → g (u + 1) / g u ≤ f (u + 1) / f u := by
    intro u
    induction u with
    | zero =>
      intro _
      have hf0 : f 0 = 1 := by simp [f, div_self hk_pos.ne']
      have hg0 : g 0 = 1 := by simp [g]
      have hf1 : f 1 = c / (k : ℝ) ^ (k - 1) := by
        simp [f, c, div_pow]
      have hg1 : g 1 = c / (k : ℝ) ^ (k - 1) := by simp [g]
      rw [hf0, hg0, hf1, hg1]
    | succ u ih =>
      intro hu
      have hih := ih (by omega)
      have hchoose : Nat.choose (u + 2) 2 = Nat.choose (u + 1) 2 + (u + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hchoose1 : Nat.choose (u + 1) 2 = Nat.choose u 2 + u := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hg_step : g (u + 2) / g (u + 1) = (g (u + 1) / g u) * (b / (c * c)) := by
        dsimp only [g]
        rw [hchoose, hchoose1, pow_succ, pow_succ, pow_add, pow_add, pow_succ]
        have h1ne : (c / (k : ℝ) ^ (k - 1)) ^ u ≠ 0 := (pow_pos (div_pos hc_pos (pow_pos hk_pos _)) u).ne'
        have h2ne : c / (k : ℝ) ^ (k - 1) ≠ 0 := (div_pos hc_pos (pow_pos hk_pos _)).ne'
        have h3ne : (b / (c * c)) ^ Nat.choose u 2 ≠ 0 := (pow_pos (div_pos hb_pos (mul_pos hc_pos hc_pos)) _).ne'
        have h4ne : (b / (c * c)) ^ u ≠ 0 := (pow_pos (div_pos hb_pos (mul_pos hc_pos hc_pos)) u).ne'
        field_simp [h1ne, h2ne, h3ne, h4ne]
      have hf_step : (f (u + 1) / f u) * ratioR (k - u) = f (u + 2) / f (u + 1) := by
        set m := k - u with hm_def
        have hm2 : 2 ≤ m := by omega
        have hm1 : k - (u + 1) = m - 1 := by omega
        have hm2' : k - (u + 2) = m - 2 := by omega
        have hf0' : f u = ((m : ℝ) / (k : ℝ)) ^ m := rfl
        have hf1' : f (u + 1) = (((m - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (m - 1) := by
          dsimp only [f]; rw [hm1]
        have hf2' : f (u + 2) = (((m - 2 : ℕ) : ℝ) / (k : ℝ)) ^ (m - 2) := by
          dsimp only [f]; rw [hm2']
        rw [hf0', hf1', hf2']
        unfold ratioR
        simp only [div_pow]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hkpow : (k : ℝ) ^ m * (k : ℝ) ^ (m - 2) = (k : ℝ) ^ ((m - 1) * 2) := by
          rw [← pow_add]
          congr 1; omega
        have hne1 : (m : ℝ) ^ m ≠ 0 := (pow_pos hm_pos m).ne'
        have hne2 : ((m - 1 : ℕ) : ℝ) ^ (m - 1) ≠ 0 := (pow_pos hm1_pos _).ne'
        have hne3 : (k : ℝ) ^ m ≠ 0 := (pow_pos hk_pos m).ne'
        have hne4 : (k : ℝ) ^ (m - 1) ≠ 0 := (pow_pos hk_pos _).ne'
        have hne5 : (k : ℝ) ^ (m - 2) ≠ 0 := (pow_pos hk_pos _).ne'
        field_simp [hne1, hne2, hne3, hne4, hne5]
        linear_combination ((m - 2 : ℕ) : ℝ) ^ (m - 2) * hkpow
      have hR_le : b / (c * c) ≤ ratioR (k - u) := by
        have hRk : b / (c * c) = ratioR k := rfl
        rw [hRk]
        exact ratioR_le_of_le (by omega) (Nat.sub_le k u)
      rw [hg_step, ← hf_step]
      exact mul_le_mul hih hR_le (div_pos hb_pos (mul_pos hc_pos hc_pos)).le
        (div_pos (hf_pos (u + 1) (by omega)) (hf_pos u (by omega))).le
  -- Step 2: Induct `g u ≤ f u` for all `u ≤ k`!
  change g a ≤ f a
  revert ha
  induction a with
  | zero => intro _; simp [f, g, div_self hk_pos.ne']
  | succ u ih =>
    intro hu
    have hgu := ih (by omega)
    have hr := hratio u (by omega)
    have h1 := mul_le_mul hgu hr (div_pos (hg_pos (u + 1)) (hg_pos u)).le (hf_pos u (by omega)).le
    rw [mul_div_cancel₀ _ (hg_pos u).ne', mul_div_cancel₀ _ (hf_pos u (by omega)).ne'] at h1
    exact h1


/-- Column form for an arbitrary set `S` of fewer than `n` columns. -/
theorem partial_columns {n k r t : ℕ} (hk : 2 ≤ k) (A : Matrix (Fin n) (Fin n) ℕ)
    (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) (hr : r < n)
    (S : Finset (Fin n)) (hScard : S.card = r)
    (ht : t ≤ ∑ j ∈ S, ∑ i, (A i j).choose 2) :
    (k ^ n * (n - r).factorial * ((k - 1) ^ (k - 1)) ^ r) ^ k * ((k - 2) ^ (k - 2) * k ^ k) ^ t ≤
      (A.permanent * (n - r) ^ (n - r) * (k ^ (k - 1)) ^ r) ^ k * ((k - 1) ^ (2 * (k - 1))) ^ t := by
  set m : ℕ := n - r with hm_def
  set c : ℕ := (k - 1) ^ (k - 1) with hc_def
  set b : ℕ := (k - 2) ^ (k - 2) * k ^ k with hb_def
  have hcc : (k - 1) ^ (2 * (k - 1)) = c * c := by rw [hc_def, two_mul, pow_add]
  rw [hcc]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  suffices hreal :
      (((k ^ n * m.factorial * c ^ r : ℕ) : ℝ) ^ k * ((b : ℝ) ^ t)) ≤
      (((A.permanent * m ^ m * (k ^ (k - 1)) ^ r : ℕ) : ℝ) ^ k * (((c * c : ℕ) : ℝ) ^ t)) by
    exact_mod_cast hreal
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (A i j : ℝ) / (k : ℝ)
  have hQ_ds : IsDoublyStochastic Q := by
    refine ⟨fun i j => by simp only [Q, Matrix.of_apply]; positivity, fun i => ?_, fun j => ?_⟩
    · simp only [Q, Matrix.of_apply, ← sum_div]
      have : (∑ j : Fin n, (A i j : ℝ)) = (k : ℝ) := by exact_mod_cast hrow i
      rw [this, div_self hk_pos.ne']
    · simp only [Q, Matrix.of_apply, ← sum_div]
      have : (∑ i : Fin n, (A i j : ℝ)) = (k : ℝ) := by exact_mod_cast hcol j
      rw [this, div_self hk_pos.ne']
  have hSc_card : Sᶜ.card = m := by
    have h1 := Finset.card_add_card_compl S
    rw [Fintype.card_fin, hScard] at h1
    omega
  have hm_pos : 0 < Sᶜ.card := by omega
  have hmain := permanent_ge_vdw_mul_W Q hQ_ds S hm_pos
  have hperQ : Matrix.permanent Q = (A.permanent : ℝ) / (k : ℝ) ^ n := by
    unfold Matrix.permanent
    simp only [Q, Matrix.of_apply, Finset.prod_div_distrib, Finset.prod_const, card_univ,
      Fintype.card_fin, ← sum_div]
    push_cast
    rfl
  rw [hperQ, hSc_card] at hmain
  have hW_nn : 0 ≤ ∏ j ∈ S, ∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j) := by
    refine prod_nonneg fun j _ => prod_nonneg fun i _ => rpow_nonneg ?_ _
    have hle1 : Q i j ≤ 1 := by
      rw [← hQ_ds.2.1 i]
      exact single_le_sum (fun j' _ => hQ_ds.1 i j') (mem_univ j)
    linarith
  have hpow := pow_le_pow_left₀ (mul_nonneg hW_nn (vdw_nonneg m)) hmain k
  rw [mul_pow, ← Finset.prod_pow] at hpow
  have hcR : (c : ℝ) = ((k - 1 : ℕ) : ℝ) ^ (k - 1) := by simp [c]
  have hbR : (b : ℝ) = (k : ℝ) ^ k * ((k - 2 : ℕ) : ℝ) ^ (k - 2) := by simp [b, mul_comm]
  have hcol_bound : ∀ j ∈ S,
      ((c : ℝ) / (k : ℝ) ^ (k - 1)) ^ k * ((b : ℝ) / ((c : ℝ) * (c : ℝ))) ^ (∑ i : Fin n, Nat.choose (A i j) 2) ≤
      (∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) ^ k := by
    intro j _
    rw [← Finset.prod_pow]
    have hprod_le : ∏ i : Fin n,
        (((c : ℝ) / (k : ℝ) ^ (k - 1)) ^ (A i j) *
          ((b : ℝ) / ((c : ℝ) * (c : ℝ))) ^ (Nat.choose (A i j) 2)) ≤
        ∏ i : Fin n, ((1 - Q i j) ^ (1 - Q i j)) ^ k := by
      refine prod_le_prod (fun i _ => by positivity) fun i _ => ?_
      have hAi_le : A i j ≤ k := by
        rw [← hcol j]
        exact single_le_sum (f := fun i' => A i' j) (fun i' _ => Nat.zero_le _) (mem_univ i)
      have hent := entry_entropy_bound hk hAi_le
      dsimp only at hent
      simpa only [Q, Matrix.of_apply, hcR, hbR] using hent
    refine le_trans ?_ hprod_le
    apply le_of_eq
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hcol j]
  have hS_bound :
      ((c : ℝ) / (k : ℝ) ^ (k - 1)) ^ (k * r) *
        ((b : ℝ) / ((c : ℝ) * (c : ℝ))) ^ (∑ j ∈ S, ∑ i : Fin n, Nat.choose (A i j) 2) ≤
      ∏ j ∈ S, (∏ i : Fin n, (1 - Q i j) ^ (1 - Q i j)) ^ k := by
    have hprod_S := prod_le_prod (s := S)
      (fun j _ => by positivity) hcol_bound
    refine le_trans ?_ hprod_S
    apply le_of_eq
    rw [Finset.prod_mul_distrib, Finset.prod_const, hScard, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
  have hratio_ge1 : 1 ≤ (b : ℝ) / ((c : ℝ) * (c : ℝ)) := by
    simpa only [hcR, hbR, ratioR] using ratioR_ge_one hk
  have ht_le : ((b : ℝ) / ((c : ℝ) * (c : ℝ))) ^ t ≤
      ((b : ℝ) / ((c : ℝ) * (c : ℝ))) ^ (∑ j ∈ S, ∑ i : Fin n, Nat.choose (A i j) 2) :=
    pow_le_pow_right₀ hratio_ge1 ht
  have hcombined :
      (((c : ℝ) / (k : ℝ) ^ (k - 1)) ^ (k * r) * ((b : ℝ) / ((c : ℝ) * (c : ℝ))) ^ t) *
        vdw m ^ k ≤
      ((A.permanent : ℝ) / (k : ℝ) ^ n) ^ k := by
    have h1 := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ ((c : ℝ) / (k : ℝ) ^ (k - 1)) ^ (k * r))
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hS_bound) (pow_nonneg (vdw_nonneg m) k)
    exact h2.trans hpow
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    rw [hcR]
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (m : ℝ) ^ m := ⟨_, rfl⟩
  have hg_pos : 0 < g := by rw [hg]; positivity
  have hvdw_eq : vdw m = (m.factorial : ℝ) / g := by
    rw [hg]; unfold vdw; rfl
  rw [hvdw_eq] at hcombined
  have hden1 : (0 : ℝ) < ((k : ℝ) ^ n) ^ k := by positivity
  have hden2 : (0 : ℝ) < (g * ((k : ℝ) ^ (k - 1)) ^ r) ^ k := by positivity
  have hden3 : (0 : ℝ) < ((c : ℝ) * (c : ℝ)) ^ t := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcombined hden1.le) hden2.le) hden3.le
  refine (le_of_eq ?_).trans (hmul.trans (le_of_eq ?_))
  · push_cast
    simp only [div_pow, mul_pow]
    have hkr : (((k : ℝ) ^ (k - 1)) ^ r) ^ k = ((k : ℝ) ^ (k - 1)) ^ (k * r) := by
      rw [← pow_mul, mul_comm]
    have hcr : ((c : ℝ) ^ r) ^ k = (c : ℝ) ^ (k * r) := by
      rw [← pow_mul, mul_comm]
    have hne1 : ((k : ℝ) ^ (k - 1)) ^ (k * r) ≠ 0 := by positivity
    have hne2 : g ^ k ≠ 0 := by positivity
    have hne3 : ((c : ℝ) * (c : ℝ)) ^ t ≠ 0 := by positivity
    rw [hkr, hcr]
    field_simp [hne1, hne2, hne3]
  · push_cast
    rw [← hg]
    simp only [div_pow, mul_pow]
    have hne : ((k : ℝ) ^ n) ^ k ≠ 0 := by positivity
    field_simp [hne]

end P_minc_partial_capacity

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R1_H2_R2.H1 := by
  intro n d hd _ A hA r t hr S hS ht
  have h := P_minc_partial_capacity.partial_columns (n := n) (k := d) (r := r) (t := t)
    (by omega) A.transpose (fun i => hA.2 i) (fun j => hA.1 j) hr S hS ht
  rwa [Matrix.permanent_transpose] at h
