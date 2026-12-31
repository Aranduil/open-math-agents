import OMAStatements.S_mo_249259

-- Reduction mo-249259.R1 of The Burnside group B(2,5) and amenability
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_249259_R1

open OMA.S_mo_249259
open scoped Pointwise
open Classical
open Filter Topology

private lemma fifth (x : B25) : x ^ 5 = 1 := by
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by exact ⟨v, rfl⟩)

private lemma inv_four (x : B25) : x⁻¹ = x ^ 4 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', fifth]

private lemma positive_words (T : Finset B25)
    (hT : ∀ i : Fin 2, PresentedGroup.of i ∈ T) (x : B25) :
    ∃ n : ℕ, x ∈ T ^ n := by
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ x
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of i => exact ⟨1, by rw [pow_one]; exact hT i⟩
  | inv_of x ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n * 4, ?_⟩
    rw [map_inv, inv_four, pow_mul]
    exact Finset.pow_mem_pow hn
  | mul x y hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m, ?_⟩
    rw [map_mul, pow_add]
    exact Finset.mem_mul.mpr ⟨_,hn,_,hm,rfl⟩

private lemma bounded_words (T : Finset B25) (h1 : 1 ∈ T)
    (hT : ∀ i : Fin 2, PresentedGroup.of i ∈ T) (S : Finset B25) :
    ∃ d : ℕ, S ⊆ T ^ d := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert s S _ ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := positive_words T hT s
    exact ⟨max n m, Finset.insert_subset
      (Finset.pow_subset_pow_right h1 (le_max_left n m) hn)
      (hm.trans (Finset.pow_subset_pow_right h1 (le_max_right n m)))⟩

-- Every displacement in the test set fits in a single increase of radius by d.
private lemma boundary (T : Finset B25) (h1 : 1 ∈ T)
    (d n : ℕ) (s : B25) (hs : s ∈ T ^ d) :
    (((T ^ n).image (s * ·)) \ T ^ n).card ≤ (T ^ (d + n)).card - (T ^ n).card := by
  rw [← Finset.card_sdiff_of_subset (Finset.pow_subset_pow_right h1 (Nat.le_add_left n d))]
  apply Finset.card_le_card
  apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [pow_add]
  exact Finset.mem_mul.mpr ⟨s,hs,y,hy,rfl⟩

private lemma slow_step {f : ℕ → ℝ} (h0 : 1 ≤ f 0) {q : ℝ} (hq : 1 < q)
    (h : ∃ n, f n < q ^ n) : ∃ n, f (n+1) ≤ q * f n := by
  by_contra! hbad
  obtain ⟨n, hn⟩ := h
  apply (not_le.mpr hn)
  clear hn
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hbad n).le

private lemma folner_by_growth (T : Finset B25) (h1 : 1 ∈ T)
    (hT : ∀ i : Fin 2, PresentedGroup.of i ∈ T)
    (hg : ∀ (d : ℕ) (q : ℝ), 1 < q → ∃ n : ℕ, ((T ^ (d*n)).card : ℝ) < q ^ n) :
    Folner B25 := by
  intro S ε he
  obtain ⟨d, hd⟩ := bounded_words T h1 hT S
  have hq : 1 < 1 + ε := by linarith
  obtain ⟨n, hn⟩ := slow_step (f := fun k => ((T ^ (d*k)).card : ℝ))
    (by simp) hq (hg d _ hq)
  rw [Nat.mul_succ, Nat.add_comm] at hn
  refine ⟨T ^ (d*n), ⟨1, Finset.one_mem_pow h1⟩, ?_⟩
  intro s hs
  have h := boundary T h1 d (d*n) s (hd hs)
  have hext : (T ^ (d*n)).card ≤ (T ^ (d + d*n)).card :=
    Finset.card_le_card (Finset.pow_subset_pow_right h1 (Nat.le_add_left _ _))
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sub hext]
  linarith

private lemma invert_exists : ∃ τ : B25 →* B25, (∀ i : Fin 2,
    τ (PresentedGroup.of i) = (PresentedGroup.of i)⁻¹) := by
  let u : Fin 2 → B25 := fun i => (PresentedGroup.of i)⁻¹
  have h : ∀ w ∈ {w : FreeGroup (Fin 2) | ∃ v : FreeGroup (Fin 2), w = v ^ 5},
      FreeGroup.lift u w = 1 := by
    rintro _ ⟨v, rfl⟩
    rw [map_pow, fifth]
  let τ : B25 →* B25 := PresentedGroup.toGroup h
  have hs (i : Fin 2) : τ (PresentedGroup.of i) = (PresentedGroup.of i)⁻¹ := by
    exact PresentedGroup.toGroup.of h
  exact ⟨τ, hs⟩

private lemma cube_of_square (x : B25) : (x^2)^3 = x := by
  rw [← pow_mul, show 2*3 = 5+1 by rfl, pow_succ, fifth, one_mul]

-- A fixed coset a Fix(τ) and a right translate P b of P = {g | τ g = g⁻¹}
-- meet in at most one point. Their centers determine (x (τ b)⁻¹)².
-- Since the exponent divides five, cubing recovers the square root.
private lemma recover (τ : B25 →* B25) (a b x : B25)
    (ha : τ (a⁻¹ * x) = a⁻¹ * x)
    (hb : τ (x * b⁻¹) = (x * b⁻¹)⁻¹) :
    (a * (τ a)⁻¹ * (b * (τ b)⁻¹)) ^ 3 * τ b = x := by
  rw [map_mul, map_inv] at ha hb
  have hx : a * (τ a)⁻¹ = x * (τ x)⁻¹ := by
    calc
      _ = a * ((τ a)⁻¹ * τ x) * (τ x)⁻¹ := by group
      _ = _ := by rw [ha]; group
  have hy : (τ x)⁻¹ * b = (τ b)⁻¹ * x := by
    calc
      _ = (τ x)⁻¹ * ((x * b⁻¹)⁻¹) * x := by group
      _ = _ := by rw [← hb]; group
  have he : a * (τ a)⁻¹ * (b * (τ b)⁻¹) = (x * (τ b)⁻¹)^2 := by
    rw [hx, ← mul_assoc, mul_assoc x, hy, sq]
    group
  rw [he, cube_of_square, inv_mul_cancel_right]

-- At least a fifth of the ball is covered twice. The two covers can miss
-- different points, and the centers need not lie in the ball.
private lemma cover_bound (τ : B25 →* B25) (F A B : Finset B25)
    (hA : 3 * F.card ≤ 5 * (F.filter fun x => ∃ a ∈ A, τ (a⁻¹ * x) = a⁻¹ * x).card)
    (hB : 3 * F.card ≤ 5 * (F.filter fun x => ∃ b ∈ B, τ (x * b⁻¹) = (x * b⁻¹)⁻¹).card) :
    F.card ≤ 5 * (A.card * B.card) := by
  let U := F.filter fun x => ∃ a ∈ A, τ (a⁻¹ * x) = a⁻¹ * x
  let W := F.filter fun x => ∃ b ∈ B, τ (x * b⁻¹) = (x * b⁻¹)⁻¹
  change 3 * F.card ≤ 5 * U.card at hA
  change 3 * F.card ≤ 5 * W.card at hB
  have hu : (U ∪ W).card ≤ F.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hi := Finset.card_union_add_card_inter U W
  suffices h : (U ∩ W).card ≤ A.card * B.card by omega
  let f := fun z : B25 × B25 =>
    (z.1 * (τ z.1)⁻¹ * (z.2 * (τ z.2)⁻¹)) ^ 3 * τ z.2
  rw [← Finset.card_product]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f))
  intro x hx
  obtain ⟨hu, hw⟩ := Finset.mem_inter.mp hx
  obtain ⟨_,a,ha,hax⟩ := Finset.mem_filter.mp hu
  obtain ⟨_,b,hb,hbx⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, recover τ a b x hax hbx⟩

private lemma loggrowth (T : Finset B25) (h1 : 1 ∈ T) :
    Subadditive (fun n : ℕ => Real.log ((T ^ n).card : ℝ)) := by
  intro m n
  have hpos (k : ℕ) : 0 < ((T ^ k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,Finset.one_mem_pow h1⟩)
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  apply Real.log_le_log (hpos (m+n))
  rw [pow_add]
  exact_mod_cast Finset.card_mul_le

private lemma log_scale {f : ℕ → ℝ} {L : ℝ} (h0 : f 0 = 0)
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L)) (d : ℕ) :
    Tendsto (fun n : ℕ => f (d*n) / n) atTop (𝓝 ((d : ℝ) * L)) := by
  by_cases hd : d = 0
  · subst d
    simp [h0]
  have hm : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hd)) tendsto_id
  refine ((h.comp hm).const_mul (d : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (d : ℝ) * (f (d*n) / ↑(d*n)) = f (d*n) / n
  rw [Nat.cast_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp

-- Write L for the limit of log V(n) / n, where V(n) is the ball size.
-- Even along sparse scales, the displayed estimate gives (s+1)L ≤ δ + sL.
-- Taking δ = L/2 rules out positive L.
private lemma sparse_suffices (T : Finset B25) (h1 : 1 ∈ T)
    (hT : ∀ i : Fin 2, PresentedGroup.of i ∈ T)
    (s : ℕ) (h : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N,
      ((T ^ ((s+1)*n)).card : ℝ) ≤ 5 * Real.exp (δ * n) * ((T ^ n).card : ℝ) ^ s) :
    Folner B25 := by
  let f := fun n : ℕ => Real.log ((T ^ n).card : ℝ)
  have hpos (k : ℕ) : 0 < ((T ^ k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,Finset.one_mem_pow h1⟩)
  have hs : Subadditive f := loggrowth T h1
  have hbdd : BddBelow (Set.range fun n : ℕ => f n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg
    exact_mod_cast Finset.card_pos.mpr (show (T ^ n).Nonempty from ⟨1, Finset.one_mem_pow h1⟩)
  have hf := hs.tendsto_lim hbdd
  have hscale := log_scale (f := f) (by simp [f]) hf
  have hconst : Tendsto (fun n : ℕ => Real.log 5 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hL : hs.lim ≤ 0 := by
    by_contra! hposL
    let δ := hs.lim / 2
    have hδ : 0 < δ := by unfold δ; positivity
    have hl : ((s+1 : ℕ) : ℝ) * hs.lim ≤ 0 + δ + (s : ℝ) * hs.lim := by
      apply le_of_tendsto_of_tendsto_of_frequently (hscale (s+1))
        ((hconst.add tendsto_const_nhds).add (hf.const_mul (s : ℝ)))
      apply frequently_atTop.mpr
      intro N
      obtain ⟨n,hn,hv⟩ := h δ hδ (N+1)
      refine ⟨n, by omega, ?_⟩
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hc := Real.log_le_log (hpos _) hv
      rw [Real.log_mul (by positivity) (pow_ne_zero _ (hpos n).ne'),
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hc
      dsimp only [f]
      convert div_le_div_of_nonneg_right hc hn'.le using 1
      rw [add_div, add_div, mul_div_cancel_right₀ _ hn'.ne', mul_div_assoc]
    push_cast at hl
    unfold δ at hl
    linarith
  apply folner_by_growth T h1 hT
  intro d q hq
  have hlt : (d : ℝ) * hs.lim < Real.log q :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL) (Real.log_pos hq)
  obtain ⟨n,hn,hv⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hscale d).eventually (gt_mem_nhds hlt))).exists
  have hq' : 0 < q := by linarith
  refine ⟨n, (Real.log_lt_log_iff (hpos _) (pow_pos hq' _)).mp ?_⟩
  rw [Real.log_pow, mul_comm (n : ℝ)]
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp hv

private lemma block_count (T : Finset B25) (n m : ℕ) :
    (T ^ (m*n)).card ≤ (T ^ n).card ^ m := by
  rw [Nat.mul_comm, pow_mul]
  exact Finset.card_pow_le

-- T contains all powers of either generator. Its nth power counts distinct
-- elements expressible in at most n syllables, including the empty word.
-- Cover three fifths of the ball at radius 2n by left cosets of Fix(τ).
-- One source of coincidences is that x y x³ and y⁻¹ x⁻¹ y² give the same
-- coset for x,y inverted by τ, as follows by expanding (x y)⁵ = 1.
def H1 : Prop :=
  let T : Finset B25 := (Finset.univ : Finset (Fin 2 × Fin 5)).image
    (fun i => (PresentedGroup.of i.1 : B25) ^ (i.2 : ℕ))
  ∀ τ : B25 →* B25, (∀ i : Fin 2, τ (PresentedGroup.of i) = (PresentedGroup.of i)⁻¹) →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset B25,
      (A.card : ℝ) ≤ Real.exp (δ * n) * (T ^ n).card ∧
      3 * (T ^ (2*n)).card ≤ 5 * ((T ^ (2*n)).filter fun x =>
        ∃ a ∈ A, τ (a⁻¹ * x) = a⁻¹ * x).card

-- Cover three fifths by right translates of the inverted set. Palindromes
-- in generator powers lie in this set. Arbitrary offsets are allowed.
-- Only an unbounded sequence of radii is required for each tolerance.
def H2 : Prop :=
  let T : Finset B25 := (Finset.univ : Finset (Fin 2 × Fin 5)).image
    (fun i => (PresentedGroup.of i.1 : B25) ^ (i.2 : ℕ))
  ∀ τ : B25 →* B25, (∀ i : Fin 2, τ (PresentedGroup.of i) = (PresentedGroup.of i)⁻¹) →
    ∃ r : ℕ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, ∃ B : Finset B25,
      (B.card : ℝ) ≤ Real.exp (δ * n) * (T ^ (r*n)).card ∧
      3 * (T ^ ((2*r+2)*n)).card ≤ 5 * ((T ^ ((2*r+2)*n)).filter fun x =>
        ∃ b ∈ B, τ (x * b⁻¹) = (x * b⁻¹)⁻¹).card

-- Match the two radii. The bounds use r+1 and r blocks of radius n,
-- respectively, saving one block out of 2r+2 before the exponential slack.
theorem main : H1 → H2 → type_of% @OMA.S_mo_249259.main := by
  intro hA hB
  let T : Finset B25 := (Finset.univ : Finset (Fin 2 × Fin 5)).image
    (fun i => (PresentedGroup.of i.1 : B25) ^ (i.2 : ℕ))
  obtain ⟨τ,hτ⟩ := invert_exists
  obtain ⟨r,_,hd⟩ := hB τ hτ
  have h1 : (1 : B25) ∈ T := by
    refine Finset.mem_image.mpr ⟨(0,0), Finset.mem_univ _, ?_⟩
    exact pow_zero _
  have hT (i : Fin 2) : (PresentedGroup.of i : B25) ∈ T := by
    refine Finset.mem_image.mpr ⟨(i,1), Finset.mem_univ _, ?_⟩
    exact pow_one _
  apply sparse_suffices T h1 hT (2*r+1)
  intro δ hδ N
  let e := δ / ((r : ℝ) + 2)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨M,hc⟩ := hA τ hτ e he
  obtain ⟨n,hn,B,hBc,hBf⟩ := hd e he (max N M)
  obtain ⟨A,hAc,hAf⟩ := hc ((r+1)*n)
    (((le_max_right N M).trans hn).trans (Nat.le_mul_of_pos_left _ (by omega)))
  refine ⟨n,(le_max_left N M).trans hn,?_⟩
  rw [show 2 * ((r+1)*n) = (2*r+1+1)*n by ring] at hAf
  have hblock (m : ℕ) : ((T ^ (m*n)).card : ℝ) ≤ ((T ^ n).card : ℝ)^m := by
    exact_mod_cast block_count T n m
  have ha := hAc.trans (mul_le_mul_of_nonneg_left (hblock (r+1)) (Real.exp_pos _).le)
  have hb := hBc.trans (mul_le_mul_of_nonneg_left (hblock r) (Real.exp_pos _).le)
  have hsum : e * (↑((r+1)*n) : ℝ) + e * n = δ * n := by
    unfold e
    push_cast
    field_simp
    ring
  calc
    _ ≤ (5 : ℝ) * ((A.card : ℝ) * B.card) := by
      exact_mod_cast cover_bound τ (T ^ ((2*r+1+1)*n)) A B hAf hBf
    _ ≤ 5 * ((Real.exp (e * ↑((r+1)*n)) * ((T ^ n).card : ℝ) ^ (r+1)) *
        (Real.exp (e*n) * ((T ^ n).card : ℝ) ^ r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity)) (by norm_num)
    _ = _ := by
      rw [← hsum, Real.exp_add, show 2*r+1 = (r+1) + r by omega, pow_add]
      ring

end OMA.R_mo_249259_R1
