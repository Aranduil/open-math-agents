import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H3.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H3_R1

open Real Finset OMA.R_oeis_a346308_R2_H3_R1
open scoped Classical

/-!
Write L = h/√2+k/√3-z. We need cancellation in a sum of products of
two differences of fractional parts. The two hypotheses concern only
integer approximation. H1 puts triples with unusually small |hkL| on
finitely many planes. In each plane, eliminating one coordinate and
applying H2 with both choices of denominator gives the missing estimate.
For |h|+|k| ≤ T^32 this gives 1 ≤ C T |hkL| when h and k are nonzero.

At length n use joint_large from the reduction by @MonMothma1ABY to
choose a second return m > n. Replacing the two slopes by the associated
rationals preserves every floor through n by obstruct. The sum changes
by at most one. We prove an exact finite Fourier expansion on that grid
and bound each group of frequencies by spacing the original linear forms.
The three dyadic parameters are the two frequencies in absolute value
and one plus the magnitude of the geometric sum. When 4^s ≤ r < 4^(s+1)
and s ≥ 4, we can take T = 2^s and the total estimate is O(2^s (s+1)^3).
This suffices for all n ≤ 256 r^5, hence at the required first return.
-/

/-- The exceptional integer triples are covered by finitely many rational planes.
This is the special case of Schmidt’s subspace theorem for h, k, ha+kb-z.
The product condition implies |z| ≤ |h|+|k|, so the exponent is 1/32. -/
def H1 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  ∃ S : Finset (ℤ × ℤ × ℤ), (∀ v ∈ S, v ≠ 0) ∧
    ∀ h k z : ℤ, h ≠ 0 → k ≠ 0 →
      (|(h:ℝ)| + |(k:ℝ)|) * (|(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z|)^32 < 1 →
      ∃ v ∈ S, v.1*h + v.2.1*k + v.2.2*z = 0

/-- A binary approximation estimate for fixed coefficients (Thue exponent 3+1/32).
Only coefficients using at most two of the three basis elements are needed.
When y is nonzero, approximate x/y by -j/i. The degree is at most four.
The nonvanishing clause permits rational ratios too. -/
def H2 : Prop :=
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let F := {x : ℝ | ∃ u v w : ℤ, u*v*w = 0 ∧ x = u + v*a + w*b}
  ∀ x ∈ F, ∀ y ∈ F, ∃ C : ℝ, 1 ≤ C ∧
    ∀ i j : ℤ, i ≠ 0 → i*x+j*y ≠ 0 → 1 ≤ |(i:ℝ)| * (C * |(i:ℝ)|^2 * |i*x+j*y|)^32

-- Squaring an exact relation would make a nonzero integer multiple of √6 integral.
lemma mixed_ne (h k z : ℤ) (hh : h ≠ 0) (hk : k ≠ 0) :
    (h:ℝ)*(1/√2)+k*(1/√3)-z ≠ 0 := by
  let a := (1:ℝ)/√2
  let b := (1:ℝ)/√3
  have ha : a^2 = 1/2 := by unfold a; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hb : b^2 = 1/3 := by unfold b; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hab : 6*(a*b) = √6 := by
    apply (pow_left_inj₀ (by unfold a b; positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [mul_pow,mul_pow,ha,hb,Real.sq_sqrt (by norm_num)]
    norm_num
  intro eq
  change (h:ℝ)*a+k*b-z = 0 at eq
  have hsq := congrArg (fun x : ℝ => x^2) (sub_eq_zero.mp eq)
  have he : ((2*h*k:ℤ):ℝ)*√6 = ((6*z^2-3*h^2-2*k^2:ℤ):ℝ) := by
    rw [← hab]
    push_cast
    linear_combination 6*hsq - 6*(h:ℝ)^2*ha - 6*(k:ℝ)^2*hb
  have hi : Irrational (√6) := by
    simpa using irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (6:ℕ) by decide +kernel)
  exact (hi.intCast_mul (show 2*h*k ≠ 0 by exact mul_ne_zero (mul_ne_zero (by decide) hh) hk)).ne_int _ he

lemma square_est {x y c d L : ℝ} (h : 1 ≤ c * x^2 * |L|) (g : 1 ≤ d * y^2 * |L|)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    1 ≤ max c d * x * y * |L| := by
  rw [mul_assoc (max c d) x y]
  rcases le_total x y with e|e
  · rw [sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left c d) (mul_le_mul_of_nonneg_left e hx) (by positivity)
        (hc.trans (le_max_left _ _))) (abs_nonneg _))
  · rw [sq] at g
    exact g.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right c d) (mul_le_mul_of_nonneg_right e hy) (by positivity)
        (hd.trans (le_max_right _ _))) (abs_nonneg _))

lemma unsqueeze {M P T : ℝ} (ht : 0 < T) (hp : 0 ≤ P)
    (hm : M ≤ T^32) (hb : 1 ≤ M*P^32) : 1 ≤ T*P := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (mul_nonneg ht.le hp) (by decide : 32 ≠ 0)).mp
  rw [one_pow,mul_pow]
  exact hb.trans (mul_le_mul_of_nonneg_right hm (by positivity))

lemma binary_scale (h2 : H2) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    let F := {x : ℝ | ∃ u v w : ℤ, u*v*w = 0 ∧ x = u + v*a + w*b}
    ∀ x ∈ F, ∀ y ∈ F, ∀ w : ℤ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i j : ℤ) (L T : ℝ), i ≠ 0 → w ≠ 0 → L ≠ 0 →
      0 < T → |(i:ℝ)| ≤ T^32 → i*x+j*y = w*L → 1 ≤ C*T * |(i:ℝ)|^2 * |L| := by
  intro a b F x hx y hy w
  obtain ⟨c,hc,e⟩ := h2 x hx y hy
  have hc' : 0 ≤ c := by linarith
  refine ⟨c*|(w:ℝ)|,by positivity,?_⟩
  intro i j L T hi hw hL hT hb he
  have ne : i*x+j*y ≠ 0 := by rw [he]; exact mul_ne_zero (by exact_mod_cast hw) hL
  have g := unsqueeze hT (by positivity) hb (e i j hi ne)
  rw [he,abs_mul] at g
  linarith only [g]

-- If the last coefficient of a plane vanishes, use its relation between h and k.
-- Otherwise eliminate z. Both parametrizations give two binary bounds, so we can
-- charge the smaller of the two squares to the product of the absolute values.
set_option maxHeartbeats 1100000 in
lemma on_plane (h2 : H2) (u v w : ℤ) (hn : (u,v,w) ≠ (0 : ℤ × ℤ × ℤ)) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h k z : ℤ) (T : ℝ), h ≠ 0 → k ≠ 0 →
      0 < T → |(h:ℝ)| ≤ T^32 → |(k:ℝ)| ≤ T^32 → u*h+v*k+w*z = 0 →
      1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z| := by
  intro a b
  let F := {x : ℝ | ∃ i j l : ℤ, i*j*l = 0 ∧ x = i + j*a + l*b}
  by_cases hw : w = 0
  · subst w
    have fx : v*a-u*b ∈ F := ⟨0,v,-u,by simp,by push_cast;ring⟩
    have fy : u*b-v*a ∈ F := ⟨0,-v,u,by simp,by push_cast;ring⟩
    have fi (d : ℤ) : -(d:ℝ) ∈ F := ⟨-d,0,0,by simp,by simp⟩
    obtain ⟨c,hc,ec⟩ := binary_scale h2 _ fx _ (fi v) v
    obtain ⟨d,hd,ed⟩ := binary_scale h2 _ fy _ (fi u) u
    refine ⟨max c d, hc.trans (le_max_left _ _),?_⟩
    intro h k z T hh hk ht hx hy e
    have hu : u ≠ 0 := by
      intro hu
      have hv : v = 0 := by simpa [hu,hk] using e
      exact hn (by simp [hu,hv])
    have hv : v ≠ 0 := by intro hv; simp [hv,hh,hu] at e
    have re : (u:ℝ)*h+v*k = 0 := by exact_mod_cast (show u*h+v*k = 0 by simpa using e)
    have he : (h:ℝ)*a+k*b-z ≠ 0 := mixed_ne h k z hh hk
    rw [mul_comm (max c d), mul_max_of_nonneg _ _ ht.le]
    apply square_est _ _ (abs_nonneg _) (abs_nonneg _) (by positivity) (by positivity)
    · rw [mul_comm T c]
      exact ec h z _ T hh hv he ht hx (by linear_combination -b*re)
    · rw [mul_comm T d]
      exact ed k z _ T hk hu he ht hy (by linear_combination -a*re)
  · have fx : (u:ℝ)+w*a ∈ F := ⟨u,w,0,by simp,by simp⟩
    have fy : (v:ℝ)+w*b ∈ F := ⟨v,0,w,by simp,by simp⟩
    obtain ⟨c,hc,ec⟩ := binary_scale h2 _ fx _ fy w
    obtain ⟨d,hd,ed⟩ := binary_scale h2 _ fy _ fx w
    refine ⟨max c d, hc.trans (le_max_left _ _),?_⟩
    intro h k z T hh hk ht hx hy e
    have re : (u:ℝ)*h+v*k+w*z = 0 := by exact_mod_cast e
    have he : (h:ℝ)*a+k*b-z ≠ 0 := mixed_ne h k z hh hk
    rw [mul_comm (max c d), mul_max_of_nonneg _ _ ht.le]
    apply square_est _ _ (abs_nonneg _) (abs_nonneg _) (by positivity) (by positivity)
    · rw [mul_comm T c]
      exact ec h k _ T hh hw he ht hx (by linear_combination re)
    · rw [mul_comm T d]
      exact ed k h _ T hk hw he ht hy (by linear_combination re)

lemma mixed_bound (h1 : H1) (h2 : H2) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    ∃ C : ℝ, 8 ≤ C ∧ ∀ (T : ℝ), 0 < T → ∀ h k z : ℤ, h ≠ 0 → k ≠ 0 →
      |(h:ℝ)| + |(k:ℝ)| ≤ T^32 →
      1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z| := by
  intro a b
  obtain ⟨S,hn,hs⟩ := h1
  have one (p : ℤ × ℤ × ℤ) (hp : p ∈ S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (h k z : ℤ) (T : ℝ), h ≠ 0 → k ≠ 0 →
        0 < T → |(h:ℝ)| ≤ T^32 → |(k:ℝ)| ≤ T^32 → p.1*h+p.2.1*k+p.2.2*z = 0 →
        1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z| :=
    on_plane h2 _ _ _ (hn p hp)
  choose! c hc he using one
  obtain ⟨M,hM⟩ := (S.image c).exists_le
  refine ⟨max 8 M,le_max_left _ _,?_⟩
  intro T ht h k z hh hk hb
  let P := |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z|
  by_cases bad : (|(h:ℝ)| + |(k:ℝ)|) * P^32 < 1
  · obtain ⟨p,hp,hrel⟩ := hs h k z hh hk bad
    have hl := he p hp h k z T hh hk ht
      (by linarith [abs_nonneg (k:ℝ)]) (by linarith [abs_nonneg (h:ℝ)]) hrel
    have hm : c p ≤ max 8 M := (hM _ (mem_image_of_mem c hp)).trans (le_max_right _ _)
    exact hl.trans (by gcongr)
  · have e := unsqueeze ht (by unfold P; positivity) hb (le_of_not_gt bad)
    have hM' : (1:ℝ) ≤ max 8 M := (by norm_num : (1:ℝ) ≤ 8).trans (le_max_left _ _)
    have hge := le_mul_of_one_le_left (zero_le_one.trans e) hM'
    unfold P at *
    exact (e.trans hge).trans_eq (by ring)

lemma axis_sep {a : ℝ}
    (sep : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*a-z|)
    {D : ℝ} (hD : 8 ≤ D) (i z : ℤ) (hi : i ≠ 0) :
    1 ≤ D * max 1 |(i:ℝ)| * |i*a-z| := by
  have large : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hp := Int.natAbs_pos.mpr hi
  have hn : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs,Int.cast_abs]
  have h (w : ℤ) : 1 ≤ 8 * |(i:ℝ)| * (|i.natAbs*a-w|) := by
    have e := sep i.natAbs hp i.natAbs hp le_rfl w
    rw [div_le_iff₀ (by positivity)] at e
    rw [← hn]
    linarith only [e]
  have hh : 1 ≤ 8 * |(i:ℝ)| * |i*a-z| := by
    rcases le_total 0 (i:ℝ) with hi|hi
    · have e := h z
      rw [hn, abs_of_nonneg hi] at e
      rwa [abs_of_nonneg hi]
    · have e := h (-z)
      rw [hn, Int.cast_neg,abs_of_nonpos hi,neg_mul,neg_sub_neg,abs_sub_comm (z:ℝ)] at e
      rwa [abs_of_nonpos hi]
  rw [max_eq_right large]
  exact hh.trans (by gcongr)

lemma all_forms {a b C T : ℝ} {m : ℕ} (hc : 8 ≤ C) (ht : 1 ≤ T)
    (hm : 2*(m:ℝ) ≤ T^32)
    (mx : ∀ h k z : ℤ, h ≠ 0 → k ≠ 0 →
      |(h:ℝ)|+|(k:ℝ)| ≤ T^32 → 1 ≤ C*T * |(h:ℝ)| * |(k:ℝ)| * |h*a+k*b-z|)
    (sa : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*a-z|)
    (sb : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*b-z|) :
    ∀ h k z : ℤ, h ≠ 0 ∨ k ≠ 0 → |(h:ℝ)| ≤ m → |(k:ℝ)| ≤ m →
      1 ≤ C*T * max 1 |(h:ℝ)| * max 1 |(k:ℝ)| * |h*a+k*b-z| := by
  have hct := hc.trans (le_mul_of_one_le_right (by linarith) ht)
  intro h k z ne hh hk
  by_cases hz : h = 0
  · subst h
    simpa using axis_sep sb hct k z (ne.resolve_left (by simp))
  by_cases kz : k = 0
  · subst k
    simpa using axis_sep sa hct h z hz
  rw [max_eq_right (by exact_mod_cast Int.one_le_abs hz : (1:ℝ) ≤ |(h:ℝ)|),
    max_eq_right (by exact_mod_cast Int.one_le_abs kz : (1:ℝ) ≤ |(k:ℝ)|)]
  exact mx h k z hz kz (by linarith)

-- Integer floors distinguish values a unit apart. The gap from zero absorbs the endpoints.
lemma spaced_card {α : Type} (s : Finset α) (x : α → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i ∈ s, 1 ≤ |x i| ∧ |x i| ≤ u)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|) :
    (s.card:ℝ) ≤ 4*u := by
  rcases s.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp only [e,card_empty,Nat.cast_zero]; positivity
  have hu' := (h a ha).1.trans (h a ha).2
  have inj : Set.InjOn (fun i => ⌊x i⌋) ↑s := by
    intro i hi j hj he
    by_contra ne
    have se := sep i hi j hj ne
    change ⌊x i⌋ = ⌊x j⌋ at he
    have e : (⌊x i⌋:ℝ) = ⌊x j⌋ := by rw [he]
    apply se.not_gt
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i),
      Int.floor_le (x j), Int.lt_floor_add_one (x j)]
  have maps : Set.MapsTo (fun i => ⌊x i⌋) ↑s ↑(Icc ⌊-u⌋ ⌊u⌋) := by
    intro i hi
    obtain ⟨l,r⟩ := abs_le.mp (h i hi).2
    exact mem_Icc.mpr ⟨Int.floor_mono l,Int.floor_mono r⟩
  have hc := card_le_card_of_injOn _ maps inj
  rw [Int.card_Icc] at hc
  have hh : 0 ≤ ⌊u⌋ + 1 - ⌊-u⌋ := by
    have := Int.floor_mono (show -u ≤ u by linarith)
    omega
  have hc' : (s.card:ℤ) ≤ ⌊u⌋ + 1 - ⌊-u⌋ := by omega
  have hc'' : (s.card:ℝ) ≤ (⌊u⌋:ℝ) + 1 - ⌊-u⌋ := by exact_mod_cast hc'
  linarith [Int.floor_le u, Int.lt_floor_add_one (-u)]

lemma two_bin (K : ℕ) (x : ℝ) (hx : 1 ≤ x) (hk : x ≤ 2^K) :
    ∃ i ∈ range (K+1), (2:ℝ)^i ≤ x ∧ x ≤ 2 * 2^i := by
  induction K with
  | zero => exact ⟨0,by simp,by simpa,by norm_num at hk ⊢;linarith⟩
  | succ K ih =>
    by_cases h : x ≤ 2^K
    · obtain ⟨i,hi,l,r⟩ := ih h
      exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)),l,r⟩
    · exact ⟨K,mem_range.mpr (by omega),le_of_not_ge h,by rw [pow_succ,mul_comm] at hk; exact hk⟩

lemma collect {α : Type} (s : Finset α) (v f : α → ℝ) {K : ℕ} {B : ℝ}
    (bounds : ∀ p ∈ s, 1 ≤ v p ∧ v p ≤ 2^K)
    (box : ∀ (X : ℝ), 0 < X → ∀ t ⊆ s, (∀ p ∈ t, X ≤ v p ∧ v p ≤ 2*X) →
        ∑ p ∈ t, f p ≤ B) :
    ∑ p ∈ s, f p ≤ ((K:ℝ)+1)*B := by
  have h (p : α) : ∃ i ∈ range (K+1), p ∈ s → (2:ℝ)^i ≤ v p ∧ v p ≤ 2*2^i := by
    by_cases hp : p ∈ s
    · obtain ⟨i,hi,e⟩ := two_bin K _ (bounds p hp).1 (bounds p hp).2
      exact ⟨i,hi,fun _ => e⟩
    · exact ⟨0,by simp,by simp [hp]⟩
  choose g hg ge using h
  rw [← sum_fiberwise_of_maps_to (s:=s) (t:=range (K+1)) (g:=g) (fun i _ => hg i) f]
  have hle (i : ℕ) (_ : i ∈ range (K+1)) :
      ∑ p ∈ s with g p = i, f p ≤ B := by
    apply box (2^i) (by positivity) _ (filter_subset _ _)
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    rw [← he]
    exact ge p hs
  exact (sum_le_sum hle).trans_eq (by simp)

-- The integer m need not be prime, and the numerators need not be units.
-- Expand the sawtooth on the entire grid before sampling the two orbits.
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4000 in
lemma grid_bound {m n K : ℕ} {a b D : ℝ} (hn : 0 < n) (hnm : n < m)
    (hmK : (m:ℝ) ≤ 2^K) (hD : 0 < D)
    (guard : ∀ h k z : ℤ, h ≠ 0 ∨ k ≠ 0 → |(h:ℝ)| ≤ m → |(k:ℝ)| ≤ m →
      1 ≤ D * max 1 |(h:ℝ)| * max 1 |(k:ℝ)| * |h*a + k*b - z|)
    (A B : ℤ) (hx : m*|a-(A:ℝ)/m| * n ≤ 1/16) (hy : m*|b-(B:ℝ)/m| * n ≤ 1/16) :
    let delta (x : ℝ) (i : ℕ) : ℝ :=
      Int.fract ((i+1:ℕ) * x) - Int.fract (i*x)
    let x := (A:ℝ)/m
    let y := (B:ℝ)/m
    |∑ i ∈ range n, delta x i * delta y i| ≤ ((K:ℝ)+1)^3 * (256*D) := by
  intro delta x y
  let wave (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

  have wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
    simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

  have wave_int (x : ℤ) : wave x = 1 := by
    simpa only [wave, Complex.ofReal_intCast] using Complex.exp_int_mul_two_pi_mul_I x

  have wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
    simp [wave, Complex.norm_exp]

  have wave_pow (x : ℝ) (i : ℕ) : wave (i*x) = wave x ^ i := by
    simp only [wave, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

  have wave_sub_int (x : ℝ) (z : ℤ) : wave (x-z) = wave x := by
    rw [sub_eq_add_neg, ← Int.cast_neg, wave_add, wave_int, mul_one]
  have wave_chord (x : ℝ) : ‖wave x - 1‖ = 2 * |Real.sin (π*x)| := by
    let z := ((π*x:ℝ):ℂ) * Complex.I
    have e : wave x - 1 = 2 * Complex.I * (Real.sin (π*x):ℂ) * Complex.exp z := by
      have ee : wave x = Complex.exp (z+z) := by
        unfold wave z
        push_cast
        congr 1
        ring
      rw [ee, Complex.ofReal_sin, Complex.sin, Complex.exp_add, neg_mul]
      change _ = 2 * Complex.I * ((Complex.exp (-z) - Complex.exp z) * Complex.I / 2) * Complex.exp z
      rw [Complex.exp_neg]
      have h := Complex.exp_ne_zero z
      field_simp
      linear_combination (Complex.exp z ^ 2 - 1) * Complex.I_sq
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    simp [z,Complex.norm_exp]

  have wave_lower (x : ℝ) (hx : |x| ≤ 1/2) : 4 * |x| ≤ ‖wave x - 1‖ := by
    rw [wave_chord]
    have hp := Real.pi_pos
    have h := Real.mul_le_sin (x:=π*|x|) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hx hp.le])
    rw [show 2 / π * (π * |x|) = 2 * |x| by field_simp] at h
    rcases le_total 0 x with h'|h'
    · rw [abs_of_nonneg h'] at h ⊢
      linarith [le_abs_self (Real.sin (π*x))]
    · rw [abs_of_nonpos h',mul_neg π,Real.sin_neg] at h
      rw [abs_of_nonpos h']
      linarith [neg_le_abs (Real.sin (π*x))]

  let modes (m : ℕ) : Finset ℤ :=
    ((range m).image (fun i : ℕ => (i:ℤ) - ↑(m/2))).erase 0

  have mode_bounds {m : ℕ} {h : ℤ} (hh : h ∈ modes m) :
      h ≠ 0 ∧ 2*|h| ≤ (m:ℤ) := by
    obtain ⟨hn,hs⟩ := mem_erase.mp hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [mem_range] at hi
    exact ⟨hn,by rw [abs_eq_max_neg]; simp only [max_def]; split <;> omega⟩

  have wave_ne {x : ℝ} (hl : 0 < x) (hr : x < 1) : wave x ≠ 1 := by
    intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    have hn' : (x:ℂ) = n := mul_right_cancel₀ (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) hn
    have hx : x = n := by exact_mod_cast hn'
    have : (0:ℤ) < n := by exact_mod_cast hl.trans_eq hx
    have : n < (1:ℤ) := by exact_mod_cast hx.symm.trans_lt hr
    omega

  -- Summing the nonconstant characters at a nonzero residue gives minus one.
  have wave_ortho {m j : ℕ} (hj : 0 < j) (hjm : j < m) :
      (∑ h ∈ modes m, wave (h * ((j:ℝ)/m))) = -1 := by
    let f (i : ℕ) : ℤ := i - ↑(m/2)
    let x := (j:ℝ)/m
    have hm : 0 < (m:ℝ) := by exact_mod_cast (hj.trans hjm)
    have hx : wave x ≠ 1 := wave_ne (by unfold x; positivity) ((div_lt_one hm).mpr
      (by exact_mod_cast hjm))
    have he : wave x ^ m = 1 := by
      rw [← wave_pow,show (m:ℝ)*x = j by unfold x; field_simp]
      exact_mod_cast wave_int (j:ℤ)
    have hz : (∑ i ∈ range m, wave x ^ i) = 0 := by
      have H := geom_sum_mul (wave x) m
      rw [he, sub_self] at H
      exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hx)
    have hi : Set.InjOn f ↑(range m) := by
      intro i _ k _ h
      unfold f at h
      omega
    have h0 : (0:ℤ) ∈ (range m).image f := mem_image.mpr
      ⟨m/2,mem_range.mpr (by omega),sub_self _⟩
    have ht := add_sum_erase ((range m).image f) (fun h : ℤ => wave (h*x)) h0
    rw [sum_image hi] at ht
    have e (i : ℕ) : wave (f i * x) = wave x ^ i * wave (-((m/2:ℕ):ℝ)*x) := by
      unfold f
      simp only [Int.cast_sub,Int.cast_natCast]
      rw [sub_eq_add_neg,add_mul,wave_add,wave_pow]
    simp_rw [e] at ht
    rw [← Finset.sum_mul, hz, zero_mul, Int.cast_zero,zero_mul] at ht
    have h1 : wave 0 = 1 := by simp [wave]
    rw [h1] at ht
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)

  have mode_lower {m : ℕ} {h : ℤ} (hm : 0 < m) (hh : h ∈ modes m) :
      4 * |(h:ℝ)| ≤ (m:ℝ) * ‖wave (h/m) - 1‖ := by
    have hu : 2 * |(h:ℝ)| ≤ m := by exact_mod_cast (mode_bounds hh).2
    have hp : (0:ℝ) < m := by positivity
    have h' := wave_lower ((h:ℝ)/m) (by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; linarith)
    rw [abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp,mul_comm _ (m:ℝ)] at h'
    exact h'

  let coef (m : ℕ) (h : ℤ) : ℂ :=
    -wave (h/m) / ((m:ℂ) * (wave (h/m)-1))

  have coef_bound {m : ℕ} {h : ℤ} (hm : 0 < m) (hh : h ∈ modes m) :
      ‖coef m h‖ * (4 * |(h:ℝ)|) ≤ 1 := by
    have hh' : (0:ℝ) < |(h:ℝ)| := abs_pos.mpr (by exact_mod_cast (mode_bounds hh).1)
    have hl := mode_lower hm hh
    unfold coef
    rw [norm_div,norm_mul,norm_neg,wave_norm,Complex.norm_natCast]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith : 0 < (m:ℝ)*‖wave (h/m)-1‖)).mpr (by linarith)

  have coef_eval {m : ℕ} {h : ℤ} (hm : 0 < m) (hh : h ∈ modes m) (j : ℕ) :
      (m:ℂ) * (coef m h * (wave (h*((j:ℝ)/m))-1)) =
      -(∑ i ∈ range j, wave (h*(((i+1:ℕ):ℝ)/m))) := by
    let z := wave (h/m)
    have hz : z-1 ≠ 0 := by
      have hl := mode_lower hm hh
      have hh' : (0:ℝ) < |(h:ℝ)| := abs_pos.mpr (by exact_mod_cast (mode_bounds hh).1)
      intro eq
      change wave (h/m) - 1 = 0 at eq
      rw [eq,norm_zero, mul_zero] at hl
      linarith
    have e (i : ℕ) : wave (h*((i:ℝ)/m)) = z^i := by
      unfold z
      rw [← wave_pow]; congr 1; ring
    simp_rw [e, pow_succ]
    rw [← Finset.sum_mul]
    change (m:ℂ) * (-z / ((m:ℂ)*(z-1)) * (z^j-1)) = _
    rw [← geom_sum_mul z j]
    have hp : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

  -- Reduce z to its representative j in [0,m). Sum orthogonality from 1 to j,
  -- using coef_eval for the geometric progression along each mode.
  have frac_dft {m : ℕ} (hm : 0 < m) (z : ℤ) :
      Complex.ofReal (Int.fract ((z:ℝ)/m)) =
        ∑ h ∈ modes m, coef m h * (wave (h*((z:ℝ)/m))-1) := by
    let t := (z:ℝ)/m
    let l := ⌊t⌋
    let v := z-(m:ℤ)*l
    have hp : (0:ℝ) < m := by positivity
    have hv : (v:ℝ) = m * Int.fract t := by
      unfold v l Int.fract
      push_cast
      unfold t
      field_simp
    have hv' : 0 ≤ v := by
      have h : 0 ≤ (v:ℝ) := hv.symm ▸ mul_nonneg hp.le (Int.fract_nonneg _)
      exact_mod_cast h
    let j := v.toNat
    have hj : (j:ℝ) = m * Int.fract t := by
      rw [← hv]
      exact_mod_cast Int.toNat_of_nonneg hv'
    have hj' : j < m := by
      have h : (j:ℝ) < m := by rw [hj]; exact mul_lt_of_lt_one_right hp (Int.fract_lt_one _)
      exact_mod_cast h
    have hfrac : (j:ℝ)/m = Int.fract t := (div_eq_iff hp.ne').mpr (by rw [hj,mul_comm])
    have e (h : ℤ) : wave (h*((z:ℝ)/m)) = wave (h*((j:ℝ)/m)) := by
      rw [hfrac, Int.fract, mul_sub, ← Int.cast_mul, wave_sub_int]
    apply mul_left_cancel₀ (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne')
    rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,hj.symm,Complex.ofReal_natCast,
      Complex.ofReal_natCast, mul_sum]
    simp_rw [e]
    rw [sum_congr rfl (fun h hh => coef_eval hm hh j),sum_neg_distrib,sum_comm]
    rw [sum_congr rfl (fun i hi => wave_ortho (Nat.succ_pos i)
      (lt_of_le_of_lt (mem_range.mp hi) hj'))]
    simp

  let weight (m : ℕ) (x : ℝ) (h : ℤ) := coef m h * (wave (h*x) - 1)

  have weight_bound {m : ℕ} (hm : 0 < m) {h : ℤ} (hh : h ∈ modes m) (x : ℝ) :
      ‖weight m x h‖ * |(h:ℝ)| ≤ 1 := by
    have e : ‖wave (h*x)-1‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by rw [wave_norm,norm_one];norm_num)
    unfold weight
    rw [norm_mul]
    have l := coef_bound hm hh
    calc
      _ ≤ ‖coef m h‖ * 2 * |(h:ℝ)| := by gcongr
      _ ≤ 1 := by linarith [mul_nonneg (norm_nonneg (coef m h)) (abs_nonneg (h:ℝ))]

  have delta_dft {m : ℕ} (hm : 0 < m) (z : ℤ) (i : ℕ) :
      let x := (z:ℝ)/m
      (delta x i : ℂ) = ∑ h ∈ modes m, weight m x h * wave (i*(h*x)) := by
    intro x
    have e (j : ℕ) : Complex.ofReal (Int.fract (j*x)) =
        ∑ h ∈ modes m, coef m h * (wave (j*(h*x))-1) := by
      have eq : (((j:ℤ)*z:ℤ):ℝ)/m = j*x := by unfold x; push_cast; ring
      rw [← eq, frac_dft hm,eq]
      simp_rw [mul_left_comm (_:ℝ) (j:ℝ) x]
    unfold delta
    rw [Complex.ofReal_sub, e, e, ← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    rw [Nat.cast_succ,add_mul,one_mul,wave_add]
    unfold weight
    ring

  let mix (x y : ℝ) (p : ℤ × ℤ) : ℝ := p.1*x + p.2*y

  let waves (n : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range n, wave (i*x)

  let mass (m n : ℕ) (x y : ℝ) (p : ℤ × ℤ) : ℝ :=
    ‖weight m x p.1‖ * ‖weight m y p.2‖ * ‖waves n (mix x y p)‖

  have mass_sum {m : ℕ} (hm : 0 < m) (A B : ℤ) (n : ℕ) :
      let x := (A:ℝ)/m
      let y := (B:ℝ)/m
      |∑ i ∈ range n, delta x i * delta y i| ≤
        ∑ p ∈ modes m ×ˢ modes m, mass m n x y p := by
    intro x y
    let f := fun (p : ℤ × ℤ) (i : ℕ) =>
      weight m x p.1 * weight m y p.2 * wave (i * mix x y p)
    have h (i : ℕ) : Complex.ofReal (delta x i * delta y i) =
        ∑ p ∈ modes m ×ˢ modes m, f p i := by
      rw [Complex.ofReal_mul, delta_dft hm A i, delta_dft hm B i, sum_product, sum_mul]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      dsimp only [f,mix,x,y]
      rw [mul_add,wave_add]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real,Complex.ofReal_sum]
    simp_rw [h]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    unfold f
    rw [← mul_sum,norm_mul,norm_mul]

  have waves_le (x : ℝ) (n : ℕ) : ‖waves n x‖ ≤ n := by
    exact (norm_sum_le _ _).trans (by simp [wave_norm])

  have waves_near (x : ℝ) (n : ℕ) :
      let z := ⌊x+1/2⌋
      |x-z| ≤ 1/2 ∧ 2*|x-z| * ‖waves n x‖ ≤ 1 := by
    intro z
    have hz : |x-z| ≤ 1/2 := by
      apply abs_le.mpr
      unfold z
      constructor <;> linarith [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]
    have ge : waves n x * (wave x - 1) = wave x ^ n - 1 := by
      unfold waves
      simp_rw [wave_pow]
      exact geom_sum_mul _ _
    have h := norm_sub_le (wave x ^ n) 1
    rw [← ge,norm_mul,norm_pow,wave_norm,one_pow,norm_one] at h
    have l := wave_lower _ hz
    rw [wave_sub_int] at l
    exact ⟨hz,by linarith [mul_le_mul_of_nonneg_left l (norm_nonneg (waves n x))]⟩

  -- Round the rational phase x but keep the irrational phase t in the residual.
  -- The factor 1 + norm also covers a zero sum and an exact grid resonance.
  have waves_est {x t : ℝ} {n : ℕ} (hn : 0 < n) (h : |t-x| * n ≤ 1/4) :
      |t-⌊x+1/2⌋| * (1+‖waves n x‖) ≤ 2 := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have d := abs_sub_le t x (⌊x+1/2⌋:ℝ)
    obtain ⟨e,g⟩ := waves_near x n
    have h2 := mul_le_mul_of_nonneg_left (waves_le x n) (abs_nonneg (t-x))
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (t-x))
    linarith only [h,h2,h3,e,g,mul_le_mul_of_nonneg_right d
      (show 0 ≤ 1+‖waves n x‖ by positivity)]

  have mode_lim {m : ℕ} {h : ℤ} (hh : h ∈ modes m) :
      1 ≤ |(h:ℝ)| ∧ 2 * |(h:ℝ)| ≤ m := by
    obtain ⟨hn,hu⟩ := mode_bounds hh
    exact ⟨by exact_mod_cast Int.one_le_abs hn, by exact_mod_cast hu⟩

  have pair_lim {m : ℕ} {h k : ℤ} {X : ℝ}
      (hh : h ∈ modes m) (hk : k ∈ modes m)
      (hx : |(h:ℝ)| ≤ 2*X) (hy : |(k:ℝ)| ≤ 2*X) :
      |((h-k:ℤ):ℝ)| ≤ m ∧ max 1 |((h-k:ℤ):ℝ)| ≤ 4*X := by
    rw [Int.cast_sub]
    obtain ⟨l,r⟩ := mode_lim hh
    obtain ⟨_,t⟩ := mode_lim hk
    have d : |(h:ℝ)-k| ≤ |(h:ℝ)|+|(k:ℝ)| := abs_sub _ _
    exact ⟨by linarith, max_le (by linarith) (by linarith)⟩

  have point_lim {m : ℕ} {h : ℤ} {X : ℝ} (hh : h ∈ modes m)
      (hx : |(h:ℝ)| ≤ 2*X) :
      |(h:ℝ)| ≤ m ∧ max 1 |(h:ℝ)| ≤ 4*X := by
    obtain ⟨l,r⟩ := mode_lim hh
    exact ⟨by linarith, max_le (by linarith) (by linarith)⟩

  -- Within one group, scale true residuals by U = 16 D X Y. The hypothesis on
  -- linear forms applies to both a single mode and the difference of two modes.
  -- The count is at most 8 U / L and each summand is at most 2 L / (X Y).
  have box_mass {a b x y D X Y L : ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y) (hL : 0 < L)
      (guard : ∀ h k z : ℤ, h ≠ 0 ∨ k ≠ 0 → |(h:ℝ)| ≤ m → |(k:ℝ)| ≤ m →
        1 ≤ D * max 1 |(h:ℝ)| * max 1 |(k:ℝ)| * |h*a + k*b - z|)
      (s : Finset (ℤ × ℤ)) (hs : s ⊆ modes m ×ˢ modes m)
      (hx : ∀ p ∈ s, X ≤ |(p.1:ℝ)| ∧ |(p.1:ℝ)| ≤ 2*X)
      (hy : ∀ p ∈ s, Y ≤ |(p.2:ℝ)| ∧ |(p.2:ℝ)| ≤ 2*Y)
      (hl : ∀ p ∈ s, L ≤ 1+‖waves n (mix x y p)‖ ∧ 1+‖waves n (mix x y p)‖ ≤ 2*L)
      (near : ∀ p ∈ s, |mix a b p - mix x y p| * n ≤ 1/4) :
      ∑ p ∈ s, mass m n x y p ≤ 256*D := by
    let U := D * (4*X) * (4*Y)
    have hu : 0 < U := by unfold U; positivity
    let z (p : ℤ × ℤ) := ⌊mix x y p+1/2⌋
    let f (p : ℤ × ℤ) := U * (mix a b p - z p)
    have sep (h k w : ℤ) (hne : h ≠ 0 ∨ k ≠ 0)
        (hh : |(h:ℝ)| ≤ m ∧ max 1 |(h:ℝ)| ≤ 4*X)
        (hk : |(k:ℝ)| ≤ m ∧ max 1 |(k:ℝ)| ≤ 4*Y) :
        1 ≤ |U * (h*a + k*b - w)| := by
      rw [abs_mul,abs_of_pos hu]
      refine (guard h k w hne hh.1 hk.1).trans ?_
      unfold U
      gcongr
      · exact hh.2
      · exact hk.2
    have modes_mem (p : ℤ × ℤ) (hp : p ∈ s) := mem_product.mp (hs hp)
    have point (p : ℤ × ℤ) (hp : p ∈ s) : 1 ≤ |f p| ∧ |f p| ≤ 2*U/L := by
      obtain ⟨ha,hb⟩ := modes_mem p hp
      refine ⟨sep p.1 p.2 (z p) (.inl (mode_bounds ha).1)
        (point_lim ha (hx p hp).2) (point_lim hb (hy p hp).2),?_⟩
      have ew := waves_est hn (near p hp)
      have dw := mul_le_mul_of_nonneg_left (hl p hp).1 (abs_nonneg (mix a b p - z p))
      unfold f
      rw [abs_mul,abs_of_pos hu,le_div_iff₀ hL]
      have he : |mix a b p - z p| * L ≤ 2 := dw.trans ew
      linarith only [mul_le_mul_of_nonneg_left he hu.le]
    have apart (p : ℤ × ℤ) (hp : p ∈ s) (q : ℤ × ℤ) (hq : q ∈ s) (hne : p ≠ q) :
        1 ≤ |f p - f q| := by
      obtain ⟨pa,pb⟩ := modes_mem p hp
      obtain ⟨qa,qb⟩ := modes_mem q hq
      have ne : p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by
        by_contra! eh
        exact hne (Prod.ext (sub_eq_zero.mp eh.1) (sub_eq_zero.mp eh.2))
      rw [show f p - f q =
          U * (((p.1-q.1:ℤ):ℝ)*a + ((p.2-q.2:ℤ):ℝ)*b - ((z p-z q:ℤ):ℝ)) by
            unfold f mix; push_cast; ring]
      exact sep _ _ _ ne (pair_lim pa qa (hx p hp).2 (hx q hq).2)
        (pair_lim pb qb (hy p hp).2 (hy q hq).2)
    have count := spaced_card s f (by positivity : 0 ≤ 2*U/L) point apart
    have term (p : ℤ × ℤ) (hp : p ∈ s) : mass m n x y p ≤ 2*L/(X*Y) := by
      obtain ⟨ha,hb⟩ := modes_mem p hp
      have e1 := (mul_le_mul_of_nonneg_left (hx p hp).1 (norm_nonneg _)).trans (weight_bound hm ha x)
      have e2 := (mul_le_mul_of_nonneg_left (hy p hp).1 (norm_nonneg _)).trans (weight_bound hm hb y)
      have e3 : ‖waves n (mix x y p)‖ ≤ 2*L := by linarith [(hl p hp).2]
      unfold mass
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (‖weight m x p.1‖*X)*(‖weight m y p.2‖*Y)*‖waves n (mix x y p)‖ := by ring
        _ ≤ 1*1*(2*L) := by gcongr
        _ = _ := by ring
    refine (sum_le_sum term).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 2*L/(X*Y))).trans_eq ?_
    unfold U
    field_simp
    ring

  have mix_error {m n : ℕ} {a b x y : ℝ}
      (hx : m*|a-x| * n ≤ 1/16) (hy : m*|b-y| * n ≤ 1/16)
      (p : ℤ × ℤ) (hp : p ∈ modes m ×ˢ modes m) :
      |mix a b p - mix x y p| * n ≤ 1/4 := by
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have e : mix a b p - mix x y p = p.1*(a-x) + p.2*(b-y) := by unfold mix; ring
    have h1 : |(p.1:ℝ)| ≤ m := by linarith [(mode_lim hs).1,(mode_lim hs).2]
    have h2 : |(p.2:ℝ)| ≤ m := by linarith [(mode_lim ht).1,(mode_lim ht).2]
    rw [e]
    calc
      _ ≤ (|p.1*(a-x)| + |p.2*(b-y)|) * n := by gcongr; exact abs_add_le _ _
      _ ≤ (m*|a-x| + m*|b-y|) * n := by rw [abs_mul,abs_mul];gcongr
      _ ≤ 1/4 := by linarith

  have hm := hn.trans hnm
  refine (mass_sum hm A B n).trans ?_
  have bounds (h : ℤ) (hh : h ∈ modes m) : 1 ≤ |(h:ℝ)| ∧ |(h:ℝ)| ≤ 2^K :=
    ⟨(mode_lim hh).1, by linarith [(mode_lim hh).1,(mode_lim hh).2]⟩
  rw [show ((K:ℝ)+1)^3 * (256*D) =
    ((K:ℝ)+1)*(((K:ℝ)+1)*(((K:ℝ)+1)*(256*D))) by ring]
  apply collect _ (fun p : ℤ × ℤ => |(p.1:ℝ)|) _ (fun p hp => bounds _ (mem_product.mp hp).1)
  intro X hX s hs sx
  apply collect _ (fun p : ℤ × ℤ => |(p.2:ℝ)|) _ (fun p hp => bounds _ (mem_product.mp (hs hp)).2)
  intro Y hY t ht ty
  apply collect _ (fun p => 1+‖waves n (mix x y p)‖)
  · intro p _
    have : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
    exact ⟨by simp, by linarith [waves_le (mix x y p) n]⟩
  intro L hL u hu ul
  have sub : u ⊆ modes m ×ˢ modes m := hu.trans (ht.trans hs)
  exact box_mass hn hm hD hX hY hL guard u sub (fun p hp => sx p (ht (hu hp)))
    (fun p hp => ty p (hu hp)) ul (fun p hp => mix_error hx hy p (sub hp))

-- The margin to the nearest integer exceeds the perturbation at every positive index.
lemma rational_match {n m : ℕ} {a : ℝ} {A : ℤ}
    (hn : 0 < n) (hnm : n < m)
    (hA : |(m:ℝ)*a-A| < 1/(16*(n:ℝ)))
    (sep : ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ, 2/(16*(n:ℝ)) ≤ |i*a-z|) :
    let x := (A:ℝ)/m
    let d (t : ℝ) (i : ℕ) := Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    m*|a-x| * n ≤ 1/16 ∧ |a-x| * n ≤ 1/16 ∧
    ∀ i < n, d a i = d x i + (a-x) := by
  intro x d
  have hp : (0:ℝ) < n := by positivity
  have hm : (0:ℝ) < m := by exact_mod_cast hn.trans hnm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hn.trans hnm
  have e : (m:ℝ) * |a-x| < 1/(16*(n:ℝ)) := by
    have aux : (m:ℝ) * (a-x) = m*a-A := by unfold x; field_simp
    rw [← aux, abs_mul, abs_of_pos hm] at hA
    exact hA
  have h2 : (m:ℝ)*|a-x| * n ≤ 1/16 := by
    rw [lt_div_iff₀ (by positivity)] at e
    linarith
  refine ⟨h2,(mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) h1) hp.le).trans h2,?_⟩
  have floors (j : ℕ) (hj : j ≤ n) : ⌊j*x⌋ = ⌊j*a⌋ := by
    by_cases h0 : j = 0
    · simp [h0]
    have h' : (j:ℝ) ≤ m := by exact_mod_cast hj.trans hnm.le
    have h : |j*a - j*x| < 1/(16*(n:ℝ)) := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right h' (abs_nonneg _)).trans_lt e
    have hl := sep j (Nat.pos_of_ne_zero h0) hj ⌊j*a⌋
    have hu := sep j (Nat.pos_of_ne_zero h0) hj (⌊j*a⌋+1)
    rw [abs_of_nonneg (Int.fract_nonneg _)] at hl
    rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at hu
    rw [abs_lt] at h
    rw [Int.floor_eq_iff]
    have de : 1/(16*(n:ℝ)) ≤ 2/(16*(n:ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    constructor <;> linarith
  intro i hi
  unfold d Int.fract
  rw [floors _ hi, floors i hi.le]
  push_cast
  ring

lemma transfer_grid {n : ℕ} {a b x y : ℝ}
    (ha : |a-x| * n ≤ 1/16) (hb : |b-y| * n ≤ 1/16) :
    let d (t : ℝ) (i : ℕ) := Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    (∀ i < n, d a i = d x i + (a-x)) →
    (∀ i < n, d b i = d y i + (b-y)) →
    |∑ i ∈ range n, d a i * d b i| ≤ |∑ i ∈ range n, d x i * d y i| + 1 := by
  intro d ea eb
  have le (t : ℝ) (i : ℕ) : |d t i| ≤ 1 := by
    unfold d
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg ((i:ℝ)*t),Int.fract_lt_one ((i:ℝ)*t),
      Int.fract_nonneg ((i+1:ℕ)*t),Int.fract_lt_one ((i+1:ℕ)*t)]
  have point (i : ℕ) (hi : i ∈ range n) :
      |d a i*d b i-d x i*d y i| ≤ |a-x|+|b-y| := by
    rw [show d a i*d b i-d x i*d y i = (a-x)*d b i + d x i*(b-y) by
      rw [ea _ (mem_range.mp hi),eb _ (mem_range.mp hi)]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (le _ _))
      (mul_le_of_le_one_left (abs_nonneg _) (le _ _))
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum point)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  linarith [abs_sub_abs_le_abs_sub (∑ i ∈ range n, d a i * d b i)
    (∑ i ∈ range n, d x i * d y i)]

lemma endpoint_size (r : ℕ) (hr : 0 < r) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    let q := sInf {j : ℕ | 0 < j ∧
      (∃ h : ℤ, |j*a-h| < 1 / (16*(r:ℝ)^2)) ∧
      (∃ k : ℤ, |j*b-k| < 1 / (16*(r:ℝ)^2))}
    0 < r*q ∧ r*q ≤ 256*r^5 := by
  intro a b q
  have hq : 0 < q := (first_return r hr).2.2.1
  have hq' : q ≤ (16*r^2)*(16*r^2) := (first_return r hr).2.1
  exact ⟨Nat.mul_pos hr hq,(Nat.mul_le_mul_left r hq').trans_eq (by ring)⟩

lemma size_at_scale {s r n m : ℕ} (hs : 4 ≤ s) (hr : r < 4^(s+1))
    (hn : n ≤ 256*r^5) (hm : m ≤ (16*n)*(16*n)) :
    2*(m:ℝ) ≤ ((2:ℝ)^s)^32 ∧ (m:ℝ) ≤ 2^(32*s) := by
  have e : 2*m ≤ 2^(32*s) := by
    calc
      2*m ≤ 2*((16*n)*(16*n)) := by gcongr
      _ ≤ 2*((16*(256*(4^(s+1))^5))*(16*(256*(4^(s+1))^5))) := by
        have h : n ≤ 256*(4^(s+1))^5 := hn.trans (by gcongr)
        gcongr
      _ = 2^(45+20*s) := by
        rw [pow_succ (4:ℕ),show (4:ℕ)^s = ((2:ℕ)^s)^2 by
          rw [← pow_mul, Nat.mul_comm s 2, pow_mul];norm_num,
          pow_add (2:ℕ) 45, Nat.mul_comm 20 s, pow_mul (2:ℕ) s 20]
        ring
      _ ≤ 2^(32*s) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul, Nat.mul_comm s 32]
  exact ⟨by exact_mod_cast e,by exact_mod_cast (show m ≤ 2^(32*s) by omega)⟩

lemma vanishes (C : ℝ) (hc : 8 ≤ C) :
    ∃ B : ℕ, ∀ s : ℕ, B ≤ s →
      ((↑(32*s:ℕ):ℝ)+1)^3 * (256*(C*2^s)) + 1 ≤ (4:ℝ)^s/3 := by
  let M := 3*(33^3*256*C+1)
  have hM : 0 < M := by unfold M; linarith
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (h.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/M)))
  refine ⟨max B 1,?_⟩
  intro s hs
  have h1 : (1:ℝ) ≤ s := by exact_mod_cast (le_max_right B 1).trans hs
  have e : (s:ℝ)^3*(1/2)^s < 1/M := hB s ((le_max_left B 1).trans hs)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) hM,one_mul] at e
  have h2 : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have h3 : (1:ℝ) ≤ (s:ℝ)^3 := one_le_pow₀ h1
  have h4 := one_le_mul_of_one_le_of_one_le h3 h2
  have hc' : 0 < C := by linarith
  push_cast
  calc
    _ ≤ (33*(s:ℝ))^3 * (256*(C*2^s)) + (s:ℝ)^3*2^s := by gcongr;linarith
    _ = ((s:ℝ)^3*M)*2^s/3 := by unfold M; ring
    _ ≤ (2:ℝ)^s*2^s/3 := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

lemma quadratic_spacing {d : ℕ} (hi : Irrational (√(d:ℝ)))
    (hd : 0 < √(d:ℝ)) (hd' : √(d:ℝ) ≤ 2) :
    ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*(1/√(d:ℝ))-z| := by
  intro n hn i hp hl z
  exact le_of_not_gt fun h => hl.not_gt (obstruct hi hd hd' hp hn h)

/- The estimates work on the full range up to the bound for the endpoint. -/
set_option maxHeartbeats 1700000 in
lemma uniform_tail (h1 : H1) (h2 : H2) :
    let a : ℝ := 1/√2
    let b : ℝ := 1/√3
    let d (t : ℝ) (i : ℕ) := Int.fract ((i+1:ℕ)*t) - Int.fract (i*t)
    ∃ B : ℕ, ∀ r : ℕ, B ≤ r → ∀ n : ℕ, 0 < n → n ≤ 256*r^5 →
      |∑ i ∈ range n, d a i*d b i| ≤ (r:ℝ)/3 := by
  intro a b d
  have sa : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*a-z| := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (2:ℕ) by decide +kernel)
    simpa [a] using quadratic_spacing hi (by positivity) (by norm_num)
  have sb : ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ n → ∀ z : ℤ,
      2/(16*(n:ℝ)) ≤ |i*b-z| := by
    have hi := irrational_sqrt_natCast_iff.mpr (show ¬IsSquare (3:ℕ) by decide +kernel)
    simpa [b] using quadratic_spacing hi (by positivity)
      (by norm_num; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  obtain ⟨C,hc,hforms⟩ := mixed_bound h1 h2
  obtain ⟨B,he⟩ := vanishes C hc
  refine ⟨4^(max 4 B),?_⟩
  intro r hr n hn hnr
  let s := Nat.log 4 r
  have h4 : max 4 B ≤ s := Nat.le_log_of_pow_le (by decide) hr
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by positivity) hr).ne'
  have hsr : (4:ℝ)^s ≤ r := by exact_mod_cast Nat.pow_log_le_self 4 hr0
  have hrs : r < 4^(s+1) := Nat.lt_pow_succ_log_self (by decide) r
  obtain ⟨m,hnm,hm,⟨u,hu⟩,⟨v,hv⟩⟩ := joint_large n hn
  obtain ⟨hmt,hmK⟩ := size_at_scale ((le_max_left _ _).trans h4) hrs hnr hm
  have ht : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have ht' := lt_of_lt_of_le zero_lt_one ht
  have guard := all_forms hc ht hmt (hforms _ ht') sa sb
  obtain ⟨ea,fa,ga⟩ := rational_match hn hnm hu (sa n hn)
  obtain ⟨eb,fb,gb⟩ := rational_match hn hnm hv (sb n hn)
  have hC : 0 < C := by linarith
  have eg := grid_bound hn hnm hmK (mul_pos hC ht') guard u v ea eb
  refine (transfer_grid fa fb ga gb).trans ((add_le_add eg (le_refl (1:ℝ))).trans ?_)
  refine (he s ((le_max_right _ _).trans h4)).trans ?_
  exact div_le_div_of_nonneg_right hsr (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2
  obtain ⟨B,hB⟩ := uniform_tail h1 h2
  unfold OMA.R_oeis_a346308_R2_H3_R1_H2_R1.H3
  intro a b Q X d T
  refine ⟨max 1 B,?_⟩
  intro r hr
  have hp : 0 < r := (le_max_left 1 B).trans hr
  have hq : 0 < r * Q r ∧ r * Q r ≤ 256*r^5 := endpoint_size r hp
  have H : |T (r * Q r)| ≤ (r:ℝ)/3 :=
    hB r ((le_max_right 1 B).trans hr) _ hq.1 hq.2
  rw [abs_div,abs_of_pos (by positivity : 0 < (r:ℝ)),div_le_iff₀ (by positivity)]
  linarith

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H3_R1
