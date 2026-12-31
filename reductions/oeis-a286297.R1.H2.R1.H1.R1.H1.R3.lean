import OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1

-- Reduction oeis-a286297.R1.H2.R1.H1.R1.H1.R3 of the zero-label step
-- Credit: @Magicalliuning
-- Liuning Peng with Antigravity (Gemini)

/-!
# A complementary-count reduction for the zero-label estimate

For value zero, list the unique mark on each ray i = row + column at row r i.
At each cutoff t, write:
- L(t)   = #{i < t : i ≤ r i}                 (nonpositive-column inputs < t),
- R(t)   = #{i < t : r i < i}                 (positive-column inputs < t),
- L_Y(t) = #{i < t : i ≤ r i ∧ 2*r i - i < t} (nonpositive-column y-labels < t).

Since L(t) + R(t) = t and every opposite label y = 2*r i - i occurs uniquely,
the integer discrepancy L_Y(t) - R(t) also equals L(t) + L_Y(t) - t and
L(t) - R_Y(t), where R_Y(t) counts positive-column zeros with y < t.

We reduce the zero-label goal H1 of LRC07's reduction to two one-sided
logarithmic bounds on L_Y(t) - R(t) with slope 1/10 in base-4 log:
- H1: 10 * L_Y(t) ≤ 10 * R(t) + 10 * C + Nat.log 4 t,
- H2: 10 * R(t) ≤ 10 * L_Y(t) + 10 * C + Nat.log 4 t.

Both hypotheses remain OPEN. They mention neither positive column numbers,
nor record columns, nor blocker counts, nor √2. In fact they imply the
two-sided count bound |L(t) - t / √2| ≤ O(C + log₄ t) by a direct strong
induction on t using the contraction factor √2 - 1 < 1 (similar in spirit to
Proposition 3.4 of Boon Suan Ho, Greedy queens and the golden ratio,
arXiv:2609.31336v2). Since √2 / (10 * (2 - √2)) = (√2 + 1) / 10 < 1/4,
the target zero-label bound follows immediately.

In an exploratory calculation over 150,000,000 rays, L_Y(t) - R(t) stayed in
[-1, 3]. This finite computation does not prove either hypothesis.
No pending file is imported.
-/
namespace OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R3
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

/-- Upper bound on nonpositive-column opposite labels minus positive-column inputs below t. -/
def H1 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
  ∃ C : ℕ, ∀ t : ℕ,
    10 * ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card ≤
    10 * ((range t).filter (fun i => r i < i)).card + 10 * C + Nat.log 4 t

/-- Lower bound on nonpositive-column opposite labels minus positive-column inputs below t. -/
def H2 : Prop := ∀ r : ℕ → ℕ, (∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) →
  ∃ C : ℕ, ∀ t : ℕ,
    10 * ((range t).filter (fun i => r i < i)).card ≤
    10 * ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card + 10 * C + Nat.log 4 t

lemma opposite_rows (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) :
    Function.Surjective (fun i => 2*r i-i) := by
  intro y
  obtain ⟨t,ht,e⟩ := right_ray_surjective (fun t q => a (t*t+(2*t-q)))
    right_unique right_previous blank_rows y 0
  have he := actual_left_injective (hr (2*t-y)).1 (by omega : 2*t-y ≤ 2*t)
    ((hr (2*t-y)).2.trans e.symm)
  exact ⟨2*t-y,by dsimp; omega⟩

lemma zero_lists (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i) :
    (∀ i, i ≤ r i → ∃ j, u j=i) ∧
    ∀ j, ((range (u j)).filter (fun i => i ≤ r i)).card = j := by
  have all (i : ℕ) (hi : i ≤ r i) : ∃ j, u j=i := by
    have := he (r i-i)
    exact ⟨r i-i,projection_inj_Y r hr _ _ (Or.inl (by omega))⟩
  refine ⟨all,fun j => ?_⟩
  have eq : ((range (u j)).filter (fun i => i ≤ r i)) = (range j).image u := by
    ext i
    constructor
    · intro hi
      obtain ⟨him,hp⟩ := mem_filter.mp hi
      obtain ⟨k,rfl⟩ := all i hp
      exact mem_image.mpr ⟨k,mem_range.mpr (hu.lt_iff_lt.mp (mem_range.mp him)),rfl⟩
    intro hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (hu (mem_range.mp hk)),by rw [he]; omega⟩
  rw [eq,card_image_of_injective _ hu.injective,card_range]

lemma card_L_add_card_R (r : ℕ → ℕ) (t : ℕ) :
    ((range t).filter (fun i => i ≤ r i)).card +
    ((range t).filter (fun i => r i < i)).card = t := by
  have hsub : (range t).filter (fun i => i ≤ r i) ⊆ range t := filter_subset _ _
  have hsdiff : range t \ (range t).filter (fun i => i ≤ r i) =
      (range t).filter (fun i => r i < i) := by
    ext i
    simp only [mem_sdiff, mem_filter, mem_range]
    omega
  have h := card_sdiff_add_card_eq_card hsub
  rw [hsdiff, card_range] at h
  omega

/-- L_Y(t) - R(t) equals L(t) - R_Y(t), where R_Y(t) counts positive-column zeros with y < t. -/
theorem left_minus_rightY (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) (t : ℕ) :
    (((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card : ℤ) -
      (((range t).filter (fun i => r i < i)).card : ℤ) =
    (((range t).filter (fun i => i ≤ r i)).card : ℤ) -
      (((range t).filter (fun y => ∃ i, r i < i ∧ 2*r i - i = y)).card : ℤ) := by
  have hpart : ((range t).filter (fun y => ∃ i, i ≤ r i ∧ 2*r i - i = y)).card +
      ((range t).filter (fun y => ∃ i, r i < i ∧ 2*r i - i = y)).card = t := by
    have hsub : (range t).filter (fun y => ∃ i, i ≤ r i ∧ 2*r i - i = y) ⊆ range t :=
      filter_subset _ _
    have hsdiff : range t \ (range t).filter (fun y => ∃ i, i ≤ r i ∧ 2*r i - i = y) =
        (range t).filter (fun y => ∃ i, r i < i ∧ 2*r i - i = y) := by
      ext y
      simp only [mem_sdiff, mem_filter, mem_range]
      constructor
      · rintro ⟨hy, hno⟩
        obtain ⟨i,hi⟩ := opposite_rows r hr y
        exact ⟨hy,i,lt_of_not_ge (fun hle => hno ⟨hy,i,hle,hi⟩),hi⟩
      · rintro ⟨hy,i,hlt,hi⟩
        refine ⟨hy, fun ⟨_,k,hle,hk⟩ => ?_⟩
        have := (hr k).1; have := (hr i).1
        have e : k = i := projection_inj_Y r hr k i (Or.inr (by omega))
        omega
    have h := card_sdiff_add_card_eq_card hsub
    rw [hsdiff, card_range] at h
    omega
  have himg : ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).image (fun i => 2*r i - i) =
      (range t).filter (fun y => ∃ i, i ≤ r i ∧ 2*r i - i = y) := by
    ext y
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨i,⟨_,hle,hy⟩,rfl⟩
      exact ⟨hy,i,hle,rfl⟩
    · rintro ⟨hy,i,hle,rfl⟩
      exact ⟨i,⟨by omega,hle,hy⟩,rfl⟩
  have hcardY : ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card =
      ((range t).filter (fun y => ∃ i, i ≤ r i ∧ 2*r i - i = y)).card := by
    rw [← himg, card_image_of_injOn]
    intro i _ j _ e
    have := (hr i).1; have := (hr j).1
    exact projection_inj_Y r hr i j (Or.inr (by dsimp at e; omega))
  have hLR := card_L_add_card_R r t
  omega

lemma leftY_bracket (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (u : ℕ → ℕ) (hu : StrictMono u) (he : ∀ i, r (u i)=u i+i) (t : ℕ) :
    let j := ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card
    (∀ k < j, u k + 2*k < t) ∧ t ≤ u j + 2*j := by
  intro j
  have hall := (zero_lists r hr u hu he).1
  have hf : StrictMono (fun k => u k + 2*k) := fun a b hab => by
    dsimp only; have := hu hab; omega
  have hmem (i : ℕ) : i ∈ (range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t) ↔
      ∃ k, u k = i ∧ u k + 2*k < t := by
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_,hp,hy⟩
      obtain ⟨k,rfl⟩ := hall i hp
      have := he k
      exact ⟨k,rfl,by omega⟩
    · rintro ⟨k,rfl,hy⟩
      have := he k
      exact ⟨by omega,by omega,by omega⟩
  constructor
  · intro k hk
    by_contra! hle
    have hsub : (range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t) ⊆ (range k).image u := by
      intro i hi
      obtain ⟨m,rfl,hm⟩ := (hmem i).mp hi
      have hmk : m < k := hf.lt_iff_lt.mp (lt_of_lt_of_le hm hle)
      exact mem_image.mpr ⟨m,mem_range.mpr hmk,rfl⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hu.injective, card_range] at hc
    change j ≤ k at hc
    omega
  · by_contra! hlt
    have hsub : (range (j+1)).image u ⊆ (range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t) := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact (hmem (u k)).mpr ⟨k,rfl,lt_of_le_of_lt (hf.monotone hkj) hlt⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hu.injective, card_range] at hc
    change j + 1 ≤ j at hc
    omega

/-- Two-sided √2-count bound derived directly from the complementary-count hypotheses. -/
theorem count_two_sided (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (C : ℕ)
    (h1 : ∀ t : ℕ, 10 * ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card ≤
      10 * ((range t).filter (fun i => r i < i)).card + 10 * C + Nat.log 4 t)
    (h2 : ∀ t : ℕ, 10 * ((range t).filter (fun i => r i < i)).card ≤
      10 * ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card + 10 * C + Nat.log 4 t)
    (t : ℕ) :
    -Real.sqrt 2 * (((C : ℝ) + (Nat.log 4 t : ℝ) / 10 + 1) / (2 - Real.sqrt 2)) ≤
      Real.sqrt 2 * (((range t).filter (fun i => i ≤ r i)).card : ℝ) - (t : ℝ) ∧
    Real.sqrt 2 * (((range t).filter (fun i => i ≤ r i)).card : ℝ) - (t : ℝ) ≤
      Real.sqrt 2 * (((C : ℝ) + (Nat.log 4 t : ℝ) / 10 + 1) / (2 - Real.sqrt 2)) := by
  obtain ⟨u,hu,he⟩ := nonpositive_Q r hr
  obtain ⟨hall,hLu⟩ := zero_lists r hr u hu he
  let s := Real.sqrt 2
  let E : ℕ → ℝ := fun n => (C : ℝ) + (Nat.log 4 n : ℝ) / 10
  let B : ℕ → ℝ := fun n => (E n + 1) / (2 - s)
  let L : ℕ → ℕ := fun n => ((range n).filter (fun i => i ≤ r i)).card
  change -s * B t ≤ s * (L t : ℝ) - (t : ℝ) ∧ s * (L t : ℝ) - (t : ℝ) ≤ s * B t
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (7:ℝ)/5 < s := sqrt_bounds_Q.1
  have hs_hi : s < 3/2 := sqrt_bounds_Q.2
  have hs_pos : (0:ℝ) < s := by linarith
  have h2s_pos : (0:ℝ) < 2 - s := by linarith
  have hE_nn (n : ℕ) : (0:ℝ) ≤ E n := by dsimp [E]; positivity
  have hB_mono {m n : ℕ} (h : m ≤ n) : B m ≤ B n := by
    have hlog : (Nat.log 4 m : ℝ) ≤ (Nat.log 4 n : ℝ) := by
      exact_mod_cast Nat.log_mono_right h
    dsimp [B, E]
    exact div_le_div_of_nonneg_right (by linarith) h2s_pos.le
  have hB_rec (n : ℕ) : (s - 1) * B n + E n + 1 = B n := by
    dsimp [B]
    have hne : (2 : ℝ) - s ≠ 0 := h2s_pos.ne'
    field_simp [hne]
    ring
  have hB_32 (n : ℕ) : (3:ℝ)/2 * E n ≤ B n := by
    dsimp [B]
    rw [le_div_iff₀ h2s_pos]
    nlinarith [hE_nn n, hs_lo]
  have hB_E (n : ℕ) : E n ≤ B n := by linarith [hE_nn n, hB_32 n]
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let j := ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card
    have hLR := card_L_add_card_R r t
    have hsum_hi : (L t : ℝ) + (j : ℝ) ≤ (t : ℝ) + E t := by
      have hn : 10 * (L t + j) ≤ 10 * t + 10 * C + Nat.log 4 t := by
        have := h1 t; change 10 * j ≤ _ at this; change L t + _ = t at hLR; omega
      have hr' : (10:ℝ) * ((L t : ℝ) + (j : ℝ)) ≤ 10 * (t : ℝ) + 10 * (C : ℝ) + (Nat.log 4 t : ℝ) := by
        exact_mod_cast hn
      dsimp [E]; linarith
    have hsum_lo : (t : ℝ) ≤ (L t : ℝ) + (j : ℝ) + E t := by
      have hn : 10 * t ≤ 10 * (L t + j) + 10 * C + Nat.log 4 t := by
        have := h2 t; change 10 * _ ≤ 10 * j + 10 * C + Nat.log 4 t at this
        change L t + _ = t at hLR; omega
      have hr' : (10:ℝ) * (t : ℝ) ≤ 10 * ((L t : ℝ) + (j : ℝ)) + 10 * (C : ℝ) + (Nat.log 4 t : ℝ) := by
        exact_mod_cast hn
      dsimp [E]; linarith
    obtain ⟨hbelow,habove⟩ := leftY_bracket r hr u hu he t
    change ∀ k < j, u k + 2*k < t at hbelow
    change t ≤ u j + 2*j at habove
    constructor
    · -- Lower bound: -s * B t ≤ s * L t - t
      cases hj : j with
      | zero =>
        rw [hj, Nat.cast_zero, add_zero] at hsum_lo
        nlinarith [hB_E t, hs_pos, hs_lo, Nat.cast_nonneg (α := ℝ) t]
      | succ k =>
        have hk : u k + 2*k < t := hbelow k (by omega)
        have hlt : u k < t := by omega
        have hih := (ih (u k) hlt).2
        rw [show L (u k) = k from hLu k] at hih
        have huk_lo : s * (k : ℝ) - s * B t ≤ (u k : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left (hB_mono hlt.le) hs_pos.le]
        have htk : (u k : ℝ) + 2 * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hk.le
        have hjt : (j : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hj
        have hstep1 : (s + 2) * (j : ℝ) - (s + 2) - s * B t ≤ (t : ℝ) := by
          rw [hjt]; linarith
        have hmul := mul_le_mul_of_nonneg_left hstep1 (show (0:ℝ) ≤ s - 1 by linarith)
        have hmul' : s * (j : ℝ) - s - (2 - s) * B t ≤ (s - 1) * (t : ℝ) := by
          linear_combination hmul - ((j : ℝ) - 1 - B t) * hs
        have hrec : (2 - s) * B t + s * E t + s = s * B t := by
          linear_combination s * hB_rec t - B t * hs
        nlinarith only [hmul', hrec, hsum_lo, hs_pos]
    · -- Upper bound: s * L t - t ≤ s * B t
      by_cases htu : t ≤ u j
      · have hLj : L t ≤ j := by
          have hsub : (range t).filter (fun i => i ≤ r i) ⊆ (range j).image u := by
            intro i hi
            obtain ⟨hit,hp⟩ := mem_filter.mp hi
            obtain ⟨k,rfl⟩ := hall i hp
            have hkj : k < j := hu.lt_iff_lt.mp (lt_of_lt_of_le (mem_range.mp hit) htu)
            exact mem_image.mpr ⟨k,mem_range.mpr hkj,rfl⟩
          have hc := card_le_card hsub
          rwa [card_image_of_injective _ hu.injective, card_range] at hc
        have hLjr : (L t : ℝ) ≤ (j : ℝ) := by exact_mod_cast hLj
        have h2L : 2 * (L t : ℝ) ≤ (t : ℝ) + 3 * E t := by linarith
        nlinarith only [h2L, hB_32 t, hs_pos, hs_hi, Nat.cast_nonneg (α := ℝ) t]
      · push Not at htu
        have hih := (ih (u j) htu).1
        rw [show L (u j) = j from hLu j] at hih
        have huj_hi : (u j : ℝ) ≤ s * (j : ℝ) + s * B t := by
          linarith [mul_le_mul_of_nonneg_left (hB_mono htu.le) hs_pos.le]
        have htj : (t : ℝ) ≤ (u j : ℝ) + 2 * (j : ℝ) := by exact_mod_cast habove
        have hstep1 : (t : ℝ) ≤ (s + 2) * (j : ℝ) + s * B t := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep1 (show (0:ℝ) ≤ s - 1 by linarith)
        have hmul' : (s - 1) * (t : ℝ) ≤ s * (j : ℝ) + (2 - s) * B t := by
          linear_combination hmul + ((j : ℝ) + B t) * hs
        have hrec : (2 - s) * B t + s * E t = s * B t - s := by
          linear_combination s * hB_rec t - B t * hs
        nlinarith only [hmul', hrec, hsum_hi, hs_pos]

/-- Main reduction: the two one-sided complementary-count bounds imply LRC07's H1. -/
theorem main : H1 → H2 → OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  choose r hr using fun i => actual_left_rays i 0
  obtain ⟨C1, hc1⟩ := h1 r hr
  obtain ⟨C2, hc2⟩ := h2 r hr
  let C := max C1 C2
  have hc1' (t : ℕ) : 10 * ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card ≤
      10 * ((range t).filter (fun i => r i < i)).card + 10 * C + Nat.log 4 t :=
    (hc1 t).trans (by have := le_max_left C1 C2; omega)
  have hc2' (t : ℕ) : 10 * ((range t).filter (fun i => r i < i)).card ≤
      10 * ((range t).filter (fun i => i ≤ r i ∧ 2*r i - i < t)).card + 10 * C + Nat.log 4 t :=
    (hc2 t).trans (by have := le_max_right C1 C2; omega)
  obtain ⟨u,hu,he⟩ := nonpositive_Q r hr
  obtain ⟨_,hLu⟩ := zero_lists r hr u hu he
  let s := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_hi : s < 3/2 := sqrt_bounds_Q.2
  have hs_pos : (0:ℝ) < s := by have := sqrt_bounds_Q.1; linarith
  have h2s_pos : (0:ℝ) < 2 - s := by linarith
  let K : ℝ := (s + 1) * ((C : ℝ) + 1) + 1
  refine ⟨K, by dsimp [K]; positivity, fun j s' hv => ?_⟩
  rw [OMA.R_oeis_a286297_R1_H2_R1_H1_R1.label_cell] at hv
  have hn := actual_left_injective (hr s').1 (by omega : s' ≤ 2*(s'+j)) ((hr s').2.trans hv.symm)
  have heq : u j = s' := projection_inj_Y r hr _ _ (Or.inl (by have := he j; omega))
  subst s'
  change s * (j : ℝ) ≤ (u j : ℝ) + K + (Nat.log 4 j : ℝ) / 4
  by_cases hj : j = 0
  · subst hj
    simp only [Nat.cast_zero, mul_zero, Nat.log_zero_right, zero_div, add_zero]
    dsimp [K]; positivity
  by_cases hbig : 4 * j ≤ u j
  · have hbr : (4:ℝ) * j ≤ (u j : ℝ) := by exact_mod_cast hbig
    have hKnn : (0:ℝ) ≤ K := by dsimp [K]; positivity
    have hlnn : (0:ℝ) ≤ (Nat.log 4 j : ℝ) / 4 := by positivity
    nlinarith [hs_hi, Nat.cast_nonneg (α := ℝ) j]
  push Not at hbig
  have hlog : Nat.log 4 (u j) ≤ Nat.log 4 j + 1 := by
    calc Nat.log 4 (u j) ≤ Nat.log 4 (j * 4) := Nat.log_mono_right (by omega)
    _ = Nat.log 4 j + 1 := Nat.log_mul_base (by norm_num : 1 < 4) hj
  have hlogr : (Nat.log 4 (u j) : ℝ) ≤ (Nat.log 4 j : ℝ) + 1 := by exact_mod_cast hlog
  have hcnt := (count_two_sided r hr C hc1' hc2' (u j)).2
  rw [hLu j] at hcnt
  have hrat : s / (2 - s) = s + 1 := by
    have hne : (2:ℝ) - s ≠ 0 := h2s_pos.ne'
    field_simp [hne]
    nlinarith only [hs]
  have hrw : s * (((C : ℝ) + (Nat.log 4 (u j) : ℝ) / 10 + 1) / (2 - s)) =
      (s + 1) * ((C : ℝ) + 1) + (s + 1) / 10 * (Nat.log 4 (u j) : ℝ) := by
    calc s * (((C : ℝ) + (Nat.log 4 (u j) : ℝ) / 10 + 1) / (2 - s))
        = (s / (2 - s)) * ((C : ℝ) + 1 + (Nat.log 4 (u j) : ℝ) / 10) := by ring
    _ = (s + 1) * ((C : ℝ) + 1) + (s + 1) / 10 * (Nat.log 4 (u j) : ℝ) := by rw [hrat]; ring
  have hcoeff : (s + 1) / 10 ≤ (1:ℝ) / 4 := by linarith
  have hlnn : (0:ℝ) ≤ (Nat.log 4 (u j) : ℝ) := Nat.cast_nonneg _
  change s * (j : ℝ) - (u j : ℝ) ≤ s * (((C : ℝ) + (Nat.log 4 (u j) : ℝ) / 10 + 1) / (2 - s)) at hcnt
  rw [hrw] at hcnt
  dsimp [K]
  nlinarith only [hcnt, hcoeff, hlogr, hlnn]

end OMA.R_oeis_a286297_R1_H2_R1_H1_R1_H1_R3
