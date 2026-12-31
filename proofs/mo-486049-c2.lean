import OMAStatements.S_mo_486049_c2

-- Problem: number of ways to reverse an order by adjacent swaps with single crossings (all J)
-- Upstream: open-math-agents statements/mo-486049-c2.lean (declaration OMA.S_mo_486049_c2.main)
-- Credit: @Qnia28

/-!
This is a known theorem: R. P. Stanley, On the number of reduced decompositions of elements of
Coxeter groups, European J. Combin. 5 (1984), 359-372; a bijective proof is due to P. Edelman and
C. Greene (1987). No claim is made that the result is new. The proof formalized here:

* A move at place `i` corresponds to the divided difference `∂_i` in variables `x_0, x_1, …`.
  By the nil-Coxeter relations every order reached has one function attached to it, starting from
  `x_0^(J-1) x_1^(J-2) ⋯` and ending at `1`. So if `D = ∑ ∂_i` and `l = J(J-1)/2`, then `D^l` takes
  this monomial to the number of ways (`ways_DD`).
* Let `G(t, x)` be the determinant with entries `h_{J-1+j-2i}`, where `∑ h_m z^m` is
  `exp(tz) / ((1 - x_0 z) ⋯ (1 - x_i z))`. Then `D G = dG/dt` (`DD_G`), `G(0, x)` is the monomial
  (`det_zero_eq`), and the coefficient of `t^l` in `G` is `det (1/(J-1+j-2i)!)` (`coeff_G`).
* This last determinant is a Vandermonde determinant in `0, 2, 4, …` (`det_num`).
-/

namespace OMA.Sol486
open Finset Polynomial OMA.S_mo_486049_c2

/-! ### Divided differences on functions of distinct rational variables -/

abbrev X := {x : ℕ → ℚ // Function.Injective x}

def sw (i : ℕ) (x : X) : X :=
  ⟨x.1 ∘ Equiv.swap i (i + 1), x.2.comp (Equiv.injective _)⟩

lemma sw_l (i : ℕ) (x : X) : (sw i x).1 i = x.1 (i + 1) := by simp [sw]
lemma sw_r (i : ℕ) (x : X) : (sw i x).1 (i + 1) = x.1 i := by simp [sw]
lemma sw_o {i p : ℕ} (x : X) (h1 : p ≠ i) (h2 : p ≠ i + 1) : (sw i x).1 p = x.1 p := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
lemma sw_sw (i : ℕ) (x : X) : sw i (sw i x) = x := by
  apply Subtype.ext; funext p; simp [sw]

lemma sub_ne (x : X) {p q : ℕ} (h : p ≠ q) : x.1 p - x.1 q ≠ 0 :=
  sub_ne_zero.2 (x.2.ne h)

section
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def dd (i : ℕ) (g : X → M) : X → M :=
  fun x => (x.1 i - x.1 (i + 1))⁻¹ • (g x - g (sw i x))

def DD (J : ℕ) (g : X → M) : X → M := fun x => ∑ i ∈ range (J - 1), dd i g x

lemma dd_map {N : Type*} [AddCommGroup N] [Module ℚ N] (φ : M →ₗ[ℚ] N) (i : ℕ) (g : X → M) :
    dd i (fun x => φ (g x)) = fun x => φ (dd i g x) := by
  funext x; simp [dd]

lemma DD_map {N : Type*} [AddCommGroup N] [Module ℚ N] (φ : M →ₗ[ℚ] N) (J : ℕ) (g : X → M) :
    DD J (fun x => φ (g x)) = fun x => φ (DD J g x) := by
  funext x; simp [DD, dd_map]

lemma DD_iter_map {N : Type*} [AddCommGroup N] [Module ℚ N] (φ : M →ₗ[ℚ] N) (J m : ℕ)
    (g : X → M) : (DD J)^[m] (fun x => φ (g x)) = fun x => φ ((DD J)^[m] g x) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, DD_map, ih, Function.iterate_succ_apply]
end

lemma dd_sq (i : ℕ) (g : X → ℚ) : dd i (dd i g) = 0 := by
  funext x
  have h := sub_ne x (show i ≠ i + 1 by omega)
  have h' := sub_ne x (show i + 1 ≠ i by omega)
  simp only [dd, sw_sw, sw_l, sw_r, smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

lemma dd_comm {i j : ℕ} (hij : i + 2 ≤ j) (g : X → ℚ) : dd i (dd j g) = dd j (dd i g) := by
  funext x
  have e : sw i (sw j x) = sw j (sw i x) := by
    apply Subtype.ext; funext p
    simp only [sw, Function.comp, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h := sub_ne x (show i ≠ i + 1 by omega)
  have h' := sub_ne x (show j ≠ j + 1 by omega)
  simp only [dd, smul_eq_mul, e, sw_o x (show i ≠ j by omega) (show i ≠ j + 1 by omega),
    sw_o x (show i + 1 ≠ j by omega) (show i + 1 ≠ j + 1 by omega),
    sw_o x (show j ≠ i by omega) (show j ≠ i + 1 by omega),
    sw_o x (show j + 1 ≠ i by omega) (show j + 1 ≠ i + 1 by omega)]
  ring

lemma dd_braid (i : ℕ) (g : X → ℚ) :
    dd i (dd (i + 1) (dd i g)) = dd (i + 1) (dd i (dd (i + 1) g)) := by
  funext x
  have e : sw i (sw (i + 1) (sw i x)) = sw (i + 1) (sw i (sw (i + 1) x)) := by
    apply Subtype.ext; funext p
    simp only [sw, Function.comp, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h1 := sub_ne x (show i ≠ i + 1 by omega)
  have h2 := sub_ne x (show i + 1 ≠ i + 2 by omega)
  have h3 := sub_ne x (show i ≠ i + 2 by omega)
  have h4 := sub_ne x (show i + 1 ≠ i by omega)
  have h5 := sub_ne x (show i + 2 ≠ i + 1 by omega)
  have a1 : ∀ y : X, (sw i y).1 (i + 2) = y.1 (i + 2) :=
    fun y => sw_o y (by omega) (by omega)
  have a2 : ∀ y : X, (sw (i + 1) y).1 i = y.1 i :=
    fun y => sw_o y (by omega) (by omega)
  have a3 : ∀ y : X, (sw (i + 1) y).1 (i + 2) = y.1 (i + 1) := fun y => sw_r (i + 1) y
  have a4 : ∀ y : X, (sw (i + 1) y).1 (i + 1) = y.1 (i + 2) := fun y => sw_l (i + 1) y
  simp only [dd, smul_eq_mul, show i + 1 + 1 = i + 2 from rfl, a1, a2, a3, a4, sw_l, sw_r, sw_sw, e]
  generalize x.1 i = a at *
  generalize x.1 (i + 1) = b at *
  generalize x.1 (i + 2) = c at *
  field_simp
  ring

/-! ### Words: states are functions `u`, a move exchanges two adjacent values -/

def mv (u : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := u ∘ Equiv.swap i (i + 1)

lemma mv_l (u : ℕ → ℕ) (i : ℕ) : mv u i i = u (i + 1) := by simp [mv]
lemma mv_r (u : ℕ → ℕ) (i : ℕ) : mv u i (i + 1) = u i := by simp [mv]
lemma mv_o (u : ℕ → ℕ) {i p : ℕ} (h1 : p ≠ i) (h2 : p ≠ i + 1) : mv u i p = u p := by
  simp [mv, Equiv.swap_apply_of_ne_of_ne h1 h2]
lemma mv_mv (u : ℕ → ℕ) (i : ℕ) : mv (mv u i) i = u := by funext p; simp [mv]

lemma mv_comm (w : ℕ → ℕ) {i j : ℕ} (h : i + 2 ≤ j) : mv (mv w i) j = mv (mv w j) i := by
  funext p
  simp only [mv, Function.comp, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma mv_braid (w : ℕ → ℕ) (i : ℕ) :
    mv (mv (mv w i) (i + 1)) i = mv (mv (mv w (i + 1)) i) (i + 1) := by
  funext p
  simp only [mv, Function.comp, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

inductive R (J : ℕ) (f : X → ℚ) : ℕ → (ℕ → ℕ) → (X → ℚ) → Prop
  | start : R J f 0 id f
  | step {k u g} (i : ℕ) : R J f k u g → i + 1 < J → u i < u (i + 1) →
      R J f (k + 1) (mv u i) (dd i g)

lemma R_inv {J f k u g} (h : R J f k u g) :
    Function.Injective u ∧ (∀ p, J ≤ p → u p = p) ∧ (∀ p, p < J → u p < J) := by
  induction h with
  | start => exact ⟨Function.injective_id, fun _ _ => rfl, fun _ h => h⟩
  | @step k u g i _ hi _ ih =>
    refine ⟨ih.1.comp (Equiv.injective _), fun p hp => ?_, fun p hp => ?_⟩
    · rw [mv_o u (by omega) (by omega)]; exact ih.2.1 p hp
    · by_cases h1 : p = i
      · subst h1; rw [mv_l]; exact ih.2.2 _ hi
      · by_cases h2 : p = i + 1
        · subst h2; rw [mv_r]; exact ih.2.2 _ (by omega)
        · rw [mv_o u h1 h2]; exact ih.2.2 _ hp

/-- exchange property: every descent of a reached state can be the last move -/
lemma exch {J : ℕ} {f : X → ℚ} : ∀ (k : ℕ) (u : ℕ → ℕ) (g : X → ℚ), R J f k u g →
    ∀ j, j + 1 < J → u (j + 1) < u j →
    ∃ k' r, k = k' + 1 ∧ R J f k' (mv u j) r ∧ g = dd j r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro u g h j hj hd
  cases h with
  | start => exact absurd hd (by simp)
  | @step k w g1 i h1 hi ha =>
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · rcases Nat.lt_or_ge (i + 1) j with h2 | h2
      · have hd' : w (j + 1) < w j := by
          rwa [mv_o w (by omega) (by omega), mv_o w (by omega) (by omega)] at hd
        obtain ⟨k', r, rfl, hr, rfl⟩ := IH k (by omega) w g1 h1 j hj hd'
        refine ⟨k' + 1, dd i r, rfl, ?_, dd_comm (by omega) r⟩
        have := hr.step i hi (by rwa [mv_o w (by omega) (by omega), mv_o w (by omega) (by omega)])
        rwa [← mv_comm w (by omega)] at this
      · obtain rfl : j = i + 1 := by omega
        have e1 : mv w i (i + 1) = w i := mv_r w i
        have e2 : mv w i (i + 1 + 1) = w (i + 2) := mv_o w (by omega) (by omega)
        rw [e1, e2] at hd
        obtain ⟨k', r, rfl, hr, rfl⟩ := IH k (by omega) w g1 h1 (i + 1) hj (by
          show w (i + 2) < w (i + 1); omega)
        have f1 : mv w (i + 1) i = w i := mv_o w (by omega) (by omega)
        have f2 : mv w (i + 1) (i + 1) = w (i + 2) := mv_l w (i + 1)
        have f3 : mv w (i + 1) (i + 2) = w (i + 1) := mv_r w (i + 1)
        obtain ⟨k'', s, rfl, hs, rfl⟩ := IH k' (by omega) _ r hr i hi (by rw [f1, f2]; exact hd)
        have g1 : mv (mv w (i + 1)) i i = w (i + 2) := by rw [mv_l, f2]
        have g2 : mv (mv w (i + 1)) i (i + 1) = w i := by rw [mv_r, f1]
        have g3 : mv (mv w (i + 1)) i (i + 2) = w (i + 1) := by
          rw [mv_o _ (by omega) (by omega), f3]
        have s1 := hs.step (i + 1) hj (by show _ < mv (mv w (i + 1)) i (i + 2); rw [g2, g3]; exact ha)
        have s2 := s1.step i hi (by
          rw [mv_l, mv_o _ (by omega) (by omega), g1]
          show _ < mv (mv w (i + 1)) i (i + 2); rw [g3]; omega)
        refine ⟨k'' + 1 + 1, _, rfl, ?_, dd_braid i s⟩
        rwa [← mv_braid, mv_mv] at s2
    · exact ⟨k, g1, rfl, by rwa [mv_mv], rfl⟩
    · rcases Nat.lt_or_ge (j + 1) i with h2 | h2
      · have hd' : w (j + 1) < w j := by
          rwa [mv_o w (by omega) (by omega), mv_o w (by omega) (by omega)] at hd
        obtain ⟨k', r, rfl, hr, rfl⟩ := IH k (by omega) w g1 h1 j hj hd'
        refine ⟨k' + 1, dd i r, rfl, ?_, (dd_comm (by omega) r).symm⟩
        have := hr.step i hi (by rwa [mv_o w (by omega) (by omega), mv_o w (by omega) (by omega)])
        rwa [mv_comm w (by omega)] at this
      · obtain rfl : i = j + 1 := by omega
        have e1 : mv w (j + 1) (j + 1) = w (j + 2) := mv_l w (j + 1)
        have e2 : mv w (j + 1) j = w j := mv_o w (by omega) (by omega)
        rw [e1, e2] at hd
        have ha' : w (j + 1) < w (j + 2) := ha
        obtain ⟨k', r, rfl, hr, rfl⟩ := IH k (by omega) w g1 h1 j hj (by omega)
        have f1 : mv w j j = w (j + 1) := mv_l w j
        have f2 : mv w j (j + 1) = w j := mv_r w j
        have f3 : mv w j (j + 2) = w (j + 2) := mv_o w (by omega) (by omega)
        obtain ⟨k'', s, rfl, hs, rfl⟩ := IH k' (by omega) _ r hr (j + 1) hi (by
          show mv w j (j + 2) < _; rw [f3, f2]; exact hd)
        have g1 : mv (mv w j) (j + 1) j = w (j + 1) := by rw [mv_o _ (by omega) (by omega), f1]
        have g2 : mv (mv w j) (j + 1) (j + 1) = w (j + 2) := by rw [mv_l]; exact f3
        have g3 : mv (mv w j) (j + 1) (j + 2) = w j := by
          rw [show j + 2 = j + 1 + 1 from rfl, mv_r, f2]
        have s1 := hs.step j hj (by rw [g1, g2]; exact ha')
        have s2 := s1.step (j + 1) hi (by
          show _ < mv (mv (mv w j) (j + 1)) j (j + 2)
          rw [mv_r, g1, mv_o _ (by omega) (by omega), g3]; omega)
        refine ⟨k'' + 1 + 1, _, rfl, ?_, (dd_braid j s).symm⟩
        rwa [mv_braid, mv_mv] at s2

lemma R_unique {J : ℕ} {f : X → ℚ} : ∀ (k : ℕ) (u : ℕ → ℕ) (g : X → ℚ), R J f k u g →
    ∀ k' g', R J f k' u g' → k = k' ∧ g = g' := by
  intro k
  induction k with
  | zero =>
    intro u g h k' g' h'
    cases h
    generalize hv : (id : ℕ → ℕ) = v at h'
    cases h' with
    | start => exact ⟨rfl, rfl⟩
    | @step k w g1 i h1 hi ha =>
      have a1 := mv_l w i
      have a2 := mv_r w i
      rw [← hv] at a1 a2
      simp only [id] at a1 a2
      omega
  | succ k ih =>
    intro u g h k' g' h'
    cases h with
    | @step k w g1 i h1 hi ha =>
      obtain ⟨k2, r, rfl, hr, rfl⟩ := exch k' _ g' h' i hi (by rw [mv_l, mv_r]; exact ha)
      rw [mv_mv] at hr
      obtain ⟨rfl, rfl⟩ := ih w g1 h1 k2 r hr
      exact ⟨rfl, rfl⟩

/-! ### Counting the moves -/

def W (J : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, u => if (range (J - 1)).filter (fun i => u i < u (i + 1)) = ∅ then 1 else 0
  | f + 1, u => if (range (J - 1)).filter (fun i => u i < u (i + 1)) = ∅ then 1 else
      ∑ i ∈ (range (J - 1)).filter (fun i => u i < u (i + 1)), W J f (mv u i)

lemma emp (J : ℕ) (u : ℕ → ℕ) : (range (J - 1)).filter (fun i => u i < u (i + 1)) = ∅ ↔
    ∀ i ∈ range (J - 1), ¬ u i < u (i + 1) := Finset.filter_eq_empty_iff

lemma asc_map (J : ℕ) (u : ℕ → ℕ) : ascents ((List.range J).map u) =
    (List.range (J - 1)).filter (fun i => decide (u i < u (i + 1))) := by
  unfold ascents
  rw [List.length_map, List.length_range]
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  have h1 : i < J := by omega
  have h2 : i + 1 < J := by omega
  simp [List.getD, h1, h2]

lemma swapAt_map {J : ℕ} (u : ℕ → ℕ) {i : ℕ} (hi : i + 1 < J) :
    swapAt ((List.range J).map u) i = (List.range J).map (mv u i) := by
  have h1 : i < J := by omega
  unfold swapAt
  apply List.ext_getElem
  · simp
  · intro p hp hp'
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    by_cases e1 : i + 1 = p
    · subst e1; simp [mv_r, List.getD, h1]
    · by_cases e2 : i = p
      · subst e2; simp [mv_l, List.getD, hi]
      · simp [e1, e2, mv_o u (Ne.symm e2) (Ne.symm e1)]

lemma sum_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (F : ℕ → ℕ) :
    (((List.range n).filter (fun i => decide (p i))).map F).sum =
      ∑ i ∈ (range n).filter p, F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

lemma ways_eq (J : ℕ) : ∀ (f : ℕ) (u : ℕ → ℕ), ways f ((List.range J).map u) = W J f u := by
  intro f
  have key : ∀ u : ℕ → ℕ, ascents ((List.range J).map u) = [] ↔
      (range (J - 1)).filter (fun i => u i < u (i + 1)) = ∅ := by
    intro u
    rw [emp, asc_map, List.filter_eq_nil_iff]
    simp
  induction f with
  | zero => intro u; simp only [ways, W, key]
  | succ f ih =>
    intro u
    simp only [ways, W, key]
    split_ifs with h
    · rfl
    · rw [asc_map, ← sum_filter_range]
      congr 1
      apply List.map_congr_left
      intro i hi
      have : i < J - 1 := by
        have := (List.mem_filter.1 hi).1
        simpa using this
      rw [swapAt_map u (by omega), ih]

/-- the product of the powers `x p ^ c p` for `p < J` -/
def mon (J : ℕ) (c : ℕ → ℕ) : X → ℚ := fun x => ∏ p ∈ range J, x.1 p ^ c p

lemma dd_mon {J i : ℕ} (hi : i + 1 < J) (c c' : ℕ → ℕ) (h : c i = c (i + 1) + 1)
    (h1 : c' i = c (i + 1)) (h2 : ∀ p, p ≠ i → c' p = c p) : dd i (mon J c) = mon J c' := by
  funext x
  have hs : ∀ F : ℕ → ℚ, ∏ p ∈ range J, F p =
      F i * (F (i + 1) * ∏ p ∈ ((range J).erase i).erase (i + 1), F p) := by
    intro F
    rw [Finset.mul_prod_erase _ F (by simp; omega), Finset.mul_prod_erase _ F (by simp; omega)]
  have h3 := sub_ne x (show i ≠ i + 1 by omega)
  simp only [dd, mon, smul_eq_mul]
  rw [hs, hs, hs]
  have e1 : ∏ p ∈ ((range J).erase i).erase (i + 1), (sw i x).1 p ^ c p =
      ∏ p ∈ ((range J).erase i).erase (i + 1), x.1 p ^ c p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Finset.mem_erase] at hp
    rw [sw_o x hp.2.1 hp.1]
  have e2 : ∏ p ∈ ((range J).erase i).erase (i + 1), x.1 p ^ c' p =
      ∏ p ∈ ((range J).erase i).erase (i + 1), x.1 p ^ c p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Finset.mem_erase] at hp
    rw [h2 p hp.2.1]
  rw [e1, e2, sw_l, sw_r, h, h1, h2 (i + 1) (by omega)]
  field_simp
  ring

/-- the state after the first `a` letters are reversed and letter `a` has moved to place `b` -/
def su (a b p : ℕ) : ℕ := if p < b then a - 1 - p else if p = b then a else if p ≤ a then a - p else p
def sc (J a b p : ℕ) : ℕ := if p < b then J - a else if p ≤ a then J - 1 - a else J - 1 - p

lemma path {J : ℕ} : ∀ a, a < J → ∀ d, d ≤ a →
    R J (mon J (fun p => J - 1 - p)) (a * (a - 1) / 2 + d) (su a (a - d)) (mon J (sc J a (a - d))) := by
  have row : ∀ a, a < J →
      R J (mon J (fun p => J - 1 - p)) (a * (a - 1) / 2) (su a a) (mon J (sc J a a)) →
      ∀ d, d ≤ a →
      R J (mon J (fun p => J - 1 - p)) (a * (a - 1) / 2 + d) (su a (a - d))
        (mon J (sc J a (a - d))) := by
    intro a ha h0 d
    induction d with
    | zero => intro _; exact h0
    | succ d ih =>
      intro hd
      have h := ih (by omega)
      obtain ⟨b, hb⟩ : ∃ b, a - d = b + 1 := ⟨a - d - 1, by omega⟩
      have hb' : a - (d + 1) = b := by omega
      rw [hb] at h
      rw [hb']
      have hs := h.step b (by omega) (by unfold su; split_ifs <;> omega)
      rw [dd_mon (by omega) (sc J a (b + 1)) (sc J a b)
        (by unfold sc; split_ifs <;> omega) (by unfold sc; split_ifs <;> omega)
        (by intro p hp; unfold sc; split_ifs <;> omega)] at hs
      have e : mv (su a (b + 1)) b = su a b := by
        funext p
        by_cases h1 : p = b
        · subst h1; rw [mv_l]; unfold su; split_ifs <;> omega
        · by_cases h2 : p = b + 1
          · subst h2; rw [mv_r]; unfold su; split_ifs <;> omega
          · rw [mv_o _ h1 h2]; unfold su; split_ifs <;> omega
      rw [e] at hs
      exact hs
  intro a
  induction a with
  | zero =>
    intro ha
    apply row 0 ha
    have e1 : su 0 0 = id := by funext p; unfold su; split_ifs <;> simp <;> omega
    have e2 : sc J 0 0 = fun p => J - 1 - p := by funext p; unfold sc; split_ifs <;> omega
    rw [e1, e2]
    exact R.start
  | succ a ih =>
    intro ha
    apply row (a + 1) ha
    have h := ih (by omega) a le_rfl
    have e0 : a * (a - 1) / 2 + a = (a + 1) * (a + 1 - 1) / 2 := by
      rw [Nat.add_sub_cancel]
      rcases a with _ | a
      · rfl
      · rw [Nat.add_sub_cancel, show (a + 1 + 1) * (a + 1) = (a + 1) * a + (a + 1) * 2 by ring,
          Nat.add_mul_div_right _ _ (by norm_num)]
    have e1 : su a (a - a) = su (a + 1) (a + 1) := by
      funext p; unfold su; split_ifs <;> omega
    have e2 : mon J (sc J a (a - a)) = mon J (sc J (a + 1) (a + 1)) := by
      funext x; unfold mon
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.mem_range] at hp
      congr 1; unfold sc; split_ifs <;> omega
    rw [e0, e1, e2] at h
    exact h

lemma path_end {J : ℕ} (hJ : 1 ≤ J) : R J (mon J (fun p => J - 1 - p)) (J * (J - 1) / 2)
    (fun p => if p < J then J - 1 - p else p) (fun _ => 1) := by
  have h := path (J := J) (J - 1) (by omega) (J - 1) le_rfl
  have e0 : (J - 1) * (J - 1 - 1) / 2 + (J - 1) = J * (J - 1) / 2 := by
    obtain ⟨a, rfl⟩ : ∃ a, J = a + 1 := ⟨J - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rcases a with _ | a
    · rfl
    · rw [Nat.add_sub_cancel, show (a + 1 + 1) * (a + 1) = (a + 1) * a + (a + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
  have e1 : su (J - 1) (J - 1 - (J - 1)) = fun p => if p < J then J - 1 - p else p := by
    funext p; unfold su; split_ifs <;> omega
  have e2 : mon J (sc J (J - 1) (J - 1 - (J - 1))) = fun _ => 1 := by
    funext x; unfold mon
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_range] at hp
    rw [show sc J (J - 1) (J - 1 - (J - 1)) p = 0 by unfold sc; split_ifs <;> omega, pow_zero]
  rw [e0, e1, e2] at h
  exact h

lemma terminal {J : ℕ} (hJ : 1 ≤ J) {u : ℕ → ℕ} (hu : Function.Injective u)
    (h1 : ∀ p, J ≤ p → u p = p) (h2 : ∀ p, p < J → u p < J)
    (h3 : ∀ i ∈ range (J - 1), ¬ u i < u (i + 1)) :
    u = fun p => if p < J then J - 1 - p else p := by
  have h4 : ∀ i, i + 1 < J → u (i + 1) < u i := by
    intro i hi
    have := h3 i (by rw [Finset.mem_range]; omega)
    have h5 : u i ≠ u (i + 1) := hu.ne (by omega)
    omega
  have up : ∀ p, p < J → u p + p ≤ J - 1 := by
    intro p
    induction p with
    | zero => intro h; have := h2 0 h; omega
    | succ p ih => intro h; have := ih (by omega); have := h4 p h; omega
  have dn : ∀ d, d < J → d ≤ u (J - 1 - d) := by
    intro d
    induction d with
    | zero => intro _; omega
    | succ d ih =>
      intro h
      have a := ih (by omega)
      have b := h4 (J - 1 - (d + 1)) (by omega)
      rw [show J - 1 - (d + 1) + 1 = J - 1 - d by omega] at b
      omega
  funext p
  split_ifs with h
  · have a := up p h
    have b := dn (J - 1 - p) (by omega)
    rw [show J - 1 - (J - 1 - p) = p by omega] at b
    omega
  · exact h1 p (by omega)

def pot (J : ℕ) (u : ℕ → ℕ) : ℕ := ∑ p ∈ range J, p * u p

lemma pot_mv {J i : ℕ} {u : ℕ → ℕ} (hi : i + 1 < J) (h : u i < u (i + 1)) :
    pot J (mv u i) < pot J u := by
  have hs : ∀ F : ℕ → ℕ, ∑ p ∈ range J, F p =
      F i + (F (i + 1) + ∑ p ∈ ((range J).erase i).erase (i + 1), F p) := by
    intro F
    rw [Finset.add_sum_erase _ F (by simp; omega), Finset.add_sum_erase _ F (by simp; omega)]
  unfold pot
  rw [hs, hs (fun p => p * u p)]
  have e1 : ∑ p ∈ ((range J).erase i).erase (i + 1), p * mv u i p =
      ∑ p ∈ ((range J).erase i).erase (i + 1), p * u p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_erase] at hp
    rw [mv_o u hp.2.1 hp.1]
  rw [e1, mv_l, mv_r]
  nlinarith

lemma DD_sum (J m : ℕ) {s : Finset ℕ} (F : ℕ → X → ℚ) :
    (DD J)^[m] (fun x => ∑ i ∈ s, F i x) = fun x => ∑ i ∈ s, (DD J)^[m] (F i) x := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have : DD J (fun x => ∑ i ∈ s, F i x) = fun x => ∑ i ∈ s, DD J (F i) x := by
      funext x
      simp only [DD, dd, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [this, ih]
    rfl

lemma count {J : ℕ} (hJ : 1 ≤ J) : ∀ (N : ℕ) (u : ℕ → ℕ), pot J u = N → ∀ k g,
    R J (mon J (fun p => J - 1 - p)) k u g → k ≤ J * (J - 1) / 2 ∧
    ∀ f, J * (J - 1) / 2 - k ≤ f →
      (DD J)^[J * (J - 1) / 2 - k] g = fun _ => (W J f u : ℚ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro u hN k g h
  obtain ⟨hu, h1, h2⟩ := R_inv h
  by_cases h3 : ∀ i ∈ range (J - 1), ¬ u i < u (i + 1)
  · have ht := terminal hJ hu h1 h2 h3
    obtain ⟨rfl, rfl⟩ := R_unique k u g h _ _ (ht ▸ path_end hJ)
    refine ⟨le_rfl, fun f _ => ?_⟩
    rw [Nat.sub_self]
    have : W J f u = 1 := by cases f <;> simp only [W, if_pos ((emp J u).2 h3)]
    rw [this]
    simp
  · have step : ∀ i ∈ (range (J - 1)).filter (fun i => u i < u (i + 1)),
        k + 1 ≤ J * (J - 1) / 2 ∧ ∀ f, J * (J - 1) / 2 - (k + 1) ≤ f →
        (DD J)^[J * (J - 1) / 2 - (k + 1)] (dd i g) = fun _ => (W J f (mv u i) : ℚ) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact IH _ (hN ▸ pot_mv (by omega) hi.2) _ rfl _ _ (h.step i (by omega) hi.2)
    have h4 := h3
    push Not at h4
    obtain ⟨i0, hi0, hi1⟩ := h4
    have hk := (step i0 (Finset.mem_filter.2 ⟨hi0, hi1⟩)).1
    refine ⟨by omega, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [show J * (J - 1) / 2 - k = J * (J - 1) / 2 - (k + 1) + 1 by omega,
      Function.iterate_succ_apply]
    have e : DD J g = fun x => ∑ i ∈ (range (J - 1)).filter (fun i => u i < u (i + 1)), dd i g x := by
      funext x
      rw [DD, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      split_ifs with ha
      · rfl
      · have hne : u i ≠ u (i + 1) := hu.ne (by omega)
        obtain ⟨k', r, _, _, rfl⟩ := exch k u g h i (by omega) (by omega)
        rw [dd_sq]; rfl
    rw [e, DD_sum]
    funext x
    simp only [W, if_neg (mt (emp J u).1 h3)]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(step i hi).2 f (by omega)]

/-- the number of ways, through divided differences of `x_0^(J-1) x_1^(J-2) ⋯` -/
lemma ways_DD {J : ℕ} (hJ : 1 ≤ J) (x : X) :
    (DD J)^[J * (J - 1) / 2] (mon J (fun p => J - 1 - p)) x = (ways (J * J) (List.range J) : ℚ) := by
  have h := (count hJ _ id rfl 0 _ R.start).2 (J * J) (by
    have : J * (J - 1) ≤ J * J := Nat.mul_le_mul_left _ (by omega)
    omega)
  rw [Nat.sub_zero] at h
  rw [h, ← ways_eq, List.map_id]

/-! ### The flagged determinant -/

/-- multiply a series by `1 / (1 - y z)` -/
noncomputable def Hs (y : ℚ) (F : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => F 0
  | m + 1 => F (m + 1) + C y * Hs y F m

/-- coefficients of `exp (t z) / ((1 - x_0 z) ⋯ (1 - x_(i-1) z))` -/
noncomputable def H : ℕ → (ℕ → ℚ) → ℕ → ℚ[X]
  | 0, _ => fun m => C (1 / (m.factorial : ℚ)) * Polynomial.X ^ m
  | i + 1, x => Hs (x i) (H i x)

lemma Hs_zero (y : ℚ) (F : ℕ → ℚ[X]) : Hs y F 0 = F 0 := rfl
lemma Hs_succ (y : ℚ) (F : ℕ → ℚ[X]) (m : ℕ) :
    Hs y F (m + 1) = F (m + 1) + C y * Hs y F m := rfl
lemma H_succ (i : ℕ) (x : ℕ → ℚ) : H (i + 1) x = Hs (x i) (H i x) := rfl

lemma Hs_two (F : ℕ → ℚ[X]) (a b : ℚ) (m : ℕ) : Hs a (Hs b F) (m + 1 + 1) =
    F (m + 1 + 1) + C (a + b) * Hs a (Hs b F) (m + 1) - C (a * b) * Hs a (Hs b F) m := by
  rw [Hs_succ a (Hs b F) (m + 1), Hs_succ b F (m + 1), C_add, C_mul]
  linear_combination (-C b) * Hs_succ a (Hs b F) m

lemma Hs_comm (y z : ℚ) (F : ℕ → ℚ[X]) : Hs y (Hs z F) = Hs z (Hs y F) := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · rw [Hs_zero, Hs_zero, Hs_zero, Hs_zero]
    · simp only [Hs_zero, Hs_succ]; ring
    · rw [Hs_two, Hs_two, ih (m + 1) (by omega), ih m (by omega), add_comm y z, mul_comm y z]

lemma H_sw_le (i : ℕ) (x : X) : ∀ p, p ≤ i → H p (sw i x).1 = H p x.1 := by
  intro p
  induction p with
  | zero => intro _; rfl
  | succ p ih => intro h; rw [H_succ, H_succ, ih (by omega), sw_o x (by omega) (by omega)]

lemma H_sw_ge (i : ℕ) (x : X) : ∀ p, i + 2 ≤ p → H p (sw i x).1 = H p x.1 := by
  intro p hp
  induction p, hp using Nat.le_induction with
  | base => rw [H_succ, H_succ, H_succ, H_succ, H_sw_le i x i le_rfl, sw_l, sw_r, Hs_comm]
  | succ p hp ih => rw [H_succ, H_succ, ih, sw_o x (by omega) (by omega)]

lemma H_shift (x : ℕ → ℚ) : ∀ i, H (i + 1) x = Hs (x 0) (H i (fun p => x (p + 1))) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show Hs (x (i + 1)) (H (i + 1) x) = Hs (x 0) (Hs (x (i + 1)) (H i _))
    rw [ih, Hs_comm]

/-- a series with coefficients `0` in negative places -/
def zz {A : Type*} [Zero A] (F : ℕ → A) (m : ℤ) : A := if m < 0 then 0 else F m.toNat

lemma zz_neg {A : Type*} [Zero A] (F : ℕ → A) {m : ℤ} (h : m < 0) : zz F m = 0 := if_pos h
lemma zz_nat {A : Type*} [Zero A] (F : ℕ → A) (m : ℕ) : zz F (m : ℤ) = F m := by
  rw [zz, if_neg (by omega)]; rfl

lemma hz : (((0 : ℕ) : ℤ) - 1) < 0 := by norm_num

lemma zz_Hs (y : ℚ) (F : ℕ → ℚ[X]) (m : ℤ) :
    zz (Hs y F) m = zz F m + C y * zz (Hs y F) (m - 1) := by
  rcases lt_or_ge m 0 with h | h
  · rw [zz_neg _ h, zz_neg _ h, zz_neg _ (by omega)]; ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rcases n with _ | n
    · rw [zz_neg (Hs y F) hz, zz_nat, zz_nat, Hs_zero]; ring
    · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zz_nat, zz_nat, zz_nat, Hs_succ]

lemma der_Hs (y : ℚ) (F : ℕ → ℚ[X]) (hF : ∀ m : ℤ, derivative (zz F m) = zz F (m - 1)) (m : ℤ) :
    derivative (zz (Hs y F) m) = zz (Hs y F) (m - 1) := by
  rcases lt_or_ge m 0 with h | h
  · rw [zz_neg _ h, zz_neg _ (by omega), derivative_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    induction n with
    | zero =>
      rw [zz_Hs, derivative_add, hF, zz_neg F hz, zz_neg (Hs y F) hz]
      simp
    | succ n ih =>
      have ih := ih (by omega)
      rw [zz_Hs, derivative_add, hF, derivative_C_mul,
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ih, ← zz_Hs]

lemma der_H (x : ℕ → ℚ) : ∀ (i : ℕ) (m : ℤ), derivative (zz (H i x) m) = zz (H i x) (m - 1) := by
  intro i
  induction i with
  | zero =>
    intro m
    rcases lt_or_ge m 0 with h | h
    · rw [zz_neg _ h, zz_neg _ (by omega), derivative_zero]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rcases n with _ | n
      · rw [zz_neg (H 0 x) hz, zz_nat]; simp [H]
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, zz_nat, zz_nat]
        simp only [H]
        rw [derivative_C_mul, derivative_X_pow, ← mul_assoc, Nat.add_sub_cancel, ← C_mul]
        congr 2
        rw [Nat.factorial_succ]
        have : (n.factorial : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
  | succ i ih => exact der_Hs _ _ ih

noncomputable def A (n : ℕ) (x : ℕ → ℚ) : Matrix (Fin n) (Fin n) ℚ[X] :=
  fun j i => zz (H (i + 1) x) ((n : ℤ) - 1 + j - 2 * i)

noncomputable def G (n : ℕ) : X → ℚ[X] := fun x => (A n x.1).det

lemma der_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ[X]) :
    derivative B.det = ∑ i, (B.updateCol i (fun j => derivative (B j i))).det := by
  simp only [Matrix.det_apply']
  rw [derivative_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  have e : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ[X]) = C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) := by simp
  rw [e, derivative_C_mul, derivative_prod_finset]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hp)]
  · rw [Matrix.updateCol_self]

lemma dd_G {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) (x : X) :
    dd i (G n) x = ((A n x.1).updateCol i (fun j => derivative (A n x.1 j i))).det := by
  set B := A n x.1 with hB
  set V : Fin n → ℚ[X] := fun j => zz (H (i + 2) x.1) ((n : ℤ) - 1 + j - 2 * i - 1) with hV
  set U : Fin n → ℚ[X] := fun j => zz (H (i + 1) (sw i x).1) ((n : ℤ) - 1 + j - 2 * i) with hU
  have e1 : A n (sw i x).1 = B.updateCol i U := by
    ext1 j p
    by_cases h : p = i
    · subst h; rw [Matrix.updateCol_self]; rfl
    · rw [Matrix.updateCol_ne h]
      have h' : (p : ℕ) ≠ i := fun e => h (Fin.ext e)
      show zz (H (p + 1) (sw i x).1) _ = zz (H (p + 1) x.1) _
      rcases Nat.lt_or_ge p i with h2 | h2
      · rw [H_sw_le _ _ _ (by omega)]
      · rw [H_sw_ge _ _ _ (by omega)]
  have e2 : (fun j => B j i) = U + (C (x.1 i - x.1 (i + 1))) • V := by
    funext j
    have a1 := zz_Hs (x.1 (i + 1)) (H (i + 1) x.1) ((n : ℤ) - 1 + j - 2 * i)
    have a2 := zz_Hs ((sw i x).1 (i + 1)) (H (i + 1) (sw i x).1) ((n : ℤ) - 1 + j - 2 * i)
    have a3 : Hs ((sw i x).1 (i + 1)) (H (i + 1) (sw i x).1) = Hs (x.1 (i + 1)) (H (i + 1) x.1) :=
      H_sw_ge i x (i + 2) le_rfl
    rw [a3, sw_r] at a2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hU, hV, C_sub]
    show zz (H (i + 1) x.1) _ = zz (H (i + 1) (sw i x).1) _ + (C (x.1 i) - C (x.1 (i + 1))) *
      zz (Hs (x.1 (i + 1)) (H (i + 1) x.1)) _
    linear_combination a2 - a1
  have e3 : V = (fun j => derivative (B j i)) +
      (C (x.1 (i + 1))) • (fun j => B j ⟨i + 1, hi⟩) := by
    funext j
    have a1 := zz_Hs (x.1 (i + 1)) (H (i + 1) x.1) ((n : ℤ) - 1 + j - 2 * i - 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hV, hB, A, der_H]
    refine a1.trans ?_
    congr 3
    push_cast
    ring
  have e4 : B.det = (B.updateCol i U).det + C (x.1 i - x.1 (i + 1)) * (B.updateCol i V).det := by
    conv_lhs => rw [← Matrix.updateCol_eq_self B i]
    rw [show (B.updateCol i fun j => B j i) = B.updateCol i (U + (C (x.1 i - x.1 (i + 1))) • V) by
      rw [← e2], Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
  have e5 : (B.updateCol i V).det = (B.updateCol i (fun j => derivative (B j i))).det := by
    rw [e3, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
    have hne : (⟨i + 1, hi⟩ : Fin n) ≠ i := fun e => by
      have := congrArg Fin.val e; simp at this
    have z : (B.updateCol i fun j => B j ⟨i + 1, hi⟩).det = 0 :=
      Matrix.det_zero_of_column_eq hne.symm (fun j => by
        rw [Matrix.updateCol_self, Matrix.updateCol_ne hne])
    rw [z, mul_zero, add_zero]
  have hne := sub_ne x (show (i : ℕ) ≠ i + 1 by omega)
  show (x.1 i - x.1 (i + 1))⁻¹ • (B.det - (A n (sw i x).1).det) = _
  rw [e1, e4, add_sub_cancel_left, e5, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne,
    C_1, one_mul]

lemma DD_G (k : ℕ) : DD (k + 1) (G (k + 1)) = fun x => derivative (G (k + 1) x) := by
  funext x
  show _ = derivative (A (k + 1) x.1).det
  rw [der_det, Fin.sum_univ_castSucc]
  have h0 : ((A (k + 1) x.1).updateCol (Fin.last k)
      (fun j => derivative (A (k + 1) x.1 j (Fin.last k)))).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last k)
    intro j
    rw [Matrix.updateCol_self, A, der_H, zz_neg]
    have := j.2
    simp only [Fin.val_last]
    push_cast
    omega
  rw [h0, add_zero, DD, Nat.add_sub_cancel, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact dd_G i.castSucc (by simp) x

lemma DD_iter_G (k m : ℕ) (x : X) :
    (DD (k + 1))^[m] (G (k + 1)) x = derivative^[m] (G (k + 1) x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, DD_G, Function.iterate_succ_apply']
    have := congrFun (DD_iter_map ((derivative : ℚ[X] →ₗ[ℚ] ℚ[X])) (k + 1) m (G (k + 1))) x
    rw [← ih]
    exact this

/-! ### The value at `t = 0` -/

lemma eval_shift (x : ℕ → ℚ) (i : ℕ) (m : ℤ) : eval 0 (zz (H (i + 1) x) m) =
    eval 0 (zz (H i (fun p => x (p + 1))) m) + x 0 * eval 0 (zz (H (i + 1) x) (m - 1)) := by
  rw [H_shift, zz_Hs, eval_add, eval_mul, eval_C]

lemma eval_one (x : ℕ → ℚ) (n : ℕ) : eval 0 (H 1 x n) = x 0 ^ n := by
  induction n with
  | zero => simp [H, Hs]
  | succ n ih =>
    show eval 0 (H 0 x (n + 1) + C (x 0) * H 1 x n) = _
    rw [eval_add, eval_mul, eval_C, ih]
    simp [H, pow_succ']

lemma det_zero_eq : ∀ (n : ℕ) (x : ℕ → ℚ),
    (Matrix.of fun j i : Fin n => eval 0 (A n x j i)).det = ∏ p ∈ range n, x p ^ (n - 1 - p) := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun j i =>
      Fin.cases (eval 0 (A (n + 1) x 0 i))
        (fun j' => eval 0 (zz (H i (fun p => x (p + 1))) ((n : ℤ) + 1 + j' - 2 * i))) j
    have hB : (Matrix.of fun j i : Fin (n + 1) => eval 0 (A (n + 1) x j i)).det = B.det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => x 0)
      · intro i; rfl
      · intro j i
        show eval 0 (zz (H (i + 1) x) (((n + 1 : ℕ) : ℤ) - 1 + (j.succ : ℕ) - 2 * i)) =
          eval 0 (zz (H i (fun p => x (p + 1))) ((n : ℤ) + 1 + j - 2 * i)) +
          x 0 * eval 0 (zz (H (i + 1) x) (((n + 1 : ℕ) : ℤ) - 1 + (j.castSucc : ℕ) - 2 * i))
        rw [eval_shift, Fin.val_succ, Fin.val_castSucc,
          show ((n + 1 : ℕ) : ℤ) - 1 + ((j : ℕ) + 1 : ℕ) - 2 * i = (n : ℤ) + 1 + j - 2 * i by
            push_cast; ring,
          show ((n + 1 : ℕ) : ℤ) - 1 + (j : ℕ) - 2 * i = (n : ℤ) + 1 + j - 2 * i - 1 by
            push_cast; ring]
    rw [hB]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h0 : ∀ j : Fin n, B j.succ 0 = 0 := by
      intro j
      show eval 0 (zz (H 0 _) ((n : ℤ) + 1 + j - 2 * ((0 : Fin (n + 1)) : ℕ))) = 0
      rw [show (n : ℤ) + 1 + j - 2 * ((0 : Fin (n + 1)) : ℕ) = ((n + j + 1 : ℕ) : ℤ) by
        push_cast; simp; ring, zz_nat]
      simp [H]
    have h1 : B 0 0 = x 0 ^ n := by
      show eval 0 (A (n + 1) x 0 0) = _
      rw [A, show ((n + 1 : ℕ) : ℤ) - 1 + ((0 : Fin (n + 1)) : ℕ) - 2 * ((0 : Fin (n + 1)) : ℕ) = (n : ℤ) by
        push_cast; simp, zz_nat]
      exact eval_one x n
    have h2 : B.submatrix (Fin.succAbove 0) Fin.succ =
        Matrix.of fun j i : Fin n => eval 0 (A n (fun p => x (p + 1)) j i) := by
      ext j i
      show B (Fin.succAbove 0 j) i.succ = eval 0 (A n (fun p => x (p + 1)) j i)
      rw [Fin.succAbove_zero]
      show eval 0 (zz (H (i.succ : ℕ) (fun p => x (p + 1))) ((n : ℤ) + 1 + j - 2 * (i.succ : ℕ))) = _
      rw [A, Fin.val_succ]
      congr 2
      push_cast; ring
    simp only [h0, h1, h2, ih]
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.prod_range_succ']
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    omega

/-! ### The top coefficient in `t` -/

def cf (m : ℕ) : ℚ := 1 / (m.factorial : ℚ)

lemma H_top (x : ℕ → ℚ) : ∀ i m, (H i x m).natDegree ≤ m ∧ (H i x m).coeff m = cf m := by
  intro i
  induction i with
  | zero =>
    intro m
    exact ⟨natDegree_C_mul_X_pow_le _ _, by simp [H, cf]⟩
  | succ i ih =>
    intro m
    induction m with
    | zero => exact ih 0
    | succ m ihm =>
      have e : H (i + 1) x (m + 1) = H i x (m + 1) + C (x i) * H (i + 1) x m := rfl
      have hd : (C (x i) * H (i + 1) x m).natDegree ≤ m :=
        (natDegree_C_mul_le _ _).trans ihm.1
      rw [e]
      refine ⟨natDegree_add_le_of_degree_le (ih _).1 (by omega), ?_⟩
      rw [coeff_add, (ih _).2, coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

lemma coeff_prod_top {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℚ[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := h a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨natDegree_mul_le_of_le h2 h1.1, by rw [coeff_mul_add_eq_of_natDegree_le h2 h1.1, h1.2]⟩

lemma coeff_G (n : ℕ) (x : ℕ → ℚ) : (A n x).det.coeff (n * (n - 1) / 2) =
    (Matrix.of fun j i : Fin n => zz cf ((n : ℤ) - 1 + j - 2 * i)).det := by
  rw [Matrix.det_apply', Matrix.det_apply', finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  have e : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ[X]) = C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) := by simp
  rw [e, coeff_C_mul]
  congr 1
  by_cases hneg : ∃ i : Fin n, (n : ℤ) - 1 + (σ i : ℕ) - 2 * (i : ℕ) < 0
  · obtain ⟨i, hi⟩ := hneg
    have z1 : ∏ i, A n x (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (zz_neg _ hi)
    have z2 : ∏ i, (Matrix.of fun j i : Fin n => zz cf ((n : ℤ) - 1 + j - 2 * i)) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zz_neg _ hi)
    rw [z1, z2, coeff_zero]
  · push Not at hneg
    have hs : ∑ i : Fin n, ((n : ℤ) - 1 + (σ i : ℕ) - 2 * (i : ℕ)).toNat = n * (n - 1) / 2 := by
      have g1 : ∑ i : Fin n, ((σ i : ℕ) : ℤ) = ∑ i : Fin n, ((i : ℕ) : ℤ) :=
        Equiv.sum_comp σ (fun i : Fin n => ((i : ℕ) : ℤ))
      have g2 : (∑ i : Fin n, ((i : ℕ) : ℤ)) * 2 = n * ((n : ℤ) - 1) := by
        have := Finset.sum_range_id_mul_two n
        rw [Finset.sum_range] at this
        have h3 := congrArg (Nat.cast : ℕ → ℤ) this
        push_cast at h3
        rw [h3]
        rcases n with _ | n
        · simp
        · push_cast; simp
      have g3 : ((∑ i : Fin n, ((n : ℤ) - 1 + (σ i : ℕ) - 2 * (i : ℕ)).toNat : ℕ) : ℤ) * 2 =
          n * ((n : ℤ) - 1) := by
        rw [Nat.cast_sum]
        rw [Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (hneg i))]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, g1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linear_combination (-1 : ℤ) * g2
      have g4 : (∑ i : Fin n, ((n : ℤ) - 1 + (σ i : ℕ) - 2 * (i : ℕ)).toNat) * 2 = n * (n - 1) := by
        rcases n with _ | n
        · simp
        · rw [Nat.add_sub_cancel]
          have h5 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
          rw [h5] at g3
          simp only [h5]
          exact_mod_cast g3
      omega
    have key := coeff_prod_top Finset.univ (fun i => A n x (σ i) i)
      (fun i => ((n : ℤ) - 1 + (σ i : ℕ) - 2 * (i : ℕ)).toNat) (fun i _ => by
        show (zz (H (i + 1) x) _).natDegree ≤ _
        rw [zz, if_neg (not_lt.2 (hneg i))]
        exact (H_top x _ _).1)
    rw [hs] at key
    rw [key.2]
    apply Finset.prod_congr rfl
    intro i _
    show (zz (H (i + 1) x) _).coeff _ = zz cf _
    rw [zz, zz, if_neg (not_lt.2 (hneg i)), if_neg (not_lt.2 (hneg i))]
    exact (H_top x _ _).2

/-! ### The numerical determinant -/

lemma num_prod (k : ℕ) : ∏ r ∈ range (k + 1), (2 * r).factorial =
    (∏ j ∈ range (k + 1), 2 ^ j) * k.superFactorial * ∏ i ∈ range k, (2 * i + 1) ^ (k - i) := by
  have dbl : ∀ k : ℕ, (2 * k).factorial = 2 ^ k * k.factorial * ∏ i ∈ range k, (2 * i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, ih,
        Finset.prod_range_succ, Nat.factorial_succ]
      ring
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∏ i ∈ range (k + 1), (2 * i + 1) ^ (k + 1 - i) =
        (∏ i ∈ range k, (2 * i + 1) ^ (k - i)) * ∏ i ∈ range (k + 1), (2 * i + 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ (fun i => 2 * i + 1), ← mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← pow_succ]; congr 1; omega
      · simp
    rw [Finset.prod_range_succ, ih, e, dbl, Finset.prod_range_succ (fun j => 2 ^ j) (k + 1),
      Nat.superFactorial_succ]
    ring

lemma det_num (k : ℕ) :
    (Matrix.of fun j i : Fin (k + 1) => zz cf (((k + 1 : ℕ) : ℤ) - 1 + j - 2 * i)).det *
      ∏ i ∈ range k, ((2 * i + 1 : ℕ) : ℚ) ^ (k - i) = 1 := by
  set Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun j i : Fin (k + 1) => zz cf (((k + 1 : ℕ) : ℤ) - 1 + j - 2 * i) with hQ
  set N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun a r : Fin (k + 1) => zz cf (2 * ((r : ℕ) : ℤ) - (a : ℕ)) with hN
  have e1 : Q.det = N.det := by
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm Q]
    congr 1
    ext a r
    simp only [hQ, hN, Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    have := a.2
    have := r.2
    omega
  have e2 : (∏ r : Fin (k + 1), ((2 * (r : ℕ)).factorial : ℚ)) * N.det =
      (Matrix.vandermonde fun r : Fin (k + 1) => ((2 * (r : ℕ) : ℕ) : ℚ)).det := by
    rw [← Matrix.det_mul_row, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
      (fun j : Fin (k + 1) => descPochhammer ℚ j)
      (fun j => descPochhammer_natDegree ℚ j) (fun j => monic_descPochhammer ℚ j),
      ← Matrix.det_transpose]
    congr 1
    ext r a
    simp only [Matrix.transpose_apply, Matrix.of_apply, hN]
    rw [descPochhammer_eval_eq_descFactorial]
    rcases Nat.lt_or_ge (2 * (r : ℕ)) a with h | h
    · rw [zz_neg _ (by omega), Nat.descFactorial_of_lt h]; simp
    · rw [show 2 * ((r : ℕ) : ℤ) - (a : ℕ) = ((2 * (r : ℕ) - a : ℕ) : ℤ) by omega, zz_nat, cf]
      have h1 := Nat.factorial_mul_descFactorial h
      have h2 : ((2 * (r : ℕ) - a).factorial : ℚ) ≠ 0 := by positivity
      rw [← h1]
      push_cast
      field_simp
  have e3 : (Matrix.vandermonde fun r : Fin (k + 1) => ((2 * (r : ℕ) : ℕ) : ℚ)).det =
      (∏ j : Fin (k + 1), (2 : ℚ) ^ (j : ℕ)) * k.superFactorial := by
    rw [← Matrix.det_vandermonde_id_eq_superFactorial, ← Matrix.det_mul_row]
    congr 1
    ext r j
    simp [Matrix.vandermonde_apply, mul_pow]
  have e4 := congrArg (Nat.cast : ℕ → ℚ) (num_prod k)
  push_cast at e4
  rw [Finset.prod_range, Finset.prod_range (fun j => (2 : ℚ) ^ j)] at e4
  rw [e3] at e2
  have h5 : (∏ j : Fin (k + 1), (2 : ℚ) ^ (j : ℕ)) * k.superFactorial ≠ 0 := by
    have h6 : ∏ j : Fin (k + 1), (2 : ℚ) ^ (j : ℕ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun j _ => by positivity)
    have h7 : ∀ k : ℕ, k.superFactorial ≠ 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.superFactorial_succ]
        exact Nat.mul_ne_zero (Nat.factorial_ne_zero _) ih
    exact mul_ne_zero h6 (Nat.cast_ne_zero.2 (h7 k))
  rw [e1]
  apply mul_left_cancel₀ h5
  rw [mul_one]
  push_cast
  calc _ = ((∏ j : Fin (k + 1), (2 : ℚ) ^ (j : ℕ)) * k.superFactorial *
        ∏ i ∈ range k, (2 * (i : ℚ) + 1) ^ (k - i)) * N.det := by ring
    _ = _ := by rw [← e4, e2]

theorem all (J : ℕ) (hJ : 1 ≤ J) :
    ways (J * J) (List.range J) * ∏ i ∈ Finset.range (J - 1), (2 * i + 1) ^ (J - 1 - i) =
      Nat.factorial (J * (J - 1) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
  let x : X := ⟨fun p => (p : ℚ), Nat.cast_injective⟩
  have h1 := ways_DD hJ x
  have h2 : mon (k + 1) (fun p => k + 1 - 1 - p) = fun y => lcoeff ℚ 0 (G (k + 1) y) := by
    funext y
    rw [lcoeff_apply, coeff_zero_eq_eval_zero, G, ← coe_evalRingHom, RingHom.map_det, mon,
      ← det_zero_eq]
    rfl
  rw [h2, DD_iter_map] at h1
  beta_reduce at h1
  rw [DD_iter_G, lcoeff_apply, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, G, coeff_G, nsmul_eq_mul] at h1
  have h3 := det_num k
  rw [Nat.add_sub_cancel] at h1 ⊢
  have h4 : ((ways ((k + 1) * (k + 1)) (List.range (k + 1)) *
      ∏ i ∈ Finset.range k, (2 * i + 1) ^ (k - i) : ℕ) : ℚ) =
      ((Nat.factorial ((k + 1) * k / 2) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, ← h1, Nat.cast_prod]
    simp only [Nat.cast_pow]
    rw [mul_assoc, h3, mul_one]
  exact_mod_cast h4

end OMA.Sol486

theorem OMA.solution : type_of% @OMA.S_mo_486049_c2.main := OMA.Sol486.all
