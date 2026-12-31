import OMAStatements.S_oeis_a187609

/-!
# Five-square tours on a square board

The original proof by @roshanasingh4 (PR 23951) followed @Genbox (PR 23762).
The bounding-box count and coefficient argument here adapt @jleguina's
proof of A187611 (PR 24240). We enumerate the four moves directly.
-/

open OMA.S_oeis_a187609 Finset PowerSeries

abbrev Point := ℤ × ℤ
abbrev Path5 := Fin 5 → Point

-- Translate the first square to the origin. Each subsequent square is
-- reached by one of the four allowed displacements.
def paths : List Path5 := do
  let x ← moves
  let y ← moves.map (· + x)
  let z ← moves.map (· + y)
  let w ← moves.map (· + z)
  return ![0, x, y, z, w]

lemma mem_paths (f : Path5) :
    f ∈ paths ↔ f 0 = 0 ∧ ∀ i j : Fin 5, j.val = i.val + 1 → f j - f i ∈ moves := by
  norm_num [paths, List.bind_eq_flatMap, List.pure_def, ← eq_sub_iff_add_eq,
    Fin.forall_fin_succ, -Prod.exists]
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩
    exact ⟨rfl, by simpa using hx, hy, hz, hw⟩
  · rintro ⟨h, hx, hy, hz, hw⟩
    exact ⟨_, by simpa [h] using hx, _, hy, _, hz, _, hw,
      by ext i <;> fin_cases i <;> simp [h]⟩

def shapes := paths.filter fun f => decide (List.ofFn f).Nodup

-- Comparing the four remaining squares suffices to distinguish the paths.
lemma unique : shapes.Nodup := by
  apply List.Nodup.of_map (fun f => (f 1, f 2, f 3, f 4))
  decide +kernel

-- The origin is included when taking extrema. A shift x is legal exactly
-- when the entire translated coordinate list lies in [0, n).
def span (l : List ℤ) := (l.foldr max 0 - l.foldr min 0).toNat

noncomputable def band (n : ℕ) (l : List ℤ) :=
  Ico (-l.foldr min 0) ((n : ℤ) - l.foldr max 0)

lemma sizeBand (n : ℕ) (l : List ℤ) : (band n l).card = n - span l := by
  have : l.foldr min 0 ≤ l.foldr max 0 := by cases l <;> simp
  rw [band, Int.card_Ico, span]
  omega

lemma inBand (n : ℕ) (l : List ℤ) (x : ℤ) :
    x ∈ band n l ↔ (0 ≤ x ∧ x < n) ∧ ∀ y ∈ l, 0 ≤ y + x ∧ y + x < n := by
  rw [band, mem_Ico]
  induction l <;> simp_all
  grind

def normed {n : ℕ} (p : Fin 5 → Fin n × Fin n) : Path5 := fun i => toZ (p i) - toZ (p 0)

lemma inj {n : ℕ} : Function.Injective (@toZ n) := by
  rintro ⟨x, y⟩ ⟨u, v⟩
  simp [OMA.S_oeis_a187609.toZ, Fin.ext_iff]

lemma tours {n : ℕ} (p : Fin 5 → Fin n × Fin n) :
    IsTour n 5 p ↔ normed p ∈ shapes := by
  simp [shapes, mem_paths, IsTour, Function.Injective, normed, inj.eq_iff, -List.ofFn_succ, List.nodup_ofFn]
  tauto

def coords (g : Point → ℤ) (f : Path5) := List.ofFn (g ∘ f)
def width (f : Path5) := span (coords Prod.fst f)
def height (f : Path5) := span (coords Prod.snd f)

-- Partition by translated path. In each fiber the first square determines
-- the tour uniquely, and every legal first square gives a tour.
lemma formula (n : ℕ) :
    a n = ∑ f ∈ shapes.toFinset, (n - width f) * (n - height f) := by
  rw [a, card_eq_sum_card_fiberwise (f := normed) (t := shapes.toFinset)]
  swap
  · simp [Set.MapsTo, tours]
  refine sum_congr rfl fun f hf => ?_
  have h := List.mem_toFinset.mp hf
  have h0 := ((mem_paths _).mp (List.mem_filter.mp h).1).1
  rw [width, height, ← sizeBand, ← sizeBand, ← card_product]
  refine card_bij (fun p _ => toZ (p 0)) ?_ ?_ ?_
  · intro p hp
    rw [← (mem_filter.mp hp).2]
    simp [inBand, coords, normed, OMA.S_oeis_a187609.toZ]
  · intro p hp q hq e
    have u := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    funext i
    apply inj
    simpa [normed, e] using congrFun u i
  intro z hz
  simp [inBand, coords, -List.ofFn_succ] at hz
  have lift (i) : ∃ x : Fin n × Fin n, toZ x = f i + z := by
    obtain ⟨a, b⟩ := hz.1.2 i
    obtain ⟨c, d⟩ := hz.2.2 i
    exact ⟨(⟨_, Int.toNat_lt (by omega) |>.mpr b⟩,
        ⟨_, Int.toNat_lt (by omega) |>.mpr d⟩),
      Prod.ext (Int.toNat_of_nonneg a) (Int.toNat_of_nonneg c)⟩
  choose p e using lift
  have q : normed p = f := by funext i; simp [normed, e, h0]
  exact ⟨p, by simp [tours, q, h], by simp [e, h0]⟩

def initial (i : ℕ) := ([0, 0, 0, 0, 8, 130, 500, 1274] : List ℕ).getD i 0

-- Once both spans fit, each shape contributes n² - (w + h)n + wh.
lemma counts :
    (∀ i < 8, a i = initial i) ∧
    (∀ f ∈ shapes, width f ≤ 8 ∧ height f ≤ 8) ∧
    (∑ _f ∈ shapes.toFinset, (1 : ℤ)) = 193 ∧
    (∑ f ∈ shapes.toFinset, ((width f : ℤ) + height f)) = 1700 ∧
    (∑ f ∈ shapes.toFinset, (width f : ℤ) * height f) = 3620 := by
  simp only [formula, List.sum_toFinset _ unique]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187609.main := by
  obtain ⟨small, bound, count, total, area⟩ := counts
  have q (n : ℕ) (h : 7 < n) : (a n : ℤ) = 193 * n ^ 2 - 1700 * n + 3620 := by
    rw [formula, Nat.cast_sum, ← count, ← total, ← area, sum_mul, sum_mul,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f hf => ?_
    have := bound f (List.mem_toFinset.mp hf)
    simp (disch := omega) [Nat.cast_sub]
    ring
  have recA (n : ℕ) (h : 10 < n) : (a n : ℤ) =
      3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
    simp (disch := omega) [q, Nat.cast_sub]
    ring
  refine ⟨q, ?_, recA⟩
  -- Compare the first eleven coefficients directly. Above degree ten
  -- the third difference vanishes by the recurrence.
  generalize a = f at q small recA ⊢
  ring_nf
  ext n
  by_cases h : n ≤ 10
  · interval_cases n <;>
      simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, small, q, -eq_intCast] <;>
      norm_num [initial, List.getD]
  obtain _ | n := n
  · omega
  · simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, if_neg, if_pos, -eq_intCast]
    have r := recA (n + 1) (by omega)
    simp at r
    linear_combination r
