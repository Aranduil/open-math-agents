import OMAStatements.S_mo_467195_c2
import Mathlib

namespace OMA.P_mo_467195_c2

open Filter Topology OMA.S_mo_467195_c2

lemma red_pos (t : ℝ) : 0 < red t := by
  have := Int.ceil_lt_add_one t
  unfold red; linarith

lemma red_le (t : ℝ) : red t ≤ 1 := by
  have := Int.le_ceil t
  unfold red; linarith

lemma red_unique {s t : ℝ} (z : ℤ) (h0 : 0 < s) (h1 : s ≤ 1) (h : s = t + z) : red t = s := by
  have : ⌈t⌉ = 1 - z := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  unfold red; rw [this]; push_cast; linarith

lemma red_add_int (t : ℝ) (z : ℤ) : red (t + z) = red t := by
  unfold red; rw [Int.ceil_add_intCast]; push_cast; ring

lemma red_self {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : red s = s := red_unique 0 h0 h1 (by simp)

/-- the closed form for a start in `(0,1]` -/
lemma orbit01 {c x : ℝ} {u : ℕ → ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hu : IsSeq c x u) (h0 : 0 < x)
    (h1 : x ≤ 1) (n : ℕ) : u n = red (x - n * c) := by
  induction n with
  | zero => simp [hu.1, red_self h0 h1]
  | succ n ih =>
    have p := red_pos (x - n * c)
    have l := red_le (x - n * c)
    rw [← ih] at p l
    have e : u n = x - n * c - ⌈x - n * c⌉ + 1 := by rw [ih]; rfl
    by_cases h : u n ≤ c
    · rw [(hu.2 n).1 h]
      refine (red_unique (2 - ⌈x - n * c⌉) (by linarith) (by linarith) ?_).symm
      push_cast; linarith
    · push Not at h
      rw [(hu.2 n).2 h]
      refine (red_unique (1 - ⌈x - n * c⌉) (by linarith) (by linarith) ?_).symm
      push_cast; linarith

lemma shift {c x : ℝ} {u : ℕ → ℝ} (hu : IsSeq c x u) (T : ℕ) : IsSeq c (u T) (fun n => u (T + n)) :=
  ⟨rfl, fun n => hu.2 (T + n)⟩

lemma low {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : x ≤ 0) (n : ℕ)
    (hn : n ≤ entry c x) : u n = x + n * (1 - c) := by
  induction n with
  | zero => simp [hu.1]
  | succ n ih =>
    have e := ih (by omega)
    have h1 : 0 < 1 - c := by linarith
    have hn' : n ≤ ⌊-x / (1 - c)⌋₊ := by
      rw [entry, if_pos hx] at hn; omega
    have h2 : (n : ℝ) ≤ -x / (1 - c) := (Nat.le_floor_iff (div_nonneg (by linarith) h1.le)).1 hn'
    rw [le_div_iff₀ h1] at h2
    rw [(hu.2 n).1 (by linarith), e]; push_cast; ring

lemma high {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : 0 < x) (n : ℕ)
    (hn : n ≤ entry c x) : u n = x - n * c := by
  induction n with
  | zero => simp [hu.1]
  | succ n ih =>
    have e := ih (by omega)
    have hn' : n < ⌈(x - 1) / c⌉₊ := by
      rw [entry, if_neg (not_le.2 hx)] at hn; omega
    have h2 := Nat.lt_ceil.1 hn'
    rw [lt_div_iff₀ hc] at h2
    rw [(hu.2 n).2 (by linarith), e]; push_cast; ring

lemma low_entry {c x : ℝ} (hc : 0 < c) (hc1 : c < 1) (hx : x ≤ 0) :
    0 < x + entry c x * (1 - c) ∧ x + entry c x * (1 - c) ≤ 1 := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : (⌊-x / (1 - c)⌋₊ : ℝ) ≤ -x / (1 - c) := Nat.floor_le (div_nonneg (by linarith) h1.le)
  have h3 := Nat.lt_floor_add_one (-x / (1 - c))
  rw [le_div_iff₀ h1] at h2
  rw [div_lt_iff₀ h1] at h3
  rw [entry, if_pos hx]; push_cast
  constructor <;> linarith

lemma high_entry {c x : ℝ} (hc : 0 < c) (hc1 : c < 1) (hx : 0 < x) :
    0 < x - entry c x * c ∧ x - entry c x * c ≤ 1 := by
  rw [entry, if_neg (not_le.2 hx)]
  have h2 := Nat.le_ceil ((x - 1) / c)
  rw [div_le_iff₀ hc] at h2
  refine ⟨?_, by linarith⟩
  by_cases h : ⌈(x - 1) / c⌉₊ = 0
  · rw [h]; simpa using hx
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h3 : m < ⌈(x - 1) / c⌉₊ := by omega
    have h4 := Nat.lt_ceil.1 h3
    rw [lt_div_iff₀ hc] at h4
    rw [hm]; push_cast; linarith

lemma entry_mem {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) :
    0 < u (entry c x) ∧ u (entry c x) ≤ 1 ∧ ∃ z : ℤ, u (entry c x) = x - entry c x * c + z := by
  rcases le_or_gt x 0 with hx | hx
  · rw [low hc hc1 hu hx _ le_rfl]
    exact ⟨(low_entry hc hc1 hx).1, (low_entry hc hc1 hx).2, entry c x, by push_cast; ring⟩
  · rw [high hc hc1 hu hx _ le_rfl]
    exact ⟨(high_entry hc hc1 hx).1, (high_entry hc hc1 hx).2, 0, by simp⟩

lemma after {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (n : ℕ)
    (hn : entry c x ≤ n) : u n = red (x - n * c) := by
  obtain ⟨h0, h1, z, hz⟩ := entry_mem hc hc1 hu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := orbit01 hc.le hc1 (shift hu (entry c x)) h0 h1 m
  rw [h, hz, ← red_add_int (x - ((entry c x + m : ℕ) : ℝ) * c) z]
  congr 1; push_cast; ring

lemma pos_all {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : 0 < x) (n : ℕ) :
    0 < u n := by
  induction n with
  | zero => rw [hu.1]; exact hx
  | succ n ih =>
    by_cases h : u n ≤ c
    · rw [(hu.2 n).1 h]; linarith
    · push Not at h
      rw [(hu.2 n).2 h]; linarith

/-! ### minima -/

lemma min_le (u : ℕ → ℝ) {n N : ℕ} (h : n ≤ N) : minUpTo u N ≤ u n :=
  Finset.inf'_le _ (Finset.mem_range.2 (by omega))

lemma le_min {u : ℕ → ℝ} {N : ℕ} {a : ℝ} (h : ∀ n ≤ N, a ≤ u n) : a ≤ minUpTo u N :=
  Finset.le_inf' _ _ fun n hn => h n (by have := Finset.mem_range.1 hn; omega)

lemma min_mem (u : ℕ → ℝ) (N : ℕ) : ∃ n ≤ N, minUpTo u N = u n := by
  obtain ⟨n, hn, h⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_range_add_one (n := N)) u
  exact ⟨n, by have := Finset.mem_range.1 hn; omega, h⟩

lemma min_eq {u : ℕ → ℝ} {N n : ℕ} {a : ℝ} (hn : n ≤ N) (ha : u n = a) (h : ∀ n ≤ N, a ≤ u n) :
    minUpTo u N = a := le_antisymm (ha ▸ min_le u hn) (le_min h)

lemma min_low {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : x ≤ 0) (N : ℕ) :
    minUpTo u N = x := by
  refine min_eq (Nat.zero_le N) hu.1 fun n _ => ?_
  rcases le_total n (entry c x) with h | h
  · rw [low hc hc1 hu hx n h]
    have : (0 : ℝ) ≤ n * (1 - c) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  · rw [after hc hc1 hu n h]
    linarith [red_pos (x - n * c)]

lemma min_high {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : 0 < x) (N : ℕ)
    (hN : N ≤ entry c x) : minUpTo u N = x - N * c := by
  refine min_eq le_rfl (high hc hc1 hu hx N hN) fun n hn => ?_
  rw [high hc hc1 hu hx n (hn.trans hN)]
  have : (n : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith

lemma min_shift {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : 0 < x) (N : ℕ)
    (hN : entry c x ≤ N) : minUpTo u N = minUpTo (fun n => u (entry c x + n)) (N - entry c x) := by
  apply le_antisymm
  · exact le_min fun n hn => min_le u (by omega)
  · refine le_min fun n hn => ?_
    rcases le_total n (entry c x) with h | h
    · refine (min_le (fun n => u (entry c x + n)) (Nat.zero_le _)).trans ?_
      simp only [add_zero]
      rw [high hc hc1 hu hx n h, high hc hc1 hu hx _ le_rfl]
      have : (n : ℝ) ≤ entry c x := by exact_mod_cast h
      nlinarith
    · have h2 := min_le (fun n => u (entry c x + n)) (show n - entry c x ≤ N - entry c x by omega)
      rwa [Nat.add_sub_cancel' h] at h2

/-- number of up-steps before time `M` -/
noncomputable def ups (c : ℝ) (u : ℕ → ℝ) (M : ℕ) : ℕ := by
  classical exact ((Finset.range M).filter (fun n => u n ≤ c)).card

lemma ups_succ (c : ℝ) (u : ℕ → ℝ) (M : ℕ) : ups c u (M + 1) = ups c u M + if u M ≤ c then 1 else 0 := by
  classical
  unfold ups
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; 
  · simp

lemma ups_eq {c x : ℝ} {u : ℕ → ℝ} (hu : IsSeq c x u) (M : ℕ) : u M = x - M * c + ups c u M := by
  induction M with
  | zero => simp [hu.1, ups]
  | succ M ih =>
    rw [ups_succ]
    by_cases h : u M ≤ c
    · rw [(hu.2 M).1 h, if_pos h, ih]; push_cast; ring
    · rw [if_neg h, (hu.2 M).2 (not_le.1 h), ih]; push_cast; ring

lemma ups_mono (c : ℝ) (u : ℕ → ℝ) : Monotone (ups c u) :=
  monotone_nat_of_le_succ fun n => by rw [ups_succ]; omega

lemma ups_ceil {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (h0 : 0 < x)
    (h1 : x ≤ 1) (M : ℕ) : (ups c u M : ℤ) = 1 - ⌈x - M * c⌉ := by
  have a := ups_eq hu M
  have b := orbit01 hc.le hc1 hu h0 h1 M
  rw [b, red] at a
  have : (ups c u M : ℝ) = ((1 - ⌈x - M * c⌉ : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma step_min {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (h0 : 0 < x)
    (h1 : x ≤ 1) (N K : ℕ) (hK : ups c u (N + 1) = K) (hK1 : 1 ≤ K) (v : ℕ → ℝ)
    (hv : IsSeq (⌈1 / c⌉ - 1 / c) (red (x / c)) v) : minUpTo u N = c * minUpTo v (K - 1) := by
  have hv' : ∀ k, v k = red ((x + k) / c) := fun k => by
    rw [orbit01 (by linarith [Int.le_ceil (1 / c)]) (by linarith [Int.ceil_lt_add_one (1 / c)]) hv
      (red_pos _) (red_le _) k, ← red_add_int ((x + k) / c) (1 - ⌈x / c⌉ - k * ⌈1 / c⌉)]
    congr 1; rw [red]; push_cast; ring
  apply le_antisymm
  · obtain ⟨k, hk, e⟩ := min_mem v (K - 1)
    rw [e, hv' k]
    set t := (x + k) / c with ht
    have ht0 : 0 < t := by positivity
    have hct : c * t = x + k := by rw [ht]; field_simp
    have hz : 0 < ⌈t⌉ := Int.ceil_pos.2 ht0
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌈t⌉ - 1 by omega)
    have hn' : (⌈t⌉ : ℝ) = n + 1 := by
      have : ⌈t⌉ = (n : ℤ) + 1 := by simpa using (by omega : ⌈t⌉ = ⌈t⌉ - 1 + 1).trans (by rw [hn])
      rw [this]; push_cast; ring
    have p := mul_pos hc (red_pos t)
    have l := mul_le_mul_of_nonneg_left (red_le t) hc.le
    have e2 : c * red t = x - n * c + (k : ℤ) := by
      rw [red, hn']; push_cast; linear_combination hct
    have e3 : u n = c * red t := by
      rw [orbit01 hc.le hc1 hu h0 h1 n]
      exact red_unique k p (by linarith) e2
    have e4 : ups c u n = k := by
      have := ups_eq hu n
      rw [e3, e2] at this
      push_cast at this
      have : (ups c u n : ℝ) = k := by linarith
      exact_mod_cast this
    have e5 : n < N + 1 := by
      by_contra h
      have := ups_mono c u (not_lt.1 h)
      omega
    rw [← e3]
    exact min_le u (by omega)
  · refine le_min fun n hn => ?_
    by_cases h : u n ≤ c
    · have p : 0 < u n := pos_all hc hc1 hu h0 n
      have e := ups_eq hu n
      have e1 : ups c u (n + 1) = ups c u n + 1 := by rw [ups_succ, if_pos h]
      have e2 := ups_mono c u (show n + 1 ≤ N + 1 by omega)
      have e3 : v (ups c u n) = u n / c := by
        rw [hv']
        refine red_unique (-(n : ℤ)) (by positivity) ((div_le_one hc).2 h) ?_
        rw [e]; push_cast; field_simp; ring
      have e4 := min_le v (show ups c u n ≤ K - 1 by omega)
      rw [e3, le_div_iff₀ hc] at e4
      linarith
    · have e4 := min_le v (Nat.zero_le (K - 1))
      have e5 : v 0 ≤ 1 := by rw [hv']; exact red_le _
      push Not at h
      nlinarith

lemma min_K0 {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hu : IsSeq c x u)
    (N : ℕ) (hK : ups c u (N + 1) = 0) : minUpTo u N = x - N * c := by
  have e : ∀ n ≤ N, u n = x - n * c := fun n hn => by
    have h1 := ups_mono c u (show n ≤ N + 1 by omega)
    have h2 := ups_eq hu n
    rw [show ups c u n = 0 by omega] at h2
    simpa using h2
  refine min_eq le_rfl (e N le_rfl) fun n hn => ?_
  rw [e n hn]
  have : (n : ℝ) ≤ N := by exact_mod_cast hn
  nlinarith

lemma ups_le (c : ℝ) (u : ℕ → ℝ) (m n : ℕ) : ups c u (m + n) ≤ ups c u m + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, ups_succ]; split_ifs <;> omega

lemma min_Kfull {c x : ℝ} {u : ℕ → ℝ} (hc1 : c < 1) (hu : IsSeq c x u)
    (N : ℕ) (hK : ups c u (N + 1) = N + 1) : minUpTo u N = x := by
  refine min_eq (Nat.zero_le N) hu.1 fun n hn => ?_
  have h1 := ups_le c u n (N + 1 - n)
  rw [Nat.add_sub_cancel' (by omega), hK] at h1
  have h2 : (n : ℝ) ≤ ups c u n := by exact_mod_cast (by omega : n ≤ ups c u n)
  rw [ups_eq hu n]
  have : (0 : ℝ) ≤ n * (1 - c) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

/-! ### approximation by fractions -/

lemma residue {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (s : ℤ) :
    ∃ n : ℕ, n < q ∧ (q : ℤ) ∣ s - n * p := by
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hpq)
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h0 := Int.emod_nonneg (s * a) hq'.ne'
  have h1 := Int.emod_lt_of_pos (s * a) hq'
  have h2 := Int.emod_add_mul_ediv (s * a) q
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨n, by rw [hn] at h1; exact_mod_cast h1, s * b + (s * a / q) * p, ?_⟩
  have : (n : ℤ) = s * a - q * (s * a / q) := by rw [← hn]; linarith
  rw [this]
  linear_combination (-s) * hab

/-- Within `q` steps the rotation comes down to `2/q`. -/
lemma rate {c w : ℝ} {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (hcp : |c - p / q| < 1 / (q : ℝ) ^ 2) : ∃ n < q, red (w - n * c) ≤ 2 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · obtain rfl : q = 1 := by omega
    exact ⟨0, one_pos, (red_le _).trans (by norm_num)⟩
  have hq2 : (2 : ℝ) / q ≤ 1 := by
    rw [div_le_one hq']; exact_mod_cast h2
  set δ := c - p / q with hδ
  have hsmall : ∀ n : ℕ, n < q → |n * δ| < 1 / q := fun n hn => by
    rw [abs_mul, Nat.abs_cast]
    have a : (n : ℝ) * |δ| ≤ q * |δ| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (abs_nonneg _)
    have b : (q : ℝ) * |δ| < q * (1 / (q : ℝ) ^ 2) := mul_lt_mul_of_pos_left hcp hq'
    have e : (q : ℝ) * (1 / (q : ℝ) ^ 2) = 1 / q := by field_simp
    linarith
  have tp := red_pos (q * w)
  have tl := red_le (q * w)
  have main : ∀ i : ℤ, ∃ n < q, ∃ z : ℤ, (red (q * w) + i) / q - n * δ = w - n * c + z := fun i => by
    obtain ⟨n, hn, z, hz⟩ := residue hq hpq (⌈(q : ℝ) * w⌉ - 1 - i)
    refine ⟨n, hn, -z, ?_⟩
    have hz' : (⌈(q : ℝ) * w⌉ : ℝ) - 1 - i - n * p = q * z := by exact_mod_cast hz
    rw [hδ, red]
    push_cast
    field_simp
    linear_combination -hz'
  have e2 : (2 : ℝ) / q = 1 / q + 1 / q := by ring
  rcases le_total δ 0 with hd | hd
  · obtain ⟨n, hn, z, hz⟩ := main 0
    have hs := (abs_lt.1 (hsmall n hn)).1
    have hnd : (n : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hd
    have a1 : 0 < (red (q * w) + (0 : ℤ)) / q := by push_cast; positivity
    have a2 : (red (q * w) + (0 : ℤ)) / q ≤ 1 / q := by push_cast; gcongr; linarith
    refine ⟨n, hn, ?_⟩
    rw [red_unique z (by linarith) (by linarith) hz]
    linarith
  · obtain ⟨n, hn, z, hz⟩ := main 1
    have hs := (abs_lt.1 (hsmall n hn)).2
    have hnd : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hd
    have a1 : 1 / (q : ℝ) < (red (q * w) + (1 : ℤ)) / q := by push_cast; gcongr; linarith
    have a2 : (red (q * w) + (1 : ℤ)) / q ≤ 2 / q := by push_cast; gcongr; linarith
    refine ⟨n, hn, ?_⟩
    rw [red_unique z (by linarith) (by linarith) hz]
    linarith

lemma min_rate {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u)
    {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (hcp : |c - p / q| < 1 / (q : ℝ) ^ 2) (N : ℕ)
    (hN : entry c x + q ≤ N + 1) : minUpTo u N ≤ 2 / q := by
  obtain ⟨n, hn, h⟩ := rate (w := x - entry c x * c) hq hpq hcp
  refine (min_le u (show entry c x + n ≤ N by omega)).trans ?_
  have e : x - ((entry c x + n : ℕ) : ℝ) * c = x - entry c x * c - n * c := by push_cast; ring
  rw [after hc hc1 hu _ (Nat.le_add_right _ _), e]
  exact h

lemma min_rat {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : 0 < x)
    {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q) (hcp : c = p / q) (N : ℕ)
    (hN : entry c x + q ≤ N + 1) : minUpTo u N = red (q * x) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have tp := red_pos (q * x)
  have tl := red_le (q * x)
  obtain ⟨n, hn, z, hz⟩ := residue hq hpq (⌈(q : ℝ) * x⌉ - 1 - entry c x * p)
  have hz' : (⌈(q : ℝ) * x⌉ : ℝ) - 1 - entry c x * p - n * p = q * z := by exact_mod_cast hz
  refine min_eq (n := entry c x + n) (by omega) ?_ fun m _ => ?_
  · rw [after hc hc1 hu _ (Nat.le_add_right _ _)]
    refine red_unique (-z) (by positivity) ((div_le_one hq').2 (by linarith)) ?_
    rw [red, hcp]
    rw [hcp] at hz'
    push_cast
    field_simp
    linear_combination -hz'
  · rw [div_le_iff₀ hq']
    have h0 : 0 < u m * q := mul_pos (pos_all hc hc1 hu hx m) hq'
    by_contra h
    push Not at h
    have := red_unique (s := u m * q) (t := q * x) (-(m * p : ℤ) + ups c u m * q) h0 (by linarith) (by
      rw [ups_eq hu m, hcp]; push_cast; field_simp; ring)
    linarith

lemma small_den {c : ℝ} (hc : Irrational c) (Q : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 0 < k → k ≤ Q → ∀ j : ℤ, ε ≤ |c * k - j| := by
  induction Q with
  | zero => exact ⟨1, one_pos, fun k h1 h2 => by omega⟩
  | succ Q ih =>
    obtain ⟨ε, h0, h⟩ := ih
    have hi : Irrational (c * ((Q + 1 : ℕ) : ℝ)) := hc.mul_natCast (Nat.succ_ne_zero Q)
    have hr : 0 < |c * ((Q + 1 : ℕ) : ℝ) - round (c * ((Q + 1 : ℕ) : ℝ))| :=
      abs_pos.2 (sub_ne_zero.2 (hi.ne_int _))
    refine ⟨min ε _, lt_min h0 hr, fun k h1 h2 j => ?_⟩
    rcases Nat.lt_or_ge k (Q + 1) with h3 | h3
    · exact (min_le_left _ _).trans (h k h1 (by omega) j)
    · obtain rfl : k = Q + 1 := by omega
      exact (min_le_right _ _).trans (round_le _ _)

lemma good_frac {c : ℝ} (hc0 : 0 < c) (hc : Irrational c) (Q : ℕ) :
    ∃ p q : ℕ, Q < q ∧ Nat.Coprime p q ∧ |c - p / q| < 1 / (q : ℝ) ^ 2 := by
  obtain ⟨ε, h0, h⟩ := small_den hc Q
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le c (Nat.succ_pos n)
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrr : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have hlt : |c - r| < 1 / (r.den : ℝ) ^ 2 := by
    refine hr.trans_lt ?_
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (r.den : ℝ) ≤ n.succ := by exact_mod_cast hd
    nlinarith
  have hnum : 0 ≤ r.num := by
    by_contra hneg
    have h1 : (r.num : ℝ) ≤ -1 := by exact_mod_cast (by omega : r.num ≤ -1)
    have h2 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have h3 : (r : ℝ) ≤ -(1 / r.den) := by
      rw [hrr, ← neg_div]; gcongr
    have h4 : 1 / (r.den : ℝ) ^ 2 ≤ 1 / r.den := one_div_le_one_div_of_le hden (by nlinarith)
    have h5 := (abs_lt.1 hlt).2
    linarith
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hnum
  have hpr : (r.num : ℝ) = p := by rw [hp]; simp
  refine ⟨p, r.den, ?_, ?_, ?_⟩
  · by_contra hle
    have h1 := h r.den r.den_pos (not_lt.1 hle) r.num
    have h2 : |c * r.den - r.num| = |c - r| * r.den := by
      rw [← abs_of_pos hden, ← abs_mul, abs_of_pos hden, hrr]; congr 1; field_simp
    rw [h2] at h1
    have h3 : |c - r| * r.den ≤ 1 / ((n : ℝ) + 1) := by
      calc _ ≤ 1 / (((n.succ : ℕ) + 1 : ℝ) * r.den) * r.den := by gcongr
        _ = 1 / ((n.succ : ℕ) + 1 : ℝ) := by field_simp
        _ ≤ _ := by apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
    linarith
  · have := r.reduced
    rwa [hp] at this
  · rw [← hpr, ← hrr]; exact hlt

lemma min_irr {c x : ℝ} {u : ℕ → ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : IsSeq c x u) (hx : 0 < x)
    (hi : Irrational c) : Tendsto (minUpTo u) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 / ε)
  obtain ⟨p, q, hq, hpq, h⟩ := good_frac hc hi Q
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨entry c x + q, fun N hN => ?_⟩
  have h1 := min_rate hc hc1 hu (by omega) hpq h N (by omega)
  obtain ⟨n, -, e⟩ := min_mem u N
  have h2 : 0 < minUpTo u N := e ▸ pos_all hc hc1 hu hx n
  have h3 : (Q : ℝ) < q := by exact_mod_cast hq
  have h4 : 2 / (q : ℝ) < ε := by
    rw [div_lt_iff₀ hε] at hQ
    rw [div_lt_iff₀ hq']; nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_pos h2]; linarith

end OMA.P_mo_467195_c2

open OMA.P_mo_467195_c2

theorem OMA.solution : type_of% @OMA.S_mo_467195_c2.main := by
  classical
  intro c x u hc hc1 hu
  refine ⟨⟨fun hx N => min_low hc hc1 hu hx N, fun hx N hN => min_high hc hc1 hu hx N hN,
      fun hx => ⟨(high_entry hc hc1 hx).1, (high_entry hc hc1 hx).2, ?_,
        fun N hN => min_shift hc hc1 hu hx N hN⟩, ?_⟩,
    ⟨fun hx N => ?_, fun hx hi => min_irr hc hc1 hu hx hi,
      fun _ p q hq hpq h N hN => min_rate hc hc1 hu hq hpq h N hN,
      fun hx p q hq hpq h N hN => min_rat hc hc1 hu hx hq hpq h N hN⟩⟩
  · have h := shift hu (OMA.S_mo_467195_c2.entry c x)
    rwa [high hc hc1 hu hx _ le_rfl] at h
  · intro h0 h1 N K hK
    have e := ups_ceil hc hc1 hu h0 h1 (N + 1)
    push_cast at e
    have hK' : ups c u (N + 1) = K := by omega
    refine ⟨?_, fun h => min_K0 hc hu N (hK'.trans h), fun h => min_Kfull hc1 hu N (hK'.trans h),
      fun h v hv => step_min hc hc1 hu h0 h1 N K hK' h v hv⟩
    rw [← hK', ups]
  · obtain ⟨n, -, e⟩ := min_mem u N
    rw [e]; exact pos_all hc hc1 hu hx n
