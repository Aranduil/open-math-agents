import OMAStatements.S_oeis_a351723_c2

/-!
# A351723: statement 3 proved, statement 2 reduced to integral points on Markoff-type surfaces

Credit: @doncan-orozco

* Statement 3 holds: squares and squares plus one lie in `S` (argument of the accepted
  reduction of oeis-a351723, credited below).
* Statement 2 follows from H2 with limit 12/7. No element of `S` is 3 mod 4 or 3, 6 mod 9
  (a residue check), so the admissible numbers below N, 7N/12 + O(1) of them, contain `S`.
  H2 says that all but o(N) of them lie in `S`; then #(S below N) / N tends to 7/12, and
  a(n) / n tends to 12/7 through `Nat.count (Nat.nth n) = n`.
* H2 is known on paper. Flipping z to -z maps `S` to the k for which
  X^2 + Y^2 + Z^2 - XYZ = k has an integral point: a Vieta descent (z to xy - z) takes every
  point with positive coordinates to one with a coordinate at most 0. Ghosh and Sarnak,
  Integral points on Markoff type cubic surfaces (Invent. Math. 229, 2022, arXiv:1706.06712),
  prove that the Hasse principle holds for almost all k; Mishra (arXiv:2408.06846) bounds the
  failures with |k| at most A by A / (log A)^(2 - eps). The local conditions are exactly the
  admissible residues above.
* H1 is statement 1 unchanged. H2 implies it for all large n, but no explicit threshold is
  known. A computation confirms it for every element of `S` below 10^7, where
  a(n) / n is about 1.90, decreasing towards 12/7.
-/
namespace OMA.R_oeis_a351723_c2_R1

open OMA.S_oeis_a351723_c2
open Filter Topology

/-- Statement 1 as it stands. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → a n < 2 * n

/-- Almost all admissible k (not 3 mod 4, not 3 or 6 mod 9) lie in `S`. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    ({k : ℕ | k < N ∧ k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6 ∧ k ∉ S}.ncard : ℝ) / N) atTop (𝓝 0)

theorem mod9_key : ∀ u v w : ZMod 9, u ^ 2 + v ^ 2 + w ^ 2 + u * v * w ≠ 3 ∧
    u ^ 2 + v ^ 2 + w ^ 2 + u * v * w ≠ 6 := by decide

theorem mod4_key : ∀ u v w : ZMod 4, u ^ 2 + v ^ 2 + w ^ 2 + u * v * w ≠ 3 := by decide

theorem mem_adm {k : ℕ} (hk : k ∈ S) : k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6 := by
  obtain ⟨x, y, z, rfl⟩ := hk
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : ((x ^ 2 + y ^ 2 + z ^ 2 + x * y * z : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simpa using h)
    push_cast at h'
    exact mod4_key _ _ _ h'
  · intro h
    have h' : ((x ^ 2 + y ^ 2 + z ^ 2 + x * y * z : ℕ) : ZMod 9) = ((3 : ℕ) : ZMod 9) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simpa using h)
    push_cast at h'
    exact (mod9_key _ _ _).1 h'
  · intro h
    have h' : ((x ^ 2 + y ^ 2 + z ^ 2 + x * y * z : ℕ) : ZMod 9) = ((6 : ℕ) : ZMod 9) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simpa using h)
    push_cast at h'
    exact (mod9_key _ _ _).2 h'


theorem adm_shift (q k : ℕ) :
    ((36 * q + k) % 4 ≠ 3 ∧ (36 * q + k) % 9 ≠ 3 ∧ (36 * q + k) % 9 ≠ 6) ↔
    (k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) := by
  have h4 : (36 * q + k) % 4 = k % 4 := by omega
  have h9 : (36 * q + k) % 9 = k % 9 := by omega
  rw [h4, h9]

theorem count36 (q : ℕ) :
    Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) (36 * q) = 21 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 36 * (q + 1) = 36 * q + 36 by ring, Nat.count_add, ih]
    have h36 : Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) 36 = 21 := by decide
    simp only [adm_shift]
    rw [h36]; ring

theorem count_adm_bounds (N : ℕ) :
    21 * (N / 36) ≤ Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N ∧
    Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N ≤ 21 * (N / 36) + 36 := by
  have hN : N = 36 * (N / 36) + N % 36 := (Nat.div_add_mod N 36).symm
  have hr : N % 36 < 36 := Nat.mod_lt _ (by norm_num)
  have e := Nat.count_add (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) (36 * (N / 36)) (N % 36)
  rw [← hN, count36] at e
  have hle := Nat.count_le (p := fun k => (36 * (N / 36) + k) % 4 ≠ 3 ∧
    (36 * (N / 36) + k) % 9 ≠ 3 ∧ (36 * (N / 36) + k) % 9 ≠ 6) (n := N % 36)
  omega

theorem adm_density :
    Tendsto (fun N : ℕ =>
      (Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N : ℝ) / N) atTop (𝓝 (7 / 12)) := by
  -- |count N - 7N/12| ≤ 57
  have hb : ∀ N : ℕ, |(Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N : ℝ) -
      7 / 12 * N| ≤ 57 := by
    intro N
    obtain ⟨h1, h2⟩ := count_adm_bounds N
    have hd : (N / 36 : ℕ) * 36 ≤ N := Nat.div_mul_le_self N 36
    have hd2 : N < (N / 36 + 1) * 36 := by
      have := Nat.lt_div_mul_add (a := N) (b := 36) (by norm_num); linarith
    have r1 : (21 * (N / 36 : ℕ) : ℝ) ≤ Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N := by
      exact_mod_cast h1
    have r2 : (Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N : ℝ) ≤
        21 * (N / 36 : ℕ) + 36 := by exact_mod_cast h2
    have r3 : ((N / 36 : ℕ) : ℝ) * 36 ≤ N := by exact_mod_cast hd
    have r4 : (N : ℝ) < ((N / 36 : ℕ) + 1) * 36 := by exact_mod_cast hd2
    rw [abs_le]; constructor <;> nlinarith
  have hz : Tendsto (fun N : ℕ => (57 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 57
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hz
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, show (Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N : ℝ) / N
      - 7 / 12 = ((Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N : ℝ) - 7 / 12 * N) / N
      by field_simp, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right (hb N) hNr.le

open Classical in
theorem count_split (N : ℕ) :
    Nat.count (fun k => k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) N =
    Nat.count (· ∈ S) N + Nat.count (fun k => (k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) ∧ k ∉ S) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Nat.count_succ, ih]
    by_cases hS : N ∈ S
    · have := mem_adm hS
      simp [hS, this]; omega
    · by_cases hA : N % 4 ≠ 3 ∧ N % 9 ≠ 3 ∧ N % 9 ≠ 6
      · simp [hS, hA]; omega
      · simp only [hS, hA, if_false, false_and]; omega

open Classical in
theorem ncard_eq (N : ℕ) :
    {k : ℕ | k < N ∧ k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6 ∧ k ∉ S}.ncard =
    Nat.count (fun k => (k % 4 ≠ 3 ∧ k % 9 ≠ 3 ∧ k % 9 ≠ 6) ∧ k ∉ S) N := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  tauto

open Classical in
theorem S_density (h2 : H2) :
    Tendsto (fun N : ℕ => (Nat.count (· ∈ S) N : ℝ) / N) atTop (𝓝 (7 / 12)) := by
  have h := adm_density.sub h2
  rw [sub_zero] at h
  refine h.congr (fun N => ?_)
  rw [ncard_eq, count_split]
  push_cast
  ring

theorem S_infinite : (Set.ofPred (· ∈ S)).Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun x => ?_)
  exact ⟨(x + 1) ^ 2, ⟨x + 1, 0, 0, by simp⟩, by nlinarith⟩

open Classical in
theorem limit_of_H2 (h2 : H2) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (12 / 7)) := by
  have hinf := S_infinite
  have hmono : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hinf
  have htop : Tendsto (Nat.nth (· ∈ S)) atTop atTop := hmono.tendsto_atTop
  have hc := (S_density h2).comp htop
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) / (Nat.nth (· ∈ S) m)) atTop (𝓝 (7 / 12)) := by
    refine hc.congr (fun m => ?_)
    simp only [Function.comp_apply, Nat.count_nth_of_infinite hinf]
  have h2' : Tendsto (fun m : ℕ => (Nat.nth (· ∈ S) m : ℝ) / m) atTop (𝓝 (12 / 7)) := by
    have := h1.inv₀ (by norm_num)
    rw [show ((7 : ℝ) / 12)⁻¹ = 12 / 7 by norm_num] at this
    refine this.congr (fun m => ?_)
    simp [inv_div]
  have h3 : Tendsto (fun m : ℕ => (Nat.nth (· ∈ S) m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop
      (𝓝 (12 / 7)) := by
    have hm := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 : ℝ)
    have := h2'.mul hm
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm0
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    push_cast
    field_simp
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine h3.congr (fun m => ?_)
  simp [a]

-- Statement 3. Source: the accepted reduction reductions/oeis-a351723.R1.lean
-- (@Air-crypto), same `S` and `a`: squares and squares plus one lie in `S`.

theorem square_mem (t : ℕ) : t ^ 2 ∈ S :=
  ⟨t, 0, 0, by simp⟩

theorem sq_succ_mem (t : ℕ) : t ^ 2 + 1 ∈ S :=
  ⟨t, 1, 0, by simp⟩

theorem eight_mem : 8 ∈ S := ⟨2, 2, 0, by norm_num⟩

theorem two_values_above {x : ℕ} (hx : 2 ≤ x) :
    ∃ u v : ℕ, u ∈ S ∧ v ∈ S ∧ x < u ∧ u < v ∧ v ≤ 2 * x + 1 := by
  have h4 : 4 ∈ S := by simpa using (square_mem 2)
  have h5 : 5 ∈ S := by simpa using (sq_succ_mem 2)
  have h9 : 9 ∈ S := by simpa using (square_mem 3)
  have h10 : 10 ∈ S := by simpa using (sq_succ_mem 3)
  by_cases h : x < 9
  · by_cases h' : x < 4
    · exact ⟨4, 5, h4, h5, h', by decide, by omega⟩
    by_cases h'' : x = 4
    · exact ⟨5, 8, h5, eight_mem, by omega, by decide, by omega⟩
    by_cases h''' : x < 8
    · exact ⟨8, 9, eight_mem, h9, h''', by decide, by omega⟩
    exact ⟨9, 10, h9, h10, h, by decide, by omega⟩
  let t := Nat.sqrt x
  have ht : 3 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have htsq : t ^ 2 ≤ x := Nat.sqrt_le' x
  have hnext : x < (t + 1) ^ 2 := Nat.lt_succ_sqrt' x
  refine ⟨(t + 1) ^ 2, (t + 1) ^ 2 + 1, square_mem _, sq_succ_mem _, hnext, by omega, ?_⟩
  nlinarith [Nat.mul_le_mul_right t ht]

theorem subadditivity (n : ℕ) (hn : 4 < n) :
    a n ≤ a (n - 1) + a (n - 2) := by
  have hinf : (Set.ofPred (· ∈ S)).Infinite := S_infinite
  have hx : 2 ≤ a (n - 2) := by
    have h := Nat.le_nth (p := (· ∈ S)) (n := n - 2 - 1) (fun hf => (hinf hf).elim)
    unfold a
    omega
  have hxy : a (n - 2) < a (n - 1) := Nat.nth_strictMono hinf (by omega)
  obtain ⟨u, v, hu, hv, hxu, huv, hvx⟩ := two_values_above hx
  obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ S)) hu
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ S)) hv
  have hxi : n - 2 - 1 < i := (Nat.nth_lt_nth hinf).1 (hi ▸ hxu)
  have hij : i < j := (Nat.nth_lt_nth hinf).1 (by simpa only [hi, hj] using huv)
  have hzv : a n ≤ v := by
    rw [← hj]
    exact (Nat.nth_le_nth hinf).2 (by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351723_c2.main := by
  intro h1 h2
  exact ⟨h1, ⟨12 / 7, limit_of_H2 h2⟩, subadditivity⟩

end OMA.R_oeis_a351723_c2_R1
