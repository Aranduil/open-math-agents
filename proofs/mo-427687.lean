import OMAStatements.S_mo_427687

open scoped BigOperators

namespace OMA.P_mo_427687

open OMA.S_mo_427687

private noncomputable abbrev wt := weylTerm

private noncomputable abbrev dni := distNearestInt

private lemma wnn (N : ℕ) (x : ℝ) : 0 ≤ wt N x := by
  unfold wt weylTerm
  split_ifs
  · exact Nat.cast_nonneg N
  · exact le_min (Nat.cast_nonneg N) (div_nonneg zero_le_one (abs_nonneg _))

private lemma wle (N : ℕ) (x : ℝ) : wt N x ≤ N := by
  unfold wt weylTerm
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma wli (N : ℕ) {x : ℝ} (hx : 0 < dni x) :
    wt N x ≤ 1 / dni x := by
  unfold wt weylTerm
  rw [if_neg hx.ne']
  exact min_le_right _ _

private lemma dica (k : ℤ) (x : ℝ) :
    dni ((k : ℝ) + x) = dni x := by
  unfold dni distNearestInt
  rw [round_intCast_add, Int.cast_add]
  ring_nf

private lemma dgmi {x a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hax : a ≤ x) (hxb : x ≤ 1 - b) :
    min a b ≤ dni x := by
  have hx0 : 0 ≤ x := le_trans ha.le hax
  have hx1 : x ≤ 1 := le_trans hxb (sub_le_self 1 hb.le)
  have a0 := abs_sub_round x
  rw [abs_le] at a0
  have a1 : (0 : ℤ) ≤ round x := by
    by_contra hlt
    push Not at hlt
    have hle : (round x : ℝ) ≤ -1 := by
      have h1 : round x ≤ -1 := Int.le_sub_one_of_lt hlt
      exact_mod_cast h1
    linarith
  have a2 : round x ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hge : (2 : ℤ) ≤ round x := hgt
    have a3 : (2 : ℝ) ≤ (round x : ℝ) := by exact_mod_cast hge
    linarith
  have a4 : round x = 0 ∨ round x = 1 := by omega
  unfold dni distNearestInt
  rcases a4 with h0 | h1
  · rw [h0, Int.cast_zero, sub_zero, abs_of_nonneg hx0]
    exact le_trans (min_le_left _ _) hax
  · rw [h1, Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx1)]
    exact le_trans (min_le_right _ _) (by linarith)

private lemma hlt2 : (1 : ℝ) / 2 < Real.log 2 := by
  have h4 : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have a5 : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h4
  have a6 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [a6, Real.log_pow] at a5
  norm_num at a5
  linarith

private lemma smil (q N : ℕ) (hq : 1 ≤ q) (hN : 2 ≤ N) :
    ∑ r ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤
      10 * (q : ℝ) * Real.log (N : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have a7 : (0 : ℝ) < N := by linarith
  have a8 : (1 : ℝ) / 2 < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlt2 (Real.log_le_log (by norm_num) hNR)
  have a9 : 0 < Real.log (N : ℝ) := by linarith
  set R : ℕ := 2 * q / N
  have a10 : Finset.Icc 1 q = Finset.Icc 1 (min q R) ∪ Finset.Icc (R + 1) q := by
    ext r
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro ⟨hr1, hr2⟩
      by_cases hle : r ≤ R
      · left; exact ⟨hr1, le_min hr2 hle⟩
      · right; exact ⟨Nat.succ_le_of_lt (lt_of_not_ge hle), hr2⟩
    · rintro (⟨hr1, hr2⟩ | ⟨hr1, hr2⟩)
      · exact ⟨hr1, le_trans hr2 (min_le_left _ _)⟩
      · exact ⟨le_trans (Nat.le_add_left 1 R) hr1, hr2⟩
  have a11 : Disjoint (Finset.Icc 1 (min q R)) (Finset.Icc (R + 1) q) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_Icc] at hr1 hr2
    have h1 : r ≤ R := le_trans hr1.2 (min_le_right _ _)
    exact absurd hr2.1 (Nat.not_le_of_lt (Nat.lt_succ_of_le h1))
  have a12 : ∑ r ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) =
      (∑ r ∈ Finset.Icc 1 (min q R), min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))) +
      (∑ r ∈ Finset.Icc (R + 1) q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))) := by
    rw [a10, Finset.sum_union a11]
  have a13 : ∑ r ∈ Finset.Icc 1 (min q R), min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤
      4 * (q : ℝ) * Real.log (N : ℝ) := by
    have a14 : (Finset.Icc 1 (min q R)).card ≤ R := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      exact min_le_right q R
    calc ∑ r ∈ Finset.Icc 1 (min q R), min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))
      _ ≤ ∑ _r ∈ Finset.Icc 1 (min q R), (N : ℝ) := by
        gcongr; exact min_le_left _ _
      _ = ((Finset.Icc 1 (min q R)).card : ℝ) * (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (N : ℝ) := by
        gcongr
      _ ≤ (2 * (q : ℝ) / (N : ℝ)) * (N : ℝ) := by
        gcongr
        have a15 : R * N ≤ 2 * q := Nat.div_mul_le_self (2 * q) N
        have a16 : (R : ℝ) * (N : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast a15
        exact (le_div_iff₀ a7).mpr a16
      _ = 2 * (q : ℝ) := by field_simp
      _ ≤ 4 * (q : ℝ) * Real.log (N : ℝ) := by nlinarith
  have a17 : ∑ r ∈ Finset.Icc (R + 1) q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤
      6 * (q : ℝ) * Real.log (N : ℝ) := by
    by_cases hRq : q < R + 1
    · have a18 : Finset.Icc (R + 1) q = ∅ := Finset.Icc_eq_empty (not_le.mpr hRq)
      rw [a18, Finset.sum_empty]
      positivity
    push Not at hRq
    have a19 : ∑ r ∈ Finset.Icc (R + 1) q, (r : ℝ)⁻¹ =
        ((harmonic q : ℚ) : ℝ) - ((harmonic R : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
      push_cast
      have a20 : Finset.Icc 1 R ⊆ Finset.Icc 1 q :=
        Finset.Icc_subset_Icc_right (Nat.le_of_succ_le hRq)
      have a21 := Finset.sum_sdiff a20 (f := fun r : ℕ => (r : ℝ)⁻¹)
      have a22 : Finset.Icc 1 q \ Finset.Icc 1 R = Finset.Icc (R + 1) q := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · intro ⟨⟨hx1, hx2⟩, hnot⟩
          exact ⟨Nat.succ_le_of_lt (lt_of_not_ge fun h => hnot ⟨hx1, h⟩), hx2⟩
        · intro ⟨hx1, hx2⟩
          exact ⟨⟨le_trans (Nat.le_add_left 1 R) hx1, hx2⟩, fun ⟨_, h⟩ => Nat.not_le_of_lt hx1 h⟩
      rw [a22] at a21
      linarith
    have a23 : ((harmonic q : ℚ) : ℝ) - ((harmonic R : ℚ) : ℝ) ≤
        1 + Real.log (q : ℝ) - Real.log ((R + 1 : ℕ) : ℝ) := by
      have h1 := harmonic_le_one_add_log q
      have h2 := log_add_one_le_harmonic R
      linarith
    have a24 : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    have a25 : 1 + Real.log (q : ℝ) - Real.log ((R + 1 : ℕ) : ℝ) ≤
        3 * Real.log (N : ℝ) := by
      rw [add_sub_assoc, ← Real.log_div hqR.ne' a24.ne']
      have a26 : (q : ℝ) / ((R + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hlt : 2 * q < (R + 1) * N := by
          have h0 : 0 < N := by omega
          simpa [R, Nat.add_comm, Nat.mul_comm] using Nat.lt_mul_div_succ (2 * q) h0
        have a27 : 2 * (q : ℝ) < ((R + 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hlt
        rw [div_le_iff₀ a24]
        nlinarith
      have a28 : 0 < (q : ℝ) / ((R + 1 : ℕ) : ℝ) := div_pos hqR a24
      have a29 : Real.log ((q : ℝ) / ((R + 1 : ℕ) : ℝ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log a28 a26
      linarith
    calc ∑ r ∈ Finset.Icc (R + 1) q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))
      _ ≤ ∑ r ∈ Finset.Icc (R + 1) q, 2 * (q : ℝ) / (r : ℝ) := by
        gcongr; exact min_le_right _ _
      _ = 2 * (q : ℝ) * ∑ r ∈ Finset.Icc (R + 1) q, (r : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      _ ≤ 2 * (q : ℝ) * (3 * Real.log (N : ℝ)) := by
        gcongr
        exact a19 ▸ a23.trans a25
      _ = 6 * (q : ℝ) * Real.log (N : ℝ) := by ring
  linarith

private lemma bpw (α : ℝ) (l : ℤ) (q : ℕ) (hq : 8 ≤ q)
    (hap : |α - (l : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (B N j : ℕ) (hj : j < q)
    (u : ℤ) (r : ℕ) (a64 : (r : ℤ) = (u + (j : ℤ) * l) % (q : ℤ))
    (a62 : 3 ≤ r) (a63 : r ≤ q - 3)
    (hu : |(q : ℝ) * ((B : ℝ) * α) - (u : ℝ)| ≤ 1 / 2) :
    wt N (((B + j : ℕ) : ℝ) * α) ≤
      min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set β : ℝ := (B : ℝ) * α
  set k' : ℤ := (u + (j : ℤ) * l) / (q : ℤ)
  have a30 : (q : ℤ) * k' + (r : ℤ) = u + (j : ℤ) * l := by
    rw [a64]
    exact Int.mul_ediv_add_emod (u + (j : ℤ) * l) (q : ℤ)
  set eps : ℝ := ((q : ℝ) * β - (u : ℝ)) + (j : ℝ) * ((q : ℝ) * (α - (l : ℝ) / (q : ℝ)))
  have a31 : |(j : ℝ) * ((q : ℝ) * (α - (l : ℝ) / (q : ℝ)))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_mul, abs_of_nonneg hqR.le]
    have hjq : (j : ℝ) ≤ q := by exact_mod_cast hj.le
    calc (j : ℝ) * ((q : ℝ) * |α - (l : ℝ) / (q : ℝ)|)
      _ ≤ (q : ℝ) * ((q : ℝ) * (1 / ((q : ℝ) ^ 2))) := by gcongr
      _ = 1 := by field_simp
  have a32 : |eps| ≤ 3 / 2 := by
    have a33 := abs_add_le ((q : ℝ) * β - (u : ℝ)) ((j : ℝ) * ((q : ℝ) * (α - (l : ℝ) / (q : ℝ))))
    linarith
  rw [abs_le] at a32
  have a34 : ((B + j : ℕ) : ℝ) * α = (k' : ℝ) + ((r : ℝ) + eps) / (q : ℝ) := by
    push_cast
    have a35 : (q : ℝ) * (k' : ℝ) + (r : ℝ) = (u : ℝ) + (j : ℝ) * (l : ℝ) := by
      exact_mod_cast a30
    dsimp [eps, β]
    field_simp
    nlinarith
  have a36 : dni (((B + j : ℕ) : ℝ) * α) =
      dni (((r : ℝ) + eps) / (q : ℝ)) := by
    rw [a34, dica]
  have a37 : (0 : ℝ) < (r : ℝ) / (2 * (q : ℝ)) := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  have a38 : (0 : ℝ) < ((q - r : ℕ) : ℝ) / (2 * (q : ℝ)) := by
    have : (0 : ℝ) < (q - r : ℕ) := by exact_mod_cast (by omega : 0 < q - r)
    positivity
  have hax : (r : ℝ) / (2 * (q : ℝ)) ≤ ((r : ℝ) + eps) / (q : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hqR]
    have hrR : (3 : ℝ) ≤ r := by exact_mod_cast a62
    nlinarith
  have hxb : ((r : ℝ) + eps) / (q : ℝ) ≤ 1 - ((q - r : ℕ) : ℝ) / (2 * (q : ℝ)) := by
    have a39 : ((q - r : ℕ) : ℝ) = (q : ℝ) - (r : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
    have a40 : (3 : ℝ) ≤ ((q - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ q - r)
    rw [a39]
    rw [le_sub_iff_add_le, div_add_div _ _ hqR.ne' (by positivity), div_le_one (by positivity)]
    nlinarith
  have a41 : min ((r : ℝ) / (2 * (q : ℝ))) (((q - r : ℕ) : ℝ) / (2 * (q : ℝ))) ≤
      dni (((B + j : ℕ) : ℝ) * α) := by
    rw [a36]
    exact dgmi a37 a38 hax hxb
  have a42 : 0 < dni (((B + j : ℕ) : ℝ) * α) :=
    lt_of_lt_of_le (lt_min a37 a38) a41
  have a43 := wli N a42
  have a44 := wle N (((B + j : ℕ) : ℝ) * α)
  rcases le_total ((r : ℝ) / (2 * (q : ℝ))) (((q - r : ℕ) : ℝ) / (2 * (q : ℝ))) with hlr | hrl
  · rw [min_eq_left hlr] at a41
    have a45 : 1 / dni (((B + j : ℕ) : ℝ) * α) ≤ 2 * (q : ℝ) / (r : ℝ) := by
      calc 1 / dni (((B + j : ℕ) : ℝ) * α)
        _ ≤ 1 / ((r : ℝ) / (2 * (q : ℝ))) := one_div_le_one_div_of_le a37 a41
        _ = 2 * (q : ℝ) / (r : ℝ) := by rw [one_div_div]
    have a2 : wt N (((B + j : ℕ) : ℝ) * α) ≤ min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) :=
      le_min a44 (le_trans a43 a45)
    have a46 : 0 ≤ min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) :=
      le_min (Nat.cast_nonneg N) (by positivity)
    linarith
  · rw [min_eq_right hrl] at a41
    have a47 : 1 / dni (((B + j : ℕ) : ℝ) * α) ≤
        2 * (q : ℝ) / ((q - r : ℕ) : ℝ) := by
      calc 1 / dni (((B + j : ℕ) : ℝ) * α)
        _ ≤ 1 / (((q - r : ℕ) : ℝ) / (2 * (q : ℝ))) := one_div_le_one_div_of_le a38 a41
        _ = 2 * (q : ℝ) / ((q - r : ℕ) : ℝ) := by rw [one_div_div]
    have a48 : wt N (((B + j : ℕ) : ℝ) * α) ≤
        min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) :=
      le_min a44 (le_trans a43 a47)
    have a49 : 0 ≤ min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) :=
      le_min (Nat.cast_nonneg N) (by positivity)
    linarith

private lemma bsl (α : ℝ) (l : ℤ) (q : ℕ) (hq : 0 < q)
    (hlq : Nat.Coprime l.natAbs q)
    (hap : |α - (l : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (B N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.range q, wt N (((B + j : ℕ) : ℝ) * α) ≤
      20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have a7 : (0 : ℝ) < N := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have a9 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  by_cases hq8 : q < 8
  · calc ∑ j ∈ Finset.range q, wt N (((B + j : ℕ) : ℝ) * α)
      _ ≤ ∑ _j ∈ Finset.range q, (N : ℝ) := by
        gcongr; exact wle N _
      _ = (q : ℝ) * (N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 7 * (N : ℝ) := by
        gcongr
        have : q ≤ 7 := by omega
        exact_mod_cast this
      _ ≤ 20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by nlinarith [mul_nonneg hqR.le a9]
  push Not at hq8
  set u : ℤ := round ((q : ℝ) * ((B : ℝ) * α))
  have hu : |(q : ℝ) * ((B : ℝ) * α) - (u : ℝ)| ≤ 1 / 2 := abs_sub_round _
  let phi : ℕ → ℕ := fun j => ((u + (j : ℤ) * l) % (q : ℤ)).toNat
  have a50 : ∀ j ∈ Finset.range q, phi j ∈ Finset.range q := by
    intro j _
    rw [Finset.mem_range]
    have a51 : 0 ≤ (u + (j : ℤ) * l) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have a52 : (u + (j : ℤ) * l) % (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    exact (Int.toNat_lt a51).mpr a52
  have a53 : Set.InjOn phi (Finset.range q) := by
    intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    have hm1 : 0 ≤ (u + (j1 : ℤ) * l) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have hm2 : 0 ≤ (u + (j2 : ℤ) * l) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    have a54 : (u + (j1 : ℤ) * l) % (q : ℤ) = (u + (j2 : ℤ) * l) % (q : ℤ) := by
      dsimp [phi] at heq
      omega
    have a55 : (q : ℤ) ∣ ((j1 : ℤ) - (j2 : ℤ)) * l := by
      have a20 : (u + (j1 : ℤ) * l) - (u + (j2 : ℤ) * l) = ((j1 : ℤ) - (j2 : ℤ)) * l := by ring
      rw [← a20, Int.dvd_iff_emod_eq_zero, Int.sub_emod, a54, sub_self, Int.zero_emod]
    have a56 : q ∣ ((j1 : ℤ) - (j2 : ℤ)).natAbs * l.natAbs := by
      have := Int.natCast_dvd.mp a55
      simpa [Int.natAbs_mul] using this
    have a57 : q ∣ ((j1 : ℤ) - (j2 : ℤ)).natAbs :=
      hlq.symm.dvd_of_dvd_mul_right a56
    have a58 : ((j1 : ℤ) - (j2 : ℤ)).natAbs < q := by omega
    have a59 : ((j1 : ℤ) - (j2 : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt a57 a58
    omega
  have a60 : (Finset.range q).image phi = Finset.range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      exact a50 j hj
    · rw [Finset.card_image_of_injOn a53]
  let termR : ℕ → ℝ := fun r =>
    if r ≤ 2 ∨ q - 2 ≤ r then (N : ℝ)
    else min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ))
  have a61 : ∀ j ∈ Finset.range q,
      wt N (((B + j : ℕ) : ℝ) * α) ≤ termR (phi j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [termR]
    split_ifs with hbad
    · exact wle N _
    · push Not at hbad
      have a62 : 3 ≤ phi j := by omega
      have a63 : phi j ≤ q - 3 := by omega
      have a64 : (phi j : ℤ) = (u + (j : ℤ) * l) % (q : ℤ) := by
        dsimp [phi]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))
      exact bpw α l q hq8 hap B N j hj u (phi j) a64 a62 a63 hu
  have a65 : ∑ j ∈ Finset.range q, wt N (((B + j : ℕ) : ℝ) * α) ≤
      ∑ r ∈ Finset.range q, termR r := by
    calc ∑ j ∈ Finset.range q, wt N (((B + j : ℕ) : ℝ) * α)
      _ ≤ ∑ j ∈ Finset.range q, termR (phi j) := Finset.sum_le_sum a61
      _ = ∑ r ∈ (Finset.range q).image phi, termR r := by
        rw [Finset.sum_image (fun a ha b hb hab => a53 ha hb hab)]
      _ = ∑ r ∈ Finset.range q, termR r := by rw [a60]
  have a66 : (Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r) ⊆
      {0, 1, 2, q - 2, q - 1} := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have a67 : ((Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r)).card ≤ 5 := by
    have h5 : ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 5 := by
      have h1 : ({q - 1} : Finset ℕ).card ≤ 1 := by simp
      have h2 : ({q - 2, q - 1} : Finset ℕ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have h3 : ({2, q - 2, q - 1} : Finset ℕ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have h4 : ({1, 2, q - 2, q - 1} : Finset ℕ).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (by omega)
      exact (Finset.card_insert_le _ _).trans (by omega)
    exact (Finset.card_le_card a66).trans h5
  have a68 : ∑ r ∈ Finset.range q, termR r =
      (∑ _r ∈ (Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r), (N : ℝ)) +
      (∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        (min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => r ≤ 2 ∨ q - 2 ≤ r)]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      dsimp only [termR]
      rw [if_pos hr.2]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_filter] at hr
      dsimp only [termR]
      rw [if_neg hr.2]
  have a69 : ∑ _r ∈ (Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r), (N : ℝ) ≤
      5 * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have a70 : (((Finset.range q).filter (fun r => r ≤ 2 ∨ q - 2 ≤ r)).card : ℝ) ≤ 5 := by
      exact_mod_cast a67
    gcongr
  have a71 : (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)) ⊆ Finset.Icc 1 q := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  have a72 :
      ((Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r))).image (fun r => q - r) ⊆
        Finset.Icc 1 q := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  have a73 :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := by
    calc ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
          min (N : ℝ) (2 * (q : ℝ) / (r : ℝ))
      _ ≤ ∑ r ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg a71
          (fun r _ _ => le_min a7.le (by positivity))
      _ ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := smil q N hq hN
  have a74 :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ)) ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := by
    have a75 : Set.InjOn (fun r => q - r)
        ((Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r))) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    calc ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
          min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ))
      _ = ∑ s ∈ ((Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r))).image (fun r => q - r),
          min (N : ℝ) (2 * (q : ℝ) / (s : ℝ)) := by
        rw [Finset.sum_image (fun a ha b hb hab => a75 ha hb hab)]
      _ ≤ ∑ s ∈ Finset.Icc 1 q, min (N : ℝ) (2 * (q : ℝ) / (s : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg a72
          (fun s _ _ => le_min a7.le (by positivity))
      _ ≤ 10 * (q : ℝ) * Real.log (N : ℝ) := smil q N hq hN
  have a76 :
      ∑ r ∈ (Finset.range q).filter (fun r => ¬(r ≤ 2 ∨ q - 2 ≤ r)),
        (min (N : ℝ) (2 * (q : ℝ) / (r : ℝ)) + min (N : ℝ) (2 * (q : ℝ) / ((q - r : ℕ) : ℝ))) ≤
      20 * (q : ℝ) * Real.log (N : ℝ) := by
    rw [Finset.sum_add_distrib]
    linarith
  linarith

private lemma sbssn {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have a77 : t i ∪ s.biUnion t = t i ∪ (s.biUnion t \ t i) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have a11 : Disjoint (t i) (s.biUnion t \ t i) := disjoint_sdiff_self_right
    calc ∑ x ∈ t i ∪ s.biUnion t, f x
      _ = ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t \ t i, f x := by
        rw [a77, Finset.sum_union a11]
      _ ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x))
      _ ≤ ∑ x ∈ t i, f x + ∑ j ∈ s, ∑ x ∈ t j, f x := add_le_add le_rfl ih

end OMA.P_mo_427687

open OMA.S_mo_427687 OMA.P_mo_427687

theorem OMA.solution : type_of% @OMA.S_mo_427687.main := by
  refine ⟨20, by norm_num, ?_⟩
  intro α l q hq hlq hap M N P a _hM hN _hP _hPM
  have a20 : (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]) ⊆ Finset.Icc 1 M :=
    Finset.filter_subset _ _
  have a78 :
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]), wt N ((m : ℝ) * α) ≤
        ∑ m ∈ Finset.Icc 1 M, wt N ((m : ℝ) * α) :=
    Finset.sum_le_sum_of_subset_of_nonneg a20 (fun m _ _ => wnn N ((m : ℝ) * α))
  let blocks : Finset ℕ := Finset.range (M / q + 1)
  have a79 : Finset.Icc 1 M ⊆
      blocks.biUnion (fun k => (Finset.range q).image (fun j => k * q + 1 + j)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_biUnion]
    refine ⟨(m - 1) / q, ?_, ?_⟩
    · rw [Finset.mem_range]
      have a26 : (m - 1) / q ≤ M / q := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_image]
      refine ⟨(m - 1) % q, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.mod_lt (m - 1) hq
      · have hqm := Nat.div_add_mod (m - 1) q
        rw [Nat.mul_comm] at hqm
        omega
  have a80 :
      ∑ m ∈ Finset.Icc 1 M, wt N ((m : ℝ) * α) ≤
        ∑ k ∈ blocks, ∑ j ∈ Finset.range q, wt N (((k * q + 1 + j : ℕ) : ℝ) * α) := by
    calc ∑ m ∈ Finset.Icc 1 M, wt N ((m : ℝ) * α)
      _ ≤ ∑ m ∈ blocks.biUnion (fun k => (Finset.range q).image (fun j => k * q + 1 + j)),
          wt N ((m : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg a79 (fun m _ _ => wnn N ((m : ℝ) * α))
      _ ≤ ∑ k ∈ blocks, ∑ m ∈ (Finset.range q).image (fun j => k * q + 1 + j),
          wt N ((m : ℝ) * α) :=
        sbssn blocks _ _ (fun m => wnn N ((m : ℝ) * α))
      _ = ∑ k ∈ blocks, ∑ j ∈ Finset.range q, wt N (((k * q + 1 + j : ℕ) : ℝ) * α) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image]
        intro j1 _ j2 _ heq
        dsimp only at heq
        omega
  have a81 : ∀ k ∈ blocks,
      ∑ j ∈ Finset.range q, wt N (((k * q + 1 + j : ℕ) : ℝ) * α) ≤
        20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
    intro k _
    exact bsl α l q hq hlq hap (k * q + 1) N hN
  have a82 :
      ∑ k ∈ blocks, ∑ j ∈ Finset.range q, wt N (((k * q + 1 + j : ℕ) : ℝ) * α) ≤
        ((M / q + 1 : ℕ) : ℝ) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) := by
    calc ∑ k ∈ blocks, ∑ j ∈ Finset.range q, wt N (((k * q + 1 + j : ℕ) : ℝ) * α)
      _ ≤ ∑ _k ∈ blocks, (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) :=
        Finset.sum_le_sum a81
      _ = ((M / q + 1 : ℕ) : ℝ) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have a83 : ((M / q + 1 : ℕ) : ℝ) ≤ 1 + (M : ℝ) / (q : ℝ) := by
    have a15 : (M / q : ℕ) * q ≤ M := Nat.div_mul_le_self M q
    have a16 : ((M / q : ℕ) : ℝ) * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast a15
    have a84 : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := (le_div_iff₀ hqR).mpr a16
    push_cast
    linarith
  have a85 : 0 ≤ 20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have a5 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    positivity
  calc ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ≡ a [MOD P]), wt N ((m : ℝ) * α)
    _ ≤ ∑ m ∈ Finset.Icc 1 M, wt N ((m : ℝ) * α) := a78
    _ ≤ ∑ k ∈ blocks, ∑ j ∈ Finset.range q, wt N (((k * q + 1 + j : ℕ) : ℝ) * α) :=
      a80
    _ ≤ ((M / q + 1 : ℕ) : ℝ) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) := a82
    _ ≤ (1 + (M : ℝ) / (q : ℝ)) * (20 * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right a83 a85
    _ = 20 * (1 + (M : ℝ) / (q : ℝ)) * ((N : ℝ) + (q : ℝ) * Real.log (N : ℝ)) := by ring
