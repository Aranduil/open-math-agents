import OMAReductions.R_mo_514243_R3_H2_R1_H2_R1
import Mathlib

/-!
# The minimum discrepancy in Pascal's triangle for 302 to 602 rows

Based on @moopmopper's proofs/mo-514243.R3.H2.R1.H1.lean (PR 358947).
The real-to-integer argument is due to @wispiANt (PR 124338). The
packed Pascal sums and wedge bounds are adapted from @YevhenDiachenko0
(proofs/mo-514243.R2.H1.lean). The pivot method comes from
@YOHSUKE-TAKAHASHI's mse-4815847.R1.H1. The sharp upper bound is
Dunham's construction (MSE comment 10263399 on question 4815847).

Here we generate new certificates by sweeping the weighted median of
k + t*r in decreasing t. The sweep only suggests witnesses. The new
streaming verifier proves coverage by induction on the number of cones,
using the sign of a determinant to select a cone or continue the scan.
Two closed wedges at the pivot must each contain more than half the
total weight. We check both, truncating packed rows before bit extraction.
Reflection and sign reversal recover the other directions.

The verifier uses the following binary encoding from the low end.
A set bit introduces four 10-bit fields k, n+1-r, b, a+384 for the pivot
(r,k) and the next normal (a,b). A clear bit predicts a unit decrease
of the slope and a switch between the last two rows. Neither the pivot
locations nor any regularity of these steps need to be trusted.
-/


namespace PascalCut602

open OMA.S_mo_514243

private lemma choose_slope (N : ℤ) (hN : 2 ≤ N) (t : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) :
    ∃ u v : ℤ, -2*N ≤ u ∧ u ≤ 2*N ∧ 0 < v ∧ v ≤ 2*N ∧
      ∀ i j : ℤ, -N ≤ i → i ≤ N → -N ≤ j → j ≤ N →
        t * (i : ℝ) + (j : ℝ) < 0 → u*i + v*j < 0 := by
  classical
  let K := Finset.Icc (-N) N ×ˢ Finset.Icc (1:ℤ) N
  let val (p : ℤ × ℤ) := (p.1 : ℝ) / p.2
  let L := K.filter (fun p => val p < t)
  let U := K.filter (fun p => t < val p)
  have hL : (-2,1) ∈ L := by
    simp only [L, K, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega,by omega⟩,by norm_num,by omega⟩,?_⟩
    norm_num [val]
    linarith [ht.1]
  have hU : (2,1) ∈ U := by
    simp only [U, K, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega,by omega⟩,by norm_num,by omega⟩,?_⟩
    norm_num [val]
    linarith [ht.2]
  obtain ⟨lo, hlo, hmax⟩ := L.exists_max_image val ⟨_, hL⟩
  obtain ⟨hi, hhi, hmin⟩ := U.exists_min_image val ⟨_, hU⟩
  obtain ⟨⟨⟨hl₁,hl₂⟩,hl₃,hl₄⟩,hlt⟩ :
      ((-N ≤ lo.1 ∧ lo.1 ≤ N) ∧ 1 ≤ lo.2 ∧ lo.2 ≤ N) ∧ val lo < t := by
    simpa [L, K] using hlo
  obtain ⟨⟨⟨hh₁,hh₂⟩,hh₃,hh₄⟩,htl⟩ :
      ((-N ≤ hi.1 ∧ hi.1 ≤ N) ∧ 1 ≤ hi.2 ∧ hi.2 ≤ N) ∧ t < val hi := by
    simpa [U, K] using hhi
  have hlp : 0 < (lo.2 : ℝ) := by exact_mod_cast (show 0 < lo.2 by omega)
  have hhp : 0 < (hi.2 : ℝ) := by exact_mod_cast (show 0 < hi.2 by omega)
  let u := lo.1 + hi.1
  let v := lo.2 + hi.2
  have hv : 0 < v := by dsimp [v]; omega
  have hvr : 0 < (v : ℝ) := by exact_mod_cast hv
  have hcross := (div_lt_div_iff₀ hlp hhp).mp (show val lo < val hi from hlt.trans htl)
  have hlow : val lo < (u : ℝ)/v := by
    apply (div_lt_div_iff₀ hlp hvr).2
    dsimp [u,v]; push_cast; nlinarith
  have hhigh : (u : ℝ)/v < val hi := by
    apply (div_lt_div_iff₀ hvr hhp).2
    dsimp [u,v]; push_cast; nlinarith
  refine ⟨u,v,by dsimp [u]; omega,by dsimp [u]; omega,hv,by dsimp [v]; omega,?_⟩
  intro i j hi₁ hi₂ hj₁ hj₂ hsign
  rcases lt_trichotomy i 0 with hneg | rfl | hpos
  · have hip : 0 < ((-i : ℤ) : ℝ) := by exact_mod_cast (show 0 < -i by omega)
    have htj : val (j,-i) < t := by
      apply (div_lt_iff₀ hip).2
      push_cast
      linarith
    have hmem : (j,-i) ∈ L := by
      simp only [L, K, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hj₁,hj₂⟩,by omega,by omega⟩,htj⟩
    have h := (div_lt_div_iff₀ hip hvr).mp ((hmax _ hmem).trans_lt hlow)
    change (j:ℝ)*(v:ℝ) < (u:ℝ)*((-i:ℤ):ℝ) at h
    exact_mod_cast (show (u:ℝ)*i+(v:ℝ)*j < 0 by push_cast at h; nlinarith)
  · simp at hsign ⊢
    exact mul_neg_of_pos_of_neg hv (by exact_mod_cast hsign)
  · have hip : 0 < (i : ℝ) := by exact_mod_cast hpos
    have htj : t < val (-j,i) := by
      apply (lt_div_iff₀ hip).2
      push_cast
      linarith
    have hmem : (-j,i) ∈ U := by
      simp only [U, K, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega,by omega⟩,by omega,hi₂⟩,htj⟩
    have h := (div_lt_div_iff₀ hvr hip).mp (hhigh.trans_le (hmin _ hmem))
    change (u:ℝ)*(i:ℝ) < ((-j:ℤ):ℝ)*(v:ℝ) at h
    exact_mod_cast (show (u:ℝ)*i+(v:ℝ)*j < 0 by push_cast at h; nlinarith)

private lemma dominant_normal {N : ℤ} (hN : 2 ≤ N) {a b : ℝ}
    (hb : 0 < b) (hab : |a| ≤ b) :
    ∃ u v : ℤ, |u| ≤ 2*N ∧ |v| ≤ 2*N ∧
      ∀ i j : ℤ, |i| ≤ N → |j| ≤ N → a*i+b*j < 0 → u*i+v*j < 0 := by
  obtain ⟨al,au⟩ := abs_le.mp hab
  have ht : -1 ≤ a/b ∧ a/b ≤ 1 :=
    ⟨(le_div_iff₀ hb).2 (by linarith), (div_le_iff₀ hb).2 (by linarith)⟩
  obtain ⟨u,v,ul,uu,vp,vu,H⟩ := choose_slope N hN _ ht
  refine ⟨u,v,abs_le.mpr ⟨by linarith,uu⟩,by simpa [abs_of_pos vp] using vu,?_⟩
  intro i j hi hj h
  apply H i j (abs_le.mp hi).1 (abs_le.mp hi).2 (abs_le.mp hj).1 (abs_le.mp hj).2
  have e : a/b*i+j = (a*i+b*j)/b := by field_simp
  rw [e]
  exact div_neg_of_neg_of_pos h hb

private lemma second_normal {N : ℤ} (hN : 2 ≤ N) (a b : ℝ) (hab : |a| ≤ |b|) :
    ∃ u v : ℤ, |u| ≤ 2*N ∧ |v| ≤ 2*N ∧
      ∀ i j : ℤ, |i| ≤ N → |j| ≤ N → a*i+b*j < 0 → u*i+v*j < 0 := by
  rcases lt_trichotomy b 0 with hn | rfl | hp
  · obtain ⟨u,v,hu,hv,H⟩ := dominant_normal hN (neg_pos.mpr hn)
      (show |a| ≤ -b by simpa [abs_of_neg hn] using hab)
    refine ⟨u,-v,hu,by simpa using hv,?_⟩
    intro i j hi hj h
    have hh := H i (-j) hi (by simpa using hj) (by simpa using h)
    linarith
  · have ha : a = 0 := by simpa using hab
    refine ⟨0,0,by simp; omega,by simp; omega,?_⟩
    simp [ha]
  · exact dominant_normal hN hp (by simpa [abs_of_pos hp] using hab)

private lemma integer_normal {N : ℤ} (hN : 2 ≤ N) (a b : ℝ) :
    ∃ u v : ℤ, |u| ≤ 2*N ∧ |v| ≤ 2*N ∧
      ∀ i j : ℤ, |i| ≤ N → |j| ≤ N → a*i+b*j < 0 → u*i+v*j < 0 := by
  rcases le_total |a| |b| with h | h
  · exact second_normal hN a b h
  · obtain ⟨u,v,hu,hv,H⟩ := second_normal hN b a h
    refine ⟨v,u,hv,hu,?_⟩
    intro i j hi hj h
    simpa only [add_comm] using H j i hj hi (by simpa only [add_comm] using h)

/-- Preserve the two strict half-planes on a bounded grid by an integer threshold. -/
private lemma integer_cut {N : ℕ} (hN : 2 ≤ N) (S : Finset (ℕ × ℕ))
    (hbox : ∀ p ∈ S, p.1 ≤ N ∧ p.2 ≤ N) (a b c : ℝ)
    (havoid : ∀ p ∈ S, a*p.1+b*p.2+c ≠ 0) :
    ∃ u v d : ℤ, |u| ≤ 2*(N:ℤ) ∧ |v| ≤ 2*(N:ℤ) ∧ |d| ≤ 4*(N:ℤ)^2+1 ∧
      ∀ p ∈ S, (a*p.1+b*p.2+c < 0 ↔ u*p.1+v*p.2 ≤ d) ∧
        (0 < a*p.1+b*p.2+c ↔ d < u*p.1+v*p.2) := by
  classical
  obtain ⟨u,v,hu,hv,H⟩ := integer_normal (show 2 ≤ (N:ℤ) by exact_mod_cast hN) a b
  let g (p : ℕ × ℕ) : ℤ := u*p.1+v*p.2
  let B : ℤ := 4*(N:ℤ)^2
  have hbnd (p) (hp : p ∈ S) : |g p| ≤ B := by
    obtain ⟨hx,hy⟩ := hbox p hp
    calc
      |g p| ≤ |u| * (p.1:ℤ)+|v| * (p.2:ℤ) := by
        simpa [g, abs_mul] using abs_add_le (u*(p.1:ℤ)) (v*(p.2:ℤ))
      _ ≤ (2*(N:ℤ))*N+(2*(N:ℤ))*N := by
        gcongr
      _ = B := by dsimp [B]; ring
  let neg := S.filter (fun p => a*p.1+b*p.2+c < 0)
  let Z := insert (-B-1) (neg.image g)
  obtain ⟨d,hd,hmax⟩ := Z.exists_max_image id (Finset.insert_nonempty _ _)
  have hsep (p q) (hp : p ∈ S) (hq : q ∈ S)
      (hneg : a*p.1+b*p.2+c < 0) (hpos : 0 < a*q.1+b*q.2+c) : g p < g q := by
    obtain ⟨px,py⟩ := hbox p hp
    obtain ⟨qx,qy⟩ := hbox q hq
    have HH := H ((p.1:ℤ)-q.1) ((p.2:ℤ)-q.2)
      (abs_le.mpr ⟨by omega,by omega⟩) (abs_le.mpr ⟨by omega,by omega⟩)
      (by push_cast; linarith)
    dsimp [g]; linarith
  have hd' : d = -B-1 ∨ ∃ p ∈ neg, g p = d := by simpa [Z] using hd
  have hdlo : -B-1 ≤ d := hmax _ (by simp [Z])
  have hdhi : d ≤ B+1 := by
    rcases hd' with rfl | ⟨p,hp,rfl⟩
    · dsimp [B]; nlinarith [sq_nonneg (N:ℤ)]
    · have := (abs_le.mp (hbnd p (Finset.mem_filter.mp hp).1)).2
      omega
  refine ⟨u,v,d,hu,hv,abs_le.mpr ⟨by dsimp [B] at hdlo; linarith,hdhi⟩,?_⟩
  intro p hp
  rcases lt_or_gt_of_ne (havoid p hp) with h | h
  · have hle : g p ≤ d := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
        (Finset.mem_filter.mpr ⟨hp,h⟩)))
    exact ⟨iff_of_true h hle, iff_of_false (not_lt.mpr h.le) (not_lt.mpr hle)⟩
  · have hlt : d < g p := by
      rcases hd' with rfl | ⟨q,hq,rfl⟩
      · have := (abs_le.mp (hbnd p hp)).1
        omega
      · have hq' := Finset.mem_filter.mp hq
        exact hsep q p hq'.1 hp hq'.2 h
    exact ⟨iff_of_false (not_lt.mpr h.le) (not_le.mpr hlt), iff_of_true h hlt⟩

def FiniteCuts : Prop := ∀ n : ℕ, 301 < n → n ≤ 602 → ∀ u v d : ℤ,
    |u| ≤ 2*((n:ℤ)+1) → |v| ≤ 2*((n:ℤ)+1) → |d| ≤ 4*((n:ℤ)+1)^2+1 →
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v*q.2), Nat.choose q.1 q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v*q.2 ≤ d), Nat.choose q.1 q.2

end PascalCut602

namespace PascalSweep
open Finset

/-- Prefix sums of row `r` of Pascal's triangle. -/
def g (r K : ℕ) : ℕ := ∑ j ∈ range (K + 1), r.choose j

/-- `M` ones in base `2^w`. -/
def Gw (w M : ℕ) : ℕ := (2 ^ (w * M) - 1) / (2 ^ w - 1)

/-- Packed prefix sums of row `r` in base `2^w`: digit `K < M` is `g r K` when `r < w`. -/
def Vw (w M r : ℕ) : ℕ := Gw w M * (2 ^ w + 1) ^ r

lemma Gw_eq (w M : ℕ) (hw : 1 ≤ w) : Gw w M = ∑ i ∈ range M, (2 ^ w) ^ i := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [Nat.geomSum_eq h2 M, ← pow_mul]; rfl

lemma g_zero_right (r : ℕ) : g r 0 = 1 := by simp [g]

lemma g_zero_left (K : ℕ) : g 0 K = 1 := by
  unfold g
  rw [Finset.sum_range_succ']
  simp

lemma g_succ (r K : ℕ) : g (r + 1) (K + 1) = g r (K + 1) + g r K := by
  unfold g
  rw [Finset.sum_range_succ' (fun j => (r+1).choose j)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (fun j => r.choose j) (K + 1)]
  simp only [Nat.choose_zero_right]
  ring

lemma g_le (r K : ℕ) : g r K ≤ 2 ^ r := by
  unfold g
  rw [← Nat.sum_range_choose r]
  rcases le_or_gt K r with h | h
  · exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ K + 1))
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    exact Nat.choose_eq_zero_of_lt (by omega)

lemma g_lt (w r K : ℕ) (hr : r < w) : g r K < 2 ^ w :=
  lt_of_le_of_lt (g_le r K) (Nat.pow_lt_pow_right (by norm_num) hr)

lemma sum_lt (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ i, f i < b) (N : ℕ) :
    ∑ i ∈ range N, f i * b ^ i < b ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : f N * b ^ N ≤ (b - 1) * b ^ N := Nat.mul_le_mul_right _ (by have := hf N; omega)
    have h2 : (b - 1) * b ^ N + b ^ N = b ^ N * b := by
      rw [mul_comm (b ^ N) b]
      zify [Nat.one_le_iff_ne_zero.mpr hb.ne']
      ring
    omega

lemma extract (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ i, f i < b) (N K : ℕ) (hK : K < N) :
    (∑ i ∈ range N, f i * b ^ i) / b ^ K % b = f K := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge K N with h | h
    · have e : f N * b ^ N = b ^ K * (f N * b ^ (N - K)) := by
        rw [mul_comm (b ^ K), mul_assoc, ← pow_add]; congr 2; omega
      rw [e, Nat.add_mul_div_left _ _ (pow_pos hb K), Nat.add_mod]
      have : f N * b ^ (N - K) % b = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact Dvd.dvd.mul_left (dvd_pow_self b (by omega)) _
      rw [this, add_zero, Nat.mod_mod, ih h]
    · have hK' : K = N := by omega
      subst hK'
      rw [mul_comm, Nat.add_mul_div_left _ _ (pow_pos hb K),
        Nat.div_eq_of_lt (sum_lt b hb f hf K), zero_add, Nat.mod_eq_of_lt (hf K)]

lemma low_rep (w M r : ℕ) (hw : 1 ≤ w) (hM : 1 ≤ M) :
    ∃ Z, Vw w M r = (∑ K ∈ range M, g r K * (2 ^ w) ^ K) + (2 ^ w) ^ M * Z := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  induction r with
  | zero => exact ⟨0, by simp [Vw, Gw_eq w _ hw, g_zero_left]⟩
  | succ r ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨(2 ^ w + 1) * Z + g r M', ?_⟩
    have hV : Vw w (M' + 1) (r + 1) = (2 ^ w + 1) * Vw w (M' + 1) r := by unfold Vw; ring
    rw [hV, hZ]
    have e1 : (∑ K ∈ range (M' + 1), g (r+1) K * (2 ^ w) ^ K) =
        1 + ∑ K ∈ range M', (g r (K+1) + g r K) * (2 ^ w) ^ (K+1) := by
      rw [Finset.sum_range_succ']
      simp only [g_succ, g_zero_right, pow_zero, mul_one]
      ring
    have e2 : (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) =
        1 + ∑ K ∈ range M', g r (K+1) * (2 ^ w) ^ (K+1) := by
      rw [Finset.sum_range_succ']
      simp only [g_zero_right, pow_zero, mul_one]
      ring
    have e3 : 2 ^ w * (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) =
        (∑ K ∈ range M', g r K * (2 ^ w) ^ (K+1)) + g r M' * (2 ^ w) ^ (M' + 1) := by
      calc 2 ^ w * (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K)
          = ∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ (K+1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun K _ => by ring)
        _ = (∑ K ∈ range M', g r K * (2 ^ w) ^ (K+1)) + g r M' * (2 ^ w) ^ (M' + 1) :=
            Finset.sum_range_succ _ _
    have e4 : (∑ K ∈ range M', (g r (K+1) + g r K) * (2 ^ w) ^ (K+1)) =
        (∑ K ∈ range M', g r (K+1) * (2 ^ w) ^ (K+1)) +
          ∑ K ∈ range M', g r K * (2 ^ w) ^ (K+1) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro K _; ring
    have : (2 ^ w + 1) * ((∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) + (2 ^ w) ^ (M' + 1) * Z) =
        (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) +
          2 ^ w * (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K)
          + (2 ^ w) ^ (M' + 1) * ((2 ^ w + 1) * Z) := by ring
    rw [this, e3, e1, e4, e2]
    ring

theorem digit (w M r K : ℕ) (hr : r < w) (hK : K < M) :
    Vw w M r / (2 ^ w) ^ K % 2 ^ w = g r K := by
  obtain ⟨Z, hZ⟩ := low_rep w M r (by omega) (by omega)
  have hb : 0 < 2 ^ w := by positivity
  rw [hZ]
  have e : (2 ^ w) ^ M * Z = (2 ^ w) ^ K * ((2 ^ w) ^ (M - K) * Z) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hb K), Nat.add_mod]
  have : (2 ^ w) ^ (M - K) * Z % 2 ^ w = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _)
  rw [this, add_zero, Nat.mod_mod]
  exact extract (2 ^ w) hb (g r) (fun i => g_lt w r i hr) M K hK

lemma V_succ_div (w M r : ℕ) : Vw w M (r + 1) / (2 ^ w + 1) = Vw w M r := by
  have : Vw w M (r + 1) = Vw w M r * (2 ^ w + 1) := by unfold Vw; ring
  rw [this, Nat.mul_div_cancel _ (by positivity)]

/-- Interval sums of a row from two digits. -/
theorem interval_digits (w M r lo hi : ℕ) (hr : r < w) (h1 : 1 ≤ lo) (h2 : lo ≤ hi) (h3 : hi < M) :
    Vw w M r / (2 ^ w) ^ hi % 2 ^ w - Vw w M r / (2 ^ w) ^ (lo - 1) % 2 ^ w =
      ∑ k ∈ Icc lo hi, r.choose k := by
  rw [digit w M r hi hr h3, digit w M r (lo - 1) hr (by omega)]
  unfold g
  have hlo : lo - 1 + 1 = lo := by omega
  rw [hlo, ← Finset.sum_range_add_sum_Ico _ (show lo ≤ hi + 1 by omega)]
  have : Finset.Ico lo (hi + 1) = Finset.Icc lo hi := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [this]; omega

open OMA.S_mo_514243

/-! ## Wedges -/

/-- The closed wedge at `(r0,k0)` cut out by two normals. -/
def inW (a1 b1 a2 b2 r0 k0 : ℤ) (r k : ℕ) : Prop :=
  a1 * ((r:ℤ) - r0) + b1 * ((k:ℤ) - k0) ≤ 0 ∧ a2 * ((r:ℤ) - r0) + b2 * ((k:ℤ) - k0) ≤ 0

instance (a1 b1 a2 b2 r0 k0 : ℤ) (r k : ℕ) : Decidable (inW a1 b1 a2 b2 r0 k0 r k) := by
  unfold inW; infer_instance

def wmass (n : ℕ) (a1 b1 a2 b2 r0 k0 : ℤ) : ℕ :=
  ∑ q ∈ (cells n).filter (fun q => inW a1 b1 a2 b2 r0 k0 q.1 q.2), q.1.choose q.2

def rowMass (a1 b1 a2 b2 r0 k0 : ℤ) (r : ℕ) : ℕ :=
  ∑ k ∈ (Icc 1 (r - 1)).filter (fun k => inW a1 b1 a2 b2 r0 k0 r k), r.choose k

lemma mass_rows (n : ℕ) (a1 b1 a2 b2 r0 k0 : ℤ) :
    wmass n a1 b1 a2 b2 r0 k0 = ∑ r ∈ Icc 2 (n + 1), rowMass a1 b1 a2 b2 r0 k0 r := by
  unfold wmass rowMass cells
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [Finset.mem_Icc] at hr
  have e : Icc 1 (r - 1) = (range (n + 1)).filter (fun k => 1 ≤ k ∧ k < r) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [e, Finset.filter_filter, Finset.sum_filter]

/-- Total weight. -/
def Tsum (n : ℕ) : ℕ := ∑ q ∈ cells n, q.1.choose q.2

/-- Closed form of the total weight used by the checker. -/
def Tf (n : ℕ) : ℕ := 2 ^ (n + 2) - 2 * n - 4

lemma row_total (r : ℕ) (hr : 1 ≤ r) : ∑ k ∈ Icc 1 (r - 1), r.choose k + 2 = 2 ^ r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h := Nat.sum_range_choose (s + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right] at h
  have e : Icc 1 (s + 1 - 1) = Ico 1 (s + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have hc : ∀ k, 1 + k = k + 1 := fun k => Nat.add_comm 1 k
  simp only [hc, Nat.add_sub_cancel]
  omega

lemma sum_rows_closed (n : ℕ) : ∑ r ∈ Icc 2 (n + 1), (2 ^ r - 2) = 2 ^ (n + 2) - 2 * n - 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h2 : 2 * n + 4 ≤ 2 ^ (n + 2) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have e : (2:ℕ) ^ (n + 2) = 4 * 2 ^ n := by ring
      omega
    have e1 : (2:ℕ) ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
    have e2 : (2:ℕ) ^ (n + 1 + 2) = 8 * 2 ^ n := by ring
    have e3 : (2:ℕ) ^ (n + 2) = 4 * 2 ^ n := by ring
    have e4 : (2:ℕ) ^ (n + 3) = 8 * 2 ^ n := by ring
    omega

lemma Tsum_eq (n : ℕ) : Tsum n = Tf n := by
  have h0 : Tsum n = wmass n 0 0 0 0 0 0 := by
    unfold Tsum wmass
    congr 1
    ext q; simp [inW]
  rw [h0, mass_rows]
  have hrow : ∀ r ∈ Icc 2 (n + 1), rowMass 0 0 0 0 0 0 r = 2 ^ r - 2 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    unfold rowMass
    have : (Icc 1 (r - 1)).filter (fun k => inW 0 0 0 0 0 0 r k) = Icc 1 (r - 1) := by
      ext k; simp [inW]
    rw [this]
    have := row_total r (by omega)
    omega
  rw [Finset.sum_congr rfl hrow, sum_rows_closed]
  rfl

/-- The wedge certificate: a pivot both of whose closed wedges carry more than half of the
weight excludes every cut whose normal lies in the cone. -/
theorem wedge (n : ℕ) (u v d : ℤ) (a1 b1 a2 b2 r0 k0 : ℤ)
    (hD : 0 < a1 * b2 - a2 * b1) (hA : 0 ≤ u * b2 - a2 * v) (hB : 0 ≤ a1 * v - u * b1)
    (hm : Tsum n < 2 * wmass n a1 b1 a2 b2 r0 k0)
    (hp : Tsum n < 2 * wmass n (-a1) (-b1) (-a2) (-b2) r0 k0) :
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  have key : ∀ y1 y2 : ℤ, a1 * y1 + b1 * y2 ≤ 0 → a2 * y1 + b2 * y2 ≤ 0 → u * y1 + v * y2 ≤ 0 := by
    intro y1 y2 h1 h2
    have e : (a1 * b2 - a2 * b1) * (u * y1 + v * y2) =
        (u * b2 - a2 * v) * (a1 * y1 + b1 * y2) + (a1 * v - u * b1) * (a2 * y1 + b2 * y2) := by ring
    by_contra hc
    push Not at hc
    have h3 := mul_pos hD hc
    have h4 := mul_nonpos_of_nonneg_of_nonpos hA h1
    have h5 := mul_nonpos_of_nonneg_of_nonpos hB h2
    linarith
  have htot : (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) +
      (∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2) = Tsum n := by
    rw [add_comm]
    unfold Tsum
    rw [← Finset.sum_filter_add_sum_filter_not (cells n) (fun q => u * (q.1:ℤ) + v * q.2 ≤ d)]
    congr 2
    ext q; simp
  intro heq
  by_cases hP : u * r0 + v * k0 ≤ d
  · have hsub : (cells n).filter (fun q => inW a1 b1 a2 b2 r0 k0 q.1 q.2) ⊆
        (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d) := by
      intro q hq
      obtain ⟨hc, h1, h2⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      have := key _ _ h1 h2
      linarith
    have := Finset.sum_le_sum_of_subset (f := fun q : ℕ × ℕ => q.1.choose q.2) hsub
    unfold wmass at hm
    omega
  · push Not at hP
    have hsub : (cells n).filter (fun q => inW (-a1) (-b1) (-a2) (-b2) r0 k0 q.1 q.2) ⊆
        (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2) := by
      intro q hq
      obtain ⟨hc, h1, h2⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      have := key (-((q.1:ℤ) - r0)) (-((q.2:ℤ) - k0)) (by linarith) (by linarith)
      linarith
    have := Finset.sum_le_sum_of_subset (f := fun q : ℕ × ℕ => q.1.choose q.2) hsub
    unfold wmass at hp
    omega

/-! ## Covering the half-circle of normals -/

def cross (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-! ## Rows of a wedge from two digits, in natural-number arithmetic

A normal `(a, b)` is passed as `a = ap - an`, `b = bp - bn` with natural parts. -/

/-- `(ap - an) (r - r0) + (bp - bn) (k - k0) ≤ 0`, both sides moved to be natural. -/
def nle (ap an bp bn r0 k0 r k : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul ap r) (Nat.mul an r0)) (Nat.add (Nat.mul bp k) (Nat.mul bn k0)))
    (Nat.add (Nat.add (Nat.mul an r) (Nat.mul ap r0)) (Nat.add (Nat.mul bn k) (Nat.mul bp k0)))

lemma nle_sound (ap an bp bn r0 k0 r k : ℕ) (h : nle ap an bp bn r0 k0 r k = true) :
    ((ap:ℤ) - an) * ((r:ℤ) - r0) + ((bp:ℤ) - bn) * ((k:ℤ) - k0) ≤ 0 := by
  have h1 := Nat.le_of_ble_eq_true h
  have h2 : ((ap * r + an * r0 + (bp * k + bn * k0) : ℕ) : ℤ) ≤
      ((an * r + ap * r0 + (bn * k + bp * k0) : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  nlinarith [h2]

/-- Largest `k` allowed by one inequality (only used to propose an interval). -/
def hiN (ap an bp bn r0 k0 r : ℕ) : ℕ :=
  if Nat.blt 0 bp && Nat.beq bn 0 then ((an * r + ap * r0 + bp * k0) - (ap * r + an * r0)) / bp else r - 1

/-- Smallest `k` allowed by one inequality (only used to propose an interval). -/
def loN (ap an bp bn r0 k0 r : ℕ) : ℕ :=
  if Nat.blt 0 bn && Nat.beq bp 0 then ((bn * k0 + ap * r + an * r0) - (an * r + ap * r0) + bn - 1) / bn else 1

/-- Keep only the r relevant packed coefficients before extracting a field.
The cumulative sums at the two ends of the row need no extraction. -/
def readRow (w r W i : ℕ) :=
  if i = 0 then 1 else if i = r-1 then 2^r-1 else
    ((W &&& (2^(w*r)-1)) >>> (w*i)) &&& (2^w-1)

lemma truncate_word (w r W i : ℕ) (hi : i < r) :
    ((W &&& (2^(w*r)-1)) >>> (w*i)) &&& (2^w-1) =
    (W >>> (w*i)) % 2^w := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · have h : w*i+j < w*r := by
      have := Nat.mul_le_mul_left w (show i+1 ≤ r by omega)
      rw [Nat.mul_succ] at this
      omega
    simp [hj,h]
  · simp [hj]

/-- Weight of the row cells `lo ≤ k ≤ hi`, provided the interval is checked to lie in the
wedge (both endpoints satisfy both inequalities). -/
def rowLBc (w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r lo hi W : ℕ) : ℕ :=
  if (Nat.ble 1 lo && Nat.ble lo hi && Nat.ble hi (r - 1) &&
      nle ap1 an1 bp1 bn1 r0 k0 r lo && nle ap2 an2 bp2 bn2 r0 k0 r lo &&
      nle ap1 an1 bp1 bn1 r0 k0 r hi && nle ap2 an2 bp2 bn2 r0 k0 r hi) = true then
    readRow w r W hi - readRow w r W (lo-1)
  else 0

def rowLB (w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r W : ℕ) : ℕ :=
  rowLBc w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r
    (max 1 (max (loN ap1 an1 bp1 bn1 r0 k0 r) (loN ap2 an2 bp2 bn2 r0 k0 r)))
    (min (r - 1) (min (hiN ap1 an1 bp1 bn1 r0 k0 r) (hiN ap2 an2 bp2 bn2 r0 k0 r))) W

lemma conv (a b y k0 lo hi k : ℤ) (h1 : a * y + b * (lo - k0) ≤ 0) (h2 : a * y + b * (hi - k0) ≤ 0)
    (hk1 : lo ≤ k) (hk2 : k ≤ hi) : a * y + b * (k - k0) ≤ 0 := by
  rcases le_total 0 b with hb | hb
  · have := mul_le_mul_of_nonneg_left (show k - k0 ≤ hi - k0 by linarith) hb
    linarith
  · have := mul_le_mul_of_nonpos_left (show lo - k0 ≤ k - k0 by linarith) hb
    linarith

lemma shift_digit (w W K : ℕ) : W >>> (w * K) = W / (2 ^ w) ^ K := by
  rw [Nat.shiftRight_eq_div_pow, ← pow_mul]

lemma readRow_eq (w r M i : ℕ) (hr : r < w) (hm : r ≤ M) (hi : i < r) :
    readRow w r (Vw w M r) i = Vw w M r / (2 ^ w) ^ i % 2 ^ w := by
  unfold readRow
  split_ifs with h h'
  · rw [digit w M r i hr (by omega), h, g_zero_right]
  · rw [digit w M r i hr (by omega)]
    unfold g
    rw [show i+1 = r by omega]
    have e := Nat.sum_range_choose r
    rw [Finset.sum_range_succ, Nat.choose_self] at e
    omega
  · rw [truncate_word _ _ _ _ hi, shift_digit]

/-- Integer form of a wedge with natural parts. -/
abbrev rowMassN (ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r : ℕ) : ℕ :=
  rowMass ((ap1:ℤ) - an1) ((bp1:ℤ) - bn1) ((ap2:ℤ) - an2) ((bp2:ℤ) - bn2) r0 k0 r

lemma rowLBc_le (w M ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r lo hi : ℕ) (hr : r < w) (hM : r ≤ M) :
    rowLBc w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r lo hi (Vw w M r) ≤
      rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r := by
  unfold rowLBc
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hl1⟩, hl2⟩, hh1⟩, hh2⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.le_of_ble_eq_true h3
    rw [readRow_eq w r M hi hr hM (by omega), readRow_eq w r M (lo-1) hr hM (by omega),
      interval_digits w M r lo hi hr h1' h2' (by omega)]
    unfold rowMassN rowMass
    apply Finset.sum_le_sum_of_subset
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hk1 : (lo:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk.1
    have hk2 : (k:ℤ) ≤ (hi:ℤ) := by exact_mod_cast hk.2
    exact ⟨conv _ _ _ _ _ _ _ (nle_sound _ _ _ _ _ _ _ _ hl1) (nle_sound _ _ _ _ _ _ _ _ hh1) hk1 hk2,
      conv _ _ _ _ _ _ _ (nle_sound _ _ _ _ _ _ _ _ hl2) (nle_sound _ _ _ _ _ _ _ _ hh2) hk1 hk2⟩
  · exact Nat.zero_le _

lemma rowMass_le_sum (a1 b1 a2 b2 r0 k0 : ℤ) (r : ℕ) :
    rowMass a1 b1 a2 b2 r0 k0 r ≤ ∑ r' ∈ Icc 2 r, rowMass a1 b1 a2 b2 r0 k0 r' := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have : rowMass a1 b1 a2 b2 r0 k0 r = 0 := by
      unfold rowMass
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      omega
    omega
  · exact Finset.single_le_sum (f := fun r' => rowMass a1 b1 a2 b2 r0 k0 r')
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨h, le_refl r⟩)

/-! ## All rows above a row inside the wedge: three corners suffice -/

lemma tri (a b r0 k0 r x z : ℤ) (h1 : a * (2 - r0) + b * (1 - k0) ≤ 0)
    (h2 : a * (r - r0) + b * (1 - k0) ≤ 0) (h3 : a * (r - r0) + b * (r - 1 - k0) ≤ 0)
    (hx1 : 2 ≤ x) (hx2 : x ≤ r) (hz1 : 1 ≤ z) (hz2 : z ≤ x - 1) :
    a * (x - r0) + b * (z - k0) ≤ 0 := by
  have e : (r - 2) * (a * (x - r0) + b * (z - k0)) =
      (r - x) * (a * (2 - r0) + b * (1 - k0)) + (x - z - 1) * (a * (r - r0) + b * (1 - k0)) +
        (z - 1) * (a * (r - r0) + b * (r - 1 - k0)) := by ring
  have t1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r - x by linarith) h1
  have t2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - z - 1 by linarith) h2
  have t3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z - 1 by linarith) h3
  rcases eq_or_lt_of_le (show 2 ≤ r by linarith) with hr | hr
  · have hx : x = 2 := by linarith
    have hz : z = 1 := by linarith
    subst hx hz; exact h1
  · by_contra hc
    push Not at hc
    have := mul_pos (show 0 < r - 2 by linarith) hc
    linarith

def cornersOK (ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r : ℕ) : Bool :=
  nle ap1 an1 bp1 bn1 r0 k0 2 1 && nle ap1 an1 bp1 bn1 r0 k0 r 1 &&
    nle ap1 an1 bp1 bn1 r0 k0 r (r - 1) &&
  nle ap2 an2 bp2 bn2 r0 k0 2 1 && nle ap2 an2 bp2 bn2 r0 k0 r 1 &&
    nle ap2 an2 bp2 bn2 r0 k0 r (r - 1)

lemma corners_sum (ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r : ℕ) (hr : 2 ≤ r)
    (h : cornersOK ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r = true) :
    ∑ r' ∈ Icc 2 r, rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r' = 2 ^ (r + 1) - 2 * r - 2 := by
  simp only [cornersOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have c1 := nle_sound _ _ _ _ _ _ _ _ h1
  have c2 := nle_sound _ _ _ _ _ _ _ _ h2
  have c3 := nle_sound _ _ _ _ _ _ _ _ h3
  have c4 := nle_sound _ _ _ _ _ _ _ _ h4
  have c5 := nle_sound _ _ _ _ _ _ _ _ h5
  have c6 := nle_sound _ _ _ _ _ _ _ _ h6
  have hcast : (((r - 1 : ℕ)) : ℤ) = (r:ℤ) - 1 := by omega
  rw [hcast] at c3 c6
  push_cast at c1 c4
  have hrow : ∀ r' ∈ Icc 2 r, rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r' = 2 ^ r' - 2 := by
    intro r' hr'
    rw [Finset.mem_Icc] at hr'
    unfold rowMassN rowMass
    have : (Icc 1 (r' - 1)).filter (fun k => inW ((ap1:ℤ) - an1) ((bp1:ℤ) - bn1) ((ap2:ℤ) - an2)
        ((bp2:ℤ) - bn2) r0 k0 r' k) = Icc 1 (r' - 1) := by
      apply Finset.filter_true_of_mem
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨tri _ _ _ _ _ _ _ c1 c2 c3 (by omega) (by omega) (by omega) (by omega),
        tri _ _ _ _ _ _ _ c4 c5 c6 (by omega) (by omega) (by omega) (by omega)⟩
    rw [this]
    have := row_total r' (by omega)
    omega
  rw [Finset.sum_congr rfl hrow]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [sum_rows_closed]
  have : (2:ℕ) ^ (s + 1 + 1) = 2 ^ (s + 2) := rfl
  omega

/-! ## Summing the rows of a wedge from the bottom row upwards -/

def wgo (w T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, r, W, acc =>
    if cornersOK ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r = true then
      Nat.blt T (2 * (acc + (2 ^ (r + 1) - 2 * r - 2)))
    else if Nat.blt T (2 * (acc + rowLB w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r W)) = true then true
    else if Nat.ble r 2 = true then false
    else wgo w T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 f (r - 1) (W / (2 ^ w + 1))
      (acc + rowLB w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r W)

lemma wgo_sound (w M T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 : ℕ) : ∀ (f r acc : ℕ), 2 ≤ r →
    r < w → r ≤ M →
    wgo w T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 f r (Vw w M r) acc = true →
      T < 2 * (acc + ∑ r' ∈ Icc 2 r, rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r') := by
  intro f
  induction f with
  | zero => intro r acc _ _ _ h; simp [wgo] at h
  | succ f ih =>
    intro r acc hr2 hr hM h
    simp only [wgo] at h
    have hl : rowLB w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r (Vw w M r) ≤
        rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r :=
      rowLBc_le w M _ _ _ _ _ _ _ _ _ _ r _ _ hr hM
    have hs := rowMass_le_sum ((ap1:ℤ) - an1) ((bp1:ℤ) - bn1) ((ap2:ℤ) - an2) ((bp2:ℤ) - bn2) r0 k0 r
    split_ifs at h with h0 h1 h2
    · rw [corners_sum _ _ _ _ _ _ _ _ _ _ r hr2 h0]
      have := Nat.blt_eq.mp h
      omega
    · have := Nat.blt_eq.mp h1
      unfold rowMassN at hl ⊢
      omega
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have h2' : ¬ s + 1 ≤ 2 := fun hh => h2 (Nat.ble_eq.mpr hh)
      rw [Nat.add_sub_cancel, V_succ_div] at h
      have := ih s _ (by omega) (by omega) (by omega) h
      rw [Finset.sum_Icc_succ_top (by omega)]
      unfold rowMassN at hl this ⊢
      omega


def field (w i : ℕ) := Nat.land (Nat.shiftRight w i) 1023

def side (n T x y a b r k : ℕ) : Bool :=
  wgo (n+2) T (x-384) (384-x) y 0 (a-384) (384-a) b 0 r k
    (n+1) (n+1) (Vw (n+2) (n+1) (n+1)) 0 &&
  wgo (n+2) T (384-x) (x-384) 0 y (384-a) (a-384) 0 b r k
    (n+1) (n+1) (Vw (n+2) (n+1) (n+1)) 0

def wide (w : ℕ) := Nat.beq (Nat.land w 1) 1

def nextA (w x : ℕ) := if wide w then field w 31 else Nat.pred x
def nextB (w : ℕ) := if wide w then field w 21 else 1
def nextD (w d : ℕ) := if wide w then field w 11 else if Nat.beq d 0 then 1 else 0
def nextK (w x d j : ℕ) :=
  if wide w then field w 1 else if Nat.beq d 0 then j+x-384 else j+384-x
def rest (w : ℕ) := Nat.shiftRight w (if wide w then 41 else 1)

def scan (n T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, x, y, _, _ => Nat.ble (2*x+y) 768
  | len+1, w, x, y, d, j =>
    let a := nextA w x
    let b := nextB w
    let e := nextD w d
    let k := nextK w x d j
    Nat.blt (a*y+384*b) (x*b+384*y) &&
    side n T x y a b (n+1-e) k &&
    scan n T len (rest w) a b e k

def cert (n m w : ℕ) := scan n (Tf n) m w 385 0 1 1

lemma side_sound (n x y a b r k : ℕ) (hn : 1 ≤ n)
    (h : side n (Tf n) x y a b r k = true) :
    Tsum n < 2 * wmass n (x-384) y (a-384) b r k ∧
    Tsum n < 2 * wmass n (-(x-384)) (-y) (-(a-384)) (-b) r k := by
  rw [side, Bool.and_eq_true] at h
  obtain ⟨hl,hr⟩ := h
  have L := wgo_sound (n + 2) (n + 1) (Tf n) _ _ _ _ _ _ _ _ r k (n + 1) (n + 1) 0
    (by omega) (by omega) (le_refl _) hl
  have U := wgo_sound (n + 2) (n + 1) (Tf n) _ _ _ _ _ _ _ _ r k (n + 1) (n + 1) 0
    (by omega) (by omega) (le_refl _) hr
  have p (z : ℕ) : ((z-384:ℕ):ℤ) - ((384-z:ℕ):ℤ) = (z:ℤ)-384 := by omega
  have q (z : ℕ) : ((384-z:ℕ):ℤ) - ((z-384:ℕ):ℤ) = -((z:ℤ)-384) := by omega
  rw [Tsum_eq, mass_rows, mass_rows]
  simp only [rowMassN, p, q, Nat.cast_zero, zero_sub, sub_zero, zero_add] at L U
  exact ⟨L,U⟩

theorem scan_sound (n : ℕ) (hn : 1 ≤ n) (u v d : ℤ)
    (hv : 0 ≤ v) (hw : 0 ≤ 2 * u + v) :
    ∀ m w x y i j : ℕ, scan n (Tf n) m w x y i j = true →
    0 ≤ ((x:ℤ)-384)*v-u*y → (0 < m ∨ 0 < ((x:ℤ)-384)*v-u*y) →
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  intro m
  induction m with
  | zero =>
    intro w x y i j h _ hp
    have hh : 2*x+y ≤ 768 := Nat.le_of_ble_eq_true h
    have hz : 0 ≤ 768 - 2*(x:ℤ)-y := by omega
    have hpos : 0 < ((x:ℤ)-384)*v-u*y := hp.resolve_left (by omega)
    nlinarith [mul_nonneg hv hz, mul_nonneg hw (Int.natCast_nonneg y)]
  | succ m ih =>
    intro w x y i j h hl _
    rw [scan, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hc,hs⟩,ht⟩ := h
    let a := nextA w x
    let b := nextB w
    have hh : a*y+384*b < x*b+384*y := Nat.blt_eq.mp hc
    have hD : 0 < ((x:ℤ)-384)*b-((a:ℤ)-384)*y := by
      have hz : (a:ℤ)*y+384*b < (x:ℤ)*b+384*y := by exact_mod_cast hh
      linarith
    rcases le_or_gt 0 (u*(b:ℤ)-((a:ℤ)-384)*v) with ha | ha
    · obtain ⟨h₁,h₂⟩ := side_sound n x y a b _ _ hn hs
      exact wedge n u v d _ _ _ _ _ _ hD ha hl h₁ h₂
    · exact ih _ _ _ _ _ ht (by change 0 ≤ ((a:ℤ)-384)*v-u*b; linarith)
        (.inr (by change 0 < ((a:ℤ)-384)*v-u*b; linarith))

lemma mem_cells_mirror (n : ℕ) (q : ℕ × ℕ) (hq : q ∈ cells n) : (q.1, q.1 - q.2) ∈ cells n := by
  unfold cells at hq ⊢
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
  omega

lemma sum_mirror (n : ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    ∑ q ∈ (cells n).filter p, q.1.choose q.2 =
      ∑ q ∈ (cells n).filter (fun q => p (q.1, q.1 - q.2)), q.1.choose q.2 := by
  have hc : ∀ q ∈ cells n, q.2 < q.1 := by
    intro q hq
    unfold cells at hq
    simp only [Finset.mem_filter] at hq
    exact hq.2.2
  refine Finset.sum_nbij' (fun q => (q.1, q.1 - q.2)) (fun q => (q.1, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    have h1 := hc q hq.1
    refine ⟨mem_cells_mirror n q hq.1, ?_⟩
    have e : (q.1, q.1 - (q.1 - q.2)) = q := by ext <;> simp; omega
    simpa [e] using hq.2
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨mem_cells_mirror n q hq.1, hq.2⟩
  · intro q hq
    have h1 := hc q (Finset.mem_filter.mp hq).1
    ext <;> simp; omega
  · intro q hq
    have h1 := hc q (Finset.mem_filter.mp hq).1
    ext <;> simp; omega
  · intro q hq
    have h1 := hc q (Finset.mem_filter.mp hq).1
    exact (Nat.choose_symm h1.le).symm

theorem pos_case (n : ℕ) (hn1 : 1 ≤ n) (m w : ℕ) (hm : 0 < m) (h : cert n m w = true)
    (u v d : ℤ) (hv : 0 ≤ v) :
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  have hc' (a b c : ℤ) (hb : 0 ≤ b) (ha : 0 ≤ 2 * a + b) :=
    scan_sound n hn1 a b c hb ha m w 385 0 1 1 h (by norm_num; omega) (.inl hm)
  rcases le_or_gt 0 (2 * u + v) with hw | hw
  · exact hc' u v d hv hw
  · have h' := hc' (-u - v) v (-d - 1) hv (by linarith)
    have hc : ∀ q ∈ cells n, q.2 < q.1 := by
      intro q hq
      unfold cells at hq
      simp only [Finset.mem_filter] at hq
      exact hq.2.2
    rw [sum_mirror n (fun q : ℕ × ℕ => d < u * (q.1:ℤ) + v * q.2),
      sum_mirror n (fun q : ℕ × ℕ => u * (q.1:ℤ) + v * q.2 ≤ d)]
    have e1 : (cells n).filter (fun q : ℕ × ℕ => d < u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ)) =
        (cells n).filter (fun q : ℕ × ℕ => (-u - v) * (q.1:ℤ) + v * q.2 ≤ -d - 1) := by
      refine Finset.filter_congr (fun q hq => ?_)
      have h1 := hc q hq
      have e : u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ) = -((-u - v) * (q.1:ℤ) + v * q.2) := by
        push_cast [Nat.cast_sub h1.le]; ring
      rw [e]; generalize (-u - v) * (q.1:ℤ) + v * q.2 = t; omega
    have e2 : (cells n).filter (fun q : ℕ × ℕ => u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ) ≤ d) =
        (cells n).filter (fun q : ℕ × ℕ => -d - 1 < (-u - v) * (q.1:ℤ) + v * q.2) := by
      refine Finset.filter_congr (fun q hq => ?_)
      have h1 := hc q hq
      have e : u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ) = -((-u - v) * (q.1:ℤ) + v * q.2) := by
        push_cast [Nat.cast_sub h1.le]; ring
      rw [e]; generalize (-u - v) * (q.1:ℤ) + v * q.2 = t; omega
    rw [e1, e2]
    exact Ne.symm h'



/-- Existence of certificates up to a given height within the new range. -/
structure Checked (h : ℕ) : Type where
  ok : ∀ n : ℕ, 301 < n → n ≤ h → ∃ m w, 0 < m ∧ cert n m w = true

private def c301 : Checked 301 := ⟨by intros; omega⟩

private def addRow (n m w : ℕ) (prev : Checked n)
    (hm : 0 < m := by decide)
    (pass : cert (n+1) m w = true := by set_option maxRecDepth 100000 in decide +kernel) :
    Checked (n+1) := by
  constructor
  intro k hk he
  rcases Nat.eq_or_lt_of_le he with rfl | h
  · exact ⟨m,w,hm,pass⟩
  · exact prev.ok k hk (by omega)


private def c302 := addRow 301 305 0x3024b12c4c5812540125ec08020012d614040109bb08018024bd8200400256c28040113560c0100094b08008044e5890080024e0c48020093564c0200cadb3a0180048400ca00200117000346008004240000000e1002000eb000000000000000000000000000000000000000000000000000000000552008000155600200003 c301
private def c303 := addRow 302 303 0x18000497262c092e0012f604010109bb0a020004b5820040226ac28040012b308008004a589008022760c48020012362801008a5b2a0100048400ca80200117000d10020010b00000000e1802000eb000000000000000000000000000000000000000000000000000000000554008000155680200003 c302
private def c304 := addRow 303 306 0x6049725c99b024b0024c5810040025ec2808021396100300498b04008004b5850080226ec18020012b610010089db12010004a4310008004958900402292c9804001230032800800464000d18020010b0000000384008003b4000000000000000000000000000000000000000000000000000000000556008000155700200003 c303
private def c305 := addRow 304 305 0x6000126099b024c0004c58100404272c28080012f608010089bb0a010004b4c20020012b624020089e8312008004958a0040229aca804001230032a0080046400344008004340000000386008003b4000000000000000000000000000000000000000000000000000000000558008000155780200003 c304
private def c306 := addRow 305 308 0x1812609826ac092e009336040100098b0a020084ed8400c01266c10020012f614020089cb06008004b5840040227ac48040012b0c40020012762401008a5b260100049400ca0020011b000346008004340000000e1002000ef000000000000000000000000000000000000000000000000000000000055a008000155800200003 c305
private def c307 := addRow 306 308 0x300009324d58126400266c08020213b6140400098b04008044e5850080025e6100100096b12010044fc310008024e591008032b6cd0060012762801008a7b2a0100049400ca8020011b000348008004340000000e1802000ef000000000000000000000000000000000000000000000000000000000055c008000155880200003 c306
private def c308 := addRow 307 310 0x604992649bb024c0024d58100400266c28080213d610030049ab04008004c58500802276c18020012f610010089fb12010004b4310008004a5890040229ac98040012762c01008a9b2e01000494032800800474000d18020010f00000000e2002000ef000000000000000000000000000000000000000000000000000000000055e008000155900200003 c307
private def c309 := addRow 308 309 0x600012689bb024d0004d5810040427ac280800133608010089db0a010004c4c20020012f62402008a08c38020012b62001008a5b22010004a58a004022a2ca804001270032a00800474000d20020010f0000000386008003c40000000000000000000000000000000000000000000000000000000000560008000155980200003 c308
private def c310 := addRow 309 312 0x1812689a272c093200937604010009ab0a020084fd8400c0126ec100200133614020089eb06008004c58400402282c48040012f0c40020012b62401008a7b26010004a58b004022aacb8040012700ca0020011f000346008004440000000388008003c40000000000000000000000000000000000000000000000000000000000562008000155a00200003 c309
private def c311 := addRow 310 311 0x1800049b272c093600137604010109fb0a020004d5820040227ac280400133308008004c5890080228630e008004b5880040229ac88040012b62801008a9b2a010004a400ca8020011f00034800800444000000038a008003c40000000000000000000000000000000000000000000000000000000000564008000155a80200003 c310
private def c312 := addRow 311 314 0x6049b26c9db024d0024e5810040026ec280802141610030049cb04008004d5850080227ec18020013361001008a1b12010004c4310008004b589004022a2c98040012b62c01008abb2e010004a400cb0020011f000d18020011300000000e2002000f300000000000000000000000000000000000000000000000000000000000566008000155b00200003 c311
private def c313 := addRow 312 313 0x600012709db024e0004e58100404282c280800137608010089fb0a010004d4c20020013362402008a28c38020012f62001008a7b22010004b58a004022aaca8040012b0032a00800484000d20020011300000000e2802000f300000000000000000000000000000000000000000000000000000000000568008000155b80200003 c312
private def c314 := addRow 313 316 0x1812709c27ac09360093b604010009cb0a0200850d8400c01276c10020013761402008a0b06008004d5840040228ac4804001330c40020012f62401008a9b26010004b58b004022b2cb8040012b0032c00800484000d2802001130000000388008003d40000000000000000000000000000000000000000000000000000000000056a008000155c00200003 c313
private def c315 := addRow 314 315 0x1800049d27ac093a0013b60401010a1b0a020004e58200402282c280400137308008004d5890080228e30e008004c588004022a2c88040012f62801008abb2a010004b58c004022bacc8040012b00ca8020012300034800800454000000038a008003d40000000000000000000000000000000000000000000000000000000000056c008000155c80200003 c314
private def c316 := addRow 315 318 0x6049d2749fb024e0024f58100400276c280802145610030049eb04008004e58500802286c18020013761001008a3b12010004d4310008004c589004022aac98040012f62c01008adb2e010004b400cb0020012300034a00800454000000038c008003d40000000000000000000000000000000000000000000000000000000000056e008000155d00200003 c315
private def c317 := addRow 316 317 0x600012789fb024f0004f5810040428ac28080013b60801008a1b0a010004e4c20020013762402008a48c38020013362001008a9b22010004c58a004022b2ca8040012f63001008afb32010004b4032a00800494000d20020011700000000e2802000f7000000000000000000000000000000000000000000000000000000000000570008000155d80200003 c316
private def c318 := addRow 317 320 0x1812789e282c093a0093f604010009eb0a0200851d8400c0127ec10020013b61402008a2b06008004e58400402292c4804001370c40020013362401008abb26010004c58b004022bacb8040012f0032c00800494000d28020011700000000e3002000f7000000000000000000000000000000000000000000000000000000000000572008000155e00200003 c317
private def c319 := addRow 318 319 0x1800049f282c093e0013f60401010a3b0a020004f5820040228ac28040013b308008004e5890080229630e008004d588004022aac8804001336280100cb7b3e018004c58c004022c2cc8040012f00ca8020012700034800800464000000038a008003e4000000000000000000000000000000000000000000000000000000000000574008000155e80200003 c318
private def c320 := addRow 319 322 0x6049f27ca1b024f002505810040027ec28080214961003004a0b04008004f5850080228ec18020013b61001008a5b12010004e4310008004d589004022b2c98040013365402008aeb16008004c400cb0020012700034a00800464000000038c008003e4000000000000000000000000000000000000000000000000000000000000576008000155f00200003 c319
private def c321 := addRow 320 321 0x60001280a1b02500005058100404292c28080013f60801008a3b0a010004f4c20020013b62402008a68c38020013762001008abb22010004d593008022b6c50020013363001008b1b32010004c400cb8020012700034c00800464000000038e008003e4000000000000000000000000000000000000000000000000000000000000578008000155f80200003 c320
private def c322 := addRow 321 324 0x181280a028ac093e0094360401000a0b0a0200852d8400c01286c10020013f61402008a4b06008004f5840040229ac48040013b0c40020013762401008adb26010004d595008022bec58020013363401008b3b36010004c4032c008004a4000d28020011b00000000e3002000fb000000000000000000000000000000000000000000000000000000000000057a008000156000200003 c321
private def c323 := addRow 322 323 0x180004a128ac09420014360401010a5b0a020005058200402292c28040013f308008004f5890080229e30e008004e588004022b2c88040013764c02008aeb14008004d597008022c6c6002001330032e008004a4000d30020011b00000000e3802000fb000000000000000000000000000000000000000000000000000000000000057c008000156080200003 c322
private def c324 := addRow 323 327 0xc094250947604a0004a2b020080050d850100429ac20060094560801000a0b0a0100452d830040027ec20020114f624020009e8c38020094963c0200cb3b2e018004e589004022bac98040013765402008b0b16008004d58d004022d2cd8040013300cb0020012b00034a0080047400000000e4002000fb000000000000000000000000000000000000000000000000000000000000057e008000156100200003 c323
private def c325 := addRow 324 325 0x60001288a3b0251000515810040429ac28080014360801008a5b0a01000504c20020013f62402008a88c38020013b62001008adb22010004e593008022bec50020013765c02008b2b18008004d400cb8020012b00034c00800474000000038e008003f40000000000000000000000000000000000000000000000000000000000000580008000156180200003 c324
private def c326 := addRow 325 329 0x30251144525812840128ec08020014561404010a7b080180251d8200400286c28040114d60c01000a0b0800804545890080027e30e0080252d8f008032d2cb8060013b6680300cb7b12008004e595008022c6c58020013763401008b5b36010004d4032c008004b4000d28020011f00000000390008003f40000000000000000000000000000000000000000000000000000000000000582008000156200200003 c325
private def c327 := addRow 326 327 0x180004a3292c09460014760401010a7b0a02000515820040229ac2804001433080080050589008022a630e008004f588004022bac88040013b64c02008b0b14008004e597008022cec6002001370032e008004b4000d30020011f00000000e3802000ff00000000000000000000000000000000000000000000000000000000000000584008000156280200003 c326
private def c328 := addRow 327 331 0xc09465194b604a2004a4b020080051d85010042a2c20060094960801000a2b0a0100453d8300400286c20020115362402000a08c38020094d65803010bcb1e010004f59a00c032e2c48020013b65402008b2b16008004e58d004022dacd8040013700cb0020012f00034a0080048400000000e4002000ff00000000000000000000000000000000000000000000000000000000000000586008000156300200003 c327
private def c329 := addRow 328 329 0x60001290a5b025200052581004042a2c28080014760801008a7b0a01000514c20020014362402008aa8c38020013f62001008afb22010004f593008022c6c50020013b65c02008b4b18008004e400cb8020012f00034c0080048400000000e4802000ff00000000000000000000000000000000000000000000000000000000000000588008000156380200003 c328
private def c330 := addRow 329 332 0x181290a429ac09460094b60401000a4b0a0200854d8400c01296c10020014761402008a8b060080051584004022aac48040014330c0080050587004022bac78040013f64402008b0b12008004f595008022cec58020013b66402008b6b1a008004e4032c008004c400034e008004840000000390008004040000000000000000000000000000000000000000000000000000000000000058a008000156400200003 c329
private def c331 := addRow 330 331 0x180004a529ac094a0014b60401010a9b0a0200052582004022a2c2804001473080080051589008022ae30e0080050588004022c2c88040013f64c02008b2b14008004f597008022d6c60020013b0032e008004c4000d30020012300000000392008004040000000000000000000000000000000000000000000000000000000000000058c008000156480200003 c330
private def c332 := addRow 331 334 0x604a5294a7b02520025358100400296c28080215561003004a6b040080052585008022a6c18020014761001008abb1201000514c30020014361c01008afb1e0100050591008022c6c48020013f65402008b4b16008004f599008022dec68020013b00330008004c4000d38020012300000000394008004040000000000000000000000000000000000000000000000000000000000000058e008000156500200003 c331
private def c333 := addRow 332 333 0x60001298a7b025300053581004042aac28080014b60801008a9b0a01000524c20020014762402008ac8c38020014362001008b1b220100050593008022cec50020013f65c02008b6b18008004f58e004022eace8040013b00cb8020013300034c0080049400000000e480200103000000000000000000000000000000000000000000000000000000000000000590008000156580200003 c332
private def c334 := addRow 333 336 0x181298a62a2c094a0094f60401000a6b0a0200855d8400c0129ec10020014b61402008aab060080052584004022b2c48040014730c0080051587004022c2c78040014364402008b2b120080050595008022d6c58020013f66402008b8b1a008004f400cc0020013300034e0080049400000000e500200103000000000000000000000000000000000000000000000000000000000000000592008000156600200003 c333
private def c335 := addRow 334 335 0x180004a72a2c094e0014f60401010abb0a0200053582004022aac28040014b3080080052589008022b630e0080051588004022cac88040014364c02008b4b140080050597008022dec60020013f63801008bbb3a010004f4032e008004d4000d3002001270000000039200800414000000000000000000000000000000000000000000000000000000000000000594008000156680200003 c334
private def c336 := addRow 335 340 0x18129ca72a6c094c0095160401000a7b0a020085658400c012a2c10020014d61402008abb060080052d84004022b6c68060297565805000a49860040028ec38020116363c02000a2b220100459d8900400286cf8060198165402004abb160080050599008022e6c68020013f00330008004d4000d3802001270000000039400800414000000000000000000000000000000000000000000000000000000000000000596008000156700200003 c335
private def c337 := addRow 336 337 0x600012a0a9b025400054581004042b2c28080014f60801008abb0a01000534c20020014b62402008ae8c38020014762001008b3b220100051593008022d6318008005059b008022eec70020013f00cb802001370000d4002001270000000039600800414000000000000000000000000000000000000000000000000000000000000000598008000156780200003 c336
private def c338 := addRow 337 340 0x1812a0a82aac094e0095360401000a8b0a0200856d8400c012a6c10020014f61402008acb060080053584004032cac68060014b30c0080052587004022cac78040014764402008b48c58020014366402008bab1a0080050400cc0020013700034e008004a400000000e500200107000000000000000000000000000000000000000000000000000000000000000059a008000156800200003 c337
private def c339 := addRow 338 339 0x180004a92aac09520015360401010adb0a0200054582004022b2c28040014f3080080053589008022be30e0080052588004022d2c88040014764c02008b68c60020014366c02008bcb1c00800504032e008004e4000350008004a400000000e580200107000000000000000000000000000000000000000000000000000000000000000059c008000156880200003 c338
private def c340 := addRow 339 342 0x604a92a4abb025400255581004002a6c28080215d61003004aab040080054585008022b6c18020014f6100100cb3b1a01800534c30020014b61c01008b3b1e0100052591008022d60c68020014300330008004e4000d38020012b0000000039400800424000000000000000000000000000000000000000000000000000000000000000059e008000156900200003 c339
private def c341 := addRow 340 341 0x600012a8abb025500055581004042bac28080015360801008adb0a01000544c20020014f62402008b08c38020014b6200100cbdb320180052593008022de318008005159b008022f6c70020014300cb8020013b0000d40020012b000000003960080042400000000000000000000000000000000000000000000000000000000000000005a0008000156980200003 c340
private def c342 := addRow 341 344 0x1812a8aa2b2c09520095760401000aab0a0200857d8400c012aec10020015361402008aeb060080054584004032d2c68060014f30c0080053587004022d2c78040014b64402008b6831a0080051400cc0020013b00034e008004b4000000003980080042400000000000000000000000000000000000000000000000000000000000000005a2008000156a00200003 c341
private def c343 := addRow 342 344 0x30000956565812ac002aec08020215f61404000aab040080457585008002a661001000a8b120100458c61c01000a6b10008065f59900c00296ce0060198364c02004ae8c60020014766c02008beb1c0080051400cc8020013b000350008004b400000000e58020010b000000000000000000000000000000000000000000000000000000000000000005a4008000156a80200003 c342
private def c344 := addRow 343 346 0x604ab2acadb025500256581004002aec28080216161003004acb040080055585008022bec1802001536100100cb5b1a01800544c30020014f61c01008b5b1e0100053591008022de0c68020014763c01008c1b3e010005140330008004f4000352008004b400000000e60020010b000000000000000000000000000000000000000000000000000000000000000005a6008000156b00200003 c343
private def c345 := addRow 344 345 0x600012b0adb025600056581004042c2c28080015760801008afb0a01000554c20020015362402008b28c38020014f65c0300cbe80c70020014700332008004f4000d40020012f000000000e68020010b000000000000000000000000000000000000000000000000000000000000000005a8008000156b80200003 c344
private def c346 := addRow 345 348 0x1812b0ac2bac09560095b60401000acb0a0200858d8400c012b6c10020015761402008b0b060080055584004032dac68060015330c0080054587004022dac78040014f64402008b8831a008005258f0040230acf8040014700cc0020013f0000d48020012f0000000039800800434000000000000000000000000000000000000000000000000000000000000000005aa008000156c00200003 c345
private def c347 := addRow 346 347 0x180004ad2bac095a0015b60401010b1b0a0200056582004022c2c2804001573080080055589008022ce30e008005459700c032fe031c0080052400cc8020013f000350008004c40000000039a00800434000000000000000000000000000000000000000000000000000000000000000005ac008000156c80200003 c346
private def c348 := addRow 347 350 0x604ad2b4afb025600257581004002b6c28080216561003004aeb040080056585008022c6c1802001576100100cb7b1a01800554c30020015361c01008b7b1e0100054591008022e60c68020014b67402008c2b1e00800524033000800504000352008004c400000000e60020010f0000000000000000000000000000000000000000000000000000000000000000005ae008000156d00200003 c347
private def c349 := addRow 348 349 0x600012b8afb025700057581004042cac28080015b60801008b1b0a01000564c20020015762402008b48c38020015365c0300cc080c70020014b0033200800504000d400200133000000000e68020010f0000000000000000000000000000000000000000000000000000000000000000005b0008000156d80200003 c348
private def c350 := addRow 349 352 0x1812b8ae2c2c095a0095f60401000aeb0a0200859d8400c012bec10020015b61402008b2b060080056584004032e2c68060015730c0080055587004022e2c78040015364402008ba831a008005359d0080230ec78020014b00cc002001430000d480200133000000000e70020010f0000000000000000000000000000000000000000000000000000000000000000005b2008000156e00200003 c349
private def c351 := addRow 350 351 0x180004af2c2c095e0015f60401010b3b0a0200057582004022cac28040015b3080080056589008022d630e008005558f008022e6031c0080053400cc802001430000d5002001330000000039a008004440000000000000000000000000000000000000000000000000000000000000000005b4008000156e80200003 c350
private def c352 := addRow 351 354 0x604af2bcb1b025700258581004002bec28080216961003004b0b040080057585008022cec18020015b6100100cb9b1a01800564c30020015761c01008b9b1e0100055591008022ee031e0080053400cd00200143000352008004d40000000039c008004440000000000000000000000000000000000000000000000000000000000000000005b6008000156f00200003 c351
private def c353 := addRow 352 353 0x600012c0b1b025800058581004042d2c28080015f60801008b3b0a01000574c20020015b62402008b68c38020015763c02008ba80c70020014f0033200800514000354008004d400000000e68020011300000000000000000000000000000000000000000000000000000000000000000005b8008000156f80200003 c352
private def c354 := addRow 353 356 0x1812c0b02cac095e0096360401000b0b0a020085ad8400c012c6c10020015f61402008b4b060080057584004032eac68060015b30c0080056587004022eac78040015764402008bc80c78020014f0033400800514000d480200137000000000e70020011300000000000000000000000000000000000000000000000000000000000000000005ba008000157000200003 c353
private def c355 := addRow 354 356 0x30000962595812c4002c6c08020216b61404000b0b04008045a585008002be61001000aeb12010086058e00c012ca30e008005658f008022ee031c008005459000402322d08040014f00cc802001470000d500200137000000000e78020011300000000000000000000000000000000000000000000000000000000000000000005bc008000157080200003 c354
private def c356 := addRow 355 358 0x604b12c4b3b025800259581004002c6c28080216d61003004b2b040080058585008022d6c18020015f6100100cbbb1a01800574c30020015b61c01008bbb1e0100056591008022f6031e0080054400cd00200147000352008004e40000000039c0080045400000000000000000000000000000000000000000000000000000000000000000005be008000157100200003 c355
private def c357 := addRow 356 358 0xc000259167604b2000b2b02008085b585010002c6c10020116b61402000b0984004002bec48040218363803004b38c38020015b63c02008bc80c70020015367c02008c8b2000800544033200800524000354008004e40000000039e0080045400000000000000000000000000000000000000000000000000000000000000000005c0008000157180200003 c356
private def c358 := addRow 357 360 0x1812c8b22d2c09620096760401000b2b0a020085bd8400c012cec10020016361402008b6b060080058584004032f2c68060015f30c0080057587004022f2c78040015b64402008be80c7802001530033400800524000356008004e4000000003a00080045400000000000000000000000000000000000000000000000000000000000000000005c2008000157200200003 c357
private def c359 := addRow 358 360 0x300009665a5812cc002cec08020216f61404000b2b04008045b585008002c661001000b0b12010086158e00c012d230e008005758f008022f6031c008005559f00802326c80020015300cc8020014b0000d50020013b000000000e780200117000000000000000000000000000000000000000000000000000000000000000000005c4008000157280200003 c358
private def c360 := addRow 359 362 0x604b32ccb5b02590025a581004002cec28080217161003004b4b040080059585008022dec1802001636100100cbdb1a01800584c30020015f61c01008bdb1e0100057591008022fe031e0080055400cd0020014b0000d58020013b000000000e800200117000000000000000000000000000000000000000000000000000000000000000000005c6008000157300200003 c359
private def c361 := addRow 360 363 0x180004b42d6c09680016960401010b8b0a0200059d82004022dec2804001653080080058d890080430ec70060096b30c008025b58d0080330eca0060015f63c02008be80c70020015767c02008cab2000800554033200800534000354008004f40000000039e00800464000000000000000000000000000000000000000000000000000000000000000000005c8008000157380200003 c360
private def c362 := addRow 361 365 0x3025a1685b5812cc012d6c08020016961404010b9b08018025ad82004002cec28040117160c01000b2b08008065f58d00c002c661801000b0b0e008045f58f008002becc8060199164402004b780c7802001570033400800534000356008004f4000000003a000800464000000000000000000000000000000000000000000000000000000000000000000005ca008000157400200003 c361
private def c363 := addRow 362 365 0x600012d4b6b025a8005ad81004042e6c28080016960801008b8b0a0100059cc20020016562402018cdb2e028025b4c30020096f6340200cc4b28018005858f008022fe00c8002001570033600800534000d50020013f0000000003a200800464000000000000000000000000000000000000000000000000000000000000000000005cc008000157480200003 c362
private def c364 := addRow 363 367 0xc096a5a96f604b4004b6b02008005ad85010042eac20060096d60801000b4b0a010045cd83004002cec20020197f63403000b2986004002c6c38020117f63c02000b0b320180664d91008012e2031e0080056400cd0020014f0000d58020013f000000000e80020011b0000000000000000000000000000000000000000000000000000000000000000000005ce008000157500200003 c363
private def c365 := addRow 364 368 0x3000096c5bd812d8002dac08020217561404000b5b04008045cd85008002d2c18020096f63c04014c6b260280059d8d00c03302c48040096f30c008025c58d00803316ca0060016363c02008c0803200080056400cd8020014f0000d60020013f000000000e88020011b0000000000000000000000000000000000000000000000000000000000000000000005d0008000157580200003 c364
private def c366 := addRow 365 370 0x604b62d8b8b025a8025bd81004002dac28080217761003004b7b04008005ad85008022eac880c0419765007004b7b06008005a58400403302c68060016730c008005958700402302c78040016300c78020015b64401008cfb460100056403340080054400035600800504000000000e90020011b0000000000000000000000000000000000000000000000000000000000000000000005d2008000157600200003 c365
private def c367 := addRow 366 370 0xc00025b971604b7000b7b02008085dd85010002dac10020117561402000b5b06008025c58f0100531ec980a001696340300cc1b12010025c4c3002009736340200cc6b28018005958f0080230600c80020015b003360080054400035800800504000000003a2008004740000000000000000000000000000000000000000000000000000000000000000000005d4008000157680200003 c366
private def c368 := addRow 367 372 0x1812dcb72e6c096c0097160401000b7b0a020085e58400c012e2c10020016d61402008bbb160200c6358e014012e2c18020016b6100100cc1b1a018005a4c30020016761c01008c1b1e01000594031e00800575a10080233ec88020015b00cd002001530000d5802001430000000003a4008004740000000000000000000000000000000000000000000000000000000000000000000005d6008000157700200003 c367
private def c369 := addRow 368 372 0x300009705cd812e0002e2c08020217961404000b7b04008045dd85008002dac18020097362c03010c4b1e020005ad8d00c0330ac48040097330c008025d58d0080331eca0060016763c02008c2803200080057400cd802001530000d600200143000000000e88020011f00000000000000000000000000000000000000000000000000000000000000000000005d8008000157780200003 c368
private def c370 := addRow 369 374 0x604b82e0bab025b8025cd81004002e2c28080217b61003004b9b04008005bd85008022f2c58080318f63805004b9b06008005b5840040330ac68060016b30c008005a5870040230ac78040016700c78020015f68402008d0b220080057403340080055400035600800514000000000e90020011f00000000000000000000000000000000000000000000000000000000000000000000005da008000157800200003 c369
private def c371 := addRow 370 374 0xc00025c975604b9000b9b02008085ed85010002e2c10020117961402000b7b06008025d58b00c04316c78080016d6340300cc3b12010025d4c3002009776340200cc8b28018005a58f0080230e00c80020015f003360080055400035800800514000000000e98020011f00000000000000000000000000000000000000000000000000000000000000000000005dc008000157880200003 c370
private def c372 := addRow 371 376 0x1812e4b92eec09700097560401000b9b0a020085f58400c012eac10020017161402008bdb100180a62d8b010012eac18020016f6100100cc3b1a018005b4c30020016b61c01008c3b1e010005a400c88020015f00cd00200157000035a00800514000000003a40080048400000000000000000000000000000000000000000000000000000000000000000000005de008000157900200003 c371
private def c373 := addRow 372 376 0x300009745dd812e8002eac08020217d61404000b9b04008045ed85008002e2c18020097762c03010c6b1e020005bd8d00c03312c48040097730c008025e59300c0433ec68040016b63c02008c4803200080058400cd802001570000d6002001470000000003a60080048400000000000000000000000000000000000000000000000000000000000000000000005e0008000157980200003 c372
private def c374 := addRow 373 378 0x604ba2e8bcb025c8025dd81004002eac28080217f61003004bbb04008005cd85008022fac40060298d62c04004bbb06008005c58400403312c68060016f30c008005b5870040332ecb0060016b003220080058400ce002001570000d680200147000000000e900200123000000000000000000000000000000000000000000000000000000000000000000000005e2008000157a00200003 c373
private def c375 := addRow 374 377 0x600012ecbcb025d8005dd81004042fec28080017560801008beb0a010005cd83004012f2c58060218f63c04000b8b1a0180662d89008012f2c28020016f61801008c3b1a010005b58f0080231600c800200163003360080056400035800800524000000000e980200123000000000000000000000000000000000000000000000000000000000000000000000005e4008000157a80200003 c374
private def c376 := addRow 375 380 0x1812ecbb2f6c09740097960401000bbb0a020086058400c012f2c10020017561402008bfb100180a63d8b010012f2c1802001736100100cc5b1a018005c4c30020016f61c0100cccb2c018005b400c880200163003380080056400035a00800524000000000ea00200123000000000000000000000000000000000000000000000000000000000000000000000005e6008000157b00200003 c375
private def c377 := addRow 376 379 0x180004bc2f6c09780017960401010c0b0a020005dd82004022fec28040017560c01004bdb16018086458f010002e6c68060198d62402004bdb0a008005c58600402312c68040016f63c02008c6803200080059400cd8020015b0000d60020014b0000000003a600800494000000000000000000000000000000000000000000000000000000000000000000000005e8008000157b80200003 c376
private def c378 := addRow 377 382 0x604bc2f0beb025d8025ed81004002f2c28080218361003004bdb04008005dd8500802302c40060299162c04004bdb06008005d5840040331ac68060017330c008005c58700403336cb0060016f003220080059400ce0020015b0000d68020014b0000000003a800800494000000000000000000000000000000000000000000000000000000000000000000000005ea008000157c00200003 c377
private def c379 := addRow 378 381 0x600012f4beb025e8005ed8100404306c28080017960801008c0b0a010005dd83004012fac58060219363c04000bab1a0180663d89008012fac28020017361801008c5b1a010005c58f0080231e00c80020016764801008d7b4a010005940336008005740000d70020014b0000000003aa00800494000000000000000000000000000000000000000000000000000000000000000000000005ec008000157c80200003 c378
private def c380 := addRow 379 384 0x1812f4bd2fec09780097d60401000bdb0a020086158400c012fac10020017961402008c1b100180a64d8b010012fac18020017761001010cbb22020005d4c30020017361c0100cceb2c018005c400c880200167003380080057400035a00800534000000000ea002001270000000000000000000000000000000000000000000000000000000000000000000000005ee008000157d00200003 c379
private def c381 := addRow 380 383 0x180004be2fec097c0017d60401010c2b0a020005ed8200402306c28040017960c01004bfb16018086558f010002eec68060199162402004bfb0a008005d5860040231ac68040017363c02008c880320008005a5a30080235ec90020016700cd8020015f000035c00800534000000000ea802001270000000000000000000000000000000000000000000000000000000000000000000000005f0008000157d80200003 c380
private def c382 := addRow 381 386 0x604be2f8c0b025e8025fd81004002fac28080218761003004bfb04008005ed850080230ac40060299562c04004bfb06008005e58400404332c88080017730c008005d5870040333ecb0060017300322008005a400ce0020015f0000d68020014f0000000003a8008004a40000000000000000000000000000000000000000000000000000000000000000000000005f2008000157e00200003 c381
private def c383 := addRow 382 385 0x600012fcc0b025f8005fd810040430ec28080017d60801008c2b0a010005ed8300401302c58060219763c04000bcb1a0180664d8900801302c28020017761801008c7b1a010005d58f0080232600324008005a400ce8020015f0000d70020014f0000000003aa008004a40000000000000000000000000000000000000000000000000000000000000000000000005f4008000157e80200003 c382
private def c384 := addRow 383 388 0x1812fcbf306c097c0098160401000bfb0a020086258400c01302c10020017d61402008c3b100180a65d8b01001302c18020017b61001010cdb22020005e4c30020017761c01010d7b3a020005d400c88020016b003380080058400035a008005440000000003ac008004a40000000000000000000000000000000000000000000000000000000000000000000000005f6008000157f00200003 c383
private def c385 := addRow 384 387 0x180004c0306c09800018160401010c4b0a020005fd820040230ec28040017d60c01004c1b16018086658f010002f6c68060199562402004c1b0a008005e58600402322c68040017763c02008ca800c90020016b0033a0080058400035c00800544000000000ea8020012b00000000000000000000000000000000000000000000000000000000000000000000000005f8008000157f80200003 c384
private def c386 := addRow 385 390 0x604c0300c2b025f80260d8100400302c28080218b61003004c1b04008005fd8500802312c40060299962c04004c1b06008005f5840040433ac88080017b30c008005e59400c0334200322008005b400ce00200163000035e00800544000000000eb0020012b00000000000000000000000000000000000000000000000000000000000000000000000005fa008000158000200003 c385
private def c387 := addRow 386 389 0x60001304c2b026080060d8100404316c28080018160801008c4b0a010005fd830040130ac900a031a962c03000beb1a0180665d890080130ac28020017b61801008c9b1a010005e58f0080232e00324008005b400ce802001630000d7002001530000000003aa008004b400000000000000000000000000000000000000000000000000000000000000000000000005fc008000158080200003 c386
private def c388 := addRow 387 392 0x181304c130ec09800098560401000c1b0a020086358400c0130ac10020018161402008c5b10018106ad9301c0130ac18020017f61001010cfb22020005f4c30020017b6500300cd1800c88020016f00338008005940000d7802001530000000003ac008004b400000000000000000000000000000000000000000000000000000000000000000000000005fe008000158100200003 c387
private def c389 := addRow 388 391 0x180004c230ec09840018560401010c6b0a0200060d8200402316c28040018160c01004c3b0e010066558b00c002fec68060199962402004c3b0a008005f5860040232ac68040017b63c02008cc800c90020016f0033a0080059400035c008005540000000003ae008004b40000000000000000000000000000000000000000000000000000000000000000000000000600008000158180200003 c388
private def c390 := addRow 389 393 0x30261184625813040130ec08020018561404010c7b080180261d8200400306c28040219762003004c3b06008006058400404342c88080017f30c008005f59400c0334a00322008005c400ce00200167000035e00800554000000000eb0020012f00000000000000000000000000000000000000000000000000000000000000000000000000602008000158200200003 c389
private def c391 := addRow 390 393 0x6000130cc4b026180061d810040431ec28080018560801008c6b0a0100060d8300401312c38040199762c03000c0b1a0180666d8900801312c28020017f61801008cbb1a010005f58f0080233600324008005c400ce802001670000d7002001570000000000eb8020012f00000000000000000000000000000000000000000000000000000000000000000000000000604008000158280200003 c390
private def c392 := addRow 391 395 0xc09866198b604c2004c4b020080061d8501004322c20060098960801000c2b0a010086658800c01312c18020018361001010d1b2202000604c30020017f6500300cd3800c88020017369402008deb26008005c40338008005a40000d7802001570000000000ec0020012f00000000000000000000000000000000000000000000000000000000000000000000000000606008000158300200003 c391
private def c393 := addRow 392 395 0x180004c4316c09880018960401010c8b0a0200061d820040231ec28040018560c01004c5b0e010066658b00c00306c68060199d62402004c5b0a008006058600402332c68040017f63c02008ce800c9002001730033a008005a400035c008005640000000003ae008004c400000000000000000000000000000000000000000000000000000000000000000000000000608008000158380200003 c392
private def c394 := addRow 393 397 0x302621886358130c01316c08020018961404010c9b080180262d820040030ec28040219b62003004c5b0600800615840040535aca80a0018330c008006059400c03352000c9802001730033c008005a400035e008005640000000003b0008004c40000000000000000000000000000000000000000000000000000000000000000000000000060a008000158400200003 c393
private def c395 := addRow 394 397 0x60001314c6b026280062d8100404326c28080018960801008c8b0a0100061d830040131ac38040199b62c03000c2b1a0180667d890080131ac28020018361801008cdb1a010006058f0080233e00324008005d400ce8020016b000036000800564000000000eb8020013300000000000000000000000000000000000000000000000000000000000000000000000000060c008000158480200003 c394
private def c396 := addRow 395 399 0xc098a6298f604c4004c6b020080062d850100432ac20060098d60801000c4b0a010086758800c0131ac18020018761001018dbb3203000614c3002001836500300cd5800326008005d400cf0020016b0000d78020015b0000000000ec0020013300000000000000000000000000000000000000000000000000000000000000000000000000060e008000158500200003 c395
private def c397 := addRow 396 400 0x3000098c63d813180031ac08020219561404000c5b040080464d8500800312c18020098f61c0200cceb160180061d8d00c03342c48040098f61401000c2b0c008046758d00800306c7804021bf65c03004c8800c9002001770033a008005b40000d80020015b0000000000ec80200133000000000000000000000000000000000000000000000000000000000000000000000000000610008000158580200003 c396
private def c398 := addRow 397 401 0x3026318c645813140131ec08020018d61404010cbb080180263d8200400316c28040219f62003004c7b0600800625930140535e30c008006159400c0335a000c9802001770033c008005b400035e008005740000000003b0008004d4000000000000000000000000000000000000000000000000000000000000000000000000000612008000158600200003 c397
private def c399 := addRow 398 402 0xc000263991604c7000c7b020080865d850100031ac10020119561402000c5b0600802645870080333ec5806001896340300cd1b1201002645850040030ec30020119f63402000c2b2c018066c58f0080132600324008005e400ce8020016f0000360008005740000000003b2008004d4000000000000000000000000000000000000000000000000000000000000000000000000000614008000158680200003 c398
private def c400 := addRow 399 403 0xc098e63993604c6004c8b020080063d8501004332c20060099160801000c6b0a010086858800c01322c18020018b64c05014d88c30020018763402008d0800326008005e400cf0020016f0000d78020015f00000000003b4008004d4000000000000000000000000000000000000000000000000000000000000000000000000000616008000158700200003 c399
private def c401 := addRow 400 404 0x3000099064d8132000322c08020219961404000c7b040080465d850080031ac18020099361c0200cd0b160180062d8d00c0334ac48040099361401000c4b0c008046858d0080030ecb006019b363c02004ca800c90020017b0033a008005c40000d80020015f0000000000ec802001370000000000000000000000000000000000000000000000000000000000000000000000000000618008000158780200003 c400
private def c402 := addRow 401 405 0x302641906558131c01326c08020019161404010cdb080180264d820040031ec2804021a362003004c9b06008006358f0100435630c008006258d00802346000c98020017b0033c008005c40000d88020015f0000000000ed00200137000000000000000000000000000000000000000000000000000000000000000000000000000061a008000158800200003 c401
private def c403 := addRow 402 406 0xc000264995604c9000c9b020080866d8501000322c10020119961402000c7b06008026558700803346c58060018d6340300cd3b12010026558500400316c3002011a363402000c4b2c018066d58f0080132e00324008005f400ce802001730000360008005840000000003b2008004e4000000000000000000000000000000000000000000000000000000000000000000000000000061c008000158880200003 c402
private def c404 := addRow 403 407 0xc099264997604c8004cab020080064d850100433ac20060099560801000c8b0a010086958800c0132ac18020018f63c04010d68c30020018b63402008d2800326008005f400cf002001730000362008005840000000003b4008004e4000000000000000000000000000000000000000000000000000000000000000000000000000061e008000158900200003 c403
private def c405 := addRow 404 408 0x3000099465d813280032ac08020219d61404000c9b040080466d8500800322c18020099761c0200cd2b160180063d8d00c03352c48040099761401000c6b0c008046958d00800316cb006019b763c02004cc800c90020017f69c02008e6b28008005f400cf802001730000d80020016300000000003b6008004e40000000000000000000000000000000000000000000000000000000000000000000000000000620008000158980200003 c404
private def c406 := addRow 405 409 0x30265194665813240132ec08020019561404010cfb080180265d8200400326c2804021a762003004cbb06008006458f0100435e30c008006358d0080234e000c98020017f0033c008005d40000d8802001630000000000ed0020013b00000000000000000000000000000000000000000000000000000000000000000000000000000622008000158a00200003 c405
private def c407 := addRow 406 410 0xc000265999604cb000cbb020080867d850100032ac10020119d61402000c9b0600802665870080334ec5806001916340300cd5b1201002665850040031ec3002011a763402000c6b2c018066e58f00801336000ca0020017f0033e008005d4000360008005940000000000ed8020013b00000000000000000000000000000000000000000000000000000000000000000000000000000624008000158a80200003 c406
private def c408 := addRow 407 411 0xc09966599b604ca004ccb020080065d8501004342c20060099960801000cab0a010086a58800c01332c18020019363c04010d88c30020018f63402008d48003260080060400cf002001770000362008005940000000003b4008004f400000000000000000000000000000000000000000000000000000000000000000000000000000626008000158b00200003 c407
private def c409 := addRow 408 411 0x180004cc336c09980019960401010d0b0a0200065d820040233ec28040019560c01004cdb0e010066a58b00c00326c6806031c765805004cdb0a008006458600402352c68040018f0003280080060400cf802001770000364008005940000000003b6008004f400000000000000000000000000000000000000000000000000000000000000000000000000000628008000158b80200003 c408
private def c410 := addRow 409 413 0x302661986758132c01336c08020019961404010d1b080180266d820040032ec2804021ab62003004cdb06008006558f0100436630c008006458d00802356000c9802001830033c008005e40000d88020016700000000003b8008004f40000000000000000000000000000000000000000000000000000000000000000000000000000062a008000158c00200003 c409
private def c411 := addRow 410 413 0x60001334ceb026680066d8100404346c28080019960801008d0b0a0100065d830040133ac3804019ab62c03000cab22020086dd8d00c0133ac28020019361801008d5b1a01000644000ca002001830033e008005e40000d9002001670000000000ed8020013f00000000000000000000000000000000000000000000000000000000000000000000000000000062c008000158c80200003 c410
private def c412 := addRow 411 415 0xc099a6699f604cc004ceb020080066d850100434ac20060099d60801000ccb0a010086b58800c0133ac18020019763c04010da8c30020019363402008d68003260080061400cf0020017b0000362008005a40000000000ee0020013f00000000000000000000000000000000000000000000000000000000000000000000000000000062e008000158d00200003 c411
private def c413 := addRow 412 415 0x180004ce33ec099c0019d60401010d2b0a0200066d8200402346c28040019960c01004cfb0e010066b58b00c0032ec8808021b963403004cfb0a00800655860040235ac6804001930003280080061400cf8020017b0000364008005a40000000000ee8020013f000000000000000000000000000000000000000000000000000000000000000000000000000000630008000158d80200003 c412
private def c414 := addRow 413 417 0x3026719c685813340133ec08020019d61404010d3b080180267d8200400336c2804021af62003004cfb06008006658f0100436e30c008006558d0080235e000c980200187000d00020017b0000d88020016b00000000003b800800504000000000000000000000000000000000000000000000000000000000000000000000000000000632008000158e00200003 c413
private def c415 := addRow 414 417 0x6000133cd0b026780067d810040434ec28080019d60801008d2b0a0100066d8300401342c3804019af62c03000ccb22020086ed8d00c01342c28020019761801008d7b1a01000654000ca002001870033e008005f40000d90020016b00000000003ba00800504000000000000000000000000000000000000000000000000000000000000000000000000000000634008000158e80200003 c414
private def c416 := addRow 415 419 0xc099e679a3604ce004d0b020080067d8501004352c2006009a160801000ceb0a010086c58800c01342c18020019b63c04010dc8c30020019763402008d88003260080062595004023bad58040018700340008005f40000d98020016b0000000000ee002001430000000000000000000000000000000000000000000000000000000000000000000000000000000636008000158f00200003 c415
private def c417 := addRow 416 419 0x180004d0346c09a0001a160401010d4b0a0200067d820040234ec28040019d60c01004d1b0e010066c58b00c00336c8808021bd63403004d1b0a008006658600402362c6804001970003280080062400cf8020017f0000364008005b40000000000ee802001430000000000000000000000000000000000000000000000000000000000000000000000000000000638008000158f80200003 c416
private def c418 := addRow 417 421 0x302681a06958133c01346c0802001a161404010d5b080180268d820040033ec2804021b362003004d1b06008006758f0100437630c008006658d00802366000c98020018b6a402008eeb2a0080062400d00020017f0000366008005b40000000000ef00200143000000000000000000000000000000000000000000000000000000000000000000000000000000063a008000159000200003 c417
private def c419 := addRow 418 422 0xc0002689a5604d1000d1b02008086ad8501000342c1002011a964407024e5b2c0480067d830040134ac3804019b362c03000ceb22020086fd8d00c0134ac28020019b61801008d9b1a01000664000ca0020018b0033e008006040000d90020016f00000000003ba00800514000000000000000000000000000000000000000000000000000000000000000000000000000000063c008000159080200003 c418
private def c420 := addRow 419 423 0xc09a2689a7604d0004d2b020080068d850100435ac2006009a560801000d0b0a010086d58800c0134ac18020019f63c04010de8c30020019b63402008da8000ca8020018b00340008006040000d98020016f00000000003bc00800514000000000000000000000000000000000000000000000000000000000000000000000000000000063e008000159100200003 c419
private def c421 := addRow 420 424 0x300009a469d813480034ac0802021ad61404000d1b04008046ad8c01407386c880e001a160c01004d3b0e010066d58b00c0033ec8808021c163403004d3b0a00800675860040236ac68040019b0003280080063400cf802001830000364008005c40000000000ee8020014700000000000000000000000000000000000000000000000000000000000000000000000000000000640008000159180200003 c420
private def c422 := addRow 421 425 0x302691a46a5813440134ec0802001a561404010d7b080180269d8200400346c2804021b762003004d3b06008006858f0100437e30c008006758d0080236e00032a0080063400d0002001830000366008005c40000000000ef0020014700000000000000000000000000000000000000000000000000000000000000000000000000000000642008000159200200003 c421
private def c423 := addRow 422 426 0xc0002699a9604d3000d3b02008086bd850100034ac1002011ad61c03014ddb180280068d8300401352c3804019b762c03000d0b220200870d8d00c01352c28020019f61801008dbb1a01000674000ca0020018f0033e008006140000368008005c40000000000ef8020014700000000000000000000000000000000000000000000000000000000000000000000000000000000644008000159280200003 c422
private def c424 := addRow 423 427 0xc09a6699ab604d2004d4b020080069d8501004362c2006009a960801000d2b0a010086e58800c01352c1802001a362c0300cdc8c30020019f63402008dc8000ca8020018f00340008006140000d98020017300000000003bc0080052400000000000000000000000000000000000000000000000000000000000000000000000000000000646008000159300200003 c423
private def c425 := addRow 424 428 0x300009a86ad8135000352c0802021b161404000d3b04008046bd8700c0537ac600a001a560c01004d5b0e010066e58b00c00346ca80a029cd64404004d5b0a008006858600402372c68040019f0003280080064400342008006140000da0020017300000000003be0080052400000000000000000000000000000000000000000000000000000000000000000000000000000000648008000159380200003 c424
private def c426 := addRow 425 429 0x3026a1a86b58134c01356c0802001a961404010d9b08018026ad820040034ec2804021bb62003004d5b06008006958b00c0337630c008006858d0080237600032a0080064400d0002001870000366008005d400000000003c0008005240000000000000000000000000000000000000000000000000000000000000000000000000000000064a008000159400200003 c425
private def c427 := addRow 426 430 0xc00026a9ad604d5000d5b02008086cd8501000352c1002011b161c03014dfb180280069d830040135ac3804019bb62c03000d2b2a0280a73d910100135ac2802001a361801008ddb1a01000684000ca00200193000d0802001870000368008005d40000000000ef8020014b00000000000000000000000000000000000000000000000000000000000000000000000000000000064c008000159480200003 c426
private def c428 := addRow 427 431 0xc09aa6a9af604d4004d6b02008006ad850100436ac2006009ad60801000d4b0a010086f58800c0135ac1802001a762c0300cde8c3002001a363402008de8000ca8020019300340008006240000d98020017700000000000f00020014b00000000000000000000000000000000000000000000000000000000000000000000000000000000064e008000159500200003 c427
private def c429 := addRow 428 432 0x300009ac6bd813580035ac0802021b561404000d5b04008046cd8700c05382c600a001a960c01004d7b0e010066f58b00c0034ecc80c031d965405004d7b0a00800695860040237ac6804001a30003280080065596004023dad68040019300342008006240000da0020017700000000003be00800534000000000000000000000000000000000000000000000000000000000000000000000000000000000650008000159580200003 c428
private def c430 := addRow 429 433 0x3026b1ac6c5813540135ec0802001ad61404010dbb08018026bd8200400356c2804021bf62003004d7b06008006a58b00c0337e30c008006958d0080237e00032a0080065400d00020018b00000da8020017700000000003c000800534000000000000000000000000000000000000000000000000000000000000000000000000000000000652008000159600200003 c429
private def c431 := addRow 430 433 0x6000135cd8b026b8006bd810040436ec2808001ad60801008dab0e0180a70d8c01400356c1802009b161c0200cdfb16018006a4c2802001a761801008dfb1a0100069400032c0080065400d08020018b0000368008005e400000000003c200800534000000000000000000000000000000000000000000000000000000000000000000000000000000000654008000159680200003 c430
private def c432 := addRow 431 435 0xc09ae6b9b3604d6004d8b02008006bd8501004372c2006009b160801000d6b0a010087058800c01362c1802001ab62c0300ce08c3002001a763402008e08000ca802001970034000800634000036a008005e40000000000f00020014f0000000000000000000000000000000000000000000000000000000000000000000000000000000000656008000159700200003 c431
private def c433 := addRow 432 435 0x180004d8366c09b0001b160401010dcb0a020006bd820040236ec3806029c563005000d6b06008026cd8700803382c5806001ab30a008006a58600402382c6804001a70000cb0020019700342008006340000da0020017b00000000000f08020014f0000000000000000000000000000000000000000000000000000000000000000000000000000000000658008000159780200003 c432
private def c434 := addRow 433 437 0x3026c1b06d58135c01366c0802001b161404010ddb08018026cd820040035ec2804021c362003004d9b06008006b58b00c0338630c008006a58d0080238600032a0080066400344008006340000da8020017b00000000000f10020014f000000000000000000000000000000000000000000000000000000000000000000000000000000000065a008000159800200003 c433
private def c435 := addRow 434 437 0x60001364dab026c8006cd8100404376c2808001b160801008dcb0e0180a71d8c0140035ec1802009b561c0200ce1b16018006b4c2802001ab61801008e1b1a010006a400032c0080066400d08020018f0000368008005f400000000003c200800544000000000000000000000000000000000000000000000000000000000000000000000000000000000065c008000159880200003 c434
private def c436 := addRow 435 439 0xc09b26c9b7604d8004dab02008006cd850100437ac2006009b560801000d8b0a010087158800c0136ac1802001af62c0300ce28c3002001ab63402008e28000ca8020019b000d10020018f000036a008005f400000000003c400800544000000000000000000000000000000000000000000000000000000000000000000000000000000000065e008000159900200003 c435
private def c437 := addRow 436 439 0x180004da36ec09b4001b560401010deb0a020006cd8200402376c3806029c963005000d8b06008026dd870080338ac5806001af30a008006b5860040238ac6804001ab0000cb0020019b0034200800644000036c008005f40000000000f08020015300000000000000000000000000000000000000000000000000000000000000000000000000000000000660008000159980200003 c436
private def c438 := addRow 437 441 0x3026d1b46e5813640136ec0802001b561404010dfb08018026dd8200400366c2804021c762003004dbb06008006c58b00c0338e30c008006b58d0080238e00032a0080067400344008006440000da8020017f00000000000f10020015300000000000000000000000000000000000000000000000000000000000000000000000000000000000662008000159a00200003 c437
private def c439 := addRow 438 441 0x6000136cdcb026d8006dd810040437ec2808001b560801008deb0e0180a72d8c01400366c1802009b961c0200ce3b16018006c4c2802001af61801008e3b1a010006b400032c0080067400d08020019300000db0020017f00000000000f18020015300000000000000000000000000000000000000000000000000000000000000000000000000000000000664008000159a80200003 c438
private def c440 := addRow 439 443 0xc09b66d9bb604da004dcb02008006dd8501004382c2006009b960801000dab0a010087258800c01372c1802001b362c0300ce48c3002001af63402008e48000ca8020019f000d100200193000036a0080060400000000003c40080055400000000000000000000000000000000000000000000000000000000000000000000000000000000000666008000159b00200003 c439
private def c441 := addRow 440 443 0x180004dc376c09b8001b960401010e0b0a020006dd820040237ec3806029cd63005000dab06008026ed8700803392c5806001b330a008006c58600402392c6804001af0000cb0020019f0034200800654000036c0080060400000000003c60080055400000000000000000000000000000000000000000000000000000000000000000000000000000000000668008000159b80200003 c440
private def c442 := addRow 441 445 0x3026e1b86f58136c01376c0802001b961404010e1b08018026ed820040036ec2804021cb62003004ddb06008006d58b00c0339630c008006c58d0080239600032a0080068400344008006540000da8020018300000000000f10020015700000000000000000000000000000000000000000000000000000000000000000000000000000000000066a008000159c00200003 c441
private def c443 := addRow 442 446 0xc00026e9bd604dd000ddb020080870d860140939ec5812001b960801008e0b0e0180a73d8c0140036ec1802009bd61c0200ce5b16018006d4c2802001b361801008e5b1a010006c400032c0080068400d08020019700000db0020018300000000000f18020015700000000000000000000000000000000000000000000000000000000000000000000000000000000000066c008000159c80200003 c442
private def c444 := addRow 443 447 0xc09ba6e9bf604dc004deb02008006ed850100438ac2006009bd60801000dcb0a010087358800c0137ac1802001b762c0300ce68c3002001b363402008e6800032e0080068400d10020019700000db8020018300000000000f20020015700000000000000000000000000000000000000000000000000000000000000000000000000000000000066e008000159d00200003 c443
private def c445 := addRow 444 448 0x300009bc6fd813780037ac0802021c561805024e8b16048006ed8200402386c3806029d163005000dcb06008026fd870080339ac5806001b730a008006d5860040239ac6804001b30000cb002001a3000d180200197000036c0080061400000000003c600800564000000000000000000000000000000000000000000000000000000000000000000000000000000000000670008000159d80200003 c444
private def c446 := addRow 445 449 0x3026f1bc705813740137ec0802001bd61404010e3b08018026fd8200400376c2804021cf62003004dfb06008006e58b00c0339e30c008006d58d0080239e0000cb802001a30034400800664000036e0080061400000000003c800800564000000000000000000000000000000000000000000000000000000000000000000000000000000000000672008000159e00200003 c445
private def c447 := addRow 446 450 0xc00026f9c1604df000dfb020080871d86014093a6c5812001bd60801008e2b0e0180a74d8c01400376c1802009c161c0200ce7b16018006e4c2802001b761801008e7b1a010006d400032c0080069400346008006640000db00200187000000000003ca00800564000000000000000000000000000000000000000000000000000000000000000000000000000000000000674008000159e80200003 c446
private def c448 := addRow 447 451 0xc09be6f9c3604de004e0b02008006fd8501004392c2006009c160801000deb0a010087458800c01382c1802001bb62c0300ce88c3002001b763402008e8800032e0080069400d10020019b00000db8020018700000000000f20020015b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000676008000159f00200003 c447
private def c449 := addRow 448 452 0x300009c070d8138000382c0802021c961805024eab16048006fd820040238ec3806029d563005000deb060080270d87008033a2c5806001bb30a008006e586004023a2c6804001b70000cb002001a7000d18020019b000036c0080062400000000000f28020015b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000678008000159f80200003 c448
private def c450 := addRow 449 454 0x604e0380e2b026f80270d8100400382c2808021cb61003004e1b04008006fd85008043a6c4006009c360c01000deb160180674cc2802009c565c04014f9b3a028006e58d008023a60000cb802001a70034400800674000036e0080062400000000003c800800574000000000000000000000000000000000000000000000000000000000000000000000000000000000000067a00800015a000200003 c449
private def c451 := addRow 450 454 0xc0002709c5604e1000e1b020080872d870180a3b2c300a001c160801008e4b0e0180a75d8c0140037ec1802009c561c0200ce9b16018006f4c2802001bb6180100cefb26018006e400032c008006a4003460080067400003700080062400000000003ca00800574000000000000000000000000000000000000000000000000000000000000000000000000000000000000067c00800015a080200003 c450
private def c452 := addRow 451 456 0x181384e138ec09c0009c560401000e1b0a020087358400c0138ac1002001c161402010eab1001802715830040037ec5806019d530a0080271d9100c043d2cb808001bb63402008ea800032e008006a400d10020019f00000db8020018b000000000003cc00800574000000000000000000000000000000000000000000000000000000000000000000000000000000000000067e00800015a100200003 c451
private def c453 := addRow 452 457 0x60001388e3b0271000715810040439ac400e059dd61c06014e7b0c0280070d8200402396c3806029d963005000e0b060080271d87008033aac5806001bf30a008006f586004033c2c9806001bb0000cb002001ab000d18020019f00000dc0020018b00000000000f28020015f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000068000800015a180200003 c452
private def c454 := addRow 453 459 0xc09c4711c9604e1004e3b0200800715850100439ec2006009c760801000e1b0a0100875d8d014093e2ca810009c760c01000e0b160180675cc2802009c964403010f5b2e020006f58d008023ae0000cb802001ab0034400800684000036e0080063400000000000f30020015f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000068200800015a200200003 c453
private def c455 := addRow 454 457 0x6000138ce4b027180071d81004053a2c300a001c560801008e6b0e0180a76d8c01400386c1802009c961c0200cebb1601800704c2802001bf6180100cf1b26018006f400032c008006b4003460080068400003700080063400000000003ca008005840000000000000000000000000000000000000000000000000000000000000000000000000000000000000068400800015a280200003 c454
private def c456 := addRow 455 461 0x302719c672d8138801392c0802001c761404010e8b0801802725820040038ac2804031e363405004e4b060080070d8b00c033b261401004e5b22018087b5970100037ec6804011d90318008027459900803406d3006001b70032e008006b400348008006840000db8020018f000000000003cc008005840000000000000000000000000000000000000000000000000000000000000000000000000000000000000068600800015a300200003 c455
private def c457 := addRow 456 459 0x180004e4396c09c8001c960401014e9b0c0280071d820040239ec3806041eb64c08000e2b060080272d87008033b2c5806001c330a0080070586004033cac9806001bf0000330008006b400d1802001a300000dc0020018f000000000003ce008005840000000000000000000000000000000000000000000000000000000000000000000000000000000000000068800800015a380200003 c456
private def c458 := addRow 457 462 0x604e4390e6b027180272d8100400392c2808021d361003004e5b040080071d85008063cac680a009cb60c01000e2b160180676cc2802009cd62c0200cf1b22018007058d008023b60c5802001bb63001008f5b32010006e400cb802001af000d2002001a3000036e0080064400000000000f30020016300000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a00800015a400200003 c457
private def c459 := addRow 458 463 0x180004e539ac09ca001cb60401014eab0c0280072582004023a2c4808031e361c03000e3b060080273587008033b6c5806001c530a0080070d86004033cec9806001c1062c01004e9b2e01006805a300c00376c6802009d566c0200d05b52018006e400cc002001af003460080069400003700080064400000000000f38020016300000000000000000000000000000000000000000000000000000000000000000000000000000000000000068c00800015a480200003 c458
private def c460 := addRow 459 464 0x181394e539ec09c8009cd60401000e5b0a020087558400c0139ac1002001c961402018f3b1a02802735830040038ec5806019dd30a0080273d8b008033cac8806001c363402008ee8316008006f58c004023dacc804001bb0032e008006c4003480080069400003720080064400000000000f40020016300000000000000000000000000000000000000000000000000000000000000000000000000000000000000068e00800015a500200003 c459
private def c461 := addRow 460 463 0x180004e639ec09cc001cd60401014ebb0c0280072d82004023a6c4808031e561c03000e4b060080273d87008033bac5806001c730a0080071586004033d2c9806001c30c5002001bf62c01008f5b2e010006f58d004023e2cd804001bb00330008006c400d1802001a700000dc00200193000000000003ce0080059400000000000000000000000000000000000000000000000000000000000000000000000000000000000000069000800015a580200003 c460
private def c462 := addRow 461 466 0x604e6398e8b027280273d810040039ac2808021d761003004e7b040080072d85008063d2c680a009cf60c01000e4b160180677cc2802009d162c0200cf3b22018007158d008023be0c5802001bf63001008f7b32010006f400cb802001b3000d2002001a700000dc80200193000000000003d00080059400000000000000000000000000000000000000000000000000000000000000000000000000000000000000069200800015a600200003 c461
private def c463 := addRow 462 465 0x6000139ce8b027380073d81004053b2c300a001cd60801008eab120200c79d8700c00396c1802009d161c0200cefb1601800724c2802001c76180100cf5b2601800714314008007058b004023dacb804001bf63401008f9b36010006f400cc002001b300346008006a400003700080065400000000000f380200167000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069400800015a680200003 c462
private def c464 := addRow 463 468 0x18139ce73a6c09cc009d160401000e7b0a020087658400c013a2c1002001cd61402018f5b1a028027458300400396c5806019e130a0080274d8b008033d2c8806001c763402008f08316008007058c004023e2cc804001bf0032e008006d400348008006a400003720080065400000000000f400200167000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069600800015a700200003 c463
private def c465 := addRow 464 467 0x180004e83a6c09d0001d160401014edb0c0280073d82004023aec4808031e961c03000e6b060080274d87008033c2c5806001cb30a0080072586004033dac9806001c70c5002001c362c01008f7b2e010007058d004023eacd804001bf00330008006d40034a008006a40000dc00200197000000000000f480200167000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069800800015a780200003 c464
private def c466 := addRow 465 470 0x604e83a0eab027380274d81004003a2c2808021db61003004e9b040080073d9101c073e2c2804009d360c01000e6b160180678cc2802009d562c0200cf5b22018007258d008023c60c5802001c363001008f9b32010007058e004023f2ce804001bf00cb802001b7000d2002001ab00000dc80200197000000000003d0008005a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a00800015a800200003 c465
private def c467 := addRow 466 469 0x600013a4eab027480074d81004053bac300a001d160801008ecb120200c7ad8700c0039ec1802009d561c0200cf1b1601800734c2802001cb6180100cf7b2601800724314008007158b004023e2cb804001c363401008fbb360100070400cc002001b7000d2802001ab00000dd00200197000000000003d2008005a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069c00800015a880200003 c466
private def c468 := addRow 467 473 0x302749d275d813a0013aac0802001d361404010eeb080180275582004003a2c880e039f361402004eab060080073d8b00c033ca61401004ebb16010067b59100c00396c6804011e50c5002009db6540200d02b40018007158c004023eacc804001c363801008fdb3a01000704032e008006e400348008006b4000037200800664000000000003d4008005a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069e00800015a900200003 c467
private def c469 := addRow 468 471 0x180004ea3aec09d4001d560401014efb0c0280074d82004023b6c4808031ed61c03000e8b060080275d87008033cac5806001cf30a0080073586004033e2c9806001cb0c5002001c762c01008f9b2e010007158d004023f2cd804001c300330008006e40034a008006b400003740080066400000000000f48020016b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a000800015a980200003 c468
private def c470 := addRow 469 474 0x604ea3a8ecb027480275d81004003aac2808021df61003004ebb040080074d8c014053d6c2804009d760c01000e8b160180679cc2802009d962c0200cf7b22018007358d008023ce312008007258a004023e2ca804001c763001008fbb32010007158e004023face804001c300332008006e400d2002001af00000dc8020019b000000000000f50020016b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a200800015aa00200003 c469
private def c471 := addRow 470 473 0x600013acecb027580075d81004053c2c300a001d560801008eeb120200c7bd8700c003a6c1802009d961c02014fab2402800744c2802001cf6180100cf9b2601800734314008007258b004023eacb804001c763401008fdb360100071400cc002001bb000d2802001af00000dd0020019b000000000003d2008005b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a400800015aa80200003 c470
private def c472 := addRow 471 476 0x1813aceb3b6c09d4009d960401000ebb0a020087858400c013b2c1002001d563005014f6b0a0100276583004003a6c5806019e930a0080276d8b008033e2c8806001cf63402008f48c4802001cb62801008f9b2a010007258c004023f2cc804001c763801008ffb3a0100071400cc802001bb00348008006c4000037200800674000000000003d4008005b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a600800015ab00200003 c471
private def c473 := addRow 472 476 0x300009d876d813b0003b2c0802029e361805000ebb040080477d8b014073eac4808019e361c03000eab060080276d87008053eec900a001d330a0080074586004033eac9806001cf0c5002001cb62c01008fbb2e010007258d004023facd804001c700330008006f40034a008006c4000037400800674000000000003d6008005b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a800800015ab80200003 c472
private def c474 := addRow 473 478 0x604ec3b0eeb027580276d81004003b2c2808021e361003004edb040080075d8c014053dec2804009db60c01000eab16018067acc2802009dd62c0200cf9b22018007458d008023d6312008007358a004023eaca804001cb63001008fdb32010007258e00402402ce804001c700332008006f400d2002001b3000003760080067400000000000f50020016f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006aa00800015ac00200003 c473
private def c475 := addRow 474 478 0xc0002769dd604ed000edb020080a79586014003b2c1002011e162c0501cfbb12020067958700c003aec1802009dd61c02014fcb2402800754c2802001d36180100cfbb2601800744314008007358b004023f2cb804001cb63401008ffb36010007258f0040240acf804001c700cc002001bf000d2802001b300000dd0020019f000000000000f58020016f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ac00800015ac80200003 c474
private def c476 := addRow 475 481 0x302769da77d813b0013bac0802001db61404010f2b080180277582004003b2c600a029f161402004eeb060080075d8b00c033da61401004efb16010067d59100c003a6c68040220765003004ef8c4802001cf62801008fbb2a010007358c004023facc804001cb6380100901b3a0100072400cc802001bf000d3002001b300000dd8020019f000000000003d4008005c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ae00800015ad00200003 c475
private def c477 := addRow 476 480 0x300009dc77d813b8003bac0802029e761805000edb040080478d8b014073f2c4808019e761c03000ecb060080277d87008053f6c900a001d730a00800755860040440acc808001d30c5002001cf62c01008fdb2e01000735a600c03432c6802001cb63c0100903b3e010007240330008007040034a008006d4000037400800684000000000003d6008005c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b000800015ad80200003 c476
private def c478 := addRow 477 483 0xc09dc771e1604ed004efb020080077585010043cec2006009df60801000edb180280a7cd85008013bec1802001d962c0300cf7985004013c2c5804019f764403000eab1a010088259400c013c2312008007458a004023f2ca804001cf63001008ffb32010007358e0040240ace804001cb00332008007040034c008006d4000037600800684000000000003d8008005c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b200800015ae00200003 c477
private def c479 := addRow 478 482 0xc0002779e1604ef000efb020080a7a586014003bac1002011e563406020ffb16028067a58700c003b6c1802009e161c02014feb2402800764c2802001d76180101103b3202000754314008007458b004023facb804001cf6640200900b1a008007358f00402412cf804001cb00cc002001c3000d2802001b700000dd002001a3000000000000f58020017300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b400800015ae80200003 c478
private def c480 := addRow 479 485 0x302779de78d813b8013c2c0802001df61404010f4b080180278582004003bac600a029f561402004f0b060080076d8b00c033e261401004f1b16010067e59100c003aec9806019fd63402004f18c4802001d362801008fdb2a01000745a300c0342ec6002001cf66c0200902b1c0080073400cc802001c3000d3002001b700000dd802001a3000000000000f60020017300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b600800015af00200003 c479
private def c481 := addRow 480 484 0x300009e078d813c0003c2c0802029eb61805000efb040080479d8f01c0940ac680c019eb61c03000eeb060080278d910140640ac3804001db30a00800765860040542acf80a001d70c5002001d362c01008ffb2e010007459900802406c6802001cf63c0100905b3e010007340330008007140034a008006e400000de002001a3000000000000f68020017300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b800800015af80200003 c480
private def c482 := addRow 481 487 0xc09e0781e5604ef004f1b020080078585010043d6c2006009e360801000efb180280a7dd85008013c6c1802001dd62c0300cf9985004013cac5804019fb64403000ecb26018067fd8d008013ca312008007558a004023faca804001d365c0200900b18008007459b0080240ec7002001cf00332008007140034c008006e4000037600800694000000000003d8008005d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ba00800015b000200003 c481
private def c483 := addRow 482 484 0x300009e2795813c4003c6c0802029ed61805000f0b04008067b58700c003bec1802009e56440501903b0e01000774c2802001db65c04011048314008007558b00402402cb804001d36640200902b1a008007458f0040241acf804001cf003340080071400d2802001bb0000037800800694000000000003da008005d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bc00800015b080200003 c482
private def c484 := addRow 483 489 0x302789e279d813c0013cac0802001e361404010f6b080180279582004003c2c600a029f961402004f2b060080077d8b00c033ea61401004f3b16010067f59100c003b6c980601a0163402004f38c4802001d762801008ffb2a010007559700802406c6002001d366c0200904b1c008007459000402422d0804001cf00cc802001c7000d3002001bb00000dd802001a7000000000000f600200177000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be00800015b100200003 c483
private def c485 := addRow 484 486 0xc0002791e7604f2000f2b020080a7bd86014003c6c1002019ef61c03000f0b060080279d8a00c043f6c3804001df30a0080077597010044160c5002001d762c0100901b2e01000755990080240ec6802001d36740200906b1e0080074400cd002001c70034a008006f400000de002001a7000000000000f680200177000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c000800015b180200003 c484
private def c486 := addRow 485 491 0xc09e4791e9604f1004f3b020080079585010043dec2006009e760801000f1b180280a7ed85008013cec1802001e162c0300cfb985004013d2c5804019ff64403000eeb260180680d8d008013d2312008007658a00402402ca804001d765c0200902b18008007559b00802416c7002001d36400100909b42010007440332008007240034c008006f40000376008006a4000000000000f700200177000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c200800015b200200003 c485
private def c487 := addRow 486 489 0x600013ccf4b027980079d81004053e2c300a001e56080100cf8b0e0180078d83004013d2c5006021fd61c02000f0985004003becb8080220d0c4802009ed64c0200d09b3a018007658b0040240acb804001d76640200904b1a008007559d0080241ec7802001d300334008007240034e008006f40000378008006a4000000000003da008005e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c400800015b280200003 c486
private def c488 := addRow 487 493 0x302799e67ad813c8013d2c0802001e761404010f8b08018027a582004003cac600a029fd61402004f4b060080078d8b00c033f261401004f5b16010068059100c003bec980601a0563402004f58c4802001db6280100901b2a01000765970080240ec6002001d766c0200906b1c00800755900040242ad0804001d300cc802001cb000d3002001bf0000037a008006a4000000000003dc008005e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c600800015b300200003 c487
private def c489 := addRow 488 491 0x180004f43d6c09e8001e960401014f9b0c0280079d82004033e6c3806001e560c01004f5b14018087fd87008003c661401000f0b220180680c312008027bd930080342ace806001db62c0100d0eb44018007659900802416c6802001d76740200908b1e0080075400cd002001cb000d3802001bf00000de002001ab0000000000003de008005e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c800800015b380200003 c488
private def c490 := addRow 489 495 0xc09e87a1ed604f3004f5b02008007a585010043e6c2006009eb60801000f3b180280a7fd85008013d6c1802001e562c0300cfd985004013dac580401a0364403000f0b260180681d8d008013da312008007758a0040240aca804001db65c0200904b18008007659b0080241ec7002001d7640010090bb42010007540332008007340034c0080070400000de802001ab000000000000f70020017b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ca00800015b400200003 c489
private def c491 := addRow 490 493 0x600013d4f6b027a8007ad81004053eac300a001e96080100cfab0e0180079d83004013dac50060220161c02000f2985004003c6c880601a050c4802009f164c0200d0bb3a01800775a000c0343ac5802001db6640200906b1a008007659d00802426c7802001d700334008007340034e008007040000378008006b4000000000000f78020017b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cc00800015b480200003 c490
private def c492 := addRow 491 497 0x3027a9ea7bd813d0013dac0802001eb61404010fab08018027b582004003d2c600a02a0161402004f6b060080079d8b00c033fa61401004f7b160100a86d9c014003c6c980601a0963402004f78c4802001df6280100903b2a010007759700802416c6002001db66c0200908b1c008007659000402432d0804001d700cc802001cf000d3002001c30000037a008006b4000000000003dc008005f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ce00800015b500200003 c491
private def c493 := addRow 492 494 0xc00027b1ef604f6000f6b020080a7dd86014003d6c1002019f761c03000f4b06008027bd8a00c04406c3804001e730a008007959100c0340e31000800785890040240ac9804001df6540200904b1600800775990080241ec6802001db674020090ab1e0080076400cd002001cf000d3802001c300000de002001af0000000000003de008005f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d000800015b580200003 c492
private def c494 := addRow 493 499 0xc09ec7b1f1604f5004f7b02008007b585010043eec2006009ef60801000f5b180280a80d85008013dec1802001e962c0300cff985004013e2c80060221162c02000f2b260180682d8d008013e2312008007858a00402412ca804001df65c0200906b18008007759b00802426c7002001db67c020090cb20008007640332008007440034c0080071400000de802001af0000000000003e0008005f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d200800015b600200003 c493
private def c495 := addRow 494 496 0x300009ee7c5813dc003dec0802029f961805000f6b04008067e58700c003d6c1802009f16280301102b0e010007a4c2802001e76440300d048c4002001e36240100903b26010007859500802416c5802001df6640200908b1a008007759d0080242ec7802001db644010090fb46010007640334008007440034e0080071400000df002001af000000000000f78020017f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d400800015b680200003 c494
private def c496 := addRow 495 501 0x3027b9ee7cd813d8013e2c0802001ef6140402101b12038027c582004003dac600a02a0561402004f8b06008007ad8b00c0340261401004f9b200180884d8b008003cec980601a0d63402004f98c4802001e36280100905b2a01000785970080241ec6002001df66c020090ab1c008007759f00802436c8002001db00336008007440035000800714000037a008006c4000000000000f80020017f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d600800015b700200003 c495
private def c497 := addRow 496 498 0xc00027c1f3604f8000f8b020080a7ed86014003dec1002019fb61c03000f6b06008027cd8a00c0440ec3804001eb30a008007a59100c03416310008007958900402412c9804001e36540200906b16008007859900802426c6802001df674020090cb1e008007759100402442d1804001db00cd002001d3000d3802001c70000037c008006c4000000000003de0080060400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d800800015b780200003 c496
private def c498 := addRow 497 503 0xc09f07c1f5604f7004f9b02008007c5850100840ac480e009f360801000f7b180280a81d85008013e6c1802001ed62c0300d01985004013eac80060221562c02000f4b260180683d8d008013ea312008007958a0040241aca804001e365c02009088c7002001df67c020090eb200080077400cd802001d3000d4002001c700000de802001b30000000000003e00080060400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006da00800015b800200003 c497
private def c499 := addRow 498 500 0x300009f27d5813e4003e6c0802029fd61805000f8b04008067f58700c003dec1802009f56280301104b0e010007b4c2802001eb6440300d068c4002001e76240100905b2601000795950080241ec5802001e3664020090a8c7802001df6440100911b46010007740334008007540034e0080072400000df002001b30000000000003e20080060400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dc00800015b880200003 c498
private def c500 := addRow 499 505 0x3027c9f27dd813e0013eac0802001f36140402103b12038027d582004003e2c600a02a0961402004fab06008007bd8b00c0340a61401004fbb200180885d8b008003d6c980601a1163402004fb8c4802001e76280100907b2a01000795970080242631c008007859f0080243ec8002001df00336008007540035000800724000037a008006d4000000000000f800200183000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006de00800015b900200003 c499
private def c501 := addRow 500 503 0x180004fa3eec09f4001f560401014ffb0c028007cd82004033fec3806001f160c01004fbb140180882d87008003de61401000f6b220180683c62001000f4b120080483593008003ceca8040121162c01000f2b4a018068bd99008013fa31e00800785910040244ad1804001df00cd002001d7000d3802001cb0000037c008006d4000000000000f880200183000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e000800015b980200003 c500
private def c502 := addRow 501 507 0xc09f47d1f9604f9004fbb02008007d58501008412c480e009f760801000f9b180280a82d85008013eec1802001f162c0300d03985004013f2c80060221962c02000f6b260180684d8d008013f2312008007a58a00402422ca804001e765c020090a8c7002001e367c0200910b200080078400cd802001d7000d4002001cb0000037e008006d4000000000000f900200183000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e200800015ba00200003 c501
private def c503 := addRow 502 504 0x300009f67e5813ec003eec080202a0161805000fab04008068058700c003e6c1802009f96280301106b0e010007c4c2802001ef6440300d088c4002001eb6240100907b26010007a595008024260c7802001e36840200912b22008007840334008007640034e0080073400000df002001b70000000000003e200800614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e400800015ba80200003 c502
private def c504 := addRow 503 510 0x604fb3ecfdb027d0027e581004003eec28080420b62407004fcb04008007d58c0140541ac2804009f960c01000f9b1601806824c2802009fb6540401512b20018048158b008003dec980601a1563402004fd8c4802001eb6280100909b2a010007a5970080242e0c8002001e30033600800764003500080073400000df802001b70000000000003e400800614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e600800015bb00200003 c503
private def c505 := addRow 504 506 0xc00027e1fb604fc000fcb020080a80d86014003eec100201a0361c03000fab06008027ed8a00c0441ec3804001f330a008007c59100c03426310008007b58900402422c9804001eb654020090a831e00800795a10080244ec8802001e300cd002001db000d3802001cf0000037c008006e4000000000000f8802001870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e800800015bb80200003 c504
private def c506 := addRow 505 510 0x604fc3f0feb027d8027ed81004003f2c28080420d62407004fdb04008007dd8c0140541ec2804009fb60c01000fab160180682d84004003e6c28020120762c02000f8b320200888d9300c013fa312008007b58a0040242aca804001eb65c020090c83200080079400cd802001db000d4002001cf0000037e008006e4000000000000f9002001870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ea00800015bc00200003 c505
private def c507 := addRow 506 508 0x300009fa7f5813f4003f6c080202a0561805000fcb04008068158700c003eec1802009fd6280301108b0e010007d4c2802001f36440300d0a8c4002001ef6240100909b26010007b5950080242e0c7802001e76840200914b2200800794033400800774000d4802001cf00000df002001bb0000000000000f9802001870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ec00800015bc80200003 c506
private def c508 := addRow 507 515 0xc09fa7e9ff604fc004feb02008007ed850100841ec480e009fd60801000fcb260401087d8c0140340ec2804009fd60c01000fbb16018068358f01007456c980a0120561001000fab0a008048258b008003e6cc8080222564c03004ff8c4802001ef6280100d15b3e018007b597008024360c8002001e76480100917b4a01000794033600800774003500080074400000df802001bb0000000000003e4008006240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ee00800015bd00200003 c507
private def c509 := addRow 508 510 0xc00027f1ff604fe000feb020080a81d86014003f6c100201a0761c03000fcb06008027fd8a00c04426c3804001f730a008007d59100c0342e310008007c5890040242ac9804001ef654020090c831e008007a5a100802456c8802001e70033800800774003520080074400000e0002001bb0000000000003e6008006240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f000800015bd80200003 c508
private def c510 := addRow 509 515 0xc09fc7f201604fd004ffb02008007f58501008422c480e009ff60801000fdb0e0180682585008013fec1802001f962c0301912b1e0200481d84004003eec28020120b62c02000fab320200889d9300c01402312008007c58a0040345acf806001ef65c020090e8320008007a59200402462d2804001e700cd802001df000d4002001d30000037e008006f4000000000000f90020018b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f200800015be00200003 c509
private def c511 := addRow 510 512 0x300009fe805813fc003fec080202a0961805000feb04008068258700c003f6c180200a01628030110ab0e010007e4c2802001f76440300d0c8c4002001f3624010090bb26010007c595008024360322008007a400ce002001df000d4802001d300000380008006f4000000000000f98020018b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f400800015be80200003 c510
private def c512 := addRow 511 518 0x604ff3fd01b027f00280581004003fec2808042136240700500b04008007f58700c03416c280400a0160c01000fdb240280a87d8b00c02412c2002001f96140100906b16010007dd9f0140546acc80800a03189004003e6ce80601a2d62801000f8b44018068d5970080140e0c8002001eb6480100919b4a010007a4033600800784003500080075400000df802001bf0000000000000fa0020018b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f600800015bf00200003 c511
private def c513 := addRow 512 514 0xc0002802036050000100b020080a82d86014003fec100201a0b61c03000feb060080280d8a00c0442ec3804001fb30a008007e59100c03436310008007d58900402432c9804001f3654020090e80c8802001eb0033800800784003520080075400000e0002001bf0000000000003e60080063400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f800800015bf80200003 c512
private def c514 := addRow 513 518 0x6050040102b027f80280d8100400402c28080621f6380b00501b04008007fd8700c0341ac280400a0360c01000feb240280a8858b00c02416c2002001fb6140100907b16010007e4312008007d59d00c0345e0320008007b5a300802466c9002001eb00cd802001e3000d4002001d70000037e008007040000000000003e80080063400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fa00800015c000200003 c513
private def c515 := addRow 514 516 0x30000a028158140400406c080202a0d6180500100b04008068358700c003fec180200a05628030110cb0e010007f4c2802001fb6440300d0e8c4002001f7624010090db26010007d5950080243e0322008007b400ce002001e3000d4802001d700000380008007040000000000003ea0080063400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fc00800015c080200003 c514
private def c516 := addRow 515 520 0x1814050140ec0a0000a056040100101b1604812865850100140ac10020020161c0300d07b0a0100281583004003fec900a02a2362c0300906b08008007f58500402422c5804001fb0c4802001f76740300d1880c8002001ef68c020091ab24008007b4033600800794000d5002001d70000038200800704000000000000fa0020018f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fe00800015c100200003 c515
private def c517 := addRow 516 518 0xc0002812076050200102b020080a83d8601400406c100201a0f61c0300100b060080281d8a00c04436c3804001ff30a008007f59100c0343e310008007e5890040243ac9804001f7654020091080c8802001ef0033800800794003520080076400000e0002001c30000000000000fa8020018f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000800015c180200003 c516
private def c518 := addRow 517 522 0x6050240904b028080281d810040040ac581204a1b6140400503b040080080d8700c03422c280400a0760c0100100b240280a8958b00c0241ec2002001ff6140100909b16010007f4312008007e5930080243e0320008007c5a30080246ec9002001ef00cd802001e70003540080076400000e0802001c30000000000003e8008006440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070200800015c200200003 c517
private def c519 := addRow 518 520 0x30000a068258140c0040ec080202a116180500102b04008068458700c00406c180200a09628030110eb0e01000804c2802001ff6440300d108c4002001fb624010090fb26010007e595008024460322008007c400ce002001e7000d4802001db00000380008007140000000000003ea008006440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400800015c280200003 c518
private def c520 := addRow 519 524 0x18140d03416c0a0400a096040100103b16048128758501001412c10020020561c0300d09b0a010028258300400406c900a02a2762c0300908b0800800805850040242ac5804001ff0c4802001fb64c020091080c8002001f368c020091cb24008007c40336008007a4000d5002001db00000382008007140000000000003ec008006440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070600800015c300200003 c519
private def c521 := addRow 520 522 0xc00028220b6050400104b020080a84d860140040ec100201a1361c0300102b060080282d8a00c0443ec38040020330a008008059100c03446310008007f58900402442c9804001fb654020091280c8802001f364c010091fb4e010007c40338008007a4003520080077400000e0002001c70000000000000fa8020019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070800800015c380200003 c520
private def c522 := addRow 521 526 0x6050441106b028180282d8100400412c581204a1f6140400505b040080081d8700c0342ac280400a0b60c0100102b240280a8a58b00c02426c200200203614010090bb1601000804312008007f5930080244600c9002001f30033a008007a4003540080077400000e0802001c70000000000000fb0020019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a00800015c400200003 c521
private def c523 := addRow 522 524 0x30000a0a8358141400416c080202a156180500104b04008068558700c0040ec180200a0d6280301110b0e01000814c2802002036440300d128c4002001ff6240100911b26010007f5950080244e0322008007d59300402482d3804001f300ce002001eb000d4802001df000000e1002001c70000000000000fb8020019300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070c00800015c480200003 c522
private def c524 := addRow 523 528 0x1814150541ec0a0800a0d6040100105b0c0280a85d850100141ac10020020961c0300d0bb0a01002835830040040ecc80e03a39648050090ab08008008158500402432c5804002030c4802001ff64c020091280324008007d400ce802001eb000d5002001df00000382008007240000000000003ec0080065400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070e00800015c500200003 c523
private def c525 := addRow 524 527 0x1800050641ec0a0c0020d604010150bb0c0280082d820040342ec38060020960c0100507b140180888d870080040e6140100102b220180c925970100243631000800805890040244ac9804001ff654020091480c8802001f764c0100921b4e010007d40338008007b4003520080078400000384008007240000000000003ee0080065400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071000800015c580200003 c524
private def c526 := addRow 525 530 0x6050641908b028280283d810040041ac300a02a196140400507b040080082d8700c03432c280400a0f60c0100104b0e0100485d840040040ec28020121b62c02001028c400200a136680301123b4602000805930080244e00c9002001f70033a008007b4003540080078400000e0802001cb0000000000000fb00200197000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071200800015c600200003 c525
private def c527 := addRow 526 528 0x30000a0e8458141c0041ec080202a196180500106b04008068658700c00416c180200a116280301112b0e01000824c28020020762c020090e8c4002002036240100913b260100080595008024560322008007e5a500802486c9802001f700ce002001ef0003560080078400000e1002001cb0000000000000fb80200197000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071400800015c680200003 c526
private def c528 := addRow 527 532 0x18141d07426c0a0c00a116040100107b0c0280a86d8501001422c10020020d61c0300d0db0a010028458300400416c3804012196100100104b0a008048758b0080040e31000802855910080346ecd0060020364c020091480324008007e400ce802001ef000d5002001e300000382008007340000000000000fc00200197000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071600800015c700200003 c527
private def c529 := addRow 528 530 0xc0002842136050800108b020080a86d860140041ec100201a1b61c0300106b060080284d8a00c0444ec38040020b30a008008258b0080243e310008008158900402452c980400203654020091680c8802001fb6940200922b26008007e40338008007c4000d5802001e300000384008007340000000000003ee00800664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071800800015c780200003 c528
private def c530 := addRow 529 534 0x605084210ab028380284d8100400422c300a02a1d6140400509b040080083d8700c0343ac280400a1360c0100106b0e0100486d8400400416c28020121f62c02001048c400200a176440200d1cb3401800815930080245600c9002001fb0033a008007c4003540080079400000e0802001cf00000000000003f000800664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071a00800015c800200003 c529
private def c531 := addRow 530 533 0x600014250ab028480084d810040543ac300a002116080100d0eb0e0180083d830040142ac680802a2f628030090db0e01000834c28020020b62c02009108c4002002076240100915b2601000815950080245e0322008007f5a50080248ec9802001fb00ce002001f30003560080079400000e1002001cf0000000000000fb8020019b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071c00800015c880200003 c530
private def c532 := addRow 531 536 0x1814250942ec0a1000a156040100109b0c0280a87d850100142ac10020021161c0300d0fb0a01002855830040041ec38040121d6100100106b0a008048858b00800416310008028659100803476cd0060020764c020091680324008007f400ce802001f3000d5002001e7000000e1802001cf0000000000000fc0020019b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071e00800015c900200003 c531
private def c533 := addRow 532 536 0x30000a1485d814280042ac080202a1f6180500109b040080687d8700c00422c180200a176340401518b1401804875870080041e6140100106b160100488c6200100104b12008048b5930080040ecf80601a45654020050d80326008007f40338008007d4000d5802001e700000384008007440000000000000fc8020019b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072000800015c980200003 c532
private def c534 := addRow 533 538 0x6050a4290cb028480285d810040042ac300a02a21614040050bb040080084d8700c03442c280400a1760c0100108b0e0100487d840040041ec28020122362c02001068c400200a1b6440200d1eb3401800825930080245e00c9002001ff0033a008007d400354008007a400000386008007440000000000003f0008006740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072200800015ca00200003 c533
private def c535 := addRow 534 538 0xc000285a196050b0010bb020080a885860140042ac100201a2161c0300109b06008028658d01005466c50060121f61c02001089850040041ec58040122518800400416c48020122f64c0200104b3e0180691d950080143a00c9802001ff00ce002001f76780100937b7a010007d400356008007a400000e1002001d300000000000003f2008006740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072400800015ca80200003 c534
private def c536 := addRow 535 540 0x18142d0b436c0a1400a19604010010bb0c0280a88d8501001432c10020021561c0300d11b0a010028658300400426c3804012216100100108b0a008048958b0080041e31000802875910080347ecd0060020b64c0200918803240080080594004024a2d4804001ff00ce802001f7000d5002001eb000000e1802001d300000000000003f4008006740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072600800015cb00200003 c535
private def c537 := addRow 536 540 0x30000a1886d8143000432c080202a23618050010bb040080688d8700c0042ac180200a1b634040151ab140180488587008004266140100108b160100489c6200100106b12008048c59300800416d48080225d67c030050f803260080080400cf002001f7000d5802001eb00000384008007540000000000000fc8020019f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072800800015cb80200003 c536
private def c538 := addRow 537 542 0x6050c4310eb028580286d8100400432c300a02a25614040050db040080085d8700c0344ac280400a1b60c010010ab0e0100488d8400400426c28020122762c02001088c400200a1f6640301128b2201000835930080246600c9002002036500100929b5201000804033a008007e4000d6002001eb00000386008007540000000000000fd0020019f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072a00800015cc00200003 c537
private def c539 := addRow 538 541 0x600014350eb028680086d810040544ac300a002196080100d12b0e0180085d830040143ac680802a376280300911b0e01000854c28020021362c02009148c40020020f6240100919b260100083400c9802002030033c008007e400356008007b400000388008007540000000000003f20080068400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c00800015cc80200003 c538
private def c540 := addRow 539 543 0xc0a1a86a1f6050c0050eb020080086d860140544ec280800a1d608010010cb0e0180689d850080143ac18020021761c0200912b08008008558500402452c58040021330e008008458800402462c88040020f64c020091a8032400800815a7008024a6ca0020020300ce802001fb000358008007b400000e1802001d700000000000003f40080068400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072e00800015cd00200003 c539
private def c541 := addRow 540 543 0x1800050e43ec0a1c0021d6040101513b0c0280086d820040344ec38060021960c010050fb1a0200a8e58a00c0244ac38040021730a008008558b0080245631000800845890040246ac98040020f003260080081400cf002001fb000d5802001ef000000e2002001d700000000000003f60080068400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073000800015cd80200003 c540
private def c542 := addRow 541 545 0x3028721c885814340143ec08020021d6180501514b0a0200287d8200400436c380601a29614020050fb0600800865870080244ec2002002176140100915b1601000854c3802002136200100919b2201000845930080246e00c90020020769c020092ab2800800814033a008007f4000d6002001ef00000386008007640000000000000fd002001a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073200800015ce00200003 c541
private def c543 := addRow 542 545 0x6000143d10b028780087d8100405452c300a0021d6080100d14b0e0180086d8300401442c680802a3b6280300913b0e01000864c28020021762c02009168c400200213624010091bb260100084400c9802002070033c008007f400356008007c400000388008007640000000000000fd802001a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073400800015ce80200003 c542
private def c544 := addRow 543 547 0xc0a1e87a236050e00510b020080087d8601405456c280800a21608010010eb0e018068ad8500801442c18020021b61c0200914b0800800865850040245ac58040021730e00800855880040246ac88040021364c020091c800ca0020020700ce802001ff000358008007c400000e1802001db00000000000003f400800694000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073600800015cf00200003 c543
private def c545 := addRow 544 547 0x18000510446c0a20002216040101515b0c0280087d8200403456c38060021d60c0100511b1a0200a8f58a00c02452c38040021b30a008008658b0080245e310008008558900403496ce00600213003260080082400cf002001ff000d5802001f3000000e2002001db00000000000003f600800694000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073800800015cf80200003 c544
private def c546 := addRow 545 549 0x302882208958143c01446c0802002216180501516b0a0200288d820040043ec380601a2d6140200511b06008008758700802456c20020021b6140100917b1601000864c380200217620010091bb220100085593008024760032800800824033a00800804000d6002001f3000000e2802001db00000000000003f800800694000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073a00800015d000200003 c545
private def c547 := addRow 546 549 0x6000144512b028880088d810040545ac300a002216080100d16b0e0180087d830040144ac680802a3f6280300915b0e01000874c28020021b62c02009188c4002002176240100d26b380180085400c98020020b0033c00800804000d6802001f300000388008007740000000000000fd802001a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073c00800015d080200003 c546
private def c548 := addRow 547 551 0xc0a2288a276051000512b020080088d860140545ec280800a256080100110b0e018068bd850080144ac18020021f61c0200916b08008008758500402462c58040021b30e008008658800402472c88040021764c020091e800ca0020020b00ce80200203000358008007d40000038a008007740000000000000fe002001a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073e00800015d100200003 c547
private def c549 := addRow 548 551 0x1800051244ec0a24002256040101517b0c0280088d820040345ec38060022160c0100513b1a0200a9058a00c0245ac38040021f30a008008758b0080246631000800865890040349ece00600217003260080083400cf0020020300035a008007d400000e2002001df00000000000000fe802001a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074000800015d180200003 c548
private def c550 := addRow 549 553 0x302892248a5814440144ec0802002256180501518b0a0200289d8200400446c380601a316140200513b0600800885870080245ec20020021f6140100919b1601000874c38020021b620010091db2201000865930080247e003280080083400cf80200203000d6002001f7000000e2802001df00000000000003f8008006a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074200800015d200200003 c549
private def c551 := addRow 550 553 0x6000144d14b028980089d8100405462c300a002256080100d18b0e0180088d8300401452c800a032496340400917b0e01000884c28020021f62c020091a8c40020021b6240100d28b380180086400c98020020f6540100931b5601000834033c00800814000d6802001f7000003880080078400000000000003fa008006a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074400800015d280200003 c550
private def c552 := addRow 551 555 0xc0a2689a2b6051200514b020080089d8601405466c280800a296080100112b0e018068cd8500801452c18020022361c0200918b0800800885850040246ac58040021f30e00800875880040247ac88040021b64c0200920800ca0020020f0033e0080081400358008007e40000038a008007840000000000000fe002001ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074600800015d300200003 c551
private def c553 := addRow 552 555 0x18000514456c0a28002296040101519b0c0280089d8200403466c38060022560c0100515b200280c92d8d01002462c38040022330a008008858b0080246e3100080087589004034a6ce0060021b0032600800845a9008024c6ca8020020f00cf0020020700035a008007e40000038c008007840000000000000fe802001ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074800800015d380200003 c552
private def c554 := addRow 553 557 0x3028a2288b58144c01456c080200229618050151ab0a020028ad820040044ec380601a356140200515b06008008958700802466c200200223614010091bb1601000884c38020021f620010091fb22010008759300802486003280080084400cf80200207000d6002001fb000000e2802001e300000000000000ff002001ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074a00800015d400200003 c553
private def c555 := addRow 554 557 0x6000145516b028a8008ad810040546ac300a002296080100d1ab0e0180089d830040145ac800a0324d6340400919b0e01000894c28020022362c020091c8c40020021f68c0401132800c9802002136a40200932b2a00800844033c00800824000d6802001fb000000e3002001e300000000000003fa008006b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074c00800015d480200003 c554
private def c556 := addRow 555 559 0xc0a2a8aa2f6051400516b02008008ad860140546ec280800a2d6080100114b0e018068dd850080145ac18020022761c020091ab08008008958500402472c58040022330e008008858800402482c88040021f64c0200922800ca002002130033e0080082400358008007f40000038a0080079400000000000003fc008006b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074e00800015d500200003 c555
private def c557 := addRow 556 559 0x1800051645ec0a2c0022d604010151bb0c028008ad820040346ec38060022960c0100517b260300e955900140246ac38040022730a008008958b00802476310008008859a00c034aa000ca8020021300cf0020020b00035a008007f40000038c0080079400000000000003fe008006b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075000800015d580200003 c556
private def c558 := addRow 557 561 0x3028b22c8c5814540145ec08020022d618050151cb0a020028bd8200400456c380601a396140200517b06008008a5870080246ec200200227614010091db1601000894c3802002236200100921b2201000885930080248e003280080085400cf8020020b00035c008007f400000e2802001e700000000000000ff002001af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075200800015d600200003 c557
private def c559 := addRow 558 559 0x18000517462c0a2e0022f604010151cb0c028008b58200403472c38060022b60c010091bb0e010008a4c28020022762c020091e8c4002002236680300d2b80032a00800854033c00800834000d6802001ff000000e3002001e700000000000000ff802001af000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075400800015d680200003 c558
private def c560 := addRow 559 563 0xc0a2e8ba336051600518b02008008bd8601405476c280800a316080100116b0e018068ed8500801462c18020022b61c020091cb08008008a5850040247ac58040022730e00800895880040248ac88040022364c0200924800ca002002170033e00800834000d7002001ff000000e3802001e700000000000003fc008006c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075600800015d700200003 c559
private def c561 := addRow 560 561 0x6000146119b028c0008c58100405476c300a0022f6080100d1db0e018008b58300402472c38040022b30a008008a58b0080247e310008008959a00c034b2000ca8020021700cf0020020f00035a008008040000038c008007a400000000000003fe008006c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075800800015d780200003 c560
private def c562 := addRow 561 565 0x3028c2308d58145c01466c080200231618050151eb0a020028cd820040045ec380601a3d6140200519b06008008b58700802476c20020022b614010091fb16010008a4c3802002276200100923b22010008959300802496003280080086400cf8020020f00035c008008040000038e008007a40000000000000400008006c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075a00800015d800200003 c561
private def c563 := addRow 562 563 0x1800051946ac0a3200233604010151eb0c028008c5820040347ac38060022f60c010091db0e010008b4c28020022b62c02009208c4002002276680300d2d80032a0080086400d00020020f000d680200203000000e3002001eb00000000000000ff802001b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075c00800015d880200003 c562
private def c564 := addRow 563 567 0xc0a328ca37605180051ab02008008cd860140547ec280800a356080100118b0e018068fd850080146ac18020022f61c020091eb08008008b58500402482c58040022b30e008008a58800402492c88040022764c0200926800ca0020021b0033e00800844000d700200203000000e3802001eb0000000000000100002001b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075e00800015d900200003 c563
private def c565 := addRow 564 565 0x600014691bb028d0008d5810040547ec300a002336080100d1fb0e018008c5830040247ac38040022f30a008008b58b00802486310008008a59a00c034ba000ca8020021b00340008008440035a008008140000038c008007b400000000000003fe008006d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076000800015d980200003 c564
private def c566 := addRow 565 569 0x3028d2348e5814640146ec0802002356180501520b0a020028dd8200400466c380601a41614020051bb06008008c5870080247ec20020022f6140100921b16010008b4c38020022b6200100925b22010008a5930080249e003280080087596004024ead68040021b00cf8020021300035c008008140000038e008007b40000000000000400008006d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076200800015da00200003 c565
private def c567 := addRow 566 567 0x1800051b472c0a36002376040101520b0c028008d58200403482c38060023360c010091fb0e010008c4c28020022f62c02009228c40020022b644020092680032a0080087400d00020021300035e0080081400000390008007b40000000000000402008006d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076400800015da80200003 c566
private def c568 := addRow 567 571 0xc0a368da3b6051a0051cb02008008dd8601405486c280800a39608010011ab0e0180690d8500801472c18020023361c0200920b08008008c5850040248ac58040022f30e008008b5880040249ac88040022b64c0200928800ca0020021f6ac020093ab2c00800874033e00800854000d700200207000000e3802001ef0000000000000100002001b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076600800015db00200003 c567
private def c569 := addRow 568 569 0x600014711db028e0008e58100405486c300a002376080100d21b0e018008d58300402482c38040023330a008008c58b0080248e310008008b5910080249e000ca8020021f0034000800854000d780200207000000e4002001ef0000000000000100802001b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076800800015db80200003 c568
private def c570 := addRow 569 573 0x3028e2388f58146c01476c0802002396180501522b0a020028ed820040046ec380601a45614020051db06008008d58700802486c2002002336140100923b16010008c4c38020022f6200100927b22010008b593008024a6000cb0020021f00cf8020021700035c008008240000038e008007c40000000000000101002001b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076a00800015dc00200003 c569
private def c571 := addRow 570 571 0x1800051d47ac0a3a0023b6040101522b0c028008e5820040348ac38060023760c0100921b0e010008d4c28020023362c02009248c40020022f644020092880032a0080088400d00020021700035e0080082400000390008007c40000000000000402008006e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076c00800015dc80200003 c570
private def c572 := addRow 571 576 0x1814751d47ec0a3800a3d604010011db0c0280a91d850100147ac10020023961c0300d23b0a010028f5830040046ec380401245610010011ab0a008049258b0080046661c0100118b1000804945910080045ece00601a6764c020052080032c00800884033e00800864000d70020020b000000e3802001f300000000000000404008006e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076e00800015dd00200003 c571
private def c573 := addRow 572 573 0x600014791fb028f0008f5810040548ec300a0023b6080100d23b0e018008e5830040248ac38040023730a008008d58b00802496310008008c591008024a6000ca802002230034000800864000d78020020b000000e4002001f30000000000000100802001bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077000800015dd80200003 c572
private def c574 := addRow 573 578 0x6051e47920b028e8028fd810040047ac300a02a49614040051fb04008008ed8700c03492c280400a3f60c010011cb0e0100491d840040046ec28020124b62c020011a98700400466c4002012536440200118b38018069a59300801486000cb0020022300cf8020021b00035c00800834000000e4802001f30000000000000101002001bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077200800015de00200003 c573
private def c575 := addRow 574 575 0x1800051f482c0a3e0023f6040101524b0c028008f58200403492c38060023b60c0100923b0e010008e4c28020023762c02009268c400200233644020092a80032a0080089400d00020021b00035e0080083400000390008007d40000000000000101802001bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077400800015de80200003 c574
private def c576 := addRow 575 580 0x18147d1f486c0a3c00a41604010011fb0c0280a92d8501001482c10020023d61c0300d25b0a010029058300400476c380401249610010011cb0a008049358b0080046e61c010011ab10008049559100800466ce00601a6b64c020052280032c0080089400d08020021b000d70020020f000000392008007d40000000000000404008006f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077600800015df00200003 c575
private def c577 := addRow 576 577 0x6000148121b02900009058100405496c300a0023f6080100d25b0e018008f58300402492c38040023b30a008008e58b0080249e310008008d591008024ae000ca802002270034000800874000d78020020f000000e4002001f700000000000000406008006f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077800800015df80200003 c576
private def c578 := addRow 577 582 0x6052048122b028f80290d8100400482c300a02a4d6140400521b04008008fd8700c0349ac280400a4360c010011eb0e0100492d8400400476c28020124f62c020011c9870040046ec400201257644020011ab38018069b5930080148e000cb002002270034200800874000d80020020f000000e4802001f700000000000000408008006f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077a00800015e000200003 c577
private def c579 := addRow 578 579 0x1800052148ac0a42002436040101526b0c02800905820040349ac38060023f60c0100925b0e010008f4c28020023b62c02009288c400200237644020092c80032a008008a400d00020021f00035e0080084400000390008007e40000000000000101802001bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077c00800015e080200003 c578
private def c580 := addRow 579 584 0x1814852148ec0a4000a456040100121b0c0280a93d850100148ac10020024161c0300d27b0a01002915830040047ec38040124d610010011eb0a008049458b0080047661c010011cb1000804965910080046ece00601a6f64c020052480032c008008a400d08020021f0003600080084400000392008007e40000000000000102002001bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077e00800015e100200003 c579
private def c581 := addRow 580 581 0x6000148923b0291000915810040549ec300a002436080100d27b0e01800905830040249ac38040023f30a008008f58b008024a6310008008e591008024b6000ca8020022b65c0100943b5e010008a4034000800884000d780200213000000394008007e40000000000000406008007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078000800015e180200003 c580
private def c582 := addRow 581 586 0x6052248924b029080291d810040048ac300a02a516140400523b040080090d8700c034a2c280400a4760c0100120b0e0100493d840040047ec28020125362c020011e98700400476c40020125b644020011cb4a02008a0d9c00c01496000cb0020022b0034200800884000d800200213000000e4802001fb00000000000000408008007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078200800015e200200003 c581
private def c583 := addRow 582 583 0x18000523492c0a46002476040101528b0c0280091582004034a2c38060024360c0100927b0e01000904c28020023f62c020092a8c40020023b644020092e80032a008008b5ad0080250ecb8020022b00d00020022300035e00800854000000e5002001fb0000000000000040a008007040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078400800015e280200003 c582
private def c584 := addRow 583 587 0xc0a4691a4b6052200524b020080091d86014054a6c280800a496080100122b0e0180694d8500801492c18020024361c0200928b080080090585004024aac58040023f30e008008f588004024bac88040023b00032c008008b400d0802002230003600080085400000392008007f40000000000000102002001c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600800015e300200003 c583
private def c585 := addRow 584 585 0x6000149125b029200092581004054a6c300a002476080100d29b0e0180091583004024a2c38040024330a008009058b008024ae310008008f591008024be00032e008008b4034000800894000d780200217000000394008007f40000000000000102802001c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078800800015e380200003 c584
private def c586 := addRow 585 589 0x302922489358148c01496c080200249618050152ab0a0200292d820040048ec380601a556140200525b060080091587008024a6c200200243614010092bb1601000904c38020023f620010092fb22010008f4000cb0020022f0034200800894000d800200217000000e4802001ff000000000000004080080071400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078a00800015e400200003 c585
private def c587 := addRow 586 587 0x1800052549ac0a4a0024b604010152ab0c0280092582004034aac38060024760c0100929b0e01000914c28020024362c020092c8c40020023f64402009308000cb8020022f00d00020022700035e00800864000000e5002001ff0000000000000040a0080071400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078c00800015e480200003 c586
private def c588 := addRow 587 591 0xc0a4a92a4f6052400526b020080092d86014054aec280800a4d6080100124b0e0180695d850080149ac18020024761c020092ab080080091585004024b2c58040024330e0080090588004024c2c88040023f00032c008008c400d08020022700036000800864000000e5802001ff0000000000000040c0080071400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078e00800015e500200003 c587
private def c589 := addRow 588 589 0x6000149927b029300093581004054aec300a0024b6080100d2bb0e0180092583004024aac38040024730a008009158b008024b63100080090591008024c600032e008008c400d1002002270003620080086400000394008008040000000000000102802001c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079000800015e580200003 c588
private def c590 := addRow 589 593 0x3029324c945814940149ec08020024d618050152cb0a0200293d8200400496c380601a596140200527b060080092587008024aec200200247614010092db1601000914c3802002436200100931b2201000904000cb0020023300342008008a4000d80020021b000000396008008040000000000000103002001c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079200800015e600200003 c589
private def c591 := addRow 590 591 0x180005274a2c0a4e0024f604010152cb0c0280093582004034b2c38060024b60c010092bb0e01000924c28020024762c020092e8c40020024364402009328000cb8020023300344008008a4000d88020021b000000e50020020300000000000000103802001c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079400800015e680200003 c590
private def c592 := addRow 591 595 0xc0a4e93a536052600528b020080093d86014054b6c280800a516080100126b0e0180696d85008014a2c18020024b61c020092cb080080092585004024bac58040024730e0080091588004024cac88040024300032c008008d400d08020022b00036000800874000000e5802002030000000000000040c00800724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079600800015e700200003 c591
private def c593 := addRow 592 593 0x600014a129b029400094581004054b6c300a0024f6080100d2db0e0180093583004024b2c38040024b30a008009258b008024be3100080091591008024ce00032e008008d400d10020022b0003620080087400000394008008140000000000000040e00800724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079800800015e780200003 c592
private def c594 := addRow 593 597 0x302942509558149c014a6c080200251618050152eb0a0200294d820040049ec380601a5d6140200529b060080093587008024b6c20020024b614010092fb1601000924c3802002476200100933b2201000914000cb0020023700342008008b4000d80020021f000000396008008140000000000000103002001cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079a00800015e800200003 c593
private def c595 := addRow 594 595 0x180005294aac0a5200253604010152eb0c0280094582004034bac38060024f60c010092db0e01000934c28020024b62c02009308c40020024764402009348000cb8020023700344008008b4000d88020021f000000398008008140000000000000103802001cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079c00800015e880200003 c594
private def c596 := addRow 595 599 0xc0a5294a57605280052ab020080094d86014054bec280800a556080100128b0e0180697d85008014aac18020024f61c020092eb080080093585004024c2c58040024b30e0080092588004024d2c88040024700032c008008e59800402532d88040023700d08020022f00036000800884000000e58020020700000000000000104002001cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079e00800015e900200003 c595
private def c597 := addRow 596 597 0x600014a92bb029500095581004054bec300a002536080100d2fb0e0180094583004024bac38040024f30a008009358b008024c63100080092591008024d600032e008008e400d10020022f00036200800884000000e6002002070000000000000040e00800734000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a000800015e980200003 c596
private def c598 := addRow 597 601 0x30295254965814a4014aec0802002556180501530b0a0200295d82004004a6c380601a61614020052bb060080094587008024bec20020024f6140100931b1601000934c38020024b6200100935b2201000924000cb0020023b6bc020094cb30008008e40342008008c40003640080088400000396008008240000000000000041000800734000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a200800015ea00200003 c597
private def c599 := addRow 598 599 0x1800052b4b2c0a56002576040101530b0c0280095582004034c2c38060025360c010092fb0e01000944c28020024f62c02009328c40020024b64402009368000cb8020023b00344008008c4000d880200223000000398008008240000000000000103802001cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a400800015ea80200003 c598
private def c600 := addRow 599 603 0xc0a5695a5b6052a0052cb020080095d86014054c6c280800a59608010012ab0e0180698d85008014b2c18020025361c0200930b080080094585004024cac58040024f30e0080093588004024dac88040024b0000cc0020023b00d0802002330000d900200223000000e58020020b00000000000000104002001cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a600800015eb00200003 c599
private def c601 := addRow 600 601 0x600014b12db029600096581004054c6c300a002576080100d31b0e0180095583004024c2c38040025330a008009458b008024ce3100080093591008024de00032e008008f400d10020023300036200800894000000e60020020b00000000000000104802001cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a800800015eb80200003 c600
private def c602 := addRow 601 605 0x30296258975814ac014b6c0802002596180501532b0a0200296d82004004aec380601a65614020052db060080095587008024c6c2002002536140100933b1601000944c38020024f6200100937b2201000934000330008008f400d18020023300036400800894000003960080083400000000000000410008007440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007aa00800015ec00200003 c601

private theorem allChecks : ∀ n : ℕ, 301 < n → n ≤ 602 → ∃ m w, 0 < m ∧ cert n m w = true := c602.ok


end PascalSweep

open PascalSweep OMA.S_mo_514243 in
private theorem finiteCuts602 : PascalCut602.FiniteCuts := by
  intro n hn1 hn2 u v d _ _ _
  obtain ⟨m,w,hm,hw⟩ := allChecks n hn1 hn2
  rcases le_or_gt 0 v with hv | hv
  · exact pos_case n (by omega) m w hm hw u v d hv
  · have h : (∑ q ∈ (cells n).filter (fun q => -d - 1 < -u * (q.1:ℤ) + -v * q.2),
          q.1.choose q.2) ≠
        ∑ q ∈ (cells n).filter (fun q => -u * (q.1:ℤ) + -v * q.2 ≤ -d - 1), q.1.choose q.2 :=
      pos_case n (by omega) m w hm hw (-u) (-v) (-d - 1) (by omega)
    have e1 : (cells n).filter (fun q : ℕ × ℕ => -d - 1 < -u * (q.1:ℤ) + -v * q.2) =
        (cells n).filter (fun q : ℕ × ℕ => u * (q.1:ℤ) + v * q.2 ≤ d) := by
      refine Finset.filter_congr (fun q _ => ?_)
      have e : -u * (q.1:ℤ) + -v * q.2 = -(u * q.1 + v * q.2) := by ring
      rw [e]; generalize u * (q.1:ℤ) + v * q.2 = t; omega
    have e2 : (cells n).filter (fun q : ℕ × ℕ => -u * (q.1:ℤ) + -v * q.2 ≤ -d - 1) =
        (cells n).filter (fun q : ℕ × ℕ => d < u * (q.1:ℤ) + v * q.2) := by
      refine Finset.filter_congr (fun q _ => ?_)
      have e : -u * (q.1:ℤ) + -v * q.2 = -(u * q.1 + v * q.2) := by ring
      rw [e]; generalize u * (q.1:ℤ) + v * q.2 = t; omega
    rw [e1, e2] at h
    exact Ne.symm h

namespace PascalSweep
open PascalCut602 OMA.S_mo_514243 Finset

def avoids (n : ℕ) (a b c : ℝ) :=
  ∀ q ∈ cells n, a * q.1 + b * q.2 ≠ c

noncomputable def lower (n : ℕ) (a b c : ℝ) : ℕ :=
  ∑ q ∈ cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0)

noncomputable def upper (n : ℕ) (a b c : ℝ) : ℕ :=
  ∑ q ∈ cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0)

theorem no_split (n : ℕ) (hn : 301 < n) (hmax : n ≤ 602)
    (a b c : ℝ) (avoid : avoids n a b c) : lower n a b c ≠ upper n a b c := by
  intro heq
  unfold lower upper at heq
  have hbox : ∀ q ∈ cells n, q.1 ≤ n+1 ∧ q.2 ≤ n+1 := by
    intro q hq
    simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hq
    omega
  obtain ⟨u,v,d,hu,hv,hd,hclass⟩ := integer_cut (N := n+1) (by omega) (cells n) hbox a b (-c)
    (by intro q hq h; exact avoid q hq (by linarith))
  rw [← Finset.sum_filter, ← Finset.sum_filter] at heq
  have e1 : (cells n).filter (fun q => a * (q.1:ℝ) + b * q.2 < c) =
      (cells n).filter (fun q => u * (q.1:ℤ) + v*q.2 ≤ d) := by
    refine Finset.filter_congr fun q hq => ?_
    rw [← (hclass q hq).1]
    constructor <;> intro h <;> linarith
  have e2 : (cells n).filter (fun q => c < a * (q.1:ℝ) + b * q.2) =
      (cells n).filter (fun q => d < u * (q.1:ℤ) + v*q.2) := by
    refine Finset.filter_congr fun q hq => ?_
    rw [← (hclass q hq).2]
    constructor <;> intro h <;> linarith
  rw [e1, e2] at heq
  push_cast at hu hv hd
  exact finiteCuts602 n hn hmax u v d hu hv hd heq.symm

lemma total {n : ℕ} {a b c : ℝ} (h : avoids n a b c) :
    lower n a b c + upper n a b c + 2*n + 4 = 2^(n+2) := by
  have he : lower n a b c + upper n a b c = Tsum n := by
    unfold lower upper Tsum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rcases lt_or_gt_of_ne (h q hq) with ht|ht
    · simp [ht,ht.not_gt]
    · simp [ht,ht.not_gt]
  rw [he,Tsum_eq,Tf]
  have : n < 2 ^ n := Nat.lt_two_pow_self
  rw [pow_add]
  omega

/-- Dunham's construction from the MSE discussion, with an explicit avoiding
line. It takes all bottom row entries except the first on the upper side. -/
theorem attain_two (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b c : ℝ, b ≠ 0 ∧ avoids n a b c ∧ lower n a b c = upper n a b c + 2 := by
  let a := (n:ℝ)+1
  let c := a*a+3/2
  have p (q : ℕ × ℕ) (hq : q ∈ cells n) :
      a * q.1 + 1 * q.2 < c ∧ ¬(q.1 = n+1 ∧ 2 ≤ q.2) ∨
      c < a * q.1 + 1 * q.2 ∧ (q.1 = n+1 ∧ 2 ≤ q.2) := by
    simp only [cells,mem_filter,mem_product,mem_Icc,mem_range] at hq
    have hu : (q.2:ℝ) ≤ n := by exact_mod_cast (show q.2 ≤ n by omega)
    dsimp [c,a]
    by_cases hr : q.1 = n+1
    · rw [hr, Nat.cast_add,Nat.cast_one]
      by_cases hk : 2 ≤ q.2
      · have : (2:ℝ) ≤ q.2 := by exact_mod_cast hk
        exact .inr ⟨by linarith, rfl,hk⟩
      · rw [show q.2 = 1 by omega, Nat.cast_one]
        exact .inl ⟨by linarith, by omega⟩
    · have hq' : (q.1:ℝ) ≤ n := by exact_mod_cast (show q.1 ≤ n by omega)
      exact .inl ⟨by nlinarith, fun h => hr h.1⟩
  have hh : avoids n a 1 c := by
    intro q hq
    rcases p q hq with h|h
    · exact h.1.ne
    · exact h.1.ne'
  refine ⟨a,1,c,one_ne_zero,hh,?_⟩
  have e : (cells n).filter (fun q => c < a * q.1 + 1 * q.2) =
      (Icc 2 n).image (fun k => (n+1,k)) := by
    ext q
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hq,hlt⟩
      rcases p q hq with h|h
      · exact absurd hlt h.1.not_gt
      · have hq' := hq
        simp only [cells,mem_filter,mem_product,mem_Icc,mem_range] at hq'
        exact ⟨q.2,mem_Icc.mpr ⟨h.2.2,by omega⟩, Prod.ext h.2.1.symm rfl⟩
    · rintro ⟨k,hk,rfl⟩
      rw [mem_Icc] at hk
      have hq : (n+1,k) ∈ cells n := by
        simp only [cells,mem_filter,mem_product,mem_Icc,mem_range]
        omega
      exact ⟨hq, ((p _ hq).resolve_left (fun h => h.2 ⟨rfl,hk.1⟩)).1⟩
  have hu : upper n a 1 c + (n+1) + 2 = 2^(n+1) := by
    unfold upper
    rw [← sum_filter,e,sum_image (by intro i _ j _ he; exact congrArg Prod.snd he)]
    have ht := row_total (n+1) (by omega)
    have ee : Icc 1 (n+1-1) = insert 1 (Icc 2 n) := by
      ext k
      simp only [mem_insert,mem_Icc]
      omega
    rw [ee,sum_insert (by simp),Nat.choose_one_right] at ht
    dsimp
    omega
  have ht := total hh
  rw [show n+2=n+1+1 by omega,pow_succ] at ht
  omega

def discrepancies (n : ℕ) : Set ℕ :=
  {z | ∃ a b c : ℝ, b ≠ 0 ∧ avoids n a b c ∧
    z = lower n a b c - upper n a b c + (upper n a b c - lower n a b c)}

/-- In this range the minimum absolute discrepancy is exactly two. -/
theorem sharp (n : ℕ) (hl : 301 < n) (hu : n ≤ 602) :
    IsLeast (discrepancies n) 2 := by
  constructor
  · obtain ⟨a,b,c,hb,h,e⟩ := attain_two n (by omega)
    exact ⟨a,b,c,hb,h,by omega⟩
  · rintro z ⟨a,b,c,_,h,rfl⟩
    have ht := total h
    rw [show n+2=n+1+1 by omega,pow_succ] at ht
    have he := no_split n hl hu a b c h
    omega

end PascalSweep

theorem OMA.solution : OMA.R_mo_514243_R3_H2_R1_H2_R1.H1 := by
  intro n hn hmax a b c _hb avoid
  exact PascalSweep.no_split n hn hmax a b c avoid
