import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Real Finset
open scoped Classical

/-!
## Two integer counts for the clipped record sum

Subdivide each logarithmic unit into Z = 65536 equal intervals. For tick k
let m be the least natural with 2^k < m^Z. At all the ticks we use,
k < Z log₂ m ≤ k+1. For positive q the integer test V m q = 0 says exactly that m D(q) < 1.
Write Q k for the least positive denominator passing that test.

If Q k = Q (k+21100) but Q k ≠ Q (k+152169), charge the full interval
[(k+1)/Z, (k+2)/Z] to q = Q k. The earlier denominators give p(q) ≤ (k+1)/Z.
The shorter equality gives (k+2)/Z < u(q), and failure of the longer
equality gives u(q) ≤ (k+1)/Z + 2. The two lags use the exact comparisons
2^152169 ≤ 5^65536 ≤ 2^152170.

All intervals charged to q fit inside [max (u(q)-2) p(q), u(q)].
Summing their disjoint lengths proves the bound once the two counts
below are established. Each count concerns a single fixed shift of the
same integer sequence. Both asymptotic estimates remain open.
-/

-- Bound the contribution of all the cells charged to a single index.
private lemma span_sum (f : ℕ → ℝ) (hf : Monotone f) (s : Finset ℕ)
    (a b : ℝ) (hab : a ≤ b)
    (hl : ∀ i ∈ s, a ≤ f i) (hr : ∀ i ∈ s, f (i+1) ≤ b) :
    ∑ i ∈ s, (f (i+1) - f i) ≤ b - a := by
  rcases s.eq_empty_or_nonempty with h | h
  · simpa [h] using sub_nonneg.mpr hab
  let l := s.min' h
  let u := s.max' h
  have hlu : l ≤ u := s.min'_le _ (s.max'_mem h)
  have hsub : s ⊆ Ico l (u+1) := fun i hi =>
    mem_Ico.mpr ⟨s.min'_le i hi,Nat.lt_succ_of_le (s.le_max' i hi)⟩
  calc
    _ ≤ ∑ i ∈ Ico l (u+1), (f (i+1) - f i) :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => sub_nonneg.mpr (hf (Nat.le_succ i)))
    _ = f (u+1) - f l := sum_Ico_sub f (by omega)
    _ ≤ _ := sub_le_sub (hr u (s.max'_mem h)) (hl l (s.min'_mem h))

private lemma charge (f : ℕ → ℝ) (hf : Monotone f) (s A : Finset ℕ) (Q : ℕ → ℕ)
    (p u : ℕ → ℝ) (hA : ∀ q ∈ A, p q ≤ u q)
    (hs : ∀ i ∈ s, Q i ∈ A ∧ max (u (Q i)-2) (p (Q i)) ≤ f i ∧ f (i+1) ≤ u (Q i)) :
    ∑ i ∈ s, (f (i+1)-f i) ≤ ∑ q ∈ A, min 2 (u q - p q) := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => (hs i hi).1)]
  refine sum_le_sum ?_
  intro q hq
  rw [show min 2 (u q - p q) = u q - max (u q-2) (p q) by
    rcases le_total (u q-2) (p q) with hh | hh
    · rw [max_eq_right hh,min_eq_right (by linarith)]
    rw [max_eq_left hh,min_eq_left (by linarith)]
    ring]
  apply span_sum f hf _ _ _ (max_le (by linarith) (hA q hq))
  · intro i hi
    obtain ⟨hi0,rfl⟩ := mem_filter.mp hi
    exact (hs i hi0).2.1
  intro i hi
  obtain ⟨hi0,rfl⟩ := mem_filter.mp hi
  exact (hs i hi0).2.2

-- Bounds on first arrivals for a mesh of Z steps per unit.
private lemma cell_inside {t : ℕ → ℝ} {Q : ℕ → ℕ} {Z c : ℝ} {s l k n : ℕ}
    (hz : 0 < Z) (hs : c*Z+2 ≤ (s:ℝ)) (hl : (l:ℝ) ≤ (c+2)*Z)
    (hk : ((n/2:ℕ):ℝ)*Z + 2*Z ≤ (k:ℝ))
    (hu : (k:ℝ)+1 ≤ ((n:ℝ)-1)*Z)
    (earlier : ∀ i : ℕ, i < Q k → t i * Z ≤ (k:ℝ)+1)
    (high : ((k+s:ℕ):ℝ) < t (Q (k+s))*Z)
    (low : Q k ≠ Q (k+l) → t (Q k)*Z ≤ ((k+l:ℕ):ℝ)+1)
    (eq : Q k = Q (k+s)) (ne : Q k ≠ Q (k+l)) :
    let u := t (Q k) - c
    let p := (insert 0 (range (Q k))).sup' (insert_nonempty _ _) t
    0 < Q k →
    ((((n/2:ℕ):ℝ)+2 < u ∧ u ≤ (n:ℝ)+1 ∧ p < u) ∧
      max (u-2) p ≤ ((k:ℝ)+1)/Z ∧ ((k:ℝ)+1+1)/Z ≤ u) := by
  intro u p hq
  have hp : p ≤ ((k:ℝ)+1)/Z := by
    refine sup'_le _ _ fun j hj => (le_div_iff₀ hz).mpr (earlier j ?_)
    rcases mem_insert.mp hj with rfl | h
    · exact hq
    exact mem_range.mp h
  have hm := low ne
  rw [← eq] at high
  push_cast at high hm
  have h1 : ((k:ℝ)+1+1)/Z < u := by
    rw [div_lt_iff₀ hz]
    dsimp only [u]
    linarith
  have h2 : u-2 ≤ ((k:ℝ)+1)/Z := by
    rw [le_div_iff₀ hz]
    dsimp only [u]
    linarith
  refine ⟨⟨lt_of_le_of_lt ?_ h1,?_,hp.trans_lt (lt_of_le_of_lt ?_ h1)⟩,
    max_le h2 hp,h1.le⟩
  · rw [le_div_iff₀ hz]; linarith
  · have h3 := (div_le_iff₀ hz).mpr hu
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hz.le

-- The next integer above the Z-th root lies within one mesh tick in log scale.
private lemma round_factor (z m : ℕ) (hm : 2*z ≤ m+1) :
    ((m:ℝ)+1)^z ≤ 2 * (m:ℝ)^z := by
  let a : ℝ := (m:ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 2*(z:ℝ) ≤ a := by dsimp [a]; exact_mod_cast hm
  have hi : -2 ≤ -(1/a) := by
    have h : 1/a ≤ 2 := (div_le_iff₀ ha).mpr (by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith
  have hd : 1/2 ≤ 1 + (z:ℝ) * -(1/a) := by
    field_simp
    linarith
  have he := hd.trans (one_add_mul_le_pow hi z)
  have he' := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le z)
  rw [← mul_pow,show (1 + -(1/a))*a = (m:ℝ) by field_simp; dsimp [a]; ring] at he'
  change a^z ≤ 2*(m:ℝ)^z
  linarith

private lemma mesh_bounds (z k : ℕ) (hz : 0 < z) (hk : 17*z ≤ k) (hb : 2*z ≤ 2^17) :
    let m := Nat.nthRoot z (2^k) + 1
    0 < m ∧ 2^k < m^z ∧ m^z ≤ 2^(k+1) ∧ (∀ n : ℕ, k+1 ≤ n*z → m ≤ 2^n) := by
  let r := Nat.nthRoot z (2^k)
  intro m
  have hm : 2^k < m^z := (Nat.nthRoot_lt_iff hz.ne').mp (Nat.lt_succ_self _)
  have hp : r^z ≤ 2^k := (Nat.le_nthRoot_iff hz.ne').mp le_rfl
  have hh : (2^17:ℕ) < m := by
    apply (Nat.pow_lt_pow_iff_left hz.ne').mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hk).trans_lt hm
  have hf : (r+1)^z ≤ 2*r^z := by
    exact_mod_cast round_factor z r (hb.trans hh.le)
  have hu : m^z ≤ 2^(k+1) := by
    rw [pow_succ, mul_comm]
    exact hf.trans (Nat.mul_le_mul_left _ hp)
  refine ⟨Nat.succ_pos _,hm,hu,?_⟩
  intro n hn
  apply (Nat.pow_le_pow_iff_left hz.ne').mp
  rw [← pow_mul]
  exact hu.trans (Nat.pow_le_pow_right (by decide) hn)

private lemma ticks (z k m : ℕ) (hm : 0 < m)
    (hl : 2^k < m^z) (hu : m^z ≤ 2^(k+1)) :
    (k:ℝ) < logb 2 m * (z:ℝ) ∧ logb 2 m * (z:ℝ) ≤ (k:ℝ)+1 := by
  have hl' : (2:ℝ)^k < (m:ℝ)^z := by exact_mod_cast hl
  have hu' : (m:ℝ)^z ≤ (2:ℝ)^(k+1) := by exact_mod_cast hu
  have h1 := Real.logb_lt_logb (b:=2) (by norm_num) (by positivity) hl'
  have h2 := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mpr hu'
  have h : logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [Real.logb_pow,Real.logb_pow,h,mul_one,mul_comm (z:ℝ)] at h1 h2
  exact ⟨h1,by push_cast at h2; exact h2⟩


-- Exact lag constants. The comparisons only involve natural powers.
private lemma mesh_shift :
    logb 2 (5/4) * 65536 + 2 ≤ (21100:ℝ) ∧
    (152169:ℝ) ≤ (logb 2 (5/4)+2)*65536 := by
  have a : (2:ℕ)^152169 ≤ 5^65536 := by decide +kernel
  have b : (5:ℕ)^65536 ≤ 2^152170 := by decide +kernel
  have ha : (2:ℝ)^152169 ≤ (5:ℝ)^65536 := by exact_mod_cast a
  have hb : (5:ℝ)^65536 ≤ (2:ℝ)^152170 := by exact_mod_cast b
  have h1 := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mpr ha
  have h2 := (Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity)).mpr hb
  have h : logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have h4 : logb 2 4 = 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.logb_pow,h]; norm_num
  rw [Real.logb_pow, Real.logb_pow,h] at h1 h2
  rw [Real.logb_div (by norm_num) (by norm_num),h4]
  norm_num at h1 h2
  constructor <;> linarith

private lemma log_comparison (m d : ℝ) (hm : 0 < m) (hd : 0 < d) :
    m*d < 1 ↔ logb 2 m < -logb 2 d := by
  rw [← not_le, ← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num) (by positivity),
    Real.logb_one,Real.logb_mul hm.ne' hd.ne']
  constructor <;> intro h <;> linarith

-- Inserting m*m+1 makes this minimum a finite expression for all inputs.
-- The Dirichlet witness proves that the inserted value is never selected.
private lemma least_hit (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (hit : ∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    (m : ℕ) (hm : 0 < m) :
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    let q := (insert (m*m+1) S).min' (insert_nonempty _ _)
    0 < q ∧ q ≤ m*m ∧ (m:ℝ)*D q < 1 ∧
      ∀ i : ℕ, 0 < i → i < q → ¬ (m:ℝ)*D i < 1 := by
  intro S q
  obtain ⟨j,hj,h⟩ := hit m hm
  have hmem : j ∈ S := mem_filter.mpr ⟨hj,(bin m j hm (mem_Ioc.mp hj).1).mpr h⟩
  have hq : q ≤ m*m :=
    ((insert (m*m+1) S).min'_le j (mem_insert_of_mem hmem)).trans (mem_Ioc.mp hj).2
  have hqmem : q ∈ insert (m*m+1) S := min'_mem _ _
  have hs := (mem_insert.mp hqmem).resolve_left (by omega)
  obtain ⟨hq',hv⟩ := mem_filter.mp hs
  have hqp := (mem_Ioc.mp hq').1
  refine ⟨hqp,hq,(bin m q hm hqp).mp hv,?_⟩
  intro i hi hiq h'
  have hiS : i ∈ S := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hi,hiq.le.trans hq⟩,(bin m i hm hi).mpr h'⟩
  exact hiq.not_ge ((insert (m*m+1) S).min'_le i (mem_insert_of_mem hiS))

private lemma arrival (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (pos : ∀ q : ℕ, 0 < q → 0 < D q)
    (hit : ∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1)
    (bin : ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1))
    (k : ℕ) (hk : 17*65536 ≤ k) :
    let m := Nat.nthRoot 65536 (2^k) + 1
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    let q := (insert (m*m+1) S).min' (insert_nonempty _ _)
    let t := fun i => -logb 2 (D i)
    0 < q ∧ (∀ n : ℕ, k+1 ≤ n*65536 → q ≤ 2^(n+n)) ∧
    (k:ℝ) < t q * 65536 ∧
    ∀ i : ℕ, 0 < i → i < q → t i * 65536 ≤ (k:ℝ)+1 := by
  intro m S q t
  have mb := mesh_bounds 65536 k (by decide) hk (by decide)
  have hq := least_hit D V hit bin m mb.1
  have mt := ticks _ _ _ mb.1 mb.2.1 mb.2.2.1
  norm_num only [Nat.cast_ofNat] at mt
  have hm : 0 < (m:ℝ) := by exact_mod_cast mb.1
  refine ⟨hq.1,?_,?_,?_⟩
  · intro n hn
    have hb := mb.2.2.2 n hn
    rw [pow_add]
    exact hq.2.1.trans (Nat.mul_le_mul hb hb)
  · have hd : logb 2 m < t q := (log_comparison _ _ hm (pos q hq.1)).mp hq.2.2.1
    exact mt.1.trans (mul_lt_mul_of_pos_right hd (by norm_num))
  · intro i hi hiq
    have hnd := hq.2.2.2 i hi hiq
    rw [log_comparison _ _ hm (pos i hi)] at hnd
    exact (mul_le_mul_of_nonneg_right (le_of_not_gt hnd) (by norm_num : (0:ℝ) ≤ 65536)).trans mt.2

private lemma mesh_cover (t : ℕ → ℝ) (Q : ℕ → ℕ) (n : ℕ)
    (hn : 34 ≤ n) (ht : t 0 = 0)
    (arr : ∀ k : ℕ, 17*65536 ≤ k →
      0 < Q k ∧ (∀ n : ℕ, k+1 ≤ n*65536 → Q k ≤ 2^(n+n)) ∧
      (k:ℝ) < t (Q k) * 65536 ∧
      ∀ i : ℕ, 0 < i → i < Q k → t i * 65536 ≤ (k:ℝ)+1) :
    let W := Ico ((n/2+2)*65536) ((n-1)*65536)
    let S := W.filter (fun k => Q k = Q (k+21100))
    let T := W.filter (fun k => Q k = Q (k+152169))
    let u := fun q => t q - logb 2 (5/4)
    let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
    let A := (Ioc 0 (2^(n+n))).filter (fun q =>
      (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
    (#(S \ T) : ℝ) / 65536 ≤ ∑ q ∈ A, min 2 (u q - p q) := by
  intro W S T u p A
  let f := fun k : ℕ => ((k:ℝ)+1)/65536
  have hf : Monotone f := by
    intro i j h
    dsimp only [f]
    gcongr
  have he : (#(S \ T) : ℝ) / 65536 = ∑ i ∈ S \ T, (f (i+1)-f i) := by
    simp_rw [show ∀ i, f (i+1)-f i = 1/65536 by
      intro i; dsimp only [f]; push_cast; ring]
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [he]
  refine charge f hf _ _ Q p u (fun q hq => (mem_filter.mp hq).2.2.2.le) ?_
  intro k h
  obtain ⟨hs,ht'⟩ := mem_sdiff.mp h
  obtain ⟨hw,eq⟩ := mem_filter.mp hs
  have ne : Q k ≠ Q (k+152169) := fun hh => ht' (mem_filter.mpr ⟨hw,hh⟩)
  obtain ⟨hk,hu⟩ := mem_Ico.mp hw
  have hmin : 17*65536 ≤ k :=
    (Nat.mul_le_mul_right 65536 (show 17 ≤ n/2+2 by omega)).trans hk
  have hq := arr k hmin
  have high := (arr (k+21100) (hmin.trans (Nat.le_add_right _ _))).2.2.1
  have earlier : ∀ i, i < Q k → t i*65536 ≤ (k:ℝ)+1 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [ht,zero_mul]
      positivity
    exact hq.2.2.2 i hp hi
  have low : t (Q k)*65536 ≤ ((k+152169:ℕ):ℝ)+1 := by
    have hl := arr (k+152169) (hmin.trans (Nat.le_add_right _ _))
    apply hl.2.2.2 _ hq.1
    rcases ne.lt_or_gt with hh | hh
    · exact hh
    have hx := hl.2.2.1
    push_cast at hx
    linarith only [hx,earlier _ hh]
  have hl' : ((n/2:ℕ):ℝ)*65536 + 2*65536 ≤ (k:ℝ) := by
    rw [← add_mul]
    exact_mod_cast hk
  have hu' : (k:ℝ)+1 ≤ ((n:ℝ)-1)*65536 := by
    have h' : (k:ℝ)+1 ≤ (↑(n-1:ℕ):ℝ)*65536 := by exact_mod_cast Nat.succ_le_of_lt hu
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h'
  have hcell := cell_inside (t:=t) (Q:=Q) (n:=n) (k:=k) (c:=logb 2 (5/4)) (by norm_num : (0:ℝ) < 65536)
    (s:=21100) (l:=152169) (by simpa using mesh_shift.1) (by simpa using mesh_shift.2)
    hl' hu' earlier high (fun _ => low) eq ne hq.1
  have hub := (Nat.succ_le_of_lt hu).trans (Nat.mul_le_mul_right 65536 (Nat.sub_le n 1))
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.1,hq.2.1 n hub⟩,hcell.1⟩,hcell.2.1,?_⟩
  dsimp only [f]
  rw [Nat.cast_add,Nat.cast_one]
  exact hcell.2.2

private lemma from_counts (n : ℕ) (S T : Finset ℕ) (g : ℝ)
    (hs : 3354 * 65536 * n ≤ 10000 * S.card)
    (ht : 10000 * T.card ≤ 264 * 65536 * n)
    (h : (#(S \ T) : ℝ) / 65536 ≤ g) :
    618 * (n:ℝ) ≤ 2000*g := by
  have hi := card_le_card (inter_subset_right (s₁:=S) (s₂:=T))
  have he := card_sdiff_add_card_inter S T
  have hx : 618 * 65536 * n ≤ 2000 * (S \ T).card := by omega
  have hy : 618 * 65536 * (n:ℝ) ≤ 2000 * (#(S \ T) : ℝ) := by exact_mod_cast hx
  linarith

open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

-- The following three private lemmas through residual_bin are from the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/415678
-- Credit: @MonMothma1ABY
private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

private lemma box_test :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  ∀ m q : ℕ, 0 < m → 0 < q → (V m q = 0 ↔ (m:ℝ)*D q < 1) := by
  intro a b r D V m q hm hq
  let e := fun d : ℕ =>
    let u := Nat.sqrt ((m*q)^2/d) % m
    min u (m-1-u)
  have ha := residual_bin 2 m q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 m q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < m * |r a q| ∧ m * |r a q| < e 2 + 1) at ha
  change ((e 3:ℝ) < m * |r b q| ∧ m * |r b q| < e 3 + 1) at hb
  have test {i : ℕ} {x : ℝ} (h : (i:ℝ) < x ∧ x < i+1) : i = 0 ↔ x < 1 := by
    constructor
    · rintro rfl
      simpa using h.2
    · intro hx
      have h' : i < 1 := by exact_mod_cast h.1.trans hx
      omega
  change max (e 2) (e 3) = 0 ↔ (m:ℝ)*max |r a q| |r b q| < 1
  rw [mul_max_of_nonneg _ _ (by positivity),max_lt_iff,← test ha,← test hb]
  omega

-- Adapted from distance_facts in the defining reduction by @MonMothma1ABY.
-- The estimates here use every integer side length, including 1.
private lemma all_boxes :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  D 0 = 0 ∧ (∀ q, 0 < q → 0 < D q) ∧
    (∀ m : ℕ, 0 < m → ∃ q ∈ Ioc 0 (m*m), (m:ℝ)*D q < 1) := by
  intro a b r D
  refine ⟨?_,?_,?_⟩
  · norm_num [D,r]
  · intro q hq
    have ha : Irrational a := by
      dsimp only [a]
      rw [one_div]
      exact (irrational_sqrt_two).inv
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr
      ((ha.natCast_mul hq.ne').ne_int ⌊q*a+1/2⌋))) (le_max_left _ _)
  · intro m hm
    obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b m hm
    refine ⟨q,mem_Ioc.mpr ⟨hq,hb⟩,(lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mp ?_⟩
    exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)

/-- How often the least successful denominator persists for the shorter interval. -/
def H1 : Prop :=
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  let Q := fun k : ℕ =>
    let m := Nat.nthRoot 65536 (2^k) + 1
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    (insert (m*m+1) S).min' (insert_nonempty _ _)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let W := Ico ((n/2+2)*65536) ((n-1)*65536)
    3354 * 65536 * n ≤ 10000 * (W.filter fun k => Q k = Q (k+21100)).card

/-- An upper bound on persistence at the longer interval. -/
def H2 : Prop :=
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  let Q := fun k : ℕ =>
    let m := Nat.nthRoot 65536 (2^k) + 1
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    (insert (m*m+1) S).min' (insert_nonempty _ _)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let W := Ico ((n/2+2)*65536) ((n-1)*65536)
    10000 * (W.filter fun k => Q k = Q (k+152169)).card ≤ 264 * 65536 * n

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨b₁,h₁⟩ ⟨b₂,h₂⟩
  refine ⟨b₁+b₂+34,?_⟩
  intro n hn
  have hn₁ : b₁ ≤ n := by omega
  have hn₂ : b₂ ≤ n := by omega
  have hn' : 34 ≤ n := by omega
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let V := fun m q : ℕ =>
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((m*q)^2/d) % m
      min r (m-1-r)
    max (e 2) (e 3)
  let Q := fun k : ℕ =>
    let m := Nat.nthRoot 65536 (2^k) + 1
    let S := (Ioc 0 (m*m)).filter (fun q => V m q = 0)
    (insert (m*m+1) S).min' (insert_nonempty _ _)
  let t := fun q => -logb 2 (D q)
  have h0 : t 0 = 0 := by
    have hd : D 0 = 0 := all_boxes.1
    dsimp only [t]
    rw [hd, Real.logb_zero,neg_zero]
  have ha : ∀ k : ℕ, 17*65536 ≤ k →
      0 < Q k ∧ (∀ n : ℕ, k+1 ≤ n*65536 → Q k ≤ 2^(n+n)) ∧
      (k:ℝ) < t (Q k) * 65536 ∧
      ∀ i : ℕ, 0 < i → i < Q k → t i * 65536 ≤ (k:ℝ)+1 :=
    arrival D V all_boxes.2.1 all_boxes.2.2 box_test
  exact from_counts n _ _ _ (h₁ n hn₁) (h₂ n hn₂) (mesh_cover t Q n hn' h0 ha)

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
