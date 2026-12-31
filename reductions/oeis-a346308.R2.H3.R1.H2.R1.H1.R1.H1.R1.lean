import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1

open Real Finset
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

/-!
# Dyadic visits from counts in fixed boxes

Put H = 4^k. For each of the two coordinates, use a single integer
stride A for the entire range 1 ≤ q ≤ H. The square gap in fixed_stride
shows that dividing q*A by L gives the exact integer part of M*q/√d.
Folding its residue about the midpoint gives the bin for distance to
the nearest integer. Thus V k q < 320 detects a visit, and the bin of a
visit locates its normalized distance to within 1/320.

At each of the 128 heights h*H/128, consider all visits up to that
height. A successful test needs a nonempty set, with every visit above
H/1024 and in the indicated bins. One can lower bound these counts
using just prefixes with a single visit. H1 asks about the middle
annulus. H2 asks for separate counts on alternating strips of six
widths. These two frequency estimates remain open.

Each successful test applies to the first visit. The height condition
implies Q k > 2^n except possibly at the first five indices of the
window. For bin t, the integer min(127,t,319-t) divided by 320 is a
lower bound for the capped mass. H1 controls its leading bit and H2
controls each lower bit. Adding gives at least
(64 * 3/10 + 63 * 29/100) n - 5 * 127 units of size 1/320.
This covers 7n/60 for n ≥ 5000.
-/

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

private lemma joint_bin (k q : ℕ) (hq : 0 < q) :
    let M := 320 * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < 320 * (2^k * D) ∧ 320 * (2^k * D) < v + 1 := by
  intro M e v u D
  have hm : 0 < M := by dsimp [M]; positivity
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  have hM : (M:ℝ) = 320 * 2^k := by dsimp only [M]; push_cast; rfl
  rw [← mul_assoc, ← hM]
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma root_bounds {d : ℕ} (hd : 0 < d) (y : ℕ) :
    let z := Nat.sqrt (y^2 / d)
    z^2*d ≤ y^2 ∧ y^2 < (z+1)^2*d ∧ z ≤ y := by
  intro z
  have h : z^2*d ≤ y^2 := (Nat.le_div_iff_mul_le hd).mp (by
    rw [sq]
    exact Nat.sqrt_le _)
  refine ⟨h,(Nat.div_lt_iff_lt_mul hd).mp ?_, ?_⟩
  · rw [sq (z+1)]
    exact Nat.lt_succ_sqrt _
  · by_contra! hl
    have h1 : y^2 < z^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl
    exact h1.not_ge (le_trans (Nat.le_mul_of_pos_right _ hd) h)

private lemma fixed_stride (M H q d : ℕ) (hM : 0 < M) (hH : 0 < H)
    (hq : 0 < q) (h : q ≤ H) (hd : 0 < d) (hd' : d ≤ 3) :
    let L := 16*M*H^2
    let A := Nat.sqrt ((M*L)^2/d)
    q*(A+1) / L = Nat.sqrt ((M*q)^2/d) := by
  intro L A
  let B := Nat.sqrt ((M*q)^2/d)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : A^2*d ≤ (M*L)^2 ∧ (M*L)^2 < (A+1)^2*d ∧ A ≤ M*L := root_bounds hd _
  have hB : B^2*d ≤ (M*q)^2 ∧ (M*q)^2 < (B+1)^2*d ∧ B ≤ M*q := root_bounds hd _
  have hlow : (B*L)^2*d < (q*(A+1))^2*d := by
    calc
      _ = B^2*d * L^2 := by ring
      _ ≤ (M*q)^2 * L^2 := Nat.mul_le_mul_right _ hB.1
      _ = (M*L)^2 * q^2 := by ring
      _ < (A+1)^2*d * q^2 := Nat.mul_lt_mul_of_pos_right hA.2.1 (by positivity)
      _ = _ := by ring
  have he : (2*A+1)*d*q^2 < L^2 := by
    calc
      _ ≤ (3*(M*L))*3*H^2 := by
        have hsmall : 2*A+1 ≤ 3*(M*L) := by
          have h₁ := hA.2.2
          have h₂ : 0 < M*L := by positivity
          omega
        gcongr
      _ = 9*M*H^2*L := by ring
      _ < 16*M*H^2*L := by gcongr; norm_num
      _ = L^2 := (sq L).symm
  have hhigh : (q*(A+1))^2*d < ((B+1)*L)^2*d := by
    calc
      _ = A^2*d*q^2 + (2*A+1)*d*q^2 := by ring
      _ < (M*L)^2*q^2 + L^2 := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hA.1) he
      _ = ((M*q)^2+1)*L^2 := by ring
      _ ≤ (B+1)^2*d*L^2 := Nat.mul_le_mul_right _ hB.2.1
      _ = _ := by ring
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hL]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_mul_lt_mul_right hhigh (by omega))
  · apply (Nat.le_div_iff_mul_le hL).mpr
    exact ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_right hlow (by omega))).le

private lemma word_value (t : ℕ) (ht : t < 320) :
    let mid := if 64 ≤ t ∧ t < 256 then 64 else 0
    let bit := fun j : ℕ => if t/64 = 2 ∨
        ((if t < 128 then t else 319-t) / j) % 2 = 1 then j else 0
    mid + bit 32 + bit 16 + bit 8 + bit 4 + bit 2 + bit 1 =
      min 127 (min t (319-t)) := by
  intro mid bit
  let u := min 127 (min t (319-t))
  have top : mid = u / 64 * 64 := by
    dsimp only [mid,u]
    split <;> omega
  have dig (j : ℕ) (hj : j ∈ ({1,2,4,8,16,32} : Finset ℕ)) :
      bit j = ((u / j) % 2) * j := by
    dsimp only [bit]
    by_cases hc : t / 64 = 2
    · rw [if_pos (Or.inl hc),show u = 127 by dsimp only [u]; omega]
      fin_cases hj <;> norm_num
    have he : (if t < 128 then t else 319-t) = u := by
      dsimp only [u]
      split <;> omega
    rw [he]
    split
    · next h => rw [h.resolve_left hc, one_mul]
    · next h => rw [show u / j % 2 = 0 by omega, zero_mul]
  rw [top,dig 32 (by decide),dig 16 (by decide),dig 8 (by decide),dig 4 (by decide),
    dig 2 (by decide),dig 1 (by decide)]
  change _ = u
  omega

private lemma weight_lower (x : ℝ) (t : ℕ) (ht : t < 320)
    (hx : (t:ℝ) < 320*x ∧ 320*x < t+1) :
    (min 127 (min t (319-t)) : ℕ) ≤ (320:ℝ) * min (2/5) (min x (1-x)) := by
  have ht' : ((319-t : ℕ):ℝ) + t = 319 := by
    exact_mod_cast (by omega : (319-t)+t=319)
  push_cast
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 320),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 320)]
  exact le_min ((min_le_left _ _).trans (by norm_num))
    ((min_le_right _ _).trans (le_min ((min_le_left _ _).trans hx.1.le)
      ((min_le_right _ _).trans (by linarith [hx.2]))))

private lemma count_bit (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    ∑ k ∈ A, (if p k then d else 0) = #(A.filter p) * d := by
  rw [← sum_filter, sum_const, smul_eq_mul]

private lemma word_sum (A : Finset ℕ) (t : ℕ → ℕ) (ht : ∀ k, t k < 320) :
    let mid := fun k => 64 ≤ t k ∧ t k < 256
    let bit := fun (j k : ℕ) => t k/64 = 2 ∨
      ((if t k < 128 then t k else 319-t k) / j) % 2 = 1
    ∀ n : ℕ, 3*n ≤ 10 * (#(A.filter mid) + 5) →
      (∀ j ∈ ({1,2,4,8,16,32} : Finset ℕ), 29*n ≤ 100 * (#(A.filter (bit j)) + 5)) →
      3747*n ≤ 100 * ((∑ k ∈ A, min 127 (min (t k) (319-t k))) + 635) := by
  intro mid bit n hm hb
  have eq : (∑ k ∈ A, min 127 (min (t k) (319-t k))) =
      #(A.filter mid) * 64 + #(A.filter (bit 32)) * 32 + #(A.filter (bit 16)) * 16 +
      #(A.filter (bit 8)) * 8 + #(A.filter (bit 4)) * 4 +
      #(A.filter (bit 2)) * 2 + #(A.filter (bit 1)) * 1 := by
    simp only [← count_bit, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => (word_value (t k) (ht k)).symm)
  rw [eq]
  have h₁ := hb 1 (by decide)
  have h₂ := hb 2 (by decide)
  have h₄ := hb 4 (by decide)
  have h₈ := hb 8 (by decide)
  have h₁₆ := hb 16 (by decide)
  have h₃₂ := hb 32 (by decide)
  omega

private lemma mass_bound (A : Finset ℕ) (t : ℕ → ℕ) (x : ℕ → ℝ)
    (ht : ∀ k, t k < 320)
    (hx : ∀ k, (t k:ℝ) < 320*x k ∧ 320*x k < t k+1)
    (n : ℕ) (hlarge : 5000 ≤ n) (hs : 3747*n ≤ 100 * ((∑ k ∈ A, min 127 (min (t k) (319-t k))) + 635)) :
    7*(n:ℝ)/60 ≤ ∑ k ∈ A, min (2/5) (min (x k) (1-x k)) := by
  let v := fun k => min 127 (min (t k) (319-t k))
  have hc : 3747*(n:ℝ) ≤ 100 * ((↑(∑ k ∈ A, v k):ℝ) + 635) := by
    exact_mod_cast hs
  have hw : (↑(∑ k ∈ A, v k):ℝ) ≤ 320 * ∑ k ∈ A, min (2/5) (min (x k) (1-x k)) := by
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum (fun k _ => weight_lower _ _ (ht k) (hx k))
  have hn : (5000:ℝ) ≤ n := by exact_mod_cast hlarge
  linarith

private lemma scaled_box :
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  ∀ k q : ℕ, 0 < q → q ≤ 2^(k+k) →
    (V k q:ℝ) < 320 * (2^k * D q) ∧ 320 * (2^k * D q) < V k q + 1 := by
  intro V a b u D k q hq h
  let M := 320 * 2^k
  have hM : 0 < M := by dsimp [M]; positivity
  have h2 := fixed_stride M (2^(k+k)) q 2 hM (by positivity) hq h (by decide) (by decide)
  have h3 := fixed_stride M (2^(k+k)) q 3 hM (by positivity) hq h (by decide) (by decide)
  dsimp only [V]
  rw [h2,h3]
  exact joint_bin k q hq

private lemma box_iff {v : ℕ} {x : ℝ} (h : (v:ℝ) < 320*x ∧ 320*x < v+1) :
    v < 320 ↔ x < 1 := by
  constructor
  · intro hv
    have : (v:ℝ) + 1 ≤ 320 := by exact_mod_cast (show v+1 ≤ 320 by omega)
    linarith
  · intro hx
    have : (v:ℝ) < 320 := by linarith
    exact_mod_cast this

private lemma prefix_bound (n : ℕ) (V : ℕ → ℕ → ℕ) (Q : ℕ → ℕ)
    (ok : ∀ k, 0 < Q k ∧ V k (Q k) < 320)
    (first : ∀ k q, 0 < q → q ≤ 2^(k+k) → V k q < 320 → Q k ≤ q)
    (test p : ℕ → Prop) [DecidablePred test] [DecidablePred p]
    (cert : ∀ k, test k → ∃ h ∈ Ioc 0 128,
      let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
      S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧ p (V k i)) :
    #((Ioc (n/2) n).filter test) ≤
      #(((Ioc (n/2) n).filter (fun k => 2^n < Q k)).filter (fun k => p (V k (Q k)))) + 5 := by
  let T := ((Ioc (n/2) n).filter (fun k => 2^n < Q k)).filter (fun k => p (V k (Q k)))
  let E := Ioc (n/2) (n/2 + 5)
  have hs : (Ioc (n/2) n).filter test ⊆ T ∪ E := by
    intro k hk
    obtain ⟨hk,ht⟩ := mem_filter.mp hk
    by_cases early : k ≤ n/2 + 5
    · exact mem_union_right _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,early⟩)
    obtain ⟨h,hh,⟨q,hq⟩,ha⟩ := cert k ht
    obtain ⟨hq,hv⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
    have hc : h * 2^(k+k) / 128 ≤ 2^(k+k) := by
      calc
        _ ≤ 128 * 2^(k+k) / 128 := Nat.div_le_div_right (Nat.mul_le_mul_right _ (mem_Ioc.mp hh).2)
        _ = _ := Nat.mul_div_cancel_left _ (by decide)
    have hf : Q k ≤ q := first k q hl (hu.trans hc) hv
    obtain ⟨hm,hp⟩ := ha (Q k) (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(ok k).1,hf.trans hu⟩,(ok k).2⟩)
    have hx : 2^n ≤ (2:ℕ)^(k+k) / 1024 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
      change 2^n * 2^10 ≤ 2^(k+k)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hk,hx.trans_lt hm⟩,hp⟩)
  have hE : E.card = 5 := by simp [E]
  exact (card_le_card hs).trans ((card_union_le T E).trans (by rw [hE]))

private lemma sufficient (D : ℕ → ℝ) (Q : ℕ → ℕ) (V : ℕ → ℕ → ℕ)
    (hit : ∀ k, 0 < Q k ∧ Q k ≤ 2^(k+k) ∧ 2^k * D (Q k) < 1)
    (first : ∀ k q, 0 < q → 2^k * D q < 1 → Q k ≤ q)
    (hv : ∀ k q, 0 < q → q ≤ 2^(k+k) →
      (V k q:ℝ) < 320 * (2^k * D q) ∧ 320 * (2^k * D q) < V k q + 1) :
  let middle := fun k : ℕ => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧ 64 ≤ V k i ∧ V k i < 256
  let stripe := fun (j k : ℕ) => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧
      (V k i / 64 = 2 ∨ ((if V k i < 128 then V k i else 319 - V k i) / j) % 2 = 1)
  ∀ n : ℕ, 5000 ≤ n →
    3*n ≤ 10 * #((Ioc (n/2) n).filter middle) →
    (∀ j ∈ ({1,2,4,8,16,32} : Finset ℕ),
      29*n ≤ 100 * #((Ioc (n/2) n).filter (stripe j))) →
     7*(n:ℝ)/60 ≤ ∑ k ∈ Ioc (n/2) n with 2^n < Q k,
       min (2/5) (min (2^k * D (Q k)) (1 - 2^k * D (Q k))) := by
  intro middle stripe n hlarge h₂ h₃
  let A := (Ioc (n/2) n).filter (fun k => 2^n < Q k)
  let t := fun k => V k (Q k)
  let x := fun k => 2^k * D (Q k)
  have hx (k) : (t k:ℝ) < 320*x k ∧ 320*x k < t k+1 :=
    hv k _ (hit k).1 (hit k).2.1
  have ht (k) : t k < 320 := (box_iff (hx k)).mpr (hit k).2.2
  have ok (k) : 0 < Q k ∧ V k (Q k) < 320 := ⟨(hit k).1,ht k⟩
  have fr (k q) (hp : 0 < q) (hb : q ≤ 2^(k+k)) (he : V k q < 320) : Q k ≤ q :=
    first k q hp ((box_iff (hv k q hp hb)).mp he)
  have hsum : 3747*n ≤ 100 * ((∑ k ∈ A, min 127 (min (t k) (319-t k))) + 635) := by
    apply word_sum A t ht n
    · exact h₂.trans (Nat.mul_le_mul_left _ (prefix_bound n V Q ok fr middle
        (fun v => 64 ≤ v ∧ v < 256)
        (fun _ h => h)))
    · intro j hj
      exact (h₃ j hj).trans (Nat.mul_le_mul_left _ (prefix_bound n V Q ok fr (stripe j)
        (fun v => v/64 = 2 ∨ ((if v < 128 then v else 319-v) / j) % 2 = 1)
        (fun _ h => h)))
  exact mass_bound A t x ht hx n hlarge hsum

-- The parent dyadic_returns by @MonMothma1ABY uses joint and round_nearest.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b32f2561cdf4cd51db71911710c1cb2cf88d956f/reductions/oeis-a346308.R2.H3.R1.H2.R1.H1.R1.lean#L227-L245 (via LTS Wiki)
private lemma first_return (a b : ℝ) :
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  ∀ k, 0 < Q k ∧ Q k ≤ 2^(k+k) ∧ 2^k * D (Q k) < 1 := by
  intro u D Q k
  obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b (2^k) (by positivity)
  push_cast at hz hv
  have he : q ∈ {j : ℕ | 0 < j ∧ 2^k * D j < 1} := by
    refine ⟨hq,(lt_div_iff₀' (by positivity : 0 < (2:ℝ)^k)).mp ?_⟩
    exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)
  have h : Q k ∈ {j : ℕ | 0 < j ∧ 2^k * D j < 1} := Nat.sInf_mem ⟨q,he⟩
  rw [pow_add]
  exact ⟨h.1,(Nat.sInf_le he).trans hb,h.2⟩

/-- A frequency bound for the central annulus. -/
def H1 : Prop :=
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  let middle := fun k : ℕ => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧ 64 ≤ V k i ∧ V k i < 256
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    3*n ≤ 10 * #((Ioc (n/2) n).filter middle)

/-- A frequency bound for each width of alternating strips. -/
def H2 : Prop :=
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  let stripe := fun (j k : ℕ) => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧
      (V k i / 64 = 2 ∨ ((if V k i < 128 then V k i else 319 - V k i) / j) % 2 = 1)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ j ∈ ({1,2,4,8,16,32} : Finset ℕ),
    29*n ≤ 100 * #((Ioc (n/2) n).filter (stripe j))

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let u := fun (t : ℝ) (i : ℕ) => i*t - ⌊i*t+1/2⌋
  let D := fun i => max |u a i| |u b i|
  let Q := fun k : ℕ => sInf {j : ℕ | 0 < j ∧ 2^k * D j < 1}
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  obtain ⟨B₁,h₁⟩ := h1
  obtain ⟨B₂,h₂⟩ := h2
  refine ⟨5000 + B₁ + B₂, ?_⟩
  intro n hn
  have hfirst (k q) (hq : 0 < q) (h : 2^k * D q < 1) : Q k ≤ q :=
    Nat.sInf_le (show q ∈ {r : ℕ | 0 < r ∧ 2^k * D r < 1} from ⟨hq,h⟩)
  exact sufficient D Q V (first_return a b) hfirst scaled_box n (by omega)
    (h₁ n (by omega)) (h₂ n (by omega))

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1
