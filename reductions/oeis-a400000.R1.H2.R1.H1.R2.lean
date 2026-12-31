import OMAReductions.R_oeis_a400000_R1_H2_R1

/-!
A400000: reduction of the eventual coefficient 4 to two bounded statistics.

Put B = sum of the terms below 4096 and H = sum of the remaining terms.
For F the source-ray count in H2, we prove 1472 H ≤ 32768 F + 136 N.
The geometric argument sees a point even when an intervening point lies on
the segment. It uses only the verified least-height characterization.
-/
namespace OMA.R_oeis_a400000_R1_H2_R1_H1_R2
open OMA.S_oeis_a400000 OMA.R_oeis_a400000_R1_H2_R1
open Finset
open scoped Classical

/-- Low part of the height histogram, with all terms ≥4096 erased. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsCityBuildingSeq a →
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ i ∈ (range N).filter (fun i => a i < 4096), a i) ≤ 3*N

/-- Sources below the cutoff. Count first passages of the 64 rays of slopes
    8/2^r in the bin [8/2^r,16/2^r), ending at height ≥4096. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsCityBuildingSeq a →
    ∀ᶠ N : ℕ in Filter.atTop,
      let crossing := fun (n i r : ℕ) =>
        8 * (n-i) ≤ 2^r * (a n - a i) ∧
        ∀ j, i < j → j < n → 2^r * (a j - a i) < 8 * (j-i)
      let row := fun (n : ℕ) =>
        (range n ×ˢ range (8*n+1)).filter fun z =>
          crossing n z.1 z.2 ∧ 2^z.2 * (a n - a z.1) < 16*(n-z.1)
      let allHits := ((range N).filter (fun n => 4096 ≤ a n)).biUnion row
      25 * (allHits.filter (fun p => p.2 < 64 ∧ a p.1 < 4096)).card ≤ N

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 7500 in
theorem main : H1 → H2 → OMA.R_oeis_a400000_R1_H2_R1.H1 := by
  classical
  let Sees (a : ℕ → ℕ) (n k i : ℕ) : Prop :=
    ∀ j : ℕ, i < j → j < n →
      (a j : ℤ) * ((n : ℤ) - i) ≤ (a i : ℤ) * ((n : ℤ) - j) + (k : ℤ) * ((j : ℤ) - i)

  let view (a : ℕ → ℕ) (n k : ℕ) : Finset ℕ :=
    (range n).filter (Sees a n k)

  have trial {a : ℕ → ℕ} {n k : ℕ} (ha : IsCityBuildingSeq a) (hn : k < a n) :
      k + 1 ≤ (view a n k).card := by
    have hh := (isLeast_vis_le_of_isCityBuildingSeq ha n).2
    apply Nat.lt_of_not_ge
    exact fun h => (not_le.mpr hn) (hh h)

  have secant {a : ℕ → ℕ} {n k i j : ℕ} (hv : Sees a n k i) (hij : i < j) (hjn : j < n) :
      a j * (n - i) ≤ a i * (n - j) + k * (j - i) := by
    have h := hv j hij hjn
    zify [hij.le, hjn.le, (hij.trans hjn).le]
    exact h
  
  have rising {a : ℕ → ℕ} {n k i j : ℕ} (hv : Sees a n k i) (hij : i < j) (hjn : j < n) (_hy : a i < a j) :
      (a j - a i) * (n - i) ≤ (k - a i) * (j - i) := by
    have h := secant hv hij hjn
    have hD : n - i = (n - j) + (j - i) := by omega
    rw [tsub_mul, tsub_mul]
    rw [hD, mul_add (a i)]
    rw [hD] at h
    omega

  have old {a : ℕ → ℕ} {n k i j : ℕ} (hv : Sees a n k i) (hij : i < j) (hjn : j < n) (_hy : k < a j) :
      (a j - k) * (n - i) ≤ (a i - k) * (n - j) := by
    have h := secant hv hij hjn
    have hD : n - i = (n - j) + (j - i) := by omega
    rw [tsub_mul, tsub_mul]
    rw [hD, mul_add k]
    rw [hD] at h
    omega

  have cone {a : ℕ → ℕ} {n k i j : ℕ} {K : ℕ} (hv : Sees a n k i) (hij : i < j) (hjn : j < n)
      (hk : 2*k ≤ K) (hK : 0 < K) (haj : K ≤ a j) (hd : n - j ≤ K*K) :
      n - i ≤ 2 * a i * K := by
    have f := old hv hij hjn (by omega)
    have ht : K * (n-i) ≤ 2 * (a i * (K*K)) := by
      calc
        _ ≤ 2 * (a j-k) * (n-i) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((a j-k) * (n-i)) := by ring
        _ ≤ 2 * (a i * (K*K)) := Nat.mul_le_mul_left 2
          (f.trans (Nat.mul_le_mul (Nat.sub_le _ _) hd))
    have hl : K * (n-i) ≤ K * (2 * a i * K) := by
      apply ht.trans
      exact le_of_eq (by ring)
    exact Nat.le_of_mul_le_mul_left hl hK

  have doubleSlope {a : ℕ → ℕ} {n k i j : ℕ} (hv : Sees a n k i) (hij : i < j) (hjn : j < n)
      (hy : a i < a j) (hk : 2 * k ≤ a n) :
      2 * ((a j - a i) * (n - i)) ≤ (a n - a i) * (j - i) := by
    have H := Nat.mul_le_mul_left 2 (rising hv hij hjn hy)
    rw [← mul_assoc 2 (k - a i)] at H
    exact H.trans (Nat.mul_le_mul_right _ (by omega))

  -- One-dimensional packing by separated consecutive positions.
  have pack (s : Finset ℕ) {l u b c : ℕ}
      (hb : ∀ i ∈ s, l ≤ i ∧ i ≤ u)
      (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → b ≤ c * (j - i)) :
      (s.card - 1) * b ≤ c * (u - l) := by
    induction s using Finset.strongInductionOn generalizing u with
    | _ s ih =>
      by_cases h : s.Nonempty
      · let m := s.max' h
        have hm : m ∈ s := s.max'_mem h
        have hm' : m ≤ u := (hb m hm).2
        by_cases h' : (s.erase m).Nonempty
        · let r := (s.erase m).max' h'
          have hr : r ∈ s.erase m := (s.erase m).max'_mem h'
          have hr' := mem_erase.mp hr
          have hrm : r < m := lt_of_le_of_ne (le_max' s r hr'.2) hr'.1
          have f := ih (s.erase m) (erase_ssubset hm)
            (u := r)
            (fun j hj => ⟨(hb j (mem_of_mem_erase hj)).1, le_max' _ j hj⟩)
            (fun i hi j hj hij => hsep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij)
          rw [card_erase_of_mem hm] at f
          have g := hsep r hr'.2 m hm hrm
          have L := (hb r hr'.2).1
          have ht : u - l ≥ (m - r) + (r - l) := by omega
          have hcard : (s.card - 1 - 1) + 1 = s.card - 1 := by
            have hh := card_pos.mpr h'
            rw [card_erase_of_mem hm] at hh
            omega
          have z := Nat.mul_le_mul_left c ht
          rw [mul_add] at z
          have z' := add_le_add g f
          rw [add_comm b, ← Nat.succ_mul, Nat.succ_eq_add_one, hcard] at z'
          exact z'.trans z
        · have he := not_nonempty_iff_eq_empty.mp h'
          have hc := card_erase_of_mem hm
          rw [he, card_empty] at hc
          rw [← hc, zero_mul]
          exact Nat.zero_le _
      · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
        simp

  have levelCount {a : ℕ → ℕ} {h : ℕ} (ha : IsCityBuildingSeq a) (s : Finset ℕ)
      (he : ∀ i ∈ s, a i = h)
      (hc : ∀ i ∈ s, ∀ n ∈ s, ∀ j, i < j → j < n → a j ≤ h) :
      s.card ≤ h + 1 := by
    by_cases hs : s.Nonempty
    · let n := s.max' hs
      have hn : n ∈ s := s.max'_mem hs
      have hhn : a n = h := he n hn
      by_cases h0 : n = 0
      · have H : s.card ≤ 1 := card_le_one.mpr (fun i hi j hj => by
          have h1 : i ≤ n := le_max' s i hi
          have h2 : j ≤ n := le_max' s j hj
          omega)
        exact H.trans (Nat.succ_pos _)
      have sub : s.erase n ⊆ view a n h := by
        intro i hi
        obtain ⟨hi', hi⟩ := mem_erase.mp hi
        have hin := lt_of_le_of_ne (le_max' s i hi) hi'
        refine mem_filter.mpr ⟨mem_range.mpr hin, fun j hij hjn => ?_⟩
        rw [he i hi]
        have hle : (a j : ℤ) ≤ (h : ℤ) := by exact_mod_cast hc i hi n hn j hij hjn
        nlinarith
      have hsub := card_le_card sub
      rw [card_erase_of_mem hn, ← hhn] at hsub
      have hvis : (view a n (a n)).card = a n := (ha n).1
      rw [hvis] at hsub
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs]

  have gapOverlap {a : ℕ → ℕ} {h : ℕ} (ha : IsCityBuildingSeq a) (s : Finset ℕ) (q : ℕ)
      (hh : ∀ i ∈ s, a i = h ∧ i ≤ q ∧ ∀ j, i < j → j ≤ q → a j ≤ h) :
      s.card ≤ h + 1 :=
    levelCount ha s (fun i hi => (hh i hi).1)
      (fun i hi n hn j hij hjn => (hh i hi).2.2 j hij (hjn.le.trans (hh n hn).2.1))

  let FirstRay (a : ℕ → ℕ) (n i r : ℕ) : Prop :=
    8 * (n-i) ≤ 2^r * (a n - a i) ∧
      ∀ j, i < j → j < n → 2^r * (a j - a i) < 8 * (j-i)

  have dyadicCross {x y : ℕ} (hp : 0 < x) (he : x ≤ y) :
      ∃ r : ℕ, r < y ∧ 2^r * x ≤ y ∧ y < 2 * 2^r * x := by
    have h : ∃ r : ℕ, y < 2^(r+1) * x := by
      refine ⟨y, ?_⟩
      have h2 : y < 2^y := Nat.lt_two_pow_self
      exact (h2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ y))).trans_le
        (Nat.le_mul_of_pos_right _ hp)
    let r := Nat.find h
    have H : y < 2^(r+1) * x := Nat.find_spec h
    have hr : 2^r * x ≤ y := by
      cases hr' : r with
      | zero => simpa using he
      | succ m =>
        exact le_of_not_gt (Nat.find_min h (show m < r by omega))
    exact ⟨r, (Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_right _ hp).trans hr)), hr,
      by rw [pow_succ, mul_comm _ 2] at H; exact H⟩

  -- From trial k ≤ h/2, a rising actual secant to height h has at least
  -- twice the slope of any intervening positive secant. This chooses one bin.
  have firstRay_of_view {a : ℕ → ℕ} {n k i : ℕ} (hv : Sees a n k i) (hi : i < n)
      (hy : a i < a n) (hk : 2*k ≤ a n) (hd : a n ≤ 8*(n-i)) :
      ∃ r < 8 * n + 1, FirstRay a n i r ∧ 2^r * (a n - a i) < 16*(n-i) := by
    obtain ⟨r, hr, h1, h2⟩ := dyadicCross (x := a n-a i) (y := 8*(n-i))
      (by omega) (by omega)
    by_cases hhit : 2^r * (a n-a i) = 8*(n-i)
    · refine ⟨r, by omega, ⟨hhit.ge, ?_⟩, by omega⟩
      intro j hij hjn
      by_cases hj : a i < a j
      · have h3 := doubleSlope hv hij hjn hj hk
        have hx := Nat.mul_le_mul_right (j-i) h1
        have ht := Nat.mul_le_mul_left (2^r) h3
        have hpos : 0 < 2^r * ((a j-a i) * (n-i)) := by
          have : 0 < a j-a i := by omega
          have : 0 < n-i := by omega
          positivity
        by_contra! he
        have hf := Nat.mul_le_mul_right (n-i) he
        nlinarith only [hx, ht, hf, hpos]
      · rw [show a j - a i = 0 by omega, mul_zero]
        omega
  
    · refine ⟨r + 1, by omega, ⟨?_, ?_⟩, ?_⟩
      · rw [pow_succ, mul_comm _ 2]
        exact h2.le
      intro j hij hjn
      by_cases hj : a i < a j
      · have h3 := doubleSlope hv hij hjn hj hk
        have hx := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h1 hhit) (show 0 < j-i by omega)
        have ht := Nat.mul_le_mul_left (2^r) h3
        rw [pow_succ]
        by_contra! he
        have hf := Nat.mul_le_mul_right (n-i) he
        nlinarith only [hx, ht, hf]
      · rw [show a j - a i = 0 by omega, mul_zero]
        omega
      · rw [pow_succ, mul_comm _ 2, mul_assoc]
        omega

  let hits (a : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
    (range n ×ˢ range (8*n+1)).filter fun z =>
      FirstRay a n z.1 z.2 ∧ 2^z.2 * (a n - a z.1) < 16*(n-z.1)

  have hitsDisjoint (a : ℕ → ℕ) (j n : ℕ) (hj : j < n) :
      Disjoint (hits a j) (hits a n) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hij := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1
    have H := (mem_filter.mp hp).2.1.1
    exact not_lt_of_ge H ((mem_filter.mp hq).2.1.2 j hij hj)

  let hot (a : ℕ → ℕ) (T N : ℕ) : Finset ℕ :=
    (range N).filter fun n => T ≤ a n

  let ledger (a : ℕ → ℕ) (T N : ℕ) : Finset (ℕ × ℕ) :=
    (hot a T N).biUnion (hits a)

  have ledgerCard (a : ℕ → ℕ) (T N : ℕ) :
      (ledger a T N).card = ∑ n ∈ hot a T N, (hits a n).card := by
    apply card_biUnion
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hitsDisjoint a i j h
    · exact (hitsDisjoint a j i h).symm

  let base (a : ℕ → ℕ) (T N : ℕ) : ℕ :=
    ∑ n ∈ (range N).filter (fun i => a i < T), a n

  have rayGapCost {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (s : Finset ℕ) (N L B : ℕ)
      (hs : ∀ i ∈ s, i+L ≤ N ∧ a i < B ∧ ∀ j, i < j → j < i+L → a j ≤ a i) :
      s.card * L ≤ N * (B*B) := by
    let atq (q : ℕ) := s.filter (fun i => i ≤ q ∧ q < i+L)
    have hq (q : ℕ) : (atq q).card ≤ B*B := by
      have sub : atq q ⊆ (range B).biUnion (fun h => (atq q).filter (fun i => a i = h)) := by
        intro i hi
        exact mem_biUnion.mpr ⟨a i, mem_range.mpr (hs i (mem_filter.mp hi).1).2.1,
          mem_filter.mpr ⟨hi,rfl⟩⟩
      apply (card_le_card sub).trans
      apply card_biUnion_le.trans
      have et : B*B = ∑ _h ∈ range B, B := by simp
      conv_rhs => rw [et]
      apply sum_le_sum
      intro h hh
      apply le_trans _ (show h+1 ≤ B from mem_range.mp hh)
      apply gapOverlap ha _ q
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      obtain ⟨hi, hlow, hhigh⟩ := mem_filter.mp hi
      exact ⟨he, hlow, fun j hj hjq => (hs i hi).2.2 j hj (by omega) |>.trans he.le⟩
    calc
      s.card * L = ∑ i ∈ s, ((range N).filter (fun q => i ≤ q ∧ q < i+L)).card := by
        rw [← Nat.nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro i hi
        have e : (range N).filter (fun q => i ≤ q ∧ q < i+L) = Ico i (i+L) := by
          ext q
          simp only [mem_filter, mem_range, mem_Ico]
          have := (hs i hi).1
          omega
        rw [e, Nat.card_Ico, Nat.add_sub_cancel_left]
      _ = ∑ q ∈ range N, (atq q).card := by
        simp only [atq, Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _q ∈ range N, B*B := sum_le_sum (fun q _ => hq q)
      _ = _ := by simp

  have raySeries (f : ℕ → ℕ) (N M : ℕ) (hf : ∀ t, f t * 4^t ≤ N * 3^t) :
      ∑ t ∈ range M, f t ≤ 4*N := by
    have aux : (∑ t ∈ range M, f t)*4^M + 4*(N*3^M) ≤ 4*N*4^M := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, pow_succ, pow_succ, ← mul_assoc, add_mul, ← mul_assoc N,
          ← mul_assoc (4*N)]
        have := hf M
        omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (4:ℕ)^M by positivity)
    exact (Nat.le_add_right _ _).trans aux

  -- For a fixed old source, each dyadic distance shell costs at most
  -- three times that source height divided by the target band floor K.
  have packOld {K i : ℕ} {x : ℕ} (s : Finset ℕ) (l : ℕ) (hk : 0 < K) (hx : K ≤ x)
      (hs : ∀ n ∈ s, i < n ∧ (n-i)*K ≤ 2^l*x)
      (hp : ∀ j ∈ s, ∀ n ∈ s, j < n → (n-i)*K ≤ 2*x*(n-j)) :
      s.card*K ≤ (1+3*l)*x := by
    induction l generalizing s with
    | zero =>
      simp only [pow_zero, one_mul] at hs
      by_cases he : s.Nonempty
      · let n := s.max' he
        have sub : s ⊆ Ioc i n := fun j hj =>
          mem_Ioc.mpr ⟨(hs j hj).1, le_max' s j hj⟩
        have H := Nat.mul_le_mul_right K (card_le_card sub)
        rw [Nat.card_Ioc] at H
        simpa using H.trans (hs n (s.max'_mem he)).2
      · simp [not_nonempty_iff_eq_empty.mp he]
    | succ l ih =>
      let t := s.filter fun n => (n-i)*K ≤ 2^l*x
      let u := s.filter fun n => ¬(n-i)*K ≤ 2^l*x
      have hc : t.card + u.card = s.card :=
        card_filter_add_card_filter_not _
      have ht := ih t
        (fun n hn => ⟨(hs n (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
        (fun j hj n hn => hp j (mem_filter.mp hj).1 n (mem_filter.mp hn).1)
      have hu : u.card*K ≤ 3*x := by
        by_cases he : u.Nonempty
        · let r := u.min' he
          have hr : r ∈ u := u.min'_mem he
          have hr' := mem_filter.mp hr
          have hir := (hs r hr'.1).1
          have hd : 0 < r-i := by omega
          have H := pack u (l := r) (u := i+2*(r-i)) (b := (r-i)*K) (c := 2*x)
            (by
              intro j hj
              have hjs := (mem_filter.mp hj).1
              have h1 := (hs j hjs).2
              have h2 : 2^l*x < (r-i)*K := not_le.mp hr'.2
              rw [pow_succ, mul_comm _ 2, mul_assoc] at h1
              have h3 : j-i ≤ 2*(r-i) := Nat.le_of_mul_le_mul_right
                (by rw [mul_assoc]; omega) hk
              exact ⟨min'_le u j hj, by omega⟩)
            (by
              intro j hj n hn hjn
              exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (min'_le u n hn) _)).trans
                (hp j (mem_filter.mp hj).1 n (mem_filter.mp hn).1 hjn))
          rw [show i+2*(r-i)-r = r-i by omega, mul_comm (r-i) K, ← mul_assoc] at H
          have H2 := Nat.le_of_mul_le_mul_right H hd
          have H3 : u.card - 1 + 1 = u.card := by have := card_pos.mpr he; omega
          rw [← H3, add_mul, one_mul]
          omega
        · simp [not_nonempty_iff_eq_empty.mp he]
      rw [← hc, add_mul]
      have he : (1+3*(l+1))*x = (1+3*l)*x + 3*x := by ring
      exact (add_le_add ht hu).trans_eq he.symm

  let past (a : ℕ → ℕ) (K n : ℕ) : Finset ℕ :=
    (range n).filter fun i => K ≤ a i ∧ n-i ≤ 2*a i*K ∧ Sees a n (K/2) i

  let band (a : ℕ → ℕ) (K N : ℕ) : Finset ℕ :=
    (range N).filter fun n => K ≤ a n ∧ a n < 2*K

  have pastBound {K : ℕ} (a : ℕ → ℕ) (N m : ℕ) (hk : 0 < K) (he : K = 2^m) :
      (∑ n ∈ band a K N, (past a K n).card)*K ≤
        (4+6*m) * ∑ i ∈ hot a K N, a i := by
    have hp : ∀ n ∈ band a K N, past a K n ⊆ hot a K N := by
      intro n hn i hi
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hi).1).trans
        (mem_range.mp (mem_filter.mp hn).1)), (mem_filter.mp hi).2.1⟩
    have H (i : ℕ) :
        ((band a K N).filter fun n => i ∈ past a K n).card*K ≤ (4+6*m)*a i := by
      let s := (band a K N).filter fun n => i ∈ past a K n
      by_cases hh : K ≤ a i
      · have HH := packOld (i := i) s (m+m+1) hk hh (by
          intro n hn
          obtain ⟨hi, _, hd, _⟩ := mem_filter.mp (mem_filter.mp hn).2
          refine ⟨mem_range.mp hi, (Nat.mul_le_mul_right K hd).trans_eq ?_⟩
          rw [pow_succ, pow_add, ← he]
          ring)
          (by
            intro j hj n hn hjn
            have hi := mem_filter.mp (mem_filter.mp hj).2
            have hv := (mem_filter.mp (mem_filter.mp hn).2).2.2.2
            have haj := (mem_filter.mp (mem_filter.mp hj).1).2.1
            have hf := old hv (mem_range.mp hi.1) hjn (by omega)
            have h0 := Nat.mul_le_mul_right (n-i) (show K ≤ 2*(a j-K/2) by omega)
            calc
              _ = K*(n-i) := mul_comm _ _
              _ ≤ 2*(a j-K/2)*(n-i) := h0
              _ = 2*((a j-K/2)*(n-i)) := by ring
              _ ≤ 2*(a i*(n-j)) := Nat.mul_le_mul_left 2
                (hf.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
              _ = _ := by ring)
        rw [show 1+3*(m+m+1)=4+6*m by omega] at HH
        exact HH
      · have H0 : s = ∅ := eq_empty_of_forall_notMem (fun n hn =>
          hh (mem_filter.mp (mem_filter.mp hn).2).2.1)
        change s.card*K ≤ _
        simp [H0]
    have hc : (∑ n ∈ band a K N, (past a K n).card) =
        ∑ i ∈ hot a K N, ((band a K N).filter fun n => i ∈ past a K n).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [← card_filter]
      have hh : (hot a K N).filter (fun i => i ∈ past a K n) = past a K n := by
        ext i
        exact mem_filter.trans (and_iff_right_of_imp (fun hi => hp n hn hi))
      rw [hh]
    rw [hc, sum_mul, mul_sum]
    exact sum_le_sum (fun i _ => H i)

  let isolated (a : ℕ → ℕ) (K n : ℕ) : Prop :=
    K*K ≤ n ∧ ∀ j, j < n → K ≤ a j → K*K < n-j

  let bad (a : ℕ → ℕ) (K N : ℕ) : Finset ℕ :=
    (band a K N).filter (isolated a K)

  have badBound {K : ℕ} (a : ℕ → ℕ) (N : ℕ) (_hk : 0 < K) :
      (bad a K N).card * (K*K) ≤ N := by
    let s := bad a K N
    by_cases hs : s.Nonempty
    · have h1 := pack s (l := K*K) (u := N) (b := K*K) (c := 1) (by
        intro i hi
        have H := mem_filter.mp hi
        exact ⟨H.2.1, (mem_range.mp (mem_filter.mp H.1).1).le⟩)
        (by
          intro i hi j hj hij
          rw [one_mul]
          exact ((mem_filter.mp hj).2.2 i hij (mem_filter.mp (mem_filter.mp hi).1).2.1).le)
      rw [one_mul] at h1
      have H := (mem_filter.mp (s.min'_mem hs)).2.1
      have hle := mem_range.mp (mem_filter.mp (mem_filter.mp (s.min'_mem hs)).1).1
      have hK : K*K ≤ N := H.trans hle.le
      have hcard : s.card - 1 + 1 = s.card := by have := card_pos.mpr hs; omega
      change s.card * _ ≤ _
      rw [← hcard, add_mul, one_mul]
      omega
    · change s.card * _ ≤ _
      simp [not_nonempty_iff_eq_empty.mp hs]

  -- A row of height in [K,2K) sees at least floor(K/2)+1 sources
  -- at the trial floor. Split them between rays, older tall points, and
  -- isolated or very close exceptions.
  have chargeBandRow {a : ℕ → ℕ} {K N n : ℕ} (ha : IsCityBuildingSeq a) (hk : 0 < K)
      (hn : n ∈ band a K N) :
      a n ≤ 8*((hits a n).card + (past a K n).card) +
         (if n ∈ bad a K N then 2*K else 0) := by
    obtain ⟨hnN, hl, hu⟩ := mem_filter.mp hn
    split_ifs with hfar
    · omega
    let near := Ico (n-K/4) n
    have hnear : near.card ≤ K/4 := by dsimp [near]; rw [Nat.card_Ico]; omega
    have ht := trial ha (n := n) (k := K/2) (by omega)
    have hsub : view a n (K/2) ⊆ near ∪ (hits a n).image Prod.fst ∪ past a K n := by
      intro i hi
      obtain ⟨hir, hv⟩ := mem_filter.mp hi
      have hin := mem_range.mp hir
      by_cases hx : K ≤ a i
      · apply mem_union_right
        refine mem_filter.mpr ⟨hir, hx, ?_, hv⟩
        by_contra! hD
        apply hfar
        refine mem_filter.mpr ⟨hn, ?_, ?_⟩
        · have hm := Nat.mul_le_mul_right K (show K ≤ 2*a i by omega)
          omega
        · intro j hj hy
          by_contra! hd
          have hm := Nat.mul_le_mul_right K (show K ≤ 2*a i by omega)
          exact not_le_of_gt hD (cone hv (by omega) hj (by omega) hk hy hd)
      · apply mem_union_left
        by_cases hd : a n ≤ 8*(n-i)
        · apply mem_union_right
          obtain ⟨r, hr, h1, h2⟩ := firstRay_of_view hv hin (by omega) (by omega) hd
          refine mem_image.mpr ⟨(i,r), ?_, rfl⟩
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hir, mem_range.mpr hr⟩, h1, h2⟩
        · exact mem_union_left _ (mem_Ico.mpr ⟨by omega, hin⟩)
    have hcard := (ht.trans (card_le_card hsub)).trans (card_union_le _ _)
    have hne := card_union_le near ((hits a n).image Prod.fst)
    have him : ((hits a n).image Prod.fst).card ≤ (hits a n).card := card_image_le
    omega

  have bandTotal {a : ℕ → ℕ} {K : ℕ} (ha : IsCityBuildingSeq a) (N m : ℕ) (hk : 0 < K) (he : K = 2^m) :
      (∑ n ∈ band a K N, a n)*K ≤
        8 * (∑ n ∈ band a K N, (hits a n).card)*K +
        (32+48*m)*(∑ j ∈ hot a K N, a j) + 2*N := by
    have h0 := sum_le_sum (s := band a K N) (fun n hn => chargeBandRow ha hk hn)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib] at h0
    have hf : ∑ n ∈ band a K N, (if n ∈ bad a K N then 2*K else 0) =
        (bad a K N).card*(2*K) := by
      rw [← sum_filter]
      have H : (band a K N).filter (fun n => n ∈ bad a K N) = bad a K N := by
        ext i
        simp [bad]
      rw [H, sum_const, smul_eq_mul]
    rw [hf] at h0
    have hb := pastBound a N m hk he
    have hn := badBound a N hk
    apply (Nat.mul_le_mul_right K h0).trans
    nlinarith only [hb, hn]

  have dyadicSum (a : ℕ → ℕ) (K N : ℕ) (f : ℕ → ℕ) :
      ∑ n ∈ hot a K N, f n = (∑ n ∈ band a K N, f n) + ∑ n ∈ hot a (2*K) N, f n := by
    have he : hot a K N = band a K N ∪ hot a (2*K) N := by
      ext i
      simp only [hot, band, mem_filter, mem_range, mem_union]
      omega
    have hd : Disjoint (band a K N) (hot a (2*K) N) := by
      apply disjoint_left.mpr
      intro i hi hj
      exact not_le_of_gt (mem_filter.mp hi).2.2 (mem_filter.mp hj).2
    rw [he, sum_union hd]

  -- Backward dyadic summation charges old observations only to tall sources.
  have tailBudget {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (N m : ℕ) :
      (∑ n ∈ hot a (2^m) N, a n)*2^m ≤
        8 * (∑ n ∈ hot a (2^m) N, (hits a n).card)*2^m +
        (160 + 96*m)*(∑ i ∈ hot a (2^m) N, a i) + 4*N := by
    suffices hs : ∀ l m : ℕ, N ≤ m+l →
        (∑ n ∈ hot a (2^m) N, a n)*2^m ≤
          8 * (∑ n ∈ hot a (2^m) N, (hits a n).card)*2^m +
          (160 + 96*m)*(∑ i ∈ hot a (2^m) N, a i) + 4*N from hs N m (by omega)
    intro l
    induction l with
    | zero =>
      intro m h
      have HH : hot a (2^m) N = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hir, hia⟩ := mem_filter.mp hi
        have hin := mem_range.mp hir
        have hy := cityBuildingSeq_le ha i
        have ht : m < 2^m := Nat.lt_two_pow_self
        omega
      simp [HH]
    | succ l ih =>
      intro m hm
      have ht := ih (m+1) (by omega)
      rw [pow_succ, mul_comm (2^m) 2] at ht
      have hb := bandTotal (K := 2^m) ha N m (by positivity) rfl
      rw [dyadicSum a (2^m) N a, dyadicSum a (2^m) N (fun n => (hits a n).card)]
      have hs : (∑ i ∈ hot a (2 * 2^m) N, a i) ≤ ∑ i ∈ hot a (2^m) N, a i :=
        sum_le_sum_of_subset (fun i hi => mem_filter.mpr
          ⟨(mem_filter.mp hi).1, le_trans (by omega) (mem_filter.mp hi).2⟩)
      have ht' := ht.trans (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left (160+96*(m+1)) hs) _) _)
      rw [dyadicSum a (2^m) N a] at hb ht'
      nlinarith only [ht', hb]

  -- A hit in bin 64+t needs a gap of length 2^(60+t) to a taller term.
  -- Pack low heights in those gaps and charge the rest to their own heights.
  have shallowFactors (t : ℕ) :
      1000*((100*(65+t))*(100*(65+t)))*4^t ≤ 2^(60+t)*3^t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ, show 60+t.succ = (60+t)+1 by omega, pow_succ (2:ℕ), pow_succ (3:ℕ)]
      have h : (100*(65+t.succ))*(100*(65+t.succ))*4 ≤
          (100*(65+t))*(100*(65+t))*6 := by nlinarith
      calc
        _ = 1000*((100*(65+t.succ))*(100*(65+t.succ))*4)*4^t := by simp only [Nat.succ_eq_add_one]; ring
        _ ≤ 1000*((100*(65+t))*(100*(65+t))*6)*4^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        _ = (1000*((100*(65+t))*(100*(65+t)))*4^t)*6 := by ring
        _ ≤ (2^(60+t)*3^t)*6 := Nat.mul_le_mul_right _ ih
        _ = _ := by ring

  have shallowCheap {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (N T t : ℕ) :
      1000*((range N).filter fun i => (i,64+t) ∈ ledger a T N ∧
        a i < 100*(65+t)).card * 4^t ≤ N*3^t := by
    let s := (range N).filter fun i => (i,64+t) ∈ ledger a T N ∧ a i < 100*(65+t)
    let L := (2:ℕ)^(60+t)
    have hpack : s.card * L ≤ N * ((100*(65+t))*(100*(65+t))) := by
      apply rayGapCost ha
      intro i hi
      obtain ⟨_, hp, hlt⟩ := mem_filter.mp hi
      obtain ⟨n,hn,hh⟩ := mem_biUnion.mp hp
      have hnN := mem_range.mp (mem_filter.mp hn).1
      obtain ⟨hi', hv, hbin⟩ := mem_filter.mp hh
      have hin := mem_range.mp (mem_product.mp hi').1
      change FirstRay a n i (64+t) at hv
      change 2^(64+t)*(a n - a i) < 16*(n-i) at hbin
      have hpw : (2:ℕ)^(64+t) = 16*L := by
        rw [show 64+t = 4+(60+t) by omega, pow_add]
        rfl
      have hpos : 0 < a n - a i := by
        by_contra! hh'
        have h := hv.1
        rw [show a n - a i = 0 by omega,mul_zero] at h
        omega
      have hdist := (Nat.le_mul_of_pos_right (2^(64+t)) hpos).trans_lt hbin
      rw [hpw] at hdist
      refine ⟨by omega, hlt, ?_⟩
      intro j hij hj
      have h := hv.2 j hij (by omega)
      by_contra! hbad
      have haux := (Nat.le_mul_of_pos_right (2^(64+t))
        (show 0 < a j - a i by omega)).trans_lt h
      rw [hpw] at haux
      omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L by unfold L; positivity)
    change 1000 * s.card * 4^t * L ≤ N*3^t*L
    calc
      _ = 1000*(s.card * L) * 4^t := by ring
      _ ≤ 1000*(N * ((100*(65+t))*(100*(65+t))))*4^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hpack)
      _ = N * (1000*((100*(65+t))*(100*(65+t)))*4^t) := by ring
      _ ≤ N * (L * 3^t) := Nat.mul_le_mul_left N (shallowFactors t)
      _ = _ := by ring

  let front (a : ℕ → ℕ) (N : ℕ) :=
     (ledger a 4096 N).filter (fun p => p.2 < 64 ∧ a p.1 < 4096)

  -- Keep precisely the low-to-tall events in the first 64 bins.
  have limitedLedger {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (N : ℕ) :
      1000 * (ledger a 4096 N).card ≤
        1000 * (front a N).card + 4*N + 40 * (∑ i ∈ hot a 4096 N, a i) := by
    let T := 4096
    let f (t : ℕ) := (range N).filter fun i => (i,64+t) ∈ ledger a T N ∧ a i < 100*(65+t)
    let big := (hot a 4096 N).biUnion (fun i => (range (64 + a i/100)).image (fun r => (i,r)))
    let small := (range (8*N+1)).biUnion (fun t => (f t).image (fun i => (i,64+t)))
    have hbig : 100 * big.card ≤ 4 * ∑ i ∈ hot a 4096 N, a i := by
      have h : big.card ≤ ∑ i ∈ hot a 4096 N, (64 + a i/100) := by
        apply card_biUnion_le.trans
        exact sum_le_sum (fun i _ => card_image_le.trans (le_of_eq (card_range _)))
      apply (Nat.mul_le_mul_left 100 h).trans
      rw [mul_sum, mul_sum]
      exact sum_le_sum (fun i hi => by have := (mem_filter.mp hi).2; omega)
    have hsmall : 1000*small.card ≤ 4*N := by
      have hcard : small.card ≤ ∑ t ∈ range (8*N+1), (f t).card :=
        card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
      apply (Nat.mul_le_mul_left 1000 hcard).trans
      rw [mul_sum]
      exact raySeries (fun t => 1000*(f t).card) N (8*N+1) (shallowCheap ha N T)
    have hsub : ledger a T N ⊆ (front a N ∪ big) ∪ small := by
      rintro ⟨i,r⟩ hp
      obtain ⟨n,hn,hh⟩ := mem_biUnion.mp hp
      have hnN := mem_range.mp (mem_filter.mp hn).1
      have hi := mem_range.mp (mem_product.mp (mem_filter.mp hh).1).1
      have hr := mem_range.mp (mem_product.mp (mem_filter.mp hh).1).2
      change i < n at hi
      change r < 8*n+1 at hr
      have hiN := mem_range.mpr (hi.trans hnN)
      by_cases hg : r < 64 + a i/100 ∧ 4096 ≤ a i
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨i, mem_filter.mpr ⟨hiN, hg.2⟩, mem_image.mpr ⟨r,mem_range.mpr hg.1,rfl⟩⟩))
      by_cases h : r < 64
      · by_cases hh : a i < 4096
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h,hh⟩))
        · -- A source already above the threshold pays its own first shallow charges.
          by_cases hre : r < 64 + a i/100
          · omega
          · omega
      have hr' : 64+(r-64) = r := by omega
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨r-64, mem_range.mpr (by omega), mem_image.mpr ⟨i, ?_, by simp [hr']⟩⟩
      unfold f
      rw [hr']
      exact mem_filter.mpr ⟨hiN,hp,by omega⟩
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h' := card_union_le (front a N) big
    unfold T at h
    omega

  have absorbed {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (N : ℕ) :
      1472 * (∑ n ∈ hot a 4096 N, a n) ≤ 32768 * (front a N).card + 136 * N := by
    have H := tailBudget ha N 12
    have G := limitedLedger ha N
    rw [ledgerCard] at G
    norm_num at H
    nlinarith only [H,G,Nat.zero_le N]

  have four_of_light_and_finite {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (N : ℕ)
      (low : base a 4096 N ≤ 3*N)
      (ray : 25*(front a N).card ≤ N) :
      (∑ i ∈ range N, a i) ≤ 4*N := by
    have H := absorbed ha N
    have H2 : ∑ n ∈ hot a 4096 N, a n ≤ N := by omega
    have hs : (∑ i ∈ range N, a i) =
        base a 4096 N + ∑ i ∈ hot a 4096 N, a i := by
      unfold hot base
      simpa only [not_lt] using
        (sum_filter_add_sum_filter_not (range N) (fun n => a n < 4096) a).symm
    omega
  intro hLow hRays a ha
  filter_upwards [hLow a ha, hRays a ha] with N hb hp
  exact four_of_light_and_finite ha N hb hp

end OMA.R_oeis_a400000_R1_H2_R1_H1_R2

