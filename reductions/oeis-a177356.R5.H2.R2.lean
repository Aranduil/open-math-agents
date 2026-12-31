import OMAReductions.R_oeis_a177356_R5

/-! Matching two consecutive blocks of binary quotient digits across a dyadic modulus. -/
-- Credit: @kumagi
namespace OMA.R_oeis_a177356_R5_H2_R2

open OMA.S_oeis_a177356 OMA.R_oeis_a177356_R5 Finset

/-- A repeated visit to a fixed height above the boundary cannot
continue unboundedly often without a strict drop below that height. -/
def H1 : Prop := ∀ n r : ℕ, 3 ≤ r → r < n →
    (∀ K : ℕ, ∃ t ≥ K, rumorSeq 2 n r t = r) →
    ∃ t, rumorSeq 2 n r t < r

/-- Bounded returns for single launches after matching the backward and
forward blocks. The bound can depend on all of the digits. -/
def H2 : Prop := ∀ L : ℕ, ∃ h ≥ L, h % 2 = 1 ∧
    ∀ a b : ℕ → ℕ, (∀ i < h, a i ≤ 1) → (∀ i < h, b i ≤ 1) →
    let W := ∑ i ∈ range h, 2^(h-1-i) * a i
    let P := ∑ i ∈ range h, 2^i * ((i+1) * b i)
    let S := ∑ i ∈ range h, 2^(h-1-i) * (i * a i)
    2 ≤ W → 2 * W < 2^h → W + 1 = P % 2^h →
    ∃ B : ℕ, ∀ K : ℕ, ∃ t ≥ K, rumorSeq 2 (2^h-1+h) (2^h-S) t ≤ B

theorem step (x m : ℕ) (hx : x < m) :
    2*x/(m+1) ≤ 1 ∧ 2*x = 2*x % (m+1) + (m+1)*(2*x/(m+1)) := by
  exact ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)),
    (Nat.mod_add_div _ _).symm⟩

theorem push (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (k+1), 2^(k+1-1-i) * f i) =
      2 * (∑ i ∈ range k, 2^(k-1-i) * f i) + f k := by
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show k-i = k-1-i+1 by omega, pow_succ]
  ring

theorem forward (M : ℕ) (x a : ℕ → ℕ) (h : ℕ)
    (he : ∀ i < h, 2 * x i = x (i+1) + (M+i) * a i)
    (ha : ∀ i < h, a i ≤ 1) :
    let W := ∑ i ∈ range h, 2^(h-1-i) * a i
    let S := ∑ i ∈ range h, 2^(h-1-i) * (i * a i)
    2^h * x 0 = x h + M*W + S ∧ S+h+1 ≤ 2^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨hx,hs⟩ := ih (fun i hi => he i (by omega)) (fun i hi => ha i (by omega))
    dsimp only
    rw [push a, push (fun i => i * a i), pow_succ]
    have hm := he h (by omega)
    have hl : h * a h ≤ h := by simpa using Nat.mul_le_mul_left h (ha h (by omega))
    constructor
    · linear_combination 2 * hx + hm
    · omega

theorem backward (M : ℕ) (y b : ℕ → ℕ) (h : ℕ)
    (he : ∀ i < h, 2 * y (i+1) + (i+1)*b i = y i + M*b i) :
    2^h * y h + (∑ i ∈ range h, 2^i * ((i+1)*b i)) =
      y 0 + M*(∑ i ∈ range h, 2^i * b i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ]
    specialize ih (fun i hi => he i (by omega))
    linear_combination ih + 2^h * he h (by omega)

theorem carry {M x y S W : ℕ}
    (he : M*x = y + M*W + S) (hy : 0 < y) (hu : y+S < 2*M) :
    W+1 = x ∧ y = M-S := by
  have hl : W < x := Nat.lt_of_mul_lt_mul_left (by omega : M*W < M*x)
  have hh : x < W+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    nlinarith
  have hw : W+1 = x := by omega
  rw [← hw,mul_add,mul_one] at he
  exact ⟨hw,by omega⟩

/-- At the least level visited infinitely often from below, a sufficiently
late visit is a return to that exact value and never sees anything lower. -/
theorem recurrence (h1 : H1) {m r : ℕ}
    (hs : ∀ i, 3 ≤ rumorSeq 2 m r i ∧ rumorSeq 2 m r i < m+i)
    (hb : ∃ B : ℕ, ∀ K : ℕ, ∃ t ≥ K, rumorSeq 2 m r t ≤ B) : False := by
  classical
  let B := Nat.find hb
  have hfreq : ∀ K, ∃ t ≥ K, rumorSeq 2 m r t ≤ B := Nat.find_spec hb
  obtain ⟨i,_,hi⟩ := hfreq 0
  have h3 := (hs i).1
  have hB : 3 ≤ B := by omega
  have hlow : ∃ K, ∀ t ≥ K, B ≤ rumorSeq 2 m r t := by
    by_contra! h
    apply Nat.find_min hb (show B-1 < B by omega)
    intro K
    obtain ⟨t,ht,hl⟩ := h K
    exact ⟨t,ht,by omega⟩
  obtain ⟨K,hK⟩ := hlow
  obtain ⟨j,hj,hj'⟩ := hfreq K
  have heq := le_antisymm hj' (hK j hj)
  have shift : ∀ u, rumorSeq 2 (m+j) B u = rumorSeq 2 m r (j+u) := by
    intro u
    rw [rumorSeq_shift,heq]
  have hlt : B < m+j := heq ▸ (hs j).2
  have hrep : ∀ L, ∃ u ≥ L, rumorSeq 2 (m+j) B u = B := by
    intro L
    obtain ⟨t,ht,hb'⟩ := hfreq (j+L)
    exact ⟨t-j,by omega,by
      rw [shift,Nat.add_sub_of_le (by omega : j ≤ t)]
      exact le_antisymm hb' (hK t (by omega))⟩
  obtain ⟨u,hu⟩ := h1 _ _ hB hlt hrep
  rw [shift] at hu
  exact hu.not_ge (hK _ (by omega))

theorem cut (h1 : H1) {n h z : ℕ} (hn : n+h+1 = 2^h)
    (hs : ∀ i, 3 ≤ rumorSeq 2 n z i ∧ rumorSeq 2 n z i < n+i)
    (hl : 2 * rumorSeq 2 n z h ≤ 2^h+1)
    (h2 : ∀ a b : ℕ → ℕ, (∀ i < h, a i ≤ 1) → (∀ i < h, b i ≤ 1) →
      let W := ∑ i ∈ range h, 2^(h-1-i) * a i
      let P := ∑ i ∈ range h, 2^i * ((i+1) * b i)
      let S := ∑ i ∈ range h, 2^(h-1-i) * (i * a i)
      2 ≤ W → 2 * W < 2^h → W + 1 = P % 2^h →
      ∃ B : ℕ, ∀ K : ℕ, ∃ t ≥ K, rumorSeq 2 (2^h-1+h) (2^h-S) t ≤ B) : False := by
  let u := rumorSeq 2 n z
  let q := fun i => 2 * u i / (n+i+1)
  have hd : ∀ i, q i ≤ 1 ∧ 2 * u i = u (i+1) + (n+i+1)*q i := by
    intro i
    have hi := step (u i) (n+i) (hs i).2
    have he : u (i+1) = 2 * u i % (n+i+1) := by
      unfold u
      rw [rumorSeq_succ,show i+1+n = n+i+1 by omega]
    rw [he]
    exact hi
  let a := fun i => q (h+i)
  let b := fun i => q (h-(i+1))
  let x := fun i => u (h+i)
  let y := fun i => u (h-i)
  have ha : ∀ i < h, a i ≤ 1 := fun i _ => (hd _).1
  have hb : ∀ i < h, b i ≤ 1 := fun i _ => (hd _).1
  have he : ∀ i < h, 2 * x i = x (i+1) + (2^h+i) * a i := by
    intro i _
    unfold x a
    rw [(hd (h+i)).2,show n+(h+i)+1 = 2^h+i by omega,add_assoc h i 1]
  have hr : ∀ i < h, 2 * y (i+1) + (i+1)*b i = y i + 2^h*b i := by
    intro i hi
    unfold y b
    rw [(hd (h-(i+1))).2,show h-(i+1)+1 = h-i by omega,add_assoc,← add_mul,
      show n+(h-(i+1))+1+(i+1) = 2^h by omega]
  let W := ∑ i ∈ range h, 2^(h-1-i) * a i
  let S := ∑ i ∈ range h, 2^(h-1-i) * (i * a i)
  let P := ∑ i ∈ range h, 2^i * ((i+1) * b i)
  obtain ⟨hf,hu⟩ := forward (2^h) x a h he ha
  change 2^h * u h = u (h+h) + 2^h*W + S at hf
  change S+h+1 ≤ 2^h at hu
  have hh : 3 ≤ u (h+h) ∧ u (h+h) < n+(h+h) := hs _
  obtain ⟨hw,hy⟩ := carry hf (by omega) (by omega)
  have hp : P % 2^h = u h := by
    have hback := backward (2^h) y b h hr
    apply_fun (fun r => r % 2^h) at hback
    have hlt : u h < 2^h := lt_trans (hs _).2 (by omega)
    simpa only [y,Nat.sub_zero,Nat.mul_add_mod,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt] using hback
  have hh0 : 3 ≤ u h := (hs _).1
  change 2 * u h ≤ 2^h+1 at hl
  have hv := h2 a b ha hb (show 2 ≤ W by omega) (show 2*W < 2^h by omega) (hw.trans hp.symm)
  change ∃ B, ∀ K, ∃ t ≥ K, rumorSeq 2 (2^h-1+h) (2^h-S) t ≤ B at hv
  rw [← hy,show 2^h-1+h = n+(h+h) by omega] at hv
  apply recurrence h1 _ hv
  intro i
  unfold u
  rw [← rumorSeq_shift,add_assoc n]
  exact hs _

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5.H2 := by
  intro h1 h2 L
  obtain ⟨h,hh,hodd,hcut⟩ := h2 (L+5)
  let n := 2^h-1-h
  have hg : 2*h ≤ 2^h := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    have hlt : j < 2^j := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have he : 2^h % 2 = 0 :=
    Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,by omega⟩)
  have hn : n+h+1 = 2^h := by unfold n; omega
  refine ⟨n,by omega,by omega,by omega,?_⟩
  intro z hz hz' _
  by_contra! hs
  have bounds (r : ℕ) (hr : r < n) : ∀ i, rumorSeq 2 n r i < n+i := by
    intro i
    cases i with
    | zero => exact hr
    | succ i => exact rumorSeq_lt_of_pos (by omega)
  have hx := bounds z (by omega)
  have hy := bounds (n+2-z) (by omega)
  have hxh := hs h
  rcases le_total (rumorSeq 2 n z h) (rumorSeq 2 n (n+2-z) h) with hle|hle
  · apply cut h1 (z := z) hn _ (by omega) hcut
    intro i
    have := hs i
    have := hy i
    exact ⟨by omega,hx i⟩
  · apply cut h1 (z := n+2-z) hn _ (by omega) hcut
    intro i
    have := hs i
    have := hx i
    exact ⟨by omega,hy i⟩

end OMA.R_oeis_a177356_R5_H2_R2
