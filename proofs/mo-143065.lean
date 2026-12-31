import OMAStatements.S_mo_143065

namespace OMA.W239b
open OMA.S_mo_143065
open QuadraticAlgebra renaming ext_iff → E, norm_def → normQ, re_sub → reS, im_sub → imS
open OMA.S_mo_143065 renaming IsRem → R, Chain → C
open Bool renaming true → Y, false → F
open _root_ renaming sq_nonneg → sn


lemma N_eq (z : O) : N z = z.re * z.re + z.re * z.im + 3 * z.im * z.im := by
  simp only [N, normQ]; ring

lemma N_nonneg (z : O) : 0 ≤ N z := by
  rw [N_eq]; nlinarith [sn (2 * z.re + z.im), sn z.im]

lemma N_eq_zero (z : O) : N z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [N_eq] at h
    have h1 : z.im = 0 := by nlinarith [sn (2 * z.re + z.im), sn z.im]
    have h2 : z.re = 0 := by rw [h1] at h; nlinarith
    ext <;> simp [h1, h2]
  · rintro rfl; simp [N]

lemma N_mul (z w : O) : N (z * w) = N z * N w := by
  simp only [N, map_mul]

lemma bnd (z : O) (n : ℤ) (h : N z < n) : 11 * z.im ^ 2 < 4 * n ∧ (2 * z.re + z.im) ^ 2 < 4 * n := by
  rw [N_eq] at h
  constructor <;> nlinarith [sn (2 * z.re + z.im), sn z.im]

lemma sqb (y K : ℤ) (hK : 0 ≤ K) (h : y ^ 2 < (K + 1) ^ 2) : -K ≤ y ∧ y ≤ K := by
  constructor <;> nlinarith

lemma euclid (a b : O) (hb : b ≠ 0) : ∃ q r : O, a = q * b + r ∧ N r < N b := by
  have hn : 0 < N b := lt_of_le_of_ne (N_nonneg b) (λ h ↦ hb ((N_eq_zero b).1 h.symm))
  set n := N b with hn_def
  set u := a.re * b.re + a.re * b.im + 3 * a.im * b.im
  set v := a.im * b.re - a.re * b.im
  set t := (2 * v + n) / (2 * n)
  set f := v - t * n
  set s := (2 * u + f + n) / (2 * n)
  set e := u - s * n
  have h2n : 0 < 2 * n := by linarith
  have hf1 := Int.emod_nonneg (2 * v + n) (ne_of_gt h2n)
  have hf2 := Int.emod_lt_of_pos (2 * v + n) h2n
  have hf3 := Int.mul_ediv_add_emod (2 * v + n) (2 * n)
  have he1 := Int.emod_nonneg (2 * u + f + n) (ne_of_gt h2n)
  have he2 := Int.emod_lt_of_pos (2 * u + f + n) h2n
  have he3 := Int.mul_ediv_add_emod (2 * u + f + n) (2 * n)
  have hF1 : -n ≤ 2 * f := by simp only [f]; nlinarith
  have hF2 : 2 * f < n := by simp only [f]; nlinarith
  have hE1 : -n ≤ 2 * e + f := by simp only [e]; nlinarith
  have hE2 : 2 * e + f < n := by simp only [e]; nlinarith
  refine ⟨⟨s, t⟩, a - ⟨s, t⟩ * b, by ring, ?_⟩
  have key : N (a - ⟨s, t⟩ * b) * n = e * e + e * f + 3 * f * f := by
    simp only [e, f, u, v, hn_def, N_eq, reS, imS,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  have hsq1 : (2 * e + f) ^ 2 ≤ n ^ 2 := by nlinarith
  have hsq2 : (2 * f) ^ 2 ≤ n ^ 2 := by nlinarith
  have : N (a - ⟨s, t⟩ * b) * n < n * n := by nlinarith
  exact lt_of_mul_lt_mul_right this (le_of_lt hn)

lemma isDomain : IsDomain O := by
  have : NoZeroDivisors O := ⟨λ {z w} h ↦ by
    have := congrArg N h
    rw [N_mul, show N 0 = 0 from (N_eq_zero 0).2 rfl] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl ((N_eq_zero z).1 h1)
    · exact Or.inr ((N_eq_zero w).1 h1)⟩
  exact NoZeroDivisors.to_isDomain O

lemma go {P : Prop} {x y rem : O} (_ : R x y rem) (n i j u v z w : ℤ)
    (hp : let _a := x; let _b := y; let _n := n; let _kIm := i; let _kRe := j; let _sLo := u; let _sHi := v; let _tLo := z; let _tHi := w; P := by
      intro a b n kIm kRe sLo sHi tLo tHi
      obtain ⟨⟨⟨s, t⟩, hq⟩, hn⟩ := h
      have hr : r = a - ⟨s, t⟩ * b := by simp only [a, b]; rw [hq]; ring
      subst hr
      have hb : N b = n := by simp only [b, n]; norm_num [N, normQ]
      rw [hb] at hn
      obtain ⟨h1, h2⟩ := bnd _ _ hn
      have hy := sqb (a - ⟨s, t⟩ * b).im kIm (by simp only [kIm]; norm_num) (by simp only [a, b]; linarith)
      have hz := sqb (2 * (a - ⟨s, t⟩ * b).re + (a - ⟨s, t⟩ * b).im) kRe
        (by simp only [kRe]; norm_num) (by simp only [a, b]; linarith)
      simp only [a, b, reS, imS, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul] at hy hz
      have hs1 : sLo ≤ s := by omega
      have hs2 : s ≤ sHi := by omega
      have ht1 : tLo ≤ t := by omega
      have ht2 : t ≤ tHi := by omega
      simp only [sLo, sHi, tLo, tHi] at hs1 hs2 ht1 ht2
      interval_cases s <;> interval_cases t <;>
        first | (norm_num [N, normQ] at hn; done) | (norm_num [E])) :
    P := hp

section
variable (r : O)
lemma rQ0 (h : R ⟨-3, 4⟩ ⟨-5, 2⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨1, -3⟩ ∨ r = ⟨2, 2⟩ :=
  go h 27 3 10 (-1) 3 (-2) 1

lemma rQ1 (h : R ⟨-5, 2⟩ ⟨-4, -1⟩ r) : r = ⟨2, -2⟩ :=
  go h 23 2 9 (-1) 2 (-2) 1

lemma rQ2 (h : R ⟨-4, -1⟩ ⟨2, -2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ :=
  go h 12 2 6 (-1) 2 (-2) 0

lemma rQ3 (h : R ⟨2, -2⟩ ⟨0, 1⟩ r) : r = ⟨-1, 0⟩ :=
  go h 3 1 3 (-3) 0 (-2) 0

lemma rQ4 (h : R ⟨2, -2⟩ ⟨2, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨0, -1⟩ :=
  go h 5 1 4 0 3 (-2) 1

lemma rQ5 (h : R ⟨-5, 2⟩ ⟨1, -3⟩ r) : r = ⟨-4, -1⟩ ∨ r = ⟨4, 0⟩ :=
  go h 25 3 9 (-2) 1 (-2) 1

lemma rQ6 (h : R ⟨1, -3⟩ ⟨-4, -1⟩ r) : r = ⟨-2, 2⟩ :=
  go h 23 2 9 (-1) 2 (-1) 2

lemma rQ7 (h : R ⟨-4, -1⟩ ⟨-2, 2⟩ r) : r = ⟨0, 1⟩ ∨ r = ⟨2, -1⟩ :=
  go h 12 2 6 (-2) 1 0 2

lemma rQ8 (h : R ⟨1, -3⟩ ⟨4, 0⟩ r) : r = ⟨-3, 1⟩ ∨ r = ⟨1, 1⟩ :=
  go h 16 2 7 (-1) 2 (-2) 0

lemma rQ9 (h : R ⟨4, 0⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ :=
  go h 9 1 5 (-2) 1 (-1) 1

lemma rQ10 (h : R ⟨4, 0⟩ ⟨1, 1⟩ r) : r = ⟨-1, 0⟩ ∨ r = ⟨0, 1⟩ :=
  go h 5 1 4 0 3 (-2) 0

lemma rQ11 (h : R ⟨-5, 2⟩ ⟨2, 2⟩ r) : r = ⟨1, -2⟩ ∨ r = ⟨3, 0⟩ :=
  go h 20 2 8 (-2) 1 0 2

lemma rQ12 (h : R ⟨2, 2⟩ ⟨1, -2⟩ r) : r = ⟨-3, 1⟩ ∨ r = ⟨-2, -1⟩ ∨ r = ⟨3, 0⟩ :=
  go h 11 1 6 (-3) 0 0 2

lemma rQ13 (h : R ⟨1, -2⟩ ⟨-3, 1⟩ r) : r = ⟨1, 1⟩ :=
  go h 9 1 5 (-2) 1 0 2

lemma rQ14 (h : R ⟨1, -2⟩ ⟨-2, -1⟩ r) : r = ⟨-2, 1⟩ :=
  go h 9 1 5 (-1) 2 0 2

lemma rQ15 (h : R ⟨1, -2⟩ ⟨3, 0⟩ r) : r = ⟨-2, 1⟩ ∨ r = ⟨1, 1⟩ :=
  go h 9 1 5 (-1) 2 (-1) 0

lemma rQ16 (h : R ⟨2, 2⟩ ⟨3, 0⟩ r) : r = ⟨-1, -1⟩ ∨ r = ⟨2, -1⟩ :=
  go h 9 1 5 (-1) 2 0 1

lemma rQ17 (h : R ⟨3, 0⟩ ⟨-1, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨-1, 1⟩ :=
  go h 5 1 4 (-3) 0 (-1) 2

lemma rQ18 (h : R ⟨3, 0⟩ ⟨2, -1⟩ r) : r = ⟨-2, 0⟩ ∨ r = ⟨0, -1⟩ :=
  go h 5 1 4 (-1) 2 (-1) 2

lemma rQ19 (h : R ⟨-1, -1⟩ ⟨-1, 1⟩ r) : r = ⟨1, 0⟩ :=
  go h 3 1 3 (-2) 0 0 2

lemma rQ20 (h : R ⟨-1, 1⟩ ⟨1, 0⟩ r) : r = ⟨0, 0⟩ :=
  go h 1 0 1 (-2) 0 1 1

lemma rQ21 (h : R ⟨2, -1⟩ ⟨0, -1⟩ r) : r = ⟨-1, 0⟩ :=
  go h 3 1 3 (-1) 2 0 2

lemma rQ22 (h : R ⟨0, -1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ :=
  go h 1 0 1 (-1) 1 1 1

lemma rQ23 (h : R ⟨0, 1⟩ ⟨-1, 0⟩ r) : r = ⟨0, 0⟩ :=
  go h 1 0 1 (-1) 1 (-1) (-1)
end
lemma chain_pos {g : Bool} {a b : O} {k : ℕ} (h : C g a b k) : 1 ≤ k := by
  cases h <;> omega

lemma lower {a b : O} {t : ℕ}
    (h : ∀ r, R a b r → r ≠ 0 ∧ ∀ k, C F b r k → t ≤ k) :
    ∀ k, C F a b k → t+1 ≤ k := by
  intro k hk
  cases hk with
  | last q => exact ((h _ q).1 rfl).elim
  | step hr _ _ hc => exact Nat.succ_le_succ ((h _ hr).2 _ hc)

lemma ok (q : O) {a b r : O} (e : a = q*b+r := by norm_num [E])
    (h : N r < N b := by norm_num [N_eq]) : R a b r := ⟨⟨q,e⟩,h⟩

lemma lQ0 : ∀ k, C F ⟨2, -2⟩ ⟨0, 1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ3 r h with rfl
  exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ1 : ∀ k, C F ⟨2, -2⟩ ⟨2, -1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ4 r h with rfl | rfl <;>
    exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ2 : ∀ k, C F ⟨-4, -1⟩ ⟨-2, 2⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ7 r h with rfl | rfl <;>
    exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ3 : ∀ k, C F ⟨4, 0⟩ ⟨-3, 1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ9 r h with rfl
  exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ4 : ∀ k, C F ⟨4, 0⟩ ⟨1, 1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ10 r h with rfl | rfl <;>
    exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ5 : ∀ k, C F ⟨1, -2⟩ ⟨-3, 1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ13 r h with rfl
  exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ6 : ∀ k, C F ⟨1, -2⟩ ⟨-2, -1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ14 r h with rfl
  exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ7 : ∀ k, C F ⟨1, -2⟩ ⟨3, 0⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ15 r h with rfl | rfl <;>
    exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ8 : ∀ k, C F ⟨3, 0⟩ ⟨-1, -1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ17 r h with rfl | rfl <;>
    exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ9 : ∀ k, C F ⟨3, 0⟩ ⟨2, -1⟩ k → 2 ≤ k := lower λ r h ↦ by
  rcases rQ18 r h with rfl | rfl <;>
    exact ⟨by simp [E],λ _ ↦ chain_pos⟩

lemma lQ10 : ∀ k, C F ⟨-4, -1⟩ ⟨2, -2⟩ k → 3 ≤ k := lower λ r h ↦ by
  rcases rQ2 r h with rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ0
  · exact lQ1

lemma lQ11 : ∀ k, C F ⟨1, -3⟩ ⟨-4, -1⟩ k → 3 ≤ k := lower λ r h ↦ by
  rcases rQ6 r h with rfl
  refine ⟨by simp [E],?_⟩
  · exact lQ2

lemma lQ12 : ∀ k, C F ⟨1, -3⟩ ⟨4, 0⟩ k → 3 ≤ k := lower λ r h ↦ by
  rcases rQ8 r h with rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ3
  · exact lQ4

lemma lQ13 : ∀ k, C F ⟨2, 2⟩ ⟨1, -2⟩ k → 3 ≤ k := lower λ r h ↦ by
  rcases rQ12 r h with rfl | rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ5
  · exact lQ6
  · exact lQ7

lemma lQ14 : ∀ k, C F ⟨2, 2⟩ ⟨3, 0⟩ k → 3 ≤ k := lower λ r h ↦ by
  rcases rQ16 r h with rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ8
  · exact lQ9

lemma lQ15 : ∀ k, C F ⟨-5, 2⟩ ⟨-4, -1⟩ k → 4 ≤ k := lower λ r h ↦ by
  rcases rQ1 r h with rfl
  refine ⟨by simp [E],?_⟩
  · exact lQ10

lemma lQ16 : ∀ k, C F ⟨-5, 2⟩ ⟨1, -3⟩ k → 4 ≤ k := lower λ r h ↦ by
  rcases rQ5 r h with rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ11
  · exact lQ12

lemma lQ17 : ∀ k, C F ⟨-5, 2⟩ ⟨2, 2⟩ k → 4 ≤ k := lower λ r h ↦ by
  rcases rQ11 r h with rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ13
  · exact lQ14

lemma lQ18 : ∀ k, C F ⟨-3, 4⟩ ⟨-5, 2⟩ k → 5 ≤ k := lower λ r h ↦ by
  rcases rQ0 r h with rfl | rfl | rfl <;>
    refine ⟨by simp [E],?_⟩
  · exact lQ15
  · exact lQ16
  · exact lQ17

lemma mQ0 : ∀ k, C Y ⟨-1, 1⟩ ⟨1, 0⟩ k → k = 1 := by
  intro k h
  cases h with
  | last h0 => rfl
  | step hr nz0 hm0 hc =>
    rcases rQ20 _ hr with rfl
    · exact absurd rfl nz0

lemma mQ1 : ∀ k, C Y ⟨0, -1⟩ ⟨-1, 0⟩ k → k = 1 := by
  intro k h
  cases h with
  | last h0 => rfl
  | step hr nz0 hm0 hc =>
    rcases rQ22 _ hr with rfl
    · exact absurd rfl nz0

lemma mQ2 : ∀ k, C Y ⟨-1, -1⟩ ⟨-1, 1⟩ k → k = 2 := by
  intro k h
  cases h with
  | last h0 => rcases rQ19 0 h0 with h; simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ19 _ hr with rfl
    · have := mQ0 _ hc; omega

lemma mQ3 : ∀ k, C Y ⟨2, -1⟩ ⟨0, -1⟩ k → k = 2 := by
  intro k h
  cases h with
  | last h0 => rcases rQ21 0 h0 with h; simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ21 _ hr with rfl
    · have := mQ1 _ hc; omega

lemma mQ4 : ∀ k, C Y ⟨3, 0⟩ ⟨-1, -1⟩ k → k = 3 := by
  intro k h
  cases h with
  | last h0 => rcases rQ17 0 h0 with h | h <;> simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ17 _ hr with rfl | rfl
    · have := hm0 rfl _ (ok ⟨-1, 1⟩ : R ⟨3, 0⟩ ⟨-1, -1⟩ ⟨-1, 1⟩); norm_num [N_eq] at this
    · have := mQ2 _ hc; omega

lemma mQ5 : ∀ k, C Y ⟨3, 0⟩ ⟨2, -1⟩ k → k = 3 := by
  intro k h
  cases h with
  | last h0 => rcases rQ18 0 h0 with h | h <;> simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ18 _ hr with rfl | rfl
    · have := hm0 rfl _ (ok ⟨0, 1⟩ : R ⟨3, 0⟩ ⟨2, -1⟩ ⟨0, -1⟩); norm_num [N_eq] at this
    · have := mQ3 _ hc; omega

lemma mQ6 : ∀ k, C Y ⟨2, 2⟩ ⟨3, 0⟩ k → k = 4 := by
  intro k h
  cases h with
  | last h0 => rcases rQ16 0 h0 with h | h <;> simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ16 _ hr with rfl | rfl
    · have := mQ4 _ hc; omega
    · have := mQ5 _ hc; omega

lemma mQ7 : ∀ k, C Y ⟨-5, 2⟩ ⟨2, 2⟩ k → k = 5 := by
  intro k h
  cases h with
  | last h0 => rcases rQ11 0 h0 with h | h <;> simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ11 _ hr with rfl | rfl
    · have := hm0 rfl _ (ok ⟨-1, 1⟩ : R ⟨-5, 2⟩ ⟨2, 2⟩ ⟨3, 0⟩); norm_num [N_eq] at this
    · have := mQ6 _ hc; omega

lemma mQ8 : ∀ k, C Y ⟨-3, 4⟩ ⟨-5, 2⟩ k → k = 6 := by
  intro k h
  cases h with
  | last h0 => rcases rQ0 0 h0 with h | h | h <;> simp_all [E]
  | step hr nz0 hm0 hc =>
    rcases rQ0 _ hr with rfl | rfl | rfl
    · have := hm0 rfl _ (ok ⟨1, 0⟩ : R ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩); norm_num [N_eq] at this
    · have := hm0 rfl _ (ok ⟨1, 0⟩ : R ⟨-3, 4⟩ ⟨-5, 2⟩ ⟨2, 2⟩); norm_num [N_eq] at this
    · have := mQ7 _ hc; omega

lemma c5 : C F ⟨-3, 4⟩ ⟨-5, 2⟩ 5 :=
  .step (r := ⟨-4, -1⟩) (ok ⟨1, -1⟩) (by simp [E]) (by simp)
    (.step (r := ⟨2, -2⟩) (ok ⟨1, -1⟩) (by simp [E]) (by simp)
    (.step (r := ⟨0, 1⟩) (ok ⟨1, -1⟩) (by simp [E]) (by simp)
    (.step (r := ⟨-1, 0⟩) (ok ⟨-1, -1⟩) (by simp [E]) (by simp)
    (.last (ok ⟨0, -1⟩)))))

lemma c6 : C Y ⟨-3, 4⟩ ⟨-5, 2⟩ 6 :=
  .step (r := ⟨2, 2⟩) (ok ⟨1, 0⟩) (by simp [E]) (λ _ r' h' => by rcases rQ0 r' h' with rfl | rfl | rfl <;> norm_num [N_eq])
    (.step (r := ⟨3, 0⟩) (ok ⟨-1, 1⟩) (by simp [E]) (λ _ r' h' => by rcases rQ11 r' h' with rfl | rfl <;> norm_num [N_eq])
    (.step (r := ⟨-1, -1⟩) (ok ⟨1, 1⟩) (by simp [E]) (λ _ r' h' => by rcases rQ16 r' h' with rfl | rfl <;> norm_num [N_eq])
    (.step (r := ⟨-1, 1⟩) (ok ⟨-1, 1⟩) (by simp [E]) (λ _ r' h' => by rcases rQ17 r' h' with rfl | rfl <;> norm_num [N_eq])
    (.step (r := ⟨1, 0⟩) (ok ⟨-1, 1⟩) (by simp [E]) (λ _ r' h' => by rcases rQ19 r' h' with rfl; norm_num [N_eq])
    (.last (ok ⟨-1, 1⟩))))))

end OMA.W239b

open OMA.W239b in
theorem OMA.solution : type_of% @OMA.S_mo_143065.main :=
  ⟨isDomain, λ z ↦ ⟨N_nonneg z, N_eq_zero z⟩,
    euclid, c5, lQ18, c6, mQ8⟩
