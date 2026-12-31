import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Reduction Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @dianconghong
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean
-- Source: https://www.erdosproblems.com/699
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385556
-- The factorization and parity restrictions are due to @sezryo.

/-!
The complementary indices lie at distance v * B * d from H * v.
This makes the cubic defect exactly l * d², with 0 < v * d < A.
Consequently k * (A - 1)³ < s * H² < k * A³. The other new bound
8 * k² * s * v³ < l³ * H limits the number of triples to test at each height.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Fin699_60

variable {n j c H v l A B k s : ℕ}

lemma square_gap (x y : ℕ) (hy : y ≤ x) :
    (x - y) * (x + y) + y ^ 2 = x ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hy
  rw [Nat.add_sub_cancel_left]
  ring

lemma centered (hv : v ∣ j) (hb : B ∣ j - 1) (hf : A * B + 1 = H * v)
    (hj : 1 ≤ j) (hle : j ≤ H * v) : v * B ∣ H * v - j := by
  have hcop := ((adjacent hf).of_dvd_right (dvd_mul_left v H)).symm
  apply (hcop.of_dvd_right (dvd_mul_left B A)).mul_dvd_of_dvd_of_dvd
  · exact Nat.dvd_sub (dvd_mul_left _ _) hv
  · rw [show H * v - j = A * B - (j - 1) by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) hb

-- There is no central index. At j = c the odd number n - 1 would divide l.
lemma off_center (hn : 64 ≤ n) (hl : l = 1 ∨ l = 3) (hsum : j + c = n)
    (hjc : j ≤ c) (first : k * v ^ 2 * A * (n - 1) = l * (j * c)) : j < c := by
  by_contra h
  have he : c = j := by omega
  have hc := (adjacent (show n - 1 + 1 = n by omega)).of_dvd_right
    (show j ∣ n from ⟨2, by omega⟩)
  have hd : n - 1 ∣ l * (j * c) := by rw [← first]; exact dvd_mul_left _ _
  rw [he] at hd
  have hle := Nat.le_of_dvd (show 0 < l by omega) ((hc.mul_right hc).dvd_of_dvd_mul_right hd)
  omega

-- The second product forces B to divide the distance from the center.
lemma shifted_dvd (hj : 3 < j) (hsum : j + c = n) (hjc : j ≤ c)
    (row : 2 * (H * v) = n) (hf : A * B + 1 = H * v) (hl : l ∣ n - 1)
    (second : s * B ^ 2 * (n - 1) = l * ((j - 1) * (c - 1))) :
    B ∣ j - 1 := by
  have hBn : B ∣ n - 2 := ⟨2 * A, by rw [show n - 2 = 2 * (A * B) by omega]; ring⟩
  have hc := ((adjacent (show n - 2 + 1 = n - 1 by omega)).of_dvd_left hBn).of_dvd_right hl
  have hd : B ^ 2 ∣ l * ((j - 1) * (c - 1)) := by
    rw [← second]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hp := (hc.pow_left 2).dvd_of_dvd_mul_left hd
  let z := H * v - j
  have hz : z ≤ A * B := by unfold z; omega
  have hm := square_gap (A * B) z hz
  rw [show A * B - z = j - 1 by unfold z; omega,
      show A * B + z = c - 1 by unfold z; omega] at hm
  have hzB : B ∣ z := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply (Nat.dvd_add_iff_right hp).mpr
    rw [hm, mul_pow]
    exact dvd_mul_left _ _
  rw [show j - 1 = A * B - z by unfold z; omega]
  exact Nat.dvd_sub (dvd_mul_left _ _) hzB

-- Write the distance as v * B * d. The cubic defect is exactly l * d^2.
lemma centered_square (hv : 0 < v) (hB : 0 < B) (hdiv : v ∣ j) (hl : l ∣ n - 1)
    (hj : 3 < j) (hsum : j + c = n) (hjc : j < c) (row : 2 * (H * v) = n)
    (hf : A * B + 1 = H * v)
    (second : s * B ^ 2 * (n - 1) = l * ((j - 1) * (c - 1)))
    (rel : k * v ^ 2 * A = s * B ^ 2 + l) :
    ∃ d : ℕ, 0 < d ∧ v * d < A ∧ k * A ^ 3 = s * H ^ 2 + l * d ^ 2 := by
  have hb := shifted_dvd hj hsum hjc.le row hf hl second
  obtain ⟨d, hd⟩ := centered hdiv hb hf (by omega) (by omega)
  have hd0 : 0 < d := by
    by_contra! he
    rw [show d = 0 by omega, mul_zero] at hd
    omega
  have hdA : v * d < A := by
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    rw [mul_right_comm]
    omega
  have hz : v * B * d ≤ A * B := by omega
  have hm := square_gap (A * B) (v * B * d) hz
  rw [show A * B - v * B * d = j - 1 by omega,
      show A * B + v * B * d = c - 1 by omega] at hm
  have hsq : s * (n - 1) + l * (v * d) ^ 2 = l * A ^ 2 := by
    apply Nat.mul_right_cancel (show 0 < B ^ 2 by positivity)
    calc
      _ = s * B ^ 2 * (n - 1) + l * (v * B * d) ^ 2 := by ring
      _ = l * ((j - 1) * (c - 1) + (v * B * d) ^ 2) := by rw [second, mul_add]
      _ = _ := by rw [hm]; ring
  refine ⟨d, hd0, hdA, ?_⟩
  have gap := cubic_gap hf rel
  have ht : 2 * s * H * v = s * (n - 1) + s := by
    rw [← Nat.mul_succ, show (n - 1).succ = 2 * (H * v) by omega]
    ring
  rw [ht, ← hsq] at gap
  apply Nat.mul_right_cancel (show 0 < v ^ 2 by positivity)
  rw [add_mul, show l * d ^ 2 * v ^ 2 = l * (v * d) ^ 2 by ring]
  omega

-- The positive square puts A on just one side of the real cube root.
-- Even the largest possible defect, 3 * (A-1)^2, fits in one cube interval.
lemma one_cube {d : ℕ} (hv : 0 < v) (hk : 0 < k) (hl : l = 1 ∨ l = 3)
    (hdA : v * d < A) (hg : k * A ^ 3 = s * H ^ 2 + l * d ^ 2) :
    k * (A - 1) ^ 3 < s * H ^ 2 := by
  have hd : d ≤ A - 1 := by
    have h := Nat.mul_le_mul_right d (show 1 ≤ v from hv)
    rw [one_mul] at h
    omega
  have hsq : l * d ^ 2 ≤ k * (3 * (A - 1) ^ 2) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd 2)
  have hstep : (A - 1) ^ 3 + 3 * (A - 1) ^ 2 < A ^ 3 := by
    have ha : 1 ≤ A := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ha
    rw [ht, Nat.add_sub_cancel_left]
    ring_nf
    omega
  have h := Nat.mul_lt_mul_of_pos_left hstep hk
  rw [mul_add, hg] at h
  omega

-- Integrality sharpens the old k*v^2 ≤ 2*B estimate.
lemma small_k (hn : 128 ≤ n) (h4 : 4 ∣ n) (hsum : j + c = n)
    (hl : l = 1 ∨ l = 3) (hB : 0 < B) (hs : 0 < s)
    (row : 2 * (H * v) = n) (hf : A * B + 1 = H * v)
    (first : k * v ^ 2 * A * (n - 1) = l * (j * c))
    (rel : k * v ^ 2 * A = s * B ^ 2 + l) (hkv : k * v ^ 2 ≤ 2 * B) :
    2 * (k * v ^ 2) < l * B := by
  have hb : B ≤ 2 * A := by
    apply Nat.le_of_mul_le_mul_right _ hB
    calc
      B * B = 1 * B ^ 2 := by ring
      _ ≤ s * B ^ 2 := Nat.mul_le_mul_right _ hs
      _ ≤ k * v ^ 2 * A := by omega
      _ ≤ 2 * B * A := Nat.mul_le_mul_right _ hkv
      _ = _ := by ring
  have ha : 6 ≤ A := by
    by_contra! h
    have := Nat.mul_le_mul (show A ≤ 5 by omega) (show B ≤ 10 by omega)
    omega
  have hodd : ¬2 ∣ B := by
    intro hd
    have : 2 ∣ A * B := dvd_mul_of_dvd_right hd _
    omega
  have upper : j * c ≤ (A * B + 1) ^ 2 := by
    have h := am j c
    rw [hsum, ← row, ← hf, mul_pow] at h
    omega
  have err : l * (3 * (A * B) + 2) < A * (n - 1) := by
    have hu := Nat.mul_le_mul_right (3 * (A * B) + 2) (show l ≤ 3 by omega)
    have hd := Nat.mul_le_mul_right (n - 1) ha
    omega
  have hc : 2 * (k * v ^ 2) < l * B + 1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := A * (n - 1))
    calc
      _ = 2 * (k * v ^ 2 * A * (n - 1)) := by ring
      _ = 2 * l * (j * c) := by rw [first]; ring
      _ ≤ 2 * l * (A * B + 1) ^ 2 := Nat.mul_le_mul_left _ upper
      _ = l * B * (A * (n - 1)) + l * (3 * (A * B) + 2) := by
        rw [show n - 1 = 2 * (A * B) + 1 by omega]
        ring
      _ < l * B * (A * (n - 1)) + A * (n - 1) := Nat.add_lt_add_left err _
      _ = _ := by ring
  rcases hl with rfl | rfl <;> omega

lemma sharp_size (hv : 0 < v) (hk : 0 < k) (hs : 0 < s) (hl : l = 1 ∨ l = 3)
    (hf : A * B + 1 = H * v) (rel : k * v ^ 2 * A = s * B ^ 2 + l)
    (hkB : 2 * (k * v ^ 2) < l * B) : 8 * (k ^ 2 * s) * v ^ 3 < l ^ 3 * H := by
  have ht : s * B ^ 3 < k * H * v ^ 3 := by
    calc
      _ = (s * B ^ 2) * B := by ring
      _ ≤ (k * v ^ 2 * A) * B := Nat.mul_le_mul_right _ (by omega)
      _ = k * v ^ 2 * (A * B) := by ring
      _ < k * v ^ 2 * (H * v) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by ring
  have hl0 : 0 < l := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := k * v ^ 3)
  calc
    _ = s * (2 * (k * v ^ 2)) ^ 3 := by ring
    _ < s * (l * B) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hkB (by decide)) hs
    _ = l ^ 3 * (s * B ^ 3) := by ring
    _ < l ^ 3 * (k * H * v ^ 3) := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by ring

-- At each height the size bound leaves finitely many (v,k,s). For each triple,
-- A must be the first integer strictly above the cube root of s*H^2/k.
-- Then B is determined, and the remaining defect must be a square or three
-- times a square. The latter case forces the scale of u to be one.

def H1 : Prop :=
  ∀ h a v k s A B d : ℕ,
    let H := 2 ^ (h - 1) * a
    62 ≤ h → (a = 1 ∨ a = 3) → Odd v →
    3 * (a * v) ^ 3 < 2 ^ h → 10 ^ 23 < 2 * (H * v) →
    0 < k → 0 < s → ((k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) →
    8 * (k ^ 2 * s) * v ^ 3 < H →
    A % 2 = 1 → k * (A - 1) ^ 3 < s * H ^ 2 → A * B + 1 = H * v →
    2 * (k * v ^ 2) < B → k * v ^ 2 * A = s * B ^ 2 + 1 →
    0 < d → v * d < A → k * A ^ 3 ≠ s * H ^ 2 + d ^ 2

def H2 : Prop :=
  ∀ h v k s A B d : ℕ,
    let H : ℕ := 2 ^ (h - 1)
    62 ≤ h → Odd v → 3 * v ^ 3 < 2 ^ h → 10 ^ 23 < 2 * (H * v) →
    3 ∣ 2 * (H * v) - 1 →
    0 < k → 0 < s → ((k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) →
    8 * (k ^ 2 * s) * v ^ 3 < 27 * H →
    A % 2 = 1 → k * (A - 1) ^ 3 < s * H ^ 2 → A * B + 1 = H * v →
    2 * (k * v ^ 2) < 3 * B → k * v ^ 2 * A = s * B ^ 2 + 3 →
    0 < d → v * d < A → k * A ^ 3 ≠ s * H ^ 2 + 3 * d ^ 2

lemma exclude_candidate {h a u : ℕ} (left : H1) (right : H2) (hh : 62 ≤ h)
    (ha : a = 1 ∨ a = 3) (hu : a * v = u) (he : H = 2 ^ (h - 1) * a)
    (hcube : 3 * u ^ 3 < 2 ^ h) (hbig : 10 ^ 23 < n) (h4 : 4 ∣ n) (hjc : j ≤ c)
    (ho : Odd v) (hdiv : v ∣ j) (hl1 : l ∣ n - 1) (hv : 0 < v)
    (hl : l = 1 ∨ l = 3) (hB : 0 < B) (hk : 0 < k) (hs : 0 < s)
    (hj : 3 < j) (hsum : j + c = n) (row : 2 * (H * v) = n)
    (hf : A * B + 1 = H * v) (first : k * v ^ 2 * A * (n - 1) = l * (j * c))
    (second : s * B ^ 2 * (n - 1) = l * ((j - 1) * (c - 1)))
    (rel : k * v ^ 2 * A = s * B ^ 2 + l) (hkv : k * v ^ 2 ≤ 2 * B)
    (hA : A % 2 = 1) (hp : (k % 2 = 1 ∧ 8 ∣ s) ∨ (4 ∣ k ∧ s % 2 = 1)) : False := by
  have hlt := off_center (by omega : 64 ≤ n) hl hsum hjc first
  obtain ⟨d, hd, hdA, gap⟩ := centered_square hv hB hdiv hl1 hj hsum hlt row hf second rel
  have lo := one_cube hv hk hl hdA gap
  have hkb := small_k (by omega : 128 ≤ n) h4 hsum hl hB hs row hf first rel hkv
  have size := sharp_size hv hk hs hl hf rel hkb
  rw [← hu] at hcube
  rw [← row] at hbig hl1
  subst H
  rcases hl with rfl | rfl
  · simp only [one_pow, one_mul] at size hkb gap
    exact left h a v k s A B d hh ha ho hcube hbig hk hs hp size hA lo hf hkb rel hd hdA gap
  · have ha1 : a = 1 := by
      rcases ha with rfl | rfl
      · rfl
      · have h3 : 3 ∣ 2 * (2 ^ (h - 1) * 3 * v) :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        omega
    subst a
    simp only [one_mul, mul_one] at hcube hbig hl1 size lo hf gap
    exact right h v k s A B d hh ho hcube hbig hl1 hk hs hp size hA lo hf hkb rel hd hdA gap

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rintro left right h u j ⟨_, hu, hcube, hbig, hj, hjn, hd1, hd2⟩ hh
  exfalso
  let n := 2 ^ h * u
  have hn : 64 ≤ n := by unfold n; omega
  have h4 : 4 ∣ n := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ h by omega)) u
  have pair := mk_pair (n := n) (c := n - j) hu (dvd_mul_left _ _) hj
    (by unfold n; omega) (by unfold n; omega) hd1 hd2
  have row (a v : ℕ) (e : a * v = u) : 2 * (2 ^ (h - 1) * a * v) = n := by
    unfold n
    rw [mul_assoc (2 ^ (h - 1)), e, ← mul_assoc, mul_comm 2,
        ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  obtain ⟨A, B, k, s, p⟩ := make_split pair (row _ _ (scale_core u))
  have ho := hu.of_dvd_nat (core_dvd u)
  obtain ⟨ha, hp⟩ := Split.even_data p ho h4
  have hkv := Split.kv p hn
  obtain ⟨_, _, _, hdiv, _, _, _, _⟩ := pair
  obtain ⟨hv, _, hl, _, hB, hk, hs, ⟨_, _, hsum⟩, hr, hf, first, second, rel⟩ := p
  have hld := dvd_trans (dvd_mul_right _ _) (dvd_of_eq (scale_core (n - 1)))
  exact exclude_candidate left right hh (scale_cases u) (scale_core u) rfl hcube hbig h4
    (by unfold n; omega) ho hdiv hld hv hl hB hk hs hj hsum hr hf first second rel hkv ha hp

end OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
