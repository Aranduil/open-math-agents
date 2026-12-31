import OMAReductions.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1

-- Reduction arxiv-2611.24563.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step arxiv-2611.24563.R1.H2.R2.H2.R1.H2.R1.H2
-- Central Hahn moments reduce all interior comparisons to five initial
-- Newton coefficients, two endpoint bounds and a finite check.
-- Background: Dong and Zhao, arXiv 2611.24563v2, Proposition 5.3.
-- The triangle and its uniqueness are imported from the parent reductions.
namespace OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1_H2_R1
open Polynomial
open OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1 (unique_triangle)
open OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1 (triangle lift_pos)

lemma convex_aux {a b c x y z t : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 ≤ x) (hxa : x < a) (hslow : 2 * (c-b) < t*b)
    (hinc : 0 < y-x) (hi : 0 ≤ y-x-(b-a))
    (h : t*(y-x) ≤ z-2*y+x)
    (h' : t*(y-x-(b-a)) ≤ z-2*y+x-(c-2*b+a)) :
    2 * (y/b) < x/a + z/c := by
  have ht : 0 < a*(y-x)-x*(b-a) := by
    linarith [mul_pos (sub_pos.mpr hxa) hinc, mul_nonneg hx hi]
  have hu : t*(a*(y-x)-x*(b-a)) ≤ a*(z-2*y+x)-x*(c-2*b+a) := by
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxa.le),
      mul_le_mul_of_nonneg_left h' hx]
  have hv := mul_lt_mul_of_pos_right hslow ht
  have hw := mul_le_mul_of_nonneg_left hu hb.le
  field_simp
  linarith

lemma convex {A B : ℕ → ℚ} {i : ℕ} {t : ℚ}
    (ha : 0 < A i) (hb : 0 < A (i+1)) (hc : 0 < A (i+2))
    (hx : 0 ≤ B i) (hxa : B i < A i) (hslow : 2*(A (i+2)-A (i+1)) < t*A (i+1))
    (hinc : B i < B (i+1)) (h : (0 ≤ B (i+1) - B i ∧
      t * (B (i+1) - B i) ≤ B (i+2) - 2 * B (i+1) + B i)) (h' : (0 ≤ (B-A) (i+1) - (B-A) i ∧
      t * ((B-A) (i+1) - (B-A) i) ≤ (B-A) (i+2) - 2 * (B-A) (i+1) + (B-A) i)) :
    2*(B (i+1) / A (i+1)) < B i / A i + B (i+2) / A (i+2) := by
  simp only [Pi.sub_apply] at h'
  apply convex_aux ha hb hc hx hxa hslow (sub_pos.mpr hinc) _ h.2
  · linarith [h'.2]
  · linarith [h'.1]

lemma reciprocal {x y z u v w : ℚ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : x+z < 2*y) (ex : x*u = 1) (ey : y*v = 1) (ez : z*w = 1) :
    v^2 < u*w := by
  have hx : 0 < x := pos_of_mul_pos_left (by rw [ex]; norm_num) hu.le
  have hy : 0 < y := pos_of_mul_pos_left (by rw [ey]; norm_num) hv.le
  have hz : 0 < z := pos_of_mul_pos_left (by rw [ez]; norm_num) hw.le
  have hlt : x*z < y^2 := by nlinarith [sq_nonneg (x-z)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x*z by positivity)
  calc
    x*z*v^2 < y^2*v^2 := mul_lt_mul_of_pos_right hlt (by positivity)
    _ = (y*v)^2 := by ring
    _ = (x*u)*(z*w) := by rw [ex,ey,ez]; norm_num
    _ = x*z*(u*w) := by ring

lemma from_window {F G T : Polynomial ℚ} {k r : ℕ} {u v : ℚ}
    (hu : 0 < u) (hr : r+4 ≤ k) (ht : ∀ m ≤ k, 0 < T.coeff m)
    (ht' : ∀ m, T.coeff m = u * F.coeff m + v * G.coeff m)
    (h : (∃ (A B W : ℕ → ℚ) (L δ : ℚ), 0 < L ∧ 0 < δ ∧
        (∀ i ≤ k, 0 < A i ∧ 0 < W i ∧ G.coeff (k-i) = W i * A i ∧
      F.coeff (k-i) = L * W i * (A i - δ*B i)) ∧
    (∀ i : ℕ, 2 ≤ i → i + 2 ≤ k → 0 ≤ B i ∧ B i < A i ∧ B i < B (i+1) ∧
      ∃ t : ℚ, 2*(A (i+2)-A (i+1)) < t*A (i+1) ∧ (0 ≤ B (i+1) - B i ∧
      t * (B (i+1) - B i) ≤ B (i+2) - 2 * B (i+1) + B i) ∧ (0 ≤ (B-A) (i+1) - (B-A) i ∧
      t * ((B-A) (i+1) - (B-A) i) ≤ (B-A) (i+2) - 2 * (B-A) (i+1) + (B-A) i)))) :
    (G.coeff (r+1) / T.coeff (r+1))^2 <
      (G.coeff r / T.coeff r) * (G.coeff (r+2) / T.coeff (r+2)) := by
  obtain ⟨A,B,W,L,δ,hL,hd,hw,hg⟩ := h
  let i := k-(r+2)
  obtain ⟨hx,hxa,hinc,t,hs,hb,hba⟩ := hg i (by omega) (by omega)
  have hcv := convex (hw i (by omega)).1 (hw (i+1) (by omega)).1
    (hw (i+2) (by omega)).1 hx hxa hs hinc hb hba
  let R := fun p => u*L*(1-δ*(B p/A p))+v
  have hid (p m : ℕ) (hm : p+m=k) :
      0 < G.coeff m / T.coeff m ∧ R p * (G.coeff m / T.coeff m) = 1 := by
    obtain ⟨ha,hwp,hg',hf'⟩ := hw p (by omega)
    rw [show k-p=m by omega] at hg' hf'
    have hh := ht m (by omega)
    refine ⟨div_pos (by rw [hg']; positivity) hh, ?_⟩
    rw [← mul_div_assoc, div_eq_iff hh.ne', one_mul, ht', hg', hf']
    dsimp only [R]
    field_simp
  obtain ⟨h0,e0⟩ := hid (i+2) r (by omega)
  obtain ⟨h1,e1⟩ := hid (i+1) (r+1) (by omega)
  obtain ⟨h2,e2⟩ := hid i (r+2) (by omega)
  refine reciprocal h0 h1 h2 ?_ e0 e1 e2
  dsimp only [R]
  linarith [mul_lt_mul_of_pos_left hcv (show 0 < u*L*δ by positivity)]

theorem of_window
    (windows : ∀ P : ℕ → ℕ → Polynomial ℚ, P 0 0 = 1 →
        (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
        (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) →
        (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
        C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
          (X + C (n : ℚ)) * taylor 1 (P j n)) →
      ∀ n j : ℕ, 5 ≤ n → (2 * (j+1) = n ∨ 2 * (j+1) = n+1) →
        (∃ (A B W : ℕ → ℚ) (L δ : ℚ), 0 < L ∧ 0 < δ ∧
    (∀ i ≤ (n+1), 0 < A i ∧ 0 < W i ∧ (P (j+1) (n+1)).coeff ((n+1)-i) = W i * A i ∧
      (P j (n+1)).coeff ((n+1)-i) = L * W i * (A i - δ*B i)) ∧
    (∀ i : ℕ, 2 ≤ i → i + 2 ≤ (n+1) → 0 ≤ B i ∧ B i < A i ∧ B i < B (i+1) ∧
      ∃ t : ℚ, 2*(A (i+2)-A (i+1)) < t*A (i+1) ∧ (0 ≤ B (i+1) - B i ∧
      t * (B (i+1) - B i) ≤ B (i+2) - 2 * B (i+1) + B i) ∧ (0 ≤ (B-A) (i+1) - (B-A) i ∧
      t * ((B-A) (i+1) - (B-A) i) ≤ (B-A) (i+2) - 2 * (B-A) (i+1) + (B-A) i)))) :
    OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro P h0 hb hl n j hn hj hmid hp q r hr
  obtain ⟨Q, q0, qb, ql, qd, _⟩ := triangle
  have eq := unique_triangle P Q h0 q0 hb qb hl ql
  have hd : (P j n).natDegree ≤ n := by
    rw [eq j n (by omega)]
    exact qd j n (by omega)
  have hnu : 0 < (n : ℚ) + 2 - j := by
    have h : (j : ℚ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    linarith
  have ht' (m : ℕ) := congrArg (fun p : Polynomial ℚ => p.coeff m) (hl n j (by omega)).symm
  simp only [coeff_add,coeff_C_mul] at ht'
  exact from_window hnu hr (lift_pos n (by omega) _ hd hp) ht' (windows P h0 hb hl n j hn hmid)

open Finset

lemma newton_of_formula {Y : ℕ → ℚ} {k : ℕ} {c : ℕ → ℚ}
    (h : ∀ i ≤ k, Y i = Y 0 + ∑ j ∈ range k, c j * (i.choose (j+1) : ℚ)) :
    (∀ i < k, Y (i+1) - Y i = (∑ j ∈ range k, c j * (Nat.choose i j : ℚ))) := by
  intro i hi
  rw [h (i+1) hi,h i hi.le]
  simp only [Nat.choose_succ_succ',Nat.cast_add,mul_add,sum_add_distrib]
  ring

lemma slope_nonnegative {k : ℕ} {c : ℕ → ℚ} (hc : ∀ j < k, 0 ≤ c j) (i : ℕ) :
    0 ≤ (∑ j ∈ range k, c j * (Nat.choose i j : ℚ)) :=
  sum_nonneg fun j hj => mul_nonneg (hc j (mem_range.mp hj)) (by positivity)

lemma slope_positive {k : ℕ} {c : ℕ → ℚ} (hk : 0 < k)
    (hc : ∀ j < k, 0 ≤ c j) (h0 : 0 < c 0) (i : ℕ) : 0 < (∑ j ∈ range k, c j * (Nat.choose i j : ℚ)) := by
  apply sum_pos' (fun j hj => mul_nonneg (hc j (mem_range.mp hj)) (by positivity))
  exact ⟨0,mem_range.mpr hk,by simpa using h0⟩

lemma own {k i : ℕ} (hi : i+2 ≤ k) (j : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    (j+1 : ℚ) * (x * i.choose (j+1)) ≤ k * (x * (i.choose j : ℚ)) := by
  have h : (i.choose (j+1) : ℚ) * ((j:ℚ)+1) = i.choose j * ((i-j : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq i j
  have hj : ((i-j : ℕ) : ℚ) ≤ k := by exact_mod_cast (show i-j ≤ k by omega)
  linarith only [congrArg (fun a : ℚ => x*a) h,
    mul_le_mul_of_nonneg_left hj (show 0 ≤ x*i.choose j by positivity)]

lemma five {k i : ℕ} (hi : i+2 ≤ k) {c : ℕ → ℚ} {t : ℚ}
    (hc : ∀ j < 5, 0 ≤ c j) (ht : ((t = 5/3 ∧ 5/3*c 0 ≤ k*c 1 ∧ 7/4*c 1 ≤ k*c 2 ∧
      2*c 2 ≤ k*c 3 ∧ 9/4*c 3 ≤ k*c 4) ∨
  (t = 5/6 ∧ 5/6*c 0 ≤ k*c 1 ∧ 7/6*c 1 ≤ k*c 2 ∧ 3/2*c 2 ≤ k*c 3))) :
    t*(∑ j ∈ range 5, c j * (Nat.choose i j : ℚ)) ≤ k*((∑ j ∈ range 5, c j * (Nat.choose (i+1) j : ℚ))-(∑ j ∈ range 5, c j * (Nat.choose i j : ℚ))) := by
  have h2 := own hi 1 (c 2) (hc 2 (by decide))
  have h3 := own hi 2 (c 3) (hc 3 (by decide))
  have h4 := own hi 3 (c 4) (hc 4 (by decide))
  have p2 : 0 ≤ c 2 * i.choose 2 := mul_nonneg (hc _ (by decide)) (by positivity)
  have p3 : 0 ≤ c 3 * i.choose 3 := mul_nonneg (hc _ (by decide)) (by positivity)
  have p4 : 0 ≤ c 4 * i.choose 4 := mul_nonneg (hc _ (by decide)) (by positivity)
  simp only [sum_range_succ,sum_range_zero,Nat.choose_zero_right,
    Nat.choose_succ_succ',Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
  rcases ht with ⟨rfl,e0,e1,e2,e3⟩ | ⟨rfl,e0,e1,e2⟩
  · linarith only [e0,h2,h3,h4,p4,
      mul_le_mul_of_nonneg_right e1 (show 0 ≤ (i.choose 1:ℚ) by positivity),
      mul_le_mul_of_nonneg_right e2 (show 0 ≤ (i.choose 2:ℚ) by positivity),
      mul_le_mul_of_nonneg_right e3 (show 0 ≤ (i.choose 3:ℚ) by positivity)]
  · linarith only [e0,h2,h3,h4,p2,p3,p4,
      mul_le_mul_of_nonneg_right e1 (show 0 ≤ (i.choose 1:ℚ) by positivity),
      mul_le_mul_of_nonneg_right e2 (show 0 ≤ (i.choose 2:ℚ) by positivity)]

lemma slopes {k i : ℕ} (hi : i+2 ≤ k) {c : ℕ → ℚ} {t : ℚ}
    (ht : ((t = 5/3 ∧ 5/3*c 0 ≤ k*c 1 ∧ 7/4*c 1 ≤ k*c 2 ∧
      2*c 2 ≤ k*c 3 ∧ 9/4*c 3 ≤ k*c 4) ∨
  (t = 5/6 ∧ 5/6*c 0 ≤ k*c 1 ∧ 7/6*c 1 ≤ k*c 2 ∧ 3/2*c 2 ≤ k*c 3))) (m : ℕ) (hm : 5 ≤ m) (hc : ∀ j < m, 0 ≤ c j) :
    t*(∑ j ∈ range m, c j * (Nat.choose i j : ℚ)) ≤ k*((∑ j ∈ range m, c j * (Nat.choose (i+1) j : ℚ))-(∑ j ∈ range m, c j * (Nat.choose i j : ℚ))) := by
  induction m,hm using Nat.le_induction with
  | base => exact five hi hc ht
  | succ m hm ih =>
    have h := ih (fun j hj => hc j (by omega))
    have hsmall : t ≤ m := by
      have hm' : (5:ℚ) ≤ m := by exact_mod_cast hm
      rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hn := hc (j+1) (by omega)
    have hle := mul_le_mul_of_nonneg_right hsmall
      (show 0 ≤ c (j+1) * (i.choose (j+1) : ℚ) by positivity)
    simp only [sum_range_succ,Nat.choose_succ_succ',Nat.cast_succ,Nat.cast_add] at hle h ⊢
    linarith only [hle,h,own hi j _ hn]

lemma growth_of_head {k i : ℕ} {c Y : ℕ → ℚ} {t : ℚ} (hk : 5 ≤ k)
    (hi : i+2 ≤ k) (h : (∀ i < k, Y (i+1) - Y i = (∑ j ∈ range k, c j * (Nat.choose i j : ℚ)))) (hc : ∀ j < k, 0 ≤ c j) (ht : ((t = 5/3 ∧ 5/3*c 0 ≤ k*c 1 ∧ 7/4*c 1 ≤ k*c 2 ∧
      2*c 2 ≤ k*c 3 ∧ 9/4*c 3 ≤ k*c 4) ∨
  (t = 5/6 ∧ 5/6*c 0 ≤ k*c 1 ∧ 7/6*c 1 ≤ k*c 2 ∧ 3/2*c 2 ≤ k*c 3))) :
    (0 ≤ Y (i+1) - Y i ∧
  (t/k) * (Y (i+1) - Y i) ≤ Y (i+2) - 2 * Y (i+1) + Y i) := by
  have p : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hl := slopes hi ht k hk hc
  constructor
  · rw [h i (by omega)]
    exact slope_nonnegative hc i
  rw [← h i (by omega),← h (i+1) (by omega)] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  linarith only [hl]
lemma slow {k : ℕ} {a A : ℕ → ℚ} (hk : 5 ≤ k) (h : (∀ i < k, A (i+1) - A i = (∑ j ∈ range k, a j * (Nat.choose i j : ℚ))))
    (ha : ∀ j < k, 0 ≤ a j) (ht : (((5/6:ℚ) = 5/3 ∧ 5/3*a 0 ≤ k*a 1 ∧ 7/4*a 1 ≤ k*a 2 ∧
      2*a 2 ≤ k*a 3 ∧ 9/4*a 3 ≤ k*a 4) ∨
  ((5/6:ℚ) = 5/6 ∧ 5/6*a 0 ≤ k*a 1 ∧ 7/6*a 1 ≤ k*a 2 ∧ 3/2*a 2 ≤ k*a 3)))
    (endpt : (k:ℚ) * (A k - A (k-1)) < 5/6 * A (k-1))
    (i : ℕ) (hi : i+2 ≤ k) :
    2*(A (i+2)-A (i+1)) < (5/3 / k)*A (i+1) := by
  have p : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  let f (j : ℕ) := (k:ℚ)*(A (j+1)-A j)-5/6*A j
  have le (j : ℕ) (hj : j+2 ≤ k) : f j ≤ f (j+1) := by
    have h1 := slopes hj ht k hk ha
    rw [← h j (by omega),← h (j+1) (by omega)] at h1
    unfold f
    linarith only [h1]
  have bound (j : ℕ) (hj : i+1 ≤ j) (hj' : j < k) : f (i+1) ≤ f j := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact le_trans (ih (by omega)) (le j (by omega))
  have h2 := bound (k-1) (by omega) (by omega)
  unfold f at h2
  rw [show k-1+1=k by omega] at h2
  rw [div_mul_eq_mul_div,lt_div_iff₀ p]
  linarith only [endpt,h2]

lemma step_bounds {k : ℕ} {a b A B : ℕ → ℚ} (hk : 5 ≤ k)
    (na : (∀ i < k, A (i+1) - A i = (∑ j ∈ range k, a j * (Nat.choose i j : ℚ)))) (nb : (∀ i < k, B (i+1) - B i = (∑ j ∈ range k, b j * (Nat.choose i j : ℚ))))
    (ha : ∀ j < k, 0 ≤ a j) (hb : ∀ j < k, a j ≤ b j)
    (h0 : B 0 = 0) (h1 : 0 < b 0)
    (ea : (k:ℚ) * (A k - A (k-1)) < 5/6 * A (k-1)) (eb : B k < A k)
    (fa : (((5/6:ℚ) = 5/3 ∧ 5/3*a 0 ≤ k*a 1 ∧ 7/4*a 1 ≤ k*a 2 ∧
      2*a 2 ≤ k*a 3 ∧ 9/4*a 3 ≤ k*a 4) ∨
  ((5/6:ℚ) = 5/6 ∧ 5/6*a 0 ≤ k*a 1 ∧ 7/6*a 1 ≤ k*a 2 ∧ 3/2*a 2 ≤ k*a 3))) (fb : (((5/3:ℚ) = 5/3 ∧ 5/3*b 0 ≤ k*b 1 ∧ 7/4*b 1 ≤ k*b 2 ∧
      2*b 2 ≤ k*b 3 ∧ 9/4*b 3 ≤ k*b 4) ∨
  ((5/3:ℚ) = 5/6 ∧ 5/6*b 0 ≤ k*b 1 ∧ 7/6*b 1 ≤ k*b 2 ∧ 3/2*b 2 ≤ k*b 3)))
    (fc : (((5/3:ℚ) = 5/3 ∧ 5/3*(b-a) 0 ≤ k*(b-a) 1 ∧ 7/4*(b-a) 1 ≤ k*(b-a) 2 ∧
      2*(b-a) 2 ≤ k*(b-a) 3 ∧ 9/4*(b-a) 3 ≤ k*(b-a) 4) ∨
  ((5/3:ℚ) = 5/6 ∧ 5/6*(b-a) 0 ≤ k*(b-a) 1 ∧ 7/6*(b-a) 1 ≤ k*(b-a) 2 ∧ 3/2*(b-a) 2 ≤ k*(b-a) 3))) (i : ℕ) (hi : i+2 ≤ k) :
    0 ≤ B i ∧ B i < A i ∧ B i < B (i+1) ∧
      ∃ t : ℚ, 2*(A (i+2)-A (i+1)) < t*A (i+1) ∧ (0 ≤ B (i+1) - B i ∧
      t * (B (i+1) - B i) ≤ B (i+2) - 2 * B (i+1) + B i) ∧ (0 ≤ (B-A) (i+1) - (B-A) i ∧
      t * ((B-A) (i+1) - (B-A) i) ≤ (B-A) (i+2) - 2 * (B-A) (i+1) + (B-A) i) := by
  have nc : (∀ i < k, (B-A) (i+1) - (B-A) i = (∑ j ∈ range k, (b-a) j * (Nat.choose i j : ℚ))) := by
    intro j hj
    simp only [Pi.sub_apply, sub_mul,sum_sub_distrib]
    have h := nb j hj
    have h' := na j hj
    linarith only [h,h']
  have hc (j : ℕ) (hj : j < k) : 0 ≤ (b-a) j := sub_nonneg.mpr (hb j hj)
  have hbp (j : ℕ) (hj : j < k) : 0 ≤ b j := (ha j hj).trans (hb j hj)
  have bi (j : ℕ) (hj : j < k) : B j < B (j+1) := by
    apply sub_pos.mp
    rw [nb j hj]
    exact slope_positive (by omega) hbp h1 _
  have bl (j : ℕ) (hj : j ≤ k) : 0 ≤ B j := by
    induction j with
    | zero => exact h0.ge
    | succ j ih => exact le_trans (ih (by omega)) (bi j hj).le
  have cl (j : ℕ) (hj : i ≤ j) (hj' : j ≤ k) : (B-A) i ≤ (B-A) j := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans (ih (by omega))
      apply sub_nonneg.mp
      rw [nc j hj']
      exact slope_nonnegative hc _
  have cv := cl k (by omega) le_rfl
  simp only [Pi.sub_apply] at cv
  exact ⟨bl i (by omega),by linarith only [cv,eb],bi i (by omega),5/3/k,
    slow hk na ha fa ea i hi, growth_of_head hk hi nb hbp fb,
    growth_of_head hk hi nc hc fc⟩

lemma next_ratio {k x y u v D j R : ℚ} (hD : 0 < D)
    (hx : D*x = u) (hy : D*(k-j)*(k-1)*y = v)
    (hj : j < k) (hk : 1 < k)
    (h : R*(k-j)*(k-1)*u ≤ k*v) : R*x ≤ k*y := by
  apply le_of_mul_le_mul_left _ (show 0 < D*(k-j)*(k-1) from
    mul_pos (mul_pos hD (sub_pos.mpr hj)) (sub_pos.mpr hk))
  rw [← hx,← hy] at h
  linarith only [h]

lemma check_a1 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (5/6)*(k-1)*(k-1)*(3 + 1*x) ≤ k*(22 + 37/3*x + 5/3*x^2) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 139/2 + 283/6*x + 8*x^2 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 64 + 121/3*x + 19/3*x^2 by positivity) using 1; ring

lemma check_a2 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (7/6)*(k-2)*(k-1)*(22 + 37/3*x + 5/3*x^2) ≤ k*(466/3 + 1375/9*x + 136/3*x^2 + 35/9*x^3) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 1256/3 + 4298/9*x + 177*x^2 + 193/9*x^3 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 952/3 + 3454/9*x + 436/3*x^2 + 158/9*x^3 by positivity) using 1; ring

lemma check_a3 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (3/2)*(k-3)*(k-1)*(466/3 + 1375/9*x + 136/3*x^2 + 35/9*x^3) ≤ k*(1248 + 1782*x + 2689/3*x^2 + 182*x^3 + 35/3*x^4) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 3993 + 12045/2*x + 9970/3*x^2 + 1585/2*x^3 + 206/3*x^4 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 3144 + 4810*x + 2691*x^2 + 650*x^3 + 57*x^4 by positivity) using 1; ring

lemma check_b1 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (5/3)*(k-1)*(k-1)*(3 + 1*x) ≤ k*(32 + 62/3*x + 10/3*x^2) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 67 + 139/3*x + 8*x^2 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 44 + 86/3*x + 14/3*x^2 by positivity) using 1; ring

lemma check_b2 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (7/4)*(k-2)*(k-1)*(32 + 62/3*x + 10/3*x^2) ≤ k*(334 + 1045/3*x + 114*x^2 + 35/3*x^3) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 884 + 3080/3*x + 389*x^2 + 145/3*x^3 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 658 + 2368/3*x + 300*x^2 + 110/3*x^3 by positivity) using 1; ring

lemma check_b3 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (2)*(k-3)*(k-1)*(334 + 1045/3*x + 114*x^2 + 35/3*x^3) ≤ k*(3168 + 4936*x + 8164/3*x^2 + 616*x^3 + 140/3*x^4) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 8988 + 14814*x + 26884/3*x^2 + 2354*x^3 + 680/3*x^4 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 6144 + 10808*x + 6844*x^2 + 1848*x^3 + 180*x^4 by positivity) using 1; ring

lemma check_b4 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (9/4)*(k-4)*(k-1)*(3168 + 4936*x + 8164/3*x^2 + 616*x^3 + 140/3*x^4) ≤ k*(24160 + 57570*x + 448055/9*x^2 + 176905/9*x^3 + 31465/9*x^4 + 1925/9*x^5) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 73680 + 182888*x + 505852/3*x^2 + 661486/9*x^3 + 138086/9*x^4 + 11354/9*x^5 + 70/9*x^6 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 40816 + 123098*x + 1124939/9*x^2 + 518171/9*x^3 + 12455*x^4 + 9499/9*x^5 + 70/9*x^6 by positivity) using 1; ring

lemma check_c1 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (5/3)*(k-1)*(k-1)*(0) ≤ k*(10 + 25/3*x + 5/3*x^2) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 60 + 70*x + 80/3*x^2 + 10/3*x^3 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 70 + 235/3*x + 85/3*x^2 + 10/3*x^3 by positivity) using 1; ring

lemma check_c2 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (7/4)*(k-2)*(k-1)*(10 + 25/3*x + 5/3*x^2) ≤ k*(536/3 + 1760/9*x + 206/3*x^2 + 70/9*x^3) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 722 + 924*x + 7421/18*x^2 + 439/6*x^3 + 35/9*x^4 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 2177/3 + 16267/18*x + 3541/9*x^2 + 1247/18*x^3 + 35/9*x^4 by positivity) using 1; ring

lemma check_c3 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (2)*(k-3)*(k-1)*(536/3 + 1760/9*x + 206/3*x^2 + 70/9*x^3) ≤ k*(1920 + 3154*x + 1825*x^2 + 434*x^3 + 35*x^4) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 6160 + 11180*x + 67598/9*x^2 + 20330/9*x^3 + 2518/9*x^4 + 70/9*x^5 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 4864 + 28154/3*x + 58819/9*x^2 + 18032/9*x^3 + 2273/9*x^4 + 70/9*x^5 by positivity) using 1; ring

lemma check_c4 {x k : ℚ} (hx : 0 ≤ x) (hk : k = 2*x+6 ∨ k = 2*x+7) :
    (9/4)*(k-4)*(k-1)*(1920 + 3154*x + 1825*x^2 + 434*x^3 + 35*x^4) ≤ k*(48320/3 + 354800/9*x + 317440/9*x^2 + 14460*x^3 + 24080/9*x^4 + 1540/9*x^5) := by
  rw [← sub_nonneg]
  rcases hk with rfl | rfl
  · convert (show (0:ℚ) ≤ 53440 + 411905/3*x + 2389997/18*x^2 + 1109947/18*x^3 + 84539/6*x^4 + 24647/18*x^5 + 245/9*x^6 by positivity) using 1; ring
  · convert (show (0:ℚ) ≤ 104960/3 + 924047/9*x + 1922629/18*x^2 + 933961/18*x^3 + 220129/18*x^4 + 22057/18*x^5 + 245/9*x^6 by positivity) using 1; ring

set_option maxHeartbeats 1000000 in
lemma fronts {x : ℚ} {k : ℕ} {a b : ℕ → ℚ}
    (hx : 0 ≤ x) (hk : (k:ℚ) = 2*x+6 ∨ (k:ℚ) = 2*x+7)
    (ha : ((k:ℚ)*(k-1) * a 0 = 3 + 1*x ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1) * a 1 = 22 + 37/3*x + 5/3*x^2 ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1) * a 2 = 466/3 + 1375/9*x + 136/3*x^2 + 35/9*x^3 ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1) * a 3 = 1248 + 1782*x + 2689/3*x^2 + 182*x^3 + 35/3*x^4 ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1)*(k-4)*(k-1) * a 4 = 24160/3 + 163330/9*x + 130615/9*x^2 + 46765/9*x^3 + 7385/9*x^4 + 385/9*x^5)) (hb : ((k:ℚ)*(k-1) * b 0 = 3 + 1*x ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1) * b 1 = 32 + 62/3*x + 10/3*x^2 ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1) * b 2 = 334 + 1045/3*x + 114*x^2 + 35/3*x^3 ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1) * b 3 = 3168 + 4936*x + 8164/3*x^2 + 616*x^3 + 140/3*x^4 ∧
  (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1)*(k-4)*(k-1) * b 4 = 24160 + 57570*x + 448055/9*x^2 + 176905/9*x^3 + 31465/9*x^4 + 1925/9*x^5)) :
    0 < b 0 ∧ (((5/6:ℚ) = 5/3 ∧ 5/3*a 0 ≤ k*a 1 ∧ 7/4*a 1 ≤ k*a 2 ∧
      2*a 2 ≤ k*a 3 ∧ 9/4*a 3 ≤ k*a 4) ∨
  ((5/6:ℚ) = 5/6 ∧ 5/6*a 0 ≤ k*a 1 ∧ 7/6*a 1 ≤ k*a 2 ∧ 3/2*a 2 ≤ k*a 3)) ∧ (((5/3:ℚ) = 5/3 ∧ 5/3*b 0 ≤ k*b 1 ∧ 7/4*b 1 ≤ k*b 2 ∧
      2*b 2 ≤ k*b 3 ∧ 9/4*b 3 ≤ k*b 4) ∨
  ((5/3:ℚ) = 5/6 ∧ 5/6*b 0 ≤ k*b 1 ∧ 7/6*b 1 ≤ k*b 2 ∧ 3/2*b 2 ≤ k*b 3)) ∧ (((5/3:ℚ) = 5/3 ∧ 5/3*(b-a) 0 ≤ k*(b-a) 1 ∧ 7/4*(b-a) 1 ≤ k*(b-a) 2 ∧
      2*(b-a) 2 ≤ k*(b-a) 3 ∧ 9/4*(b-a) 3 ≤ k*(b-a) 4) ∨
  ((5/3:ℚ) = 5/6 ∧ 5/6*(b-a) 0 ≤ k*(b-a) 1 ∧ 7/6*(b-a) 1 ≤ k*(b-a) 2 ∧ 3/2*(b-a) 2 ≤ k*(b-a) 3)) := by
  have hl : (6:ℚ) ≤ k := by rcases hk with h|h <;> linarith
  obtain ⟨a1,a2,a3,a4,a5⟩ := ha
  obtain ⟨b1,b2,b3,b4,b5⟩ := hb
  have c1 : (k:ℚ)*(k-1) * (b-a) 0 = 0 := by
    rw [Pi.sub_apply,mul_sub,b1,a1]
    ring
  have c2 : (k:ℚ)*(k-1)*(k-1)*(k-1) * (b-a) 1 = 10 + 25/3*x + 5/3*x^2 := by
    rw [Pi.sub_apply,mul_sub,b2,a2]
    ring
  have c3 : (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1) * (b-a) 2 = 536/3 + 1760/9*x + 206/3*x^2 + 70/9*x^3 := by
    rw [Pi.sub_apply,mul_sub,b3,a3]
    ring
  have c4 : (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1) * (b-a) 3 = 1920 + 3154*x + 1825*x^2 + 434*x^3 + 35*x^4 := by
    rw [Pi.sub_apply,mul_sub,b4,a4]
    ring
  have c5 : (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1)*(k-4)*(k-1) * (b-a) 4 = 48320/3 + 354800/9*x + 317440/9*x^2 + 14460*x^3 + 24080/9*x^4 + 1540/9*x^5 := by
    rw [Pi.sub_apply,mul_sub,b5,a5]
    ring
  have p : 0 < (k:ℚ) := by linarith
  have p1 : 0 < (k:ℚ)-1 := by linarith
  have p2 : 0 < (k:ℚ)-2 := by linarith
  have p3 : 0 < (k:ℚ)-3 := by linarith
  have p4 : 0 < (k:ℚ)-4 := by linarith
  refine ⟨?_,Or.inr ⟨rfl,?_,?_,?_⟩,Or.inl ⟨rfl,?_,?_,?_,?_⟩,Or.inl ⟨rfl,?_,?_,?_,?_⟩⟩
  · exact pos_of_mul_pos_right (by rw [b1]; positivity) (show 0 < (k:ℚ)*(k-1) by positivity).le
  · exact next_ratio (show 0 < (k:ℚ)*(k-1) by positivity) a1 (j:=1) (y:=a 1)
      a2 (by linarith) (by linarith) (check_a1 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1) by positivity) a2 (j:=2) (y:=a 2)
      a3 (by linarith) (by linarith) (check_a2 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1) by positivity) a3 (j:=3) (y:=a 3)
      a4 (by linarith) (by linarith) (check_a3 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1) by positivity) b1 (j:=1) (y:=b 1)
      b2 (by linarith) (by linarith) (check_b1 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1) by positivity) b2 (j:=2) (y:=b 2)
      b3 (by linarith) (by linarith) (check_b2 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1) by positivity) b3 (j:=3) (y:=b 3)
      b4 (by linarith) (by linarith) (check_b3 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1) by positivity) b4 (j:=4) (y:=b 4)
      b5 (by linarith) (by linarith) (check_b4 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1) by positivity) c1 (j:=1) (y:=(b-a) 1)
      c2 (by linarith) (by linarith) (check_c1 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1) by positivity) c2 (j:=2) (y:=(b-a) 2)
      c3 (by linarith) (by linarith) (check_c2 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1) by positivity) c3 (j:=3) (y:=(b-a) 3)
      c4 (by linarith) (by linarith) (check_c3 hx hk)
  · exact next_ratio (show 0 < (k:ℚ)*(k-1)*(k-1)*(k-1)*(k-2)*(k-1)*(k-3)*(k-1) by positivity) c4 (j:=4) (y:=(b-a) 4)
      c5 (by linarith) (by linarith) (check_c4 hx hk)


/-- Finite inequality checks on pairs of central rows, 6 ≤ k ≤ 127. -/
def H1 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, (P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
    (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
    C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
      (X + C (n : ℚ)) * taylor 1 (P j n))) →
    ∀ k : ℕ, 6 ≤ k → k < 128 →
      (∃ (A B W : ℕ → ℚ) (L δ : ℚ), 0 < L ∧ 0 < δ ∧
        (∀ i ≤ k, 0 < A i ∧ 0 < W i ∧ (P (k/2) k).coeff (k-i) = W i * A i ∧
      (P (k/2-1) k).coeff (k-i) = L * W i * (A i - δ*B i)) ∧
    (∀ i : ℕ, 2 ≤ i → i + 2 ≤ k → 0 ≤ B i ∧ B i < A i ∧ B i < B (i+1) ∧
      ∃ t : ℚ, 2*(A (i+2)-A (i+1)) < t*A (i+1) ∧ (0 ≤ B (i+1) - B i ∧
      t * (B (i+1) - B i) ≤ B (i+2) - 2 * B (i+1) + B i) ∧ (0 ≤ (B-A) (i+1) - (B-A) i ∧
      t * ((B-A) (i+1) - (B-A) i) ≤ (B-A) (i+2) - 2 * (B-A) (i+1) + (B-A) i)))

/-- Nonnegative Newton expansions and five initial identities. -/
def H2 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, (P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
    (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
    C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
      (X + C (n : ℚ)) * taylor 1 (P j n))) →
    ∀ k : ℕ, 128 ≤ k →
    let m := k/2
    let R := fun (j i : ℕ) => (P j k).coeff (k-i) /
      ((P j k).coeff k * (k.choose i:ℚ) * ((k:ℚ)-1)^i)
    let δ : ℚ := 2*(2+(k%2 : ℕ))/(3*(m:ℚ))
    let A := R m
    let B := fun i => (A i - R (m-1) i)/δ
    let x := (m:ℚ)-3
    let D1 := (k:ℚ)*(k-1)
    let D2 := D1*((k:ℚ)-1)*(k-1)
    let D3 := D2*((k:ℚ)-2)*(k-1)
    let D4 := D3*((k:ℚ)-3)*(k-1)
    let D5 := D4*((k:ℚ)-4)*(k-1)
    ∃ a b : ℕ → ℚ,
      (∀ i ≤ k, A i = A 0 + ∑ j ∈ range k, a j * (i.choose (j+1) : ℚ)) ∧
      (∀ i ≤ k, B i = B 0 + ∑ j ∈ range k, b j * (i.choose (j+1) : ℚ)) ∧
      (∀ j < k, 0 ≤ a j) ∧ (∀ j < k, a j ≤ b j) ∧
      (D1 * a 0 = 3 + 1*x ∧
       D2 * a 1 = 22 + 37/3*x + 5/3*x^2 ∧
       D3 * a 2 = 466/3 + 1375/9*x + 136/3*x^2 + 35/9*x^3 ∧
       D4 * a 3 = 1248 + 1782*x + 2689/3*x^2 + 182*x^3 + 35/3*x^4 ∧
       D5 * a 4 = 24160/3 + 163330/9*x + 130615/9*x^2 + 46765/9*x^3 + 7385/9*x^4 + 385/9*x^5) ∧
      (D1 * b 0 = 3 + 1*x ∧
       D2 * b 1 = 32 + 62/3*x + 10/3*x^2 ∧
       D3 * b 2 = 334 + 1045/3*x + 114*x^2 + 35/3*x^3 ∧
       D4 * b 3 = 3168 + 4936*x + 8164/3*x^2 + 616*x^3 + 140/3*x^4 ∧
       D5 * b 4 = 24160 + 57570*x + 448055/9*x^2 + 176905/9*x^3 + 31465/9*x^4 + 1925/9*x^5)

/-- Two inequalities at the constant and linear coefficients only. -/
def H3 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, (P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
    (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
    C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
      (X + C (n : ℚ)) * taylor 1 (P j n))) →
    ∀ k : ℕ, 128 ≤ k →
    let m := k/2
    let R := fun (j i : ℕ) => (P j k).coeff (k-i) /
      ((P j k).coeff k * (k.choose i:ℚ) * ((k:ℚ)-1)^i)
    let δ : ℚ := 2*(2+(k%2 : ℕ))/(3*(m:ℚ))
    let A := R m
    let B := fun i => (A i - R (m-1) i)/δ
    (k:ℚ) * (A k - A (k-1)) < 5/6 * A (k-1) ∧ B k < A k

lemma leading {P : ℕ → ℕ → Polynomial ℚ} (h : (P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
    (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
    C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
      (X + C (n : ℚ)) * taylor 1 (P j n)))) (j k : ℕ) (hj : 2*j ≤ k) :
    0 < (P j k).coeff k := by
  have he := OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1.top4_formula
    P h.1 h.2.1 h.2.2 j k hj
  rw [he.2.1]
  exact div_pos (OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1.ballot_pos k j hj) (by positivity)


set_option maxHeartbeats 1000000 in
lemma large (h2 : H2) (h3 : H3) (P : ℕ → ℕ → Polynomial ℚ)
    (pt : (P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
    (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
    C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
      (X + C (n : ℚ)) * taylor 1 (P j n)))) (k : ℕ) (hk : 128 ≤ k) :
    (∃ (A B W : ℕ → ℚ) (L δ : ℚ), 0 < L ∧ 0 < δ ∧
        (∀ i ≤ k, 0 < A i ∧ 0 < W i ∧ (P (k/2) k).coeff (k-i) = W i * A i ∧
      (P (k/2-1) k).coeff (k-i) = L * W i * (A i - δ*B i)) ∧
    (∀ i : ℕ, 2 ≤ i → i + 2 ≤ k → 0 ≤ B i ∧ B i < A i ∧ B i < B (i+1) ∧
      ∃ t : ℚ, 2*(A (i+2)-A (i+1)) < t*A (i+1) ∧ (0 ≤ B (i+1) - B i ∧
      t * (B (i+1) - B i) ≤ B (i+2) - 2 * B (i+1) + B i) ∧ (0 ≤ (B-A) (i+1) - (B-A) i ∧
      t * ((B-A) (i+1) - (B-A) i) ≤ (B-A) (i+2) - 2 * (B-A) (i+1) + (B-A) i))) := by
  let F := P (k/2-1) k
  let G := P (k/2) k
  have hf := leading pt (k/2-1) k (by omega)
  have hg := leading pt (k/2) k (by omega)
  change 0 < F.coeff k at hf
  change 0 < G.coeff k at hg
  let W := fun (D : Polynomial ℚ) (i : ℕ) => D.coeff k * (k.choose i:ℚ) * ((k:ℚ)-1)^i
  let R := fun (D : Polynomial ℚ) (i : ℕ) => D.coeff (k-i) / W D i
  let δ : ℚ := 2*(2+(k%2 : ℕ))/(3*((k/2:ℕ):ℚ))
  let A := R G
  let B := fun i => (A i - R F i)/δ
  obtain ⟨a,b,ha',hb',ha,hb,fa,fb⟩ := h2 P pt k hk
  obtain ⟨ea,eb⟩ := h3 P pt k hk
  have na := newton_of_formula (Y := A) (c := a) (k := k) ha'
  have nb := newton_of_formula (Y := B) (c := b) (k := k) hb'
  let x := ((k/2:ℕ):ℚ)-3
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ k/2 by omega))
  have he : (k:ℚ) = 2*x+6 ∨ (k:ℚ) = 2*x+7 := by
    rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with h|h
    · left; unfold x
      have : (k:ℚ) = 2*((k/2:ℕ):ℚ) := by exact_mod_cast h
      linarith
    · right; unfold x
      have : (k:ℚ) = 2*((k/2:ℕ):ℚ)+1 := by exact_mod_cast h
      linarith
  obtain ⟨b0,f1,f2,f3⟩ := fronts (a:=a) (b:=b) hx he fa fb
  have hm : 0 < ((k/2:ℕ):ℚ) := by exact_mod_cast (show 0 < k/2 by omega)
  have hd : 0 < δ := by unfold δ; positivity
  have a0 : A 0 = 1 := by simp [A,R,W,hg.ne']
  have bz : B 0 = 0 := by simp [B,R,W,hf.ne',A,hg.ne']
  refine ⟨A,B,W G,F.coeff k / G.coeff k,δ,div_pos hf hg,hd,?_,?_⟩
  · intro i hi
    have hp (j : ℕ) (hj : j ≤ k) : 0 < A j := by
      induction j with
      | zero => rw [a0]; norm_num
      | succ j ih =>
        have h := na j hj
        linarith only [h,ih (by omega),slope_nonnegative ha j]
    have pc : 0 < (k.choose i : ℚ) := by exact_mod_cast Nat.choose_pos hi
    have ps : 0 < (k:ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
    have pw : 0 < W G i := by unfold W; positivity
    refine ⟨hp i hi,pw,?_,?_⟩
    · change G.coeff (k-i) = W G i * (G.coeff (k-i) / W G i)
      field_simp
    · change F.coeff (k-i) = F.coeff k / G.coeff k * W G i * (A i - δ * B i)
      dsimp only [B]
      rw [mul_div_cancel₀ _ hd.ne',sub_sub_cancel]
      dsimp only [R,W]
      field_simp
  · exact fun i _ hi => step_bounds (by omega : 5 ≤ k) na nb ha hb bz b0 ea eb f1 f2 f3 i hi

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  apply of_window
  intro P h0 hb hl n j hn hmid
  have pt : (P 0 0 = 1 ∧
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
    (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) ∧
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
    C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
      (X + C (n : ℚ)) * taylor 1 (P j n))) := ⟨h0,hb,hl⟩
  have j1 : j+1 = (n+1)/2 := by omega
  have j0 : j = (n+1)/2-1 := by omega
  rw [j1,j0]
  by_cases hsmall : n+1 < 128
  · exact h1 P pt (n+1) (by omega) hsmall
  exact large h2 h3 P pt (n+1) (by omega)

end OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1_H2_R1

