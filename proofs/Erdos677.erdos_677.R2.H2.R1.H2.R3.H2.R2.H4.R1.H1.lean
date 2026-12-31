import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R1

-- Credit: @KoukiHama
-- Reuses the auxiliary polynomial argument in PR 414713 for arbitrarily
-- large centers. Only the second construction is required here.

/-!
# Auxiliary height estimates for the two ranges of the length-seven reduction

Use a truncated-product argument as in Wang (equations 45–47, 54–55, and
the discussion of the central gcd in the proof of Theorem G).
https://github.com/Ethan-prog-netizen/erdos-677-partial-results-2026-12/blob/d99f88b116363d7368f333fd7855248c8886ad88/ep677/Erdos_677_Partial_Results.tex

Write the multiplier in reverse exponents. A pigeonhole count kills the
interior coefficients of its product with a F(Y) - b F(X). The remaining
edges give Y^N R = X^N U. To prove nonvanishing without a large resultant,
take the first nonzero reverse diagonal. Its seven leading coefficients
give a twisted cyclic matrix. We prove nonsingularity using p-adic
valuations. The adjugate then supplies a quantitative lower bound,
incompatible with the error from the lower terms if R were zero.

All exponents, coefficient counts, and bounds are checked in this file.
No external numerical input or continued fraction estimate is used.
-/

namespace LtsHeight
open Finset Matrix

/- A twisted cyclic matrix for the degree seven leading form. A prime
   with exponent one or two in b certifies that it is nonsingular. -/
def slot (k j : Fin 7) : Fin 7 :=
  ⟨if k.val ≤ j.val then j.val - k.val else j.val + 7 - k.val, by split <;> omega⟩

def rot (a b : ℤ) (C : Fin 7 → ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun k j => (if k.val ≤ j.val then b else a) * C (slot k j)

theorem slot_surj (i j : Fin 7) : ∃ k, slot k j = i := by
  let k : Fin 7 := ⟨if i.val ≤ j.val then j.val-i.val else j.val+7-i.val, by split <;> omega⟩
  refine ⟨k, Fin.ext ?_⟩
  simp only [slot, k]
  split_ifs <;> omega

theorem leastWt (C : Fin 7 → ℤ) (h : C ≠ 0) (w : Fin 7 → ℕ) :
    ∃ i, C i ≠ 0 ∧ ∀ j, C j ≠ 0 → w i ≤ w j := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp h
  change C l ≠ 0 at hl
  let s := univ.filter fun i => C i ≠ 0
  obtain ⟨i,hi,hw⟩ := exists_min_image s w ⟨l, mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => hw j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem singleMin {p : ℕ} [Fact p.Prime] (v : Fin 7 → ℤ) (j : Fin 7)
    (hj : v j ≠ 0)
    (hh : ∀ i, i ≠ j → v i ≠ 0 → padicValInt p (v j) < padicValInt p (v i)) :
    ∑ i, v i ≠ 0 := by
  intro eq
  let D := (p:ℤ) ^ (padicValInt p (v j) + 1)
  have hd : D ∣ (∑ i ∈ univ.erase j, v i) := by
    refine Finset.dvd_sum fun i hi => ?_
    unfold D
    rw [padicValInt_dvd_iff]
    by_cases he : v i = 0
    · exact Or.inl he
    · exact Or.inr (hh i (mem_erase.mp hi).1 he)
  have hz : D ∣ v j := by
    have hf := sum_erase_add _ v (mem_univ j)
    rw [eq] at hf
    apply (dvd_add_right hd).mp
    rw [hf]
    exact dvd_zero D
  exact (Nat.not_succ_le_self _) (((padicValInt_dvd_iff _ _).mp hz).resolve_left hj)

def wc (p t : ℕ) (C : Fin 7 → ℤ) (i : Fin 7) :=
  7 * padicValInt p (C i) + t * (6-i.val)

def wz (p t : ℕ) (z : Fin 7 → ℤ) (j : Fin 7) :=
  7 * padicValInt p (z j) + t * j.val

theorem rot_term {p t : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (va : padicValInt p a = 0) (vb : padicValInt p b = t)
    (ht : t = 1 ∨ t = 2)
    {C z : Fin 7 → ℤ} (k j : Fin 7) (hc : C (slot k j) ≠ 0) (hz : z j ≠ 0) :
    7*padicValInt p (rot a b C k j * z j) + t * k.val =
      wc p t C (slot k j) + wz p t z j + t := by
  simp only [rot, Matrix.of_apply, wc, wz]
  have hw : (if k.val ≤ j.val then b else a) ≠ 0 := by split <;> assumption
  rw [padicValInt.mul (mul_ne_zero hw hc) hz, padicValInt.mul hw hc]
  have ix : (slot k j).val = (if k.val ≤ j.val then j.val-k.val else j.val+7-k.val) := rfl
  split_ifs at * <;> rcases ht with rfl|rfl <;> omega

set_option maxHeartbeats 1000000 in
theorem rot_regular {p t : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (va : padicValInt p a = 0) (vb : padicValInt p b = t)
    (ht : t = 1 ∨ t = 2)
    {C : Fin 7 → ℤ} (hc : C ≠ 0) : (rot a b C).det ≠ 0 := by
  intro hd
  obtain ⟨z,hz,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi,hmin⟩ := leastWt C hc (wc p t C)
  obtain ⟨j,hj,hmin'⟩ := leastWt z hz (wz p t z)
  obtain ⟨k,hk⟩ := slot_surj i j
  subst i
  have hav : ∀ l, rot a b C k l * z l ≠ 0 ↔ C (slot k l) ≠ 0 ∧ z l ≠ 0 := by
    intro l
    simp only [rot, Matrix.of_apply, mul_ne_zero_iff]
    split <;> simp [ha,hb]
  have hn := singleMin (p:=p) (fun l => rot a b C k l * z l) j ((hav j).mpr ⟨hi,hj⟩)
  refine hn ?_ (congrFun he k)
  intro l hlj hne
  obtain ⟨hu,hv⟩ := (hav l).mp hne
  have hlt : wz p t z j < wz p t z l := by
    apply lt_of_le_of_ne (hmin' l hv)
    unfold wz
    rcases ht with rfl | rfl <;> omega
  have e1 := rot_term ha hb va vb ht k j hi hj
  have e2 := rot_term ha hb va vb ht k l hu hv
  have e3 := hmin (slot k l) hu
  omega

end LtsHeight

namespace LtsHeight
open Finset Matrix

theorem sumBound {α : Type} (s : Finset α) (f : α → ℤ) (B : ℤ)
    (hb : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ (s.card:ℤ)*B := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, B := Finset.sum_le_sum hb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem detBound (A : Matrix (Fin 6) (Fin 6) ℤ)
    {B : ℤ} (h : ∀ i j, |A i j| ≤ B) : |A.det| ≤ 720*B^6 := by
  rw [Matrix.det_apply']
  have hprod (σ : Equiv.Perm (Fin 6)) : |∏ i, A (σ i) i| ≤ B^6 := by
    rw [abs_prod]
    calc
      _ ≤ ∏ _ : Fin 6, B := Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h _ _)
      _ = _ := by simp
  have cnt : ((Finset.univ : Finset (Equiv.Perm (Fin 6))).card:ℤ) = 720 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [← cnt]
  apply sumBound
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using hprod σ

theorem adjBound (A : Matrix (Fin 7) (Fin 7) ℤ)
    {B : ℤ} (h : ∀ i j, |A i j| ≤ B) (i j : Fin 7) :
    |A.adjugate i j| ≤ 720*B^6 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow]
  simpa using detBound (A.submatrix j.succAbove i.succAbove) (fun _ _ => h _ _)

theorem matrixLower (A : Matrix (Fin 7) (Fin 7) ℤ) (z : Fin 7 → ℤ)
    {B W : ℤ} (ha : ∀ i j, |A i j| ≤ B) (hd : A.det ≠ 0)
    (hz : ∀ i, |(A *ᵥ z) i| ≤ W) : z 0 ≤ 7*(720*B^6*W) := by
  have eq : (A.adjugate *ᵥ (A *ᵥ z)) 0 = A.det * z 0 := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  calc
    _ ≤ |z 0| := le_abs_self _
    _ ≤ |A.det| * |z 0| :=
      le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr hd; omega)
    _ = |(A.adjugate *ᵥ (A *ᵥ z)) 0| := by rw [eq, abs_mul]
    _ ≤ _ := by
      rw [mulVec, dotProduct]
      have hcard : ((univ : Finset (Fin 7)).card : ℤ) = 7 := by simp
      conv_rhs => lhs; rw [← hcard]
      refine sumBound _ _ _ (fun i hi => ?_)
      rw [abs_mul]
      exact mul_le_mul (adjBound _ ha _ _) (hz i) (abs_nonneg _) (by positivity)

end LtsHeight

namespace LtsHeight
open Finset Matrix

def mon (x y : ℤ) (j : Fin 7) := x^j.val*y^(6-j.val)

theorem rot_zero (a b x y : ℤ) (C : Fin 7 → ℤ) :
    (rot a b C *ᵥ mon x y) 0 = b * (∑ j, C j * mon x y j) := by
  simp only [mulVec, dotProduct, rot, Matrix.of_apply, Fin.val_zero, Nat.zero_le, if_true,
    mul_sum, mul_assoc]
  apply sum_congr rfl
  intro j _
  have e : slot 0 j = j := by ext; simp [slot]
  rw [e]

set_option maxHeartbeats 1800000 in
theorem rot_next (a b x y : ℤ) (C : Fin 7 → ℤ) (k : Fin 6) :
    y * (rot a b C *ᵥ mon x y) k.succ =
      x * (rot a b C *ᵥ mon x y) k.castSucc +
        (a*y^7-b*x^7)*C ⟨6-k.val,by omega⟩ := by
  have eq (j : Fin 6) : rot a b C k.succ j.succ = rot a b C k.castSucc j.castSucc := by
    have hs : slot k.succ j.succ = slot k.castSucc j.castSucc := by
      apply Fin.ext
      simp only [slot,Fin.val_succ,Fin.val_castSucc]
      split_ifs <;> omega
    simp only [rot, Matrix.of_apply, hs, Fin.val_succ, Fin.val_castSucc, Nat.add_le_add_iff_right]
  have h₁ : rot a b C k.succ 0 = a * C ⟨6-k.val, by omega⟩ := by
    have hsl : slot k.succ 0 = ⟨6-k.val, by omega⟩ := by
      apply Fin.ext
      simp only [slot,Fin.val_succ,Fin.val_zero]
      split_ifs <;> omega
    simp [rot,hsl]
  have h₂ : rot a b C k.castSucc (Fin.last 6) = b * C ⟨6-k.val, by omega⟩ := by
    have hsl : slot k.castSucc (Fin.last 6) = ⟨6-k.val,by omega⟩ := by
      apply Fin.ext
      simp only [slot,Fin.val_castSucc,Fin.val_last]
      split_ifs <;> omega
    simp only [rot, Matrix.of_apply,hsl,Fin.val_last,Fin.val_castSucc,if_pos (by omega : k.val ≤ 6)]
  have mid (j : Fin 6) : y * (rot a b C k.succ j.succ * mon x y j.succ) =
      x * (rot a b C k.castSucc j.castSucc * mon x y j.castSucc) := by
    rw [eq]
    simp only [mon, Fin.val_succ, Fin.val_castSucc]
    rw [show 6-j.val=6-(j.val+1)+1 by omega, pow_succ x, pow_succ y]
    ring
  change y * (∑ j, rot a b C k.succ j * mon x y j) =
    x * (∑ j, rot a b C k.castSucc j * mon x y j) + _
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => rot a b C k.castSucc j * mon x y j),
      h₁,h₂, mul_add,mul_add, Finset.mul_sum, Finset.mul_sum]
  simp_rw [mid]
  rw [show mon x y 0 = y^6 by simp [mon], show mon x y (Fin.last 6) = x^6 by simp [mon]]
  ring

theorem rot_control {a b x y B L E : ℤ} (hx : 0 < x) (hy : x ≤ y)
    (_hB : 0 ≤ B) (_hL : 0 ≤ L) (hE : 0 ≤ E) {C : Fin 7 → ℤ}
    (hc : ∀ j, |C j| ≤ B) (he : |a*y^7-b*x^7| ≤ E * y)
    (hp : |b * (∑ j, C j * mon x y j)| ≤ L) :
    ∀ k, |(rot a b C *ᵥ mon x y) k| ≤ L + (k.val:ℤ)*E*B := by
  intro k
  induction k using Fin.induction with
  | zero => simpa only [rot_zero, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] using hp
  | succ i ih =>
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le hx hy)
    calc
      _ = |y * (rot a b C *ᵥ mon x y) i.succ| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hx hy)]
      _ ≤ |x * (rot a b C *ᵥ mon x y) i.castSucc| + |(a*y^7-b*x^7) * C ⟨6-i.val,by omega⟩| := by
        rw [rot_next]; exact abs_add_le _ _
      _ ≤ y * (L + ((i.castSucc.val:ℕ):ℤ)*E*B) + (E*y)*B := by
        rw [abs_mul, abs_mul, abs_of_pos hx]
        exact add_le_add (mul_le_mul hy ih (abs_nonneg _) (by omega))
          (mul_le_mul he (hc _) (abs_nonneg _) (mul_nonneg hE (by omega)))
      _ = _ := by simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

end LtsHeight

namespace LtsHeight
open Finset

/- Reverse exponents: the pair (i,j) stands for X^(N-1-i) Y^(N-1-j). -/
def tri (N : ℕ) : Finset (ℕ × ℕ) := (range N).biUnion fun i => antidiagonal i

theorem mem_tri {N i j : ℕ} : (i,j) ∈ tri N ↔ i+j < N := by
  simp [tri]

theorem tri_size (N : ℕ) : (tri N).card = N*(N+1)/2 := by
  have he : (tri N).card = ∑ i ∈ range N, (i+1) := by
    unfold tri
    rw [card_biUnion]
    · exact sum_congr rfl (fun i _ => Finset.Nat.card_antidiagonal i)
    intro i _ j _ h
    rw [Function.onFun, disjoint_left]
    rintro ⟨u,v⟩ hi hj
    exact h ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  rw [he]
  clear he
  have hx : 2*(∑ i ∈ range N, (i+1)) = N*(N+1) := by
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
  omega

def band (N L : ℕ) : Finset (ℕ × ℕ) := tri N \ tri L

theorem mem_band {N L i j : ℕ} : (i,j) ∈ band N L ↔ L ≤ i+j ∧ i+j < N := by
  simp [band, mem_tri, and_comm]

theorem card_band {N L : ℕ} (h : L ≤ N) :
    (band N L).card = N*(N+1)/2 - L*(L+1)/2 := by
  have hs : tri L ⊆ tri N := by
    rintro ⟨i,j⟩ h'
    exact mem_tri.mpr (lt_of_lt_of_le (mem_tri.mp h') h)
  rw [band, card_sdiff_of_subset hs, tri_size, tri_size]

abbrev Table := ℕ → ℕ → ℤ

def sh (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  f (i+7) - 14 * f (i+5) + 49 * f (i+3) - 36 * f (i+1)

def row (a b : ℤ) (T : Table) (i j : ℕ) : ℤ :=
  a * sh (T i) j - b * sh (fun u => T u j) i

theorem sh_bound {f : ℕ → ℤ} {B : ℤ} (h : ∀ j, |f j| ≤ B) (i : ℕ) :
    |sh f i| ≤ 100 * B := by
  have e1 := abs_le.mp (h (i+1))
  have e3 := abs_le.mp (h (i+3))
  have e5 := abs_le.mp (h (i+5))
  have e7 := abs_le.mp (h (i+7))
  unfold sh
  apply abs_le.mpr
  constructor <;> omega

theorem row_bound {a b B : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 61)
    {T : Table} (hT : ∀ i j, |T i j| ≤ B) (i j : ℕ) :
    |row a b T i j| ≤ 6100 * B := by
  have hB := (abs_nonneg _).trans (hT 0 0)
  unfold row
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ a*(100*B) + b*(100*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sh_bound (hT i) j) ha.le)
        (mul_le_mul_of_nonneg_left (sh_bound (fun u => hT u j) i) hb.le)
    _ ≤ 6100 * B := by nlinarith [mul_le_mul_of_nonneg_right hab hB]

def digit (r : ℤ) (d : ℕ) : ℕ := (r+6100*(2:ℤ)^d).toNat

theorem digit_lt {d : ℕ} {r : ℤ} (h : |r| ≤ 6100 * 2^d) :
    digit r d < 2^(d+14) := by
  rw [pow_add]
  have hc : ((2:ℤ)^d:ℤ) = (↑((2:ℕ)^d) : ℤ) := by norm_cast
  rw [hc] at h
  have hlim := (le_abs_self r).trans h
  have hp : 0 < (2:ℕ)^d := by positivity
  unfold digit
  rw [hc]
  norm_num
  omega

end LtsHeight

namespace LtsHeight
open Finset

def extendT {N L B : ℕ} (u : ↥(band N L) → Fin (B+1)) : Table :=
  fun i j => if h : (i,j) ∈ band N L then (u ⟨(i,j),h⟩).val else 0

theorem extend_bounds {N L B : ℕ} (u : ↥(band N L) → Fin (B+1)) (i j : ℕ) :
    0 ≤ extendT u i j ∧ extendT u i j ≤ (B:ℤ) := by
  unfold extendT
  split
  · rename_i h
    have h' := (u ⟨(i,j),h⟩).isLt
    omega
  · omega

theorem tall {n m d : ℕ} (hm : 0 < m) (hs : (d+14)*n ≤ d*m) :
    (2^(d+14):ℕ)^n < (2^d+1)^m := by
  calc
    _ = (2:ℕ)^((d+14)*n) := (pow_mul _ _ _).symm
    _ ≤ 2^(d*m) := Nat.pow_le_pow_right (by decide) hs
    _ = (2^d)^m := pow_mul _ _ _
    _ < (2^d+1)^m := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hm.ne'

def matrixCode {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 61)
    (N s d : ℕ) (u : ↥(band N (s+5)) → Fin (2^d+1))
    (r : ↥(band (N-1) (s-2))) : Fin (2^(d+14)) :=
  ⟨digit (row a b (extendT u) r.val.1 r.val.2) d, digit_lt (row_bound ha hb hab (by
      intro i j
      obtain ⟨h₀,h₁⟩ := extend_bounds u i j
      rw [abs_of_nonneg h₀]
      exact_mod_cast h₁) _ _)⟩

theorem row_sub (a b : ℤ) (T S : Table) (i j : ℕ) :
    row a b (fun x y => T x y - S x y) i j = row a b T i j - row a b S i j := by
  unfold row sh
  ring

structure Good (a b : ℤ) (N s d : ℕ) (T : Table) : Prop where
  small : ∀ i j, |T i j| ≤ 2^d
  supp : ∀ i j, T i j ≠ 0 → s+5 ≤ i+j ∧ i+j < N
  nonzero : ∃ i j, T i j ≠ 0
  vanish : ∀ i j, row a b T i j = 0

set_option maxHeartbeats 1500000 in
theorem kernel_exists {N s d : ℕ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 61)
    (hn : 0 < (band N (s+5)).card)
    (hs : (d+14)*(band (N-1) (s-2)).card ≤ d*(band N (s+5)).card) :
    ∃ T, Good a b N s d T := by
  obtain ⟨u,v,huv,heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (matrixCode ha hb hab N s d) (by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact tall hn hs)
  let T : Table := fun i j => extendT u i j - extendT v i j
  have hsupp (i j : ℕ) (h : T i j ≠ 0) : s+5 ≤ i+j ∧ i+j < N := by
    by_contra hm
    have hw := mt mem_band.mp hm
    simp only [T, extendT, dif_neg hw, sub_self, ne_eq, not_true_eq_false] at h
  refine ⟨T, ?_, hsupp, ?_, ?_⟩
  · intro i j
    obtain ⟨hu,hu'⟩ := extend_bounds u i j
    obtain ⟨hv,hv'⟩ := extend_bounds v i j
    have ec : ((↑((2:ℕ)^d)):ℤ) = 2^d := by norm_cast
    change |extendT u i j - extendT v i j| ≤ _
    rw [← ec,abs_le]
    omega
  · obtain ⟨⟨⟨i,j⟩,h⟩,hne⟩ := Function.ne_iff.mp huv
    refine ⟨i,j,?_⟩
    simp only [T, extendT, dif_pos h, ne_eq, sub_eq_zero, Nat.cast_inj]
    exact fun h' => hne (Fin.ext h')
  · intro i j
    by_cases hm : (i,j) ∈ band (N-1) (s-2)
    · have hh := congrArg Fin.val (congrFun heq ⟨(i,j), hm⟩)
      change digit (row a b (extendT u) i j) d = digit (row a b (extendT v) i j) d at hh
      have lim (w : ↥(band N (s+5)) → Fin (2^d+1)) :
          |row a b (extendT w) i j| ≤ 6100 * 2^d := by
        refine row_bound ha hb hab ?_ i j
        intro x y
        obtain ⟨hw,hw'⟩ := extend_bounds w x y
        rw [abs_of_nonneg hw]
        exact_mod_cast hw'
      have l₁ := (abs_le.mp (lim u)).1
      have l₂ := (abs_le.mp (lim v)).1
      unfold T
      rw [row_sub]
      unfold digit at hh
      omega
    · rw [mem_band] at hm
      have hx (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 7) : T (i+k) j = 0 := by
        by_contra h; have := hsupp _ _ h; omega
      have hy (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 7) : T i (j+k) = 0 := by
        by_contra h; have := hsupp _ _ h; omega
      simp [row, sh, hx 1, hx 3, hx 5, hx 7, hy 1, hy 3, hy 5, hy 7]

end LtsHeight

namespace LtsHeight
open Finset

def valRow (N : ℕ) (f : ℕ → ℤ) (x : ℤ) : ℤ :=
  ∑ i ∈ range N, f i * x^(N-1-i)

def pol (x : ℤ) := x^7 - 14*x^5 + 49*x^3 - 36*x

def smulRow (N : ℕ) (T : Table) (x y : ℤ) :=
  ∑ i ∈ range N, valRow N (T i) y * x^(N-1-i)

def flipT (T : Table) : Table := fun i j => T j i

def cut (N r : ℕ) (T : Table) (x y : ℤ) : ℤ :=
  ∑ i ∈ range N, valRow r (T i) y * x^(N-1-i)

def part (N : ℕ) (T : Table) (x y : ℤ) : ℤ :=
  cut N 7 T x y - 14 * cut N 5 T x y + 49 * cut N 3 T x y - 36 * cut N 1 T x y

def stepT (T : Table) : Table := fun i j => sh (T i) j

theorem valRow_end (N : ℕ) (f : ℕ → ℤ) (x : ℤ) :
    valRow (N+1) f x = x * valRow N f x + f N := by
  unfold valRow
  rw [sum_range_succ, mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [show N-i=N-1-i+1 by omega,pow_succ]
  ring

theorem valRow_step (N : ℕ) (f : ℕ → ℤ) (x : ℤ) (h : f N = 0) :
    x * valRow N f x = x^N * f 0 + valRow N (fun i => f (i+1)) x := by
  have hs := valRow_end N f x
  rw [h,add_zero] at hs
  rw [← hs]
  unfold valRow
  rw [sum_range_succ', add_comm]
  congr 1
  · simp [mul_comm]
  · refine sum_congr rfl ?_
    intro i _
    rw [show N+1-1-(i+1)=N-1-i by omega]

theorem split_row (N r : ℕ) (f : ℕ → ℤ) (y : ℤ) (h : ∀ i, N ≤ i → f i = 0) :
    y^r * valRow N f y =
      y^N * valRow r f y + valRow N (fun i => f (i+r)) y := by
  induction r with
  | zero => simp [valRow]
  | succ r ih =>
    have hw := valRow_step N (fun i => f (i+r)) y (h _ (by omega))
    simp only [Nat.add_assoc, Nat.add_comm 1] at hw
    rw [pow_succ',mul_assoc,ih,valRow_end,mul_add,hw]
    ring

theorem split_pol (N : ℕ) (f : ℕ → ℤ) (y : ℤ) (h : ∀ i, N ≤ i → f i = 0) :
    pol y * valRow N f y =
      y^N * (valRow 7 f y - 14*valRow 5 f y + 49*valRow 3 f y - 36*valRow 1 f y) +
      valRow N (sh f) y := by
  have hh : valRow N (sh f) y =
      valRow N (fun i => f (i+7)) y - 14 * valRow N (fun i => f (i+5)) y +
      49 * valRow N (fun i => f (i+3)) y - 36 * valRow N (fun i => f (i+1)) y := by
    simp only [valRow, sh, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have h1 := split_row N 1 f y h
  rw [pow_one] at h1
  rw [pol,hh]
  linear_combination split_row N 7 f y h - 14 * split_row N 5 f y h +
    49 * split_row N 3 f y h - 36 * h1

theorem split_T (N : ℕ) (T : Table) (x y : ℤ) (h : ∀ i j, N ≤ j → T i j = 0) :
    pol y * smulRow N T x y =
    y^N * part N T x y + smulRow N (stepT T) x y := by
  unfold stepT
  simp only [smulRow, part, cut, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination x^(N-1-i) * split_pol N (T i) y (h i)

theorem smul_flip (N : ℕ) (T : Table) (x y : ℤ) :
    smulRow N (flipT T) y x = smulRow N T x y := by
  simp only [smulRow, valRow, flipT, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem relation {N s d : ℕ} {a b : ℤ} {T : Table} (ht : Good a b N s d T)
    (x y : ℤ) (eq : a * pol y = b * pol x) :
    y^N * (a * part N T x y) = x^N * (b * part N (flipT T) y x) := by
  have hy := split_T N T x y (by
    intro i j h; by_contra hn; have := ht.supp _ _ hn; omega)
  have hx := split_T N (flipT T) y x (by
    intro i j h; unfold flipT; by_contra hn;have := ht.supp _ _ hn; omega)
  rw [smul_flip] at hx
  have ec : a * smulRow N (stepT T) x y = b * smulRow N (stepT (flipT T)) y x := by
    rw [← smul_flip N (stepT (flipT T)) y x]
    unfold stepT flipT
    simp only [smulRow, valRow, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have e := ht.vanish i j
    unfold row at e
    linear_combination x^(N-1-i) * y^(N-1-j) * e
  linear_combination (smulRow N T x y) * eq - a * hy + b * hx - ec

end LtsHeight

namespace LtsHeight
open Finset

def lead (T : Table) (l : ℕ) (v : Fin 7) := T (l-v.val) v.val

theorem leading_row {N s d : ℕ} {a b : ℤ} (ha : 0 < a)
    {T : Table} (ht : Good a b N s d T) (hs : 1 ≤ s) :
    ∃ l, s+5 ≤ l ∧ l < N ∧ 6 ≤ l ∧
      (∀ i j, i+j < l → T i j = 0) ∧ lead T l ≠ 0 := by
  classical
  have hex : ∃ l, ∃ v, ∃ u, u+v=l ∧ T u v ≠ 0 := by
    obtain ⟨i,j,h⟩ := ht.nonzero
    exact ⟨i+j,j,i,rfl,h⟩
  let l := Nat.find hex
  have hv : ∃ v, ∃ u, u+v=l ∧ T u v ≠ 0 := Nat.find_spec hex
  let v := Nat.find hv
  obtain ⟨u,he,hn⟩ := show ∃ u, u+v=l ∧ T u v ≠ 0 from Nat.find_spec hv
  have lo (i j : ℕ) (hij : i+j < l) : T i j = 0 := by
    by_contra h
    exact Nat.find_min hex hij ⟨j,i,rfl,h⟩
  have hv7 : v < 7 := by
    by_contra! h
    let w := v - 7
    have hw : w + 7 = v := by unfold w; omega
    have vz : T (u+7) w = 0 := by
      by_contra h'
      have hwl : w < v := by omega
      exact Nat.find_min hv hwl ⟨u+7,by omega,h'⟩
    have eq := ht.vanish u w
    unfold row sh at eq
    simp only [hw, vz, lo u (w+5) (by omega), lo u (w+3) (by omega),
      lo u (w+1) (by omega), lo (u+5) w (by omega), lo (u+3) w (by omega),
      lo (u+1) w (by omega), mul_zero, sub_zero, add_zero] at eq
    exact (mul_ne_zero ha.ne' hn) eq
  have lb := ht.supp _ _ hn
  refine ⟨l,by omega,by omega,by omega,lo,?_⟩
  intro heq
  have h0 := congrFun heq ⟨v,hv7⟩
  change T (l-v) v = 0 at h0
  rw [show l-v=u by omega] at h0
  exact hn h0

theorem cut_bound {T : Table} {N r m : ℕ} {B x y : ℤ}
    (hb : 0 ≤ B) (hx : 0 < x) (hxy : x ≤ y)
    (ht : ∀ i j, |T i j| ≤ B)
    (deg : ∀ i j, i < N → j < r → T i j ≠ 0 → N-1-i+(r-1-j) ≤ m) :
    |cut N r T x y| ≤ (N:ℤ) * (r * (B * y^m)) := by
  have hy : 1 ≤ y := by omega
  have aux (i : ℕ) (hi : i ∈ range N) :
      |valRow r (T i) y * x^(N-1-i)| ≤ (r:ℤ) * (B * y^m) := by
    rw [valRow, sum_mul]
    have e := sumBound (range r) (fun j => T i j * y^(r-1-j) * x^(N-1-i)) (B*y^m)
    rw [card_range] at e
    apply e
    intro j hj
    by_cases hz : T i j = 0
    · rw [hz,zero_mul,zero_mul,abs_zero]
      exact mul_nonneg hb (pow_nonneg (by omega) _)
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hx, abs_of_pos (lt_of_lt_of_le hx hxy)]
    calc
      _ ≤ B * y^(r-1-j) * y^(N-1-i) := by
        gcongr
        exact ht i j
      _ = B * y^(N-1-i+(r-1-j)) := by rw [pow_add]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hy (deg i j (mem_range.mp hi) (mem_range.mp hj) hz)) hb
  unfold cut
  simpa only [card_range] using sumBound (range N)
    (fun i => valRow r (T i) y * x^(N-1-i)) (r * (B * y^m)) aux

theorem part_bound {N s d : ℕ} {a b x y : ℤ} (hx : 0 < x) (hxy : x ≤ y)
    {T : Table} (ht : Good a b N s d T) :
    |part N T x y| ≤ 700 * N * (2:ℤ)^d * y^(N-s) := by
  have hi (r : ℕ) (hr : r ≤ 7) :=
    cut_bound (N:=N) (r:=r) (m:=N-s) (by positivity : (0:ℤ) ≤ 2^d)
      hx hxy ht.small (by
        intro i j hin hjr h
        have := ht.supp i j h
        omega)
  have e7 := abs_le.mp (hi 7 (by decide))
  have e5 := abs_le.mp (hi 5 (by decide))
  have e3 := abs_le.mp (hi 3 (by decide))
  have e1 := abs_le.mp (hi 1 (by decide))
  have hy : 0 < y := by omega
  have hh : 0 ≤ (N:ℤ)*2^d*y^(N-s) := by positivity
  unfold part
  rw [abs_le]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at e7 e5 e3 e1
  constructor <;> linarith only [e7.1,e7.2,e5.1,e5.2,e3.1,e3.2,e1.1,e1.2,hh]

end LtsHeight

namespace LtsHeight
open Finset

def diagT (T : Table) (l : ℕ) : Table := fun i j => if i+j=l then T i j else 0
def remT (T : Table) (l : ℕ) : Table := fun i j => if i+j=l then 0 else T i j

theorem cut_add (N r l : ℕ) (T : Table) (x y : ℤ) :
    cut N r T x y = cut N r (diagT T l) x y + cut N r (remT T l) x y := by
  simp only [cut, valRow, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold diagT remT
  split <;> simp

theorem cut_lead {N l : ℕ} (hl : l < N) (h₆ : 6 ≤ l) (T : Table) (x y : ℤ) :
    cut N 7 (diagT T l) x y = x^(N-1-l)*(∑ j, lead T l j * mon x y j) := by
  simp only [cut, valRow, sum_mul]
  rw [sum_comm]
  have eq : (∑ j, lead T l j * mon x y j) =
      ∑ j ∈ range 7, T (l-j) j * (x^j*y^(6-j)) := by
    exact Fin.sum_univ_eq_sum_range (fun j => T (l-j) j * (x^j*y^(6-j))) 7
  rw [eq, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [sum_eq_single_of_mem (l-j) (mem_range.mpr (by omega))]
  · rw [diagT,if_pos (by omega), show N-1-(l-j)=N-1-l+j by omega, pow_add]
    change T (l-j) j * y^(6-j) * (x^(N-1-l) * x^j) = _
    ring
  · intro i _ h
    rw [diagT,if_neg (by omega),zero_mul,zero_mul]

set_option maxHeartbeats 700000 in
theorem head_ineq {N s d l : ℕ} {a b x y : ℤ} (hx : 0 < x) (hy : x ≤ y)
    {T : Table} (ht : Good a b N s d T) (hl : l < N) (h₆ : 6 ≤ l)
    (hlo : ∀ i j, i+j < l → T i j = 0) (hz : part N T x y = 0) :
    x^(N-1-l) * |∑ j, lead T l j * mon x y j| ≤
      700 * N * (2:ℤ)^d * y^((N-1-l)+5) := by
  have hi (r : ℕ) (hr : r ≤ 5) :=
    cut_bound (N:=N) (r:=r) (m:=(N-1-l)+5) (by positivity : (0:ℤ) ≤ 2^d)
      hx hy ht.small (by
        intro i j hin hjr h
        have : l ≤ i+j := le_of_not_gt fun h' => h (hlo i j h')
        omega)
  have hb (i j : ℕ) : |remT T l i j| ≤ 2^d := by
    unfold remT
    split
    · rw [abs_zero]; positivity
    · exact ht.small i j
  have hr := cut_bound (N:=N) (r:=7) (m:=(N-1-l)+5) (by positivity : (0:ℤ) ≤ 2^d)
    hx hy hb (by
      intro i j hin hjr h
      have : l < i+j := by
        by_contra! h'
        rcases lt_or_eq_of_le h' with h0|h0
        · exact h (by simp [remT,hlo i j h0])
        · exact h (by simp [remT,h0])
      omega)
  have hc := abs_le.mp hr
  have e5 := abs_le.mp (hi 5 (by decide))
  have e3 := abs_le.mp (hi 3 (by decide))
  have e1 := abs_le.mp (hi 1 (by decide))
  have hp : 0 < y := by omega
  have hh : 0 ≤ (N:ℤ)*2^d*y^((N-1-l)+5) := by positivity
  unfold part at hz
  rw [cut_add N 7 l,cut_lead hl h₆] at hz
  rw [← abs_of_pos (pow_pos hx (N-1-l)), ← abs_mul, abs_le]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hc e5 e3 e1
  constructor <;> linarith only [hc.1,hc.2,e5.1,e5.2,e3.1,e3.2,e1.1,e1.2,hh,hz]

theorem head_bound {N s d l : ℕ} {a b x y : ℤ} (hx : 0 < x) (hy : x ≤ y)
    (hy' : y ≤ 2*x) {T : Table} (ht : Good a b N s d T) (hl : l < N) (h₆ : 6 ≤ l)
    (hlo : ∀ i j, i+j < l → T i j = 0) (hz : part N T x y = 0) :
    |∑ j, lead T l j * mon x y j| ≤ 700 * N * (2:ℤ)^d * 2^N * y^5 := by
  have h := head_ineq hx hy ht hl h₆ hlo hz
  have hy₀ : 0 < y := by omega
  apply le_of_mul_le_mul_left _ (pow_pos hx (N-1-l))
  refine h.trans ?_
  rw [pow_add]
  have hpow : y^(N-1-l) ≤ 2^N * x^(N-1-l) := by
    calc
      _ ≤ (2*x)^(N-1-l) := pow_le_pow_left₀ hy₀.le hy' _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  calc
    _ ≤ 700*N*2^d*((2^N*x^(N-1-l))*y^5) := by gcongr
    _ = _ := by ring

end LtsHeight

namespace LtsHeight
open Matrix Finset

theorem lower_pol {x y : ℤ} (hx : 0 < x) (hy : x ≤ y) :
    |x^7-pol x| ≤ 99*y^5 := by
  have h1 : 1 ≤ x := by omega
  have h2 : x^3 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h3 : x ≤ x^5 := by simpa using (pow_le_pow_right₀ h1 (by decide : (1:ℕ) ≤ 5))
  have h4 : x^5 ≤ y^5 := pow_le_pow_left₀ hx.le hy _
  unfold pol
  rw [abs_le]
  constructor <;> linarith [pow_pos hx 3]

theorem near_pol {x y a b : ℤ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b ≤ 61) (eq : a * pol y = b * pol x) :
    |a*y^7-b*x^7| ≤ 10000*y^4*y := by
  have h0 : 0 < y := by omega
  have h₁ := lower_pol hx hy
  have h₂ := lower_pol h0 le_rfl
  have he : a*y^7-b*x^7 = a*(y^7-pol y)-b*(x^7-pol x) := by
    linear_combination eq
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have h := mul_le_mul_of_nonneg_left h₂ ha.le
  have h' := mul_le_mul_of_nonneg_left h₁ hb.le
  linarith only [h,h',mul_le_mul_of_nonneg_right hab (pow_pos h0 5).le,pow_pos h0 5]

theorem uniform {y B : ℤ} (hy : 0 < y) (hb : 0 ≤ B)
    {N : ℕ} (hn : N ≤ 8100) (i : Fin 7) :
    42000*N*B*2^N*y^5 + (i.val:ℤ)*(10000*y^4)*B ≤
      400000000*B*2^N*y^5 := by
  have hn' : (N:ℤ) ≤ 8100 := by exact_mod_cast hn
  have hi : (i.val:ℤ) ≤ 6 := by omega
  have h0 : 0 < (2:ℤ)^N := by positivity
  have he := mul_le_mul_of_nonneg_right hn' (show 0 ≤ B*2^N*y^5 by positivity)
  have he' := mul_le_mul_of_nonneg_right hi (show 0 ≤ B*y^4 by positivity)
  have hp : B*y^4 ≤ B*2^N*y^5 := by
    have h1 : 1 ≤ 2^N*y := by have := mul_pos h0 hy; omega
    calc
      _ ≤ B*y^4 * (2^N*y) := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  linarith only [he,he',hp,show 0 ≤ B*2^N*y^5 by positivity]

theorem heightBound {N d : ℕ} {y : ℤ} (hy : 0 < y)
    (h : y^6 ≤ 7*(720*(60*(2:ℤ)^d)^6*(400000000*2^d*2^N*y^5))) :
    y ≤ (2:ℤ)^(7*d+N+100) := by
  have hh : (7:ℤ)*720*60^6*400000000 ≤ 2^100 := by norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hy 5)
  rw [show y * y^5 = y^6 by ring]
  refine h.trans ?_
  rw [pow_add, pow_add, show 7*d = d*7 by omega, pow_mul]
  calc
    _ = 7*720*60^6*400000000 * (((2:ℤ)^d)^7*2^N*y^5) := by ring
    _ ≤ 2^100 * (((2:ℤ)^d)^7*2^N*y^5) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem nonvanishing {N s d : ℕ} {a b x y : ℤ} {p t : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 61)
    (va : padicValInt p a = 0) (vb : padicValInt p b = t) (ht : t = 1 ∨ t = 2)
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 2*x) (eq : a * pol y = b * pol x)
    (hn : N ≤ 8100) (hs : 1 ≤ s) (hlg : 2^(7*d+N+100) < x)
    {T : Table} (hT : Good a b N s d T) : part N T x y ≠ 0 := by
  intro hz
  obtain ⟨l,_,hl,h₆,hlo,hc⟩ := leading_row ha hT hs
  have hp := head_bound hx hy hy' hT hl h₆ hlo hz
  have h0 : 0 < y := by omega
  let C := lead T l
  have hc' (j : Fin 7) : |C j| ≤ 2^d := hT.small _ _
  have hmatrix (i j : Fin 7) : |rot a b C i j| ≤ 60 * 2^d := by
    simp only [rot, Matrix.of_apply, abs_mul]
    refine mul_le_mul ?_ (hc' _) (abs_nonneg _) (by norm_num)
    split <;> rw [abs_le] <;> omega
  have hpb : |b * (∑ j, C j * mon x y j)| ≤ 42000*N*2^d*2^N*y^5 := by
    rw [abs_mul, abs_of_pos hb]
    refine (mul_le_mul (show b ≤ 60 by omega) hp (abs_nonneg _) (by norm_num)).trans ?_
    apply le_of_eq;ring
  have hz' (i : Fin 7) : |(rot a b C *ᵥ mon x y) i| ≤
      400000000*2^d*2^N*y^5 := by
    exact (rot_control hx hy (by positivity) (by positivity) (by positivity) hc'
      (near_pol hx hy ha hb hab eq) hpb i).trans (uniform h0 (by positivity) hn i)
  have nd := rot_regular ha.ne' hb.ne' va vb ht hc
  have hh := matrixLower _ _ hmatrix nd hz'
  have h6 : y^6 ≤ 7*(720*(60*(2:ℤ)^d)^6*(400000000*2^d*2^N*y^5)) := by
    simpa only [mon, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul] using hh
  exact (not_lt_of_ge (hy.trans (heightBound h0 h6))) hlg

end LtsHeight

namespace LtsHeight
open Finset

def Regular (a b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬p ∣ a ∧ p ∣ b ∧ ¬p^3 ∣ b

theorem val_spec {a b : ℕ} (hr : Regular a b) :
    ∃ p : ℕ, p.Prime ∧ padicValInt p a = 0 ∧
      (padicValInt p b = 1 ∨ padicValInt p b = 2) := by
  obtain ⟨p,hp,ha,hb,hb'⟩ := hr
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,padicValInt.eq_zero_of_not_dvd (by exact_mod_cast ha),?_⟩
  have h1 : (p:ℤ)^1 ∣ (b:ℤ) := by rw [pow_one]; exact_mod_cast hb
  have h3 : ¬(p:ℤ)^3 ∣ (b:ℤ) := by exact_mod_cast hb'
  rw [padicValInt_dvd_iff] at h1 h3
  omega

def fn (x : ℕ) := x * (x^2 - 1) * (x^2 - 4) * (x^2 - 9)
theorem pol_eq {x : ℕ} (hx : 4 ≤ x) : (fn x : ℤ) = pol x := by
  have h : 9 ≤ x^2 := by nlinarith
  unfold fn pol
  push_cast [Nat.cast_sub (by omega : 1 ≤ x^2), Nat.cast_sub (by omega : 4 ≤ x^2),
      Nat.cast_sub h]
  ring

theorem pol_eqn {a b X Y : ℕ} (hx : 4 ≤ X) (hy : X ≤ Y)
    (h : a * fn Y = b * fn X) :
    (a:ℤ) * pol Y = (b:ℤ) * pol X := by
  rw [← pol_eq (hx.trans hy), ← pol_eq hx]
  exact_mod_cast h

theorem recover {N s c : ℕ} {X Y : ℕ} {r u : ℤ}
    (hr : r ≠ 0) (hb : |r| ≤ (2:ℤ)^c * (Y:ℤ)^(N-s))
    (he : (Y:ℤ)^N*r = (X:ℤ)^N*u) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^c * Y^(N-s) ∧ Y^N * R = X^N * U := by
  refine ⟨r.natAbs, u.natAbs, Int.natAbs_pos.mpr hr, ?_, ?_⟩
  · have hh : (r.natAbs:ℤ) ≤ 2^c*(Y:ℤ)^(N-s) := by simpa using hb
    exact_mod_cast hh
  · have hv := congrArg Int.natAbs he
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hv

theorem height_size {a : ℤ} {N s d c : ℕ} {r y : ℤ} (hy : 0 < y)
    (ha : |a| ≤ 60) (hb : 42000*N ≤ 2^c)
    (hr : |r| ≤ 700*N*(2:ℤ)^d*y^(N-s)) :
    |a*r| ≤ (2:ℤ)^(d+c)*y^(N-s) := by
  rw [abs_mul, pow_add]
  have h : 42000*(N:ℤ) ≤ 2^c := by exact_mod_cast hb
  calc
    _ ≤ 60*(700*N*2^d*y^(N-s)) := mul_le_mul ha hr (abs_nonneg _) (by norm_num)
    _ = (42000*N)*(2^d*y^(N-s)) := by ring
    _ ≤ 2^c*(2^d*y^(N-s)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem witness {N s d c L a b X Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 61) (hr : Regular a b)
    (hx : 4 ≤ X) (hy : X ≤ Y) (hy' : Y ≤ 2*X)
    (h : a * fn Y = b * fn X) (hL : 2^L ≤ X)
    (hn : N ≤ 8100) (hs : 1 ≤ s) (hd : 7*d+N+100 < L)
    (hc : 42000*N ≤ 2^c)
    (hm : 0 < (band N (s+5)).card)
    (hk : (d+14)*(band (N-1) (s-2)).card ≤ d*(band N (s+5)).card) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^(d+c) * Y^(N-s) ∧ Y^N * R = X^N * U := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hab' : (a:ℤ)+b ≤ 61 := by exact_mod_cast hab
  have hx' : (0:ℤ) < X := by omega
  have hxy : (X:ℤ) ≤ Y := by exact_mod_cast hy
  have hxy' : (Y:ℤ) ≤ 2*X := by exact_mod_cast hy'
  obtain ⟨p,hp,va,vb⟩ := val_spec hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hT⟩ := kernel_exists ha' hb' hab' hm hk
  have hbig : (2:ℤ)^(7*d+N+100) < X := by
    exact_mod_cast (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hd) hL)
  have he := pol_eqn hx hy h
  have hnz := nonvanishing ha' hb' hab' va rfl vb hx' hxy hxy' he hn hs hbig hT
  refine recover (mul_ne_zero ha'.ne' hnz) ?_ (relation hT _ _ he)
  exact height_size (lt_of_lt_of_le hx' hxy) (by rw [abs_le]; omega) hc (part_bound hx' hxy hT)

end LtsHeight

namespace LtsHeight
def rs : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]

set_option maxHeartbeats 800000 in
theorem select_prime {a b : ℕ} (h : (a,b) ∈ rs) :
    0 < a ∧ 0 < b ∧ a+b ≤ 61 ∧ Regular a b := by
  have all : ∀ q ∈ rs, 0 < q.1 ∧ 0 < q.2 ∧ q.1+q.2 ≤ 61 ∧
      ∃ p ∈ [2,3,5], Nat.Prime p ∧ ¬p ∣ q.1 ∧ p ∣ q.2 ∧ ¬p^3 ∣ q.2 := by decide
  obtain ⟨ha,hb,hab,p,_,hp⟩ := all (a,b) h
  exact ⟨ha,hb,hab,p,hp⟩

theorem adjust {N s X Y u v : ℕ} (hn : u=v)
    (h : ∃ R U : ℕ, 0 < R ∧ R ≤ 2^u * Y^(N-s) ∧ Y^N * R = X^N * U) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^v * Y^(N-s) ∧ Y^N * R = X^N * U := by
  subst v
  exact h

theorem second {a b X Y : ℕ} (h : (a,b) ∈ rs) (hx : 4 ≤ X) (hy : X ≤ Y)
    (hy' : Y ≤ 2*X) (he : a*fn Y = b*fn X) (hL : 2^220000000 ≤ X) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^29995482 * Y^(8100-1153) ∧ Y^8100 * R = X^8100 * U := by
  obtain ⟨ha,hb,hab,hr⟩ := select_prime h
  refine adjust (N:=8100) (s:=1153) (X:=X) (Y:=Y) (by decide : 29995443+39=29995482) ?_
  refine witness (L:=220000000) (N:=8100) (s:=1153) (d:=29995443) (c:=39) ha hb hab hr hx hy hy' he hL
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · rw [card_band (by decide)]; decide
  · rw [card_band (by decide),card_band (by decide)]; decide

end LtsHeight

-- Keep all large powers symbolic during the passage to a reduced fraction.
theorem LtsHeight.upper {E B c H : Nat} (hB : 2 ≤ B) (hE : B ≤ E)
    (hH : c+(8100-1153)=H)
    (raw : ∀ {a b X Y : Nat}, (a,b) ∈ LtsHeight.rs → 4 ≤ X → X ≤ Y → Y ≤ 2*X →
      a*LtsHeight.fn Y = b*LtsHeight.fn X → 2^B ≤ X →
      ∃ R U : Nat, 0 < R ∧ R ≤ 2^c*Y^(8100-1153) ∧ Y^8100*R = X^8100*U) :
    ∀ a b, (a,b) ∈ LtsHeight.rs → ∀ g p q : Nat, 0 < g → 0 < q → Nat.gcd q p = 1 →
      q < p → p < 2*q → 2^E < g*q → a*LtsHeight.fn (g*p) = b*LtsHeight.fn (g*q) →
      q^8100 ≤ 2^H*(g*q)^6947 := by
  intro a b hr g p q hg _ cop hpq hp low eq
  have hL : 2^B ≤ g*q := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hE) (Nat.le_of_lt low)
  have hx : 4 ≤ g*q := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hB) hL
  have hxy := Nat.mul_le_mul_left g (Nat.le_of_lt hpq)
  have lt := Nat.mul_lt_mul_of_pos_left hp hg
  rw [Nat.mul_left_comm g 2] at lt
  have row := raw hr hx hxy (Nat.le_of_lt lt) eq hL
  exact OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.from_product
    (N:=8100) (s:=1153) (H:=H) (c:=c) hH hg cop lt row

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R1.H1 :=
  LtsHeight.upper (E:=251840000) (B:=220000000) (c:=29995482) (H:=30002429)
    (by decide) (by decide) (by decide) LtsHeight.second
