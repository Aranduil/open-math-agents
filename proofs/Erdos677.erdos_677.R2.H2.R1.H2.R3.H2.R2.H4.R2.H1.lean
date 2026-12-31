import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2

-- Credit: @KoukiHama
/-
# Both heights of the folded septics for length seven

The first construction uses a band of vanishing rows, giving an upper bound
on the reduced denominator of W/Z. The second construction keeps a rectangle
of the product of an auxiliary polynomial with the defining equation. Its
evaluation is divisible by a high power of the common factor. The total degree
at the origin starts at two. This controls the common factor in the other
direction. Both arguments use the same nonsingular matrix on the leading form.

Background: Julsgaard, aiXiv 2612.03214, section 10,
and Wang, Erdős 677 Partial Results, equations (48)-(49) and section 6.6.
The only numerical inputs here are integer inequalities checked in Lean.
The primitive rational obstruction is a separate remaining step.
-/

/-
A height estimate for every one of the 22 folded septic equations.
Adapted from the verified center proof by @KoukiHama in PR 414713.
For the change of variable and the auxiliary polynomial see Julsgaard section 10
and Wang section 6.6, with a different matrix bound and new parameters.
Here Z=X^2-4 and W=Y^2-4, with no upper cutoff on either of them.
-/

namespace FoldHeight
open Finset Matrix

/- A twisted cyclic matrix for the degree seven leading form. A prime
   with exponent two or four in b certifies that it is nonsingular. -/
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
    (ht : t = 2 ∨ t = 4)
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
    (ht : t = 2 ∨ t = 4)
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

end FoldHeight

namespace FoldHeight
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

end FoldHeight

namespace FoldHeight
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

end FoldHeight

namespace FoldHeight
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
  f (i+7) - 42 * f (i+5) - 44 * f (i+4) + 465 * f (i+3) + 900 * f (i+2)

def row (a b : ℤ) (T : Table) (i j : ℕ) : ℤ :=
  a * sh (T i) j - b * sh (fun u => T u j) i

theorem sh_bound {f : ℕ → ℤ} {B : ℤ} (h : ∀ j, |f j| ≤ B) (i : ℕ) :
    |sh f i| ≤ 1452 * B := by
  have e2 := abs_le.mp (h (i+2))
  have e4 := abs_le.mp (h (i+4))
  have e3 := abs_le.mp (h (i+3))
  have e5 := abs_le.mp (h (i+5))
  have e7 := abs_le.mp (h (i+7))
  unfold sh
  apply abs_le.mpr
  constructor <;> omega

theorem row_bound {a b B : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    {T : Table} (hT : ∀ i j, |T i j| ≤ B) (i j : ℕ) :
    |row a b T i j| ≤ 6000000 * B := by
  have hB := (abs_nonneg _).trans (hT 0 0)
  unfold row
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ a*(1452*B) + b*(1452*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sh_bound (hT i) j) ha.le)
        (mul_le_mul_of_nonneg_left (sh_bound (fun u => hT u j) i) hb.le)
    _ ≤ 6000000 * B := by nlinarith [mul_le_mul_of_nonneg_right hab hB]

def digit (r : ℤ) (d : ℕ) : ℕ := (r+6000000*(2:ℤ)^d).toNat

theorem digit_lt {d : ℕ} {r : ℤ} (h : |r| ≤ 6000000 * 2^d) :
    digit r d < 2^(d+24) := by
  rw [pow_add]
  have hc : ((2:ℤ)^d:ℤ) = (↑((2:ℕ)^d) : ℤ) := by norm_cast
  rw [hc] at h
  have hlim := (le_abs_self r).trans h
  have hp : 0 < (2:ℕ)^d := by positivity
  unfold digit
  rw [hc]
  norm_num
  omega

end FoldHeight

namespace FoldHeight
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

theorem tall {n m d : ℕ} (hm : 0 < m) (hs : (d+24)*n ≤ d*m) :
    (2^(d+24):ℕ)^n < (2^d+1)^m := by
  calc
    _ = (2:ℕ)^((d+24)*n) := (pow_mul _ _ _).symm
    _ ≤ 2^(d*m) := Nat.pow_le_pow_right (by decide) hs
    _ = (2^d)^m := pow_mul _ _ _
    _ < (2^d+1)^m := Nat.pow_lt_pow_left (Nat.lt_succ_self _) hm.ne'

def matrixCode {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (N s d : ℕ) (u : ↥(band N (s+5)) → Fin (2^d+1))
    (r : ↥(band (N-2) (s-2))) : Fin (2^(d+24)) :=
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
theorem kernel_exists {N s d : ℕ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (hn : 0 < (band N (s+5)).card)
    (hs : (d+24)*(band (N-2) (s-2)).card ≤ d*(band N (s+5)).card) :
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
    by_cases hm : (i,j) ∈ band (N-2) (s-2)
    · have hh := congrArg Fin.val (congrFun heq ⟨(i,j), hm⟩)
      change digit (row a b (extendT u) i j) d = digit (row a b (extendT v) i j) d at hh
      have lim (w : ↥(band N (s+5)) → Fin (2^d+1)) :
          |row a b (extendT w) i j| ≤ 6000000 * 2^d := by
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
      have hx (k : ℕ) (h₁ : 2 ≤ k) (h₂ : k ≤ 7) : T (i+k) j = 0 := by
        by_contra h; have := hsupp _ _ h; omega
      have hy (k : ℕ) (h₁ : 2 ≤ k) (h₂ : k ≤ 7) : T i (j+k) = 0 := by
        by_contra h; have := hsupp _ _ h; omega
      simp [row, sh, hx 2, hx 3, hx 4, hx 5, hx 7, hy 2, hy 3, hy 4, hy 5, hy 7]

end FoldHeight

namespace FoldHeight
open Finset

def valRow (N : ℕ) (f : ℕ → ℤ) (x : ℤ) : ℤ :=
  ∑ i ∈ range N, f i * x^(N-1-i)

def pol (x : ℤ) := x^7 - 42*x^5 - 44*x^4 + 465*x^3 + 900*x^2

def smulRow (N : ℕ) (T : Table) (x y : ℤ) :=
  ∑ i ∈ range N, valRow N (T i) y * x^(N-1-i)

def flipT (T : Table) : Table := fun i j => T j i

def cut (N r : ℕ) (T : Table) (x y : ℤ) : ℤ :=
  ∑ i ∈ range N, valRow r (T i) y * x^(N-1-i)

def part (N : ℕ) (T : Table) (x y : ℤ) : ℤ :=
  cut N 7 T x y - 42 * cut N 5 T x y - 44 * cut N 4 T x y + 465 * cut N 3 T x y + 900 * cut N 2 T x y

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
      y^N * (valRow 7 f y - 42*valRow 5 f y - 44*valRow 4 f y + 465*valRow 3 f y + 900*valRow 2 f y) +
      valRow N (sh f) y := by
  have hh : valRow N (sh f) y =
      valRow N (fun i => f (i+7)) y - 42 * valRow N (fun i => f (i+5)) y -
      44 * valRow N (fun i => f (i+4)) y + 465 * valRow N (fun i => f (i+3)) y +
      900 * valRow N (fun i => f (i+2)) y := by
    simp only [valRow, sh, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [pol,hh]
  linear_combination split_row N 7 f y h - 42 * split_row N 5 f y h -
    44 * split_row N 4 f y h + 465 * split_row N 3 f y h + 900 * split_row N 2 f y h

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

end FoldHeight

namespace FoldHeight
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
      lo u (w+4) (by omega), lo u (w+2) (by omega), lo (u+5) w (by omega), lo (u+3) w (by omega),
      lo (u+4) w (by omega), lo (u+2) w (by omega), mul_zero, sub_zero, add_zero] at eq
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
    |part N T x y| ≤ 11000 * N * (2:ℤ)^d * y^(N-s) := by
  have hi (r : ℕ) (hr : r ≤ 7) :=
    cut_bound (N:=N) (r:=r) (m:=N-s) (by positivity : (0:ℤ) ≤ 2^d)
      hx hxy ht.small (by
        intro i j hin hjr h
        have := ht.supp i j h
        omega)
  have e7 := abs_le.mp (hi 7 (by decide))
  have e5 := abs_le.mp (hi 5 (by decide))
  have e3 := abs_le.mp (hi 3 (by decide))
  have e2 := abs_le.mp (hi 2 (by decide))
  have e4 := abs_le.mp (hi 4 (by decide))
  have hy : 0 < y := by omega
  have hh : 0 ≤ (N:ℤ)*2^d*y^(N-s) := by positivity
  unfold part
  rw [abs_le]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at e7 e5 e4 e3 e2
  constructor <;> linarith only [e7.1,e7.2,e5.1,e5.2,e3.1,e3.2,e2.1,e2.2,e4.1,e4.2,hh]

end FoldHeight

namespace FoldHeight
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
      11000 * N * (2:ℤ)^d * y^((N-1-l)+5) := by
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
  have e2 := abs_le.mp (hi 2 (by decide))
  have e4 := abs_le.mp (hi 4 (by decide))
  have hp : 0 < y := by omega
  have hh : 0 ≤ (N:ℤ)*2^d*y^((N-1-l)+5) := by positivity
  unfold part at hz
  rw [cut_add N 7 l,cut_lead hl h₆] at hz
  rw [← abs_of_pos (pow_pos hx (N-1-l)), ← abs_mul, abs_le]
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hc e5 e4 e3 e2
  constructor <;> linarith only [hc.1,hc.2,e5.1,e5.2,e3.1,e3.2,e2.1,e2.2,e4.1,e4.2,hh,hz]

theorem head_bound {N s d l : ℕ} {a b x y : ℤ} (hx : 0 < x) (hy : x ≤ y)
    (hy' : y ≤ 8*x) {T : Table} (ht : Good a b N s d T) (hl : l < N) (h₆ : 6 ≤ l)
    (hlo : ∀ i j, i+j < l → T i j = 0) (hz : part N T x y = 0) :
    |∑ j, lead T l j * mon x y j| ≤ 11000 * N * (2:ℤ)^d * 2^(3*N) * y^5 := by
  have h := head_ineq hx hy ht hl h₆ hlo hz
  have hy₀ : 0 < y := by omega
  apply le_of_mul_le_mul_left _ (pow_pos hx (N-1-l))
  refine h.trans ?_
  rw [pow_add]
  have hpow : y^(N-1-l) ≤ 2^(3*N) * x^(N-1-l) := by
    calc
      _ ≤ (8*x)^(N-1-l) := pow_le_pow_left₀ hy₀.le hy' _
      _ ≤ _ := by
        rw [mul_pow, show (8:ℤ)=(2:ℤ)^3 by norm_num, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  calc
    _ ≤ 11000*N*2^d*((2^(3*N)*x^(N-1-l))*y^5) := by gcongr
    _ = _ := by ring

end FoldHeight

namespace FoldHeight
open Matrix Finset

theorem lower_pol {x y : ℤ} (hx : 0 < x) (hy : x ≤ y) :
    |x^7-pol x| ≤ 1451*y^5 := by
  have h1 : 1 ≤ x := by omega
  have h2 : x^2 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h3 : x^3 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h4 : x^4 ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
  have h5 : x^5 ≤ y^5 := pow_le_pow_left₀ hx.le hy _
  unfold pol
  rw [abs_le]
  constructor <;> linarith [pow_pos hx 2,pow_pos hx 3,pow_pos hx 4]

theorem near_pol {x y a b : ℤ} (hx : 0 < x) (hy : x ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b ≤ 3601) (eq : a * pol y = b * pol x) :
    |a*y^7-b*x^7| ≤ 6000000*y^4*y := by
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
    39600000*N*B*2^(3*N)*y^5 + (i.val:ℤ)*(6000000*y^4)*B ≤
      500000000000*B*2^(3*N)*y^5 := by
  have hn' : (N:ℤ) ≤ 8100 := by exact_mod_cast hn
  have hi : (i.val:ℤ) ≤ 6 := by omega
  have h0 : 0 < (2:ℤ)^(3*N) := by positivity
  have he := mul_le_mul_of_nonneg_right hn' (show 0 ≤ B*2^(3*N)*y^5 by positivity)
  have he' := mul_le_mul_of_nonneg_right hi (show 0 ≤ B*y^4 by positivity)
  have hp : B*y^4 ≤ B*2^(3*N)*y^5 := by
    have h1 : 1 ≤ 2^(3*N)*y := by have := mul_pos h0 hy; omega
    calc
      _ ≤ B*y^4 * (2^(3*N)*y) := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by ring
  linarith only [he,he',hp,show 0 ≤ B*2^(3*N)*y^5 by positivity]

theorem heightBound {N d : ℕ} {y : ℤ} (hy : 0 < y)
    (h : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(500000000000*2^d*2^(3*N)*y^5))) :
    y ≤ (2:ℤ)^(7*d+3*N+130) := by
  have hh : (7:ℤ)*720*3600^6*500000000000 ≤ 2^130 := by norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hy 5)
  rw [show y * y^5 = y^6 by ring]
  refine h.trans ?_
  rw [pow_add, pow_add, show 7*d = d*7 by omega, pow_mul (2:ℤ) d 7]
  calc
    _ = 7*720*3600^6*500000000000 * (((2:ℤ)^d)^7*2^(3*N)*y^5) := by ring
    _ ≤ 2^130 * (((2:ℤ)^d)^7*2^(3*N)*y^5) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem nonvanishing {N s d : ℕ} {a b x y : ℤ} {p t : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (va : padicValInt p a = 0) (vb : padicValInt p b = t) (ht : t = 2 ∨ t = 4)
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x) (eq : a * pol y = b * pol x)
    (hn : N ≤ 8100) (hs : 1 ≤ s) (hlg : 2^(7*d+3*N+130) < x)
    {T : Table} (hT : Good a b N s d T) : part N T x y ≠ 0 := by
  intro hz
  obtain ⟨l,_,hl,h₆,hlo,hc⟩ := leading_row ha hT hs
  have hp := head_bound hx hy hy' hT hl h₆ hlo hz
  have h0 : 0 < y := by omega
  let C := lead T l
  have hc' (j : Fin 7) : |C j| ≤ 2^d := hT.small _ _
  have hmatrix (i j : Fin 7) : |rot a b C i j| ≤ 3600 * 2^d := by
    simp only [rot, Matrix.of_apply, abs_mul]
    refine mul_le_mul ?_ (hc' _) (abs_nonneg _) (by norm_num)
    split <;> rw [abs_le] <;> omega
  have hpb : |b * (∑ j, C j * mon x y j)| ≤ 39600000*N*2^d*2^(3*N)*y^5 := by
    rw [abs_mul, abs_of_pos hb]
    refine (mul_le_mul (show b ≤ 3600 by omega) hp (abs_nonneg _) (by norm_num)).trans ?_
    apply le_of_eq;ring
  have hz' (i : Fin 7) : |(rot a b C *ᵥ mon x y) i| ≤
      500000000000*2^d*2^(3*N)*y^5 := by
    exact (rot_control hx hy (by positivity) (by positivity) (by positivity) hc'
      (near_pol hx hy ha hb hab eq) hpb i).trans (uniform h0 (by positivity) hn i)
  have nd := rot_regular ha.ne' hb.ne' va vb ht hc
  have hh := matrixLower _ _ hmatrix nd hz'
  have h6 : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(500000000000*2^d*2^(3*N)*y^5)) := by
    simpa only [mon, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul] using hh
  exact (not_lt_of_ge (hy.trans (heightBound h0 h6))) hlg

end FoldHeight

namespace FoldHeight
open Finset

def Regular (a b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬p ∣ a ∧ ((p^2 ∣ b ∧ ¬p^3 ∣ b) ∨ (p^4 ∣ b ∧ ¬p^5 ∣ b))

theorem val_spec {a b : ℕ} (hr : Regular a b) :
    ∃ p : ℕ, p.Prime ∧ padicValInt p a = 0 ∧
      (padicValInt p b = 2 ∨ padicValInt p b = 4) := by
  obtain ⟨p,hp,ha,hb⟩ := hr
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,padicValInt.eq_zero_of_not_dvd (by exact_mod_cast ha),?_⟩
  rcases hb with ⟨lo,hi⟩|⟨lo,hi⟩
  · have h2 : (p:ℤ)^2 ∣ (b:ℤ) := by exact_mod_cast lo
    have h3 : ¬(p:ℤ)^3 ∣ (b:ℤ) := by exact_mod_cast hi
    rw [padicValInt_dvd_iff] at h2 h3
    omega
  · have h4 : (p:ℤ)^4 ∣ (b:ℤ) := by exact_mod_cast lo
    have h5 : ¬(p:ℤ)^5 ∣ (b:ℤ) := by exact_mod_cast hi
    rw [padicValInt_dvd_iff] at h4 h5
    omega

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
    (ha : |a| ≤ 3600) (hb : 39600000*N ≤ 2^c)
    (hr : |r| ≤ 11000*N*(2:ℤ)^d*y^(N-s)) :
    |a*r| ≤ (2:ℤ)^(d+c)*y^(N-s) := by
  rw [abs_mul, pow_add]
  have h : 39600000*(N:ℤ) ≤ 2^c := by exact_mod_cast hb
  calc
    _ ≤ 3600*(11000*N*2^d*y^(N-s)) := mul_le_mul ha hr (abs_nonneg _) (by norm_num)
    _ = (39600000*N)*(2^d*y^(N-s)) := by ring
    _ ≤ 2^c*(2^d*y^(N-s)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem witness {N s d c L a b X Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601) (hr : Regular a b)
    (hx : 4 ≤ X) (hy : X ≤ Y) (hy' : Y ≤ 8*X)
    (h : (a:ℤ) * pol Y = (b:ℤ) * pol X) (hL : 2^L ≤ X)
    (hn : N ≤ 8100) (hs : 1 ≤ s) (hd : 7*d+3*N+130 < L)
    (hc : 39600000*N ≤ 2^c)
    (hm : 0 < (band N (s+5)).card)
    (hk : (d+24)*(band (N-2) (s-2)).card ≤ d*(band N (s+5)).card) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^(d+c) * Y^(N-s) ∧ Y^N * R = X^N * U := by
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hab' : (a:ℤ)+b ≤ 3601 := by exact_mod_cast hab
  have hx' : (0:ℤ) < X := by omega
  have hxy : (X:ℤ) ≤ Y := by exact_mod_cast hy
  have hxy' : (Y:ℤ) ≤ 8*X := by exact_mod_cast hy'
  obtain ⟨p,hp,va,vb⟩ := val_spec hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hT⟩ := kernel_exists ha' hb' hab' hm hk
  have hbig : (2:ℤ)^(7*d+3*N+130) < X := by
    exact_mod_cast (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hd) hL)
  have he := h
  have hnz := nonvanishing ha' hb' hab' va rfl vb hx' hxy hxy' he hn hs hbig hT
  refine recover (mul_ne_zero ha'.ne' hnz) ?_ (relation hT _ _ he)
  exact height_size (lt_of_lt_of_le hx' hxy) (by rw [abs_le]; omega) hc (part_bound hx' hxy hT)

end FoldHeight
namespace FoldHeight
def rs : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]

theorem adjust {N s X Y u v : ℕ} (hn : u=v)
    (h : ∃ R U : ℕ, 0 < R ∧ R ≤ 2^u * Y^(N-s) ∧ Y^N * R = X^N * U) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^v * Y^(N-s) ∧ Y^N * R = X^N * U := by
  subst v
  exact h

set_option maxHeartbeats 1600000 in
theorem select_prime {a b : ℕ} (h : (a,b) ∈ rs) :
    0 < a^2 ∧ 0 < b^2 ∧ a^2+b^2 ≤ 3601 ∧ Regular (a^2) (b^2) := by
  have rows : ∀ q ∈ rs, 0 < q.1^2 ∧ 0 < q.2^2 ∧ q.1^2+q.2^2 ≤ 3601 ∧
      ∃ p ∈ [2,3,5], Nat.Prime p ∧ ¬p ∣ q.1^2 ∧
        ((p^2 ∣ q.2^2 ∧ ¬p^3 ∣ q.2^2) ∨ (p^4 ∣ q.2^2 ∧ ¬p^5 ∣ q.2^2)) := by decide
  obtain ⟨ha,hb,hab,p,_,hp⟩ := rows (a,b) h
  exact ⟨ha,hb,hab,p,hp⟩

set_option maxHeartbeats 1200000 in
theorem folded {a b X Y : ℕ} (h : (a,b) ∈ rs) (hx : 4 ≤ X) (hy : X ≤ Y)
    (hy' : Y ≤ 8*X) (hrel : ((a^2:ℕ):ℤ)*pol Y = ((b^2:ℕ):ℤ)*pol X)
    (hL : 2^503679999 ≤ X) :
    ∃ R U : ℕ, 0 < R ∧ R ≤ 2^71947299 * Y^(8080-2305) ∧ Y^8080 * R = X^8080 * U := by
  obtain ⟨ha,hb,hab,hr⟩ := select_prime h
  refine adjust (N:=8080) (s:=2305) (X:=X) (Y:=Y) (by decide : 71947260+39=71947299) ?_
  refine witness (L:=503679999) (N:=8080) (s:=2305) (d:=71947260) (c:=39) ha hb hab hr hx hy hy' hrel hL
    (by decide) (by decide) (by decide) (by decide) ?_ ?_
  · rw [card_band (by decide)]; decide
  · rw [card_band (by decide),card_band (by decide)] <;> decide

end FoldHeight

/-!
# An auxiliary polynomial at the double zero of the folded septic

The upper-bound construction in Wang, Erdős 677 Partial Results,
equations (48)-(49), assumes a simple zero. Here the order is two.
We use the product with the auxiliary table itself as a code. Among
degrees below N, all coefficients outside a narrow rectangle cancel.
Its seven rows make the leading form suitable for the existing
nonvanishing estimate. No division in a power-series ring is needed.
-/

namespace DoubleZero
open FoldHeight Finset
noncomputable section

def box (R : ℕ) : Finset (ℕ × ℕ) := range R ×ˢ range 7

theorem in_box {i j R : ℕ} : (i,j) ∈ box R ↔ i < R ∧ j < 7 := by simp [box]

theorem bsub {R N : ℕ} (h : R+6 ≤ N) : box R ⊆ tri N := by
  rintro ⟨i,j⟩ hij
  rw [mem_tri]
  have hi := in_box.mp hij
  omega

theorem box_count (R : ℕ) : (box R).card = R*7 := by simp [box]

def fringe (N R : ℕ) := tri N \ box R

theorem row_count {N R : ℕ} (h : R+6 ≤ N) :
    (fringe N R).card = N*(N+1)/2-R*7 := by
  rw [fringe, card_sdiff_of_subset (bsub h),box_count,tri_size]

def pull (f : ℕ → ℤ) (n k : ℕ) : ℤ :=
  if k ≤ n then f (n-k) else 0

def action (f : ℕ → ℤ) (n : ℕ) := sh (pull f n) 0

def coeff (a b : ℤ) (T : Table) (i j : ℕ) :=
  a * action (T i) j - b * action (fun k => T k j) i

theorem pull_bound {f : ℕ → ℤ} {B : ℤ} (h : ∀ i, |f i| ≤ B) (i j : ℕ) :
    |pull f i j| ≤ B := by
  unfold pull
  split
  · exact h _
  · simpa using (abs_nonneg (f 0)).trans (h 0)

theorem coeff_bound {a b B : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    {T : Table} (ht : ∀ i j, |T i j| ≤ B) (i j : ℕ) :
    |coeff a b T i j| ≤ 6000000 * B := by
  have nt := (abs_nonneg _).trans (ht 0 0)
  have r := sh_bound (pull_bound (ht i) j) 0
  have s := sh_bound (pull_bound (fun u => ht u j) i) 0
  unfold coeff action
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  calc
    _ ≤ a*(1452*B)+b*(1452*B) := add_le_add (mul_le_mul_of_nonneg_left r ha.le)
      (mul_le_mul_of_nonneg_left s hb.le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hab nt]

theorem pull_diff (f g : ℕ → ℤ) (n k : ℕ) :
    pull (fun i => f i - g i) n k = pull f n k - pull g n k := by
  unfold pull
  split <;> simp

theorem sub_coeff (a b : ℤ) (T U : Table) (i j : ℕ) :
    coeff a b (fun i j => T i j - U i j) i j =
      coeff a b T i j - coeff a b U i j := by
  simp only [coeff,action,sh,pull_diff]
  ring

def emb {m w : ℕ} (u : ↥(tri m) → Fin (w+1)) : Table :=
  fun i j => if h : (i,j) ∈ tri m then (u ⟨(i,j),h⟩).val else 0

theorem emb_range {m w : ℕ} (u : ↥(tri m) → Fin (w+1)) (i j : ℕ) :
    0 ≤ emb u i j ∧ emb u i j ≤ (w : ℤ) := by
  unfold emb
  split
  · rename_i h
    have := (u ⟨(i,j),h⟩).isLt
    omega
  · omega

theorem small_entry {m d : ℕ} (u : ↥(tri m) → Fin (2^d+1)) (i j : ℕ) :
    |emb u i j| ≤ (2 : ℤ)^d := by
  obtain ⟨hu,hw⟩ := emb_range u i j
  rw [abs_of_nonneg hu]
  exact_mod_cast hw

def encode {a b : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (N R d : ℕ) (u : ↥(tri (N-2)) → Fin (2^d+1))
    (z : ↥(fringe N R)) : Fin (2^(d+24)) :=
  ⟨digit (coeff a b (emb u) z.val.1 z.val.2) d,
    digit_lt (coeff_bound ha hb hab (small_entry u) _ _)⟩

structure Kernel (a b : ℤ) (N R d : ℕ) (T : Table) : Prop where
  bound : ∀ i j, |T i j| ≤ 2^d
  supp : ∀ i j, T i j ≠ 0 → i+j < N-2
  nz : ∃ i j, T i j ≠ 0
  flat : ∀ i j, (i,j) ∈ fringe N R → coeff a b T i j = 0

set_option maxHeartbeats 1500000 in
theorem exists_table {N R d : ℕ} {a b : ℤ} (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (hn : 0 < (tri (N-2)).card)
    (hs : (d+24)*(fringe N R).card ≤ d*(tri (N-2)).card) :
    ∃ T, Kernel a b N R d T := by
  obtain ⟨u,v,huv,heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (encode ha hb hab N R d) (by
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact tall hn hs)
  let T : Table := fun i j => emb u i j - emb v i j
  refine ⟨T,?_,?_,?_,?_⟩
  · intro i j
    obtain ⟨hu,hu'⟩ := emb_range u i j
    obtain ⟨hv,hv'⟩ := emb_range v i j
    have ec : ((↑((2:ℕ)^d)):ℤ) = 2^d := by norm_cast
    change |emb u i j - emb v i j| ≤ _
    rw [← ec,abs_le]
    omega
  · intro i j h
    by_contra h'
    have hw := mt mem_tri.mp h'
    simp only [T,emb,dif_neg hw,sub_self,ne_eq,not_true_eq_false] at h
  · obtain ⟨⟨⟨i,j⟩,h⟩,hne⟩ := Function.ne_iff.mp huv
    refine ⟨i,j,?_⟩
    simp only [T,emb,dif_pos h,ne_eq,sub_eq_zero,Nat.cast_inj]
    exact fun he => hne (Fin.ext he)
  · intro i j h
    have he := congrArg Fin.val (congrFun heq ⟨(i,j),h⟩)
    change digit (coeff a b (emb u) i j) d = digit (coeff a b (emb v) i j) d at he
    have lu := (abs_le.mp (coeff_bound ha hb hab (small_entry u) i j)).1
    have lv := (abs_le.mp (coeff_bound ha hb hab (small_entry v) i j)).1
    unfold T
    rw [sub_coeff]
    unfold digit at he
    omega

theorem lowest {T : Table} (nz : ∃ i j, T i j ≠ 0) :
    ∃ i j, T i j ≠ 0 ∧
      ∀ k l, k+l < i+j ∨ (k+l=i+j ∧ k < i) → T k l=0 := by
  classical
  have some : ∃ n, ∃ i j, i+j=n ∧ T i j ≠ 0 := by
    obtain ⟨i,j,h⟩ := nz
    exact ⟨_,i,j,rfl,h⟩
  let n := Nat.find some
  have sn : ∃ i j, i+j=n ∧ T i j ≠ 0 := Nat.find_spec some
  let i := Nat.find sn
  obtain ⟨j,hj,ne⟩ := Nat.find_spec sn
  refine ⟨i,j,ne,?_⟩
  intro k l h
  by_contra hk
  have u : n ≤ k+l := Nat.find_min' some ⟨k,l,rfl,hk⟩
  have defn : i+j=n := hj
  have v : i ≤ k := Nat.find_min' sn ⟨l,by omega,hk⟩
  omega

set_option maxHeartbeats 900000 in
theorem box_ne {a b : ℤ} {N R d : ℕ} {T : Table}
    (ha : 0 < a) (h : Kernel a b N R d T) :
    ∃ i j, (i,j) ∈ box R ∧ coeff a b T i j ≠ 0 := by
  obtain ⟨i,j,nz,early⟩ := lowest h.nz
  have s := h.supp i j nz
  have xt (k : ℕ) (hk : 2 ≤ k) :
      pull (fun u => T u (j+2)) i k = 0 := by
    unfold pull
    split
    · apply early; omega
    · rfl
  have yt (k : ℕ) (hk : 2 < k) : pull (T i) (j+2) k = 0 := by
    unfold pull
    split
    · apply early; omega
    · rfl
  have yc : pull (T i) (j+2) 2 = T i j := by
    simp [pull]
  have key : coeff a b T i (j+2) ≠ 0 := by
    simp only [coeff,action,sh,Nat.zero_add,xt 7 (by decide),xt 5 (by decide),
      xt 4 (by decide),xt 3 (by decide),xt 2 (by decide),yt 7 (by decide),
      yt 5 (by decide),yt 4 (by decide),yt 3 (by decide),yc]
    simp [nz,ha.ne']
  refine ⟨i,j+2,?_,key⟩
  by_contra outside
  exact key (h.flat _ _ (mem_sdiff.mpr ⟨mem_tri.mpr (by omega),outside⟩))

end
end DoubleZero

/-! The retained rectangle evaluates to a multiple of the Nth power of
every common divisor. All terms discarded with total degree less than N
vanish by construction. The full convolution vanishes on the curve. -/
namespace DoubleZero
open FoldHeight Finset
noncomputable section

def val (s : Finset (ℕ × ℕ)) (T : Table) (x y : ℤ) : ℤ :=
  ∑ w ∈ s, T w.1 w.2 * x^w.1 * y^w.2

def square (n : ℕ) := range n ×ˢ range n
def actT (T : Table) : Table := fun i => action (T i)

theorem shifted {N k : ℕ} (hk : k ≤ 7) (f : ℕ → ℤ) (z : ℤ)
    (hs : ∀ j, N ≤ j → f j = 0) :
    (∑ j ∈ range (N+7), pull f j k * z^j) =
       (∑ j ∈ range (N+7), f j * z^j)*z^k := by
  have z0 : (∑ j ∈ range k, pull f j k * z^j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [pull,not_le.mpr (mem_range.mp hj)]
  have crop : (∑ j ∈ range (N+7-k), f j*z^j) = ∑ j ∈ range (N+7), f j*z^j := by
    apply sum_subset (range_mono (Nat.sub_le _ _))
    intro j _ hn
    rw [hs j (by simp only [mem_range] at hn; omega),zero_mul]
  conv_lhs => rw [show N+7=k+(N+7-k) by omega,sum_range_add,z0,zero_add]
  rw [← crop,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pull,if_pos (by omega),Nat.add_sub_cancel_left,pow_add]
  ring

set_option maxHeartbeats 900000 in
theorem convolve {N : ℕ} (f : ℕ → ℤ) (z : ℤ) (hs : ∀ j, N ≤ j → f j = 0) :
    (∑ j ∈ range (N+7), action f j * z^j) =
      (∑ j ∈ range (N+7), f j * z^j)*pol z := by
  have e (k : ℕ) (hk : k ≤ 7) := shifted hk f z hs
  simp only [action,sh,Nat.zero_add,sub_mul,add_mul,mul_assoc,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [e 7 (by decide),e 5 (by decide),e 4 (by decide),e 3 (by decide),e 2 (by decide)]
  unfold pol
  ring

theorem eval_act {N : ℕ} {T : Table} (x y : ℤ)
    (hs : ∀ i j, N ≤ j → T i j=0) :
    val (square (N+7)) (actT T) x y = val (square (N+7)) T x y * pol y := by
  simp only [val,square,sum_product,actT]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e := congrArg (fun z : ℤ => z * x^i) (convolve (T i) y (hs i))
  simp only [sum_mul] at e ⊢
  convert e using 1
  · apply sum_congr rfl
    intro j _
    ring
  · apply sum_congr rfl
    intro j _
    ring

theorem eval_flip {n : ℕ} (T : Table) (x y : ℤ) :
    val (square n) (flipT T) x y = val (square n) T y x := by
  simp only [val,square,sum_product,flipT]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem eval_zero {N R d : ℕ} {T : Table} {a b x y : ℤ}
    (h : Kernel a b N R d T) (eq : a * pol y = b * pol x) :
    val (square (N+7)) (coeff a b T) x y = 0 := by
  have sy (i j : ℕ) (hj : N ≤ j) : T i j = 0 := by
    by_contra hh
    have := h.supp _ _ hh
    omega
  have sx (i j : ℕ) (hj : N ≤ j) : flipT T i j = 0 := by
    unfold flipT
    by_contra hh
    have := h.supp _ _ hh
    omega
  have lin : val (square (N+7)) (coeff a b T) x y =
      a * val (square (N+7)) (actT T) x y -
      b * val (square (N+7)) (flipT (actT (flipT T))) x y := by
    simp only [val,coeff,actT,flipT,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [show flipT T j.2 = (fun k => T k j.2) from rfl]
    ring
  rw [lin,eval_flip,eval_act _ _ sy,eval_act _ _ sx,eval_flip]
  linear_combination val (square (N+7)) T x y * eq

theorem mon_dvd {g x y : ℤ} {i j N : ℕ} (z : ℤ)
    (hx : g ∣ x) (hy : g ∣ y) (hn : N ≤ i+j) :
    g^N ∣ z * x^i * y^j := by
  refine dvd_trans (pow_dvd_pow g hn) ?_
  rw [pow_add,mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hx _) (pow_dvd_pow_of_dvd hy _)) _

theorem box_dvd {N R d : ℕ} {T : Table} {a b x y g : ℤ}
    (h : Kernel a b N R d T) (hr : R+6 ≤ N)
    (eq : a * pol y = b * pol x) (hx : g ∣ x) (hy : g ∣ y) :
    g^N ∣ val (box R) (coeff a b T) x y := by
  have sub : box R ⊆ square (N+7) := by
    rintro ⟨i,j⟩ hh
    obtain ⟨h₁,h₂⟩ := in_box.mp hh
    simp only [square,mem_product,mem_range]
    omega
  have part : val (square (N+7) \ box R) (coeff a b T) x y +
      val (box R) (coeff a b T) x y = 0 := by
    rw [← eval_zero h eq]
    exact sum_sdiff sub
  rw [show val (box R) (coeff a b T) x y = -val (square (N+7) \ box R) (coeff a b T) x y
      from eq_neg_of_add_eq_zero_right part, dvd_neg]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hh
  by_cases hn : N ≤ i+j
  · exact mon_dvd _ hx hy hn
  · have he := h.flat i j (mem_sdiff.mpr
      ⟨mem_tri.mpr (lt_of_not_ge hn),(mem_sdiff.mp hh).2⟩)
    simp only [he,zero_mul,dvd_zero]

end
end DoubleZero

/-! Nonvanishing of an arbitrary small-height rectangle on the folded curve.
The bound only uses the degree-six leading form, even if the largest
nonzero total degree is below six. -/
namespace DoubleZero
open FoldHeight Finset Matrix
noncomputable section

def edge (R l : ℕ) (T : Table) (j : ℕ) : ℤ :=
  if j ≤ l ∧ l-j < R then T (l-j) j else 0

def row7 (R l : ℕ) (T : Table) (v : Fin 7) : ℤ := edge R l T (6-v.val)

theorem leading {R : ℕ} {T : Table} (ne : ∃ i j, (i,j) ∈ box R ∧ T i j ≠ 0) :
    ∃ l : ℕ, l ≤ R+5 ∧ row7 R l T ≠ 0 ∧
      ∀ i j, (i,j) ∈ box R → T i j ≠ 0 → i+j ≤ l := by
  classical
  obtain ⟨u,v,h,nz⟩ := ne
  let s := (box R).filter fun z => T z.1 z.2 ≠ 0
  have mem : (u,v) ∈ s := mem_filter.mpr ⟨h,nz⟩
  obtain ⟨⟨i,j⟩,hs,top⟩ := exists_max_image s (fun z => z.1+z.2) ⟨_,mem⟩
  obtain ⟨hb,hne⟩ := mem_filter.mp hs
  obtain ⟨hi,hj⟩ := in_box.mp hb
  refine ⟨i+j,by omega,?_,fun x y xy hn => top (x,y) (mem_filter.mpr ⟨xy,hn⟩)⟩
  intro h0
  have e := congrFun h0 ⟨6-j,by omega⟩
  change edge R (i+j) T (6-(6-j)) = 0 at e
  rw [show 6-(6-j)=j by omega,edge, if_pos (by omega),Nat.add_sub_cancel] at e
  exact hne e

theorem coefs {R l d : ℕ} {T : Table} (hs : ∀ i j, |T i j| ≤ 2^d)
    (j : Fin 7) : |row7 R l T j| ≤ 2^d := by
  unfold row7 edge
  split
  · exact hs _ _
  · simp only [abs_zero]; positivity

theorem row_sum (R l : ℕ) (T : Table) (x y : ℤ) :
    (∑ j, row7 R l T j * mon x y j) =
    ∑ j ∈ range 7, edge R l T j * x^(6-j) * y^j := by
  let f := fun j : ℕ => edge R l T (6-j) * (x^j * y^(6-j))
  rw [show (∑ j, row7 R l T j * mon x y j) = ∑ j ∈ range 7, f j from
    Fin.sum_univ_eq_sum_range f 7,← sum_range_reflect f 7]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  change edge R l T (6-(6-j)) * (x^(6-j) * y^(6-(6-j))) = _
  rw [show 6-(6-j)=j by omega,mul_assoc]

set_option maxHeartbeats 1100000 in
theorem homogenize (R l : ℕ) (T : Table) (x y : ℤ) :
    x^6 * val (box R) (diagT T l) x y =
      x^l * (∑ j, row7 R l T j * mon x y j) := by
  simp only [val,box,sum_product,row_sum]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h := mem_range.mp hj
  by_cases ok : j ≤ l ∧ l-j < R
  · rw [edge,if_pos ok,sum_eq_single_of_mem (l-j) (mem_range.mpr ok.2)]
    · rw [diagT,if_pos (by omega)]
      have e : x^6*x^(l-j)=x^l*x^(6-j) := by
        rw [← pow_add,← pow_add,show 6+(l-j)=l+(6-j) by omega]
      calc
        _ = (x^6 * x^(l-j))*(T (l-j) j * y^j) := by ring
        _ = _ := by rw [e];ring
    · intro i _ hi
      rw [diagT,if_neg (by omega),zero_mul,zero_mul]
  · have hz : (∑ i ∈ range R, diagT T l i j * x^i * y^j) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [diagT,if_neg (by omega),zero_mul,zero_mul]
    rw [edge,if_neg ok,hz]
    ring

theorem rectangle_bound {R m k : ℕ} {B x y : ℤ} {T : Table}
    (hb : 0 ≤ B) (hx : 0 < x) (hy : x ≤ y)
    (ht : ∀ i j, |T i j| ≤ B)
    (degree : ∀ i j, (i,j) ∈ box R → T i j ≠ 0 → k+i+j ≤ m) :
    x^k * |val (box R) T x y| ≤ (R:ℤ)*7*B*y^m := by
  have h0 : 0 < y := by omega
  rw [← abs_of_pos (pow_pos hx k),← abs_mul,val,mul_sum]
  have e := sumBound (box R) (fun w => x^k * (T w.1 w.2 * x^w.1 * y^w.2)) (B*y^m)
  rw [box_count,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc] at e
  apply e
  rintro ⟨i,j⟩ h
  change |x^k*(T i j*x^i*y^j)| ≤ _
  by_cases nz : T i j = 0
  · simp only [nz,zero_mul,mul_zero,abs_zero]; positivity
  simp only [abs_mul,abs_pow,abs_of_pos hx,abs_of_pos h0]
  calc
    _ ≤ y^k * (B*y^i*y^j) := by gcongr; exact ht i j
    _ = B*y^(k+i+j) := by rw [pow_add,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (degree i j h nz)) hb

set_option maxHeartbeats 850000 in
theorem top_bound {R N l d : ℕ} {T : Table} {x y : ℤ}
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (ht : ∀ i j, |T i j| ≤ 2^d) (hr : R ≤ N) (hl : l ≤ N)
    (high : ∀ i j, (i,j) ∈ box R → T i j ≠ 0 → i+j ≤ l)
    (hz : val (box R) T x y = 0) :
    |∑ j, row7 R l T j * mon x y j| ≤ 11000*N*(2:ℤ)^d*2^(3*N)*y^5 := by
  have hy₀ : 0 < y := by omega
  have rmall (i j : ℕ) : |remT T l i j| ≤ 2^d := by
    unfold remT
    split
    · rw [abs_zero];positivity
    · exact ht i j
  have degree (i j : ℕ) (h : (i,j) ∈ box R) (nz : remT T l i j ≠ 0) : 6+i+j ≤ l+5 := by
    unfold remT at nz
    split at nz
    · contradiction
    have := high i j h nz
    omega
  have hb := rectangle_bound (by positivity) hx hy rmall degree
  have sep : val (box R) (diagT T l) x y + val (box R) (remT T l) x y = 0 := by
    rw [← hz]
    simp only [val,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold diagT remT
    split <;> simp
  have hd : val (box R) (diagT T l) x y = -val (box R) (remT T l) x y :=
    eq_neg_of_add_eq_zero_left sep
  have hpow : y^l ≤ 2^(3*N)*x^l := by
    calc
      _ ≤ (8*x)^l := pow_le_pow_left₀ hy₀.le hy' _
      _ ≤ _ := by
        rw [mul_pow,show (8:ℤ)=(2:ℤ)^3 by norm_num,← pow_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hn : (R:ℤ)*7 ≤ 11000*N := by omega
  apply le_of_mul_le_mul_left _ (pow_pos hx l)
  rw [← abs_of_pos (pow_pos hx l),← abs_mul,← homogenize,hd,abs_mul,
    abs_of_pos (pow_pos hx 6),abs_neg,abs_of_pos (pow_pos hx l)]
  refine hb.trans ?_
  rw [pow_add]
  calc
    _ ≤ 11000*N*2^d*((2^(3*N)*x^l)*y^5) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem box_nonzero {R N d : ℕ} {a b x y : ℤ} {p t : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 3601)
    (va : padicValInt p a = 0) (vb : padicValInt p b = t) (ht : t = 2 ∨ t = 4)
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x) (eq : a * pol y = b * pol x)
    (hn : N ≤ 8100) (hs : R+5 ≤ N) (hlg : 2^(7*d+3*N+130) < x)
    {T : Table} (hT : ∀ i j, |T i j| ≤ 2^d) (nz : ∃ i j, (i,j) ∈ box R ∧ T i j ≠ 0) :
    val (box R) T x y ≠ 0 := by
  intro hz
  obtain ⟨l,hl,hc,hhi⟩ := leading nz
  have hp := top_bound hx hy hy' hT (by omega : R ≤ N) (hl.trans hs) hhi hz
  have h0 : 0 < y := by omega
  let C := row7 R l T
  have hc' (j : Fin 7) : |C j| ≤ 2^d := coefs hT j
  have hmatrix (i j : Fin 7) : |rot a b C i j| ≤ 3600 * 2^d := by
    simp only [rot, Matrix.of_apply, abs_mul]
    refine mul_le_mul ?_ (hc' _) (abs_nonneg _) (by norm_num)
    split <;> rw [abs_le] <;> omega
  have hpb : |b * (∑ j, C j * mon x y j)| ≤ 39600000*N*2^d*2^(3*N)*y^5 := by
    rw [abs_mul, abs_of_pos hb]
    refine (mul_le_mul (show b ≤ 3600 by omega) hp (abs_nonneg _) (by norm_num)).trans ?_
    apply le_of_eq;ring
  have hz' (i : Fin 7) : |(rot a b C *ᵥ mon x y) i| ≤
      500000000000*2^d*2^(3*N)*y^5 := by
    exact (rot_control hx hy (by positivity) (by positivity) (by positivity) hc'
      (near_pol hx hy ha hb hab eq) hpb i).trans (uniform h0 (by positivity) hn i)
  have nd := rot_regular ha.ne' hb.ne' va vb ht hc
  have hh := matrixLower _ _ hmatrix nd hz'
  have h6 : y^6 ≤ 7*(720*(3600*(2:ℤ)^d)^6*(500000000000*2^d*2^(3*N)*y^5)) := by
    simpa only [mon, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul] using hh
  exact (not_lt_of_ge (hy.trans (heightBound h0 h6))) hlg

end
end DoubleZero

/-! A uniform lower bound on the denominator of the folded ratio.
The inequalities here are symbolic in the large exponents. -/
namespace DoubleZero
open FoldHeight Finset
noncomputable section

theorem height_small {d h : ℕ} {a b : ℤ} {T : Table}
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601)
    (ht : ∀ i j, |T i j| ≤ 2^d) (e : d+23=h) (i j : ℕ) :
    |coeff a b T i j| ≤ 2^h := by
  refine (coeff_bound ha hb hab ht i j).trans ?_
  rw [← e,pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

theorem scale {R D h C H : ℕ} {x y : ℤ} {T : Table}
    (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (ht : ∀ i j, |T i j| ≤ 2^h)
    (hr : R+5 ≤ D) (hc : R*7 ≤ 2^C) (hh : h+C+3*D=H) :
    |val (box R) T x y| ≤ 2^H*x^D := by
  have deg (i j : ℕ) (h : (i,j) ∈ box R) (_ : T i j ≠ 0) : 0+i+j ≤ D := by
    obtain ⟨_,_⟩ := in_box.mp h
    omega
  have z := rectangle_bound (by positivity) hx hy ht deg
  rw [pow_zero,one_mul] at z
  have hy₀ : 0 < y := by omega
  have hcr : (R:ℤ)*7 ≤ 2^C := by exact_mod_cast hc
  calc
    _ ≤ R*7*2^h*y^D := z
    _ ≤ 2^C*2^h*(8*x)^D := by gcongr
    _ = _ := by
      rw [← hh,pow_add,pow_add,mul_pow,show (8:ℤ)=2^3 by norm_num,← pow_mul]
      ring

theorem recover_div {N H D g x : ℕ} {v : ℤ}
    (h : (g:ℤ)^N ∣ v) (hne : v ≠ 0) (hb : |v| ≤ 2^H*(x:ℤ)^D) :
    g^N ≤ 2^H*x^D := by
  have ub : (v.natAbs:ℤ) ≤ 2^H*(x:ℤ)^D := by simpa using hb
  have ub' : v.natAbs ≤ 2^H*x^D := by exact_mod_cast ub
  obtain ⟨r,hr⟩ := h
  have factor : g^N ∣ v.natAbs := by
    refine ⟨r.natAbs,?_⟩
    rw [hr,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) factor) ub'

set_option maxHeartbeats 1500000 in
theorem common_bound {N R d h C D H L : ℕ} {a b x y g : ℕ}
    (ha : 0<a) (hb : 0<b) (hab : a+b ≤ 3601) (hr : Regular a b)
    (hx : 0<x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (eq : (a:ℤ)*pol y=(b:ℤ)*pol x) (hl : 2^L ≤ x)
    (gx : g ∣ x) (gy : g ∣ y) (hn : R+6 ≤ N)
    (nt : 0 < (tri (N-2)).card) (card : (d+24)*(fringe N R).card ≤ d*(tri (N-2)).card)
    (hd : d+23=h) (dr : R+5 ≤ D) (dd : D ≤ 8100)
    (hc : R*7 ≤ 2^C) (hh : h+C+3*D=H) (ll : 7*h+3*D+130 < L) :
    g^N ≤ 2^H*x^D := by
  have ha' : (0:ℤ)<a := by exact_mod_cast ha
  have hb' : (0:ℤ)<b := by exact_mod_cast hb
  have hab' : (a:ℤ)+b ≤ 3601 := by exact_mod_cast hab
  have hx' : (0:ℤ)<x := by exact_mod_cast hx
  have hy₁ : (x:ℤ) ≤ y := by exact_mod_cast hy
  have hy₂ : (y:ℤ) ≤ 8*x := by exact_mod_cast hy'
  obtain ⟨T,ht⟩ := exists_table ha' hb' hab' nt card
  obtain ⟨p,hp,va,vb⟩ := val_spec hr
  have : Fact p.Prime := ⟨hp⟩
  have ceiling : (2:ℤ)^(7*h+3*D+130) < x := by
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℤ)<2) ll) (by exact_mod_cast hl)
  have size := height_small ha' hb' hab' ht.bound hd
  refine recover_div (box_dvd ht hn eq (by exact_mod_cast gx) (by exact_mod_cast gy)) ?_
    (scale hx' hy₁ hy₂ size dr hc hh)
  exact box_nonzero ha' hb' hab' va rfl vb hx' hy₁ hy₂ eq dd dr ceiling size (box_ne ha' ht)

theorem lower {N D H L S E x g q : ℕ}
    (hx : 0 < x) (low : 2^L ≤ x) (upper : g^N ≤ 2^H*x^D)
    (scaleQ : g*q=x) (sn : S+D=N) (power : H+E*N<L*S) : 2^E < q := by
  apply Nat.lt_of_not_ge
  intro bad
  have h : (2^L)^S ≤ x^S := Nat.pow_le_pow_left low S
  have k : x^S ≤ 2^H*q^N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x^D from Nat.pow_pos hx)
    calc
      _ = x^N := by rw [← Nat.pow_add,sn]
      _ = g^N*q^N := by rw [← scaleQ,Nat.mul_pow]
      _ ≤ 2^H*x^D*q^N := Nat.mul_le_mul_right _ upper
      _ = _ := by ac_rfl
  have e := Nat.le_trans h (Nat.le_trans k
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad N)))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at e
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) power) e

set_option maxHeartbeats 1000000 in
theorem fold_bound {a b x y g : ℕ}
    (r : (a,b) ∈ rs) (hx : 0<x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (eq : ((a^2:ℕ):ℤ)*pol y=((b^2:ℕ):ℤ)*pol x)
    (hl : 2^503679999 ≤ x) (gx : g ∣ x) (gy : g ∣ y) :
    g^14487 ≤ 2^71954076*x^4149 := by
  obtain ⟨ha,hb,hab,hr⟩ := select_prime r
  refine common_bound (R:=4144) (N:=14487) (H:=71954076) (D:=4149) (L:=503679999)
    (d:=71941591) (h:=71941614) (C:=15) ha hb hab hr hx hy hy' eq hl gx gy
    (by decide) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [tri_size];decide
  · rw [row_count (by decide),tri_size];decide

theorem folded_q {a b x y g q : ℕ} (r : (a,b) ∈ rs)
    (hx : 0<x) (hy : x ≤ y) (hy' : y ≤ 8*x)
    (eq : ((a^2:ℕ):ℤ)*pol y=((b^2:ℕ):ℤ)*pol x)
    (hl : 2^503679999 ≤ x) (gx : g*q=x) (gy : g ∣ y) :
    2^359423750 < q := by
  have hb := fold_bound r hx hy hy' eq hl (show g ∣ x from ⟨q,gx.symm⟩) gy
  exact lower (L:=503679999) (H:=71954076) (S:=10338) (D:=4149) (N:=14487)
    (E:=359423750) hx hl hb gx (by decide) (by decide)

end
end DoubleZero

namespace DoubleZero
open FoldHeight

theorem drop {N q p g R U : Nat} (hg : 0 < g) (cop : Nat.gcd q p = 1) (rp : 0 < R)
    (eq : (g*p)^N*R = (g*q)^N*U) : q^N ≤ R := by
  rw [Nat.mul_pow,Nat.mul_pow g q,Nat.mul_assoc,Nat.mul_assoc (g^N)] at eq
  have eq' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg) eq
  have div : q^N ∣ p^N*R := ⟨U,eq'⟩
  have c : Nat.gcd (q^N) (p^N) = 1 := Nat.pow_gcd_pow_of_gcd_eq_one cop
  have h := Nat.gcd_eq_left div
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one c] at h
  exact Nat.le_of_dvd rp (Nat.gcd_eq_left_iff_dvd.mp h)

theorem first_bound {q p g R U c C : ℕ} (add : c+3*5775=C)
    (hg : 0 < g) (cop : Nat.gcd q p = 1)
    (eq : (g*p)^8080*R = (g*q)^8080*U)
    (rp : 0 < R) (bound : R ≤ 2^c*(g*p)^(8080-2305)) (big : g*p ≤ 8*(g*q)) :
    q^8080 ≤ 2^C*(g*q)^5775 := by
  subst C
  calc
    _ ≤ R := drop hg cop rp eq
    _ ≤ 2^c*(g*p)^5775 := bound
    _ ≤ 2^c*(8*(g*q))^5775 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)
    _ = _ := by
      rw [Nat.mul_pow,show (8:Nat) = 2^3 by decide,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]

theorem second_bound {N D H S g q : ℕ} (up : g^N ≤ 2^H*(g*q)^D)
    (pos : 0 < g*q) (e : S+D=N) : (g*q)^S ≤ 2^H*q^N := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos : 0 < (g*q)^D)
  calc
    _ = (g*q)^N := by rw [← Nat.pow_add,e]
    _ = g^N*q^N := Nat.mul_pow _ _ _
    _ ≤ 2^H*(g*q)^D*q^N := Nat.mul_le_mul_right _ up
    _ = _ := by ring

theorem to_pol {z : ℕ} (hz : 5 ≤ z) :
    (((z+4)*(z+3)^2*z^2*(z-5)^2 : ℕ):ℤ) = pol z := by
  have h : ((z-5:ℕ):ℤ) = (z:ℤ)-5 := by omega
  push_cast
  rw [h,pol]
  ring

end DoubleZero

open FoldHeight DoubleZero

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2.H1 := by
  intro a b hr g p q hg hq cop hz zw upper high eq
  let G := fun z : Nat => (z+4)*(z+3)^2*z^2*(z-5)^2
  change a^2*G (g*p) = b^2*G (g*q) at eq
  have e : ((a^2:ℕ):ℤ) * (G (g*p) : ℤ) = ((b^2:ℕ):ℤ) * (G (g*q) : ℤ) := by
    exact_mod_cast eq
  have h₅ : 5 ≤ g*q := Nat.le_trans (by decide : 5 ≤ 4096) hz
  have hp : 0 < g*q := Nat.mul_pos hg hq
  have w : ((G (g*p)):ℤ) = pol ((g*p:ℕ):ℤ) := to_pol (h₅.trans zw)
  have z : ((G (g*q)):ℤ) = pol ((g*q:ℕ):ℤ) := to_pol h₅
  rw [w,z] at e
  obtain ⟨R,U,rp,bound,div⟩ := folded hr (Nat.le_trans (by decide : 4 ≤ 5) h₅)
    zw upper e high
  have d := fold_bound hr hp zw upper e high (dvd_mul_right g q) (dvd_mul_right g p)
  exact ⟨first_bound (c:=71947299) (C:=71964624) (by decide) hg cop div rp bound upper,
    second_bound (N:=14487) (D:=4149) (H:=71954076) (S:=10338) d hp (by decide)⟩
