import OMAStatements.S_mo_202966

namespace SolPB202966

abbrev F := ZMod 103

instance : Fact (Nat.Prime 103) := ⟨by decide⟩

private def addList (u v : List ℕ) : List ℕ := List.zipWith (fun a b => (a + b) % 103) u v

private def scaleList (a : ℕ) (u : List ℕ) : List ℕ := u.map fun b => (a * b) % 103

private def shift (f u : List ℕ) : List ℕ :=
  match u with
  | [] => []
  | a :: xs => addList (xs ++ [0]) (scaleList (103 - a % 103) f)

private def mulList (f u v : List ℕ) : List ℕ :=
  v.foldl (fun w a => addList (shift f w) (scaleList a u)) (List.replicate f.length 0)

private def frob (f a : List ℕ) : List ℕ :=
  let a2 := mulList f a a
  let a4 := mulList f a2 a2
  let a8 := mulList f a4 a4
  let a16 := mulList f a8 a8
  let a32 := mulList f a16 a16
  let a64 := mulList f a32 a32
  mulList f a64 (mulList f a32 (mulList f a4 (mulList f a2 a)))

section ModularArithmetic

variable {R : Type*} [CommRing R]

private def value (φ : F →+* R) (x : R) : List ℕ → R
  | [] => 0
  | a :: xs => φ (a : F) * x ^ xs.length + value φ x xs

private lemma length_addList {u v : List ℕ} (h : u.length = v.length) :
    (addList u v).length = u.length := by
  simp [addList, h]

private lemma length_scaleList (a : ℕ) (u : List ℕ) :
    (scaleList a u).length = u.length := by
  simp [scaleList]

private lemma value_addList (φ : F →+* R) (x : R) {u v : List ℕ}
    (h : u.length = v.length) : value φ x (addList u v) = value φ x u + value φ x v := by
  induction u generalizing v with
  | nil => simp [addList, value, List.eq_nil_of_length_eq_zero h.symm]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have h' : u.length = v.length := by simpa using h
      change value φ x (((a + b) % 103) :: addList u v) =
        value φ x (a :: u) + value φ x (b :: v)
      simp only [value, length_addList h', ← h', ZMod.natCast_mod, Nat.cast_add, map_add, ih h']
      ring

private lemma value_scaleList (φ : F →+* R) (x : R) (a : ℕ) (u : List ℕ) :
    value φ x (scaleList a u) = φ (a : F) * value φ x u := by
  induction u with
  | nil => simp [scaleList, value]
  | cons b u ih =>
    change value φ x ((a * b) % 103 :: scaleList a u) = φ (a : F) * value φ x (b :: u)
    simp only [value, length_scaleList, ZMod.natCast_mod, Nat.cast_mul, map_mul, ih]
    ring

private lemma value_zero (φ : F →+* R) (x : R) (n : ℕ) :
    value φ x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

private lemma value_append_zero (φ : F →+* R) (x : R) (u : List ℕ) :
    value φ x (u ++ [0]) = x * value φ x u := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    simp only [List.cons_append, value, List.length_append, List.length_singleton, ih, pow_succ]
    ring

private lemma value_pad (φ : F →+* R) (x : R) (n : ℕ) (u : List ℕ) :
    value φ x (List.replicate n 0 ++ u) = value φ x u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

private lemma negRep (a : ℕ) : ((103 - a % 103 : ℕ) : F) = -(a : F) := by
  rw [Nat.cast_sub (Nat.mod_lt _ (by decide : 0 < 103)).le, ZMod.natCast_mod]
  have hp : ((103 : ℕ) : F) = 0 := by decide
  rw [hp, zero_sub]

private lemma length_shift {f u : List ℕ} (hu : u.length = f.length) :
    (shift f u).length = f.length := by
  cases u with
  | nil => simpa [shift] using hu
  | cons a u =>
    have he : (u ++ [0]).length = (scaleList (103 - a % 103) f).length := by
      simpa [length_scaleList] using hu
    rw [shift, length_addList he, he, length_scaleList]

private lemma value_shift (φ : F →+* R) (x : R) {f u : List ℕ}
    (hx : x ^ f.length = -value φ x f) (hu : u.length = f.length) :
    value φ x (shift f u) = x * value φ x u := by
  cases u with
  | nil => simp [shift, value]
  | cons a u =>
    have he : (u ++ [0]).length = (scaleList (103 - a % 103) f).length := by
      simpa [length_scaleList] using hu
    rw [shift, value_addList φ x he, value_append_zero, value_scaleList, negRep, map_neg, value]
    change u.length + 1 = f.length at hu
    rw [← hu, pow_succ] at hx
    have hv : value φ x f = -(x ^ u.length * x) := by rw [hx, neg_neg]
    rw [hv]
    ring

private lemma length_update {f u w : List ℕ} (hu : u.length = f.length) (hw : w.length = f.length)
    (a : ℕ) : (addList (shift f w) (scaleList a u)).length = f.length := by
  rw [length_addList (by rw [length_shift hw, length_scaleList, hu]), length_shift hw]

private lemma length_mulList {f u v : List ℕ} (hu : u.length = f.length) :
    (mulList f u v).length = f.length := by
  have h (w : List ℕ) (hw : w.length = f.length) :
      (v.foldl (fun w a => addList (shift f w) (scaleList a u)) w).length = f.length := by
    induction v generalizing w with
    | nil => exact hw
    | cons a v ih => exact ih _ (length_update hu hw a)
  exact h _ (List.length_replicate ..)

private lemma value_mulList (φ : F →+* R) (x : R) {f u v : List ℕ}
    (hx : x ^ f.length = -value φ x f) (hu : u.length = f.length) :
    value φ x (mulList f u v) = value φ x u * value φ x v := by
  have h (w : List ℕ) (hw : w.length = f.length) :
      value φ x (v.foldl (fun w a => addList (shift f w) (scaleList a u)) w) =
        value φ x w * x ^ v.length + value φ x u * value φ x v := by
    induction v generalizing w with
    | nil => simp [value]
    | cons a v ih =>
      have he : (shift f w).length = (scaleList a u).length := by
        rw [length_shift hw, length_scaleList, hu]
      simp only [List.foldl_cons, ih _ (length_update hu hw a), value_addList φ x he,
        value_shift φ x hx hw, value_scaleList, List.length_cons, pow_succ, value]
      ring
  unfold mulList
  rw [h _ (List.length_replicate ..), value_zero, zero_mul, zero_add]

private lemma value_frob (φ : F →+* R) (x : R) {f u : List ℕ}
    (hx : x ^ f.length = -value φ x f) (hu : u.length = f.length) :
    value φ x (frob f u) = (value φ x u) ^ 103 := by
  simp (disch := repeat' first | exact hu | apply length_mulList) only [frob,value_mulList φ x hx]
  ring

end ModularArithmetic

end SolPB202966

namespace SolPB202966

open Polynomial OMA.S_mo_202966

private lemma sum_rotate (s : Multiset ℂ) (c u : ℂ) :
    (s.map (rotate c u)).sum = u * s.sum + (s.card : ℂ) * ((1 - u) * c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih, rotate]
    ring

private lemma center_fixed {p : ℂ[X]} (hp : 0 < p.natDegree) {c u : ℂ} (hu : u ≠ 1)
    (h : p.roots.map (rotate c u) = p.roots) : c = centroid p := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have hd : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsum : (p.natDegree : ℂ) * c = p.roots.sum := by
    have he := congrArg Multiset.sum h
    rw [sum_rotate, ← hs.natDegree_eq_card_roots] at he
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hu))
    linear_combination he
  unfold centroid
  apply (eq_div_iff (mul_ne_zero hd hl)).mpr
  rw [hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
  linear_combination p.leadingCoeff * hsum

-- Conjugate the rotation by translation, then compare the roots and
-- leading coefficients of the two split polynomials.
private lemma covariance (p : ℂ[X]) (c u : ℂ) (hu : u ≠ 0) :
    p.roots.map (rotate c u) = p.roots ↔
      (p.comp (X+C c)).comp (C u*X) = C (u^p.natDegree)*(p.comp (X+C c)) := by
  let q := p.comp (X+C c)
  have ht : q.roots.map (· + c) = p.roots := by
    simpa [q] using map_roots_comp_C_mul_X_add_C p 1 c isUnit_one
  have hq : (q.comp (C u*X)).roots.map (u * ·) = q.roots := by
    simpa using map_roots_comp_C_mul_X_add_C q u 0 (isUnit_iff_ne_zero.mpr hu)
  have tr : (rotate c u) ∘ (· + c) = (· + c) ∘ (u * ·) := by
    funext z; simp [rotate,add_comm]
  have e : p.roots.map (rotate c u) = p.roots ↔
      q.roots.map (u * ·) = q.roots := by
    rw [← ht,Multiset.map_map,tr,← Multiset.map_map]
    exact Multiset.map_eq_map (fun _ _ h => add_right_cancel h)
  rw [e]
  change _ ↔ q.comp (C u*X) = C (u^p.natDegree)*q
  constructor
  · intro h
    have er : (q.comp (C u*X)).roots = q.roots :=
      (Multiset.map_eq_map (f := (u * ·)) (fun _ _ h => mul_left_cancel₀ hu h)).mp (hq.trans h.symm)
    have en : q.natDegree = p.natDegree := by simp [q,natDegree_comp]
    calc
      _ = _ := (IsAlgClosed.splits (q.comp (C u*X))).eq_prod_roots
      _ = C (u^p.natDegree)*(C q.leadingCoeff * (q.roots.map (X - C ·)).prod) := by
        rw [er,leadingCoeff_comp (by simp [natDegree_C_mul_X _ hu]),leadingCoeff_C_mul_X,en,C_mul]
        ring
      _ = _ := by rw [← (IsAlgClosed.splits q).eq_prod_roots]
  · intro h
    rwa [h,roots_C_mul _ (pow_ne_zero _ hu)] at hq

private lemma rotation_test (p : ℂ[X]) (hp : 0 < p.natDegree) (c u : ℂ) (hu : u ≠ 0) :
    (p.roots.map (rotate c u) = p.roots ↔
      u = 1 ∨ c = centroid p ∧ (∀ j : ℕ,
        (p.comp (X + C c)).coeff j ≠ 0 → u ^ j = u ^ p.natDegree)) := by
  have hcov := covariance p c u hu
  constructor
  · intro h
    by_cases hu' : u = 1
    · exact Or.inl hu'
    refine Or.inr ⟨center_fixed hp hu' h, ?_⟩
    intro j hj
    have he := congrArg (fun q : ℂ[X] => q.coeff j) (hcov.mp h)
    rw [comp_C_mul_X_coeff, coeff_C_mul, mul_comm (u ^ p.natDegree)] at he
    exact mul_left_cancel₀ hj he
  · rintro (rfl | ⟨_, h⟩)
    · have hId : rotate c 1 = id := by
        funext z
        simp [rotate]
      rw [hId, Multiset.map_id]
    apply hcov.mpr
    ext j
    rw [comp_C_mul_X_coeff, coeff_C_mul, mul_comm (u ^ p.natDegree)]
    by_cases hj : (p.comp (X + C c)).coeff j = 0
    · simp [hj]
    · rw [h j hj]


open Polynomial OMA.S_mo_202966

private lemma degree_le (R : Type*) [Semiring R] [Nontrivial R] (l : List ℕ) :
    (fromCoeffs R l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [fromCoeffs]
  | cons a l ih =>
    simp only [fromCoeffs, List.length_cons, Nat.add_sub_cancel]
    refine natDegree_add_le_of_degree_le ?_ (ih.trans (Nat.sub_le ..))
    exact (natDegree_C_mul_le _ _).trans (by simp)

private lemma coeffs_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : List ℕ) :
    (fromCoeffs R l).map f = fromCoeffs S l := by
  induction l with
  | nil => simp [fromCoeffs]
  | cons a l ih => simp [fromCoeffs, ih]

private lemma degree_source (R : Type*) [Semiring R] [Nontrivial R] (h : (8589934592 : R) ≠ 0) :
    (fromCoeffs R coefficients).natDegree = 34 := by
  apply le_antisymm (degree_le R coefficients)
  apply le_natDegree_of_ne_zero
  have h₁ : (fromCoeffs R coefficients).coeff 34 = (8589934592 : R) := by
    simp [coefficients, fromCoeffs]
  exact h₁ ▸ h

private lemma source_top (R : Type*) [Semiring R] :
    (fromCoeffs R coefficients).coeff 34 = (8589934592 : R) ∧
      (fromCoeffs R coefficients).coeff 33 = (150323855360 : R) ∧
      (fromCoeffs R coefficients).coeff 31 = (11025181048833 : R) := by
  simp [coefficients, fromCoeffs]

private lemma primitive_source : (fromCoeffs ℤ coefficients).IsPrimitive := by
  intro a ha
  have h₁ := (C_dvd_iff_dvd_coeff _ _).mp ha 34
  have h₂ := (C_dvd_iff_dvd_coeff _ _).mp ha 31
  rw [(source_top ℤ).1] at h₁
  rw [(source_top ℤ).2.2] at h₂
  have hc : IsCoprime (8589934592 : ℤ) 11025181048833 := by
    refine ⟨5512590523133, -4294967295, ?_⟩
    norm_num
  exact hc.isUnit_of_dvd' h₁ h₂

private noncomputable def shiftedCoeff {R : Type*} [CommRing R] (c : R) (k : ℕ) : List ℕ → R
  | [] => 0
  | a :: xs => (if k ≤ xs.length then (a : R) * (xs.length.choose k : R) *
      c ^ (xs.length - k) else 0) + shiftedCoeff c k xs

private lemma comp_coeff_from (R : Type*) [CommRing R] (c : R) (l : List ℕ) (k : ℕ) :
    ((fromCoeffs R l).comp (X + C c)).coeff k = shiftedCoeff c k l := by
  induction l with
  | nil => simp [fromCoeffs, shiftedCoeff]
  | cons a l ih =>
    simp only [fromCoeffs, add_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add,
      coeff_C_mul, coeff_X_add_C_pow, shiftedCoeff, ih]
    by_cases h : k ≤ l.length
    · simp [h, mul_comm, mul_left_comm]
    · simp [h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

private lemma source_centered :
    centroid (fromCoeffs ℂ coefficients) = (-35 : ℂ) / 68 ∧
      ((fromCoeffs ℂ coefficients).comp (X + C ((-35 : ℂ) / 68))).coeff 32 =
        (3943316848640 : ℂ) / 17 ∧
      ((fromCoeffs ℂ coefficients).comp (X + C ((-35 : ℂ) / 68))).coeff 31 =
        (56534654517537 : ℂ) / 289 := by
  have hd := degree_source ℂ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold centroid leadingCoeff nextCoeff
    rw [hd]
    norm_num [(source_top ℂ).1, (source_top ℂ).2.1]
  · rw [comp_coeff_from]
    norm_num [coefficients, shiftedCoeff, Nat.choose]
  · rw [comp_coeff_from]
    norm_num [coefficients, shiftedCoeff, Nat.choose]

private lemma source_asymmetry (c u : ℂ) (hu : u ≠ 0)
    (h : (fromCoeffs ℂ coefficients).roots.map (rotate c u) = (fromCoeffs ℂ coefficients).roots) :
    u = 1 := by
  let p := fromCoeffs ℂ coefficients
  have hd : p.natDegree = 34 := degree_source ℂ (by norm_num)
  rcases (rotation_test p (by rw [hd]; decide) c u hu).mp h with h | ⟨hc, h⟩
  · exact h
  have he := source_centered
  have h₃₂ : u ^ 32 = u ^ 34 := by
    rw [← hd]
    apply h
    rw [hc, show p = fromCoeffs ℂ coefficients from rfl, he.1, he.2.1]
    norm_num
  have h₃₁ : u ^ 31 = u ^ 34 := by
    rw [← hd]
    apply h
    rw [hc, show p = fromCoeffs ℂ coefficients from rfl, he.1, he.2.2]
    norm_num
  have h31_32 : u ^ 31 = u ^ 32 := h₃₁.trans h₃₂.symm
  have hprod : u ^ 31 * 1 = u ^ 31 * u :=
    (mul_one _).trans (h31_32.trans (pow_succ u 31))
  exact (mul_left_cancel₀ (pow_ne_zero _ hu) hprod).symm

private def modulusCoeffs : List ℕ :=
  [69, 34, 5, 70, 25, 92, 68, 43, 41, 50, 38, 100, 84, 48, 21, 33, 100, 0, 101, 37, 5, 12, 88, 87, 56, 24, 89, 45, 57, 71, 58, 65, 87, 96]

-- Keep every 2th row. The other powers are computed by Frobenius.
private def block (i : ℕ) : List ℕ :=
  (List.range 34).map fun j =>
    (0x400000000000000000000000000000000000000000000000000000001cb15a96a3c8601db0aa392df1a9649b863c76385862d6b232e8914c6c0572e5a0fcc7462cb0ce3256c852457c167ab66b57bcb092a225f2ae03632424eab500ac40bf1c43b86c9d626d2a0cd05851285e007c58d1e23a2172350ecbb7868643aa6102c33832a1c986600a12e6a5c18e603b027d01c2c02adc1f0cc850b157be7f564bf7a9d4c046f872b3b7a3e414b1cb14694fe540310057c825e1073a843ab422d260a51ba5d8f22e46b0d61120d7de111a1ada521d0a48a0e26695afde8ecc8cb311882a1810f497f18c9a2491c2f36300a55a5c6e3122a5893c888d63498521470c50a4d14c3f2c708a332c1a5fb88dfb24efcedba88e6123f05ce2c0baddd84183cd90811bcc094d2313561040150216a32c7d56928c99bd1059d29748056e30055776c9c11d0e22b8726942ab7d8d13d4d7408cf09c198ac6a016f8f4e6e6ce167a7231c59361be4657182c896c3a889325f6e00421b589e63c895dac38c47e130492c7a32d346bd88d91300c528aac5046b0b5d1550dd7487d350bb361ce0b0206ca37cf60b58ab29da5eed7e664e5c4ea199a1fb0f95054a08017c8d443fac1e1e182815b09926e8eca6d9a31176916bd6dc32344123b32ac52e6cf08295b0c295a43ea148899298954e5229b2cbbdc961d3c4786f12836400100000000000000000000000000000000000000000000000000000000 >>> (7*(34*i+j))) % 128

private def residues (i : Fin 35) : List ℕ :=
  (frob modulusCoeffs)^[i.val % 2] (block (i.val / 2))

private def inverse2 : List ℕ :=
  [28, 96, 14, 29, 40, 68, 27, 41, 47, 90, 77, 76, 1, 42, 43, 91, 88, 34, 39, 21, 54, 82, 7, 17, 92, 79, 102, 50, 88, 91, 91, 73, 28, 20]

private def inverse17 : List ℕ :=
  [80, 58, 58, 26, 71, 21, 31, 66, 33, 48, 4, 82, 70, 65, 40, 6, 64, 9, 7, 14, 31, 80, 51, 66, 61, 97, 14, 64, 53, 59, 10, 3, 71, 32]

set_option maxHeartbeats 12000000 in
private lemma chain (i : Fin 17) :
    (frob modulusCoeffs)^[2] (block i) = block (i.val+1) := by
  fin_cases i <;> decide +kernel

private lemma residue_step (i : Fin 34) : frob modulusCoeffs (residues i.castSucc) = residues i.succ := by
  simp only [residues,Fin.val_castSucc,Fin.val_succ]
  by_cases hi : i.val % 2 = 1
  · rw [hi,show (i.val+1)%2=0 by omega,show (i.val+1)/2=i.val/2+1 by omega]
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using chain ⟨i.val/2,by omega⟩
  · rw [show (i.val+1)%2=i.val%2+1 by omega,show (i.val+1)/2=i.val/2 by omega,
        Function.iterate_succ_apply']

private noncomputable def modulusPoly : F[X] := X ^ 34 + fromCoeffs F modulusCoeffs

private lemma modulus_degree : modulusPoly.natDegree = 34 := by
  have h := degree_le F modulusCoeffs
  have h' : (fromCoeffs F modulusCoeffs).natDegree < (X ^ 34 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    exact h.trans_lt (by decide)
  unfold modulusPoly
  rw [natDegree_add_eq_left_of_natDegree_lt h', natDegree_X_pow]

private lemma value_polynomial (q : F[X]) (l : List ℕ) :
    AdjoinRoot.mk q (fromCoeffs F l) = value (AdjoinRoot.of q) (AdjoinRoot.root q) l := by
  induction l with
  | nil => simp [fromCoeffs, value]
  | cons a l ih =>
    simp [fromCoeffs, value, ih, AdjoinRoot.mk_X]

private lemma modulus_root {q : F[X]} (hq : q ∣ modulusPoly) :
    (AdjoinRoot.root q) ^ modulusCoeffs.length =
      -value (AdjoinRoot.of q) (AdjoinRoot.root q) modulusCoeffs := by
  have h := (AdjoinRoot.mk_eq_zero (f := q)).mpr hq
  rw [modulusPoly, map_add, map_pow, AdjoinRoot.mk_X, value_polynomial] at h
  change (AdjoinRoot.root q) ^ 34 = _
  exact eq_neg_of_add_eq_zero_left h

private lemma residue_zero : residues 0 = List.replicate 32 0 ++ [1, 0] := by decide +kernel

private lemma residue_end : residues 34 = residues 0 := by decide +kernel

private lemma residue_length (i : Fin 35) : (residues i).length = modulusCoeffs.length := by
  induction i using Fin.induction with
  | zero => rw [residue_zero]; decide
  | succ i ih =>
    rw [← residue_step]
    unfold frob
    repeat' first | exact ih | apply length_mulList

private lemma residue_value {R : Type*} [CommRing R] (φ : F →+* R) (x : R)
    (hx : x ^ modulusCoeffs.length = -value φ x modulusCoeffs) (i : Fin 35) :
    value φ x (residues i) = x ^ (103 ^ i.val : ℕ) := by
  induction i using Fin.induction with
  | zero => rw [residue_zero, value_pad]; simp [value]
  | succ i ih =>
    rw [← residue_step i, value_frob φ x hx (residue_length _), ih,
      Fin.val_succ, Fin.val_castSucc, Nat.pow_succ, pow_mul]

private def residueDiff (i : Fin 35) : List ℕ := addList (residues i) (scaleList 102 (residues 0))

private lemma value_diff {R : Type*} [CommRing R] (φ : F →+* R) (x : R)
    (hx : x ^ modulusCoeffs.length = -value φ x modulusCoeffs) (i : Fin 35) :
    value φ x (residueDiff i) = x ^ (103 ^ i.val : ℕ) - x := by
  unfold residueDiff
  have hl : (residues i).length = (scaleList 102 (residues 0)).length := by
    rw [length_scaleList, residue_length, residue_length]
  have hcast : ((102 : ℕ) : F) = -1 := by decide +kernel
  rw [value_addList φ x hl, value_scaleList, hcast, map_neg, map_one,
    residue_value φ x hx i, residue_value φ x hx 0]
  simp [sub_eq_add_neg]

private lemma inverseCheck2 :
    mulList modulusCoeffs inverse2 (residueDiff 2) = List.replicate 33 0 ++ [1] := by decide +kernel

private lemma inverseCheck17 :
    mulList modulusCoeffs inverse17 (residueDiff 17) = List.replicate 33 0 ++ [1] := by decide +kernel

private lemma inverse_value {R : Type*} [CommRing R] (φ : F →+* R) (x : R)
    (hx : x ^ modulusCoeffs.length = -value φ x modulusCoeffs) (i : Fin 35) (u : List ℕ)
    (hu : u.length = modulusCoeffs.length)
    (hi : mulList modulusCoeffs u (residueDiff i) = List.replicate 33 0 ++ [1]) :
    value φ x u * (x ^ (103 ^ i.val : ℕ) - x) = 1 := by
  rw [← value_diff φ x hx, ← value_mulList φ x hx hu, hi, value_pad]
  simp [value]

private lemma divides_frobenius :
    modulusPoly ∣ (X ^ (103 ^ 34 : ℕ) - X : F[X]) := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  let x := AdjoinRoot.root modulusPoly
  change x ^ (103 ^ 34 : ℕ) = x
  have hx := modulus_root (q := modulusPoly) dvd_rfl
  have h := residue_value (AdjoinRoot.of modulusPoly) x hx 34
  rw [residue_end, residue_zero, value_pad] at h
  simpa [value] using h.symm

private lemma divisor_degrees {d : ℕ} (h : d ∣ 34) (hd : 0 < d) :
    d = 34 ∨ d ∣ 2 ∨ d ∣ 17 := by
  have htest : ∀ i : Fin 35, 0 < i.val → i.val ∣ 34 → i.val = 34 ∨ i.val ∣ 2 ∨ i.val ∣ 17 := by
    decide +kernel
  exact htest ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ hd h

private lemma normalized_irreducible : Irreducible modulusPoly := by
  have hpos : 0 < modulusPoly.natDegree := by rw [modulus_degree]; decide
  have hn : modulusPoly ≠ 0 := ne_zero_of_natDegree_gt hpos
  have hunit : ¬ IsUnit modulusPoly := by
    intro h
    have he := isUnit_iff_degree_eq_zero.mp h
    rw [degree_eq_natDegree hn, modulus_degree] at he
    norm_num at he
  obtain ⟨q, hq, hqdiv⟩ := WfDvdMonoid.exists_irreducible_factor hunit hn
  let : Fact (Irreducible q) := ⟨hq⟩
  have hcard : Nat.card F = 103 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have hdeg : q.natDegree ∣ 34 := by
    apply hq.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [hcard]
    exact hqdiv.trans divides_frobenius
  have impossible (i : Fin 35) (u : List ℕ) (hu : u.length = modulusCoeffs.length)
      (hi : mulList modulusCoeffs u (residueDiff i) = List.replicate 33 0 ++ [1])
      (h : q.natDegree ∣ i.val) : False := by
    have hd := hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h
    rw [hcard] at hd
    have he := (AdjoinRoot.mk_eq_zero (f := q)).mpr hd
    rw [map_sub, map_pow, AdjoinRoot.mk_X] at he
    have huv := inverse_value (AdjoinRoot.of q) (AdjoinRoot.root q) (modulus_root hqdiv) i u hu hi
    rw [he, mul_zero] at huv
    exact zero_ne_one huv
  have hEq : q.natDegree = 34 := by
    rcases divisor_degrees hdeg hq.natDegree_pos with he | h2 | h17
    · exact he
    · exact (impossible 2 inverse2 (by decide) inverseCheck2 h2).elim
    · exact (impossible 17 inverse17 (by decide) inverseCheck17 h17).elim
  obtain ⟨r, hr⟩ := hqdiv
  have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hn
  have hrDeg : r.natDegree = 0 := by
    have he := natDegree_mul hq.ne_zero hr0
    rw [← hr, modulus_degree, hEq] at he
    omega
  have hrUnit : IsUnit r := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hrDeg]
    rfl
  obtain ⟨u, rfl⟩ := hrUnit
  rw [hr]
  exact (irreducible_mul_units u).mpr hq

private lemma value_at_X (l : List ℕ) : value (C : F →+* F[X]) X l = fromCoeffs F l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [value, fromCoeffs, ih]

private lemma mod_irreducible : Irreducible (fromCoeffs F coefficients) := by
  have h := value_scaleList (C : F →+* F[X]) X 9 coefficients
  simp only [value_at_X] at h
  have hl : scaleList 9 coefficients = 1 :: modulusCoeffs := by decide +kernel
  rw [hl, fromCoeffs, Nat.cast_one, C_1, one_mul] at h
  change modulusPoly = C (↑(9 : ℕ) : F) * fromCoeffs F coefficients at h
  have hm := normalized_irreducible
  rw [h, mul_comm] at hm
  have hUnit : IsUnit (C (↑(9 : ℕ) : F)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide))
  obtain ⟨u, hu⟩ := hUnit
  rw [← hu] at hm
  exact (irreducible_mul_units u).mp hm

private lemma reduce_irreducible {p : ℤ[X]} (hp : p.IsPrimitive)
    (hl : (Int.castRingHom F) p.leadingCoeff ≠ 0)
    (hi : Irreducible (p.map (Int.castRingHom F))) : Irreducible p := by
  let f := Int.castRingHom F
  refine ⟨fun h => hi.not_isUnit (h.map (mapRingHom f)), ?_⟩
  intro a b hab
  have hab' : p.map f = a.map f * b.map f := by rw [hab, Polynomial.map_mul]
  have hcc : f a.leadingCoeff * f b.leadingCoeff ≠ 0 := by
    rw [← map_mul, ← leadingCoeff_mul, ← hab]
    exact hl
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hcc
  have aux (q : ℤ[X]) (hq : q ∣ p) (hqc : f q.leadingCoeff ≠ 0) (hqu : IsUnit (q.map f)) :
      IsUnit q := by
    have hdeg : (q.map f).natDegree = 0 := by
      have he := isUnit_iff_degree_eq_zero.mp hqu
      exact natDegree_eq_of_degree_eq_some he
    rw [natDegree_map_of_leadingCoeff_ne_zero f hqc] at hdeg
    rw [eq_C_of_natDegree_le_zero hdeg.le] at hq ⊢
    exact isUnit_C.mpr (hp _ hq)
  rcases hi.isUnit_or_isUnit hab' with hau | hbu
  · exact Or.inl (aux a ⟨b, hab⟩ ha hau)
  · exact Or.inr (aux b ⟨a, hab.trans (mul_comm a b)⟩ hb hbu)

private lemma rationals_irreducible : Irreducible (fromCoeffs ℚ coefficients) := by
  have hl : (Int.castRingHom F) (fromCoeffs ℤ coefficients).leadingCoeff ≠ 0 := by
    rw [leadingCoeff, degree_source ℤ (by norm_num), (source_top ℤ).1]
    decide +kernel
  have hi := reduce_irreducible primitive_source hl (by rw [coeffs_map]; exact mod_irreducible)
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitive_source).mp hi
  rwa [coeffs_map] at h

private lemma source_no_rotation (c u : ℂ) (hu : u ≠ 0)
    (h : Set.MapsTo (rotate c u) {z | (fromCoeffs ℂ coefficients).IsRoot z}
      {z | (fromCoeffs ℂ coefficients).IsRoot z}) : u = 1 := by
  let p := fromCoeffs ℂ coefficients
  have hSep : p.Separable := by
    change (fromCoeffs ℂ coefficients).Separable
    rw [← coeffs_map (algebraMap ℚ ℂ)]
    exact rationals_irreducible.separable.map
  have hne : p ≠ 0 := hSep.ne_zero
  have hInj : Function.Injective (rotate c u) := by
    intro x y he
    have hs : x - c = y - c := mul_left_cancel₀ hu (add_left_cancel he)
    exact sub_left_inj.mp hs
  apply source_asymmetry c u hu
  apply Multiset.eq_of_le_of_card_le _ (by simp)
  apply (Multiset.le_iff_subset ((Polynomial.nodup_roots hSep).map hInj)).mpr
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  exact (mem_roots hne).mpr (h ((mem_roots hne).mp hx))

end SolPB202966

theorem OMA.solution : type_of% @OMA.S_mo_202966.main := by
  exact ⟨SolPB202966.rotation_test, SolPB202966.rationals_irreducible, SolPB202966.source_no_rotation⟩
