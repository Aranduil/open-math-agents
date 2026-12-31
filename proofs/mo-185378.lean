import OMAStatements.S_mo_185378

open OMA.S_mo_185378
open scoped TensorProduct nonZeroDivisors

namespace Garland

variable {F : Type*} [Field F]

structure Pairing (F : Type*) [Field F] where
  B : Fˣ → Fˣ → ℚ
  left : ∀ a b c, B (a*b) c = B a c + B b c
  right : ∀ a b c, B a (b*c) = B a b + B a c
  rel : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → B a b = 0

theorem reduction (h : ∀ p : Pairing F, ∀ a b, p.B a b = 0)
    (x : MilnorK2 F) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  rw [← isOfFinAddOrder_iff_nsmul_eq_zero, ← AddCommGroup.mem_torsion,
    ← Submodule.torsion_int]
  change x ∈ Submodule.torsion ℤ (MilnorK2 F)
  rw [Submodule.mem_torsion_iff, ← IsLocalizedModule.eq_zero_iff ℤ⁰
    (TensorProduct.mk ℤ ℚ (MilnorK2 F) 1)]
  by_contra hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  let g : MilnorK2 F →ₗ[ℤ] ℚ :=
    (l.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ _ 1)
  let f := g.comp (steinberg F).mkQ
  let p : Pairing F := {
    B := fun a b => f (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b)
    left := by
      intro a b c
      rw [ofMul_mul, TensorProduct.add_tmul, map_add]
    right := by
      intro a b c
      rw [ofMul_mul, TensorProduct.tmul_add, map_add]
    rel := by
      intro a b hab
      have hm : (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) ∈ steinberg F :=
        Submodule.subset_span ⟨a,b,hab,rfl⟩
      have he : (steinberg F).mkQ (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hm
      exact (congrArg g he).trans (map_zero g) }
  apply hl
  change g x = 0
  refine Submodule.Quotient.induction_on _ x fun t => ?_
  change f t = 0
  refine TensorProduct.induction_on t (map_zero f) ?_ ?_
  · exact fun a b => h p a.toMul b.toMul
  · intro a b ha hb
    rw [map_add, ha, hb, add_zero]

namespace Pairing

variable (p : Pairing F)

theorem one_left (a : Fˣ) : p.B 1 a = 0 := by
  have h := p.left 1 1 a
  rw [one_mul] at h
  linarith

theorem one_right (a : Fˣ) : p.B a 1 = 0 := by
  have h := p.right a 1 1
  rw [one_mul] at h
  linarith

theorem inv_left (a b : Fˣ) : p.B a⁻¹ b = -p.B a b := by
  have h := p.left a a⁻¹ b
  rw [mul_inv_cancel, p.one_left] at h
  linarith

theorem inv_right (a b : Fˣ) : p.B a b⁻¹ = -p.B a b := by
  have h := p.right a b b⁻¹
  rw [mul_inv_cancel, p.one_right] at h
  linarith

theorem neg_right (a b : Fˣ) : p.B a (-b) = p.B a b := by
  have h := p.right a (-b) (-b)
  rw [neg_mul_neg, p.right] at h
  linarith

theorem diagonal (a : Fˣ) : p.B a a = 0 := by
  by_cases ha : a = 1
  · rw [ha, p.one_left]
  have hn : 1 - (a : F) ≠ 0 := sub_ne_zero.mpr (fun h => ha (Units.ext h.symm))
  let b := Units.mk0 (1 - (a : F)) hn
  have h := p.rel a b (by change (a : F) + (1 - (a : F)) = 1; ring)
  have k := p.rel a⁻¹ (-(b * a⁻¹)) (by
    rw [Units.val_neg, Units.val_mul]
    change (↑a⁻¹ : F) + -((1 - (a : F)) * ↑a⁻¹) = 1
    rw [sub_mul, one_mul, Units.mul_inv]
    ring)
  rw [p.inv_left, p.neg_right, p.right, p.inv_right, h] at k
  linarith

theorem skew (a b : Fˣ) : p.B a b = -p.B b a := by
  have h := p.diagonal (a*b)
  rw [p.left, p.right, p.right, p.diagonal, p.diagonal] at h
  linarith

end Pairing
end Garland

namespace Garland.Pairing
variable {F : Type*} [Field F] (p : Pairing F)

theorem triangle (a b c : Fˣ) (h : (a : F) + (b : F) = (c : F)) :
    p.B a b = p.B a c - p.B b c := by
  have e := p.rel (a*c⁻¹) (b*c⁻¹) (by
    rw [Units.val_mul, Units.val_mul, ← add_mul, h, Units.mul_inv])
  rw [p.left, p.right, p.right, p.inv_right, p.inv_left, p.inv_left,
      p.inv_right, p.diagonal, p.skew c b] at e
  linarith

end Garland.Pairing
namespace Garland
open Matrix
noncomputable section
variable {F : Type*} [Field F]

abbrev Vec (F : Type*) [Field F] := {v : Fin 2 → F // v ≠ 0}

def det (v w : Fin 2 → F) : F := v 0 * w 1 - v 1 * w 0

theorem det_flip (v w : Fin 2 → F) : det v w = -det w v := by unfold det; ring

theorem det_smul (a : F) (v w : Fin 2 → F) : det (a • v) w = a * det v w := by
  simp [det]; ring

theorem proportional (v w : Vec F) (h : det v.val w.val = 0) :
    ∃ a : Fˣ, w.val = (a : F) • v.val := by
  have H : ∃ a : F, w.val = a • v.val := by
    unfold det at h
    by_cases hv : v.val 0 = 0
    · have hv' : v.val 1 ≠ 0 := fun h' => v.2 (by ext i; fin_cases i <;> simp [hv, h'])
      have hw : w.val 0 = 0 := by
        rw [hv, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hv'
      refine ⟨w.val 1 / v.val 1, ?_⟩
      ext i; fin_cases i <;> simp [hv, hw, div_mul_cancel₀ _ hv']
    · refine ⟨w.val 0 / v.val 0, ?_⟩
      ext i; fin_cases i
      · exact (div_mul_cancel₀ _ hv).symm
      · change w.val 1 = w.val 0 / v.val 0 * v.val 1
        field_simp
        linear_combination h
  obtain ⟨a, ha⟩ := H
  have hn : a ≠ 0 := fun e => w.2 (by rw [ha, e, zero_smul])
  exact ⟨Units.mk0 _ hn, ha⟩

def ratio (v w : Vec F) : Fˣ :=
  open Classical in if h : det v.val w.val = 0 then (proportional v w h).choose else 1

theorem ratio_of (v w : Vec F) (a : Fˣ) (h : w.val = (a : F) • v.val) :
    ratio v w = a := by
  have e : det v.val w.val = 0 := by rw [det_flip, h, det_smul]; simp [det, mul_comm]
  unfold ratio
  rw [dif_pos e]
  apply Units.ext
  exact smul_left_injective F v.2 ((proportional v w e).choose_spec.symm.trans h)

def unit (x : F) : Fˣ := open Classical in if h : x = 0 then 1 else Units.mk0 x h

theorem unit_eq {x : F} (h : x ≠ 0) : (unit x : F) = x := by simp [unit,h]

theorem unit_neg (x : F) (h : x ≠ 0) : unit (-x) = -unit x := by
  apply Units.ext
  rw [unit_eq (neg_ne_zero.mpr h), Units.val_neg, unit_eq h]

namespace Pairing

variable (p : Pairing F)
def tri (a b c : Fˣ) := p.B a b + p.B b c + p.B c a

theorem neg_left (a b : Fˣ) : p.B (-a) b = p.B a b := by
  rw [p.skew, p.neg_right, p.skew b, neg_neg]

def C (v w z : Vec F) : ℚ :=
  open Classical in
  if det v.val w.val = 0 ∧ det v.val z.val = 0 then -p.B (ratio v w) (ratio v z)
  else p.tri (unit (det v.val w.val)) (unit (det w.val z.val)) (unit (det z.val v.val))

theorem C_line (v w z : Vec F) (a b : Fˣ) (hw : w.val = (a : F) • v.val)
    (hz : z.val = (b : F) • v.val) : p.C v w z = -p.B a b := by
  have E : ∀ (c : F), det v.val (c • v.val) = 0 := by
    intro c; rw [det_flip, det_smul]; simp [det, mul_comm]
  unfold C
  rw [if_pos (by rw [hw, hz]; exact ⟨E _, E _⟩), ratio_of v w a hw, ratio_of v z b hz]

theorem C_pair (v w z : Vec F) (a : Fˣ) (hw : w.val = (a : F) • v.val)
    (hz : det v.val z.val ≠ 0) :
    p.C v w z = p.B a (unit (det v.val z.val)) := by
  have e : det v.val w.val = 0 := by rw [det_flip, hw, det_smul]; simp [det, mul_comm]
  have e' : unit (det w.val z.val) = a * unit (det v.val z.val) := by
    apply Units.ext
    rw [hw, det_smul, unit_eq (mul_ne_zero a.ne_zero hz), Units.val_mul, unit_eq hz]
  unfold C tri
  rw [if_neg (fun h => hz h.2), e, e', det_flip z.val, unit_neg _ hz,
      show unit (0:F) = 1 by simp [unit], p.one_left, p.one_right, p.neg_right,
      p.left, p.diagonal, add_zero, add_zero, zero_add]

theorem tri_rev (a b c : Fˣ) : p.tri b a c = -p.tri a b c := by
  unfold tri
  rw [p.skew b a, p.skew a c, p.skew c b]
  ring

theorem C_rot (v w z : Vec F) : p.C v w z = p.C w z v := by
  by_cases h : det v.val w.val = 0
  · obtain ⟨a, ha⟩ := proportional v w h
    by_cases k : det v.val z.val = 0
    · obtain ⟨b, hb⟩ := proportional v z k
      rw [p.C_line v w z a b ha hb, p.C_line w z v (b * a⁻¹) a⁻¹
        (by rw [ha, hb, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one])
        (by rw [ha, smul_smul, Units.inv_mul, one_smul]), p.left, p.diagonal,
        p.inv_right, p.skew b a]
      ring
    · have k' : det w.val z.val ≠ 0 := by rw [ha, det_smul]; exact mul_ne_zero a.ne_zero k
      unfold C tri
      rw [if_neg (fun e => k e.2), if_neg (fun e => k' e.1)]
      ring
  · have h' : det w.val v.val ≠ 0 := by rw [det_flip]; exact neg_ne_zero.mpr h
    unfold C tri
    rw [if_neg (fun e => h e.1), if_neg (fun e => h' e.2)]
    ring

theorem C_swap (v w z : Vec F) : p.C v w z = -p.C v z w := by
  unfold C
  by_cases h : det v.val w.val = 0 ∧ det v.val z.val = 0
  · rw [if_pos h, if_pos h.symm, p.skew (ratio v w)]
  rw [if_neg h, if_neg (mt And.symm h), det_flip z.val v.val, det_flip w.val z.val,
      det_flip v.val w.val]
  have hh (x : F) (a : Fˣ) :
      p.B a (unit (-x)) = p.B a (unit x) ∧ p.B (unit (-x)) a = p.B (unit x) a := by
    by_cases hx : x = 0
    · simp [hx]
    rw [unit_neg _ hx, p.neg_right, p.neg_left]; exact ⟨rfl,rfl⟩
  unfold tri
  simp only [(hh _ _).1, (hh _ _).2]
  rw [p.skew (unit (det v.val z.val)) (unit (det z.val w.val)),
      p.skew (unit (det z.val w.val)) (unit (det w.val v.val)),
      p.skew (unit (det w.val v.val)) (unit (det v.val z.val))]
  ring

theorem C_first (v w z : Vec F) : p.C w v z = -p.C v w z := by
  rw [p.C_rot w v, p.C_swap v z]

def four (v w z t : Vec F) := p.C w z t - p.C v z t + p.C v w t - p.C v w z

theorem flip12 (v w z t : Vec F) : p.four v w z t = -p.four w v z t := by
  unfold four
  rw [p.C_first v w t, p.C_first v w z]; ring

theorem flip23 (v w z t : Vec F) : p.four v w z t = -p.four v z w t := by
  unfold four
  rw [p.C_first w z t, p.C_swap v z w]; ring

theorem flip34 (v w z t : Vec F) : p.four v w z t = -p.four v w t z := by
  unfold four
  rw [p.C_swap w t z, p.C_swap v t z]; ring

theorem four3 (v w z t : Vec F) (h : det v.val w.val = 0) (k : det v.val z.val = 0) :
    p.four v w z t = 0 := by
  obtain ⟨a,ha⟩ := proportional v w h
  obtain ⟨b,hb⟩ := proportional v z k
  have hz : z.val = ((b * a⁻¹ : Fˣ) : F) • w.val := by
    rw [ha, hb, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  unfold four
  by_cases l : det v.val t.val = 0
  · obtain ⟨c,hc⟩ := proportional v t l
    have ht : t.val = ((c * a⁻¹ : Fˣ) : F) • w.val := by
      rw [ha, hc, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [p.C_line w z t _ _ hz ht, p.C_line v z t b c hb hc, p.C_line v w t a c ha hc,
        p.C_line v w z a b ha hb, p.left, p.right, p.right, p.diagonal, p.inv_left,
        p.inv_right, p.skew b a]; ring
  have l' : det w.val t.val ≠ 0 := by rw [ha, det_smul]; exact mul_ne_zero a.ne_zero l
  have he : unit (det w.val t.val) = a * unit (det v.val t.val) := by
    apply Units.ext
    rw [unit_eq l', ha, det_smul, Units.val_mul, unit_eq l]
  rw [p.C_pair w z t _ hz l', p.C_pair v z t b hb l, p.C_pair v w t a ha l,
    p.C_line v w z a b ha hb, he, p.left, p.right, p.right, p.inv_left,
    p.inv_left, p.diagonal, p.skew b a]
  ring

theorem four2 (v w z t : Vec F) (h : det v.val w.val = 0) : p.four v w z t = 0 := by
  by_cases k : det v.val z.val = 0
  · exact p.four3 v w z t h k
  by_cases l : det v.val t.val = 0
  · rw [p.flip34, p.four3 v w t z h l, neg_zero]
  obtain ⟨a,ha⟩ := proportional v w h
  have k' : det w.val z.val ≠ 0 := by rw [ha, det_smul]; exact mul_ne_zero a.ne_zero k
  have m (x : Vec F) (hx : det v.val x.val ≠ 0) :
      unit (det w.val x.val) = a * unit (det v.val x.val) := by
    apply Units.ext
    rw [ha, det_smul, unit_eq (mul_ne_zero a.ne_zero hx), Units.val_mul, unit_eq hx]
  unfold four
  rw [p.C_pair v w t a ha l, p.C_pair v w z a ha k]
  unfold C tri
  rw [if_neg (fun e => k' e.1), if_neg (fun e => k e.1), det_flip t.val w.val,
    det_flip t.val v.val, unit_neg _ l, unit_neg _ (by rw [ha, det_smul]; exact mul_ne_zero a.ne_zero l),
    m z k, m t l]
  simp only [p.neg_left, p.neg_right, p.left, p.right, p.diagonal]
  rw [p.skew _ a, p.skew (unit (det v.val t.val)) a]
  ring

theorem C_generic (v w z : Vec F) (h : det v.val w.val ≠ 0)
    (k : det v.val z.val ≠ 0) :
    p.C v w z = p.tri (unit (det v.val w.val)) (unit (det w.val z.val))
      (unit (det v.val z.val)) := by
  unfold C tri
  rw [if_neg (fun e => h e.1), det_flip z.val v.val, unit_neg _ k, p.neg_left, p.neg_right]

theorem cocycle (v w z t : Vec F) : p.four v w z t = 0 := by
  by_cases A : det v.val w.val = 0
  · exact p.four2 v w z t A
  by_cases B : det v.val z.val = 0
  · rw [p.flip23, p.four2 v z w t B, neg_zero]
  by_cases C : det v.val t.val = 0
  · rw [p.flip34, p.flip23, p.four2 v t w z C, neg_zero, neg_zero]
  by_cases D : det w.val z.val = 0
  · rw [p.flip12, p.flip23, p.four2 w z v t D, neg_zero, neg_zero]
  by_cases E : det w.val t.val = 0
  · rw [p.flip12, p.flip34, p.flip23, p.four2 w t v z E, neg_zero, neg_zero, neg_zero]
  by_cases H : det z.val t.val = 0
  · rw [p.flip23, p.flip12, p.flip34, p.flip23, p.four2 z t v w H]
    simp
  have h := p.triangle
    (unit (det v.val w.val) * unit (det z.val t.val))
    (unit (det v.val t.val) * unit (det w.val z.val))
    (unit (det v.val z.val) * unit (det w.val t.val)) (by
      simp only [Units.val_mul, unit_eq A, unit_eq B, unit_eq C, unit_eq D, unit_eq E, unit_eq H]
      unfold det; ring)
  unfold four
  rw [p.C_generic w z t D E, p.C_generic v z t B C, p.C_generic v w t A C,
      p.C_generic v w z A B]
  unfold tri
  simp only [p.left, p.right] at h
  generalize unit (det v.val w.val) = a, unit (det v.val z.val) = b,
      unit (det v.val t.val) = c, unit (det w.val z.val) = d,
      unit (det w.val t.val) = e, unit (det z.val t.val) = f at *
  linarith [p.skew a c, p.skew a b, p.skew d f, p.skew b d, p.skew d e,
    p.skew e f, p.skew c e, p.skew b f, p.skew c f, p.skew b c, p.skew a e,
    p.skew a d]

end Pairing

structure Cycle (X : Type*) where
  c : X → X → X → ℝ
  rot : ∀ x y z, c x y z = c y z x
  neg : ∀ x y z, c y x z = - c x y z
  δ : ∀ x y z w, c y z w - c x z w + c x y w - c x y z = 0

namespace Cycle
variable {X : Type*} (K : Cycle X)

def square (x y z t : X) := K.c x y t - K.c x z t

lemma addh (x y z t u v : X) :
    K.square x y z t + K.square y u t v =
      K.square x u z v + K.c x y u - K.c z t v := by
  unfold square
  linarith [K.δ x y u v, K.δ x z t v, K.δ x y t v]

lemma change_base (x y z t x' y' z' t' : X) :
    K.square x y z t - K.square x' y' z' t' =
    K.square x y x' y' - K.square z t z' t' - K.square x z x' z' + K.square y t y' t' := by
  unfold square
  linarith [K.δ x y t t', K.δ x z t t', K.δ x y y' t', K.δ x z z' t',
    K.δ x x' y' t', K.δ x x' z' t']

lemma inv (x y z t : X) {f : X → X}
    (hf : ∀ a b c, K.c (f a) (f b) (f c) = K.c a b c) :
    K.square (f x) (f y) (f z) (f t) = K.square x y z t := by
  simp only [square, hf]

variable {A : Type*} [CommGroup A] {f : A → X}

def form (K : Cycle X) (f : A → X) (a b : A) : ℝ :=
  K.square (f 1) (f a) (f b) (f (a*b))

def invariant (K : Cycle X) (f : A → X) :=
  ∀ a b c d, K.c (f (a*b)) (f (a*c)) (f (a*d)) = K.c (f b) (f c) (f d)

theorem skew (a b : A) : K.form f a b = -K.form f b a := by
  unfold form square
  rw [mul_comm a b]
  ring

theorem left (hf : K.invariant f) (a b c : A) :
    K.form f (a*b) c = K.form f a c + K.form f b c := by
  unfold form
  have h := K.addh (f 1) (f a) (f c) (f (a*c)) (f (a*b)) (f (a*b*c))
  have h1 := hf c 1 a (a*b)
  rw [mul_one, mul_comm c a, mul_comm c (a*b)] at h1
  have h2 := hf a 1 b (b*c)
  have h3 := hf a 1 c (b*c)
  rw [mul_one, ← mul_assoc] at h2 h3
  unfold square at *
  linarith

theorem right (hf : K.invariant f) (a b c : A) :
    K.form f a (b*c) = K.form f a b + K.form f a c := by
  rw [K.skew a, K.left hf, K.skew b a, K.skew c a]
  ring

theorem inv_left (hf : K.invariant f) (a b : A) :
    K.form f a⁻¹ b = -K.form f a b := by
  have h := K.left hf a a⁻¹ b
  have h' := K.left hf 1 1 b
  rw [mul_inv_cancel] at h
  rw [mul_one] at h'
  linarith

theorem pow_left (hf : K.invariant f) (a b : A) (n : ℕ) :
    K.form f (a^n) b = (n:ℝ) * K.form f a b := by
  induction n with
  | zero =>
    have h := K.left hf 1 1 b
    rw [mul_one] at h
    rw [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, K.left hf, ih, Nat.cast_succ]; ring

theorem refl_zero (hf : K.invariant f) (a b : A)
    (h : K.form f a⁻¹ b = K.form f a b) : K.form f a b = 0 := by
  rw [K.inv_left hf] at h
  linarith

end Cycle

open NumberField
open scoped NumberField nonZeroDivisors
variable [NumberField F]

def orderClass (F : Type*) [Field F] [NumberField F] := Nat.card (ClassGroup (𝓞 F))

lemma orderClass_pos : 0 < orderClass F := Nat.card_pos

lemma principalPower (I : Ideal (𝓞 F)) (hi : I ≠ 0) :
    ∃ x : 𝓞 F, I ^ orderClass F = Ideal.span {x} := by
  let J : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
  have h : ClassGroup.mk0 (J ^ orderClass F) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one'
  have h' : (I ^ orderClass F).IsPrincipal := (ClassGroup.mk0_eq_one_iff
    (show I ^ orderClass F ∈ (Ideal (𝓞 F))⁰ from (J ^ orderClass F).2)).mp h
  exact h'.principal

def Basic (x : 𝓞 F) :=
  IsUnit x ∨ ∃ I : Ideal (𝓞 F), Prime I ∧ I ^ orderClass F = Ideal.span {x}

omit [NumberField F] in
theorem unit_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : unit (a*b) = unit a * unit b := by
  apply Units.ext
  rw [Units.val_mul, unit_eq ha, unit_eq hb, unit_eq (mul_ne_zero ha hb)]

omit [NumberField F] in
theorem unit_val (a : Fˣ) : unit (a : F) = a := Units.ext (unit_eq a.ne_zero)

omit [NumberField F] in
lemma intMul (a b : 𝓞 F) : ((a * b : 𝓞 F) : F) = (a:F) * (b:F) := rfl
omit [NumberField F] in
lemma intPow (a : 𝓞 F) (n : ℕ) : ((a ^ n : 𝓞 F) : F) = (a:F) ^ n := map_pow (algebraMap (𝓞 F) F) a n

lemma generate (P : Fˣ → Prop)
    (pm : ∀ a b, P a → P b → P (a*b)) (pi : ∀ a, P a → P a⁻¹)
    (pp : ∀ a, P (a ^ orderClass F) → P a)
    (pb : ∀ a : 𝓞 F, a ≠ 0 → Basic a → P (unit (a:F))) (x : Fˣ) : P x := by
  have aux (I : Ideal (𝓞 F)) : ∀ a : 𝓞 F, a ≠ 0 →
      I ^ orderClass F = Ideal.span {a} → P (unit (a:F)) := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro a ha e
      rw [zero_pow orderClass_pos.ne'] at e
      exact (ha (Ideal.span_singleton_eq_bot.mp e.symm)).elim
    | h₂ I h =>
      intro a ha e
      apply pb a ha
      left
      rw [← Ideal.span_singleton_eq_top, ← e]
      exact Ideal.isUnit_iff.mp (h.pow _)
    | h₃ I J hI hJ ih =>
      intro a ha e
      obtain ⟨c,hc⟩ := principalPower I hI
      obtain ⟨b,hb⟩ := principalPower J hJ.ne_zero
      have bc : Ideal.span {b*c} = Ideal.span {a} := by
        rw [← Ideal.span_singleton_mul_span_singleton, ← hb, ← hc, ← mul_pow, e]
      obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp bc
      have hn : b*c ≠ 0 := fun h => ha (by rw [← hu, h, zero_mul])
      have bn := left_ne_zero_of_mul hn
      have cn := right_ne_zero_of_mul hn
      have nz (d : 𝓞 F) (hd : d ≠ 0) : (d : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd
      rw [← hu, intMul, unit_mul (nz _ hn) (nz _ u.ne_zero),
        intMul, unit_mul (nz _ bn) (nz _ cn)]
      exact pm _ _ (pm _ _ (pb _ bn (.inr ⟨J,hJ,hb⟩)) (ih _ cn hc))
        (pb _ u.ne_zero (.inl u.isUnit))
  have z (a : 𝓞 F) (ha : (a:F) ≠ 0) : P (unit (a:F)) := by
    apply pp
    have hk : unit (a:F) ^ orderClass F = unit ((a ^ orderClass F : 𝓞 F) : F) := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, unit_eq ha, intPow, unit_eq (pow_ne_zero _ ha)]
    rw [hk]
    exact aux (Ideal.span {a}) _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.mp ha))
      (Ideal.span_singleton_pow _ _)
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective (𝓞 F) (x:F)
  have m : (a:F) / (b:F) ≠ 0 := hab.symm ▸ x.ne_zero
  have ha : (a:F) ≠ 0 := fun h => m (by rw [h, zero_div])
  have hb : (b:F) ≠ 0 := fun h => m (by rw [h, div_zero])
  have e : x = unit (a:F) * (unit (b:F))⁻¹ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, unit_eq ha, unit_eq hb, ← div_eq_mul_inv]
    exact hab.symm
  rw [e]
  exact pm _ _ (z a ha) (pi _ (z b hb))

lemma finitePlaces {X : Type*} (K : Cycle X) (f : Fˣ → X) (hf : K.invariant f)
    (h : ∀ a b : 𝓞 F, a ≠ 0 → b ≠ 0 → IsCoprime a b →
      K.form f (unit (a:F)) (unit (b:F)) = 0) (x y : Fˣ) : K.form f x y = 0 := by
  have co {a b : 𝓞 F} (u : IsUnit a) : IsCoprime a b := by
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv'.mp u
    exact ⟨c,0,by rw [zero_mul, add_zero, hc]⟩
  have gen (y : Fˣ) (hy : ∀ a : 𝓞 F, a ≠ 0 → Basic a → K.form f (unit (a:F)) y = 0)
      (x : Fˣ) : K.form f x y = 0 := by
    refine generate (fun x => K.form f x y = 0) ?_ ?_ ?_ hy x
    · intro a b a0 b0
      rw [K.left hf, a0, b0, add_zero]
    · intro a a0
      rw [K.inv_left hf, a0, neg_zero]
    · intro a a0
      rw [K.pow_left hf] at a0
      exact (mul_eq_zero.mp a0).resolve_left (by exact_mod_cast orderClass_pos (F:=F) |>.ne')
  apply gen y _ x
  intro a ha hA
  rw [K.skew, neg_eq_zero]
  apply gen _ _ y
  intro b hb hB
  rcases hA with u | ⟨I,hi,ei⟩
  · exact h b a hb ha (co u).symm
  rcases hB with u | ⟨J,hj,ej⟩
  · exact h b a hb ha (co u)
  by_cases e : I = J
  · subst J
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (ei.symm.trans ej)
    have hn : (u.val : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
    rw [← hu, intMul, unit_mul (RingOfIntegers.coe_ne_zero_iff.mpr ha) hn, K.left hf,
      h _ _ u.ne_zero ha (co u.isUnit)]
    linarith [K.skew (f:=f) (unit (a:F)) (unit (a:F))]
  apply h _ _ hb ha
  have := (Ideal.isPrime_of_prime hi).isMaximal hi.ne_zero
  have := (Ideal.isPrime_of_prime hj).isMaximal hj.ne_zero
  rw [← Ideal.isCoprime_span_singleton_iff, ← ei, ← ej]
  exact (Ideal.isCoprime_of_isMaximal (Ne.symm e)).pow

section
variable {R : Type*} [CommRing R]
abbrev S (R : Type*) [CommRing R] := SpecialLinearGroup (Fin 2) R

lemma entry (x y : S R) (i j : Fin 2) :
    (x*y) i j = x i 0 * y 0 j + x i 1 * y 1 j :=
  by change (x.val * y.val) i j = _; rw [Matrix.mul_apply, Fin.sum_univ_two]

def dg : Rˣ →* S R where
  toFun a := ⟨!![(a:R), 0; 0, (↑a⁻¹:R)], by simp [det_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext
    change _ = (Matrix.of ![![(a:R), 0], ![0, (↑a⁻¹:R)]] * Matrix.of ![![(b:R), 0], ![0, (↑b⁻¹:R)]])
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma dg_apply (a : Rˣ) (i j : Fin 2) : dg a i j = !![(a:R), 0; 0, (↑a⁻¹:R)] i j := rfl

def Stable {G : Type*} [Group G] (K : Cycle G) :=
  ∀ g x y z, K.c (g*x) (g*y) (g*z) = K.c x y z

lemma Stable.diag {K : Cycle (S R)} (h : Stable K) : K.invariant dg := by
  intro a b c d
  simp only [map_mul, h _ _ _ _]

end

omit [NumberField F] in
def integral (g : S F) := ∀ i j, ∃ x : 𝓞 F, (x:F) = g i j

omit [NumberField F] in
lemma integral_flip (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0) (h : IsCoprime a b) :
    ∃ g : S F, integral g ∧
      integral (dg (unit (a:F)) * g * dg (unit (a:F))) ∧
      integral (dg (unit (b:F))⁻¹ * g * dg (unit (b:F))) ∧
      integral (dg (((unit (a:F))⁻¹ * unit (b:F))⁻¹) * g * dg (unit (a:F) * unit (b:F))) := by
  obtain ⟨u,v,hu⟩ := h.pow (m:=4) (n:=2)
  let w := u * (1 + v*b^2)
  let g : S F := ⟨!![(a:F)^2, (v:F) * (b:F)^2;
      -((v:F) * (b:F)^2), (w:F) * (a:F)^2], by
    have he := congrArg (algebraMap (𝓞 F) F) hu
    simp only [map_add, map_mul, map_pow, map_one] at he
    change (u:F) * (a:F)^4 + (v:F) * (b:F)^2 = 1 at he
    have hw : (w:F) = (u:F) * (1 + (v:F) * (b:F)^2) := by
      change (algebraMap (𝓞 F) F) (u * (1 + v * b^2)) = _
      rw [map_mul, map_add, map_one, map_mul, map_pow]
    simp [det_fin_two, hw]
    linear_combination (1 + (v:F)*(b:F)^2) * he⟩
  have hn : (a:F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have hm : (b:F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  have step (x y : Fˣ) (p q r s : 𝓞 F)
      (e₁ : (p:F) = (x:F) * ((a:F)^2) * (y:F))
      (e₂ : (q:F) = (x:F) * ((v:F) * (b:F)^2) * (y:F)⁻¹)
      (e₃ : (r:F) = (x:F)⁻¹ * ((v:F) * (b:F)^2) * (y:F))
      (e₄ : (s:F) = (x:F)⁻¹ * ((w:F) * (a:F)^2) * (y:F)⁻¹) :
      integral (dg x * g * dg y) := by
    intro i j
    fin_cases i <;> fin_cases j
    refine ⟨p, ?_⟩
    rotate_left
    refine ⟨q, ?_⟩
    rotate_left
    refine ⟨-r, ?_⟩
    rotate_left
    refine ⟨s, ?_⟩
    all_goals simp only [entry, dg_apply]; simp [g, Units.val_inv_eq_inv_val,
      e₁, e₂, e₃, e₄, show ((-r : 𝓞 F):F) = -(r:F) from rfl]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · simpa using step 1 1 (a^2) (v*b^2) (v*b^2) (w*a^2)
      (by simp [intPow]) (by simp [intMul, intPow]) (by simp [intMul, intPow])
      (by simp [intMul, intPow])
  · apply step _ _ (a^4) (v*b^2) (v*b^2) w
    all_goals simp only [intMul, intPow, unit_eq hn]; field_simp
  · apply step _ _ (a^2) v (v*b^4) (w*a^2)
    all_goals simp only [intMul, intPow, Units.val_inv_eq_inv_val, unit_eq hm]; field_simp
  · apply step _ _ (a^4) v (v*b^4) w
    all_goals simp only [intMul, intPow, Units.val_inv_eq_inv_val, Units.val_mul,
      unit_eq hn, unit_eq hm]; field_simp

theorem nonarch_zero (K : Cycle (S F)) (h : Stable K)
    (hI : ∀ x y z i j k, integral i → integral j → integral k →
      K.c (x*i) (y*j) (z*k) = K.c x y z) (x y : Fˣ) : K.form dg x y = 0 := by
  apply finitePlaces K dg h.diag _ x y
  intro a b ha hb hab
  obtain ⟨g,hg,h1,h2,h3⟩ := integral_flip a b ha hb hab
  apply K.refl_zero h.diag
  let A := unit (a:F)
  let B := unit (b:F)
  have m (s t u v : Fˣ) (hs : integral (dg (s⁻¹) * g * dg t))
      (hu : integral (dg (u⁻¹) * g * dg v)) :
      K.c (dg 1) (dg s) (dg u) = K.c (dg 1) (dg t) (dg v) := by
    rw [← hI _ _ _ _ _ _ hg hs hu, map_one, one_mul, map_inv, map_inv,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel, one_mul, ← h g 1 (dg t) (dg v), mul_one]
  have h1' : integral (dg ((A⁻¹)⁻¹) * g * dg A) := by rw [inv_inv]; exact h1
  exact congrArg₂ (· - ·) (m A⁻¹ A (A⁻¹*B) (A*B) h1' h3) (m B B (A⁻¹*B) (A*B) h2 h3)

open NumberField.mixedEmbedding
open scoped Classical
abbrev E (F : Type*) [Field F] := mixedSpace F

section
omit [NumberField F]
def scale (x : InfinitePlace F → ℝ) : (E F)ˣ :=
  ⟨(fun i => Real.exp (x i.1), fun i => Real.exp (x i.1)),
   (fun i => Real.exp (-x i.1), fun i => Real.exp (-x i.1)),
   by ext i <;> simp [Real.exp_neg, (Real.exp_pos _).ne'],
   by ext i <;> simp [Real.exp_neg, (Real.exp_pos _).ne']⟩

lemma scale_add (x y : InfinitePlace F → ℝ) : scale (x+y) = scale x * scale y := by
  apply Units.ext
  ext i <;> simp [scale, Real.exp_add]

lemma scale_zero : scale (0 : InfinitePlace F → ℝ) = 1 := by
  apply Units.ext; ext i <;> simp [scale]

lemma scale_neg (x : InfinitePlace F → ℝ) : scale (-x) = (scale x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← scale_add, neg_add_cancel, scale_zero]

lemma scale_norm (x : InfinitePlace F → ℝ) (w : InfinitePlace F) :
    normAtPlace w (scale x : E F) = Real.exp (x w) := by
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h]; simp [scale, abs_of_pos (Real.exp_pos _)]
  · rw [normAtPlace_apply_of_isComplex h]; simp [scale]

def swapAt (w : InfinitePlace F) : S (E F) :=
  let e : E F := (fun i => if i.1 = w then 1 else 0, fun i => if i.1 = w then 1 else 0)
  ⟨!![1-e,e;-e,1-e], by
    simp [det_fin_two]
    ext i <;> by_cases h : i.val = w <;> simp [e,h]⟩

def reflectAt (w : InfinitePlace F) (x : InfinitePlace F → ℝ) : InfinitePlace F → ℝ :=
  fun i => if i = w then -x i else x i

lemma swap_scale (w : InfinitePlace F) (x : InfinitePlace F → ℝ) :
    swapAt w * dg (scale x) = dg (scale (reflectAt w x)) * swapAt w := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [entry, entry]
  simp only [dg_apply, ← scale_neg]
  fin_cases i <;> fin_cases j <;> ext k <;> by_cases h : k.val = w <;>
    simp [scale, reflectAt, swapAt, h]

end

lemma Cycle.add_zero_bounded (f : ℝ → ℝ) (h : ∀ x y, f (x+y) = f x + f y)
    (hb : ∃ C, ∀ x, |x| ≤ 1 → |f x| ≤ C) (hz : f 1 = 0) (x : ℝ) : f x = 0 := by
  have n (x : ℝ) (m : ℕ) : f (m*x) = m * f x := by
    induction m with
    | zero => simp; linarith [h 0 0, show (0:ℝ) + 0 = 0 by ring, show f (0+0) = f 0 by simp]
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]; ring
  have z (k : ℤ) : f k = 0 := by
    have p (i : ℕ) : f i = 0 := by simpa [hz] using n 1 i
    cases k with
    | ofNat i => simpa using p i
    | negSucc i =>
      have j := h (↑(Int.negSucc i)) (↑(i+1 : ℕ))
      rw [show (↑(Int.negSucc i) : ℝ) + ↑(i+1 : ℕ) = 0 by push_cast; ring,
        p, add_zero] at j
      simpa using j.symm.trans (by simpa using p 0)
  obtain ⟨C,hC⟩ := hb
  by_contra hx
  obtain ⟨m,hm⟩ := exists_nat_gt (C / |f x|)
  have q := hC (m*x - ⌊m*x⌋) (by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (m*x), Int.lt_floor_add_one (m*x)])
  rw [sub_eq_add_neg, ← Int.cast_neg, h, z, add_zero, n, abs_mul, Nat.abs_cast] at q
  exact (not_lt_of_ge q) ((div_lt_iff₀ (abs_pos.mpr hx)).mp hm)

lemma arch_zero (K : Cycle (S (E F))) (h : Stable K)
    (hs : ∀ w x y z, K.c (x * swapAt w) (y * swapAt w) (z * swapAt w) = K.c x y z)
    (hb : ∀ b : (E F)ˣ, ∃ C, ∀ a : (E F)ˣ, ‖(a:E F)‖ ≤ Real.exp 1 →
       ‖(↑a⁻¹:E F)‖ ≤ Real.exp 1 → |K.form dg a b| ≤ C)
    (a b : (E F)ˣ) : K.form dg a b = 0 := by
  have inv := h.diag
  have f (x y : InfinitePlace F → ℝ) (b : (E F)ˣ) :
      K.form dg (scale (x+y)) b = K.form dg (scale x) b + K.form dg (scale y) b := by
    rw [scale_add, K.left inv]
  have r (w : InfinitePlace F) (x y : InfinitePlace F → ℝ) :
      K.form dg (scale (reflectAt w x)) (scale (reflectAt w y)) =
      K.form dg (scale x) (scale y) := by
    have m (x y : InfinitePlace F → ℝ) :
        K.c (dg 1) (dg (scale (reflectAt w x))) (dg (scale (reflectAt w y))) =
        K.c (dg 1) (dg (scale x)) (dg (scale y)) := by
      rw [map_one, ← hs w, one_mul, ← swap_scale, ← swap_scale, ← h (swapAt w) 1
        (dg (scale x)) (dg (scale y)), mul_one]
    have t : reflectAt w (x+y) = reflectAt w x + reflectAt w y := by
      ext i; by_cases e : i = w <;> simp [reflectAt,e,add_comm]
    unfold Cycle.form Cycle.square
    rw [← scale_add, ← t, ← scale_add, m, m]
  have bd (x : InfinitePlace F → ℝ) (hx : ∀ i, x i ≤ 1) :
      ‖(scale x : E F)‖ ≤ Real.exp 1 := by
    rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
    intro i _
    rw [scale_norm]; exact Real.exp_le_exp.mpr (hx _)
  let s (i : InfinitePlace F) (t : ℝ) : InfinitePlace F → ℝ := Pi.single i t
  have add (i : InfinitePlace F) (t u : ℝ) : s i (t+u) = s i t + s i u := by
    ext j; by_cases e : j = i <;> simp [s,e]
  have single (i j : InfinitePlace F) (t u : ℝ) :
      K.form dg (scale (s i t)) (scale (s j u)) = 0 := by
    by_cases e : i = j
    · subst j
      have aux (q : ℝ) (hq : K.form dg (scale (s i 1)) (scale (s i q)) = 0)
          (p : ℝ) : K.form dg (scale (s i p)) (scale (s i q)) = 0 := by
        refine Cycle.add_zero_bounded (fun x => K.form dg (scale (s i x)) (scale (s i q)))
          (fun x y => by rw [add, f]) ?_ hq p
        obtain ⟨C,hC⟩ := hb (scale (s i q))
        refine ⟨C, fun x hx => hC _ (bd _ ?_) ?_⟩
        · intro k; by_cases e : k = i <;> simp [s,e, (abs_le.mp hx).2]
        rw [← scale_neg]
        apply bd
        intro k
        by_cases e : k = i
        · simp [s,e]; linarith [(abs_le.mp hx).1]
        simp [s,e]
      apply aux
      rw [K.skew, neg_eq_zero]
      exact aux 1 (by linarith [K.skew (f:=dg) (scale (s i 1)) (scale (s i 1))]) u
    apply K.refl_zero inv
    have h₁ : reflectAt i (s i t) = -s i t := by
      ext k; by_cases l : k = i <;> simp [reflectAt,s,l]
    have h₂ : reflectAt i (s j u) = s j u := by
      ext k; by_cases l : k = i <;> simp [reflectAt,s,l,e]
    rw [← scale_neg, ← h₁]
    exact (congrArg (fun z => K.form dg (scale (reflectAt i (s i t))) (scale z)) h₂.symm).trans
      (r i _ _)
  have extend (b : (E F)ˣ)
      (h₀ : ∀ i t, K.form dg (scale (s i t)) b = 0) (a : (E F)ˣ) :
      K.form dg a b = 0 := by
    let x (w : InfinitePlace F) := Real.log (normAtPlace w (a:E F))
    have sum (T : Finset (InfinitePlace F)) :
        K.form dg (scale (∑ i ∈ T, s i (x i))) b = 0 := by
      induction T using Finset.induction_on with
      | empty => simpa [scale_zero] using K.pow_left inv 1 b 0
      | insert i T hi ih => rw [Finset.sum_insert hi, f, h₀, ih, add_zero]
    have z : (∑ i, s i (x i)) = x := by ext i; simp [s, Finset.sum_apply, Pi.single_apply]
    have hx := sum Finset.univ
    rw [z] at hx
    let c := a * (scale x)⁻¹
    have hc (i : InfinitePlace F) : normAtPlace i (c:E F) = 1 := by
      have hp : 0 < normAtPlace i (a:E F) :=
        lt_of_le_of_ne (normAtPlace_nonneg _ _) (a.isUnit.map (normAtPlace i)).ne_zero.symm
      dsimp [c]
      rw [← scale_neg, map_mul, scale_norm, Pi.neg_apply, Real.exp_neg,
        Real.exp_log hp, mul_inv_cancel₀ hp.ne']
    have hc' (i : InfinitePlace F) : normAtPlace i (↑c⁻¹:E F) = 1 := by
      have he : normAtPlace i ((c:E F) * (↑c⁻¹:E F)) = normAtPlace i 1 := congrArg _ c.val_inv
      rwa [map_mul, hc, one_mul, map_one] at he
    have pc (d : (E F)ˣ) (hd : ∀ i, normAtPlace i (d:E F) = 1) (n : ℕ) :
        ‖(↑(d^n) : E F)‖ ≤ Real.exp 1 := by
      rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
      intro i _
      rw [Units.val_pow_eq_pow_val, map_pow, hd, one_pow]
      exact Real.one_le_exp_iff.mpr zero_le_one
    obtain ⟨C,hC⟩ := hb b
    have hh : K.form dg c b = 0 := by
      by_contra hn
      obtain ⟨n,hn'⟩ := exists_nat_gt (C / |K.form dg c b|)
      have q := hC _ (pc c hc n) (by rw [← inv_pow]; exact pc _ hc' n)
      rw [K.pow_left inv, abs_mul, Nat.abs_cast] at q
      exact (not_lt_of_ge q) ((div_lt_iff₀ (abs_pos.mpr hn)).mp hn')
    unfold c at hh
    rwa [K.left inv, K.inv_left inv, hx, neg_zero, add_zero] at hh
  apply extend b _ a
  intro i t
  rw [K.skew, neg_eq_zero]
  exact extend _ (fun j u => single j i u t) b

def Cycle.pull {X Y : Type*} (K : Cycle X) (g : Y → X) : Cycle Y where
  c a b c := K.c (g a) (g b) (g c)
  rot _ _ _ := K.rot _ _ _
  neg _ _ _ := K.neg _ _ _
  δ _ _ _ _ := K.δ _ _ _ _

abbrev Both (F : Type*) [Field F] := S (E F) × S F
def bothD : ((E F)ˣ × Fˣ) →* Both F := dg.prodMap dg

def embU : Fˣ →* (E F)ˣ := Units.map (mixedEmbedding F).toMonoidHom

structure Transfer (p : Pairing F) where
  K : Cycle (Both F)
  stable : Stable K
  fin : ∀ x y z i j k, integral i → integral j → integral k →
    K.c (x*(1,i)) (y*(1,j)) (z*(1,k)) = K.c x y z
  arch : ∀ w x y z, K.c (x*(swapAt w,1)) (y*(swapAt w,1)) (z*(swapAt w,1)) = K.c x y z
  bd : ∀ b : (E F)ˣ, ∃ C, ∀ a : (E F)ˣ, ‖(a:E F)‖ ≤ Real.exp 1 →
    ‖(↑a⁻¹:E F)‖ ≤ Real.exp 1 → |K.form bothD (a,1) (b,1)| ≤ C
  eval : ∀ a b : Fˣ, K.form bothD (embU a,a) (embU b,b) = -2 * (p.B a b : ℝ)

def weyl {R : Type*} [CommRing R] : S R :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

lemma weyl_dg {R : Type*} [CommRing R] (a : Rˣ) :
    weyl * dg a = dg (a⁻¹) * weyl := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [entry, entry]
  simp only [dg_apply, inv_inv]
  fin_cases i <;> fin_cases j <;> simp [weyl]

theorem vanish (p : Pairing F) (T : Transfer p) (a b : Fˣ) : p.B a b = 0 := by
  let K := T.K
  have h : Stable K := T.stable
  have inv : K.invariant bothD := by
    intro a b c d
    simp only [map_mul, h _ _ _ _]
  have fin (x y : Fˣ) : K.form bothD (1,x) (1,y) = 0 := by
    have H : Stable (K.pull (fun g => (1,g))) := by
      intro g r s t
      simpa [Cycle.pull] using h (1,g) (1,r) (1,s) (1,t)
    have hi : ∀ r s t i j k, integral i → integral j → integral k →
        K.c (1,r*i) (1,s*j) (1,t*k) = K.c (1,r) (1,s) (1,t) := by
      intro r s t i j k hi hj hk
      simpa [K] using T.fin (1,r) (1,s) (1,t) i j k hi hj hk
    simpa [Cycle.form, Cycle.square, Cycle.pull, bothD, Prod.map] using
      nonarch_zero _ H hi x y
  have ar (x y : (E F)ˣ) : K.form bothD (x,1) (y,1) = 0 := by
    have H : Stable (K.pull (fun g => (g,1))) := by
      intro g r s t
      simpa [Cycle.pull] using h (g,1) (r,1) (s,1) (t,1)
    have hi : ∀ w r s t, K.c (r*swapAt w,1) (s*swapAt w,1) (t*swapAt w,1) =
        K.c (r,1) (s,1) (t,1) := by
      intro w r s t
      simpa [K] using T.arch w (r,1) (s,1) (t,1)
    have e (u v : (E F)ˣ) : K.form bothD (u,1) (v,1) =
        (K.pull (fun g => (g,1))).form dg u v := by
      simp [Cycle.form, Cycle.square, bothD, Prod.map, Cycle.pull]
    rw [e]
    exact arch_zero _ H hi (by simpa only [← e] using (show ∀ b : (E F)ˣ, ∃ C,
      ∀ a : (E F)ˣ, ‖(a:E F)‖ ≤ Real.exp 1 → ‖(↑a⁻¹:E F)‖ ≤ Real.exp 1 →
      |K.form bothD (a,1) (b,1)| ≤ C from T.bd)) x y
  have cross (x : Fˣ) (y : (E F)ˣ) : K.form bothD (1,x) (y,1) = 0 := by
    apply K.refl_zero inv
    have hw : integral (weyl : S F) := by
      intro i j; fin_cases i <;> fin_cases j
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨-1,rfl⟩
      · exact ⟨0,rfl⟩
    have e (u v w : (E F)ˣ × Fˣ) :
        K.c (bothD (u.1,u.2⁻¹)) (bothD (v.1,v.2⁻¹)) (bothD (w.1,w.2⁻¹)) =
        K.c (bothD u) (bothD v) (bothD w) := by
      have d (z : (E F)ˣ × Fˣ) :
          bothD (z.1,z.2⁻¹) * (1,weyl) = (1,weyl) * bothD z := by
        change (dg z.1 * 1, dg (z.2⁻¹) * weyl) = (1 * dg z.1, weyl * dg z.2)
        rw [mul_one, one_mul, weyl_dg]
      unfold K
      rw [← T.fin _ _ _ _ _ _ hw hw hw, d, d, d, T.stable]
    unfold Cycle.form Cycle.square
    simpa [bothD, Prod.map, Prod.mk_mul_mk] using congrArg₂ (· - ·) (e 1 (1,x) (y,x)) (e 1 (y,1) (y,x))
  have q := T.eval a b
  change K.form bothD _ _ = _ at q
  have split (u : Fˣ) : (embU u,u) = (embU u,1) * (1,u) := by simp
  rw [split a, split b, K.left inv, K.right inv, K.right inv, ar, fin, cross,
    K.skew (embU a,1) (1,b), cross] at q
  have : (p.B a b : ℝ) = 0 := by linarith
  exact_mod_cast this

section
variable {R : Type*} [CommRing R]

def up (t : R) : S R := ⟨!![1,t;0,1],by simp [det_fin_two]⟩
def lo (t : R) : S R := ⟨!![1,0;t,1],by simp [det_fin_two]⟩
lemma up_add (s t : R) : up (s+t) = up s * up t := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [entry]; fin_cases i <;> fin_cases j <;> simp [up,add_comm]
lemma lo_add (s t : R) : lo (s+t) = lo s * lo t := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [entry]; fin_cases i <;> fin_cases j <;> simp [lo]
@[simp] lemma up_zero : up (0:R) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [up]
@[simp] lemma lo_zero : lo (0:R) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [lo]

lemma diag_up (a : Rˣ) (t : R) :
    dg a * up t = up ((a:R)^2*t) * dg a := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [entry,entry]; simp only [dg_apply]
  fin_cases i <;> fin_cases j <;> simp [up, sq, mul_assoc, mul_comm]

lemma diag_lo (a : Rˣ) (t : R) :
    dg a * lo t = lo ((↑a⁻¹:R)^2*t) * dg a := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [entry,entry]; simp only [dg_apply]
  fin_cases i <;> fin_cases j <;> simp [lo, sq, mul_left_comm, mul_comm]

lemma diag_gen (a : Rˣ) :
    dg a = up (a:R) * lo (-(↑a⁻¹:R)) * up (a:R) * (up (-1) * lo 1 * up (-1)) := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  simp only [entry, dg_apply]
  fin_cases i <;> fin_cases j <;> simp [lo, up]

lemma det_eq (x : S R) : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  have h := x.prop; rwa [det_fin_two] at h

lemma gauss (x : S R) (a : Rˣ) (ha : x 0 0 = a) :
    x = lo (x 1 0 * (↑a⁻¹:R)) * dg a * up (x 0 1 * (↑a⁻¹:R)) := by
  have h := det_eq x
  rw [ha] at h
  apply Matrix.SpecialLinearGroup.ext; intro i j
  simp only [entry,dg_apply]
  fin_cases i <;> fin_cases j <;> simp [up,lo,ha,mul_assoc,mul_comm,mul_left_comm]
  apply a.isUnit.mul_right_cancel
  simpa [mul_add,mul_left_comm,mul_assoc,mul_comm,add_comm] using sub_eq_iff_eq_add.mp h

lemma use_el (P : S R → Prop) (pm : ∀ a b, P a → P b → P (a*b)) (u : ∀ t, P (up t))
    (l : ∀ t, P (lo t)) (x : S R) (hx : IsUnit (x 0 0)) : P x := by
  obtain ⟨a,ha⟩ := hx
  rw [gauss x a ha.symm, diag_gen]
  repeat' first | apply pm | apply u | apply l
end

lemma isUnit_shift (x : S (E F)) : ∃ t : E F, IsUnit ((up t * x) 0 0) := by
  let t : E F := (fun i => if (x 0 0).1 i = 0 then 1 else 0,
    fun i => if (x 0 0).2 i = 0 then 1 else 0)
  refine ⟨t, ?_⟩
  rw [entry, Prod.isUnit_iff, Pi.isUnit_iff, Pi.isUnit_iff]
  constructor
  · intro i
    have h := congrArg (fun v : E F => v.1 i) (det_eq x)
    by_cases e : (x 0 0).1 i = 0
    · have ne : (x 1 0).1 i ≠ 0 := fun k => by simp [e,k] at h
      simp [up,t,e,ne]
    simp [up,t,e]
  · intro i
    have h := congrArg (fun v : E F => v.2 i) (det_eq x)
    by_cases e : (x 0 0).2 i = 0
    · have ne : (x 1 0).2 i ≠ 0 := fun k => by simp [e,k] at h
      simp [up,t,e,ne]
    simp [up,t,e]

lemma by_el (P : S (E F) → Prop) (pm : ∀ a b, P a → P b → P (a*b))
    (u : ∀ t, P (up t)) (l : ∀ t, P (lo t)) (x : S (E F)) : P x := by
  obtain ⟨t,ht⟩ := isUnit_shift x
  have h := pm _ _ (u (-t)) (use_el P pm u l _ ht)
  rwa [← mul_assoc, ← up_add, neg_add_cancel, up_zero, one_mul] at h

lemma perfect {G : Type*} [CommMonoid G] (f : S (E F) →* G) (x : S (E F)) : f x = 1 := by
  let a : (E F)ˣ := Units.map (algebraMap ℝ (E F)).toMonoidHom (Units.mk0 2 (by norm_num))
  have ha : (a : E F) = 2 := by change algebraMap ℝ (E F) 2 = _; exact map_ofNat _ 2
  have aux (z : E F) : ∃ t : E F, (a:E F)^2*t = z + t := by
    refine ⟨(algebraMap ℝ (E F) (3⁻¹)) * z, ?_⟩
    rw [ha]
    have e : (3:E F) * (algebraMap ℝ (E F) (3⁻¹)) = 1 := by
      rw [← map_ofNat (algebraMap ℝ (E F)) 3, ← map_mul]; norm_num
    linear_combination z * e
  refine by_el (fun y => f y = 1) (fun g h hg hh => by rw [map_mul,hg,hh,mul_one]) ?_ ?_ x
  · intro z
    obtain ⟨t,ht⟩ := aux z
    have e := congrArg f (diag_up a t)
    rw [ht, up_add, map_mul, map_mul, map_mul, mul_comm (f (dg a)), mul_assoc] at e
    apply ((Group.isUnit (up t * dg a)).map f).mul_right_cancel
    rw [one_mul, map_mul]
    exact e.symm
  · intro z
    obtain ⟨t,ht⟩ := aux z
    have e := congrArg f (diag_lo a⁻¹ t)
    rw [inv_inv,ht,lo_add,map_mul,map_mul,map_mul,mul_comm (f (dg a⁻¹)),mul_assoc] at e
    apply ((Group.isUnit (lo t * dg a⁻¹)).map f).mul_right_cancel
    rw [one_mul, map_mul]
    exact e.symm

open MeasureTheory Module
open scoped ENNReal
abbrev V (R : Type*) := Fin 2 → R

def emb (v : V F) : V (E F) := fun i => mixedEmbedding F (v i)

def OK (x : F) := ∃ a : 𝓞 F, (a:F) = x

def lattice (F : Type*) [Field F] := {v : Vec F | ∀ i, OK (v.val i)}

lemma emb_inj : Function.Injective (emb (F:=F)) := by
  intro v w h
  exact funext fun i => (mixedEmbedding F).injective (congrFun h i)

lemma emb_ne (v : Vec F) : emb v.val ≠ 0 := by
  intro h
  apply v.prop; apply emb_inj
  rw [h]; funext i; exact (map_zero (mixedEmbedding F)).symm

def act (g : S (E F)) : V (E F) →ₗ[ℝ] V (E F) :=
  ((Matrix.SpecialLinearGroup.toLin' g).restrictScalars ℝ).toLinearMap

lemma act_det (g : S (E F)) : LinearMap.det (act g) = 1 := by
  let d : S (E F) →* ℝ := {
    toFun := fun g => LinearMap.det (act g)
    map_one' := by
      have h : act (1:S (E F)) = LinearMap.id := by
        apply LinearMap.ext; intro v
        change (Matrix.SpecialLinearGroup.toLin' 1) v = v
        rw [map_one]; rfl
      rw [h,LinearMap.det_id]
    map_mul' := by
      intro x y
      have h : act (x*y) = (act x).comp (act y) := by
        apply LinearMap.ext; intro v
        change (Matrix.SpecialLinearGroup.toLin' (x*y)) v = _
        rw [map_mul]; rfl
      rw [h,LinearMap.det_comp] }
  exact perfect d g

lemma large_ball {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] [MeasurableSpace W] [BorelSpace W]
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (μ : Measure W) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ r < μ (Metric.ball 0 c) := by
  have hp : 0 < μ (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)
  have ht : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hr hp.ne')
  refine ⟨(n:ℝ)+1, by positivity, ?_⟩
  rw [μ.addHaar_ball 0 (by positivity), ← ENNReal.div_lt_iff (Or.inl hp.ne') (Or.inl ht)]
  apply lt_of_lt_of_le hn
  have h : (n:ℝ) ≤ ((n:ℝ)+1) ^ finrank ℝ W :=
    le_trans (by linarith : (n:ℝ) ≤ n+1)
      (le_self_pow₀ (by simp) finrank_pos.ne')
  simpa using ENNReal.ofReal_le_ofReal h

lemma minkowski (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧ ∀ g : S (E F), ∃ v ∈ lattice F, ‖g • emb v.val‖ ≤ C := by
  letI : MeasurableSpace (V (E F)) := borel _
  letI : BorelSpace (V (E F)) := ⟨rfl⟩
  let b := Pi.basis (fun _ : Fin 2 => latticeBasis F)
  let μ : Measure (V (E F)) := Measure.addHaar
  have hf := ZSpan.isAddFundamentalDomain' b μ
  have hb : μ (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  obtain ⟨C,hc,hC⟩ := large_ball
    (ENNReal.mul_ne_top hb (show (2:ℝ≥0∞) ^ finrank ℝ (V (E F)) ≠ ⊤ by finiteness)) μ
  refine ⟨C,hc,fun g => ?_⟩
  let s := act g ⁻¹' Metric.ball 0 C
  have hs : μ (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (V (E F)) < μ s := by
    dsimp [s]
    rwa [μ.addHaar_preimage_linearMap (by rw [act_det]; norm_num), act_det,
      inv_one, abs_one, ENNReal.ofReal_one, one_mul]
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simpa [s,Metric.mem_ball,dist_zero_right] using hx
  have hconv : Convex ℝ s := (convex_ball (0:V (E F)) C).linear_preimage (act g)
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨v,hv,hv'⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hf hsymm hconv hs
  have hh (i : Fin 2) : v.val i ∈ mixedEmbedding.integerLattice F := by
    rw [← span_latticeBasis]
    have hl : v.val ∈ Submodule.span ℤ (Set.range b) := v.prop
    generalize v.val = u at hl ⊢
    induction hl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      dsimp [b]
      rw [Pi.basis_apply,Pi.single_apply]
      split
      · exact Submodule.subset_span ⟨_,rfl⟩
      exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul t x _ hx => exact Submodule.smul_mem _ _ hx
  change ∀ i, ∃ x : 𝓞 F, mixedEmbedding F (x:F) = v.val i at hh
  choose x hx using hh
  let w : V F := fun i => x i
  have he : emb w = v.val := funext hx
  have hw : w ≠ 0 := by
    intro H
    apply hv; apply Subtype.ext
    rw [← he,H]; funext i; exact map_zero (mixedEmbedding F)
  refine ⟨⟨w,hw⟩, fun i => ⟨x i,rfl⟩, ?_⟩
  change ‖g • emb w‖ ≤ C
  rw [he]
  exact le_of_lt (by simpa [s,Metric.mem_ball,dist_zero_right] using hv' :
      ‖act g v.val‖ < C)

lemma sm (R : Type*) [CommRing R] (g : S R) (v : V R) (i : Fin 2) :
    (g • v) i = g i 0 * v 0 + g i 1 * v 1 :=
  Fin.sum_univ_two (fun j => g i j * v j)

lemma tiny (C : ℝ) :
    {x : F | OK x ∧ ‖mixedEmbedding F x‖ ≤ C}.Finite := by
  let L := mixedEmbedding.integerLattice F
  haveI : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  have hc : IsClosed (L : Set (E F)) := AddSubgroup.isClosed_of_discrete (H:=L.toAddSubgroup)
  have hi : IsDiscrete (L : Set (E F)) := by
    exact ⟨inferInstanceAs (DiscreteTopology L)⟩
  have H := ((isCompact_closedBall (0:E F) C).inter_right hc).finite
    (hi.mono Set.inter_subset_right)
  refine (H.preimage (mixedEmbedding F).injective.injOn).subset ?_
  rintro x ⟨⟨a,rfl⟩,hx⟩
  exact ⟨Metric.mem_closedBall.mpr (by simpa using hx), ⟨a,rfl⟩⟩

def len (g : S (E F)) (v : Vec F) : ℝ := ‖g • emb v.val‖

lemma len_pos (g : S (E F)) (v : Vec F) : 0 < len g v :=
  norm_pos_iff.mpr (fun h => emb_ne v (by simpa using congrArg (g⁻¹ • ·) h))

lemma sm_bound {C : ℝ} {g : S (E F)} (hg : ∀ i j, ‖g i j‖ ≤ C) (v : V (E F)) :
    ‖g • v‖ ≤ 2*C*‖v‖ := by
  have hc := (norm_nonneg _).trans (hg 0 0)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [sm]
  have h (j) : ‖g i j * v j‖ ≤ C*‖v‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (hg _ _) (norm_le_pi_norm _ _) (norm_nonneg _) hc)
  exact (norm_add_le _ _).trans (by linarith [h 0,h 1])

lemma short_finite (g : S (E F)) (C : ℝ) :
    {v ∈ lattice F | len g v ≤ C}.Finite := by
  obtain ⟨M,hM⟩ := Set.finite_range (fun p : Fin 2 × Fin 2 => ‖g⁻¹ p.1 p.2‖) |>.bddAbove
  have h (i j : Fin 2) : ‖g⁻¹ i j‖ ≤ M := hM (Set.mem_range_self (i,j))
  have hm := (norm_nonneg _).trans (h 0 0)
  have u : (Set.univ.pi (fun _ : Fin 2 => {x : F | OK x ∧ ‖mixedEmbedding F x‖ ≤ 2*M*C})).Finite :=
    Set.Finite.pi (fun i => tiny _)
  refine (u.preimage (f:=fun v : Vec F => v.val) Subtype.val_injective.injOn).subset ?_
  rintro v ⟨hv,hv'⟩ i _
  refine ⟨hv i,(norm_le_pi_norm (emb v.val) i).trans ?_⟩
  have hh := sm_bound h (g • emb v.val)
  rw [inv_smul_smul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hv' (by positivity))

lemma min_exists (g : S (E F)) : ∃ v ∈ lattice F, ∀ w ∈ lattice F, len g v ≤ len g w := by
  obtain ⟨C,_,h⟩ := minkowski F
  obtain ⟨v,hv,hv'⟩ := h g
  obtain ⟨z,hz,hz'⟩ := Set.exists_min_image _ (len g) (short_finite g C) ⟨v,hv,hv'⟩
  refine ⟨z,hz.1,fun w hw => ?_⟩
  rcases le_total (len g w) C with m|m
  · exact hz' _ ⟨hw,m⟩
  exact hz.2.trans m

def mini (g : S (E F)) := len g (min_exists g).choose
lemma mini_pos (g : S (E F)) : 0 < mini g := len_pos _ _
lemma mini_le (g : S (E F)) {w : Vec F} (hw : w ∈ lattice F) :
    mini g ≤ len g w := (min_exists g).choose_spec.2 w hw

section
variable {k : Type*} [NormedField k]

lemma turn_field (x y : k) : ∃ a b c d : k, a*d - b*c = 1 ∧ c*x+d*y = 0 ∧
    ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0,1,-1,0,by simp [hx]⟩
  rcases le_or_gt ‖y‖ ‖x‖ with h|h
  · refine ⟨1,0,-(y/x),1,?_⟩
    simp [div_mul_cancel₀ _ hx, norm_div, (div_le_one (norm_pos_iff.mpr hx)).mpr h]
  have hy : 0 < ‖y‖ := (norm_nonneg x).trans_lt h
  refine ⟨0,1,-1,x/y,?_⟩
  simp [div_mul_cancel₀ _ (norm_pos_iff.mp hy), norm_div, (div_le_one hy).mpr h.le]
end

lemma turn (v : V (E F)) : ∃ k : S (E F), (k • v) 1 = 0 ∧ ∀ i j, ‖k i j‖ ≤ 1 := by
  choose a b c d h using fun i => turn_field ((v 0).1 i) ((v 1).1 i)
  choose e f g r m using fun i => turn_field ((v 0).2 i) ((v 1).2 i)
  let k : S (E F) := ⟨!![(a,e), (b,f); (c,g), (d,r)],by
    rw [det_fin_two]
    apply Prod.ext
    · funext i; exact (h i).1
    · funext i; exact (m i).1⟩
  refine ⟨k, ?_, ?_⟩
  · rw [sm]
    apply Prod.ext
    · funext i; exact (h i).2.1
    · funext i; exact (m i).2.1
  intro i j
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg zero_le_one]
  fin_cases i <;> fin_cases j
  · exact ⟨fun l => (h l).2.2.1, fun l => (m l).2.2.1⟩
  · exact ⟨fun l => (h l).2.2.2.1, fun l => (m l).2.2.2.1⟩
  · exact ⟨fun l => (h l).2.2.2.2.1, fun l => (m l).2.2.2.2.1⟩
  · exact ⟨fun l => (h l).2.2.2.2.2, fun l => (m l).2.2.2.2.2⟩

lemma inv_bound {C : ℝ} {k : S (E F)} (hk : ∀ i j, ‖k i j‖ ≤ C) :
    ∀ i j, ‖k⁻¹ i j‖ ≤ C := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  intro i j
  fin_cases i <;> fin_cases j
  · exact hk 1 1
  · exact (norm_neg _).le.trans (hk 0 1)
  · exact (norm_neg _).le.trans (hk 1 0)
  · exact hk 0 0

def dilation (F : Type*) [Field F] [NumberField F] (n : ℕ) : S (E F) :=
  dg (Units.map (algebraMap ℝ (E F)).toMonoidHom
    (Units.mk0 ((2:ℝ)^n) (by positivity)))

lemma dil_0 (n : ℕ) (v : V (E F)) :
    ‖(dilation F n • v) 0‖ = 2^n * ‖v 0‖ := by
  unfold dilation
  rw [sm,dg_apply,dg_apply]
  change ‖(algebraMap ℝ (E F) ((2:ℝ)^n)) * v 0 + 0 * v 1‖ = _
  rw [zero_mul,add_zero,← Algebra.smul_def,_root_.norm_smul,Real.norm_of_nonneg (by positivity)]

lemma dil_1 (n : ℕ) (v : V (E F)) :
    ‖(dilation F n • v) 1‖ = ((2:ℝ)^n)⁻¹ * ‖v 1‖ := by
  unfold dilation
  rw [sm,dg_apply,dg_apply,← map_inv]
  change ‖0 * v 0 + algebraMap ℝ (E F) (((2:ℝ)^n)⁻¹) * v 1‖ = _
  rw [zero_mul,zero_add,← Algebra.smul_def,_root_.norm_smul,Real.norm_of_nonneg (by positivity)]

lemma bound_dil (n : ℕ) (v : V (E F)) :
    ‖v‖ ≤ 2^n * ‖dilation F n • v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := norm_le_pi_norm (dilation F n • v) i
  fin_cases i
  · change (‖(dilation F n • v) 0‖ ≤ _) at h
    rw [dil_0] at h
    have h2 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left (norm_nonneg _) h2).trans
      (h.trans (le_mul_of_one_le_left (norm_nonneg _) h2))
  · change (‖(dilation F n • v) 1‖ ≤ _) at h
    rw [dil_1] at h
    exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp h

lemma emb_scale (a : F) (v : V F) : emb (a • v) = mixedEmbedding F a • emb v := by
  funext i
  exact map_mul _ _ _

theorem reduced (F : Type*) [Field F] [NumberField F] :
    ∃ C : ℝ, 0 < C ∧ ∀ g : S (E F), ∃ n : ℕ, ∃ v ∈ lattice F, ∃ w ∈ lattice F,
      det v.val w.val ≠ 0 ∧ len g v = mini g ∧
      2^n * len g v ≤ C ∧ len g w ≤ C*2^n := by
  obtain ⟨C,hC,M⟩ := minkowski F
  refine ⟨4*C, by positivity, fun g => ?_⟩
  let v := (min_exists g).choose
  have hv : v ∈ lattice F := (min_exists g).choose_spec.1
  have lv := len_pos g v
  have sv : len g v ≤ C := by
    obtain ⟨z,hz,hz'⟩ := M g
    exact (mini_le g hz).trans hz'
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near
    ((le_div_iff₀ lv).mpr (by linarith) : 1 ≤ 2*C / len g v) (by norm_num : (1:ℝ) < 2)
  let n := m+1
  have u : 2^n * len g v ≤ 4*C := by
    dsimp [n]; rw [pow_succ]; linarith [(le_div_iff₀ lv).mp hm]
  have l : 2*C < 2^n * len g v := (div_lt_iff₀ lv).mp hm'
  obtain ⟨k,hk,bk⟩ := turn (g • emb v.val)
  obtain ⟨w,hw,hw'⟩ := M (dilation F n * (k*g))
  let y := k • g • emb w.val
  have hy : ‖dilation F n • y‖ ≤ C := by simpa only [mul_smul] using hw'
  have gy : len g w ≤ 2 * ‖y‖ := by
    simpa [y,len] using sm_bound (inv_bound bk) y
  refine ⟨n,v,hv,w,hw,?_,rfl,u,?_⟩
  · intro e
    obtain ⟨a,ha⟩ := proportional v w e
    have h₁ : y 1 = 0 := by
      dsimp [y]; rw [ha,emb_scale,smul_comm g,smul_comm k,Pi.smul_apply,hk,smul_zero]
    have e' : ‖y‖ ≤ ‖y 0‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; fin_cases i
      · exact le_rfl
      change ‖y 1‖ ≤ _
      rw [h₁,norm_zero]; exact norm_nonneg _
    have hy0 := (norm_le_pi_norm (dilation F n • y) 0).trans hy
    rw [dil_0] at hy0
    have hb : len g v ≤ 2 * ‖y 0‖ := (mini_le g hw).trans
      (gy.trans (mul_le_mul_of_nonneg_left e' (by norm_num)))
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^n)]
  · have b := (bound_dil n y).trans (mul_le_mul_of_nonneg_left hy (by positivity))
    linarith [show 0 ≤ (2:ℝ)^n * C by positivity]

section
omit [NumberField F]
lemma OK.add {x y : F} (hx : OK x) (hy : OK y) : OK (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,rfl⟩
lemma OK.sub {x y : F} (hx : OK x) (hy : OK y) : OK (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,rfl⟩
lemma OK.mul {x y : F} (hx : OK x) (hy : OK y) : OK (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,rfl⟩
lemma OK.neg {x : F} (hx : OK x) : OK (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,rfl⟩
lemma OK.zero : OK (0:F) := ⟨0,rfl⟩
lemma OK.one : OK (1:F) := ⟨1,rfl⟩
lemma OK.nat (n : ℕ) : OK (n:F) := by
  refine ⟨n,?_⟩
  exact map_natCast (algebraMap (𝓞 F) F) n

lemma integral_one : integral (1:S F) := by
  intro i j; fin_cases i <;> fin_cases j
  exacts [OK.one, OK.zero, OK.zero, OK.one]

lemma integral_mul {a b : S F} (ha : integral a) (hb : integral b) : integral (a*b) := by
  intro i j; rw [entry]
  exact OK.add (OK.mul (ha _ _) (hb _ _)) (OK.mul (ha _ _) (hb _ _))

lemma inv_entries (P : F → Prop) (hp : ∀ x, P x → P (-x)) {g : S F}
    (h : ∀ i j, P (g i j)) : ∀ i j, P (g⁻¹ i j) := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [h 1 1, hp _ (h 0 1), hp _ (h 1 0), h 0 0]

lemma integral_inv {a : S F} (ha : integral a) : integral a⁻¹ :=
  inv_entries OK (fun _ => OK.neg) ha

lemma integral_smul {a : S F} (ha : integral a) {v : V F} (hv : ∀ i, OK (v i)) :
    ∀ i, OK ((a • v) i) := by
  intro i; rw [sm]
  exact OK.add (OK.mul (ha _ _) (hv _)) (OK.mul (ha _ _) (hv _))

def small (d : F) (g : S F) := ∀ i j, OK ((g i j - (1:S F) i j) / d)

def level (H : Subgroup (S F)) :=
  (∀ g ∈ H, integral g) ∧ ∃ d : F, d ≠ 0 ∧ OK d ∧ ∀ g, small d g → g ∈ H

lemma small_one {d : F} : small d (1:S F) := by intro i j; simpa [OK] using OK.zero (F:=F)

lemma small_int {g : S F} {d : F} (hd : d ≠ 0) (h : OK d) (hg : small d g) :
    integral g := by
  intro i j
  have hh := ((hg i j).mul h).add (integral_one i j)
  rw [div_mul_cancel₀ _ hd,sub_add_cancel] at hh
  exact hh

lemma change_entries (a b x y : S F) (i j : Fin 2) :
    (a*x*b) i j - (a*y*b) i j =
      ∑ k, ∑ l, a i k * (x k l - y k l) * b l j := by
  simp only [entry,Fin.sum_univ_two]; ring

lemma small_conj {d e : F} {a x : S F} (hd : d ≠ 0) (he : e ≠ 0)
    (ha : ∀ i j, OK (e * a i j)) (hx : small (d*e^2) x) : small d (a*x*a⁻¹) := by
  have hb : ∀ i j, OK (e * a⁻¹ i j) :=
    inv_entries (fun z => OK (e*z)) (fun z hz => by rw [mul_neg]; exact hz.neg) ha
  intro i j
  have ht (k l : Fin 2) : OK (a i k * (x k l - (1:S F) k l) * a⁻¹ l j / d) := by
    convert ((ha i k).mul (hx k l)).mul (hb l j) using 1
    field_simp
  have eq := change_entries a a⁻¹ x 1 i j
  rw [mul_one,mul_inv_cancel] at eq
  rw [eq]
  simp only [Fin.sum_univ_two,add_div]
  exact ((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))

lemma small_div {d e : F} (he : OK e) (he' : e ≠ 0) {g : S F}
    (h : small (d*e) g) : small d g := by
  intro i j
  convert (h i j).mul he using 1
  rw [← div_div,div_mul_cancel₀ _ he']

lemma small_prod {d : F} {x y : S F} (hd : d ≠ 0) (hx : ∀ i j, OK (d*x i j))
    (hy : ∀ i j, OK (d*y i j)) {m : F}
    (h : ∀ i j, OK ((d*x i j - d*y i j)/(m*d^2))) : small m (x*y⁻¹) := by
  have hb : ∀ i j, OK (d * y⁻¹ i j) :=
    inv_entries (fun z => OK (d*z)) (fun z hz => by rw [mul_neg]; exact hz.neg) hy
  intro i j
  have ht (k : Fin 2) := (h i k).mul (hb k j)
  convert (ht 0).add (ht 1) using 1
  have e := entry y y⁻¹ i j
  rw [mul_inv_cancel] at e
  rw [e,entry]
  by_cases hm : m = 0
  · simp [hm]
  field_simp; ring
end

lemma finite_reps {H : Subgroup (S F)} (hH : level H) {d : F} (hd : d ≠ 0) (hdi : OK d) :
    ∃ R : Set (S F), R.Finite ∧ ∀ x : S F, (∀ i j, OK (d*x i j)) →
      ∃ r ∈ R, x*r⁻¹ ∈ H := by
  obtain ⟨m,hm,hmi,h⟩ := hH.2
  obtain ⟨c,hc⟩ := hmi.mul (hdi.mul hdi)
  rw [← sq] at hc
  have hn : c ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp (show (c:F) ≠ 0 by rw [hc]; exact mul_ne_zero hm (pow_ne_zero 2 hd))
  let I := Ideal.span {c}
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot (mt Ideal.span_singleton_eq_bot.mp hn)
  let X := {x : S F // ∀ i j, OK (d*x i j)}
  let v (x : X) (i j : Fin 2) : 𝓞 F := (x.prop i j).choose
  let f (x : X) (i j : Fin 2) := Ideal.Quotient.mk I (v x i j)
  let T := Set.range f
  let r (t : T) : X := t.prop.choose
  refine ⟨Set.range (fun t : T => (r t).val), Set.finite_range _, fun x hx => ?_⟩
  let a : X := ⟨x,hx⟩
  let t : T := ⟨f a, Set.mem_range_self _⟩
  refine ⟨(r t).val,⟨t,rfl⟩,h _ (small_prod hd hx (r t).prop ?_)⟩
  intro i j
  have e : f a = f (r t) := t.prop.choose_spec.symm
  have q : v a i j - v (r t) i j ∈ I :=
    Ideal.Quotient.eq.mp (congrFun (congrFun e i) j)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp q
  have eq := congrArg (algebraMap (𝓞 F) F) hb
  rw [map_sub,map_mul] at eq
  change (v a i j:F) - (v (r t) i j:F) = (c:F) * (b:F) at eq
  have vn (z : X) : (v z i j:F) = d*z.val i j := (z.prop i j).choose_spec
  rw [vn,vn,hc] at eq
  change OK ((d*a.val i j - d*(r t).val i j)/(m*d^2))
  rw [eq, mul_div_cancel_left₀ _ (mul_ne_zero hm (pow_ne_zero 2 hd))]
  exact ⟨b,rfl⟩

def incl : S F →* S (E F) := Matrix.SpecialLinearGroup.map (mixedEmbedding F)
lemma incl_apply (x : S F) (i j : Fin 2) : incl x i j = mixedEmbedding F (x i j) := rfl
lemma incl_smul (x : S F) (v : V F) : incl x • emb v = emb (x • v) := by
  funext i
  rw [sm, incl_apply, incl_apply]
  simp only [emb,sm,map_add,map_mul]

def box (F : Type*) [Field F] [NumberField F] (C : ℝ) :=
  {g : S (E F) | ∀ i j, ‖g i j‖ ≤ C}

lemma compact_box (C : ℝ) : IsCompact (box F C) := by
  let B : Set (Matrix (Fin 2) (Fin 2) (E F)) := {A | ∀ i j, ‖A i j‖ ≤ C}
  have hb : IsCompact B := by
    let h := (isCompact_univ_pi (fun _ : Fin 2 => isCompact_univ_pi
      (fun _ : Fin 2 => isCompact_closedBall (0:E F) C)))
    change IsCompact {A : Fin 2 → Fin 2 → E F | ∀ i j, ‖A i j‖ ≤ C}
    convert h using 1
    ext; simp [Set.mem_pi,Metric.mem_closedBall]
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hb

lemma det_smul_both (g : S F) (v w : V F) :
    det (g • v) (g • w) = det v w := by
  simp only [det,sm]
  linear_combination (v 0 * w 1 - v 1 * w 0) * det_eq g

lemma det_embed (g : S (E F)) (v w : V F) :
    mixedEmbedding F (det v w) = (g • emb v) 0 * (g • emb w) 1 -
      (g • emb v) 1 * (g • emb w) 0 := by
  simp only [det,emb,map_sub,map_mul,sm]
  linear_combination -(mixedEmbedding F (v 0) * mixedEmbedding F (w 1) -
    mixedEmbedding F (v 1) * mixedEmbedding F (w 0)) * det_eq g

lemma norm_det (g : S (E F)) (v w : Vec F) :
    ‖mixedEmbedding F (det v.val w.val)‖ ≤ 2*len g v*len g w := by
  rw [det_embed g]
  have h (i j) : ‖(g • emb v.val) i * (g • emb w.val) j‖ ≤ len g v * len g w :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)
      (norm_nonneg _) (len_pos _ _).le)
  exact (norm_sub_le _ _).trans (by linarith [h 0 1,h 1 0])

lemma OK.det {v w : Vec F} (hv : v ∈ lattice F) (hw : w ∈ lattice F) :
    OK (Garland.det v.val w.val) := ((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))

lemma regular (g : S (E F)) {v w : Vec F} (hv : v ∈ lattice F) (hw : w ∈ lattice F)
    {d : F} (hd : d ≠ 0) (he : det v.val w.val = d)
    {n : ℕ} {C : ℝ} (h₁ : 2^n * len g v ≤ C) (h₂ : len g w ≤ C*2^n) :
    ∃ P : S F, (∀ i j, OK (d*P i j)) ∧
      g * incl P * dilation F n ∈ box F (max C (C * ‖mixedEmbedding F d⁻¹‖)) := by
  have di := OK.det hv hw
  rw [he] at di
  let P : S F := ⟨!![v.val 0, w.val 0 * d⁻¹; v.val 1, w.val 1 * d⁻¹], by
    simp [det_fin_two]
    unfold det at he
    field_simp; linear_combination he⟩
  refine ⟨P,?_,?_⟩
  · intro i j
    have h (k : Fin 2) : OK (d*(w.val k*d⁻¹)) := by
      rw [mul_comm d, mul_assoc, inv_mul_cancel₀ hd, mul_one]
      exact hw k
    fin_cases i <;> fin_cases j
    exacts [di.mul (hv 0), h 0, di.mul (hv 1), h 1]
  intro i j
  have v0 (k) : P k 0 = v.val k := by fin_cases k <;> rfl
  have w1 (k) : P k 1 = w.val k*d⁻¹ := by fin_cases k <;> rfl
  fin_cases j
  · have eq : (g * incl P * dilation F n) i 0 =
        (2^n:ℝ) • (g • emb v.val) i := by
      rw [entry]
      change (g * incl P) i 0 * algebraMap ℝ (E F) ((2:ℝ)^n) + (g * incl P) i 1 * 0 = _
      rw [mul_zero,add_zero,mul_comm,← Algebra.smul_def,entry,sm,incl_apply,incl_apply,v0,v0]
      rfl
    change ‖(g * incl P * dilation F n) i 0‖ ≤ _
    rw [eq,_root_.norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_max_of_le_left ((mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _)
      (by positivity)).trans h₁)
  · have eq : (g * incl P * dilation F n) i 1 =
        ((2^n:ℝ)⁻¹) • ((g • emb w.val) i * mixedEmbedding F d⁻¹) := by
      rw [entry]
      change (g * incl P) i 0 * 0 + (g * incl P) i 1 *
        algebraMap ℝ (E F) (((2:ℝ)^n)⁻¹) = _
      rw [mul_zero,zero_add,mul_comm,← Algebra.smul_def,entry,sm,incl_apply,incl_apply,w1,w1,
        map_mul,map_mul,← mul_assoc,← mul_assoc,← add_mul]
      rfl
    change ‖(g * incl P * dilation F n) i 1‖ ≤ _
    rw [eq,_root_.norm_smul,Real.norm_of_nonneg (by positivity)]
    apply le_max_of_le_right
    rw [inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^n), ← mul_assoc, mul_comm ((2:ℝ)^n)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_le_pi_norm _ _).trans h₂) (norm_nonneg _))

set_option maxHeartbeats 800000 in
lemma cover {H : Subgroup (S F)} (hH : level H) :
    ∃ R : Set (S F), R.Finite ∧ ∃ B : ℝ, 0 < B ∧ ∀ g : S (E F), ∃ r ∈ R, ∃ n : ℕ,
      ∃ x ∈ H, g * incl x * incl r * dilation F n ∈ box F B := by
  obtain ⟨C,hC,red⟩ := reduced F
  let D := {d : F | (OK d ∧ ‖mixedEmbedding F d‖ ≤ 2*C*C) ∧ d ≠ 0}
  have df : D.Finite := (tiny (2*C*C)).subset fun _ h => h.1
  have : Finite D := df
  choose R hr h using fun d : D => finite_reps hH d.prop.2 d.prop.1.1
  obtain ⟨b,hb⟩ := (Set.finite_range
    (fun d : D => max C (C * ‖mixedEmbedding F (d.val)⁻¹‖))).bddAbove
  refine ⟨⋃ d, R d, Set.finite_iUnion hr, max C b, lt_max_of_lt_left hC, fun g => ?_⟩
  obtain ⟨n,v,hv,w,hw,he,_,h1,h2⟩ := red g
  have hm : ‖mixedEmbedding F (det v.val w.val)‖ ≤ 2*C*C := by
    apply (norm_det g v w).trans
    have hh := mul_le_mul_of_nonneg_left h2 (by have := len_pos g v; positivity : 0 ≤ 2*len g v)
    linarith [mul_le_mul_of_nonneg_right h1 hC.le]
  let d : D := ⟨det v.val w.val,show (OK (det v.val w.val) ∧ ‖mixedEmbedding F (det v.val w.val)‖ ≤ 2*C*C) ∧ det v.val w.val ≠ 0 from ⟨⟨OK.det hv hw,hm⟩,he⟩⟩
  obtain ⟨P,hP,hg⟩ := regular g hv hw he rfl h1 h2
  obtain ⟨r,hr',hpr⟩ := h d P hP
  refine ⟨r,Set.mem_iUnion.mpr ⟨d,hr'⟩,n,P*r⁻¹,hpr,?_⟩
  rw [mul_assoc g, ← map_mul, inv_mul_cancel_right]
  exact fun i j => (hg i j).trans (le_max_of_le_right (hb (Set.mem_range_self d)))

lemma denom (x : S F) : ∃ e : F, OK e ∧ e ≠ 0 ∧ ∀ i j, OK (e * x i j) := by
  choose a b hb he using fun i j => IsFractionRing.div_surjective (𝓞 F) (x i j)
  let D : 𝓞 F := ∏ i, ∏ j, b i j
  have hn : ∀ i j, b i j ≠ 0 := fun i j => nonZeroDivisors.ne_zero (hb i j)
  have dn : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hn i j
  refine ⟨D,⟨D,rfl⟩,RingOfIntegers.coe_ne_zero_iff.mpr dn,fun i j => ?_⟩
  have div : b i j ∣ D := dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨c,hc⟩ := div
  refine ⟨a i j * c,?_⟩
  rw [hc, intMul, intMul, ← he]
  change _ = _ * ((a i j:F) / (b i j:F))
  have := RingOfIntegers.coe_ne_zero_iff.mpr (hn i j)
  field_simp

lemma many {H : Subgroup (S F)} (hH : level H) (r : S F) :
    ∃ t : F, t ≠ 0 ∧ ∀ i : ℕ, r * up (i*t) * r⁻¹ ∈ H := by
  obtain ⟨d,hd,hi,h⟩ := hH.2
  obtain ⟨e,he,he',h'⟩ := denom r
  have hn := mul_ne_zero hd (pow_ne_zero 2 he')
  refine ⟨d*e^2, hn, fun i => h _ (small_conj hd he' h' ?_)⟩
  intro k l
  have z : OK ((0:F) / (d*e^2)) := by rw [zero_div]; exact OK.zero
  fin_cases k <;> fin_cases l
  · change OK (((1:F)-1)/_); rw [sub_self]; exact z
  · change OK (((i:F)*(d*e^2)-0)/_); rw [sub_zero,mul_div_cancel_right₀ _ hn]; exact OK.nat i
  · change OK (((0:F)-0)/_); rw [sub_self]; exact z
  · change OK (((1:F)-1)/_); rw [sub_self]; exact z

lemma overlap {H : Subgroup (S F)} (hH : level H) (r : S F) {B : ℝ} (hb : 0 < B) :
    ∃ C : ℝ, ∀ (g : S (E F)) (n : ℕ), g * incl r * dilation F n ∈ box F B →
      ∃ f : Fin (2^n) → H, Function.Injective f ∧ ∀ j,
        g * incl (f j).val * incl r * dilation F n ∈ box F C := by
  obtain ⟨t,ht,h⟩ := many hH r
  let C := B * ‖mixedEmbedding F t‖ + B
  refine ⟨C,fun g n hg =>
    ⟨fun i => ⟨r * up (i.val*t) * r⁻¹,h i.val⟩,?_,?_⟩⟩
  · intro i j eq
    have hu : up ((i.val:F)*t) = up ((j.val:F)*t) :=
      mul_left_cancel (mul_right_cancel (congrArg Subtype.val eq))
    have he : (i.val:F)*t = (j.val:F)*t := congrArg (fun x : S F => x 0 1) hu
    exact Fin.ext (Nat.cast_injective (R:=F) (mul_right_cancel₀ ht he))
  intro j
  let y := ((j.val:ℝ) / ((2:ℝ)^n)^2) • mixedEmbedding F t
  have hy : ‖y‖ ≤ ‖mixedEmbedding F t‖ := by
    have hj : (j.val:ℝ) < (2:ℝ)^n := by exact_mod_cast j.isLt
    have hu : (j.val:ℝ) / ((2:ℝ)^n)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact hj.le.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num))
    rw [show y = _ from rfl, _root_.norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  have ee : incl (up (j.val*t)) * dilation F n = dilation F n * up y := by
    unfold dilation
    rw [diag_up]
    have eq : ((algebraMap ℝ (E F) ((2:ℝ)^n))^2 * y) = mixedEmbedding F (j.val*t) := by
      unfold y
      rw [← map_pow, ← Algebra.smul_def, smul_smul, mul_div_cancel₀ _ (by positivity),
        Algebra.smul_def, map_natCast, map_mul, map_natCast]
    change _ = up ((algebraMap ℝ (E F) ((2:ℝ)^n))^2 * y) * _
    rw [eq]; congr 1
    apply Matrix.SpecialLinearGroup.ext; intro i k
    rw [incl_apply]; fin_cases i <;> fin_cases k <;> simp [up]
  change g * incl (r * up (j.val*t) * r⁻¹) * incl r * dilation F n ∈ _
  rw [mul_assoc g, ← map_mul, inv_mul_cancel_right, map_mul, mul_assoc, mul_assoc, ee,
     ← mul_assoc, ← mul_assoc]
  intro i k
  rw [entry]
  have hc : B ≤ C := le_add_of_nonneg_left (by positivity)
  fin_cases k
  · simpa [up] using (hg i 0).trans hc
  · change ‖(g * incl r * dilation F n) i 0 * y + (g * incl r * dilation F n) i 1 * 1‖ ≤ _
    rw [mul_one]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (hg i 0) hy (norm_nonneg _) hb.le)) (hg i 1))

open Filter Topology
section Domain

variable {G Γ : Type*} [Group G] [Group Γ] [Countable Γ]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

structure Pack (u : Γ →* G) : Prop where
  inj : Function.Injective u
  fin : ∀ K : Set G, IsCompact K → (u ⁻¹' K).Finite

structure Tile (u : Γ →* G) (D : Set G) : Prop where
  meas : MeasurableSet D
  uniq : ∀ x : G, ∃! γ : Γ, x * u γ ∈ D

variable {u : Γ →* G}

lemma Pack.window (P : Pack u) (x : G) :
    ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ i, y * u i ∈ U → i = 1 := by
  obtain ⟨K,hc,hK⟩ := exists_compact_mem_nhds (1:G)
  let B := u '' ((u ⁻¹' K) \ {1})
  have hb : IsClosed B := (((P.fin K hc).sdiff).image u).isClosed
  have h1 : (1:G) ∉ B := by
    rintro ⟨i,⟨_,hi⟩,he⟩
    exact hi (P.inj (he.trans (map_one u).symm))
  have hh : K ∩ Bᶜ ∈ 𝓝 (x⁻¹*x) := by
    rw [inv_mul_cancel]
    exact inter_mem hK (hb.isOpen_compl.mem_nhds h1)
  have H : Continuous (fun p : G × G => p.1⁻¹ * p.2) := by fun_prop
  have hh' := H.continuousAt (x:=(x,x)) hh
  rw [nhds_prod_eq] at hh'
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp hh'
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  refine ⟨U,ho,hx,fun y hy i hi => ?_⟩
  have m : y⁻¹ * (y*u i) ∈ K ∩ Bᶜ := h (show (y,y*u i) ∈ V ×ˢ W from
    ⟨(hU hy).1,(hU hi).2⟩)
  rw [inv_mul_cancel_left] at m
  by_contra ne
  exact m.2 ⟨i,⟨m.1,ne⟩,rfl⟩

lemma Pack.tile (P : Pack u) : ∃ D : Set G, Tile u D := by
  choose U ho hx hs using P.window
  obtain ⟨S,hS,h⟩ := TopologicalSpace.countable_cover_nhds (fun x => (ho x).mem_nhds (hx x))
  have cover (x : G) : ∃ i ∈ S, x ∈ U i :=
    by simpa using (show x ∈ ⋃ i ∈ S, U i from h.symm ▸ Set.mem_univ x)
  obtain ⟨t,ht⟩ := hS.exists_eq_range (by obtain ⟨i,hi,_⟩ := cover 1; exact ⟨i,hi⟩)
  let V (n : ℕ) := U (t n)
  let W (n : ℕ) := V n \ ⋃ (m : ℕ) (_ : m < n) (i : Γ), (fun x => x*u i) ⁻¹' V m
  have min (x : G) (n m : ℕ) (i j : Γ) (hi : x*u i ∈ W n) (hj : x*u j ∈ W m) : n ≤ m := by
    by_contra! l
    apply hi.2
    exact Set.mem_iUnion₂.mpr ⟨m,l,Set.mem_iUnion.mpr ⟨i⁻¹*j,by
      simp only [Set.mem_preimage,map_mul,map_inv,← mul_assoc,mul_inv_cancel_right]
      exact hj.1⟩⟩
  refine ⟨⋃ n, W n, MeasurableSet.iUnion (fun n => ?_), fun x => ?_⟩
  · exact (ho _).measurableSet.diff (MeasurableSet.iUnion fun m =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i =>
        (ho _).measurableSet.preimage (by fun_prop))
  have H : ∃ n, ∃ i : Γ, x*u i ∈ V n := by
    obtain ⟨a,ha,ha'⟩ := cover x
    rw [ht] at ha
    obtain ⟨n,rfl⟩ := ha
    exact ⟨n,1, by simpa [V] using ha'⟩
  obtain ⟨i,hi⟩ := Nat.find_spec H
  have hi' : x*u i ∈ W (Nat.find H) := by
    refine ⟨hi,?_⟩
    intro he
    obtain ⟨m,l,h⟩ := Set.mem_iUnion₂.mp he
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    exact Nat.find_min H l ⟨i*k,by rw [map_mul,← mul_assoc]; exact hk⟩
  refine ⟨i,Set.mem_iUnion.mpr ⟨_,hi'⟩,fun j hj => ?_⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hj
  have e := le_antisymm (min _ _ _ _ _ hn hi') (min _ _ _ _ _ hi' hn)
  subst n
  have m := hs _ _ hi'.1 (i⁻¹*j) (by rw [map_mul,map_inv,← mul_assoc,mul_inv_cancel_right]; exact hn.1)
  exact (inv_mul_eq_one.mp m).symm

variable {D : Set G} (μ : Measure G) [μ.IsMulRightInvariant]

lemma Tile.sum (T : Tile u D) (f : G → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in D, ∑' i, f (x*u i) ∂μ) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum (f:= fun i x => f (x*u i)) (fun i =>
    (hf.comp (measurable_id.mul_const _)).aemeasurable)]
  let v (i : Γ) (y : G) := D.indicator (fun _ => f y) (y * u i⁻¹)
  have hv (i : Γ) : Measurable (v i) := by
    have he : v i = ((fun x => x*u i⁻¹) ⁻¹' D).indicator f := by
      ext y; simp [v, Set.indicator]
    exact he.symm ▸ hf.indicator (T.meas.preimage (by fun_prop))
  have h (i : Γ) : (∫⁻ x in D, f (x*u i) ∂μ) = ∫⁻ y, v i y ∂μ := by
    rw [← (measurePreserving_mul_right μ (u i)).lintegral_comp (hv i), ← lintegral_indicator T.meas]
    congr 1; funext x
    simp [Function.comp_def,v,Set.indicator,map_inv]
  simp_rw [h]
  rw [← lintegral_tsum (fun i => (hv i).aemeasurable)]
  congr 1
  funext y
  obtain ⟨i,hi,he⟩ := T.uniq y
  rw [tsum_eq_single i⁻¹]
  · simp [v,hi]
  intro j hj
  have hj' : y*u j⁻¹ ∉ D := fun hh => hj (inv_eq_iff_eq_inv.mp (he _ hh))
  exact Set.indicator_of_notMem hj' _

end Domain

section
variable {G Γ : Type*} [Group G] [Group Γ] [Countable Γ]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {D : Set G} {u : Γ →* G} (μ : Measure G) [μ.IsMulRightInvariant]

lemma Tile.integrate (T : Tile u D) (f : G → ℝ≥0∞) (hf : Measurable f)
    (h : ∀ x i, f (x*u i) = f x) {E : Set G} (U : Tile u E) :
    (∫⁻ x in D, f x ∂μ) = ∫⁻ x in E, f x ∂μ := by
  rw [← lintegral_indicator U.meas, ← T.sum μ _ (hf.indicator U.meas)]
  congr 1
  funext x
  obtain ⟨i,hi,he⟩ := U.uniq x
  rw [tsum_eq_single i, Set.indicator_of_mem hi, h]
  exact fun j hj => Set.indicator_of_notMem (fun h => hj (he _ h)) _

lemma Tile.move (T : Tile u D) (y : G) : Tile u ((fun x => y*x) ⁻¹' D) := by
  refine ⟨T.meas.preimage (by fun_prop), fun x => ?_⟩
  simpa only [Set.mem_preimage,mul_assoc] using T.uniq (y*x)

lemma Tile.left [μ.IsMulLeftInvariant] (T : Tile u D) (f : G → ℝ≥0∞) (hf : Measurable f)
    (h : ∀ x i, f (x*u i) = f x) (y : G) :
    (∫⁻ x in D, f (y*x) ∂μ) = ∫⁻ x in D, f x ∂μ := by
  rw [T.integrate μ (fun x => f (y*x)) (hf.comp (measurable_const.mul measurable_id))
    (fun x i => by rw [← mul_assoc,h]) (T.move y)]
  rw [← lintegral_indicator (T.move y).meas, ← lintegral_indicator T.meas,
    ← (measurePreserving_mul_left μ y).lintegral_comp (hf.indicator T.meas)]
  simp [Function.comp_def,Set.indicator]

lemma Tile.part [IsFiniteMeasureOnCompacts μ] (T : Tile u D)
    (E K : Set G) (he : MeasurableSet E) (hk : IsCompact K) (n : ℕ) (r : G)
    (mult : ∀ x ∈ E, ∃ f : Fin (2^n) → Γ, Function.Injective f ∧
      ∀ i, x*u (f i)*r ∈ K) :
    μ (E ∩ D) ≤ (2:ℝ≥0∞)⁻¹ ^ n * μ K := by
  let A := (fun x => x*r) ⁻¹' K
  have ha : MeasurableSet A := hk.measurableSet.preimage (by fun_prop)
  have q := T.sum μ (A.indicator (fun _ => 1)) (measurable_const.indicator ha)
  rw [lintegral_indicator ha,setLIntegral_one,show μ A = μ K from measure_preimage_mul_right μ r K] at q
  rw [← ENNReal.inv_pow, mul_comm _ (μ K), ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),mul_comm]
  calc
    _ = ∫⁻ x in D, E.indicator (fun _ => (2:ℝ≥0∞)^n) x ∂μ := by
      rw [lintegral_indicator he,setLIntegral_const,Measure.restrict_apply he]
    _ ≤ _ := by
      rw [← q]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        obtain ⟨f,hf,hg⟩ := mult x hx
        refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hf
          (fun i => A.indicator (fun _ => (1:ℝ≥0∞)) (x*u i)))
        have hm (i) : x*u (f i) ∈ A := hg i
        simp [hm]
      rw [Set.indicator_of_notMem hx]
      exact bot_le

lemma Tile.full [IsFiniteMeasureOnCompacts μ] (T : Tile u D)
    {ι : Type*} [Finite ι] (B : ι → ℕ → Set G) (K : ι → Set G) (r : ι → ℕ → G)
    (hb : ∀ i n, MeasurableSet (B i n)) (hk : ∀ i, IsCompact (K i))
    (cover : ∀ x, ∃ i n, x ∈ B i n)
    (mult : ∀ i n x, x ∈ B i n → ∃ f : Fin (2^n) → Γ, Function.Injective f ∧
      ∀ j, x*u (f j)*r i n ∈ K i) : μ D < ⊤ := by
  classical
  letI := Fintype.ofFinite ι
  have cov : D ⊆ ⋃ i, ⋃ n, B i n ∩ D := by
    intro x hx
    obtain ⟨i,n,h⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨n,h,hx⟩⟩
  refine lt_of_le_of_lt ((measure_mono cov).trans (measure_iUnion_le _)) ?_
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  apply lt_of_le_of_lt (measure_iUnion_le _)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n =>
    T.part μ (B i n) (K i) (hb i n) (hk i) n (r i n) (mult i n)))
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_lt_top (by norm_num) (hk i).measure_lt_top

end

abbrev G (F : Type*) [Field F] := S (E F)
local instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (E F)) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → E F))
local instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (E F)) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → E F))
local instance : SecondCountableTopology (G F) :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
local instance : Countable (S F) := by
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  exact Subtype.val_injective.countable
local instance geomLC : LocallyCompactSpace (G F) :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

local instance geomMeas : MeasurableSpace (G F) := borel _
local instance geomBS : BorelSpace (G F) := ⟨rfl⟩

def Haar (F : Type*) [Field F] [NumberField F] : Measure (G F) := Measure.haar
local instance : (Haar F).IsHaarMeasure := by unfold Haar; infer_instance
local instance : (Haar F).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul,
      show Measure.modularCharacterFun g = 1 from perfect Measure.modularCharacter g, one_smul]

def inclH (H : Subgroup (S F)) : H →* G F := incl.comp H.subtype

lemma packed {H : Subgroup (S F)} (h : level H) : Pack (inclH H) := by
  have j : Function.Injective (inclH H) := by
    intro x y e
    apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext
    intro i k
    exact (mixedEmbedding F).injective (congrArg (fun a : S (E F) => a i k) e)
  refine ⟨j,fun K hk => ?_⟩
  have e (i k : Fin 2) : Continuous (fun a : G F => ‖a i k‖) := by fun_prop
  choose C hC using fun i k => (hk.image (e i k)).bddAbove
  have b : (Set.univ.pi (fun i : Fin 2 => Set.univ.pi
      (fun k : Fin 2 => {x : F | OK x ∧ ‖mixedEmbedding F x‖ ≤ C i k}))).Finite :=
    Set.Finite.pi fun i => Set.Finite.pi fun k => tiny _
  let f (a : H) (i k : Fin 2) := a.val i k
  have inj : Function.Injective f := fun a b h =>
    Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ (fun i k => congrFun (congrFun h i) k))
  refine (b.preimage inj.injOn).subset ?_
  exact fun a ha i _ k _ => ⟨h.1 a.val a.prop _ _,hC i k ⟨inclH H a,ha,rfl⟩⟩

lemma volume_finite {H : Subgroup (S F)} (h : level H) {D : Set (G F)}
    (T : Tile (inclH H) D) : Haar F D < ⊤ := by
  obtain ⟨R,hR,B,hB,hcov⟩ := cover h
  have : Finite R := hR
  choose C hC using fun r : R => overlap h r.val hB
  let d (r : R) (n : ℕ) := incl r.val * dilation F n
  let A (r : R) (n : ℕ) := {x : G F | ∃ i : H, x * inclH H i * d r n ∈ box F B}
  apply T.full (Haar F) A (fun r => box F (C r)) d
  · intro r n
    have e : A r n = ⋃ i : H, (fun x => x * inclH H i * d r n) ⁻¹' box F B := by
      ext; simp [A]
    rw [e]
    exact MeasurableSet.iUnion fun i => (compact_box B).measurableSet.preimage (by fun_prop)
  · exact fun _ => compact_box _
  · intro x
    obtain ⟨r,hr,n,y,hy,he⟩ := hcov x
    exact ⟨⟨r,hr⟩,n,⟨y,hy⟩,by unfold d; rw [← mul_assoc]; exact he⟩
  · rintro r n x ⟨i,hi⟩
    unfold d at hi
    rw [← mul_assoc] at hi
    obtain ⟨f,hf,he⟩ := hC r _ _ hi
    refine ⟨fun j => i*f j, fun _ _ e => hf (mul_left_cancel e),fun j => ?_⟩
    unfold d
    rw [map_mul,← mul_assoc,← mul_assoc]
    exact he j

section Mixing

variable {X Γ : Type*} [Group X] [Group Γ] [Countable Γ]
 [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
 [SecondCountableTopology X] [LocallyCompactSpace X]
 [MeasurableSpace X] [BorelSpace X] {u : Γ →* X} {μ : Measure X}
 [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant]

structure Place (u : Γ →* X) (μ : Measure X) where
  D : Set X
  tile : Tile u D
  small : μ D < ⊤
  pos : 0 < μ D
  pack : Pack u

structure Obs (u : Γ →* X) (f : X → ℝ) : Prop where
  cont : Continuous f
  per : ∀ x i, f (x*u i) = f x
  bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M

namespace Obs
variable {f h : X → ℝ}
lemma sub (a : Obs u f) (b : Obs u h) : Obs u (fun x => f x - h x) := by
  obtain ⟨M,hm⟩ := a.bdd
  obtain ⟨N,hn⟩ := b.bdd
  exact ⟨a.cont.sub b.cont,by simp only [a.per _ _,b.per _ _,implies_true],
    M+N, fun x => (abs_sub _ _).trans (add_le_add (hm x) (hn x))⟩
lemma shift (a : Obs u f) (y : X) : Obs u (fun x => f (y*x)) := by
  obtain ⟨M,hm⟩ := a.bdd
  exact ⟨a.cont.comp (continuous_const.mul continuous_id),
    fun x i => by rw [← mul_assoc,a.per], M,fun x => hm _⟩
lemma sq (a : Obs u f) : Obs u (fun x => f x ^ 2) := by
  obtain ⟨M,hm⟩ := a.bdd
  exact ⟨a.cont.pow 2,fun x i => by rw [a.per],M^2,fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hm _) _⟩
lemma abs' (a : Obs u f) : Obs u (fun x => |f x|) := by
  obtain ⟨M,hm⟩ := a.bdd
  exact ⟨a.cont.abs,fun x i => by rw [a.per],M,fun x => by rw [abs_abs]; exact hm _⟩
lemma mid (a : Obs u f) (b : Obs u h) : Obs u (fun x => (f x + h x)/2) := by
  obtain ⟨M,hm⟩ := a.bdd
  obtain ⟨N,hn⟩ := b.bdd
  refine ⟨(a.cont.add b.cont).div_const _,fun x i => by rw [a.per,b.per],(M+N)/2,fun x => ?_⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hm _) (hn _))) (by norm_num)
end Obs

namespace Place
variable (P : Place u μ) {f h : X → ℝ}

def m := μ.restrict P.D
instance : IsFiniteMeasure P.m := by
  unfold m
  exact isFiniteMeasure_restrict.mpr P.small.ne
lemma volume_pos : 0 < P.m.real Set.univ := by
  rw [Measure.real, m, Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact ENNReal.toReal_pos P.pos.ne' P.small.ne

def I (f : X → ℝ) := ∫ x, f x ∂P.m

lemma int (a : Obs u f) : Integrable f P.m := by
  obtain ⟨M,h⟩ := a.bdd
  exact (integrable_const M).mono' a.cont.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using h x)

lemma move (a : Obs u f) (y : X) : P.I (fun x => f (y*x)) = P.I f := by
  unfold I
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (P.int (a.shift y)),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (P.int a)]
  have e := P.tile.left μ (fun x => ENNReal.ofReal (f x)) a.cont.measurable.ennreal_ofReal
    (fun x i => by rw [a.per]) y
  have e' := P.tile.left μ (fun x => ENNReal.ofReal (-f x)) a.cont.neg.measurable.ennreal_ofReal
    (fun x i => by rw [a.per]) y
  exact congrArg₂ (· - ·) (congrArg ENNReal.toReal e) (congrArg ENNReal.toReal e')

def energy (f : X → ℝ) := P.I (fun x => f x ^ 2)

lemma parallelogram (a : Obs u f) (b : Obs u h) :
    P.energy (fun x => f x - h x) =
      2 * P.energy f + 2 * P.energy h - 4 * P.energy (fun x => (f x + h x)/2) := by
  unfold energy I
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((P.int a.sq).const_mul _) ((P.int b.sq).const_mul _),
    ← integral_sub (show Integrable (fun x => 2 * f x ^ 2 + 2 * h x ^ 2) P.m from ((P.int a.sq).const_mul _).add ((P.int b.sq).const_mul _))
      ((P.int (a.mid b).sq).const_mul _)]
  congr 1; funext x; ring

def gap (f h : X → ℝ) := P.I (fun x => |f x - h x|)
lemma gap_nonneg (f h : X → ℝ) : 0 ≤ P.gap f h := integral_nonneg (fun _ => abs_nonneg _)
lemma gap_symm (f h : X → ℝ) : P.gap f h = P.gap h f := by
  unfold gap; simp only [abs_sub_comm (f _) (h _)]
lemma gap_tri {k : X → ℝ} (a : Obs u f) (b : Obs u h) (c : Obs u k) :
    P.gap f k ≤ P.gap f h + P.gap h k := by
  unfold gap I
  rw [← integral_add (P.int (a.sub b).abs') (P.int (b.sub c).abs')]
  exact integral_mono (P.int (a.sub c).abs')
    ((P.int (a.sub b).abs').add (P.int (b.sub c).abs')) (fun x => abs_sub_le _ _ _)
lemma gap_move (a : Obs u f) (b : Obs u h) (y : X) :
    P.gap (fun x => f (y*x)) (fun x => h (y*x)) = P.gap f h :=
  P.move (a.sub b).abs' y

lemma gap_le (a : Obs u f) (b : Obs u h) (t : ℝ) :
    t * P.gap f h ≤ P.energy (fun x => f x - h x) + P.m.real Set.univ * t^2 := by
  unfold gap energy I
  rw [← integral_const_mul, ← smul_eq_mul, ← integral_const,
    ← integral_add (P.int (a.sub b).sq) (integrable_const _)]
  apply integral_mono ((P.int (a.sub b).abs').const_mul _) ((P.int (a.sub b).sq).add (integrable_const _))
  intro x
  change t * |f x - h x| ≤ (f x - h x)^2 + t^2
  nlinarith [sq_nonneg (t - |f x-h x|),sq_abs (f x - h x)]

lemma minimizing (W : ℕ → Set (X → ℝ))
    (eb : ∃ C, ∀ n f, f ∈ W n → P.energy f ≤ C) (ne : ∀ n, (W n).Nonempty) (mono : Antitone W)
    (conv : ∀ n f h, f ∈ W n → h ∈ W n → (fun x => (f x + h x)/2) ∈ W n)
    (obs : ∀ n f, f ∈ W n → Obs u f) :
    ∃ z : ℕ → X → ℝ, (∀ n, z n ∈ W n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, P.gap (z n) (z N) < ε := by
  let s (n : ℕ) := sInf (P.energy '' W n)
  have hn (n) := (ne n).image P.energy
  have hb (n) : BddBelow (P.energy '' W n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact integral_nonneg (fun _ => sq_nonneg _)
  have lo (n f) (h : f ∈ W n) : s n ≤ P.energy f :=
    csInf_le (hb n) (Set.mem_image_of_mem _ h)
  have pick (n : ℕ) : ∃ f ∈ W n, P.energy f < s n + 1/((n:ℝ)+1) := by
    obtain ⟨_,⟨f,hf,rfl⟩,h⟩ := exists_lt_of_csInf_lt (hn n)
      (show s n < s n + 1/((n:ℝ)+1) by simp; positivity)
    exact ⟨f,hf,h⟩
  choose z hz ez using pick
  by_cases b : BddAbove (Set.range s)
  · have hs : Monotone s := fun n m l => csInf_le_csInf (hb n) (hn m)
      (Set.image_mono (mono l))
    have hs' := tendsto_atTop_ciSup hs b
    let v := P.m.real Set.univ
    have hv : 0 < v := P.volume_pos
    refine ⟨z,hz,fun ε he => ?_⟩
    let t := ε/(2*v)
    have ht : 0 < t := by unfold t; positivity
    let δ := ε*t/16
    have hd : 0 < δ := by unfold δ; positivity
    have ev : ∀ᶠ n : ℕ in atTop, (⨆ i, s i)-δ < s n ∧ 1/((n:ℝ)+1) < δ :=
      (hs'.eventually (lt_mem_nhds (by linarith))).and
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd))
    obtain ⟨N,hN⟩ := eventually_atTop.1 ev
    refine ⟨N,fun n l => ?_⟩
    have hn' (m : ℕ) (hm : N ≤ m) : P.energy (z m) < (⨆ i,s i) + δ :=
      (ez m).trans_le (add_le_add (le_ciSup b m) (hN m hm).2.le)
    have hmid := lo N _ (conv N _ _ (mono l (hz n)) (hz N))
    have q := P.gap_le (obs n _ (hz n)) (obs N _ (hz N)) t
    rw [P.parallelogram (obs n _ (hz n)) (obs N _ (hz N))] at q
    have e : P.m.real Set.univ * t^2 = ε*t/2 := by
      change v*t^2 = _
      dsimp [t]; field_simp
    apply (mul_lt_mul_iff_right₀ ht).mp
    rw [e] at q
    linarith [hn' n l, hn' N le_rfl,(hN N le_rfl).1, show δ = ε*t/16 from rfl]
  · exfalso; apply b; obtain ⟨C,h⟩ := eb; refine ⟨C,?_⟩; rintro _ ⟨n,rfl⟩; exact (lo n _ (hz n)).trans (h _ _ (hz n))

def jump (f : X → ℝ) (g : X) := P.gap (fun x => f (g*x)) f
lemma jump_nn (f : X → ℝ) (g : X) : 0 ≤ P.jump f g := P.gap_nonneg _ _
lemma jump_mul (a : Obs u f) (g h : X) : P.jump f (g*h) ≤ P.jump f g + P.jump f h := by
  have t := P.gap_tri ((a.shift g).shift h) (a.shift h) a
  rw [P.gap_move (a.shift g) a h] at t
  simpa only [jump,mul_assoc] using t

lemma jump_cont (a : Obs u f) : Tendsto (P.jump f) (𝓝 1) (𝓝 0) := by
  obtain ⟨M,hm⟩ := a.bdd
  rw [← integral_zero X ℝ (μ:=P.m)]
  exact tendsto_integral_filter_of_dominated_convergence
    (F:=fun g x => |f (g*x) - f x|) (fun _ => M+M)
    (Eventually.of_forall fun g => ((a.shift g).sub a).abs'.cont.aestronglyMeasurable)
    (Eventually.of_forall fun g => Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_abs]; exact (abs_sub _ _).trans (add_le_add (hm _) (hm _)))
    (integrable_const _) (Eventually.of_forall fun x => by
      simpa using (show Continuous (fun g => |f (g*x)-f x|) from
        ((a.cont.comp (continuous_id.mul continuous_const)).sub continuous_const).abs).tendsto 1)

variable {z : ℕ → X → ℝ}

def close (z : ℕ → X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, P.gap (z n) (z N) < ε

def fixed (z : ℕ → X → ℝ) (g : X) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, P.jump (z n) g < ε

lemma uniform_jump (a : ∀ n, Obs u (z n)) (hc : P.close z) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ g in 𝓝 (1:X), ∀ᶠ n in atTop, P.jump (z n) g < ε := by
  obtain ⟨N,hN⟩ := hc (ε/4) (by positivity)
  filter_upwards [(P.jump_cont (a N)).eventually (gt_mem_nhds (show 0 < ε/2 by positivity))]
    with g hg
  filter_upwards [eventually_ge_atTop N] with n hn
  have t := P.gap_tri ((a n).shift g) ((a N).shift g) (a n)
  rw [P.gap_move (a n) (a N)] at t
  have t' := P.gap_tri ((a N).shift g) (a N) (a n)
  rw [P.gap_symm (z N) (z n)] at t'
  unfold jump at *
  exact t.trans_lt (by linarith [hN n hn])

lemma fixed_mul (a : ∀ n, Obs u (z n)) {g h : X} (b : P.fixed z g) (c : P.fixed z h) :
    P.fixed z (g*h) := by
  intro ε he
  filter_upwards [b (ε/2) (by positivity),c (ε/2) (by positivity)] with n hn hn'
  exact (P.jump_mul (a n) g h).trans_lt (by linarith)

end Place
end Mixing

lemma cont_up : Continuous (up : E F → G F) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_const (y:=(1:E F))
  · exact continuous_id
  · exact continuous_const (y:=(0:E F))
  · exact continuous_const (y:=(1:E F))

def num (F : Type*) [Field F] [NumberField F] (n : ℕ) : (E F)ˣ :=
  Units.map (algebraMap ℝ (E F)).toMonoidHom (Units.mk0 ((2:ℝ)^n) (by positivity))

lemma num_to_zero (F : Type*) [Field F] [NumberField F] :
    Tendsto (fun n => (↑(num F n)⁻¹:E F)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  have H := (continuous_algebraMap ℝ (E F)).continuousAt.tendsto.comp h
  rw [map_zero] at H
  apply H.congr'
  filter_upwards with n
  change algebraMap ℝ (E F) ((2:ℝ)⁻¹ ^ n) = _
  rw [inv_pow]; rfl

lemma near_dg {R : Type*} [CommRing R] (a t : Rˣ) :
    dg a = lo (((↑a⁻¹:R)-1)*(↑t⁻¹:R)) * up (t:R) *
      lo (((a:R)-1)*(↑t⁻¹:R)) * up (-(t:R)*(↑a⁻¹:R)) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [entry,dg_apply]
  have ha := a.mul_inv
  have ht := t.mul_inv
  fin_cases i <;> fin_cases j <;> simp [lo,up] <;> grind

namespace Place
variable {Γ : Type*} [Group Γ] [Countable Γ] {u : Γ →* G F} (P : Place u (Haar F))
  {z : ℕ → G F → ℝ}

lemma mautner (a : ∀ n, Obs u (z n)) (hc : P.close z) (L : ∀ t, P.fixed z (lo t))
    (g : G F) : P.fixed z g := by
  have D (d : (E F)ˣ) : P.fixed z (dg d) := by
    intro ε he
    let B (x : G F) := ∀ᶠ n in atTop, P.jump (z n) x < ε/4
    have h : ∀ᶠ x in 𝓝 (1:G F), B x := P.uniform_jump a hc _ (by positivity)
    have t := num_to_zero F
    have h₁ : Tendsto (fun i => up (↑(num F i)⁻¹:E F)) atTop (𝓝 1) := by
      simpa only [up_zero, Function.comp_def] using (cont_up.tendsto _).comp t
    have h₂ : Tendsto (fun i => up (-(↑(num F i)⁻¹:E F) * (↑d⁻¹:E F))) atTop (𝓝 1) := by
      simpa only [neg_zero,zero_mul,up_zero, Function.comp_def] using
        (cont_up.tendsto _).comp (t.neg.mul_const (↑d⁻¹:E F))
    obtain ⟨i,hi,hi'⟩ := ((h₁.eventually h).and (h₂.eventually h)).exists
    let r := (num F i)⁻¹
    let v := ((↑d⁻¹:E F)-1)*(↑r⁻¹:E F)
    let w := ((d:E F)-1)*(↑r⁻¹:E F)
    filter_upwards [L v (ε/4) (by positivity),hi,L w (ε/4) (by positivity),hi'] with n m1 m2 m3 m4
    rw [near_dg d r]
    apply (P.jump_mul (a n) _ _).trans_lt
    change P.jump (z n) (up (r:E F)) < _ at m2
    change P.jump (z n) (up (-(r:E F) * (↑d⁻¹:E F))) < _ at m4
    change P.jump (z n) (lo v * up (r:E F) * lo w) + _ < _
    linarith [P.jump_mul (a n) (lo v) (up (r:E F)),
      P.jump_mul (a n) (lo v * up (r:E F)) (lo w)]
  refine by_el (P.fixed z) (fun _ _ => P.fixed_mul a) ?_ L g
  intro t ε he
  have h : Tendsto (fun i => up ((↑(num F i)⁻¹:E F)^2*t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (cont_up.tendsto _).comp (((num_to_zero F).pow 2).mul_const t)
  obtain ⟨i,hi⟩ := (h.eventually (P.uniform_jump a hc (ε/3) (by positivity))).exists
  let r := num F i
  let v := (↑r⁻¹:E F)^2*t
  have eq : up t = dg r * up v * dg r⁻¹ := by
    rw [diag_up,map_inv,mul_inv_cancel_right]
    unfold v
    rw [← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]
  rw [eq]
  filter_upwards [D r (ε/3) (by positivity),hi,D r⁻¹ (ε/3) (by positivity)] with n m1 m2 m3
  change P.jump (z n) (up v) < _ at m2
  linarith [P.jump_mul (a n) (dg r) (up v), P.jump_mul (a n) (dg r * up v) (dg r⁻¹)]
end Place

namespace Place
section
variable {X Γ : Type*} [Group X] [Group Γ] [Countable Γ]
 [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
 [SecondCountableTopology X] [LocallyCompactSpace X]
 [MeasurableSpace X] [BorelSpace X] {u : Γ →* X} {μ : Measure X}
 [μ.IsMulRightInvariant] [μ.IsMulLeftInvariant] [SFinite μ] (P : Place u μ)

lemma zero_limit {z : ℕ → X → ℝ} (a : ∀ n, Obs u (z n)) {M : ℝ}
    (b : ∀ n x, |z n x| ≤ M) (hz : ∀ n, P.I (z n) = 0)
    (h : ∀ g, P.fixed z g) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |z n x| ∂P.m) atTop (𝓝 0) := by
  let q (n : ℕ) (g x : X) := P.D.indicator (fun y => ENNReal.ofReal |z n y - z n x|) (g*x)
  let B (g x : X) := P.D.indicator (fun _ => ENNReal.ofReal (M+M)) (g*x)
  have qm (n) : Measurable (Function.uncurry (q n)) := by
    have e : Function.uncurry (q n) =
        ((fun p : X × X => p.1*p.2) ⁻¹' P.D).indicator
          (fun p => ENNReal.ofReal |z n (p.1*p.2)-z n p.2|) := by
      ext p; simp [Function.uncurry,q,Set.indicator]
    rw [e]
    have := (a n).cont
    exact Measurable.indicator (by fun_prop) (P.tile.meas.preimage (by fun_prop))
  have bm : Measurable (Function.uncurry B) :=
    (measurable_const.indicator P.tile.meas).comp measurable_mul
  have hb : (∫⁻ g, ∫⁻ x, B g x ∂P.m ∂μ) ≠ ⊤ := by
    rw [lintegral_lintegral_swap bm.aemeasurable]
    simp only [B,lintegral_mul_right_eq_self,lintegral_indicator P.tile.meas,setLIntegral_const,
      lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P.m _))
      (measure_ne_top _ _)
  have hq (n g x) : q n g x ≤ B g x := by
    exact Set.indicator_le_indicator (ENNReal.ofReal_le_ofReal
      ((abs_sub _ _).trans (add_le_add (b n (g*x)) (b n x))))
  have lim (g) : Tendsto (fun n => ∫⁻ x, q n g x ∂P.m) atTop (𝓝 0) := by
    have hj : Tendsto (fun n => P.jump (z n) g) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε he
      simpa [Real.dist_eq, abs_of_nonneg (P.jump_nn _ _)] using h g ε he
    have L := (ENNReal.continuous_ofReal.tendsto _).comp hj
    rw [ENNReal.ofReal_zero] at L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L (fun _ => bot_le) ?_
    intro n
    change _ ≤ ENNReal.ofReal (∫ x, |z n (g*x) - z n x| ∂P.m)
    rw [ofReal_integral_eq_lintegral_ofReal (P.int (((a n).shift g).sub (a n)).abs')
       (Eventually.of_forall fun _ => abs_nonneg _)]
    apply lintegral_mono; intro x; simp [q, Set.indicator]; split <;> simp
  have H : Tendsto (fun n => ∫⁻ g, ∫⁻ x, q n g x ∂P.m ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence (μ:=μ)
      (F:=fun n g => ∫⁻ x, q n g x ∂P.m) (f:=fun _ => 0) (fun g => ∫⁻ x, B g x ∂P.m)
      (fun n => (qm n).lintegral_prod_right') (fun n => Eventually.of_forall
        fun g => lintegral_mono (hq n g)) hb (Eventually.of_forall lim)
  have m0 : P.m Set.univ ≠ 0 := by
    rw [m, Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    exact P.pos.ne'
  have hh := ENNReal.Tendsto.mul_const H (Or.inr (ENNReal.inv_ne_top.mpr m0))
  rw [zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) ?_
  intro n
  dsimp only
  rw [lintegral_lintegral_swap (qm n).aemeasurable, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl m0) (Or.inl (measure_ne_top _ _)),
      ← lintegral_mul_const' _ _ (measure_ne_top P.m Set.univ)]
  apply lintegral_mono
  intro x
  simp only [q,lintegral_mul_right_eq_self,lintegral_indicator P.tile.meas]
  have he := norm_integral_le_integral_norm (μ:=P.m) (fun y => z n y - z n x)
  have he' : (∫ y, z n y ∂P.m) = 0 := hz n
  rw [integral_sub (P.int (a n)) (integrable_const _),he',zero_sub,norm_neg,integral_const,
    smul_eq_mul, Real.norm_eq_abs,abs_mul,abs_of_nonneg measureReal_nonneg,mul_comm] at he
  have it := ((P.int (a n)).sub (integrable_const (z n x))).norm
  apply le_trans _ ((ENNReal.ofReal_le_ofReal he).trans
    (ofReal_integral_eq_lintegral_ofReal it (Eventually.of_forall fun _ => norm_nonneg _)).le)
  rw [ENNReal.ofReal_mul (abs_nonneg _), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
end
end Place

namespace Place
open scoped Pointwise
variable {Γ : Type*} [Group Γ] [Countable Γ] {u : Γ →* G F} (P : Place u (Haar F))
 {K : Set (G F)}

lemma compact_bound (hk : IsCompact K) : ∃ N : ℕ, ∀ f : G F → ℝ, Obs u f →
    (∫⁻ x in K, ENNReal.ofReal |f x| ∂Haar F) ≤
      (N:ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal |f x| ∂P.m := by
  let B := (P.pack.fin _ (hk.inv.mul hk)).toFinset
  refine ⟨B.card, fun f hf => ?_⟩
  let t := fun x => ENNReal.ofReal |f x|
  rw [← lintegral_indicator hk.measurableSet, ← P.tile.sum (Haar F) _
    (hf.cont.abs.measurable.ennreal_ofReal.indicator hk.measurableSet),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_mono; intro x
  by_cases h : ∃ i, x*u i ∈ K
  · obtain ⟨i,hi⟩ := h
    have hi' (j) (hj : x*u j ∈ K) : i⁻¹*j ∈ B := by
      rw [Set.Finite.mem_toFinset]
      change u (i⁻¹*j) ∈ K⁻¹*K
      rw [map_mul,map_inv]
      exact ⟨(x*u i)⁻¹, Set.inv_mem_inv.mpr hi,x*u j,hj,by group⟩
    let A := B.map (Equiv.mulLeft i).toEmbedding
    dsimp only
    rw [tsum_eq_sum (s:=A)]
    · apply le_trans (Finset.sum_le_sum (g:=fun _ => t x) ?_)
      · simp [A,t]
      intro j _
      by_cases hj : x*u j ∈ K
      · rw [Set.indicator_of_mem hj,hf.per]
      rw [Set.indicator_of_notMem hj]; exact bot_le
    intro j hj
    exact Set.indicator_of_notMem (fun he => hj
      (Finset.mem_map.mpr ⟨i⁻¹*j,hi' j he,mul_inv_cancel_left i j⟩)) _
  push Not at h
  simp [h]

lemma compact_limit (hk : IsCompact K) {z : ℕ → G F → ℝ} (a : ∀ n, Obs u (z n)) {M : ℝ}
    (b : ∀ n x, |z n x| ≤ M) (hz : ∀ n, P.I (z n) = 0) (h : ∀ g, P.fixed z g) :
    Tendsto (fun n => ∫ x in K, z n x ∂Haar F) atTop (𝓝 0) := by
  obtain ⟨N,hn⟩ := P.compact_bound hk
  have e := ENNReal.Tendsto.const_mul (P.zero_limit a b hz h)
    (Or.inr (ENNReal.natCast_ne_top N))
  rw [mul_zero] at e
  have t : Tendsto (fun n => ∫⁻ x in K, ENNReal.ofReal |z n x| ∂Haar F) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => bot_le) (fun n => hn _ (a n))
  have t' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [ENNReal.toReal_zero] at t'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t' (fun _ => norm_nonneg _) ?_
  intro n
  have hh := norm_integral_le_integral_norm (μ:=(Haar F).restrict K) (z n)
  simp only [Real.norm_eq_abs] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    (a n).cont.abs.aestronglyMeasurable] at hh
  exact hh

lemma rule_out (hk : IsCompact K) {M ε : ℝ} (he : 0 < ε)
    (hyp : ∀ n : ℕ, ∃ f, Obs u f ∧ (∀ x, |f x| ≤ M) ∧ P.I f = 0 ∧
      ε ≤ ∫ x in K, f x ∂Haar F ∧
      ∀ t : E F, ‖t‖ ≤ n → ∀ x, |f (lo t*x)-f x| ≤ 1/((n:ℝ)+1)) : False := by
  let W (n : ℕ) := {f | Obs u f ∧ (∀ x, |f x| ≤ M) ∧ P.I f = 0 ∧
      ε ≤ ∫ x in K, f x ∂Haar F ∧
      ∀ t : E F, ‖t‖ ≤ n → ∀ x, |f (lo t*x)-f x| ≤ 1/((n:ℝ)+1)}
  have eb : ∃ C, ∀ n f, f ∈ W n → P.energy f ≤ C := by
    refine ⟨∫ _x, M^2 ∂P.m, fun n f hf => ?_⟩
    apply integral_mono (P.int hf.1.sq) (integrable_const _)
    intro x
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf.2.1 x) 2
  have hm : Antitone W := by
    intro n m hn f hf
    refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1, fun t ht x => ?_⟩
    have h : (n:ℝ) ≤ m := by exact_mod_cast hn
    exact (hf.2.2.2.2 _ (ht.trans h) x).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  have cv (n f g) (a : f ∈ W n) (b : g ∈ W n) : (fun x => (f x + g x)/2) ∈ W n := by
    refine ⟨a.1.mid b.1,fun x => ?_,?_,?_,fun t ht x => ?_⟩
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_add_le (f x) (g x),a.2.1 x,b.2.1 x]
    · unfold I
      rw [integral_div,integral_add (P.int a.1) (P.int b.1)]
      change (P.I f + P.I g)/2 = 0
      rw [a.2.2.1,b.2.2.1]; norm_num
    · rw [integral_div,integral_add (a.1.cont.continuousOn.integrableOn_compact hk)
        (b.1.cont.continuousOn.integrableOn_compact hk)]
      linarith [a.2.2.2.1,b.2.2.2.1]
    · rw [abs_le]
      have e := abs_le.mp (a.2.2.2.2 _ ht x)
      have e' := abs_le.mp (b.2.2.2.2 _ ht x)
      constructor <;> linarith
  obtain ⟨z,hz,hc⟩ := P.minimizing W eb hyp hm cv (fun _ _ h => h.1)
  have a : ∀ n, Obs u (z n) := fun n => (hz n).1
  have L (t : E F) : P.fixed z (lo t) := by
    intro δ hd
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (P.m.real Set.univ)
    rw [mul_zero] at ht
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖t‖),
      ht.eventually (gt_mem_nhds hd)] with n hn hn'
    apply lt_of_le_of_lt _ hn'
    rw [← smul_eq_mul,← integral_const]
    exact integral_mono (P.int (((a n).shift _).sub (a n)).abs') (integrable_const _)
      ((hz n).2.2.2.2 _ hn)
  have H := P.compact_limit hk a (fun n => (hz n).2.1) (fun n => (hz n).2.2.1)
    (P.mautner a hc L)
  obtain ⟨n,hn⟩ := (H.eventually (gt_mem_nhds he)).exists
  exact (not_lt_of_ge (hz n).2.2.2.1) hn
end Place

def Regular {X : Type*} [Group X] [TopologicalSpace X] (f : X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 (1:X), ∀ x, |f (y*x)-f x| ≤ ε

lemma cont_lo : Continuous (lo : E F → G F) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_const (y:=(1:E F))
  · exact continuous_const (y:=(0:E F))
  · exact continuous_id
  · exact continuous_const (y:=(1:E F))

lemma contract {f : G F → ℝ} (hf : Regular f) (R ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : E F, ‖t‖ ≤ R → ∀ x,
      |f (dilation F n * (lo t * x)) - f (dilation F n * x)| ≤ ε := by
  have h := cont_lo.continuousAt (x:=(0:E F))
  rw [ContinuousAt,lo_zero] at h
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (h.eventually (hf ε he))
  have q := (((num_to_zero F).pow 2).norm).mul_const R
  rw [zero_pow (by decide : 2 ≠ 0),norm_zero,zero_mul] at q
  filter_upwards [q.eventually (gt_mem_nhds hd)] with n hn
  intro t ht x
  have b : dist ((↑(num F n)⁻¹:E F)^2*t) 0 < δ := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))) hn
  change |f (dg (num F n) * (lo t * x)) - f (dg (num F n) * x)| ≤ _
  rw [← mul_assoc, diag_lo,mul_assoc]
  exact hδ b _

namespace Place
variable {Γ : Type*} [Group Γ] [Countable Γ] {u : Γ →* G F} (P : Place u (Haar F))
  {K : Set (G F)} {f : G F → ℝ}

lemma upper_mix (hk : IsCompact K) (a : Obs u f) (hr : Regular f) (h : P.I f = 0)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in K, f (dilation F n*x) ∂Haar F) < ε := by
  obtain ⟨M,hM⟩ := a.bdd
  by_contra hn
  have H : ∃ᶠ n in atTop, ε ≤ ∫ x in K, f (dilation F n*x) ∂Haar F := by
    simpa [Filter.frequently_atTop] using hn
  apply P.rule_out hk (M:=M) he
  intro m
  obtain ⟨n,hn,hn'⟩ := (H.and_eventually (contract hr m (1/((m:ℝ)+1)) (by positivity))).exists
  exact ⟨_,a.shift (dilation F n), fun _ => hM _, (P.move a _).trans h,hn,hn'⟩

lemma mix (hk : IsCompact K) (a : Obs u f) (hr : Regular f) (h : P.I f = 0) :
    Tendsto (fun n => ∫ x in K, f (dilation F n*x) ∂Haar F) atTop (𝓝 0) := by
  have an : Obs u (fun x => -f x) := by
    obtain ⟨M,hM⟩ := a.bdd
    exact ⟨a.cont.neg, by simp [a.per], M, fun x => by rw [abs_neg]; exact hM _⟩
  have hn : Regular (fun x => -f x) := by
    intro ε he
    filter_upwards [hr ε he] with y hy
    intro x
    rw [show -f (y*x) - -f x = -(f (y*x)-f x) by ring,abs_neg]; exact hy x
  have hz : P.I (fun x => -f x) = 0 := by unfold I at *; rw [integral_neg,h,neg_zero]
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [P.upper_mix hk a hr h ε he,P.upper_mix hk an hn hz ε he] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [integral_neg] at hn'
  exact ⟨neg_lt.mp hn',hn⟩

def avg (f : G F → ℝ) := P.I f / P.m.real Set.univ

lemma center (a : Obs u f) (hr : Regular f) :
    Obs u (fun x => f x-P.avg f) ∧ Regular (fun x => f x-P.avg f) ∧
    P.I (fun x => f x-P.avg f) = 0 := by
  have c : Obs u (fun _ => P.avg f) := ⟨continuous_const,fun _ _ => rfl,_,fun _ => le_rfl⟩
  refine ⟨a.sub c,?_,?_⟩
  · intro ε he
    simpa only [sub_sub_sub_cancel_right] using hr ε he
  unfold I
  rw [integral_sub (P.int a) (P.int c),integral_const,smul_eq_mul]
  unfold avg I
  rw [mul_div_cancel₀ _ P.volume_pos.ne',sub_self]
end Place

def Bound {X : Type*} (f : X → ℝ) := ∃ M : ℝ, ∀ x, |f x| ≤ M

namespace Bound
variable {X Y : Type*} {f g : X → ℝ}
lemma comp (h : Bound f) (k : Y → X) : Bound (fun y => f (k y)) := by
  obtain ⟨M,hM⟩ := h; exact ⟨M,fun _ => hM _⟩
lemma sub (h : Bound f) (k : Bound g) : Bound (fun x => f x - g x) := by
  obtain ⟨M,hM⟩ := h; obtain ⟨N,hN⟩ := k
  exact ⟨M+N,fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩
lemma const (c : ℝ) : Bound (fun _ : X => c) := ⟨|c|,fun _ => le_rfl⟩
end Bound

structure Mean (X : Type*) where
  L : (X → ℝ) → ℝ
  const : ∀ c : ℝ, L (fun _ => c) = c
  sub : ∀ {f g}, Bound f → Bound g → L (fun x => f x - g x) = L f - L g
  norm : ∀ {f C}, (∀ x, |f x| ≤ C) → |L f| ≤ C

section Means
variable {X Y : Type*}

lemma ultra (U : Ultrafilter Y) {f : Y → ℝ} (h : Bound f) :
    Tendsto f (U:Filter Y) (𝓝 (limUnder (U:Filter Y) f)) := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a:=-M) (b:=M)).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.mpr (show f ⁻¹' Set.Icc (-M) M ∈ (U:Filter Y) from
      Eventually.of_forall fun y => abs_le.mp (hM y)))
  have ht : Tendsto f (U:Filter Y) (𝓝 x) := hx
  rwa [ht.limUnder_eq]

def Mean.lim (U : Ultrafilter Y) (A : Y → Mean X) : Mean X where
  L f := limUnder (U:Filter Y) (fun y => (A y).L f)
  const c := by simp only [Mean.const]; exact tendsto_const_nhds.limUnder_eq
  sub {f g} hf hg := by
    have b {k} (h : Bound k) : Bound (fun y => (A y).L k) := by
      obtain ⟨M,hM⟩ := h; exact ⟨M,fun y => (A y).norm hM⟩
    simp only [Mean.sub _ hf hg]
    exact ((ultra U (b hf)).sub (ultra U (b hg))).limUnder_eq
  norm {f C} h := by
    have b : ∀ y, |(A y).L f| ≤ C := fun y => (A y).norm h
    exact le_of_tendsto (ultra U ⟨C,b⟩).abs (Eventually.of_forall b)

def Mean.sample (x : X) : Mean X where
  L f := f x
  const _ := rfl
  sub _ _ := rfl
  norm h := h x

def Mean.iterate (A : Mean X) (t : X → X) (n : ℕ) : Mean X where
  L f := (∑ j ∈ Finset.range (n+1), A.L (fun x => f (t^[j] x))) / (n+1)
  const c := by simp [Mean.const]; field_simp
  sub {f g} hf hg := by
    simp_rw [fun j => A.sub (hf.comp (t^[j])) (hg.comp (t^[j]))]
    rw [Finset.sum_sub_distrib,sub_div]
  norm {f C} h := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n+1),div_le_iff₀ (by positivity)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.range (n+1))
      (fun i _ => A.norm (f:=fun x => f (t^[i] x)) (C:=C) (fun _ => h _))

def Mean.fixes (A : Mean X) (t : X → X) :=
  ∀ f : X → ℝ, Bound f → A.L (fun x => f (t x)) = A.L f

lemma comm_mean [Nonempty X] {ι : Type*} (t : ι → X → X)
    (comm : ∀ i j, Function.Commute (t i) (t j)) : ∃ A : Mean X, ∀ i, A.fixes (t i) := by
  have finite (s : Finset ι) : ∃ A : Mean X, ∀ i ∈ s, A.fixes (t i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Mean.sample (Classical.arbitrary _),by simp⟩
    | @insert i s _ ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
      let B := A.iterate (t i)
      refine ⟨Mean.lim U B,fun j hj f hf => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨M,hM⟩ := hf
        let b (n : ℕ) := A.L (fun x => f ((t j)^[n] x))
        have eq (n : ℕ) :
            (B n).L (fun x => f (t j x)) - (B n).L f = (b (n+1)-b 0)/((n:ℝ)+1) := by
          have e := Finset.sum_range_succ' b (n+1)
          rw [Finset.sum_range_succ b (n+1)] at e
          have e' : ∑ k ∈ Finset.range (n+1), b (k+1) =
              ∑ k ∈ Finset.range (n+1), A.L (fun x => f (t j ((t j)^[k] x))) := by
            simp [b,Function.iterate_succ_apply']
          change (∑ k ∈ Finset.range (n+1), A.L (fun x => f (t j ((t j)^[k] x)))) / _ -
              (∑ k ∈ Finset.range (n+1), b k) / _ = _
          rw [← e',← sub_div]; congr 1; linarith
        have small : Tendsto (fun n : ℕ => (B n).L (fun x => f (t j x)) - (B n).L f)
            atTop (𝓝 0) := by
          have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (M+M)
          rw [mul_zero] at l
          apply squeeze_zero_norm _ l
          intro n
          rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1),
            ← mul_div_assoc,mul_one]
          have hb (n) : |b n| ≤ M := A.norm (fun _ => hM _)
          exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb _) (hb _)))
            (by positivity)
        apply sub_eq_zero.mp
        exact tendsto_nhds_unique
          ((ultra U (f:=fun n => (B n).L (fun x => f (t j x)))
            ⟨M,fun _ => Mean.norm _ (fun _ => hM _)⟩).sub
          (ultra U (f:=fun n => (B n).L f) ⟨M,fun _ => Mean.norm _ hM⟩))
          (small.mono_left hU)
      · apply congrArg (limUnder (U:Filter ℕ))
        funext n
        unfold B Mean.iterate
        dsimp only
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        simpa only [(comm j i).iterate_right k |>.eq] using hA j hj _ (hf.comp ((t i)^[k]))
  choose A h using finite
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset ι))
  refine ⟨Mean.lim U A, fun i f hf => ?_⟩
  unfold Mean.lim; dsimp only; unfold limUnder; apply congrArg lim; apply Filter.map_congr
  filter_upwards [hU (eventually_ge_atTop ({i} : Finset ι))] with s hs
  exact h s i (hs (Finset.mem_singleton_self i)) f hf
end Means

section
variable {X Y : Type*}
def Mean.map (A : Mean X) (f : X → Y) : Mean Y where
  L h := A.L (fun x => h (f x))
  const := A.const
  sub _ _ := A.sub (Bound.comp ‹_› f) (Bound.comp ‹_› f)
  norm h := A.norm (fun _ => h _)

def Mean.bind (A : Mean X) (B : X → Mean Y) : Mean Y where
  L f := A.L (fun x => (B x).L f)
  const c := by simp only [Mean.const]
  sub {f g} hf hg := by
    have bd {k} (h : Bound k) : Bound (fun x => (B x).L k) := by
      obtain ⟨M,hM⟩ := h; exact ⟨M,fun _ => Mean.norm _ hM⟩
    simp only [Mean.sub _ hf hg]
    exact A.sub (bd hf) (bd hg)
  norm h := A.norm (fun _ => Mean.norm _ h)

open BoundedContinuousFunction
variable [TopologicalSpace X]

lemma Mean.lift (A : Mean X) : ∃ L : (X →ᵇ ℝ) →L[ℝ] ℝ, ∀ f, L f = A.L f := by
  have b (f : X →ᵇ ℝ) : Bound f := ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩
  let l : (X →ᵇ ℝ) →+ ℝ := {
    toFun := fun f => A.L f
    map_zero' := A.const _
    map_add' := by
      intro f g
      have h := A.sub (b (f+g)) (b g)
      simp only [coe_add, Pi.add_apply,add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm }
  have hl : Continuous l := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← map_sub,NNReal.coe_one,one_mul,dist_eq_norm]
    exact A.norm (fun i => (x-y).norm_coe_le_norm i)
  exact ⟨l.toRealLinearMap hl,fun _ => rfl⟩

lemma Mean.torus [AddCommGroup X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {ν : Measure X} [ν.IsAddLeftInvariant] {s : Set X}
    {L : AddSubgroup X} [Countable L] (D : IsAddFundamentalDomain L s ν)
    (hν : ν s < ⊤) (A : Mean X) (ha : ∀ a, A.fixes fun x => a+x)
    {f : X → ℝ} (hf : Bound f) (hc : Continuous f) (p : ∀ i : L, ∀ x, f (i.val+x) = f x)
    (r : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝 (0:X), ∀ x, |f (a+x)-f x| ≤ ε) :
    (∫ x in s, f x ∂ν) = (ν.real s) * A.L f := by
  obtain ⟨C,hC⟩ := hf
  let B (a : X) : X →ᵇ ℝ := mkOfBound
    ⟨fun x => f (a+x),hc.comp (continuous_const.add continuous_id)⟩ (C+C)
    (fun x y => by rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hC _) (hC _)))
  have cont : Continuous B := by
    rw [continuous_iff_continuousAt]
    intro a
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h := ((continuous_id.sub (continuous_const (y:=a))).tendsto a)
    change Tendsto (fun b => b-a) (𝓝 a) (𝓝 (a-a)) at h
    rw [sub_self] at h
    filter_upwards [h.eventually (r (ε/2) (by positivity))] with b hb
    apply lt_of_le_of_lt _ (half_lt_self he)
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    change dist (f (b+x)) (f (a+x)) ≤ _
    rw [Real.dist_eq]
    simpa [← add_assoc] using hb (a+x)
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hν.ne
  have it : Integrable B (ν.restrict s) :=
    (integrable_const C).mono' cont.aestronglyMeasurable (Eventually.of_forall fun x =>
      (BoundedContinuousFunction.norm_le ((abs_nonneg _).trans (hC 0))).mpr fun _ => hC _)
  have e (t : X) : (∫ x in s, B x t ∂ν) = (∫ x in s, f x ∂ν) := by
    let φ := Homeomorph.addRight t
    have m : MeasurePreserving φ ν ν := measurePreserving_add_right ν t
    have T := D.preimage_of_equiv m.quasiMeasurePreserving (Function.bijective_id (α:=L))
      (by intro i a; exact add_assoc i.val a t)
    exact (D.setIntegral_eq T (f:=fun y => f (y+t)) (fun i y =>
      by change f (i.val+y+t) = _; rw [add_assoc,p])).trans
      (m.setIntegral_preimage_emb φ.measurableEmbedding f s)
  obtain ⟨l,hl⟩ := A.lift
  have b (t : X) : (∫ x in s, B x ∂ν) t = ∫ x in s, f x ∂ν :=
    ((evalCLM ℝ t).integral_comp_comm it).symm.trans (e t)
  have eq (a : X) : l (B a) = A.L f := (hl _).trans (ha a f ⟨C,hC⟩)
  have w := l.integral_comp_comm it
  simp_rw [eq,hl,funext b,A.const] at w
  rwa [setIntegral_const,smul_eq_mul,eq_comm] at w
end

structure AffineMean (F : Type*) [Field F] where
  A : Mean (E F)
  add : ∀ s : E F, A.fixes (fun x => s + x)
  mul : ∀ a : Fˣ, A.fixes (fun x => mixedEmbedding F (a:F)*x)

lemma affineMean (F : Type*) [Field F] [NumberField F] : Nonempty (AffineMean F) := by
  obtain ⟨B,hB⟩ := comm_mean (fun a x : E F => a+x) (fun _ _ _ => add_left_comm _ _ _)
  obtain ⟨C,hC⟩ := comm_mean (fun a x : Fˣ => a*x) (fun _ _ _ => mul_left_comm _ _ _)
  let e (a : Fˣ) := mixedEmbedding F (a:F)
  refine ⟨C.bind (fun a => B.map (fun x => e a * x)),?_,?_⟩
  · intro s f hf
    apply congrArg C.L
    funext a
    have hh := hB (e a⁻¹ * s) _ (hf.comp (fun x => e a * x))
    have he : e a * e a⁻¹ = 1 := by unfold e; rw [← map_mul, Units.mul_inv,map_one]
    simpa only [Mean.map,mul_add, ← mul_assoc, he,one_mul] using hh
  · intro a f hf
    have b : Bound (fun t => B.L (fun x => f (e t * x))) := by
      obtain ⟨M,hM⟩ := hf; exact ⟨M,fun t => B.norm (fun _ => hM _)⟩
    simpa only [Mean.bind,Mean.map,e,Units.val_mul,map_mul,mul_assoc] using hC a _ b

namespace AffineMean
variable (A : AffineMean F) {f : G F → ℝ}

def arc (f : G F → ℝ) (y : G F) := A.A.L fun t => f (y * up t)

lemma arc_up (hf : Bound f) (y : G F) (t : E F) : A.arc f (y*up t) = A.arc f y := by
  simpa only [arc,up_add,mul_assoc] using A.add t _ (hf.comp fun s => y * up s)

lemma arc_le (hf : Bound f) (x y : G F) {ε : ℝ}
    (h : ∀ t, |f (x * up t) - f (y * up t)| ≤ ε) : |A.arc f x - A.arc f y| ≤ ε := by
  unfold arc
  rw [← A.A.sub (hf.comp fun s => x * up s) (hf.comp fun s => y * up s)]
  exact A.A.norm h

lemma arc_torus {Γ : Type*} [Group Γ] {u : Γ →* G F}
    (a : Obs u f) (hr : Regular f) {d : Fˣ}
    (hd : ∀ i : 𝓞 F, ∃ j, u j = up (mixedEmbedding F (d*i)))
    (y : G F) :
    (∫ t in ZSpan.fundamentalDomain (latticeBasis F),
      f (y*up (mixedEmbedding F (d:F)*t))) =
      volume.real (ZSpan.fundamentalDomain (latticeBasis F)) * A.arc f y := by
  let e := mixedEmbedding F (d:F)
  have b : Bound f := a.bdd
  haveI : Countable (mixedEmbedding.integerLattice F).toAddSubgroup :=
    inferInstanceAs (Countable (mixedEmbedding.integerLattice F))
  unfold arc
  rw [← A.mul d _ (b.comp fun t => y*up t)]
  apply Mean.torus (L:=(mixedEmbedding.integerLattice F).toAddSubgroup)
    (fundamentalDomain_integerLattice F) (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
    _ A.add (b.comp fun t => y*up (e*t))
  · exact a.cont.comp (continuous_const.mul (cont_up.comp (continuous_const.mul continuous_id)))
  · rintro ⟨_,i,rfl⟩ t
    obtain ⟨j,hj⟩ := hd i
    change f (y * up (e * (mixedEmbedding F (i:F)+t))) = _
    rw [mul_add,add_comm,up_add,← mul_assoc,show e * mixedEmbedding F (i:F) = _ from
      (map_mul (mixedEmbedding F) (d:F) (i:F)).symm,← hj,a.per]
  intro ε he
  have q : Continuous (fun z => y * up (e*z) * y⁻¹) :=
    (continuous_const.mul (cont_up.comp (continuous_const.mul continuous_id))).mul continuous_const
  have h := q.tendsto 0
  simp only [mul_zero,up_zero,mul_one,mul_inv_cancel] at h
  filter_upwards [h.eventually (hr ε he)] with z hz
  intro t
  simpa only [mul_add,up_add,mul_assoc,inv_mul_cancel_left,e] using hz (y * up (e*t))


variable {Γ : Type*} [Group Γ] [Countable Γ] {u : Γ →* G F} (P : Place u (Haar F))
  {d : Fˣ} (hd : ∀ i : 𝓞 F, ∃ j, u j = up (mixedEmbedding F (d*i)))
include hd in
lemma arc_mix {K : Set (G F)} (hk : IsCompact K) (a : Obs u f) (hr : Regular f)
    (h : P.I f = 0) :
    (∀ n, IntegrableOn (fun x => A.arc f (dilation F n*x)) K (Haar F)) ∧
    Tendsto (fun n => ∫ x in K, A.arc f (dilation F n*x) ∂Haar F) atTop (𝓝 0) := by
  let T := ZSpan.fundamentalDomain (latticeBasis F)
  have hs : volume T < ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  have hc : volume.real T ≠ 0 := (ENNReal.toReal_pos
    (ZSpan.measure_fundamentalDomain_ne_zero _) hs.ne).ne'
  haveI : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hs.ne
  haveI : IsFiniteMeasure ((Haar F).restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  let w (t : E F) := up (mixedEmbedding F (d:F)*t)
  let W (n : ℕ) (x : G F) (t : E F) := f (dilation F n*x*w t)
  have cw : Continuous w := cont_up.comp (continuous_const.mul continuous_id)
  obtain ⟨M,hM⟩ := a.bdd
  have it (n) : Integrable (Function.uncurry (W n))
      (((Haar F).restrict K).prod (volume.restrict T)) := by
    have c : Continuous (Function.uncurry (W n)) :=
      a.cont.comp ((continuous_const.mul continuous_fst).mul (cw.comp continuous_snd))
    exact (integrable_const M).mono' c.aestronglyMeasurable
      (Eventually.of_forall fun x => hM _)
  have e (n x) : (∫ t in T, W n x t) = volume.real T * A.arc f (dilation F n*x) :=
    A.arc_torus a hr hd _
  constructor
  · intro n
    have i : Integrable (fun x => ∫ t in T, W n x t) ((Haar F).restrict K) :=
      (it n).integral_prod_left
    simp_rw [e] at i
    simpa only [IntegrableOn,← mul_assoc,inv_mul_cancel₀ hc,one_mul] using i.const_mul (volume.real T)⁻¹
  have l : Tendsto (fun n => ∫ t in T, ∫ x in K, W n x t ∂Haar F) atTop
      (𝓝 (∫ _t in T, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M * (Haar F).real K)
      (fun n => (it n).integral_prod_right.aestronglyMeasurable) (integrable_const _)
    · exact fun n => Eventually.of_forall fun t =>
        norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun _ _ => hM _)
    apply Eventually.of_forall
    intro t
    let φ := Homeomorph.mulRight (w t)
    have m : MeasurePreserving φ (Haar F) (Haar F) := measurePreserving_mul_right _ _
    have q := P.mix (hk.image φ.continuous) a hr h
    simp_rw [m.setIntegral_image_emb φ.measurableEmbedding,show ∀ x, φ x = x * w t from fun _ => rfl,
      ← mul_assoc] at q
    exact q
  have j (n) : (∫ t in T, ∫ x in K, W n x t ∂Haar F) =
      volume.real T * ∫ x in K, A.arc f (dilation F n*x) ∂Haar F := by
    rw [← integral_integral_swap (it n)]
    simp_rw [e,integral_const_mul]
  simp_rw [j,integral_zero] at l
  simpa only [← mul_assoc,inv_mul_cancel₀ hc,one_mul,mul_zero] using l.const_mul (volume.real T)⁻¹


set_option maxHeartbeats 500000 in
lemma thick (hf : Bound f) (hr : Regular f) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set (G F), IsCompact K ∧ 0 < (Haar F).real K ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, |A.arc f (dilation F n*x)-A.arc f (dilation F n)| ≤ ε := by
  have cd : Continuous (dg : (E F)ˣ → G F) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact Units.continuous_val
    · exact continuous_const (y:=(0:E F))
    · exact continuous_const (y:=(0:E F))
    · exact Units.continuous_val.comp continuous_inv
  have hdg := cd.tendsto 1
  rw [map_one] at hdg
  have hε := half_pos he
  let U := {p : E F × (E F)ˣ | ‖p.1 * (↑p.2⁻¹:E F)‖ ≤ 1 ∧
    ∀ x, |f (dg p.2*x) - f x| ≤ ε/2}
  have hu : U ∈ 𝓝 ((0:E F),(1:(E F)ˣ)) := by
    have c : Continuous (fun p : E F × (E F)ˣ => ‖p.1 * (↑p.2⁻¹:E F)‖) := by fun_prop
    have l := c.tendsto (0,1)
    simp only [zero_mul,norm_zero] at l
    exact (l.eventually (ge_mem_nhds (zero_lt_one' ℝ))).and
      ((continuous_snd.tendsto ((0:E F),(1:(E F)ˣ))).eventually (hdg.eventually (hr _ hε)))
  have q : Continuous (fun x : G F => (x 1 0,x 0 0)) := by fun_prop
  have w := q.tendsto 1
  change Tendsto _ _ (𝓝 ((0:E F),1)) at w
  obtain ⟨O,ho,op,mem⟩ := mem_nhds_iff.mp
    (w ((IsOpenMap.id.prodMap Units.isOpenMap_val).image_mem_nhds hu))
  obtain ⟨K,hK,mK,sK⟩ := exists_compact_subset op mem
  have pK : 0 < Haar F K := lt_of_lt_of_le (isOpen_interior.measure_pos _ ⟨_,mK⟩)
    (measure_mono interior_subset)
  refine ⟨K,hK,ENNReal.toReal_pos pK.ne' hK.measure_lt_top.ne,?_⟩
  filter_upwards [contract hr 1 _ hε] with n hn
  intro x hx
  obtain ⟨⟨t,a⟩,⟨ht,ha⟩,e⟩ := ho (sK hx)
  have a0 : x 0 0 = a := (congrArg Prod.snd e).symm
  have t0 : x 1 0 = t := (congrArg Prod.fst e).symm
  rw [gauss x a a0,t0,← mul_assoc,A.arc_up hf]
  apply A.arc_le hf
  intro s
  have eq : dilation F n * dg a = dg a * dilation F n := by
    change dg (num F n) * dg a = dg a * dg (num F n)
    rw [← map_mul,mul_comm,map_mul]
  rw [mul_assoc,mul_assoc]
  apply le_trans (abs_sub_le _ (f (dilation F n * (dg a * up s))) _)
  have b := hn _ ht (dg a * up s)
  refine (add_le_add b ?_).trans (le_of_eq (add_halves _))
  rw [← mul_assoc,eq,mul_assoc]
  exact ha _


include hd in
lemma center_limit (a : Obs u f) (hr : Regular f) (h : P.I f = 0) :
    Tendsto (fun n => A.arc f (dilation F n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨K,hK,hp,q⟩ := A.thick a.bdd hr (half_pos he)
  obtain ⟨i,l⟩ := A.arc_mix P hd hK a hr h
  haveI : IsFiniteMeasure ((Haar F).restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  filter_upwards [q,l.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε/2*(Haar F).real K by
    rw [abs_zero]; positivity))] with n hn bn
  have b := norm_setIntegral_le_of_norm_le_const (μ:=Haar F) hK.measure_lt_top
    (f:=fun x => A.arc f (dilation F n*x)-A.arc f (dilation F n)) hn
  rw [integral_sub (i n) (integrable_const _),setIntegral_const,smul_eq_mul,
    Real.norm_eq_abs,abs_sub_comm] at b
  rw [Real.dist_eq,sub_zero]
  apply lt_of_mul_lt_mul_right _ hp.le
  have b' := (abs_sub_abs_le_abs_sub _ _).trans b
  rw [abs_mul,abs_of_pos hp] at b'
  change |∫ x in K, A.arc f (dilation F n*x) ∂Haar F| < ε/2*(Haar F).real K at bn
  linarith

include hd in
lemma arc_limit (a : Obs u f) (hr : Regular f) :
    Tendsto (fun n => A.arc f (dilation F n)) atTop (𝓝 (P.avg f)) := by
  obtain ⟨b,r,h⟩ := P.center a hr
  have e := A.center_limit P hd b r h
  have hf : Bound f := a.bdd
  have t (n) : A.arc (fun x => f x-P.avg f) (dilation F n) =
      A.arc f (dilation F n) - P.avg f :=
    (A.A.sub (hf.comp fun x => dilation F n * up x) (Bound.const _)).trans
      (by rw [Mean.const];rfl)
  simpa only [t,sub_add_cancel,zero_add] using e.add_const (P.avg f)
end AffineMean


lemma mk_place {H : Subgroup (S F)} (hH : level H) : Nonempty (Place (inclH H) (Haar F)) := by
  obtain ⟨D,T⟩ := (packed hH).tile
  refine ⟨D,T,volume_finite hH T,?_,packed hH⟩
  by_contra! h
  have e := T.sum (Haar F) (fun _ => 1) measurable_const
  rw [Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp h),lintegral_zero_measure,
    lintegral_const,one_mul] at e
  exact (isOpen_univ.measure_pos (Haar F) Set.univ_nonempty).ne e

namespace Place
variable {Γ : Type*} [Group Γ] [Countable Γ] {u : Γ →* G F} (P : Place u (Haar F))
def conjHom (u : Γ →* G F) (r : G F) : Γ →* G F :=
  (MulAut.conj r).toMonoidHom.comp u
lemma twist (r : G F) : ∃ P' : Place (conjHom u r) (Haar F),
    ∀ f, P'.avg (fun x => f (x*r)) = P.avg f := by
  let φ := Homeomorph.mulRight r
  have m : MeasurePreserving φ (Haar F) (Haar F) := measurePreserving_mul_right _ _
  have hc := m.measure_preimage P.tile.meas.nullMeasurableSet
  have t : Tile (conjHom u r) (φ ⁻¹' P.D) := by
    refine ⟨P.tile.meas.preimage m.measurable, fun x => ?_⟩
    have eq (j) : φ (x * conjHom u r j) = x*r*u j := by
      change x * (r*u j*r⁻¹)*r = _; group
    simp only [Set.mem_preimage,eq]
    exact P.tile.uniq _
  have p : Pack (conjHom u r) := by
    refine ⟨(MulAut.conj r).injective.comp P.pack.inj,fun K hk => ?_⟩
    apply (P.pack.fin _ (hk.image (show Continuous (fun x => r⁻¹*x*r) by fun_prop))).subset
    intro i hi
    exact ⟨_,hi,by change r⁻¹*(r*u i*r⁻¹)*r = _;group⟩
  let Q : Place (conjHom u r) (Haar F) :=
    ⟨_,t,hc.symm ▸ P.small,hc.symm ▸ P.pos,p⟩
  refine ⟨Q,fun f => ?_⟩
  unfold avg I Place.m
  rw [show Q.D = φ ⁻¹' P.D by rfl,Measure.real,Measure.real,
    Measure.restrict_apply MeasurableSet.univ,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Set.univ_inter,hc]
  exact congrArg (· / _) (m.setIntegral_preimage_emb φ.measurableEmbedding f P.D)
end Place

lemma periods {H : Subgroup (S F)} (hH : level H) (r : S F) :
    ∃ d : Fˣ, ∀ i : 𝓞 F, ∃ j, Place.conjHom (inclH H) (incl r) j =
      up (mixedEmbedding F (d*i)) := by
  obtain ⟨m,hm,hmi,h⟩ := hH.2
  obtain ⟨e,_,he,ha⟩ := denom r⁻¹
  let d := m*e^2
  have hd : d ≠ 0 := mul_ne_zero hm (pow_ne_zero _ he)
  refine ⟨Units.mk0 d hd,fun i => ?_⟩
  have sm : small d (up (d*i)) := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [up,hd,OK]
  have hm' := h _ (small_conj hm he ha sm)
  refine ⟨⟨_,hm'⟩,?_⟩
  change incl r * incl (r⁻¹ * up (d*i) * (r⁻¹)⁻¹) * (incl r)⁻¹ = up (mixedEmbedding F (d*i))
  rw [← map_mul,← map_inv,← map_mul,show r * (r⁻¹ * up (d*i) * (r⁻¹)⁻¹) * r⁻¹ =
    up (d*i) by group]
  apply Matrix.SpecialLinearGroup.ext; intro j k
  rw [incl_apply]; fin_cases j <;> fin_cases k <;> simp [up]


lemma Regular.cont {f : G F → ℝ} (hr : Regular f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have q := (continuous_id.mul (continuous_const (y:=x⁻¹))).tendsto x
  change Tendsto (fun y => y*x⁻¹) _ (𝓝 (x*x⁻¹)) at q
  rw [mul_inv_cancel] at q
  filter_upwards [q.eventually (hr _ (half_pos he))] with y hy
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (by simpa using hy x) (half_lt_self he)

lemma Regular.tr {f : G F → ℝ} (hr : Regular f) (x r : G F) :
    Regular (fun y => f (x*y*r)) := by
  intro ε he
  have c : Continuous (fun z => x*z*x⁻¹) := by fun_prop
  have h := c.tendsto 1
  rw [mul_one,mul_inv_cancel] at h
  filter_upwards [h.eventually (hr ε he)] with z hz
  intro t
  simpa only [mul_assoc,inv_mul_cancel_left] using hz (x*t*r)

namespace AffineMean
variable (A : AffineMean F) (U : Ultrafilter ℕ)
def flow : Mean (G F) := Mean.lim U fun n => A.A.map fun t => dilation F n * up t

lemma invariant (hU : (U:Filter ℕ) ≤ atTop) {f : G F → ℝ}
    (hf : Bound f) (hr : Regular f) {H : Subgroup (S F)} (hH : level H)
    (hp : ∀ x i, i ∈ H → f (x*incl i) = f x) (y : G F) (r : S F) :
    (A.flow U).L (fun x => f (y*x*incl r)) = (A.flow U).L f := by
  obtain ⟨P⟩ := mk_place hH
  have a : Obs (inclH H) f := ⟨hr.cont,fun x i => hp x _ i.prop,hf⟩
  have aux (y : G F) (r : S F) : (A.flow U).L (fun x => f (y*x*incl r)) = P.avg f := by
    obtain ⟨Q,hQ⟩ := P.twist (incl r)
    obtain ⟨d,hd⟩ := periods hH r
    have b : Obs (Place.conjHom (inclH H) (incl r)) (fun x => f (y*x*incl r)) := by
      refine ⟨(hr.tr _ _).cont,fun x i => ?_,hf.comp _⟩
      change f (y*(x*(incl r*inclH H i*(incl r)⁻¹))*incl r) = _
      rw [show y*(x*(incl r*inclH H i*(incl r)⁻¹))*incl r = y*x*incl r*inclH H i by group,a.per]
    have w := ((A.arc_limit Q hd b (hr.tr _ _)).mono_left hU).limUnder_eq
    refine w.trans ?_
    simp_rw [mul_assoc]
    rw [hQ (fun x => f (y*x))]
    unfold Place.avg
    rw [P.move a]
  exact (aux y r).trans (by simpa using (aux 1 1).symm)
end AffineMean


def vact (r : S F) (v : Vec F) : Vec F :=
  ⟨r • v.val, fun h => v.prop (by simpa using congrArg (r⁻¹ • ·) h)⟩

@[simp] lemma act_one (v : Vec F) : vact 1 v = v := by ext; simp [vact]
lemma act_mul (r s : S F) (v : Vec F) : vact (r*s) v = vact r (vact s v) :=
  Subtype.ext (mul_smul _ _ _)
def permutation (r : S F) : Equiv.Perm (Vec F) where
  toFun := vact r
  invFun := vact r⁻¹
  left_inv v := by rw [← act_mul,inv_mul_cancel,act_one]
  right_inv v := by rw [← act_mul,mul_inv_cancel,act_one]

lemma Pairing.C_act (p : Pairing F) (g : S F) (v w z : Vec F) :
    p.C (vact g v) (vact g w) (vact g z) = p.C v w z := by
  have dr (x y : Vec F) : det (vact g x).val (vact g y).val = det x.val y.val :=
    det_smul_both _ _ _
  have r (x y : Vec F) : ratio (vact g x) (vact g y) = ratio x y := by
    by_cases h : det x.val y.val = 0
    · obtain ⟨a,ha⟩ := proportional x y h
      rw [ratio_of x y a ha]
      apply ratio_of
      change g • y.val = _
      rw [ha,smul_comm]
      rfl
    simp [ratio,dr,h]
  simp only [C,dr,r]

def zone (d : F) (B : ℝ) (g : G F) : Set (Vec F) :=
  {v | (∀ i, OK (d*v.val i)) ∧ len g v ≤ B * mini g}

lemma model {d : F} (hd : d ≠ 0) {B : ℝ} (hB : 0 < B) :
    ∃ T : Set (Vec F), T.Finite ∧ ∀ g : G F, ∃ r : S F,
      ∀ z ∈ zone d B g, vact r z ∈ T := by
  obtain ⟨C,hC,red⟩ := reduced F
  let D := {a : F | OK a ∧ ‖mixedEmbedding F a‖ ≤ 2*C*C}
  let L := {a : F | OK a ∧ ‖mixedEmbedding F a‖ ≤ ‖mixedEmbedding F d‖*(2*B*C*C)}
  have df : D.Finite := tiny _
  have lf : L.Finite := tiny _
  let R := Set.image2 (fun a b => a/(d*b)) L (insert 1 D)
  have rf : R.Finite := lf.image2 _ (df.insert 1)
  let T := (fun z : Vec F => z.val) ⁻¹' (Set.univ.pi (fun _ : Fin 2 => R))
  refine ⟨T,(Set.Finite.pi (fun _ => rf)).preimage Subtype.val_injective.injOn,fun g => ?_⟩
  obtain ⟨n,v,hv,w,hw,he,hv',h1,h2⟩ := red g
  let a := det v.val w.val
  have hvw : len g v * len g w ≤ C*C := by
    have hh := mul_le_mul_of_nonneg_left h2 (len_pos g v).le
    linarith [mul_le_mul_of_nonneg_right h1 hC.le]
  have ha : a ∈ D := ⟨OK.det hv hw,(norm_det g v w).trans (by linarith)⟩
  let r : S F := ⟨!![w.val 1 / a,-w.val 0 / a; -v.val 1, v.val 0], by
    have hn : a ≠ 0 := he
    simp only [det_fin_two,of_apply,cons_val_zero,cons_val_one]
    field_simp
    unfold a det; ring⟩
  refine ⟨r,?_⟩
  rintro z ⟨hz,hz'⟩ i _
  have b (u : Vec F) (hu : u ∈ lattice F) (hl : len g u ≤ len g w) :
      d * det z.val u.val ∈ L := by
    refine ⟨?_,?_⟩
    · unfold det
      rw [mul_sub,← mul_assoc,← mul_assoc]
      exact ((hz 0).mul (hu 1)).sub ((hz 1).mul (hu 0))
    rw [map_mul]
    apply (norm_mul_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_det g z u).trans
    rw [← hv'] at hz'
    have k := mul_le_mul hz' hl (len_pos _ _).le (mul_nonneg hB.le (len_pos _ _).le)
    linarith [mul_le_mul_of_nonneg_left hvw hB.le]
  fin_cases i
  · refine ⟨_,b w hw le_rfl,a,Set.mem_insert_of_mem _ ha,?_⟩
    change _ = (r • z.val) 0
    rw [sm]
    change d * det z.val w.val / (d*a) = w.val 1/a*z.val 0 + -w.val 0/a*z.val 1
    have hn : a ≠ 0 := he
    unfold det; field_simp;ring
  have bv := b v hv (hv'.trans_le (mini_le g hw))
  have bv' : -(d * det z.val v.val) ∈ L := ⟨bv.1.neg, by rw [map_neg,norm_neg]; exact bv.2⟩
  refine ⟨_,bv',1,Set.mem_insert _ _,?_⟩
  change _ = (r • z.val) 1
  rw [sm]
  change -(d * det z.val v.val) / (d*1) = -v.val 1*z.val 0 + v.val 0*z.val 1
  unfold det; field_simp;ring


structure Mass (X : Type*) where
  L : (X → ℝ) → ℝ
  const : ∀ c, L (fun _ => c) = c
  fin : ∃ (s : Finset X) (w : X → ℝ), ∀ f, L f = ∑ x ∈ s, w x * f x

namespace Mass
variable {X : Type*} (A B : Mass X)
lemma sub (f g : X → ℝ) : A.L (fun x => f x - g x) = A.L f - A.L g := by
  obtain ⟨s,w,h⟩ := A.fin
  simp only [h,mul_sub,Finset.sum_sub_distrib]
lemma add (f g : X → ℝ) : A.L (fun x => f x + g x) = A.L f + A.L g := by
  obtain ⟨s,w,h⟩ := A.fin
  simp only [h,mul_add,Finset.sum_add_distrib]
lemma neg (g : X → ℝ) : A.L (fun x => -g x) = -A.L g := by
  obtain ⟨s,w,h⟩ := A.fin
  simp only [h,mul_neg,Finset.sum_neg_distrib]
lemma comm (f : X → X → ℝ) :
    A.L (fun x => B.L (f x)) = B.L (fun y => A.L (fun x => f x y)) := by
  obtain ⟨s,w,h⟩ := A.fin
  obtain ⟨t,v,e⟩ := B.fin
  simp only [h,e,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

def sits (S : Set X) := ∀ (f : X → ℝ) (C : ℝ), (∀ x ∈ S, |f x| ≤ C) → |A.L f| ≤ C

def point (x : X) : Mass X where
  L f := f x
  const _ := rfl
  fin := ⟨{x},fun _ => 1,fun f => by simp⟩

def push (e : Equiv.Perm X) : Mass X where
  L f := A.L (fun x => f (e x))
  const := A.const
  fin := by
    obtain ⟨s,w,h⟩ := A.fin
    refine ⟨s.map e.toEmbedding,fun x => w (e.symm x), fun f => ?_⟩
    simp [h]
end Mass


def Cycle.extendMass {X : Type*} (K : Cycle X) : Cycle (Mass X) where
  c A B C := A.L fun x => B.L fun y => C.L fun z => K.c x y z
  rot A B C := by
    rw [Mass.comm A B]
    apply congrArg B.L; funext y
    rw [Mass.comm A C]
    exact congrArg C.L (funext fun z => congrArg A.L (funext fun x => K.rot x y z))
  neg A B C := by
    rw [Mass.comm B A]
    rw [← Mass.neg]
    apply congrArg A.L; funext x
    rw [← Mass.neg]
    apply congrArg B.L; funext y
    rw [← Mass.neg]
    exact congrArg C.L (funext (K.neg x y))
  δ A B C D := by
    have h := congrArg A.L (funext fun x => congrArg B.L (funext fun y => congrArg C.L
      (funext fun z => congrArg D.L (funext fun t => K.δ x y z t))))
    simpa only [Mass.sub,Mass.add,Mass.const] using h

def Pairing.cyc (p : Pairing F) : Cycle (Vec F) where
  c x y z := (p.C x y z : ℝ)
  rot x y z := congrArg _ (p.C_rot x y z)
  neg x y z := by rw [p.C_first, Rat.cast_neg]
  δ x y z w := by
    have h := p.cocycle x y z w
    unfold Pairing.four at h
    exact_mod_cast h

def Pairing.extC (p : Pairing F) := p.cyc.extendMass

lemma Pairing.ext_act (p : Pairing F) (r : S F) (A B C : Mass (Vec F)) :
    p.extC.c (A.push (permutation r)) (B.push (permutation r)) (C.push (permutation r)) =
      p.extC.c A B C := by
  simp only [extC,Cycle.extendMass,cyc,Mass.push,permutation,Equiv.coe_fn_mk,C_act]

lemma Pairing.zone_bound (p : Pairing F) {d : F} (hd : d ≠ 0) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, ∀ x ∈ zone d B g, ∀ y ∈ zone d B g, ∀ z ∈ zone d B g,
      |p.cyc.c x y z| ≤ C := by
  obtain ⟨T,hT,h⟩ := model hd hB
  have : Finite T := hT
  obtain ⟨K,hK⟩ := (Set.finite_range (fun t : T × T × T =>
    |p.cyc.c t.1.val t.2.1.val t.2.2.val|)).bddAbove
  refine ⟨max 1 K,lt_max_of_lt_left zero_lt_one,fun g x hx y hy z hz => ?_⟩
  obtain ⟨r,hr⟩ := h g
  have b := hK (Set.mem_range_self (⟨_,hr x hx⟩,⟨_,hr y hy⟩,⟨_,hr z hz⟩))
  simp only [cyc,C_act] at b
  exact le_max_of_le_right b


def pool (g : G F) := (short_finite g (4*mini g)).toFinset

lemma mem_pool (g : G F) (v : Vec F) : v ∈ pool g ↔ v ∈ lattice F ∧ len g v ≤ 4*mini g :=
  Set.Finite.mem_toFinset _

lemma pool_bound (F : Type*) [Field F] [NumberField F] :
    ∃ N : ℝ, 0 < N ∧ ∀ g : G F, ((pool g).card : ℝ) ≤ N := by
  obtain ⟨T,hT,h⟩ := model (one_ne_zero (α:=F)) (by norm_num : (0:ℝ) < 4)
  refine ⟨hT.toFinset.card+1,by positivity,fun g => ?_⟩
  obtain ⟨r,hr⟩ := h g
  have q : (pool g).map (permutation r).toEmbedding ⊆ hT.toFinset := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
    exact hT.mem_toFinset.mpr (hr z (by
      simpa [zone,lattice] using (mem_pool _ _).mp hz))
  have b := Finset.card_le_card q
  rw [Finset.card_map] at b
  exact le_trans (by exact_mod_cast b : ((pool g).card : ℝ) ≤ hT.toFinset.card) (by linarith)

def wt (g : G F) (v : Vec F) := max (2-len g v / mini g) 0
lemma wt_nn (g : G F) (v : Vec F) : 0 ≤ wt g v := le_max_right _ _
lemma wt_short (g : G F) (v : Vec F) (hv : wt g v ≠ 0) : len g v ≤ 2 * mini g := by
  have p := lt_of_le_of_ne (wt_nn g v) (Ne.symm hv)
  rw [wt,lt_max_iff] at p
  exact (div_le_iff₀ (mini_pos g)).mp (by linarith [p.resolve_right (lt_irrefl _)])

lemma wt_sum (g : G F) : 1 ≤ ∑ v ∈ pool g, wt g v := by
  let v := (min_exists g).choose
  have h : len g v = mini g := rfl
  have hv := (mem_pool g v).mpr ⟨(min_exists g).choose_spec.1,by linarith [mini_pos g]⟩
  apply le_trans _ (Finset.single_le_sum (f:=wt g) (fun i _ => wt_nn g i) hv)
  rw [wt,h,div_self (mini_pos _).ne'];norm_num

def sample (g : G F) : Mass (Vec F) where
  L f := (∑ v ∈ pool g, wt g v * f v) / ∑ v ∈ pool g, wt g v
  const c := by
    rw [← Finset.sum_mul,mul_div_cancel_left₀ _ (lt_of_lt_of_le zero_lt_one (wt_sum g)).ne']
  fin := ⟨pool g,fun v => wt g v / ∑ z ∈ pool g, wt g z, fun f => by
    rw [Finset.sum_div]; simp only [div_mul_eq_mul_div]⟩

lemma sample_bound (g : G F) : (sample g).sits (↑(pool g) : Set _) := by
  intro f C h
  have p := lt_of_lt_of_le zero_lt_one (wt_sum g)
  change |(∑ v ∈ pool g, wt g v * f v) / _| ≤ C
  rw [abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul,abs_of_nonneg (wt_nn _ _)]
  exact mul_le_mul_of_nonneg_left (h _ hi) (wt_nn _ _)

lemma sample_sum_eq (g : G F) (s : Finset (Vec F)) (hs : ∀ x ∈ s, x ∈ lattice F)
    (ha : ∀ v ∈ lattice F, wt g v ≠ 0 → v ∈ s) :
    ∑ v ∈ pool g, wt g v = ∑ v ∈ s, wt g v ∧ ∀ f : Vec F → ℝ,
    (sample g).L f = (∑ v ∈ s, wt g v * f v) / ∑ v ∈ s, wt g v := by
  have eq (k : Vec F → ℝ) (h : ∀ v, wt g v = 0 → k v = 0) :
      ∑ v ∈ pool g, k v = ∑ v ∈ s, k v := by
    rw [← Finset.sum_subset (show pool g ∩ s ⊆ pool g from Finset.inter_subset_left),
        ← Finset.sum_subset (show pool g ∩ s ⊆ s from Finset.inter_subset_right)]
    · intro v hv hn
      apply h
      by_contra he
      exact hn (Finset.mem_inter.mpr ⟨(mem_pool _ _).mpr ⟨hs _ hv, by
        linarith [wt_short _ _ he,mini_pos g]⟩,hv⟩)
    intro v hv hn
    exact h _ (by
      by_contra he
      exact hn (Finset.mem_inter.mpr ⟨hv,ha _ ((mem_pool _ _).mp hv).1 he⟩))
  refine ⟨eq _ fun _ => id,fun f => ?_⟩
  simp only [sample]
  rw [eq (fun v => wt g v * f v) (by intro v h; rw [h,zero_mul]),eq _ (fun _ => id)]


lemma small_motion (F : Type*) [Field F] [NumberField F] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : G F in 𝓝 1, ∀ g v, len (r*g) v ≤ (1+δ) * len g v := by
  have h (i : Fin 2) : Continuous (fun r : G F => ‖r i 0‖ + ‖r i 1‖) := by fun_prop
  have b (i : Fin 2) : ∀ᶠ r : G F in 𝓝 1, ‖r i 0‖ + ‖r i 1‖ ≤ 1+δ := by
    apply (h i).continuousAt.eventually (ge_mem_nhds _)
    fin_cases i <;> simp [hδ]
  filter_upwards [eventually_all.mpr b] with r hr
  intro g v
  unfold len
  rw [mul_smul]
  let z := g • emb v.val
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [sm]
  apply (norm_add_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (hr i) (norm_nonneg z))
  rw [add_mul]
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm _ _) (norm_nonneg _))) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)))

def ratioLen (g : G F) (v : Vec F) := len g v / mini g
lemma near_len (F : Type*) [Field F] [NumberField F] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : G F in 𝓝 1, ∀ g v, ratioLen (r*g) v ≤ (1+δ)*ratioLen g v ∧
      ratioLen g v ≤ (1+δ)*ratioLen (r*g) v := by
  let e := min 1 (δ/3)
  have he : 0 < e := by unfold e; positivity
  have l := small_motion F he
  have j := (continuous_inv (G:=G F)).tendsto 1
  rw [inv_one] at j
  filter_upwards [l,j.eventually l] with r hr hi
  have aux (g k : G F) (h : ∀ v, len k v ≤ (1+e)*len g v)
      (h' : ∀ v, len g v ≤ (1+e)*len k v) (v : Vec F) :
      ratioLen k v ≤ (1+δ)*ratioLen g v := by
    have hm : mini g ≤ (1+e)*mini k :=
      (mini_le _ (min_exists k).choose_spec.1).trans (h' _)
    have ee : (1+e)*(1+e) ≤ 1+δ := by
      nlinarith [show e ≤ 1 from min_le_left _ _,show e ≤ δ/3 from min_le_right _ _]
    unfold ratioLen
    rw [← mul_div_assoc,div_le_div_iff₀ (mini_pos _) (mini_pos _)]
    apply le_trans (mul_le_mul (h v) hm (mini_pos _).le
      (mul_nonneg (by positivity) (len_pos _ _).le))
    have t := mul_le_mul_of_nonneg_right ee (mul_nonneg (len_pos g v).le (mini_pos k).le)
    linarith
  intro g v
  have h : ∀ v, len g v ≤ (1+e)*len (r*g) v := by simpa only [inv_mul_cancel_left] using hi (r*g)
  exact ⟨aux _ _ (hr g) h v,aux _ _ h (hr g) v⟩


lemma sample_move (F : Type*) [Field F] [NumberField F] {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ r : G F in 𝓝 1, ∀ g, (sample (r*g)).sits (↑(pool g) : Set _) ∧
      ∀ f : Vec F → ℝ, (∀ v ∈ pool g, |f v| ≤ C) →
        |(sample (r*g)).L f - (sample g).L f| ≤ ε := by
  obtain ⟨N,hN,b⟩ := pool_bound F
  let δ := min 1 (ε/(N*(4*C)))
  have hd : 0 < δ := by unfold δ;positivity
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ * (N*(4*C)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [near_len F hd] with r hr
  intro g
  let k := r*g
  have short (x : G F) (v) (h : wt x v ≠ 0) : ratioLen x v ≤ 2 :=
    (div_le_iff₀ (mini_pos _)).mpr (wt_short _ _ h)
  have ha (v) (hv : v ∈ lattice F) (h : wt k v ≠ 0) : v ∈ pool g := by
    apply (mem_pool g v).mpr
    refine ⟨hv,(div_le_iff₀ (mini_pos g)).mp ?_⟩
    exact (hr g v).2.trans ((mul_le_mul_of_nonneg_left (short _ v h)
      (show 0 ≤ 1+δ by positivity)).trans (by linarith))
  obtain ⟨hw,eq⟩ := sample_sum_eq k (pool g) (fun x hx => ((mem_pool g x).mp hx).1) ha
  have m := wt_sum k
  rw [hw] at m
  have p := lt_of_lt_of_le zero_lt_one m
  have sits : (sample k).sits (↑(pool g) : Set _) := by
    intro f L h
    rw [eq f,abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [abs_mul,abs_of_nonneg (wt_nn _ _)]
    exact mul_le_mul_of_nonneg_left (h _ hi) (wt_nn _ _)
  refine ⟨sits,fun f hf => ?_⟩
  have w (x y : G F) (v : Vec F) (h : ratioLen y v ≤ (1+δ)*ratioLen x v) :
      wt x v - wt y v ≤ 2*δ := by
    by_cases ht : wt x v = 0
    · rw [ht];linarith [wt_nn y v]
    have b := mul_le_mul_of_nonneg_left (short x v ht) hd.le
    have q : wt x v = 2-ratioLen x v :=
      max_eq_left (le_of_not_ge (fun hh => ht (max_eq_right hh)))
    rw [q]
    linarith [show 2-ratioLen y v ≤ wt y v from le_max_left _ _]
  let z := (sample g).L f
  let u (v) := f v - z
  have hz : |z| ≤ C := sample_bound g f C hf
  have heq : (sample g).L u = 0 := by
    unfold u z; rw [Mass.sub,Mass.const,sub_self]
  have z0 : ∑ v ∈ pool g, wt g v * u v = 0 :=
    (div_eq_zero_iff.mp heq).resolve_right (lt_of_lt_of_le zero_lt_one (wt_sum g)).ne'
  have le : |∑ v ∈ pool g, wt k v * u v| ≤ ε := by
    rw [← sub_zero (∑ v ∈ pool g, wt k v * u v),← z0,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (Finset.sum_le_sum (g:=fun _ => 2*δ*(C+C)) ?_)
    · rw [Finset.sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (b g) (by positivity))
      linarith
    intro v hv
    rw [← sub_mul,abs_mul]
    apply mul_le_mul _ ((abs_sub _ _).trans (add_le_add (hf v hv) hz)) (abs_nonneg _) (by positivity)
    exact abs_sub_le_iff.mpr ⟨w k g _ (hr g v).2,w g k _ (hr g v).1⟩
  change |(sample k).L f - z| ≤ ε
  have e : (sample k).L f - z = (sample k).L u := by unfold u; rw [Mass.sub,Mass.const]
  rw [e,eq,abs_div,abs_of_pos p,div_le_iff₀ p]
  exact le.trans (le_mul_of_one_le_right he.le m)


lemma Mass.ext {X : Type*} {A B : Mass X} (h : ∀ f, A.L f = B.L f) : A = B := by
  cases A; cases B; congr; exact funext h

lemma sample_perm (g k : G F) (e : Equiv.Perm (Vec F))
    (hi : ∀ v, v ∈ lattice F ↔ e v ∈ lattice F)
    (hl : ∀ v, len g v = len k (e v)) :
    (sample g).push e = sample k := by
  have eq : mini g = mini k := by
    apply le_antisymm
    · obtain ⟨v,hv⟩ := e.surjective (min_exists k).choose
      have hv' : v ∈ lattice F := (hi v).mpr (by rw [hv];exact (min_exists k).choose_spec.1)
      exact (mini_le g hv').trans (by rw [hl,hv]; exact le_rfl)
    exact (mini_le k ((hi _).mp (min_exists g).choose_spec.1)).trans (hl _).symm.le
  have hw (v) : wt g v = wt k (e v) := by rw [wt,wt,hl,eq]
  have s : (pool g).map e.toEmbedding = pool k := by
    ext v
    obtain ⟨z,rfl⟩ := e.surjective v
    rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_pool,mem_pool,hi,hl,eq]
  apply Mass.ext; intro f
  simp only [Mass.push,sample,← s,Finset.sum_map,Equiv.coe_toEmbedding,hw]

lemma sample_right (g : G F) {a : S F} (ha : integral a) :
    (sample (g*incl a)).push (permutation a) = sample g := by
  apply sample_perm
  · intro v
    constructor
    · exact integral_smul ha
    intro h
    have k := integral_smul (integral_inv ha) (v:=a • v.val) h
    rwa [inv_smul_smul] at k
  intro v
  rw [len,len,mul_smul,incl_smul]
  rfl

set_option maxHeartbeats 600000 in
lemma swap_norm (w : InfinitePlace F) (v : V (E F)) :
    ‖swapAt w • v‖ = ‖v‖ := by
  have h (v : V (E F)) : ‖swapAt w • v‖ ≤ ‖v‖ := by
    have b (i) := norm_le_pi_norm v i
    have t (i) := (max_le_iff.mp (show max ‖(v i).1‖ ‖(v i).2‖ ≤ ‖v‖ from b i))
    have r (i j) := (norm_le_pi_norm (v i).1 j).trans (t i).1
    have c (i j) := (norm_le_pi_norm (v i).2 j).trans (t i).2
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [sm,Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _),
      pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    fin_cases i <;> constructor <;> intro j <;> by_cases hj : j.val = w <;>
      simp [swapAt,hj,-Real.norm_eq_abs,r,c]
  have k (v : V (E F)) : ‖(swapAt w)⁻¹ • v‖ ≤ ‖v‖ := by
    have b (i) := norm_le_pi_norm v i
    have t (i) := (max_le_iff.mp (show max ‖(v i).1‖ ‖(v i).2‖ ≤ ‖v‖ from b i))
    have r (i j) := (norm_le_pi_norm (v i).1 j).trans (t i).1
    have c (i j) := (norm_le_pi_norm (v i).2 j).trans (t i).2
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [sm,Matrix.SpecialLinearGroup.SL2_inv_expl,Prod.norm_def,max_le_iff,
      pi_norm_le_iff_of_nonneg (norm_nonneg _),pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    fin_cases i <;> constructor <;> intro j <;> by_cases hj : j.val = w <;>
      simp [swapAt,hj,-Real.norm_eq_abs,r,c]
  exact le_antisymm (h v) (by simpa using k (swapAt w • v))

lemma sample_swap (w : InfinitePlace F) (g : G F) :
    sample ((swapAt w)⁻¹*g) = sample g := by
  have h := sample_perm g ((swapAt w)⁻¹*g) (Equiv.refl _) (fun _ => Iff.rfl) (by
    intro v
    have e := swap_norm w (((swapAt w)⁻¹*g) • emb v.val)
    rw [← mul_smul,mul_inv_cancel_left] at e
    exact e)
  exact h.symm


section Families
variable {I : Type*} {x : I → G F} {s t u : I → Set (Vec F)}
def Limited (x : I → G F) (s : I → Set (Vec F)) :=
  ∃ d : F, d ≠ 0 ∧ OK d ∧ ∃ B : ℝ, 0 < B ∧ ∀ i, s i ⊆ zone d B (x i)

lemma Limited.union (h : Limited x s) (k : Limited x t) :
    Limited x (fun i => s i ∪ t i) := by
  obtain ⟨d,hd,di,B,b,h⟩ := h
  obtain ⟨e,he,ei,C,c,k⟩ := k
  refine ⟨d*e,mul_ne_zero hd he,di.mul ei,max B C,lt_max_of_lt_left b,fun i v hv => ?_⟩
  rcases hv with hv|hv
  · obtain ⟨a,l⟩ := h i hv
    exact ⟨fun j => by rw [mul_comm d,mul_assoc];exact ei.mul (a j),
      l.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mini_pos _).le)⟩
  obtain ⟨a,l⟩ := k i hv
  exact ⟨fun j => by rw [mul_assoc];exact di.mul (a j),
    l.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mini_pos _).le)⟩

lemma Pairing.limited (p : Pairing F) (a : Limited x s) (b : Limited x t) (c : Limited x u) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ v ∈ s i, ∀ w ∈ t i, ∀ z ∈ u i, |p.cyc.c v w z| ≤ C := by
  obtain ⟨d,hd,_,B,hB,h⟩ := (a.union b).union c
  obtain ⟨C,hC,h'⟩ := p.zone_bound hd hB
  exact ⟨C,hC,fun i v hv w hw z hz => h' _ v (h i (.inl (.inl hv)))
    w (h i (.inl (.inr hw))) z (h i (.inr hz))⟩

lemma Pairing.bounded (p : Pairing F) (a : Limited x s) (b : Limited x t) (c : Limited x u)
    {A B C : I → Mass (Vec F)} (ha : ∀ i, (A i).sits (s i))
    (hb : ∀ i, (B i).sits (t i)) (hc : ∀ i, (C i).sits (u i)) :
    Bound (fun i => p.extC.c (A i) (B i) (C i)) := by
  obtain ⟨M,_,h⟩ := p.limited a b c
  exact ⟨M, fun i => ha i _ _ (fun v hv => hb i _ _ (fun w hw => hc i _ _ (h i v hv w hw)))⟩
end Families

def frame (x : G F) (a : Both F) := a.1⁻¹*x*incl a.2
def vertex (x : G F) (a : Both F) := (sample (frame x a)).push (permutation a.2)
def rays (x : G F) (a : Both F) := vact a.2 '' (↑(pool (frame x a)) : Set _)
lemma vertex_sits (x : G F) (a : Both F) : (vertex x a).sits (rays x a) :=
  fun f C h => sample_bound _ (fun v => f (vact a.2 v)) C (fun v hv => h _ ⟨v,hv,rfl⟩)

lemma denom_vec {d : F} {a : S F} (h : ∀ i j, OK (d*a i j)) {v : Vec F}
    (hv : v ∈ lattice F) (i) : OK (d * (vact a v).val i) := by
  change OK (d*(a • v.val) i)
  rw [sm,mul_add,← mul_assoc,← mul_assoc]
  exact ((h _ _).mul (hv _)).add ((h _ _).mul (hv _))


lemma mini_frame {a : Both F} {C : ℝ} (ha : a.1 ∈ box F C)
    {d : F} (hd : d ≠ 0) (h : ∀ i j, OK (d*a.2⁻¹ i j)) (x : G F) :
    mini (frame x a) ≤ 2*C*‖mixedEmbedding F d‖ * mini x := by
  let v := (min_exists x).choose
  let z : Vec F := ⟨d • (a.2⁻¹ • v.val),smul_ne_zero hd (vact a.2⁻¹ v).prop⟩
  have hz : z ∈ lattice F := denom_vec h (min_exists x).choose_spec.1
  have e : frame x a • emb z.val =
      a.1⁻¹ • (mixedEmbedding F d • x • emb v.val) := by
    change (a.1⁻¹*x*incl a.2) • emb (d • (a.2⁻¹ • v.val)) = _
    rw [mul_smul,mul_smul,incl_smul,smul_comm a.2,smul_inv_smul,emb_scale,smul_comm x]
  apply (mini_le (frame x a) hz).trans
  rw [len,e,mul_assoc]
  apply (sm_bound (inv_bound ha) _).trans
  exact mul_le_mul_of_nonneg_left (norm_smul_le _ _) (mul_nonneg (by norm_num)
    ((norm_nonneg _).trans (ha 0 0)))

lemma rays_lim {I : Type*} (x : I → G F) (a : I → Both F) {r : S F}
    (hr : ∀ i, (a i).2 = r) {C : ℝ} (hc : 0 < C) (ha : ∀ i, (a i).1 ∈ box F C) :
    Limited x (fun i => rays (x i) (a i)) := by
  obtain ⟨d,di,hd,h⟩ := denom r
  obtain ⟨e,_,he,h'⟩ := denom r⁻¹
  have en := norm_pos_iff.mpr (show mixedEmbedding F e ≠ 0 by
    rw [← map_zero (mixedEmbedding F)]; exact (mixedEmbedding F).injective.ne he)
  refine ⟨d,hd,di,2*C*(4*(2*C*‖mixedEmbedding F e‖)),by positivity,?_⟩
  rintro i _ ⟨v,hv,rfl⟩
  obtain ⟨hv',l⟩ := (mem_pool _ _).mp hv
  have m := mini_frame (a:=a i) (C:=C) (ha i) he (by rw [hr i];exact h') (x i)
  refine ⟨denom_vec (d:=d) (a:=(a i).2) (v:=v) (by rw [hr i];exact h) hv',?_⟩
  have u := sm_bound (g:=(a i).1) (C:=C) (ha i) (frame (x i) (a i) • emb v.val)
  have e' : (a i).1 • (frame (x i) (a i) • emb v.val) =
      x i • emb (vact (a i).2 v).val := by
    rw [frame,mul_smul,mul_smul,incl_smul,smul_inv_smul]
    rfl
  rw [e'] at u
  apply u.trans
  change 2*C*len (frame (x i) (a i)) v ≤ _
  rw [mul_assoc (2*C) (4*_ ),mul_assoc 4]
  exact mul_le_mul_of_nonneg_left
    (l.trans (mul_le_mul_of_nonneg_left m (by norm_num))) (by positivity)

lemma box_exists (a : G F) : ∃ C : ℝ, 0 < C ∧ a ∈ box F C := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun p : Fin 2 × Fin 2 => ‖a p.1 p.2‖)).bddAbove
  exact ⟨max 1 M,lt_max_of_lt_left zero_lt_one,fun i j =>
    le_max_of_le_right (hM (Set.mem_range_self (i,j)))⟩

lemma rays_const {I : Type*} (x : I → G F) (a : Both F) :
    Limited x (fun i => rays (x i) a) := by
  obtain ⟨C,hc,h⟩ := box_exists a.1
  exact rays_lim x (fun _ => a) (fun _ => rfl) hc (fun _ => h)

lemma vertex_move (a : Both F) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ y : G F in 𝓝 1, ∀ x, (vertex (y*x) a).sits (rays x a) ∧
      ∀ f : Vec F → ℝ, (∀ v ∈ rays x a, |f v| ≤ C) →
        |(vertex (y*x) a).L f - (vertex x a).L f| ≤ ε := by
  have l : Continuous (fun y => a.1⁻¹*y*a.1) := by fun_prop
  have t := l.tendsto 1
  rw [mul_one,inv_mul_cancel] at t
  filter_upwards [t.eventually (sample_move F hc he)] with y hy
  intro x
  have h := hy (frame x a)
  rw [show a.1⁻¹*y*a.1*frame x a = frame (y*x) a by unfold frame;group] at h
  exact ⟨fun f M hf => h.1 (fun v => f (vact a.2 v)) M (fun _ hv => hf _ ⟨_,hv,rfl⟩),
    fun f hf => h.2 (fun v => f (vact a.2 v)) (fun _ hv => hf _ ⟨_,hv,rfl⟩)⟩


namespace Pairing
variable (p : Pairing F)

def obs (a b c : Both F) (x : G F) := p.extC.c (vertex x a) (vertex x b) (vertex x c)

lemma obs_bound (a b c : Both F) : Bound (p.obs a b c) :=
  p.bounded (rays_const id a) (rays_const id b) (rays_const id c)
    (fun x => vertex_sits x a) (fun x => vertex_sits x b) (fun x => vertex_sits x c)

lemma obs_regular (a b c : Both F) : Regular (p.obs a b c) := by
  obtain ⟨M,hM,h⟩ := p.limited (rays_const id a) (rays_const id b) (rays_const id c)
  intro ε he
  have ep : 0 < ε/3 := by positivity
  filter_upwards [vertex_move a hM ep,vertex_move b hM ep,vertex_move c hM ep] with y ha hb hc
  intro x
  have i := vertex_sits x a
  have j := vertex_sits x b
  have k := vertex_sits x c
  have l : |p.obs a b c (y*x) - p.extC.c (vertex x a) (vertex (y*x) b) (vertex (y*x) c)| ≤ ε/3 :=
    (ha x).2 _ (fun v hv => (hb x).1 _ _ (fun w hw => (hc x).1 _ _ (h x v hv w hw)))
  have m : |p.extC.c (vertex x a) (vertex (y*x) b) (vertex (y*x) c) -
      p.extC.c (vertex x a) (vertex x b) (vertex (y*x) c)| ≤ ε/3 := by
    rw [p.extC.rot,p.extC.rot (vertex x a) (vertex x b)]
    exact (hb x).2 (fun w => (vertex (y*x) c).L (fun z =>
      (vertex x a).L (fun v => p.cyc.c w z v))) (fun w hw =>
        (hc x).1 _ M (fun z hz => i _ M (fun v hv => by
          rw [← p.cyc.rot v];exact h x v hv w hw z hz)))
  have n : |p.extC.c (vertex x a) (vertex x b) (vertex (y*x) c) - p.obs a b c x| ≤ ε/3 := by
    unfold obs
    rw [← p.extC.rot (vertex (y*x) c),← p.extC.rot (vertex x c)]
    exact (hc x).2 (fun z => (vertex x a).L (fun v => (vertex x b).L
      (fun w => p.cyc.c z v w))) (fun z hz => i _ M (fun v hv => j _ M
        (fun w hw => by rw [p.cyc.rot];exact h x v hv w hw z hz)))
  rw [abs_le] at l m n ⊢
  constructor <;> linarith
end Pairing

lemma vertex_right (x : G F) (a : Both F) {i : S F} (hi : integral i) :
    vertex x (a*(1,i)) = vertex x a := by
  have e : frame x (a*(1,i)) = frame x a * incl i := by
    simp [frame,mul_assoc]
  unfold vertex
  rw [e,← sample_right (frame x a) hi]
  apply Mass.ext; intro f
  change (sample _).L (fun v => f (vact (a.2*i) v)) =
    (sample _).L (fun v => f (vact a.2 (vact i v)))
  simp only [act_mul]

lemma vertex_swap (x : G F) (a : Both F) (w : InfinitePlace F) :
    vertex x (a*(swapAt w,1)) = vertex x a := by
  have e : frame x (a*(swapAt w,1)) = (swapAt w)⁻¹ * frame x a := by
    simp [frame,mul_assoc]
  unfold vertex
  rw [e,sample_swap]
  simp

lemma vertex_shift (x : G F) (a b : Both F) :
    vertex x (a*b) = (vertex (frame x a) b).push (permutation a.2) := by
  have e : frame x (a*b) = frame (frame x a) b := by simp [frame,mul_assoc]
  unfold vertex; rw [e]
  apply Mass.ext; intro f
  simp only [Mass.push,permutation,Equiv.coe_fn_mk,Prod.snd_mul,act_mul]

lemma Pairing.obs_shift (p : Pairing F) (x : G F) (a b c d : Both F) :
    p.obs (a*b) (a*c) (a*d) x = p.obs b c d (frame x a) := by
  simp only [obs,vertex_shift x a,ext_act]


def intGrp (F : Type*) [Field F] : Subgroup (S F) where
  carrier := {a | integral a}
  one_mem' := integral_one
  mul_mem' := integral_mul
  inv_mem' := integral_inv

def fixer (a : S F) : Subgroup (S F) :=
  intGrp F ⊓ (intGrp F).comap (MulAut.conj a⁻¹).toMonoidHom

lemma fixer_level (a : S F) : level (fixer a) := by
  obtain ⟨e,ei,he,h⟩ := denom a⁻¹
  have hi : OK (1*e^2) := by rw [one_mul,sq]; exact ei.mul ei
  have hn : 1*e^2 ≠ 0 := by simp [he]
  exact ⟨fun _ hg => hg.1,_,hn,hi,fun _ hg =>
    ⟨small_int hn hi hg,small_int one_ne_zero OK.one (small_conj one_ne_zero he h hg)⟩⟩

lemma level.inf {H K : Subgroup (S F)} (h : level H) (k : level K) : level (H ⊓ K) := by
  obtain ⟨d,hd,di,a⟩ := h.2
  obtain ⟨e,he,ei,b⟩ := k.2
  exact ⟨fun g hg => h.1 _ hg.1,_,mul_ne_zero hd he,di.mul ei,
    fun g hg => ⟨a g (small_div ei he hg),b g (small_div di hd (by rw [mul_comm];exact hg))⟩⟩

lemma vertex_fix (x : G F) (a : Both F) {i : S F} (hi : i ∈ fixer a.2) :
    vertex x ((1,i)*a) = vertex x a := by
  have h : integral (a.2⁻¹*i*(a.2⁻¹)⁻¹) := hi.2
  rw [show (1,i)*a = a*(1,a.2⁻¹*i*(a.2⁻¹)⁻¹) by
    ext <;> simp [mul_assoc],vertex_right _ _ h]

lemma Pairing.periodic (p : Pairing F) (a b c : Both F) (x : G F) (i : S F)
    (hi : i ∈ fixer a.2 ⊓ fixer b.2 ⊓ fixer c.2) :
    p.obs a b c (x*incl i) = p.obs a b c x := by
  rw [show x*incl i = frame x (1,i) by simp [frame],← p.obs_shift]
  unfold obs
  rw [vertex_fix x a hi.1.1,vertex_fix x b hi.1.2,vertex_fix x c hi.2]


namespace Pairing
variable (p : Pairing F) (L : Mean (G F))

def transferCycle : Cycle (Both F) where
  c a b c := L.L (p.obs a b c)
  rot a b c := congrArg L.L (funext fun x => p.extC.rot _ _ _)
  neg a b c := by
    have e : p.obs b a c = fun x => 0 - p.obs a b c x := by
      funext x; rw [zero_sub];exact p.extC.neg _ _ _
    rw [e,L.sub (Bound.const _) (p.obs_bound _ _ _),L.const,zero_sub]
  δ a b c d := by
    have e : (fun x => p.obs b c d x - p.obs a c d x) =
        (fun x => p.obs a b c x - p.obs a b d x) := by
      funext x
      have h := p.extC.δ (vertex x a) (vertex x b) (vertex x c) (vertex x d)
      unfold obs;linarith
    rw [← L.sub (p.obs_bound _ _ _) (p.obs_bound _ _ _),e,
      L.sub (p.obs_bound _ _ _) (p.obs_bound _ _ _),sub_add_cancel,sub_self]

lemma transfer_sq (a b c d : Both F) :
    (p.transferCycle L).square a b c d =
      L.L (fun x => p.extC.square (vertex x a) (vertex x b) (vertex x c) (vertex x d)) :=
  (L.sub (p.obs_bound a b d) (p.obs_bound a c d)).symm

lemma transfer_stable (A : AffineMean F) {U : Ultrafilter ℕ} (hU : (U:Filter ℕ) ≤ atTop) :
    Stable (p.transferCycle (A.flow U)) := by
  intro g a b c
  change (A.flow U).L (p.obs _ _ _) = (A.flow U).L _
  rw [show p.obs (g*a) (g*b) (g*c) = fun x => p.obs a b c (frame x g)
    from funext fun x => p.obs_shift x _ _ _ _]
  exact A.invariant U hU (p.obs_bound a b c) (p.obs_regular a b c)
    (((fixer_level _).inf (fixer_level _)).inf (fixer_level _))
    (p.periodic a b c) g.1⁻¹ g.2

lemma transfer_fin (x y z : Both F) (i j k : S F) (hi : integral i) (hj : integral j)
    (hk : integral k) : (p.transferCycle L).c (x*(1,i)) (y*(1,j)) (z*(1,k)) =
      (p.transferCycle L).c x y z := by
  apply congrArg L.L; funext t
  unfold obs; rw [vertex_right _ _ hi,vertex_right _ _ hj,vertex_right _ _ hk]

lemma transfer_arch (w : InfinitePlace F) (x y z : Both F) :
    (p.transferCycle L).c (x*(swapAt w,1)) (y*(swapAt w,1)) (z*(swapAt w,1)) =
      (p.transferCycle L).c x y z := by
  apply congrArg L.L; funext t
  unfold obs; rw [vertex_swap,vertex_swap,vertex_swap]


lemma transfer_bd (b : (E F)ˣ) :
    ∃ C, ∀ a : (E F)ˣ, ‖(a:E F)‖ ≤ Real.exp 1 → ‖(↑a⁻¹:E F)‖ ≤ Real.exp 1 →
      |(p.transferCycle L).form bothD (a,1) (b,1)| ≤ C := by
  let I := {a : (E F)ˣ // ‖(a:E F)‖ ≤ Real.exp 1 ∧ ‖(↑a⁻¹:E F)‖ ≤ Real.exp 1} × G F
  let x (i : I) := i.2
  let A (i : I) := bothD (i.1.val,(1:Fˣ))
  let D (i : I) := bothD ((i.1.val,(1:Fˣ)) * (b,1))
  let B := bothD (b,(1:Fˣ))
  let O := bothD (1: (E F)ˣ × Fˣ)
  have h (a : (E F)ˣ) {C : ℝ} (hc : 0 < C) (ha : ‖(a:E F)‖ ≤ C)
      (hb : ‖(↑a⁻¹:E F)‖ ≤ C) : dg a ∈ box F C := by
    intro j k
    fin_cases j <;> fin_cases k
    exacts [ha,(show ‖(0:E F)‖ = 0 by simp).trans_le hc.le,(show ‖(0:E F)‖ = 0 by simp).trans_le hc.le,hb]
  have la := rays_lim x A (r:=dg (1:Fˣ)) (fun _ => rfl) (Real.exp_pos 1)
    (fun i => h _ (Real.exp_pos _) i.1.prop.1 i.1.prop.2)
  let N := max 1 (max ‖(b:E F)‖ ‖(↑b⁻¹:E F)‖)
  have hn : 0 < N := lt_max_of_lt_left zero_lt_one
  have ld := rays_lim x D (r:=dg ((1:Fˣ)*1)) (fun _ => rfl)
    (show 0 < Real.exp 1 * N by positivity) (fun i => by
      apply h (i.1.val*b) (by positivity)
      · rw [Units.val_mul]
        exact (norm_mul_le _ _).trans (mul_le_mul i.1.prop.1
          (le_max_of_le_right (le_max_left _ _)) (norm_nonneg _) (Real.exp_pos _).le)
      rw [mul_inv,Units.val_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul i.1.prop.2
        (le_max_of_le_right (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le))
  obtain ⟨C,hC⟩ := p.bounded (rays_const x O) la ld
    (fun i => vertex_sits (x i) O) (fun i => vertex_sits (x i) (A i))
    (fun i => vertex_sits (x i) (D i))
  obtain ⟨M,hM⟩ := p.bounded (rays_const x O) (rays_const x B) ld
    (fun i => vertex_sits (x i) O) (fun i => vertex_sits (x i) B)
    (fun i => vertex_sits (x i) (D i))
  refine ⟨C+M,fun a u v => ?_⟩
  rw [Cycle.form,transfer_sq]
  exact L.norm (fun y => (abs_sub _ _).trans
    (add_le_add (hC (⟨a,u,v⟩,y)) (hM (⟨a,u,v⟩,y))))
end Pairing


def line (a : Fˣ) : Vec F := ⟨![(a:F),0],fun h => a.ne_zero (congrFun h 0)⟩
def ray (a : Fˣ) := Mass.point (line a)
def pathG (n : ℕ) (t : E F) := dilation F n * up t

lemma path_min (n : ℕ) (t : E F) :
    mini (1:G F) ≤ 2^n * mini (pathG n t) := by
  let v := (min_exists (pathG n t)).choose
  have hv : v ∈ lattice F := (min_exists _).choose_spec.1
  have e : mini (pathG n t) = ‖dilation F n • up t • emb v.val‖ := by
    change ‖(dilation F n * up t) • emb v.val‖ = _
    rw [mul_smul]
  rw [e]
  apply le_trans _ (bound_dil _ _)
  by_cases h : v.val 1 = 0
  · have k : up t • emb v.val = emb v.val := by
      funext i;rw [sm];fin_cases i <;> simp [up,emb,h]
    rw [k];simpa only [len,one_smul] using mini_le (1:G F) hv
  let a := Units.mk0 _ h
  have ha : line a ∈ lattice F := by
    intro i;fin_cases i
    · exact hv 1
    · exact OK.zero
  apply (mini_le (1:G F) ha).trans
  rw [len,one_smul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · have q := norm_le_pi_norm (up t • emb v.val) 1
    rw [sm] at q
    change ‖emb v.val 1‖ ≤ _
    simpa only [show up t 1 0 = 0 from rfl,show up t 1 1 = 1 from rfl,
      zero_mul,one_mul,zero_add] using q
  simp [emb,line]

lemma line_lim (n : ℕ) (a : Fˣ) :
    Limited (pathG (F:=F) n) (fun _ => {line a}) := by
  obtain ⟨d,di,hd,h⟩ := denom (dg a)
  have hm := mini_pos (1:G F)
  have hl := len_pos (dilation F n) (line a)
  refine ⟨d,hd,di,len (dilation F n) (line a) / mini (1:G F) * 2^n,
    mul_pos (div_pos hl hm) (by positivity),?_⟩
  rintro t z hz
  obtain rfl : z = line a := hz
  constructor
  · intro i;fin_cases i
    · exact h 0 0
    change OK (d*0);rw [mul_zero];exact OK.zero
  have e : len (pathG n t) (line a) = len (dilation F n) (line a) := by
    have k : up t • emb (line a).val = emb (line a).val := by
      funext i;rw [sm];fin_cases i <;> simp [up,line,emb]
    rw [len,pathG,mul_smul,k];rfl
  rw [e,mul_assoc]
  exact le_trans (le_of_eq (div_mul_cancel₀ _ hm.ne').symm)
    (mul_le_mul_of_nonneg_left (path_min n t) (div_pos hl hm).le)

lemma ray_sits (a : Fˣ) : (ray a).sits {line a} := fun _ _ h => h _ rfl


def ratD : Fˣ →* Both F := bothD.comp (embU.prod (MonoidHom.id _))

lemma line_mul (a b : Fˣ) : ray (a*b) = (ray b).push (permutation (dg a)) := by
  have e : line (a*b) = vact (dg a) (line b) := by
    apply Subtype.ext; funext i
    change _ = (dg a • (line b).val) i
    rw [sm,dg_apply,dg_apply]
    fin_cases i <;> simp [line]
  apply Mass.ext;intro f
  exact congrArg f e

lemma frame_path (n : ℕ) (t : E F) (a : Fˣ) :
    frame (pathG n t) (ratD a) = pathG n (mixedEmbedding F (↑(a⁻¹^2):F)*t) := by
  have i : incl (dg a) = dg (embU a) := by
    apply Matrix.SpecialLinearGroup.ext; intro j k
    rw [incl_apply,dg_apply,dg_apply]
    fin_cases j <;> fin_cases k <;> simp [embU,← map_inv]
  have e : (dg (embU a))⁻¹ * dilation F n = dilation F n * (dg (embU a))⁻¹ := by
    change _ * dg (num F n) = dg (num F n) * _
    rw [← map_inv,← map_mul,mul_comm,map_mul]
  change (dg (embU a))⁻¹ * (dilation F n * up t) * incl (dg a) = _
  rw [i,← mul_assoc,e,mul_assoc (dilation F n) _ (up t),← map_inv,diag_up,map_inv,
    mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
  unfold pathG
  rw [Units.val_pow_eq_pow_val,map_pow]
  rfl

namespace Pairing
variable (p : Pairing F)

def edge (n : ℕ) (a b : Fˣ) (t : E F) :=
  p.extC.square (vertex (pathG n t) (ratD a)) (vertex (pathG n t) (ratD b)) (ray a) (ray b)

lemma edge_bound (n : ℕ) (a b : Fˣ) : Bound (p.edge n a b) := by
  let x := pathG (F:=F) n
  have h := rays_const x (ratD a)
  have k := rays_const x (ratD b)
  exact Bound.sub (p.bounded h k (line_lim n b) (fun i => vertex_sits (x i) _)
    (fun i => vertex_sits (x i) _) (fun _ => ray_sits b))
    (p.bounded h (line_lim n a) (line_lim n b) (fun i => vertex_sits (x i) _)
      (fun _ => ray_sits a) (fun _ => ray_sits b))

lemma edge_mul (n : ℕ) (a b c : Fˣ) (t : E F) :
    p.edge n (a*b) (a*c) t = p.edge n b c (mixedEmbedding F (↑(a⁻¹^2):F) * t) := by
  unfold edge
  rw [map_mul,map_mul,vertex_shift,vertex_shift,line_mul a b,line_mul a c,frame_path]
  exact p.extC.inv _ _ _ _ (f:=fun A => A.push (permutation (dg a))) (p.ext_act _)

lemma ray_eval (a b : Fˣ) :
    p.extC.square (ray 1) (ray a) (ray b) (ray (a*b)) = -2 * (p.B a b : ℝ) := by
  have h (c : Fˣ) : (line c).val = (c:F) • (line 1).val := by
    funext i;fin_cases i <;> simp [line]
  change (p.C (line 1) (line a) (line (a*b)):ℝ) -
    (p.C (line 1) (line b) (line (a*b)):ℝ) = _
  rw [p.C_line _ _ _ a (a*b) (h _) (h _),p.C_line _ _ _ b (a*b) (h _) (h _),
    p.right,p.right,p.diagonal,p.diagonal,p.skew b a]
  push_cast;ring


lemma arc_eval (A : AffineMean F) (n : ℕ) (a b : Fˣ) :
    A.A.L (fun t => p.extC.square (vertex (pathG n t) (ratD 1))
      (vertex (pathG n t) (ratD a)) (vertex (pathG n t) (ratD b))
      (vertex (pathG n t) (ratD (a*b)))) = -2 * (p.B a b : ℝ) := by
  let f (t : E F) := p.extC.square (vertex (pathG n t) (ratD 1))
    (vertex (pathG n t) (ratD a)) (vertex (pathG n t) (ratD b))
    (vertex (pathG n t) (ratD (a*b)))
  have hf : Bound f := ((p.obs_bound (ratD 1) (ratD a) (ratD (a*b))).sub
    (p.obs_bound (ratD 1) (ratD b) (ratD (a*b)))).comp (pathG n)
  have e (x y : Fˣ) : A.A.L (p.edge n x (x*y)) = A.A.L (p.edge n 1 y) := by
    have t := A.mul (x⁻¹^2) _ (p.edge_bound n 1 y)
    simp_rw [← edge_mul,mul_one] at t
    exact t
  have k : (fun t => f t - (-2 * (p.B a b : ℝ))) =
      (fun t => (p.edge n 1 a t - p.edge n b (a*b) t) -
        (p.edge n 1 b t - p.edge n a (a*b) t)) := by
    funext t
    unfold f
    rw [← p.ray_eval,p.extC.change_base]
    unfold edge
    ring
  have q := congrArg A.A.L k
  rw [A.A.sub hf (Bound.const _),A.A.const,
    A.A.sub ((p.edge_bound n 1 a).sub (p.edge_bound n b (a*b)))
      ((p.edge_bound n 1 b).sub (p.edge_bound n a (a*b))),
    A.A.sub (p.edge_bound _ _ _) (p.edge_bound _ _ _),
    A.A.sub (p.edge_bound _ _ _) (p.edge_bound _ _ _),e a b,
    show p.edge n b (a*b) = p.edge n b (b*a) by rw [mul_comm],e b a,
    sub_self,sub_self,sub_self] at q
  exact sub_eq_zero.mp q

lemma transfer_eval (A : AffineMean F) (U : Ultrafilter ℕ) (a b : Fˣ) :
    (p.transferCycle (A.flow U)).form bothD (embU a,a) (embU b,b) = -2 * (p.B a b : ℝ) := by
  change (p.transferCycle _).square (bothD 1) (ratD a) (ratD b)
    (bothD ((embU a,a)*(embU b,b))) = _
  rw [map_one,map_mul,show bothD (embU a,a) = ratD a by rfl,
    show bothD (embU b,b) = ratD b by rfl,← map_mul,← map_one ratD,transfer_sq]
  change limUnder (U:Filter ℕ) (fun n => A.A.L (fun t =>
      p.extC.square (vertex (pathG n t) (ratD 1)) (vertex (pathG n t) (ratD a))
        (vertex (pathG n t) (ratD b)) (vertex (pathG n t) (ratD (a*b))))) = _
  simp_rw [p.arc_eval]
  exact tendsto_const_nhds.limUnder_eq

theorem zero (a b : Fˣ) : p.B a b = 0 := by
  obtain ⟨A⟩ := affineMean F
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact vanish p ⟨p.transferCycle (A.flow U),p.transfer_stable A hU,p.transfer_fin _,
    p.transfer_arch _,p.transfer_bd _,p.transfer_eval A U⟩ a b
end Pairing

end
end Garland

theorem OMA.solution : type_of% @OMA.S_mo_185378.main := by
  intro F _ _ x
  exact Garland.reduction (fun p => p.zero) x

