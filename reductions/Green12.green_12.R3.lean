import FormalConjectures.GreensOpenProblems.«12»
import Mathlib

-- Reduction Green12.green_12.R3 of Green's Open Problem 12
-- Credit: @dchaplinsky
/-!
Fix a row and pair the two matchings across the remaining path.
One test on the middle rows recovers the rooted moment bound of
C. Davis's project, here proved directly by weighted squares.
Another gives the 9/5 moment inequality and the sufficient thresholds
p * e^6 ≥ 1 and (|A-A|/N)^8 ≤ p. Both remaining goals involve the
matching discrepancy and the squared weighted averages.
-/
open Finset
open scoped BigOperators
namespace OMA.R_Green12_green_12_R3
variable {G : Type*} [Fintype G]

-- The rooted four-variable expression is also used in C. Davis's project.
-- https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/MOMENT.md

lemma weighted_square (w h : G → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : (𝔼 i, w i) = 1) :
    (𝔼 i, w i * h i)^2 ≤ 𝔼 i, w i * (h i)^2 := by
  let m := 𝔼 i, w i * h i
  have t : 0 ≤ 𝔼 i, (w i * (h i)^2 - (w i * h i) * (2*m) + w i * (m^2)) := by
    apply expect_nonneg
    intro i _
    nlinarith only [mul_nonneg (hw i) (sq_nonneg (h i - m))]
  rw [expect_add_distrib, expect_sub_distrib, ← expect_mul, ← expect_mul, hm] at t
  change 0 ≤ _ - m * (2*m) + 1 * m^2 at t
  change m^2 ≤ _
  linarith

lemma mean_square [Nonempty G] (h : G → ℝ) : (𝔼 i, h i)^2 ≤ 𝔼 i, (h i)^2 := by
  simpa using weighted_square (fun _ : G => 1) h (fun _ => zero_le_one)
    (Fintype.expect_const _)

lemma gram_square (w : G → ℝ) (f : G → G → ℝ) (h : G → ℝ) :
    (𝔼 i, 𝔼 j, (𝔼 z, w z * f z i * f z j) * h i * h j) =
    𝔼 z, w z * (𝔼 i, f z i * h i)^2 := by
  simp_rw [sq, Finset.expect_mul_expect, expect_mul, mul_expect]
  conv_lhs =>
    enter [2, i]
    rw [expect_comm]
  rw [expect_comm]
  refine expect_congr rfl fun z _ => expect_congr rfl fun i _ =>
    expect_congr rfl fun j _ => ?_
  ring

lemma swap_weight (w h : G → ℝ) (f : G → G → ℝ) :
    (𝔼 i, (𝔼 z, w z * f z i) * h i) = 𝔼 z, w z * (𝔼 i, f z i * h i) := by
  simp_rw [expect_mul, mul_expect, mul_assoc]
  rw [expect_comm]

lemma two_matchings (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2 * (Real.sqrt a * Real.sqrt b * (Real.sqrt c * Real.sqrt d)) ≤ a*d+b*c := by
  have hs := sq_nonneg (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb,
    Real.sq_sqrt hc, Real.sq_sqrt hd] at hs
  linarith

lemma avg_translate [AddCommGroup G] (F : G → ℝ) (y : G) :
    (𝔼 a, F (a+y)) = 𝔼 a, F a :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (by intro; rfl)


-- For fixed y each coordinate of x contributes an independent triple.
lemma count_triples [AddCommGroup G] [DecidableEq G] (A : Finset G) (p : ℝ)
    (hp : 0 < p) (f : G → ℝ) (hf : ∀ a, f a = if a ∈ A then 1 / p else 0)
    (Q : G → G → G → ℝ)
    (hQ : ∀ a b c, Q a b c = 𝔼 z, f (z+a) * f (z+b) * f (z+c)) :
    ((univ.filter (fun t : (Fin 5 → G) × (Fin 5 → G) =>
      ∀ i, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card : ℝ) =
    p^15 * (Fintype.card G : ℝ)^10 *
      (𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2))) := by
  let w (y : Fin 5 → G) (i : Fin 5) (z : G) : ℝ :=
    if ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), z + y j ∈ A then 1 else 0
  have row (y : Fin 5 → G) (i : Fin 5) :
      ∑ z, w y i z = (p^3 * (Fintype.card G : ℝ)) * Q (y i) (y (i+1)) (y (i+2)) := by
    rw [hQ, mul_assoc, Fintype.card_mul_expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h₀ : z + y i ∈ A <;>
      by_cases h₁ : z + y (i+1) ∈ A <;>
      by_cases h₂ : z + y (i+2) ∈ A <;>
      simp [w, hf, h₀, h₁, h₂]
    field_simp
  have scale : p^15 * (Fintype.card G : ℝ)^10 =
      (p^3 * (Fintype.card G : ℝ))^5 * (Fintype.card (Fin 5 → G) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type_right, scale, mul_assoc,
    Fintype.card_mul_expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ x : Fin 5 → G, ∏ i : Fin 5, w y i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [w, Fintype.prod_boole]
      split_ifs <;> rfl
    _ = ∏ i : Fin 5, ∑ z, w y i z :=
      (Fintype.prod_sum (κ := fun _ : Fin 5 => G) (w y)).symm
    _ = _ := by
      simp_rw [row]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma avg_five [AddCommGroup G] (F : (Fin 5 → G) → ℝ) :
    (𝔼 y, F y) = 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, F ![a,b,c,d,e] := by
  let E : (Fin 5 → G) ≃ G × G × G × G × G :=
    { toFun := fun y => (y 0, y 1, y 2, y 3, y 4)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
      left_inv := by
        intro y
        funext i
        fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  calc
    _ = 𝔼 t : G × G × G × G × G, F (E.symm t) :=
      Fintype.expect_equiv E F (fun t => F (E.symm t))
        (fun y => congrArg F (E.symm_apply_apply y).symm)
    _ = _ := by
      simp only [← Finset.univ_product_univ, Finset.expect_product]
      rfl

lemma root_count [AddCommGroup G] (f : G → ℝ) (Q : G → G → G → ℝ)
    (hQ : ∀ a b c, Q a b c = 𝔼 z, f (z+a) * f (z+b) * f (z+c))
    (T : G → G → ℝ) (hT : ∀ a b, T a b = Q 0 a b) :
    (𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2))) =
    𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, Q a b c * Q d b c * T a b * T d c * T a d := by
  have shift (u a b c : G) : Q (a+u) (b+u) (c+u) = Q a b c := by
    rw [hQ, hQ, ← avg_translate (fun z => f (z+a) * f (z+b) * f (z+c)) u]
    refine expect_congr rfl fun z _ => ?_
    simp only [add_assoc, add_comm u]
  have rot (a b c : G) : Q a b c = Q c a b := by
    rw [hQ, hQ]
    exact expect_congr rfl fun _ _ => by ring
  have flip (a b c : G) : Q a b c = Q a c b := by
    rw [hQ, hQ]
    exact expect_congr rfl fun _ _ => by ring
  let L := fun b c a d => Q a b c * Q d b c * T a b * T d c * T a d
  rw [avg_five]
  calc
    _ = 𝔼 u : G, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, L b c a d := by
      refine expect_congr rfl fun u _ => ?_
      refine Fintype.expect_equiv (Equiv.addRight u).symm _ _ fun v => ?_
      refine Fintype.expect_equiv (Equiv.addRight u).symm _ _ fun w => ?_
      refine Fintype.expect_equiv (Equiv.addRight u).symm _ _ fun x => ?_
      refine Fintype.expect_equiv (Equiv.addRight u).symm _ _ fun y => ?_
      obtain ⟨a, rfl⟩ := (Equiv.addRight u).surjective v
      obtain ⟨b, rfl⟩ := (Equiv.addRight u).surjective w
      obtain ⟨c, rfl⟩ := (Equiv.addRight u).surjective x
      obtain ⟨d, rfl⟩ := (Equiv.addRight u).surjective y
      simp only [Equiv.symm_apply_apply]
      rw [Fin.prod_univ_five]
      change Q u (a+u) (b+u) * Q (a+u) (b+u) (c+u) * Q (b+u) (c+u) (d+u) *
        Q (c+u) (d+u) u * Q (d+u) u (a+u) = L b c a d
      have s (a b : G) : Q u (a+u) (b+u) = T a b := by
        simpa [hT] using shift u 0 a b
      rw [s, shift, shift, rot b c d, rot (c+u) (d+u) u, s, rot (d+u) u (a+u),
        rot (a+u) (d+u) u, s]
      have htc : T c d = T d c := by rw [hT, hT, flip]
      rw [htc]
      unfold L
      ring
    _ = _ := by
      rw [Fintype.expect_const, expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _


lemma symmetric_product (Q : G → G → G → ℝ) (T : G → G → ℝ)
    (Q0 : ∀ a b c, 0 ≤ Q a b c) (T0 : ∀ a b, 0 ≤ T a b)
    (Qsym : ∀ a b c, Q a b c = Q a c b)
    (B : G → G → G → ℝ)
    (hB : ∀ a b c, B a b c = Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))) :
    (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, T a d * B a b c * B d b c) ≤
    𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, Q a b c * Q d b c * T a b * T d c * T a d := by
  let L := fun b c a d => Q a b c * Q d b c * T a b * T d c * T a d
  have aux :
      2 * (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, T a d * B a b c * B d b c) ≤
        (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L b c a d) +
        (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L c b a d) := by
    simp_rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun b _ => expect_le_expect fun c _ =>
      expect_le_expect fun a _ => expect_le_expect fun d _ => ?_
    unfold L
    rw [hB, hB, ← Qsym a b c, ← Qsym d b c]
    have h := mul_le_mul_of_nonneg_left (two_matchings _ _ _ _ (T0 a b) (T0 a c)
      (T0 d b) (T0 d c)) (mul_nonneg (T0 a d) (mul_nonneg (Q0 a b c) (Q0 d b c)))
    linarith only [h]
  have rev : (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L c b a d) =
      (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L b c a d) := expect_comm _ _ _
  rw [rev] at aux
  unfold L at aux
  linarith only [aux]


lemma outer_square [Nonempty G] (f : G → ℝ) (W : G → G → ℝ)
    (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (r : G → ℝ) (hr : ∀ a, r a = 𝔼 z, f z * W z a)
    (T : G → G → ℝ) (hT : ∀ a d, T a d = 𝔼 z, f z * W z a * W z d)
    (B : G → G → G → ℝ) :
    (𝔼 a, r a * (𝔼 b, 𝔼 c, B a b c))^2 ≤
    𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, T a d * B a b c * B d b c := by
  have swap : (𝔼 a, r a * (𝔼 b, 𝔼 c, B a b c)) =
      𝔼 b, 𝔼 c, 𝔼 a, r a * B a b c := by
    simp_rw [mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [swap]
  refine (mean_square _).trans (expect_le_expect fun b _ =>
    (mean_square _).trans (expect_le_expect fun c _ => ?_))
  simp_rw [hr, hT]
  rw [gram_square f W (fun a => B a b c), swap_weight f (fun a => B a b c) W]
  exact weighted_square _ _ fn fm

lemma folded_bound [AddCommGroup G]
    (f : G → ℝ) (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (r : G → ℝ) (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (Q : G → G → G → ℝ)
    (hQ : ∀ a b c, Q a b c = 𝔼 z, f (z+a) * f (z+b) * f (z+c))
    (T : G → G → ℝ) (hT : ∀ a b, T a b = Q 0 a b) :
    (𝔼 a, r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * Real.sqrt (T a b))^2))^2 ≤
      𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2)) := by
  have Q0 (a b c) : 0 ≤ Q a b c := by
    rw [hQ]
    exact expect_nonneg fun z _ => mul_nonneg (mul_nonneg (fn _) (fn _)) (fn _)
  have T0 (a b) : 0 ≤ T a b := by rw [hT]; exact Q0 _ _ _
  have QT (a b) : T a b = 𝔼 z, f z * f (z+a) * f (z+b) := by
    simp only [hT, hQ, add_zero]
  have sym (a b c) : Q a b c = Q a c b := by
    rw [hQ, hQ]
    exact expect_congr rfl fun _ _ => by ring
  let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
  have row (a : G) : (𝔼 b, 𝔼 c, B a b c) =
      𝔼 z, f (z+a) * (𝔼 b, f (z+b) * Real.sqrt (T a b))^2 := by
    unfold B
    simp_rw [hQ, ← mul_assoc]
    exact gram_square (fun z => f (z+a)) (fun z b => f (z+b)) (fun b => Real.sqrt (T a b))
  rw [root_count f Q hQ T hT]
  refine le_trans ?_ (symmetric_product Q T Q0 T0 sym B (by intros; rfl))
  have out := outer_square f (fun z a => f (z+a)) fn fm r hr T QT B
  simp_rw [row] at out
  exact out


lemma cs_units (x y v : G → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hv : ∀ i, 0 ≤ v i) (he : ∀ i, v i^2 = x i * y i) :
    (𝔼 i, v i)^2 ≤ (𝔼 i, x i) * (𝔼 i, y i) := by
  have c := expect_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i)) (fun i => Real.sqrt (y i))
  have eq (i : G) : Real.sqrt (x i) * Real.sqrt (y i) = v i := by
    rw [← Real.sqrt_mul (hx i), ← he, Real.sqrt_sq (hv i)]
  simp_rw [eq, fun i => Real.sq_sqrt (hx i), fun i => Real.sq_sqrt (hy i)] at c
  exact c

lemma cubic_mean (w u v : G → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (he : ∀ i, w i^3 = u i^2 * v i) :
    (𝔼 i, w i)^3 ≤ (𝔼 i, u i)^2 * (𝔼 i, v i) := by
  let g := fun i => Real.sqrt (w i * v i)
  have gs (i : G) : g i^2 = w i * v i := Real.sq_sqrt (mul_nonneg (hw i) (hv i))
  have gn (i : G) : 0 ≤ g i := Real.sqrt_nonneg _
  have cs := cs_units w v g hw hv gn gs
  have ws (i : G) : w i^2 = u i * g i := by
    have e : (w i^2)^2 = (u i * g i)^2 := by
      rw [mul_pow, gs]
      linear_combination w i * he i
    exact (sq_eq_sq₀ (sq_nonneg _) (mul_nonneg (hu i) (gn i))).mp e
  have wn : 0 ≤ 𝔼 i, w i := expect_nonneg fun i _ => hw i
  have un : 0 ≤ 𝔼 i, u i := expect_nonneg fun i _ => hu i
  have vn : 0 ≤ 𝔼 i, v i := expect_nonneg fun i _ => hv i
  rcases wn.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((𝔼 i, w i)^2)^2 := by ring
    _ ≤ ((𝔼 i, u i) * (𝔼 i, g i))^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cs_units u g w hu gn hw ws) 2
    _ = (𝔼 i, u i)^2 * (𝔼 i, g i)^2 := mul_pow _ _ _
    _ ≤ (𝔼 i, u i)^2 * ((𝔼 i, w i) * (𝔼 i, v i)) :=
      mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ = _ := by ring


lemma hroot [AddCommGroup G]
    (p : ℝ) (hp : 0 ≤ p) (f : G → ℝ) (fn : ∀ i, 0 ≤ f i)
    (fp : ∀ i, p * f i ≤ 1) (r : G → ℝ) (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (T : G → G → ℝ) (hT : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b))
    (a : G) (v : G → ℝ) (vn : ∀ b, 0 ≤ v b) :
    p * (𝔼 b, T a b * v b)^2 ≤ r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * v b)^2) := by
  let k := fun z => 𝔼 b, f (z+b) * v b
  have rn : 0 ≤ r a := by
    rw [hr]
    exact expect_nonneg fun _ _ => mul_nonneg (fn _) (fn _)
  have lower : (𝔼 b, T a b * v b) =
      (𝔼 z, (f z * f (z+a)) * k z) := by
    conv_lhs =>
      enter [2, b, 1]
      rw [hT]
    exact swap_weight (fun z => f z * f (z+a)) (fun b => v b)
      (fun z b => f (z+b))
  rw [lower]
  have kn (z : G) : 0 ≤ k z :=
    expect_nonneg fun _ _ => mul_nonneg (fn _) (vn _)
  let w := fun z => f z * f (z+a)
  have wn (z : G) : 0 ≤ w z := mul_nonneg (fn _) (fn _)
  have cs := cs_units w (fun z => w z * k z^2) (fun z => w z * k z) wn
    (fun z => mul_nonneg (wn z) (sq_nonneg _)) (fun z => mul_nonneg (wn z) (kn z))
    (fun z => by ring)
  have mw : (𝔼 z, w z) = r a := (hr a).symm
  rw [mw] at cs
  calc
    _ ≤ p * (r a * (𝔼 z, w z * k z^2)) := mul_le_mul_of_nonneg_left cs hp
    _ = r a * (𝔼 z, p * (w z * k z^2)) := by rw [← mul_expect]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (expect_le_expect fun z _ => ?_) rn
      change p * (w z * k z^2) ≤ f (z+a) * k z^2
      have h := mul_le_mul_of_nonneg_right (fp z) (mul_nonneg (fn (z+a)) (sq_nonneg (k z)))
      unfold w
      linarith only [h]


lemma lag_mean [AddCommGroup G] (f r : G → ℝ)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a)) (a b : G) :
    (𝔼 z, f (z+a) * f (z+b)) = r (b-a) := by
  rw [hr, ← avg_translate (fun z => f z * f (z+(b-a))) a]
  refine expect_congr rfl fun z _ => ?_
  rw [show z + a + (b-a) = z+b by abel]

lemma lag_product [AddCommGroup G] (f r U : G → ℝ)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a)) :
    (𝔼 z, 𝔼 w, f z * f w * U (w-z)) = 𝔼 a, r a * U a := by
  simp_rw [hr, expect_mul]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  rw [← avg_translate (fun w => f z * f w * U (w-z)) z]
  simp only [add_sub_cancel_right, add_comm z]

lemma triple_l2 [AddCommGroup G] (f r : G → ℝ) (T : G → G → ℝ)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (hT : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b)) :
    (𝔼 a, 𝔼 b, (T a b)^2) = 𝔼 a, r a^3 := by
  have pair (z w : G) : (𝔼 a, f (z+a) * f (w+a)) = r (w-z) := by
    simpa only [add_comm z, add_comm w] using lag_mean f r hr z w
  have cross (k : G → ℝ) : (𝔼 a, (𝔼 z, k z * f (z+a))^2) =
      𝔼 z, 𝔼 w, k z * k w * r (w-z) := by
    simp_rw [sq, Finset.expect_mul_expect]
    rw [expect_comm]
    refine expect_congr rfl fun z _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun w _ => ?_
    rw [← pair, mul_expect]
    exact expect_congr rfl fun _ _ => by ring
  have row (a : G) : (𝔼 b, (T a b)^2) =
      𝔼 z, 𝔼 w, f z * f (z+a) * (f w * f (w+a)) * r (w-z) := by
    simp_rw [hT]
    exact cross (fun z => f z * f (z+a))
  simp_rw [row]
  calc
    _ = 𝔼 z, 𝔼 w, f z * f w * r (w-z)^2 := by
      rw [expect_comm]
      refine expect_congr rfl fun z _ => ?_
      rw [expect_comm]
      refine expect_congr rfl fun w _ => ?_
      calc
        _ = f z * f w * r (w-z) * (𝔼 a, f (z+a) * f (w+a)) := by
          rw [mul_expect]
          exact expect_congr rfl fun _ _ => by ring
        _ = _ := by rw [pair]; ring
    _ = _ := by
      rw [lag_product f r (fun a => r a^2) hr]
      exact expect_congr rfl fun _ _ => by ring


lemma triple_law [AddCommGroup G] (f U V : G → ℝ) (T : G → G → ℝ)
    (ht : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b))
    (hu : ∀ a, U (-a) = U a) :
    (𝔼 a, 𝔼 b, T a b * U a * V (b-a)) =
      𝔼 z, f z * ((𝔼 a, f (z+a) * U a) * (𝔼 b, f (z+b) * V b)) := by
  calc
    _ = 𝔼 a, 𝔼 b, 𝔼 z, f z * ((f (z+a) * U a) * (f (z+b) * V b)) := by
      refine Fintype.expect_equiv (Equiv.neg G) _ _ fun a => ?_
      refine Fintype.expect_equiv (Equiv.subRight a) _ _ fun b => ?_
      change T a b * U a * V (b-a) = 𝔼 z, f z * (f (z + -a) * U (-a) *
        (f (z + (b-a)) * V (b-a)))
      rw [ht, expect_mul, expect_mul, hu]
      refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun z => ?_
      simp only [Equiv.coe_addRight, add_neg_cancel_right,
        show z + a + (b - a) = z + b by abel]
      ring
    _ = _ := by
      simp_rw [Finset.expect_mul_expect, mul_expect]
      conv_lhs =>
        enter [2, a]
        rw [expect_comm]
      rw [expect_comm]

lemma root15 [AddCommGroup G] (f r : G → ℝ)
    (rn : ∀ a, 0 ≤ r a) (hr : ∀ a, r a = 𝔼 z, f z * f (z+a)) :
    ∃ g : G → ℝ, (∀ a, 0 ≤ g a) ∧ (∀ a, g a ^ 15 = r a) ∧ (∀ a, g (-a) = g a) := by
  refine ⟨fun a => (r a) ^ (1 / (15:ℝ)), fun a => Real.rpow_nonneg (rn a) _, ?_, ?_⟩
  · intro a
    rw [← Real.rpow_mul_natCast (rn a)]
    norm_num
  · intro a
    have e : r (-a) = r a := by
      have h := lag_mean f r hr a 0
      rw [zero_sub] at h
      rw [← h, hr a]
      exact expect_congr rfl fun _ _ => by rw [add_zero, mul_comm]
    exact congrArg (fun x : ℝ => x ^ (1 / (15:ℝ))) e


lemma fractional_moment [AddCommGroup G]
    (f r g : G → ℝ) (T : G → G → ℝ) (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (ht : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b))
    (hg : ∀ a, g a ^ 15 = r a) (ge : ∀ a, g (-a) = g a) :
    (𝔼 a, g a^27)^2 ≤ 𝔼 a, 𝔼 b, T a b * g a^14 * g (b-a)^10 := by
  let U := fun z : G => 𝔼 a, f (z+a) * g a^12
  have mainid : (𝔼 a, g a^27) = 𝔼 z, f z * U z := by
    conv_rhs => unfold U
    rw [← swap_weight f (fun a => g a^12) (fun z a => f (z+a))]
    refine expect_congr rfl fun a _ => ?_
    rw [← hr, ← hg]; ring
  rw [mainid, triple_law f (fun a => g a^14) (fun a => g a^10) T ht
    (by intro a; rw [ge])]
  refine (weighted_square f U fn fm).trans (expect_le_expect fun z _ =>
    mul_le_mul_of_nonneg_left ?_ (fn z))
  exact cs_units (fun a => f (z+a) * g a^14) (fun a => f (z+a) * g a^10)
    (fun a => f (z+a) * g a^12) (fun _ => mul_nonneg (fn _) (by positivity))
    (fun _ => mul_nonneg (fn _) (by positivity))
    (fun _ => mul_nonneg (fn _) (by positivity)) (fun _ => by ring)


lemma fractional_cs [AddCommGroup G]
    (f r g : G → ℝ) (T : G → G → ℝ)
    (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (hg : ∀ a, g a ^ 15 = r a) (gn : ∀ a, 0 ≤ g a) :
    (𝔼 a, g a^21 * (𝔼 b, r (b-a) * Real.sqrt (T a b)))^2 ≤
      (𝔼 a, g a^27) * (𝔼 a, r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * Real.sqrt (T a b))^2)) := by
  let h := fun a => 𝔼 b, r (b-a) * Real.sqrt (T a b)
  have rn (a : G) : 0 ≤ r a := by rw [← hg]; exact pow_nonneg (gn a) _
  have hn (a : G) : 0 ≤ h a := expect_nonneg fun _ _ => mul_nonneg (rn _) (Real.sqrt_nonneg _)
  have cs := cs_units (fun a => g a^27) (fun a => r a * (h a)^2)
    (fun a => g a^21 * h a) (fun a => pow_nonneg (gn a) _)
    (fun a => mul_nonneg (rn a) (sq_nonneg _))
    (fun a => mul_nonneg (pow_nonneg (gn a) _) (hn a))
    (fun a => by rw [← hg]; ring)
  refine cs.trans (mul_le_mul_of_nonneg_left (expect_le_expect fun a _ => ?_)
    (expect_nonneg fun i _ => pow_nonneg (gn i) _))
  let k := fun z => 𝔼 b, f (z+b) * Real.sqrt (T a b)
  have sw : h a = 𝔼 z, f (z+a) * k z := by
    unfold h
    simp_rw [← lag_mean f r hr a]
    exact swap_weight (fun z => f (z+a)) (fun b => Real.sqrt (T a b))
      (fun z b => f (z+b))
  rw [sw]
  exact mul_le_mul_of_nonneg_left
    (weighted_square (fun z => f (z+a)) k (fun _ => fn _) ((avg_translate f a).trans fm))
    (rn a)


lemma moment_product [AddCommGroup G]
    (f r g : G → ℝ) (T : G → G → ℝ)
    (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (ht : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b))
    (hg : ∀ a, g a ^ 15 = r a) (gn : ∀ a, 0 ≤ g a) (ge : ∀ a, g (-a) = g a) :
    (𝔼 a, g a^27)^5 ≤
      (𝔼 a, r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * Real.sqrt (T a b))^2)) *
      (𝔼 a, r a^3) := by
  let I := fun a b => T a b * g a^14 * g (b-a)^10
  let J := fun a b => g a^21 * (r (b-a) * Real.sqrt (T a b))
  have rn (a : G) : 0 ≤ r a := by rw [← hg]; exact pow_nonneg (gn a) _
  have tn (a b : G) : 0 ≤ T a b := by
    rw [ht]
    exact expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (fn _) (fn _)) (fn _)
  have ih (a b : G) : 0 ≤ I a b :=
    mul_nonneg (mul_nonneg (tn a b) (by positivity)) (by positivity)
  have jh (a b : G) : 0 ≤ J a b :=
    mul_nonneg (pow_nonneg (gn a) _) (mul_nonneg (rn _) (Real.sqrt_nonneg _))
  have ident (a b : G) : I a b ^ 3 = J a b ^ 2 * (T a b)^2 := by
    unfold I J
    rw [← hg (b-a), mul_pow _ _ 2, mul_pow _ (Real.sqrt _) 2, Real.sq_sqrt (tn a b)]
    ring
  have hc := cubic_mean (fun t : G × G => I t.1 t.2) (fun t => J t.1 t.2)
    (fun t => T t.1 t.2 ^ 2) (fun t => ih _ _) (fun t => jh _ _)
    (fun _ => sq_nonneg _) (fun t => ident _ _)
  simp only [← univ_product_univ, expect_product] at hc
  rw [triple_l2 f r T hr ht] at hc
  have bound : (𝔼 a, 𝔼 b, J a b)^2 ≤ (𝔼 a, g a^27) *
      (𝔼 a, r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * Real.sqrt (T a b))^2)) := by
    unfold J
    simp_rw [← mul_expect]
    exact fractional_cs f r g T fn fm hr hg gn
  have m0 : 0 ≤ 𝔼 a, r a^3 := expect_nonneg fun _ _ => pow_nonneg (rn _) _
  have w0 : 0 ≤ 𝔼 a, g a^27 := expect_nonneg fun _ _ => pow_nonneg (gn _) _
  have k0 : 0 ≤ 𝔼 a, r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * Real.sqrt (T a b))^2) :=
    expect_nonneg fun _ _ => mul_nonneg (rn _) (expect_nonneg fun _ _ => mul_nonneg (fn _) (sq_nonneg _))
  rcases w0.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 5 ≠ 0)]
    exact mul_nonneg k0 m0
  apply le_of_mul_le_mul_left _ h
  calc
    _ = ((𝔼 a, g a^27)^2)^3 := by ring
    _ ≤ (𝔼 a, 𝔼 b, I a b)^3 :=
      pow_le_pow_left₀ (sq_nonneg _) (fractional_moment f r g T fn fm hr ht hg ge) 3
    _ ≤ _ := hc.trans ((mul_le_mul_of_nonneg_right bound m0).trans_eq (mul_assoc _ _ _))


lemma energy_moments (g r : G → ℝ) (hg : ∀ a, g a ^ 15 = r a) (gn : ∀ a, 0 ≤ g a) :
    (𝔼 a, r a ^ 2)^6 ≤ (𝔼 a, g a^27)^5 * (𝔼 a, r a^3) := by
  have c := cs_units (fun a => g a^27) (fun a => g a^33) (fun a => r a^2)
    (fun a => pow_nonneg (gn a) _) (fun a => pow_nonneg (gn a) _) (fun a => sq_nonneg _)
    (fun a => by rw [← hg]; ring)
  have h := cubic_mean (fun a => g a^33) (fun a => g a^27) (fun a => r a^3)
    (fun a => pow_nonneg (gn a) _) (fun a => pow_nonneg (gn a) _)
    (fun a => by rw [← hg]; exact pow_nonneg (pow_nonneg (gn a) _) _)
    (fun a => by rw [← hg]; ring)
  have w : 0 ≤ 𝔼 a, g a^27 := expect_nonneg fun a _ => pow_nonneg (gn a) _
  calc
    _ = ((𝔼 a, r a^2)^2)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) c 3
    _ = (𝔼 a, g a^27)^3 * (𝔼 a, g a^33)^3 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg w 3)
    _ = _ := by ring

lemma combine_bounds (e W M p K : ℝ)
    (hp : 0 ≤ p) (hw : 0 ≤ W) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (he : e^6 ≤ W^5 * M) (hwk : W^5 ≤ K * M) (h : p * M^2 ≤ K) :
    p * e^6 ≤ K^2 ∧ p * W^10 ≤ K^3 := by
  constructor
  · have s := he.trans (mul_le_mul_of_nonneg_right hwk hm)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left s hp
      _ = K * (p * M^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hk
      _ = _ := by ring
  · calc
      _ = p * (W^5)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hw 5) hwk 2) hp
      _ = K^2 * (p * M^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring


lemma support_moments (g d : G → ℝ) (gn : ∀ a, 0 ≤ g a)
    (gm : (𝔼 a, g a ^ 15) = 1) (hd : ∀ a, d a = 0 ∧ g a = 0 ∨ d a = 1) :
    1 ≤ (𝔼 a, d a)^4 * (𝔼 a, g a^27)^5 := by
  have dn (a : G) : 0 ≤ d a := by
    rcases hd a with h|h
    · exact le_of_eq h.1.symm
    · rw [h]; exact zero_le_one
  have c := cubic_mean (fun a => g a^15) (fun a => g a^9) (fun a => g a^27)
    (fun a => pow_nonneg (gn a) _) (fun a => pow_nonneg (gn a) _)
    (fun a => pow_nonneg (gn a) _) (fun _ => by ring)
  have h := cubic_mean (fun a => g a^9) d (fun a => g a^27)
    (fun a => pow_nonneg (gn a) _) dn (fun a => pow_nonneg (gn a) _) (fun a => by
      rcases hd a with e|e
      · simp [e.1, e.2]
      · rw [e]; ring)
  have w : 0 ≤ 𝔼 a, g a^27 := expect_nonneg fun a _ => pow_nonneg (gn a) _
  have u : 0 ≤ 𝔼 a, g a^9 := expect_nonneg fun a _ => pow_nonneg (gn a) _
  rw [gm, one_pow] at c
  calc
    (1:ℝ) = 1^3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ zero_le_one c 3
    _ = ((𝔼 a, g a^9)^3)^2 * (𝔼 a, g a^27)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg u 3) h 2) (pow_nonneg w 3)
    _ = _ := by ring

lemma support_lags [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (p : ℝ) (f r g : G → ℝ) (hf : ∀ a, f a = if a ∈ A then 1 / p else 0)
    (fm : (𝔼 i, f i) = 1) (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (hg : ∀ a, g a ^ 15 = r a) (gn : ∀ a, 0 ≤ g a) :
    1 ≤ (((A ×ˢ A).image (fun t => t.1 - t.2)).card / (Fintype.card G : ℝ))^4 *
      (𝔼 a, g a^27)^5 := by
  let S := (A ×ˢ A).image (fun t => t.1 - t.2)
  let d := fun a => if a ∈ S then (1:ℝ) else 0
  have gm : (𝔼 a, g a ^ 15) = 1 := by
    simp_rw [hg, hr]
    rw [expect_comm]
    refine Eq.trans ?_ fm
    refine expect_congr rfl fun z _ => ?_
    have h : (𝔼 b, f (z+b)) = 1 := by
      simpa only [add_comm z] using (avg_translate f z).trans fm
    rw [← mul_expect, h, mul_one]
  have hd (a : G) : d a = 0 ∧ g a = 0 ∨ d a = 1 := by
    by_cases h : a ∈ S
    · exact Or.inr (if_pos h)
    refine Or.inl ⟨if_neg h, ?_⟩
    have e : g a ^ 15 = 0 := by
      rw [hg, hr]
      refine expect_eq_zero fun z _ => ?_
      by_cases hz : z ∈ A
      · have hx : z+a ∉ A := by
          intro hza
          exact h (mem_image.mpr ⟨(z+a,z), mem_product.mpr ⟨hza,hz⟩, by dsimp; abel⟩)
        simp [hf, hx]
      · simp [hf, hz]
    exact eq_zero_of_pow_eq_zero e
  have ed : (𝔼 a, d a) = S.card / (Fintype.card G : ℝ) := by
    rw [expect_eq_sum_div_card, card_univ]
    simp [d]
  have h := support_moments g d gn gm hd
  rw [ed] at h
  exact h


lemma matching_residual (f : G → ℝ) (W : G → G → ℝ)
    (Q : G → G → G → ℝ) (T : G → G → ℝ)
    (T0 : ∀ a b, 0 ≤ T a b) (hT : ∀ a d, T a d = 𝔼 z, f z * W z a * W z d)
    (Qsym : ∀ a b c, Q a b c = Q a c b)
    (B : G → G → G → ℝ)
    (hB : ∀ a b c, B a b c = Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c)))
    (R : G → G → G → G → ℝ)
    (hR : ∀ b c a d, R b c a d = Q a b c * Q d b c * T a d *
      (Real.sqrt (T a b) * Real.sqrt (T d c) - Real.sqrt (T a c) * Real.sqrt (T d b))^2) :
    (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, Q a b c * Q d b c * T a b * T d c * T a d) =
      (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, R b c a d) / 2 +
      (𝔼 b, 𝔼 c, 𝔼 z, f z * (𝔼 a, W z a * B a b c)^2) := by
  let L := fun b c a d => Q a b c * Q d b c * T a b * T d c * T a d
  have one (b c a d : G) : L b c a d + L c b a d =
      R b c a d + 2 * (T a d * B a b c * B d b c) := by
    unfold L
    rw [hB, hB, hR, ← Qsym a b c, ← Qsym d b c, sub_sq,
      mul_pow, mul_pow, Real.sq_sqrt (T0 a b), Real.sq_sqrt (T0 d c),
      Real.sq_sqrt (T0 a c), Real.sq_sqrt (T0 d b)]
    ring
  have avg (b c : G) : (𝔼 a, 𝔼 d, T a d * B a b c * B d b c) =
      𝔼 z, f z * (𝔼 a, W z a * B a b c)^2 := by
    conv_lhs =>
      enter [2, a, 2, d]
      rw [hT]
    exact gram_square f W (fun a => B a b c)
  have both : (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L b c a d) +
      (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L c b a d) =
      (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, R b c a d) + 2 * (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, T a d * B a b c * B d b c) := by
    simp_rw [mul_expect, ← expect_add_distrib, one]
  have rev : (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L c b a d) =
      (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, L b c a d) := expect_comm _ _ _
  rw [rev] at both
  simp_rw [avg] at both
  unfold L at both
  linarith only [both]

lemma narrow_case (p K e M W s : ℝ)
    (hp : 0 < p) (hm : 0 ≤ M) (hw : 0 ≤ W) (hK : K < 1)
    (he : p * e ^ 6 ≤ K ^ 2) (hr : p * M ^ 2 ≤ K) (hk : 0 ≤ K)
    (hw1 : p * W ^ 10 ≤ K ^ 3) (hw2 : W ^ 5 ≤ K * M)
    (hs : 1 ≤ s ^ 4 * W ^ 5) :
    p * e ^ 6 < 1 ∧ p * M ^ 2 < 1 ∧ p * W ^ 10 < 1 ∧ W ^ 5 < M ∧ p < s ^ 8 := by
  have we := hw1.trans_lt (pow_lt_one₀ hk hK (by decide : (3:ℕ) ≠ 0))
  have hs0 : 0 < s ^ 8 := by
    have sn : s ≠ 0 := by intro h; norm_num [h] at hs
    positivity
  have m0 : 0 < M := by
    rcases hm.eq_or_lt with h | h
    · have h' : W^5 = 0 := le_antisymm (by simpa [← h] using hw2) (pow_nonneg hw _)
      norm_num [h'] at hs
    · exact h
  refine ⟨he.trans_lt (pow_lt_one₀ hk hK (by decide : (2:ℕ) ≠ 0)),
    hr.trans_lt hK, we, hw2.trans_lt (mul_lt_of_lt_one_left m0 hK), ?_⟩
  calc
    p = p * 1^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hs 2) hp.le
    _ = s^8 * (p * W^10) := by ring
    _ < _ := mul_lt_of_lt_one_right hs0 we


lemma normalized_link [AddCommGroup G]
    (f r : G → ℝ) (T : G → G → ℝ) (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (ht : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b))
    (u : G → ℝ) (hu : ∀ b, u b = Real.sqrt (r b^3)) :
    (𝔼 a, r a^3)^3 ≤ (𝔼 a, (𝔼 b, T a b * (u b * Real.sqrt (T a b)))^2) := by
  let M := 𝔼 a, r a^3
  let C := fun a => 𝔼 b, T a b * r b^2
  let J := fun a => 𝔼 b, T a b * (u b * Real.sqrt (T a b))
  have rn (a : G) : 0 ≤ r a := by
    rw [hr]
    exact expect_nonneg fun _ _ => mul_nonneg (fn _) (fn _)
  have tn (a b : G) : 0 ≤ T a b := by
    rw [ht]
    exact expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (fn _) (fn _)) (fn _)
  have mn : 0 ≤ M := expect_nonneg fun _ _ => pow_nonneg (rn _) _
  have cn (a : G) : 0 ≤ C a := expect_nonneg fun _ _ => mul_nonneg (tn _ _) (sq_nonneg _)
  have low : M^2 ≤ 𝔼 a, r a^2 * C a := by
    have e : M = 𝔼 z, f z * (𝔼 a, f (z+a) * r a^2) := by
      rw [← swap_weight f (fun a => r a^2) (fun z a => f (z+a))]
      refine expect_congr rfl fun a _ => ?_
      rw [← hr a]; ring
    rw [e]
    refine (weighted_square f _ fn fm).trans_eq ?_
    rw [← gram_square f (fun z a => f (z+a)) (fun a => r a^2)]
    unfold C
    simp_rw [ht, mul_expect]
    exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring
  have row (a : G) : C a ^ 3 ≤ (J a)^2 * M := by
    refine cubic_mean (fun b => T a b * r b^2) (fun b => T a b * (u b * Real.sqrt (T a b)))
      (fun b => r b^3) (fun _ => mul_nonneg (tn _ _) (sq_nonneg _))
      (fun b => mul_nonneg (tn _ _) (by rw [hu]; positivity))
      (fun b => pow_nonneg (rn b) _) (fun b => ?_)
    rw [hu, mul_pow _ _ 2, mul_pow _ _ 2, Real.sq_sqrt (tn a b),
        Real.sq_sqrt (pow_nonneg (rn b) 3)]
    ring
  have high := cubic_mean (fun a => r a^2 * C a) (fun a => r a^3) (fun a => C a^3)
    (fun a => mul_nonneg (sq_nonneg _) (cn _)) (fun a => pow_nonneg (rn _) _)
    (fun a => pow_nonneg (cn _) _) (fun a => by ring)
  have last : (𝔼 a, C a^3) ≤ (𝔼 a, J a^2) * M := by
    rw [expect_mul]
    exact expect_le_expect fun a _ => row a
  change M^3 ≤ 𝔼 a, J a^2
  rcases mn.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact expect_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  calc
    _ = (M^2)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) low 3
    _ ≤ M^2 * (𝔼 a, C a^3) := high
    _ ≤ _ := mul_le_mul_of_nonneg_left last (sq_nonneg _)
    _ = _ := by ring


lemma outer_test (f : G → ℝ) (W : G → G → ℝ) (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (r : G → ℝ) (hr : ∀ a, r a = 𝔼 z, f z * W z a)
    (T : G → G → ℝ) (hT : ∀ a d, T a d = 𝔼 z, f z * W z a * W z d)
    (B : G → G → G → ℝ) (u : G → ℝ) :
    (𝔼 b, 𝔼 c, u b * u c * (𝔼 a, r a * B a b c)) ^ 2 ≤
      (𝔼 a, u a ^ 2)^2 * (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, T a d * B a b c * B d b c) := by
  let U := fun b c => 𝔼 a, r a * B a b c
  have one (b c : G) : U b c ^ 2 ≤ 𝔼 a, 𝔼 d, T a d * B a b c * B d b c := by
    unfold U
    simp_rw [hr, hT]
    rw [gram_square f W (fun a => B a b c), swap_weight f (fun a => B a b c) W]
    exact weighted_square _ _ fn fm
  have aux := expect_mul_sq_le_sq_mul_sq univ (fun t : G × G => u t.1 * u t.2)
    (fun t => U t.1 t.2)
  simp only [← univ_product_univ, expect_product, mul_pow] at aux
  have uu : (𝔼 a, u a ^ 2)^2 = 𝔼 b, 𝔼 c, u b^2 * u c^2 := by
    rw [sq (𝔼 a, u a^2), Finset.expect_mul_expect]
  refine aux.trans ?_
  rw [← uu]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun b _ => expect_le_expect fun c _ =>
    one b c) (sq_nonneg _)

lemma root_scalar (M L p D : ℝ) (mn : 0 ≤ M) (dn : 0 ≤ D)
    (lo : p * M^3 ≤ L) (hi : L^2 ≤ M^2 * D) :
    p * M^2 ≤ Real.sqrt D := by
  rcases mn.eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact Real.sqrt_nonneg _
  apply le_of_mul_le_mul_left _ h
  calc
    _ = p * M^3 := by ring
    _ ≤ L := lo
    _ ≤ _ := by
      have a : L^2 ≤ (M * Real.sqrt D)^2 := by
        rw [mul_pow, Real.sq_sqrt dn]
        exact hi
      exact le_of_sq_le_sq a (by positivity)


lemma weighted_fold [AddCommGroup G]
    (p : ℝ) (hp : 0 ≤ p) (f : G → ℝ) (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (fp : ∀ i, p * f i ≤ 1) (r : G → ℝ) (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (Q : G → G → G → ℝ)
    (hQ : ∀ a b c, Q a b c = 𝔼 z, f (z+a) * f (z+b) * f (z+c))
    (T : G → G → ℝ) (hT : ∀ a b, T a b = Q 0 a b) :
    p * (𝔼 a, r a^3)^2 ≤ Real.sqrt (𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2))) := by
  have Q0 (a b c) : 0 ≤ Q a b c := by
    rw [hQ]
    exact expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (fn _) (fn _)) (fn _)
  have T0 (a b) : 0 ≤ T a b := by rw [hT]; exact Q0 _ _ _
  have QT (a b) : T a b = 𝔼 z, f z * f (z+a) * f (z+b) := by
    simp only [hT, hQ, add_zero]
  have sym (a b c) : Q a b c = Q a c b := by
    rw [hQ, hQ]
    exact expect_congr rfl fun _ _ => by ring
  have rn (a : G) : 0 ≤ r a := by
    rw [hr]
    exact expect_nonneg fun _ _ => mul_nonneg (fn _) (fn _)
  let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
  let u := fun b => Real.sqrt (r b^3)
  let v := fun a b => u b * Real.sqrt (T a b)
  let L := 𝔼 b, 𝔼 c, u b * u c * (𝔼 a, r a * B a b c)
  have row (a : G) : (𝔼 b, 𝔼 c, u b * u c * (r a * B a b c)) =
      r a * (𝔼 z, f (z+a) * (𝔼 b, f (z+b) * v a b)^2) := by
    rw [← gram_square (fun z => f (z+a)) (fun z b => f (z+b)) (v a)]
    rw [mul_expect]
    refine expect_congr rfl fun b _ => ?_
    rw [mul_expect]
    refine expect_congr rfl fun c _ => ?_
    unfold B v
    rw [hQ]
    ring
  have lo : p * (𝔼 a, r a^3)^3 ≤ L := by
    refine (mul_le_mul_of_nonneg_left (normalized_link f r T fn fm hr QT u (fun _ => rfl)) hp).trans ?_
    unfold L
    simp_rw [mul_expect]
    conv_rhs =>
      enter [2, b]
      rw [expect_comm]
    conv_rhs => rw [expect_comm]
    refine expect_le_expect fun a _ => ?_
    rw [row]
    exact hroot p hp f fn fp r hr T QT a (v a) (fun b =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have dn : 0 ≤ 𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2)) :=
    expect_nonneg fun _ _ => prod_nonneg fun _ _ => Q0 _ _ _
  refine root_scalar _ L p _ (expect_nonneg fun _ _ => pow_nonneg (rn _) _) dn lo ?_
  have hi := outer_test f (fun z a => f (z+a)) fn fm r hr T QT B u
  have us (a : G) : u a ^ 2 = r a ^ 3 := Real.sq_sqrt (pow_nonneg (rn _) _)
  simp_rw [us] at hi
  rw [root_count f Q hQ T hT]
  exact hi.trans (mul_le_mul_of_nonneg_left (symmetric_product Q T Q0 T0 sym B
    (by intros; rfl)) (sq_nonneg _))


/-- The arithmetic bounds on the square root of the normalized tuple count. The moment W
uses g^27 = r^(9/5) and the normalized energy is the mean of r^2. -/
lemma root_estimates [AddCommGroup G]
    (p : ℝ) (hp : 0 ≤ p) (f : G → ℝ) (fn : ∀ i, 0 ≤ f i) (fm : (𝔼 i, f i) = 1)
    (fp : ∀ i, p * f i ≤ 1) (r : G → ℝ) (hr : ∀ a, r a = 𝔼 z, f z * f (z+a))
    (T : G → G → ℝ) (ht : ∀ a b, T a b = 𝔼 z, f z * f (z+a) * f (z+b))
    (g : G → ℝ) (hg : ∀ a, g a ^ 15 = r a) (gn : ∀ a, 0 ≤ g a) (ge : ∀ a, g (-a) = g a)
    (Q : G → G → G → ℝ)
    (hQ : ∀ a b c, Q a b c = 𝔼 z, f (z+a) * f (z+b) * f (z+c))
    (hT : ∀ a b, T a b = Q 0 a b) :
    let K := Real.sqrt (𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2)))
    let M := 𝔼 a, r a^3
    let W := 𝔼 a, g a^27
    let e := 𝔼 a, r a^2
    0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ W ∧ p*M^2 ≤ K ∧ W^5 ≤ K*M ∧ p*e^6 ≤ K^2 ∧ p*W^10 ≤ K^3 := by
  let M := 𝔼 a, r a^3
  let W := 𝔼 a, g a^27
  let e := 𝔼 a, r a^2
  have rn (a : G) : 0 ≤ r a := by rw [← hg]; exact pow_nonneg (gn a) _
  have mn : 0 ≤ M := expect_nonneg fun a _ => pow_nonneg (rn a) _
  have wn : 0 ≤ W := expect_nonneg fun a _ => pow_nonneg (gn a) _
  let D := 𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2))
  let K := Real.sqrt D
  have kn : 0 ≤ K := Real.sqrt_nonneg _
  have one : p*M^2 ≤ K := weighted_fold p hp f fn fm fp r hr Q hQ T hT
  have two : W^5 ≤ K*M := by
    refine (moment_product f r g T fn fm hr ht hg gn ge).trans
      (mul_le_mul_of_nonneg_right ?_ mn)
    exact Real.le_sqrt_of_sq_le (folded_bound f fn fm r hr Q hQ T hT)
  exact ⟨kn, mn, wn, one, two, combine_bounds e W M p K hp wn mn kn
    (energy_moments g r hg gn) two one⟩

lemma density_normalize [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (p : ℝ) (hp : 0 < p) (he : p = A.card / (Fintype.card G : ℝ)) :
    (𝔼 a : G, if a ∈ A then 1 / p else 0) = 1 := by
  rw [expect_eq_sum_div_card, card_univ, ← sum_filter]
  have h : (0:ℝ) < Fintype.card G := by positivity
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have e := (eq_div_iff h.ne').mp he
  rw [← e]
  field_simp


/-- The outstanding square inequality for normalized energy at most two.
The moment W is the mean of the pair correlation to the power 9/5. -/
def H1 : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
    let N := (Fintype.card G : ℝ)
    let p := A.card / N
    let f := fun a => if a ∈ A then 1 / p else 0
    let Q := fun a b c => 𝔼 z, f (z+a) * f (z+b) * f (z+c)
    let T := fun a b => Q 0 a b
    let r := fun a => 𝔼 z, f z * f (z+a)
    let s := ((A ×ˢ A).image (fun t => t.1 - t.2)).card / N
    let M := 𝔼 a, r a^3
    let e := 𝔼 a, r a^2
    let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
    let R := fun b c a d => Q a b c * Q d b c * T a d *
      (Real.sqrt (T a b) * Real.sqrt (T d c) - Real.sqrt (T a c) * Real.sqrt (T d b))^2
    ∀ g : G → ℝ, (∀ a, 0 ≤ g a) → (∀ a, g a^15 = r a) →
    let W := 𝔼 a, g a^27
    0 < p → p * e^6 < 1 → p * M^2 < 1 → p * W^10 < 1 → W^5 < M →
    p < s^8 → e ≤ 2 →
    1 ≤ (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, R b c a d) / 2 +
      (𝔼 b, 𝔼 c, 𝔼 z, f z * (𝔼 a, f (z+a) * B a b c)^2)

/-- The complementary structured case. Here the remaining inequalities
also force the density below 1/64. -/
def H2 : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
    let N := (Fintype.card G : ℝ)
    let p := A.card / N
    let f := fun a => if a ∈ A then 1 / p else 0
    let Q := fun a b c => 𝔼 z, f (z+a) * f (z+b) * f (z+c)
    let T := fun a b => Q 0 a b
    let r := fun a => 𝔼 z, f z * f (z+a)
    let s := ((A ×ˢ A).image (fun t => t.1 - t.2)).card / N
    let M := 𝔼 a, r a^3
    let e := 𝔼 a, r a^2
    let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
    let R := fun b c a d => Q a b c * Q d b c * T a d *
      (Real.sqrt (T a b) * Real.sqrt (T d c) - Real.sqrt (T a c) * Real.sqrt (T d b))^2
    ∀ g : G → ℝ, (∀ a, 0 ≤ g a) → (∀ a, g a^15 = r a) →
    let W := 𝔼 a, g a^27
    0 < p → p * e^6 < 1 → p * M^2 < 1 → p * W^10 < 1 → W^5 < M →
    p < s^8 → 2 < e →
    1 ≤ (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, R b c a d) / 2 +
      (𝔼 b, 𝔼 c, 𝔼 z, f z * (𝔼 a, f (z+a) * B a b c)^2)


lemma restricted_count (h₁ : H1) (h₂ : H2)
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G) :
    ((univ.filter (fun t : (Fin 5 → G) × (Fin 5 → G) =>
      ∀ i, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card : ℝ) ≥
      ((A.card : ℝ) / Fintype.card G)^15 * (Fintype.card G : ℝ)^10 := by
  let N := (Fintype.card G : ℝ)
  let p := A.card / N
  let f := fun a => if a ∈ A then 1 / p else 0
  let Q := fun a b c => 𝔼 z, f (z+a) * f (z+b) * f (z+c)
  let T := fun a b => Q 0 a b
  let r := fun a => 𝔼 z, f z * f (z+a)
  let s := ((A ×ˢ A).image (fun t => t.1 - t.2)).card / N
  let M := 𝔼 a, r a^3
  let e := 𝔼 a, r a^2
  let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
  let R := fun b c a d => Q a b c * Q d b c * T a d *
      (Real.sqrt (T a b) * Real.sqrt (T d c) - Real.sqrt (T a c) * Real.sqrt (T d b))^2
  by_cases ha : A.card = 0
  · rw [ha, Nat.cast_zero, zero_div, zero_pow (by decide : 15 ≠ 0), zero_mul]
    exact Nat.cast_nonneg _
  have hp : 0 < p := by
    have h : 0 < A.card := Nat.pos_of_ne_zero ha
    unfold p N
    positivity
  have hf (a : G) : f a = if a ∈ A then 1 / p else 0 := rfl
  have fn (a : G) : 0 ≤ f a := by
    rw [hf]
    split <;> positivity
  have fp (a : G) : p * f a ≤ 1 := by
    rw [hf]
    split
    · exact le_of_eq (by field_simp)
    · simp
  have fm : (𝔼 i, f i) = 1 := density_normalize A p hp rfl
  have hr (a : G) : r a = 𝔼 z, f z * f (z+a) := rfl
  have rn (a : G) : 0 ≤ r a := expect_nonneg fun _ _ => mul_nonneg (fn _) (fn _)
  have hQ (a b c : G) : Q a b c = 𝔼 z, f (z+a) * f (z+b) * f (z+c) := rfl
  have hT (a b : G) : T a b = Q 0 a b := rfl
  have ht (a b : G) : T a b = 𝔼 z, f z * f (z+a) * f (z+b) := by
    simp only [hT, hQ, add_zero]
  let D := 𝔼 y : Fin 5 → G, ∏ i : Fin 5, Q (y i) (y (i+1)) (y (i+2))
  rw [count_triples A p hp f hf Q hQ]
  change p^15 * N^10 ≤ p^15 * N^10 * D
  refine le_mul_of_one_le_right (by unfold N; positivity) ?_
  by_contra! h
  have kn : Real.sqrt D < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by
      have qn (a b c : G) : 0 ≤ Q a b c :=
        expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (fn _) (fn _)) (fn _)
      exact show 0 ≤ D from expect_nonneg fun _ _ => prod_nonneg fun _ _ => qn _ _ _) h
  obtain ⟨g, gn, hg, ge⟩ := root15 f r rn hr
  let W := 𝔼 a, g a^27
  have hs : 1 ≤ s^4 * W^5 := support_lags A p f r g hf fm hr hg gn
  obtain ⟨hk, hm, hw, hrm, hwk, he, hw1⟩ := root_estimates p hp.le f fn fm fp r hr T ht
    g hg gn ge Q hQ hT
  obtain ⟨he',hm',hw',hwm,hps⟩ := narrow_case p (Real.sqrt D) e M W s hp hm hw kn
    he hrm hk hw1 hwk hs
  have t0 (a b : G) : 0 ≤ T a b := by
    rw [ht]
    exact expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (fn _) (fn _)) (fn _)
  have sym (a b c : G) : Q a b c = Q a c b := by
    rw [hQ, hQ]
    exact expect_congr rfl fun _ _ => by ring
  apply (not_le_of_gt h)
  unfold D
  rw [root_count f Q hQ T hT, matching_residual f (fun z a => f (z+a)) Q T t0 ht sym
    B (fun _ _ _ => rfl) R (fun _ _ _ _ => rfl)]
  rcases le_or_gt e 2 with he2 | he2
  · exact h₁ A g gn hg hp he' hm' hw' hwm hps he2
  · exact h₂ A g gn hg hp he' hm' hw' hwm hps he2


-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/Green12.green_12.R1.lean#L193-L213 (via LTS Wiki)
lemma tuple_filter_card_equiv {G : Type*} {K : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]
    (e : G ≃+ K) (A : Finset G) :
    ((Finset.univ : Finset ((Fin 5 → G) × (Fin 5 → G))).filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ A)).card =
    ((Finset.univ : Finset ((Fin 5 → K) × (Fin 5 → K))).filter (fun t =>
      ∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)),
        t.1 i + t.2 j ∈ A.map e.toEquiv.toEmbedding)).card := by
  let z : ((Fin 5 → G) × (Fin 5 → G)) ≃ ((Fin 5 → K) × (Fin 5 → K)) :=
    { toFun := fun t => (fun i => e (t.1 i), fun j => e (t.2 j))
      invFun := fun t => (fun i => e.symm (t.1 i), fun j => e.symm (t.2 j))
      left_inv := fun t => by simp
      right_inv := fun t => by simp }
  rw [← Finset.card_map z.toEmbedding]
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)),
    e.symm (t.1 i) + e.symm (t.2 j) ∈ A) ↔
    (∀ i : Fin 5, ∀ j ∈ ({i,i+1,i+2} : Finset (Fin 5)), e.symm (t.1 i + t.2 j) ∈ A)
  simp only [map_add]

theorem main : H1 → H2 → type_of% @Green12.green_12 := by
  intro h₁ h₂ G _ _ _ A
  classical
  let e : G ≃+ Shrink.{0} G := Shrink.addEquiv.symm
  have h := restricted_count h₁ h₂ (A.map e.toEquiv.toEmbedding)
  rw [← tuple_filter_card_equiv e A, Finset.card_map, Fintype.card_shrink] at h
  exact h

end OMA.R_Green12_green_12_R3
