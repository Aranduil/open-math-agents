import OMAReductions.R_mo_468790_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Dual obstructions for the one-sided smooth number approximation

The two upper approximations are tested together. For opposite signs we
also test a short congruence, in both orders of the bases. The proof works
in logarithmic coordinates, with a separate finite packing argument for
the existence of the simultaneous approximant.
-/

namespace OMA.R_mo_468790_R1_H2_R2

noncomputable section

def H1 : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p r : ℕ,
    2^q < 3^p → 5^q < 3^r →
    L * 2^q < q * (3^p - 2^q) ∨ L * 5^q < q * (3^r - 5^q)

def H2 : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p r t m : ℕ,
    1 ≤ t → t ≤ q → 1 ≤ m → m ≤ L →
    3^p < 2^q → 5^q < 3^r →
    (2^q)^t * (5^q)^L ≤ (3^p)^t * (3^r)^L →
    ((q ∣ t*p + m*r ∧ (2^q)^t * (5^q)^m < (3^p)^t * (3^r)^m) ∨
      t*p % q = m*r % q) →
    L * 5^q < q * (3^r - 5^q)

def H3 : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ p r t m : ℕ,
    1 ≤ t → t ≤ q → 1 ≤ m → m ≤ L →
    3^p < 5^q → 2^q < 3^r →
    (5^q)^t * (2^q)^L ≤ (3^p)^t * (3^r)^L →
    ((q ∣ t*p + m*r ∧ (5^q)^t * (2^q)^m < (3^p)^t * (3^r)^m) ∨
      t*p % q = m*r % q) →
    L * 2^q < q * (3^r - 2^q)

open Finset Matrix

private def lg (x : ℕ) : ℝ := Real.log x / Real.log 3

private lemma logBounds : 1 < Real.log 3 ∧ Real.log 3 < 2 := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma logPos : 0 < Real.log 3 := by linarith [logBounds.1]

private lemma lg_mul (x : ℕ) : lg x * Real.log 3 = Real.log x :=
  div_mul_cancel₀ _ logPos.ne'

private lemma lgBounds (x : ℕ) (hx : x = 2 ∨ x = 5) : 1 / 2 < lg x ∧ lg x < 2 := by
  unfold lg
  rw [lt_div_iff₀ logPos, div_lt_iff₀ logPos]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ x by rcases hx with rfl | rfl <;> norm_num)
  have hu := Real.log_lt_log (by rcases hx with rfl | rfl <;> norm_num : (0 : ℝ) < x)
    (show (x : ℝ) < 3 * 3 by rcases hx with rfl | rfl <;> norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at hu
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

private lemma logPowers (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (a c : ℕ) :
    Real.log (↑(x^a * y^c : ℕ) : ℝ) = (a * lg x + c * lg y) * Real.log 3 := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    add_mul, mul_assoc, mul_assoc, lg_mul, lg_mul]

private lemma factor (a b c : ℕ) :
    (2^a * 5^b * 3^c : ℕ).factorization 2 = a ∧
    (2^a * 5^b * 3^c : ℕ).factorization 5 = b := by
  simp [Nat.factorization_mul (by positivity : (2^a * 5^b : ℕ) ≠ 0)
    (by positivity : (3^c : ℕ) ≠ 0), Nat.factorization_mul (by positivity : (2^a : ℕ) ≠ 0)
    (by positivity : (5^b : ℕ) ≠ 0), Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization, Nat.prime_five.factorization]

private lemma indep (x y z : ℤ) (h : (x : ℝ) * lg 2 + y * lg 5 = z) :
    x = 0 ∧ y = 0 := by
  have split (n : ℤ) : (n : ℝ) = n.toNat - ((-n).toNat : ℝ) := by
    exact_mod_cast (show n = (n.toNat : ℤ) - (-n).toNat by omega)
  rw [split x, split y, split z] at h
  have eq : 2^x.toNat * 5^y.toNat * 3^(-z).toNat =
      2^(-x).toNat * 5^(-y).toNat * 3^z.toNat := by
    apply Nat.cast_injective (R := ℝ)
    have form (a b c : ℕ) :
        Real.log (↑(2^a * 5^b * 3^c : ℕ) : ℝ) =
        (a * lg 2 + b * lg 5 + c) * Real.log 3 := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        logPowers _ _ (by decide) (by decide), Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    apply Real.log_injOn_pos
    · rw [Set.mem_Ioi]
      positivity
    · rw [Set.mem_Ioi]
      positivity
    rw [form, form]
    congr 1
    linarith
  have hf := factor x.toNat y.toNat (-z).toNat
  rw [eq] at hf
  have hg := factor (-x).toNat (-y).toNat z.toNat
  omega

private def Sep (A B C N : ℝ) : Prop :=
  ∀ x y z : ℤ, |(x : ℝ)| ≤ C → |(y : ℝ)| ≤ C →
    N * |(x : ℝ)*A + y*B - z| ≤ C → x = 0 ∧ y = 0

private lemma Sep.swap {A B C N : ℝ} (h : Sep A B C N) : Sep B A C N := by
  intro x y z hx hy he
  exact (h y x z hy hx (by rwa [add_comm])).symm

private lemma separated (C : ℝ) : ∃ R : ℝ, ∀ N : ℝ, R < N → 0 < N →
    Sep (lg 2) (lg 5) C N := by
  obtain ⟨b, hb⟩ := exists_nat_gt C
  let S := Icc (-(b : ℤ)) b
  let f (p : ℤ × ℤ) := (p.1 : ℝ)*lg 2 + p.2*lg 5
  obtain ⟨p, _, hp⟩ := exists_max_image (S ×ˢ S)
    (fun p => C / |f p - round (f p)|) ⟨(0,0), by simp [S]⟩
  refine ⟨C / |f p - round (f p)|, ?_⟩
  intro N hN hn x y z hx hy he
  have mem (t : ℤ) (ht : |(t : ℝ)| ≤ C) : t ∈ S := by
    rw [mem_Icc]
    exact_mod_cast abs_le.mp (ht.trans hb.le)
  have hl := (hp (x,y) (mem_product.mpr ⟨mem x hx, mem y hy⟩)).trans_lt hN
  by_cases eq : f (x,y) = round (f (x,y))
  · exact indep x y _ eq
  have hh := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr eq))).mp hl
  exact False.elim ((hh.trans_le (mul_le_mul_of_nonneg_left (round_le _ z) hn.le)).not_ge he)


/- Packing in the unit cube. The first bin coordinate separates points
along the shortest difference. The second measures area transverse to it. -/

private abbrev V := Fin 3 → ℝ

private lemma coord (v : V) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa using norm_le_pi_norm v i

private lemma peak (v : V) : ∃ i, |v i| = ‖v‖ := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => |v i|) univ_nonempty
  refine ⟨i, (coord v i).antisymm ?_⟩
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by
    simpa using hi j (mem_univ _)

private lemma parallel {u v : V} {i : Fin 3} (hu : u ≠ 0)
    (hi : |u i| = ‖u‖) (hc : u ⨯₃ v = 0) : |v i| = ‖v‖ := by
  let e : V := Pi.single i 1
  have he (w : V) : e ⬝ᵥ w = w i := by simp [e, dotProduct, Pi.single_apply]
  have h := cross_cross_eq_smul_sub_smul' e u v
  rw [hc, map_zero, he, dotProduct_comm u e, he, eq_comm, sub_eq_zero] at h
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hi, mul_comm] at hn
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) hn

private lemma area (u v : V) : ‖u ⨯₃ v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have b (i j : Fin 3) : |u i * v j| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (coord u i) (coord v j) (abs_nonneg _) (norm_nonneg _)
  have c (i j : Fin 3) : |u i*v j - u j*v i| ≤ 2 * ‖u‖ * ‖v‖ := by
    linarith [abs_sub (u i*v j) (u j*v i), b i j, b j i]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact c 1 2
  · exact c 2 0
  · exact c 0 1

private lemma floorClose {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x-y| < 1 := by
  have he : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  exact abs_lt.mpr (by constructor <;>
    linarith [Nat.floor_le hx, Nat.floor_le hy, Nat.lt_floor_add_one x, Nat.lt_floor_add_one y])

private lemma rectangle {ι : Type} (S : Finset ι) (f g : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ a)
    (hg : ∀ x ∈ S, 0 ≤ g x ∧ g x ≤ b) (hc : (a+1)*(b+1) < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ |f x - f y| < 1 ∧ |g x - g y| < 1 := by
  let t := range (⌊a⌋₊+1) ×ˢ range (⌊b⌋₊+1)
  have ht : t.card < S.card := by
    simp only [t, card_product, card_range]
    have h := (mul_le_mul (add_le_add_left (Nat.floor_le ha) 1)
      (add_le_add_left (Nat.floor_le hb) 1) (by positivity) (by positivity)).trans_lt hc
    exact_mod_cast h
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to ht
    (f := fun x => (⌊f x⌋₊,⌊g x⌋₊)) (by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hf x hx).2)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hg x hx).2))⟩)
  exact ⟨x,hx,y,hy,hne,floorClose (hf x hx).1 (hf y hy).1 (congrArg Prod.fst he),
    floorClose (hg x hx).1 (hg y hy).1 (congrArg Prod.snd he)⟩

private def Diff (S : Finset V) (u : V) := ∃ x ∈ S, ∃ y ∈ S, u = x - y

/-- A planar cloud has a nonzero cross product of size at most 64 divided
by its cardinality, provided no pair is already too close. -/
private lemma pack (S : Finset V) (large : 64 < (S.card : ℝ))
    (unit : ∀ u, Diff S u → ‖u‖ ≤ 1)
    (sep : ∀ u, Diff S u → u ≠ 0 → 64 < ‖u‖ * S.card)
    (flat : ∀ u v w, Diff S u → Diff S v → Diff S w → w ⬝ᵥ u ⨯₃ v = 0) :
    ∃ u v, Diff S u ∧ Diff S v ∧ u ⨯₃ v ≠ 0 ∧ ‖u ⨯₃ v‖ * S.card ≤ 64 := by
  classical
  obtain ⟨o,ho,z,hz,hne⟩ := one_lt_card.mp (show 1 < S.card by
    exact_mod_cast (show (1 : ℝ) < S.card by linarith))
  let D := ((S ×ˢ S).image fun p => p.1 - p.2).erase 0
  have mem (u : V) : u ∈ D ↔ u ≠ 0 ∧ Diff S u := by
    simp [D, Diff, eq_comm]
    grind
  obtain ⟨u,hu,hm⟩ := exists_min_image D norm
    ⟨o-z, (mem _).mpr ⟨sub_ne_zero.mpr hne, o,ho,z,hz,rfl⟩⟩
  obtain ⟨un, ud⟩ := (mem _).mp hu
  have up := norm_pos_iff.mpr un
  have ub := unit _ ud
  have us := sep _ ud un
  obtain ⟨i,hi⟩ := peak u
  obtain ⟨j,hj⟩ : ∃ j, ∀ w, Diff S w → |(u ⨯₃ w) j| = ‖u ⨯₃ w‖ := by
    by_cases h : ∃ v, Diff S v ∧ u ⨯₃ v ≠ 0
    · obtain ⟨v,hv,hn⟩ := h
      obtain ⟨j,hj⟩ := peak (u ⨯₃ v)
      refine ⟨j, fun w hw => parallel hn hj ?_⟩
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm _ w, flat u v w ud hv hw,
        dot_self_cross, zero_smul, zero_smul, sub_zero]
    push Not at h
    exact ⟨0, fun w hw => by simp [h w hw]⟩
  let s := (S.card : ℝ)
  let f (x : V) := ((x-o) i + 1) / ‖u‖
  let g (x : V) := ((u ⨯₃ (x-o)) j + 2*‖u‖) * s / 64
  have sp : 0 < s := by unfold s; linarith
  have hf (x) (hx : x ∈ S) : 0 ≤ f x ∧ f x ≤ 2 / ‖u‖ := by
    have h := abs_le.mp ((coord (x-o) i).trans (unit _ ⟨x,hx,o,ho,rfl⟩))
    exact ⟨div_nonneg (by linarith) up.le, div_le_div_of_nonneg_right (by linarith) up.le⟩
  have hg (x) (hx : x ∈ S) : 0 ≤ g x ∧ g x ≤ 4*‖u‖*s/64 := by
    have h := abs_le.mp ((coord (u ⨯₃ (x-o)) j).trans ((area _ _).trans
      (mul_le_of_le_one_right (by positivity) (unit _ ⟨x,hx,o,ho,rfl⟩))))
    unfold g
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) sp.le) (by norm_num)
    · gcongr
      linarith
  have hc : (2/‖u‖+1)*(4*‖u‖*s/64+1) < s := by
    calc
      _ ≤ (3/‖u‖)*(5*‖u‖*s/64) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · field_simp
          linarith
        · change 64 < ‖u‖ * s at us
          linarith
      _ < s := by field_simp; linarith
  obtain ⟨x,hx,y,hy,ne,hf',hg'⟩ := rectangle S f g _ _ (by positivity) (by positivity) hf hg hc
  have hd : Diff S (x-y) := ⟨x,hx,y,hy,rfl⟩
  refine ⟨u,x-y,ud,hd,?_,?_⟩
  · intro he
    have eq : f x - f y = (x-y) i / ‖u‖ := by simp only [f, Pi.sub_apply]; ring
    rw [eq, abs_div, abs_of_pos up, div_lt_one up, parallel un hi he] at hf'
    exact hf'.not_ge (hm _ ((mem _).mpr ⟨sub_ne_zero.mpr ne, hd⟩))
  · have eq : g x - g y = (u ⨯₃ (x-y)) j * s / 64 := by
      simp only [g, map_sub, Pi.sub_apply]
      ring
    rw [eq, abs_div, abs_mul, abs_of_pos sp, hj _ hd, abs_of_pos (by norm_num : (0:ℝ)<64)] at hg'
    change _ * s ≤ _
    linarith


private def Box (A B M N : ℝ) : Prop :=
  ∃ a c d : ℤ, 0 ≤ a ∧ 0 ≤ c ∧ (a : ℝ) ≤ 4*N ∧ (c : ℝ) ≤ 4*N ∧
    0 < M*N*(a*A+c*B-d) ∧ M*N*(a*A+c*B-d) ≤ 4

private lemma Box.swap {A B M N : ℝ} (h : Box B A M N) : Box A B M N := by
  obtain ⟨a,c,d,ha,hc,ha',hc',he,hf⟩ := h
  exact ⟨c,a,d,hc,ha,hc',ha',by rwa [add_comm],by rwa [add_comm]⟩

private def pt (A B M N : ℝ) (x y z : ℤ) : V :=
  ![x/N, y/N, M*N*(x*A+y*B-z)]

private def Lat (A B M N : ℝ) (v : V) := ∃ x y z, v = pt A B M N x y z

private lemma Lat.sub {A B M N : ℝ} {u v : V} (hu : Lat A B M N u) (hv : Lat A B M N v) :
    Lat A B M N (u-v) := by
  obtain ⟨x,y,z,rfl⟩ := hu
  obtain ⟨a,b,c,rfl⟩ := hv
  refine ⟨x-a,y-b,z-c,?_⟩
  ext i
  fin_cases i <;> simp [pt] <;> ring

private lemma Lat.mul {A B M N : ℝ} {u : V} (hu : Lat A B M N u) (k : ℤ) :
    Lat A B M N ((k : ℝ) • u) := by
  obtain ⟨x,y,z,rfl⟩ := hu
  refine ⟨k*x,k*y,k*z,?_⟩
  ext i
  fin_cases i <;> simp [pt] <;> ring

private lemma Lat.add {A B M N : ℝ} {u v : V} (hu : Lat A B M N u) (hv : Lat A B M N v) :
    Lat A B M N (u+v) := by
  simpa using hu.sub (hv.mul (-1))

private lemma cramer (u v w t : V) (h : w ⬝ᵥ u ⨯₃ v ≠ 0) :
    ∃ a b c : ℝ, t = a • u + b • v + c • w := by
  let d := w ⬝ᵥ u ⨯₃ v
  refine ⟨(t ⬝ᵥ v ⨯₃ w)/d, (t ⬝ᵥ w ⨯₃ u)/d, (t ⬝ᵥ u ⨯₃ v)/d, ?_⟩
  have he := cross_cross_eq_smul_sub_smul' (u ⨯₃ v) t w
  have hid : (t ⨯₃ w) ⨯₃ (u ⨯₃ v) = (u ⨯₃ v ⬝ᵥ t) • w - d • t := by
    rw [← cross_anticomm, he, neg_sub]
    rw [dotProduct_comm t _, dotProduct_comm _ w]
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm _ t, dotProduct_comm _ v,
    triple_product_permutation v t w, triple_product_permutation u t w,
    ← cross_anticomm v w, dotProduct_neg, neg_smul] at hid
  have hd : d ≠ 0 := h
  apply smul_right_injective V hd
  dsimp only
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]
  ext i
  have hh := congrFun hid i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hh ⊢
  linarith

/-- In full dimension, round the coefficients of the centre of the
positive cube. Each coordinate incurs error at most three halves. -/
private lemma full {A B M N : ℝ} (hn : 0 < N) {u v w : V}
    (hu : Lat A B M N u) (hv : Lat A B M N v) (hw : Lat A B M N w)
    (bu : ‖u‖ ≤ 1) (bv : ‖v‖ ≤ 1) (bw : ‖w‖ ≤ 1) (h : w ⬝ᵥ u ⨯₃ v ≠ 0) :
    Box A B M N := by
  obtain ⟨a,b,c,he⟩ := cramer u v w (fun _ => 2) h
  let s := (round a : ℝ) • u + (round b : ℝ) • v + (round c : ℝ) • w
  have hs : Lat A B M N s := ((hu.mul _).add (hv.mul _)).add (hw.mul _)
  have est (x : ℝ) (p : V) (hp : ‖p‖ ≤ 1) : ‖(x - round x) • p‖ ≤ 1/2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans (abs_sub_round _)
  have bound : ‖(fun _ => (2 : ℝ)) - s‖ ≤ 3/2 := by
    rw [he, show a • u + b • v + c • w - s =
        (a-round a) • u + (b-round b) • v + (c-round c) • w by
          unfold s; simp only [sub_smul]; abel]
    exact (norm_add_le _ _).trans (by
      linarith [norm_add_le ((a-round a) • u) ((b-round b) • v),
        est a u bu, est b v bv, est c w bw])
  have bounds (i : Fin 3) : 0 < s i ∧ s i ≤ 4 := by
    have h' : |2 - s i| ≤ 3/2 := (coord _ i).trans bound
    constructor <;> linarith [abs_le.mp h']
  obtain ⟨x,y,z,eq⟩ := hs
  rw [eq] at bounds
  have aux (n : ℤ) (h' : 0 < (n : ℝ)/N ∧ (n : ℝ)/N ≤ 4) :
      0 ≤ n ∧ (n : ℝ) ≤ 4*N :=
    ⟨by exact_mod_cast (show (0 : ℝ) ≤ n by linarith [(lt_div_iff₀ hn).mp h'.1]), (div_le_iff₀ hn).mp h'.2⟩
  exact ⟨x,y,z,(aux x (bounds 0)).1,(aux y (bounds 1)).1,
    (aux x (bounds 0)).2,(aux y (bounds 1)).2,bounds 2⟩


private lemma cloud (A B : ℝ) (m n : ℕ) (hm : 0 < (m : ℝ)) (hn : 0 < (n : ℝ)) :
    ∃ S : Finset V, (n : ℝ) < m * (S.card : ℝ) ∧
      ∀ u, Diff S u → Lat A B m n u ∧ ‖u‖ ≤ 1 := by
  classical
  let G := range (n+1) ×ˢ range (n+1)
  let l (p : ℕ × ℕ) := (p.1 : ℝ)*A + p.2*B
  let v (p : ℕ × ℕ) := pt A B m n p.1 p.2 ⌊l p⌋
  have v0 (p) : v p 0 = (p.1 : ℝ)/n := by simp [v, pt]
  have v1 (p) : v p 1 = (p.2 : ℝ)/n := by simp [v, pt]
  have v2 (p) : v p 2 = (m : ℝ)*n*Int.fract (l p) := by simp [v, pt, l]
  have inj : Function.Injective v := by
    intro p q h
    apply Prod.ext
    · have e := congrFun h 0
      rwa [v0,v0,div_left_inj' hn.ne',Nat.cast_inj] at e
    · have e := congrFun h 1
      rwa [v1,v1,div_left_inj' hn.ne',Nat.cast_inj] at e
  have maps (p) (_ : p ∈ G) : ⌊v p 2⌋₊ ∈ range (m*n) := by
    rw [mem_range, v2, Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _)),
      Nat.cast_mul]
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
  have count : (range (m*n)).card • ((n : ℝ)/m) < (G.card : ℝ) := by
    simp only [G, card_range, card_product, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    nlinarith
  obtain ⟨k,_,hk⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to maps count
  let F := G.filter (fun p => ⌊v p 2⌋₊ = k)
  refine ⟨F.image v, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, mul_comm]
    exact (div_lt_iff₀ hm).mp hk
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  have lat (p) : Lat A B m n (v p) := ⟨_,_,_,rfl⟩
  refine ⟨(lat p).sub (lat q), (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_⟩
  have b (p) (hp : p ∈ F) : v p 0 ≤ 1 ∧ v p 1 ≤ 1 ∧ 0 ≤ v p 2 ∧ ⌊v p 2⌋₊ = k := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    simp only [G,mem_product,mem_range,Nat.lt_succ_iff] at h
    rw [v0,v1,div_le_one hn,div_le_one hn]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2,
      by rw [v2]; exact mul_nonneg (by positivity) (Int.fract_nonneg _),e⟩
  obtain ⟨p0,p1,p2,ep⟩ := b p hp
  obtain ⟨q0,q1,q2,eq⟩ := b q hq
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  fin_cases i
  · exact abs_sub_le_iff.mpr ⟨sub_le_self _ (by simp [v,pt]; positivity) |>.trans p0,
      sub_le_self _ (by simp [v,pt]; positivity) |>.trans q0⟩
  · exact abs_sub_le_iff.mpr ⟨sub_le_self _ (by simp [v,pt]; positivity) |>.trans p1,
      sub_le_self _ (by simp [v,pt]; positivity) |>.trans q1⟩
  · exact (floorClose p2 q2 (ep.trans eq.symm)).le


/-- A difference shorter than the packing threshold would have bounded
integer coordinates and violate uniform separation. -/
private lemma away {A B M N C s : ℝ} (hm : 1 ≤ M) (hn : 1 < N)
    (hc : 64*M ≤ C) (hs : N < M*s) (he : Sep A B C N)
    (u : V) (hu : Lat A B M N u) (hb : ‖u‖ ≤ 1) (hne : u ≠ 0) :
    64 < ‖u‖ * s := by
  obtain ⟨x,y,z,rfl⟩ := hu
  let v := pt A B M N x y z
  have np : 0 < N := by linarith
  have mp : 0 < M := by linarith
  by_contra! h
  have small : ‖v‖*N ≤ C := by
    calc
      _ ≤ ‖v‖*(M*s) := mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
      _ = ‖v‖*s*M := by ring
      _ ≤ 64*M := mul_le_mul_of_nonneg_right h mp.le
      _ ≤ C := hc
  have aux (a : ℤ) (ha : |(a : ℝ)/N| ≤ ‖v‖) : |(a : ℝ)| ≤ C := by
    rw [abs_div, abs_of_pos np] at ha
    exact ((div_le_iff₀ np).mp ha).trans small
  have last : |M*N*(x*A+y*B-z)| ≤ 1 := (coord v 2).trans hb
  rw [abs_mul,abs_of_pos (mul_pos mp np),mul_assoc] at last
  have e := (le_mul_of_one_le_left (by positivity) hm).trans last
  obtain ⟨rfl,rfl⟩ := he x y z (aux x (coord v 0)) (aux y (coord v 1)) (e.trans (by linarith))
  simp only [Int.cast_zero, zero_mul, add_zero, zero_sub, abs_neg] at e
  have hz : |(z : ℝ)| < 1 := by nlinarith [abs_nonneg (z : ℝ)]
  have : |z| < 1 := by exact_mod_cast hz
  have : z = 0 := by have := abs_lt.mp this; omega
  subst z
  apply hne
  ext i
  fin_cases i <;> simp [pt]

private def Dual (A B M N : ℝ) : Prop :=
  ∃ q p r : ℤ, 0 < q ∧ (q : ℝ) ≤ 64*M*N ∧
    N*|(q : ℝ)*A-p| ≤ 64 ∧ N*|(q : ℝ)*B-r| ≤ 64

private lemma normal {A B M N : ℝ} (hn : 64 < N) (hm : 1 ≤ M) {u v : V}
    (hu : Lat A B M N u) (hv : Lat A B M N v) (hne : u ⨯₃ v ≠ 0)
    (hb : ‖u ⨯₃ v‖ * N ≤ 64*M) : Dual A B M N := by
  obtain ⟨x,y,z,rfl⟩ := hu
  obtain ⟨a,b,c,rfl⟩ := hv
  let q := x*b-a*y
  let p := b*z-y*c
  let r := x*c-a*z
  have np : 0 < N := by linarith
  have mp : 0 < M := by linarith
  have eq : pt A B M N x y z ⨯₃ pt A B M N a b c =
      ![M*(p-q*A), M*(r-q*B), (q : ℝ)/(N*N)] := by
    ext i
    fin_cases i <;> simp [cross_apply, pt, p, q, r] <;> field_simp <;> ring
  rw [eq] at hb hne
  have bnd (i : Fin 3) := (mul_le_mul_of_nonneg_right
    (coord ![M*(p-q*A), M*(r-q*B), (q : ℝ)/(N*N)] i) np.le).trans hb
  have est (X : ℝ) (k : ℤ) (h : |M*(k-q*X)| *N ≤ 64*M) :
      N*|q*X-k| ≤ 64 := by
    rw [abs_mul,abs_of_pos mp,abs_sub_comm] at h
    apply le_of_mul_le_mul_left _ mp
    linarith
  have ep := est A p (bnd 0)
  have er := est B r (bnd 1)
  have eqb : |(q : ℝ)/(N*N)| *N ≤ 64*M := bnd 2
  rw [abs_div,abs_of_pos (mul_pos np np)] at eqb
  have bq : |(q : ℝ)| ≤ 64*M*N := by field_simp at eqb; linarith
  rcases lt_trichotomy q 0 with h|h|h
  · refine ⟨-q,-p,-r,by omega,by simpa [abs_of_neg (show (q : ℝ) < 0 by exact_mod_cast h)] using bq,?_,?_⟩
    · rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]; exact ep
    · rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]; exact er
  · have zero (k : ℤ) (hk : N*|(k : ℝ)| ≤ 64) : k = 0 := by
      have : |k| < 1 := by exact_mod_cast (show |(k : ℝ)| < 1 by nlinarith)
      have := abs_lt.mp this
      omega
    simp only [h, Int.cast_zero, zero_mul, zero_sub, abs_neg] at ep er
    apply False.elim
    apply hne
    ext i
    fin_cases i <;> simp [h, zero p ep, zero r er]
  · exact ⟨q,p,r,h,(le_abs_self _).trans bq,ep,er⟩

private lemma transference {A B C : ℝ} (m n : ℕ) (hm : 1 ≤ (m : ℝ))
    (hn : 64*(m : ℝ) < n) (hc : 64*(m : ℝ) ≤ C) (he : Sep A B C n)
    (fail : ¬ Box A B m n) : Dual A B m n := by
  have np : 0 < (n : ℝ) := by linarith
  obtain ⟨S,hs,hS⟩ := cloud A B m n (by linarith) np
  have large : 64 < (S.card : ℝ) := by nlinarith
  obtain ⟨u,v,hu,hv,hne,h⟩ := pack S large (fun u d => (hS u d).2)
    (fun u d => away hm (by linarith) hc hs he u (hS u d).1 (hS u d).2)
    (fun u v w a b c => by
      by_contra hn'
      exact fail (full np (hS u a).1 (hS v b).1 (hS w c).1
        (hS u a).2 (hS v b).2 (hS w c).2 hn'))
  apply normal (by linarith) hm (hS u hu).1 (hS v hv).1 hne
  calc
    _ ≤ ‖u ⨯₃ v‖ * (m * (S.card : ℝ)) := mul_le_mul_of_nonneg_left hs.le (norm_nonneg _)
    _ = ‖u ⨯₃ v‖ * S.card * m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)


/- Short congruences. The rectangle has more than q points. Taking a
difference in the second coordinate's increasing direction controls its
sign, while allowing either sign in the long coordinate. -/

private lemma collision (p r q J : ℤ) (hq : 0 < q) (hj : 0 < J) :
    ∃ n m : ℤ, (n ≠ 0 ∨ m ≠ 0) ∧ |n| *J ≤ q ∧ 0 ≤ m ∧ m ≤ J ∧ q ∣ n*p+m*r := by
  let S := Icc 0 (q/J) ×ˢ Icc 0 J
  let f (a : ℤ × ℤ) := (a.1*p+a.2*r)%q
  have hdiv := Int.ediv_nonneg hq.le hj.le
  have le := Int.ediv_mul_le q hj.ne'
  have lt : q < (q/J+1)*J := by
    have := Int.emod_lt_of_pos q hj
    nlinarith [Int.emod_add_mul_ediv q J]
  have size : (Ico 0 q).card < S.card := by
    unfold S
    rw [Int.card_Ico, card_product, Int.card_Icc, Int.card_Icc]
    zify
    simp only [Int.toNat_of_nonneg (by omega : 0 ≤ q-0),
      Int.toNat_of_nonneg (by omega : 0 ≤ q/J+1-0),
      Int.toNat_of_nonneg (by omega : 0 ≤ J+1-0)]
    nlinarith
  obtain ⟨a,ha,b,hb,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (f := f) (fun x _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩)
  have step (a b : ℤ × ℤ) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
      (e : f a = f b) (h : b.2 ≤ a.2) :
      ∃ n m : ℤ, (n ≠ 0 ∨ m ≠ 0) ∧ |n| *J ≤ q ∧ 0 ≤ m ∧ m ≤ J ∧ q ∣ n*p+m*r := by
    simp only [S,mem_product,mem_Icc] at ha hb
    refine ⟨a.1-b.1,a.2-b.2,?_,?_,by omega,by omega,?_⟩
    · by_contra! hh
      exact ne (Prod.ext (by omega) (by omega))
    · exact (mul_le_mul_of_nonneg_right (show |a.1-b.1| ≤ q/J by rw [abs_le]; omega) hj.le).trans le
    · rw [show (a.1-b.1)*p+(a.2-b.2)*r = (a.1*p+a.2*r)-(b.1*p+b.2*r) by ring]
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  rcases le_total b.2 a.2 with h|h
  · exact step a b ha hb ne e h
  · exact step b a hb ha ne.symm e.symm h

private def Blocked (q p r J : ℤ) (u v : ℝ) : Prop :=
  ∀ a c : ℤ, 0 ≤ a → 0 ≤ c → a*J ≤ 2*q → c*J ≤ 2*q →
    q ∣ a*p+c*r → (a ≠ 0 ∨ c ≠ 0) → (a : ℝ)*u + c*v < 0

/-- For a negative first coordinate, add copies of the short relation
to (q,0) until the first coordinate enters the forbidden rectangle. -/
private lemma wrap {q p r J t m : ℤ} {u v : ℝ} (hq : 0 < q) (hj : 4 ≤ J)
    (hu : 0 < u) (ht : J*J < t) (htq : t*J ≤ q) (hm : 0 ≤ m) (hmj : m ≤ J)
    (hd : q ∣ -t*p+m*r) (stop : Blocked q p r J u v) :
    0 < m ∧ v < 0 ∧ t*u ≤ (J : ℝ)*J*(-v) := by
  have tp : 0 < t := by nlinarith
  have jp : 0 < J := by omega
  let k := (q - 2*q/J - 1)/t + 1
  let a := q - k*t
  let c := k*m
  have hq' : 2*q/J < q := (Int.ediv_lt_iff_lt_mul jp).mpr (by nlinarith)
  have kp : 0 < k := by
    unfold k
    have := Int.ediv_nonneg (by omega : 0 ≤ q-2*q/J-1) tp.le
    omega
  have rem (x d : ℤ) (h : 0 < d) : x < (x/d+1)*d := by
    nlinarith [Int.emod_lt_of_pos x h, Int.emod_add_mul_ediv x d]
  have ak : a ≤ 2*q/J ∧ 2*q/J-t < a := by
    unfold a k
    constructor <;> nlinarith [rem (q-2*q/J-1) t tp, Int.ediv_mul_le (q-2*q/J-1) tp.ne']
  have aj := (Int.le_ediv_iff_mul_le jp).mp ak.1
  have qa : q ≤ a*J := by
    have h := mul_le_mul_of_nonneg_right (show 2*q/J+1 ≤ a+t by omega) jp.le
    nlinarith [rem (2*q) J jp]
  have ap : 0 < a := by by_contra! h; nlinarith
  have cn : 0 ≤ c := mul_nonneg kp.le hm
  have ct : c*t ≤ q*J := by
    calc
      _ = k*t*m := by unfold c; ring
      _ ≤ q*J := mul_le_mul (by unfold a at ap; omega) hmj hm hq.le
  have cj : c*J ≤ 2*q := by
    apply le_of_mul_le_mul_right _ jp
    nlinarith [mul_le_mul_of_nonneg_left ht.le cn]
  have dvd : q ∣ a*p+c*r := by
    rw [show a*p+c*r = q*p + k*(-t*p+m*r) by unfold a c; ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  have bad := stop a c ap.le cn aj cj dvd (.inl ap.ne')
  have ar : 0 < (a : ℝ) := by exact_mod_cast ap
  have cr : 0 ≤ (c : ℝ) := by exact_mod_cast cn
  have vn : v < 0 := by by_contra! h; nlinarith
  have cm : 0 < m := by
    by_contra! h
    have cz : c = 0 := by unfold c; rw [show m = 0 by omega, mul_zero]
    rw [cz, Int.cast_zero] at bad
    nlinarith
  refine ⟨cm,vn,?_⟩
  have bound : (c : ℝ)*t ≤ a*J*(J : ℝ) := by
    exact_mod_cast ct.trans (mul_le_mul_of_nonneg_right qa jp.le)
  apply le_of_mul_le_mul_left _ ar
  linarith [mul_neg_of_pos_of_neg (show 0 < (t : ℝ) by exact_mod_cast tp) bad,
    mul_le_mul_of_nonneg_right bound (neg_nonneg.mpr vn.le)]


private def Free (A B : ℝ) := ∀ x y z : ℤ, (x : ℝ)*A+y*B = z → x = 0 ∧ y = 0

private lemma residual {A B : ℝ} {q p r a c d : ℤ} (eq : a*p+c*r = q*d) :
    (q : ℝ)*(a*A+c*B-d) = a*(q*A-p)+c*(q*B-r) := by
  have e : (a : ℝ)*p+c*r = q*(d : ℝ) := by exact_mod_cast eq
  linarith

private lemma weighted {u v N : ℝ} (hn : 0 < N) (hu : N*|u| ≤ 64) (hv : N*|v| ≤ 64)
    (a c : ℝ) : N*|a*u+c*v| ≤ 64*|a| + 64*|c| := by
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hn.le).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
    mul_le_mul_of_nonneg_left hv (abs_nonneg c)]

private lemma block {A B M N : ℝ} {q p r J : ℤ} (hm : 1 ≤ M) (hn : 0 < N)
    (hj : (J : ℝ) = 128*M) (hq : 0 < q) (qb : (q : ℝ) ≤ 64*M*N)
    (hu : N*|q*A-p| ≤ 64) (hv : N*|q*B-r| ≤ 64)
    (hf : Free A B) (fail : ¬ Box A B M N) :
    Blocked q p r J (q*A-p) (q*B-r) := by
  intro a c ha hc ha' hc' hd ne
  obtain ⟨d,hd⟩ := hd
  have eq := residual (A := A) (B := B) hd
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq
  have mp : 0 < M := by linarith
  have aux (x : ℤ) (hx : 0 ≤ x) (h : x*J ≤ 2*q) :
      (x : ℝ) ≤ 4*N ∧ M*(64*|(x : ℝ)|) ≤ q := by
    have h' : (x : ℝ)*J ≤ 2*q := by exact_mod_cast h
    rw [hj] at h'
    rw [abs_of_nonneg (show 0 ≤ (x : ℝ) by exact_mod_cast hx)]
    constructor
    · apply le_of_mul_le_mul_left _ mp
      linarith [mul_pos mp hn]
    · linarith
  obtain ⟨ba,ea⟩ := aux a ha ha'
  obtain ⟨bc,ec⟩ := aux c hc hc'
  rw [← eq]
  rcases lt_trichotomy ((a : ℝ)*A+c*B-d) 0 with h|h|h
  · exact mul_neg_of_pos_of_neg qp h
  · obtain ⟨rfl,rfl⟩ := hf a c d (sub_eq_zero.mp h)
    simp at ne
  apply False.elim
  apply fail
  refine ⟨a,c,d,ha,hc,ba,bc,mul_pos (mul_pos mp hn) h,?_⟩
  have e := weighted hn hu hv a c
  rw [← eq, abs_of_pos (mul_pos qp h)] at e
  apply le_of_mul_le_mul_left _ qp
  linarith [mul_le_mul_of_nonneg_left e mp.le]

private lemma long {A B C N : ℝ} {q p r J n m : ℤ}
    (hn : 0 < N) (hq : 0 < q) (hj : 4 ≤ J) (hc : 128*(J : ℝ)*J ≤ C)
    (hu : N*|q*A-p| ≤ 64) (hv : N*|q*B-r| ≤ 64)
    (he : Sep A B C N) (ne : n ≠ 0 ∨ m ≠ 0) (hm : 0 ≤ m) (hmj : m ≤ J)
    (hd : q ∣ n*p+m*r) : J*J < |n| := by
  by_contra! h
  obtain ⟨d,hd⟩ := hd
  have eq := residual (A := A) (B := B) hd
  have e := weighted hn hu hv n m
  rw [← eq, abs_mul, abs_of_pos (show 0 < (q : ℝ) by exact_mod_cast hq)] at e
  have nq : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have nx : |(n : ℝ)| ≤ (J : ℝ)*J := by exact_mod_cast h
  have mx : |(m : ℝ)| ≤ (J : ℝ)*J := by
    exact_mod_cast (show |m| ≤ J*J by rw [abs_of_nonneg hm]; nlinarith)
  have eq' := he n m d (by linarith [abs_nonneg (n : ℝ)]) (by linarith [abs_nonneg (m : ℝ)])
    (by
      have h' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (abs_nonneg ((n : ℝ)*A+m*B-d)) nq) hn.le
      linarith)
  exact ne.elim (· eq'.1) (· eq'.2)

private def Test (q p r J : ℤ) (u v : ℝ) :=
  ∃ t m : ℤ, 0 < t ∧ t ≤ q ∧ 0 < m ∧ m ≤ J*J ∧ v < 0 ∧
    (t : ℝ)*u ≤ (J : ℝ)*J*(-v) ∧
    ((q ∣ t*p+m*r ∧ (t : ℝ)*u+m*v < 0) ∨ q ∣ m*r-t*p)

private lemma mixedCase {A B C N : ℝ} {q p r J : ℤ}
    (hn : 0 < N) (hj : 4 ≤ J) (hc : 128*(J : ℝ)*J ≤ C) (hq : J*J ≤ q)
    (hu : N*|q*A-p| ≤ 64) (hv : N*|q*B-r| ≤ 64)
    (he : Sep A B C N) (pos : 0 < q*A-p)
    (stop : Blocked q p r J (q*A-p) (q*B-r)) :
    Test q p r J (q*A-p) (q*B-r) := by
  have qp : 0 < q := by nlinarith
  obtain ⟨n,m,ne,nq,hm,hmj,hd⟩ := collision p r q J qp (by omega)
  have big := long hn qp hj hc hu hv he ne hm hmj hd
  have mm : m ≤ J*J := by nlinarith
  have nn : |n| ≤ q := by nlinarith [abs_nonneg n]
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h] at nq big nn
    have np : 0 < n := by nlinarith
    have bad := stop n m h hm (by omega) (by nlinarith) hd ne
    have up := mul_pos (show (0:ℝ) < n by exact_mod_cast np) pos
    have neg : (m : ℝ)*(q*B-r) < 0 := by linarith
    have mr : 0 ≤ (m : ℝ) := by exact_mod_cast hm
    have vn : q*B-r < 0 := by by_contra! e; exact neg.not_ge (mul_nonneg mr e)
    refine ⟨n,m,np,nn,?_,mm,vn,?_,.inl ⟨hd,bad⟩⟩
    · by_contra! e
      simp [show m = 0 by omega] at neg
    · linarith [mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ J*(J : ℝ) by exact_mod_cast mm)
        (neg_nonneg.mpr vn.le)]
  · rw [abs_of_nonpos h] at nq big nn
    obtain ⟨mp,vn,le⟩ := wrap qp hj pos big nq hm hmj (by simpa using hd) stop
    exact ⟨-n,m,by nlinarith,nn,mp,mm,vn,le,.inr (by rw [neg_mul,sub_neg_eq_add,add_comm]; exact hd)⟩


/- Arithmetic interface. The error is a logarithm in base three.
For small positive error, exponentiation costs at most a factor four. -/

private lemma powLog (x q : ℕ) : lg (x^q) = q*lg x := by
  unfold lg
  rw [Nat.cast_pow, Real.log_pow]
  ring

private lemma threeLog (p : ℕ) : lg (3^p) = p := by
  rw [powLog, show lg 3 = 1 by unfold lg; norm_num, mul_one]

private lemma lgLt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : lg x < lg y ↔ x < y := by
  unfold lg
  rw [div_lt_div_iff_of_pos_right logPos,
    Real.log_lt_log_iff (by positivity) (by positivity), Nat.cast_lt]

private lemma lgLe {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : lg x ≤ lg y ↔ x ≤ y :=
  by rw [← not_lt, lgLt hy hx, not_lt]

private lemma lgProd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (a c : ℕ) :
    lg (x^a*y^c) = a*lg x + c*lg y := by
  unfold lg
  rw [logPowers x y hx hy a c, mul_div_cancel_right₀ _ logPos.ne']
  rfl

private lemma relative {x y q L : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : lg x < lg y) (small : lg y - lg x ≤ 1/4)
    (bound : 4*q*(lg y-lg x) ≤ L) : q*(y-x) ≤ L*x := by
  have xy := (lgLt hx hy).mp h
  let z := (lg y-lg x)*Real.log 3
  have zp : 0 < z := mul_pos (sub_pos.mpr h) logPos
  have zu : z ≤ 2*(lg y-lg x) := by
    unfold z
    nlinarith [logBounds.2]
  have b : Real.exp z ≤ 1 + 2*z := by
    apply (Real.exp_bound_div_one_sub_of_interval zp.le (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0 < 1-z)]
    nlinarith
  have eq : Real.exp z = (y : ℝ)/x := by
    unfold z
    rw [sub_mul,lg_mul,lg_mul, ← Real.log_div (by positivity) (by positivity),
      Real.exp_log (by positivity)]
  rw [eq,div_le_iff₀ (by positivity : (0 : ℝ) < x)] at b
  have he : (y : ℝ)-x ≤ 4*(lg y-lg x)*x := by
    linarith [mul_le_mul_of_nonneg_right zu (show 0 ≤ (x : ℝ) by positivity)]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_sub xy.le,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (q : ℝ) by positivity),
    mul_le_mul_of_nonneg_right bound (show 0 ≤ (x : ℝ) by positivity)]

private lemma upper {x q p J : ℕ} {N : ℝ} (hx : 0 < x) (hn : 256 ≤ N)
    (hj : 128 ≤ (J : ℝ)) (hq : (q : ℝ) ≤ J*N/2)
    (hu : N*|q*lg x-p| ≤ 64) (neg : q*lg x-p < 0) :
    x^q < 3^p ∧ q*(3^p-x^q) ≤ J*J*x^q := by
  have ev : 0 < (p : ℝ)-q*lg x := by linarith
  rw [abs_of_neg neg] at hu
  have h : lg (x^q) < lg (3^p) := by rw [powLog,threeLog]; linarith
  refine ⟨(lgLt (by positivity) (by positivity)).mp h,
    relative (by positivity) (by positivity) h ?_ ?_⟩
  · rw [threeLog,powLog]
    nlinarith
  · rw [threeLog,powLog,Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hq ev.le,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (J : ℝ) by positivity)]

private def MixedAt (X Y L q : ℕ) : Prop :=
  ∀ p r t m : ℕ, 1 ≤ t → t ≤ q → 1 ≤ m → m ≤ L →
    3^p < X^q → Y^q < 3^r →
    (X^q)^t * (Y^q)^L ≤ (3^p)^t * (3^r)^L →
    ((q ∣ t*p + m*r ∧ (X^q)^t * (Y^q)^m < (3^p)^t * (3^r)^m) ∨
      t*p % q = m*r % q) →
    L * Y^q < q * (3^r - Y^q)

private lemma exclude {x y q p r J : ℕ} {N : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hn : 256 ≤ N) (hj : 128 ≤ (J : ℝ)) (hq : (q : ℝ) ≤ J*N/2)
    (hv : N*|q*lg y-r| ≤ 64) (pos : 0 < q*lg x-p)
    (child : MixedAt x y (J*J) q)
    (test : Test q p r J (q*lg x-p) (q*lg y-r)) : False := by
  obtain ⟨t,m,ht,htq,hm,hmj,neg,le,alt⟩ := test
  lift t to ℕ using ht.le
  lift m to ℕ using hm.le
  push_cast at le alt
  obtain ⟨yr,b⟩ := upper hy hn hj hq hv neg
  apply b.not_gt
  have xp : 3^p < x^q := by
    apply (lgLt (by positivity) (by positivity)).mp
    rw [threeLog,powLog]
    linarith
  apply child p r t m (by omega) (by omega) (by omega) (by exact_mod_cast hmj) xp yr
  · apply (lgLe (by positivity) (by positivity)).mp
    rw [lgProd (by positivity) (by positivity), lgProd (by positivity) (by positivity),
      powLog,powLog,threeLog,threeLog,Nat.cast_mul]
    linarith
  · rcases alt with ⟨hd,lt⟩|hd
    · refine .inl ⟨by exact_mod_cast hd, (lgLt (by positivity) (by positivity)).mp ?_⟩
      rw [lgProd (by positivity) (by positivity), lgProd (by positivity) (by positivity),
        powLog,powLog,threeLog,threeLog]
      linarith
    · right
      change t*p ≡ m*r [MOD q]
      rw [Nat.modEq_iff_dvd]
      push_cast
      exact hd


private lemma freeSwap : Free (lg 5) (lg 2) := by
  intro a c d h
  exact (indep c a d (by rwa [add_comm])).symm

/-- Take all three lower bounds at the same level J². Separation forces
any candidate denominator beyond all three thresholds. -/
private lemma eventualBox (h₁ : H1) (h₂ : H2) (h₃ : H3) (m : ℕ) (hm : 1 ≤ (m : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Box (lg 2) (lg 5) m n := by
  let J := 128*m
  have je : (J : ℝ) = 128*m := by simp [J]
  have jr : 128 ≤ (J : ℝ) := by linarith
  have ji : 4 ≤ (J : ℤ) := by exact_mod_cast (show (4 : ℝ) ≤ J by linarith)
  have jp : 1 ≤ J*J := Nat.one_le_iff_ne_zero.mpr (by
    have : J ≠ 0 := by omega
    positivity)
  obtain ⟨Q₁,h₁⟩ := h₁ (J*J) jp
  obtain ⟨Q₂,h₂⟩ := h₂ (J*J) jp
  obtain ⟨Q₃,h₃⟩ := h₃ (J*J) jp
  let C : ℝ := 128*J*J + Q₁ + Q₂ + Q₃
  have jc : 128*(J : ℝ)*J ≤ C := by
    unfold C
    linarith [Nat.cast_nonneg (α := ℝ) Q₁, Nat.cast_nonneg (α := ℝ) Q₂,
      Nat.cast_nonneg (α := ℝ) Q₃]
  have mc : 64*(m : ℝ) ≤ C := by nlinarith
  obtain ⟨R,sep⟩ := separated C
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max R (256+64*(m : ℝ)))
  refine ⟨n₀, ?_⟩
  intro n hn
  have hn' := hn₀.trans_le (show (n₀ : ℝ) ≤ n by exact_mod_cast hn)
  rw [max_lt_iff] at hn'
  have np : 0 < (n : ℝ) := by linarith
  have nl : 256 ≤ (n : ℝ) := by linarith
  have hs := sep n hn'.1 np
  by_contra fail
  obtain ⟨q,p,r,hq,qb,hu,hv⟩ := transference m n hm (by linarith) mc hs fail
  have qp : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have large : C < (q : ℝ) := by
    by_contra! h
    have e := hs q 0 p (by rw [abs_of_pos (by linarith : 0 < (q : ℝ))]; exact h)
      (by simp; linarith) (by simpa using hu.trans (show 64 ≤ C by linarith))
    omega
  have sign (x : ℕ) (hx : x = 2 ∨ x = 5) (k : ℤ)
      (hk : (n : ℝ)*|q*lg x-k| ≤ 64) :
      0 ≤ k ∧ (q : ℝ)*lg x-k ≠ 0 := by
    have low := (lgBounds x hx).1
    have sm : |q*lg x-k| ≤ 1/4 := by nlinarith [abs_nonneg (q*lg x-k)]
    constructor
    · have h : (0 : ℝ) ≤ k := by nlinarith [abs_le.mp sm]
      exact_mod_cast h
    · intro he
      rcases hx with rfl | rfl
      · have := indep q 0 k (by simpa using sub_eq_zero.mp he)
        omega
      · have := indep 0 q k (by simpa using sub_eq_zero.mp he)
        omega
  obtain ⟨hp,nu⟩ := sign 2 (.inl rfl) p hu
  obtain ⟨hr,nv⟩ := sign 5 (.inr rfl) r hv
  lift q to ℕ using hq.le
  lift p to ℕ using hp
  lift r to ℕ using hr
  push_cast at large qb hu hv nu nv
  have lq : (J : ℤ)*J ≤ q := by
    exact_mod_cast (show (J : ℝ)*J ≤ q by nlinarith)
  have qq : (q : ℝ) ≤ J*n/2 := by linarith [congrArg (fun x : ℝ => x*n) je]
  have qsum : (Q₁ : ℝ)+Q₂+Q₃ ≤ q := by unfold C at large; nlinarith
  have qs : Q₁+Q₂+Q₃ ≤ q := by exact_mod_cast qsum
  have ht : 128*(((J : ℤ) : ℝ))*J ≤ C := by push_cast; exact jc
  have jj : ((J : ℤ) : ℝ) = 128*m := by push_cast; exact je
  rcases lt_or_gt_of_ne nu with un|up
  · rcases lt_or_gt_of_ne nv with vn|vp
    · obtain ⟨u',eu⟩ := upper (by decide : 0 < 2) nl jr qq hu un
      obtain ⟨v',ev⟩ := upper (by decide : 0 < 5) nl jr qq hv vn
      exact (h₁ q (by omega) p r u' v').elim eu.not_gt ev.not_gt
    · apply exclude (by decide : 0 < 5) (by decide : 0 < 2) nl jr qq hu vp (h₃ q (by omega))
      have t := mixedCase (p := r) (r := p) np ji ht lq (by simpa using hv)
        (by simpa using hu) hs.swap (by simpa using vp)
        (block hm np jj hq (by simpa using qb) (by simpa using hv) (by simpa using hu)
          freeSwap (fun b => fail b.swap))
      exact t
  · apply exclude (by decide : 0 < 2) (by decide : 0 < 5) nl jr qq hv up (h₂ q (by omega))
    exact mixedCase (p := p) (r := r) np ji ht lq (by simpa using hu)
      (by simpa using hv) hs (by simpa using up)
      (block hm np jj hq (by simpa using qb) (by simpa using hu) (by simpa using hv)
        indep fail)

private lemma rescale (K b m n : ℕ) (hm : m = 2048*(K+1)) (hn : n = b/16)
    (nb : 1 ≤ n) (h : Box (lg 2) (lg 5) m n) :
    ∃ a c d : ℕ, d ≤ b ∧ 3^d < 2^a * 5^c ∧
      K * (2*b+3) * (2^a*5^c-3^d) ≤ 3^d := by
  obtain ⟨a,c,d,ha,hc,ba,bc,hp,he⟩ := h
  lift a to ℕ using ha
  lift c to ℕ using hc
  push_cast at ba bc hp he
  have nr : 1 ≤ (n : ℝ) := by exact_mod_cast nb
  have mr : (m : ℝ) = 2048*(K+1) := by simp [hm]
  have kr := Nat.cast_nonneg (α := ℝ) K
  have mn : 2048 ≤ (m : ℝ)*n := by nlinarith
  have mp : 0 < (m : ℝ)*n := by linarith
  have positive := pos_of_mul_pos_right hp mp.le
  have sm : (a : ℝ)*lg 2+c*lg 5-d ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_right mn positive.le]
  have l₂ := lgBounds 2 (.inl rfl)
  have l₅ := lgBounds 5 (.inr rfl)
  have ar := Nat.cast_nonneg (α := ℝ) a
  have cr := Nat.cast_nonneg (α := ℝ) c
  have dn : 0 ≤ d := by
    have : (-1 : ℝ) < d := by nlinarith
    have : (-1 : ℤ) < d := by exact_mod_cast this
    omega
  lift d to ℕ using dn
  push_cast at positive sm he
  have db : (d : ℝ) ≤ 16*n := by nlinarith
  have d' : d ≤ 16*n := by exact_mod_cast db
  have eq : lg (2^a*5^c) = a*lg 2 + c*lg 5 := lgProd (by decide) (by decide) a c
  have lt : lg (3^d) < lg (2^a*5^c) := by rw [threeLog,eq]; linarith
  refine ⟨a,c,d,by omega,(lgLt (by positivity) (by positivity)).mp lt,?_⟩
  have goal := relative (q := K*(2*b+3)) (L := 1) (by positivity) (by positivity) lt
    (by rw [eq,threeLog]; exact sm)
  rw [one_mul] at goal
  apply goal
  rw [eq,threeLog]
  push_cast
  have bb : 2*(b : ℝ)+3 ≤ 65*n := by exact_mod_cast (show 2*b+3 ≤ 65*n by omega)
  have coeff : 16*K*(2*(b : ℝ)+3) ≤ (m : ℝ)*n := by
    rw [mr]
    nlinarith [mul_le_mul_of_nonneg_left bb kr]
  linarith [mul_le_mul_of_nonneg_right coeff positive.le]

theorem main : H1 → H2 → H3 → OMA.R_mo_468790_R1.H2 := by
  intro h₁ h₂ h₃ K
  let m := 2048*(K+1)
  obtain ⟨n₀,h⟩ := eventualBox h₁ h₂ h₃ m
    (by exact_mod_cast (show 1 ≤ m by unfold m; omega))
  exact ⟨16*(n₀+1), fun b hb => rescale K b m (b/16) rfl rfl (by omega) (h _ (by omega))⟩

end
end OMA.R_mo_468790_R1_H2_R2
