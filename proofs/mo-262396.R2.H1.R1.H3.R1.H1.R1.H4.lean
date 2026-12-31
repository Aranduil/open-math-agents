/-
Adapted from https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Credit: @GusEllerm
import OMAReductions.R_mo_262396_R2_H1_R1_H3_R1_H1_R1


-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
section
variable {X Y : Type}
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖
def vec {R : Type*} (M : Matrix X Y R) (p : X × Y) := M p.1 p.2
def Op [Fintype X] [Fintype Y] (M : Matrix X Y ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ u : Y → ℂ, eu (M *ᵥ u) ≤ b * eu u
end
structure Thermal (t : ℝ) where
  tpos : 0 < t
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  pos {X} [Finite X] [Nonempty X] (L : Layout Plane X) {x} : x ≠ 0 → 0 < ρ L x
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  smul {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) (c : ℂ) :
    ρ L (c • x) = ‖c‖ ^ t * ρ L x
  continuous {X} [Finite X] [Nonempty X] (L : Layout Plane X) : Continuous (ρ L)
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y ℂ} {a b : ℝ}
    (h : TP (LX.prod LY) (vec M) a) (hop : Op M b) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * b ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s) (x : I → X → ℂ) :
    ρ L (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, ρ L (x i) ^ (width s + t)⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → ℂ} (hx : Profile.Block s L x) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) :
    ρ L (∑ i, x i) ^ (width s + t/2)⁻¹ = ∑ i, ρ L (x i) ^ (width s + t/2)⁻¹
variable {t : ℝ}
structure Coord where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → ℂ
noncomputable instance _inst_coord_fin (c : Coord) : Finite c.X := c.fin
noncomputable instance _inst_coord_ne (c : Coord) : Nonempty c.X := c.ne
def Thermal.eval (P : Thermal t) (c : Coord) : ℝ := P.ρ c.layout c.val
instance : TopologicalSpace (Thermal t) :=
  TopologicalSpace.induced Thermal.eval inferInstance
def Thermal.log (P : Thermal t) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) := Real.log (P.ρ L x)
structure ProfileBound (P : Thermal t) (v : Profile) (σ : ℂ → ℂ) (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * eu (σ ∘ x) ^ t
  kernel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (LX : Layout Plane X) (LY : Layout Plane Y)
    {M : Matrix X Y ℂ} (h : ∀ i j, M i j ∈ K)
    {b : ℝ} (hop : Op (M.map σ) b) (y : Y → ℂ) :
    P.ρ LX (M.map σ *ᵥ y) ≤ v.ρ (LX.prod LY) (vec M) * b ^ t * P.ρ LY y
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Move ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
def ice {X : Type} (v : Profile) (L : Layout Plane X) (x : X → ℂ) : ℝ :=
  Real.log (v.ρ L x)
def reward (t g : ℝ) : ℝ :=
  (t / 2 - 4 * g) * Real.log 2 - t ^ 2 * Real.log 2 ^ 2 / (2 * g)
def Move {X : Type} (t : ℝ) (L L' : Layout Plane X) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d a b : I → Plane) (A B : I → X → Bool),
    (∀ i, d i ≠ 0 ∧ L.At (a i) (A i) ∧ L.At (b i) (B i)) ∧
    (∀ s x y, L.rel s x y →
      (∀ i, a i + d i = s → A i x = A i y) →
      (∀ i, b i - d i = s → B i x = B i y) →
      L'.rel s x y) ∧
    r ≤ ∑ i, reward t ‖d i‖
namespace Move
lemma refl {X : Type} (t : ℝ) (L : Layout Plane X) : Move t L L 0 :=
  ⟨Empty, inferInstance, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    isEmptyElim, fun _ _ _ h _ _ => h, by simp⟩
lemma pi {t : ℝ} {J : Type} [Fintype J] {X : J → Type}
    {L L' : ∀ j, Layout Plane (X j)} {r : J → ℝ}
    (h : ∀ j, Move t (L j) (L' j) (r j)) :
    Move t (Layout.pi L) (Layout.pi L') (∑ j, r j) := by
  choose I inst d a b A B h using h
  refine ⟨(j : J) × I j, inferInstance,
    (fun i => d i.1 i.2), (fun i => a i.1 i.2), (fun i => b i.1 i.2),
    (fun i x => A i.1 i.2 (x i.1)), (fun i x => B i.1 i.2 (x i.1)), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨d0,ha,hb⟩ := (h i.1).1 i.2
    exact ⟨d0, fun _ _ he => ha _ _ (he i.1), fun _ _ he => hb _ _ (he i.1)⟩
  · intro s x y he ha hb j
    exact (h j).2.1 s _ _ (he j) (fun i => ha ⟨j,i⟩) (fun i => hb ⟨j,i⟩)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun j _ => (h j).2.2
lemma pow {X : Type} {t : ℝ} {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (n : ℕ) :
    Move t (L.pow n) (L'.pow n) (n*r) := by
  simpa using pi (fun _ : Fin n => h)
end Move
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Height ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
open scoped BigOperators
def DyadicNormBound {F X : Type} [Field F] (E : X → F) (b : ℝ) : Prop :=
  ∃ (k : ℤ) (d : ℕ), Odd d ∧ (2 : ℝ) ^ (-k) ≤ b ∧
    ∀ i, IsIntegral ℤ (E i * 2 ^ (-k) * d : F)
def Height (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (T : X → K), T ≠ 0 →
    (∀ i, IsIntegral ℤ (T i)) →
    ∀ (a : (K →+* ℂ) → ℝ) (b δ : ℝ), 0 < δ →
      ∑ σ, (a σ + b) < 0 →
      ¬ ∀ᶠ n : ℕ in atTop,
        let Cheap (E : (Fin n → X) → K) :=
          v.ρ (L.pow n) (K.subtype ∘ (tpow T n - E))
            ≤ Real.exp (n * (ice v L (K.subtype ∘ T) - δ))
        (∀ σ : K →+* ℂ, ∃ E, Cheap E ∧ eu (σ ∘ E) ≤ Real.exp (n * a σ)) ∧
          (∃ E, Cheap E ∧ DyadicNormBound E (Real.exp (n * b)))
def Stable (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (x : X → ℂ) (z : Plane),
    v.ρ (L.map (z + ·)) x = v.ρ L x
def Bridge (K : Subfield ℂ) [NumberField K] (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {t r : ℝ}, 0 < t → Move t L L' r →
    ∀ T : X → K, T ≠ 0 → (∀ i, IsIntegral ℤ (T i)) →
    ∃ P : (K →+* ℂ) → Thermal t,
      (∀ σ f, (∀ x : K, f (x : ℂ) = σ x) → ProfileBound (P σ) v f K) ∧
      2 * ice v L' (K.subtype ∘ T) - ice v L (K.subtype ∘ T) + r ≤
        (∑ σ : K →+* ℂ, (P σ).log L (σ ∘ T)) / Fintype.card (K →+* ℂ)
def BridgeBound : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∀ (v : Profile), v.Tight → Stable v → Height K v → Bridge K v
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Obstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor Tensor.Flat
def HeightObstruction : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ v : Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height K v
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {K : Type} [Field K]
abbrev LocalIndex (K : Type) [Field K] := Option (K →+* ℂ)
def DyadicBound (a : ℝ) (x : K) : Prop :=
  ∃ (k : ℤ), k ≤ a ∧ ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ k * d)
namespace DyadicBound
variable {x y : K} {a b : ℝ}
lemma mono (hx : DyadicBound a x) (h : a ≤ b) : DyadicBound b x := by
  obtain ⟨k, hk, d⟩ := hx
  exact ⟨k, hk.trans h, d⟩
lemma zero : DyadicBound a (0 : K) :=
  ⟨⌊a⌋, Int.floor_le _, 1, odd_one, by simp [isIntegral_zero]⟩
lemma of_int (h : IsIntegral ℤ x) : DyadicBound 0 x :=
  ⟨0, by simp, 1, odd_one, by simpa⟩
lemma neg (hx : DyadicBound a x) : DyadicBound a (-x) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  exact ⟨k, hk, d, hd, by rw [neg_mul, neg_mul]; exact h.neg⟩
variable [CharZero K]
lemma mul (hx : DyadicBound a x) (hy : DyadicBound b y) :
    DyadicBound (a+b) (x*y) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  obtain ⟨l, hl, e, he, h'⟩ := hy
  refine ⟨k+l, by rw [Int.cast_add]; exact add_le_add hk hl, d*e, hd.mul he, ?_⟩
  rw [zpow_add₀ (by norm_num), Nat.cast_mul, mul_mul_mul_comm x y,
    mul_mul_mul_comm (x * _) (y * _)]
  exact h.mul h'
lemma at_floor (hx : DyadicBound a x) :
    ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ ⌊a⌋ * d) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  have := Int.le_floor.mpr hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊a⌋ = k + n := ⟨(⌊a⌋-k).toNat, by omega⟩
  refine ⟨d, hd, ?_⟩
  rw [hn, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_right_comm]
  exact h.mul ((show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (B:=K) 2).pow _)
lemma add (hx : DyadicBound a x) (hy : DyadicBound a y) : DyadicBound a (x+y) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  obtain ⟨e, he, h'⟩ := hy.at_floor
  refine ⟨⌊a⌋, Int.floor_le _, d*e, hd.mul he, ?_⟩
  rw [add_mul, add_mul, Nat.cast_mul, ← mul_assoc, mul_comm (d:K) e, ← mul_assoc (y * _)]
  exact (h.mul (isIntegral_natCast _)).add (h'.mul (isIntegral_natCast _))
lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, DyadicBound a (f i)) :
    DyadicBound a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
lemma int_floor (hx : DyadicBound a x) (hi : IsIntegral ℤ x) :
    IsIntegral ℤ (x * 2 ^ ⌊a⌋) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  let n := (-⌊a⌋).toNat
  have co := (Nat.coprime_two_right.mpr hd).pow_right n
  have h' : IsIntegral ℤ (x * 2 ^ ⌊a⌋ * (2:K)^n) := by
    rw [mul_assoc, ← zpow_natCast (2:K) n, ← zpow_add₀ (by norm_num)]
    refine hi.mul ?_
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊a⌋ + n by unfold n; omega)
    rw [hm, zpow_natCast]
    simpa using isIntegral_natCast (B:=K) (2^m)
  have e := Nat.gcd_eq_gcd_ab d (2^n)
  rw [co] at e
  have e' := congrArg (Int.cast : ℤ → K) e
  push_cast at e'
  rw [← mul_one (x * _), e', mul_add, ← mul_assoc, ← mul_assoc (x * _) ((2:K)^n)]
  exact (h.mul (isIntegral_intCast _)).add (h'.mul (isIntegral_intCast _))
end DyadicBound
section
variable [NumberField K]
def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ σ : K →+* ℂ, (u (some σ) + u none)) / (2 * Fintype.card (K →+* ℂ))
theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  unfold tax
  rw [div_eq_iff (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem tax_add (u v : LocalIndex K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  unfold tax
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  unfold tax
  simp only [← mul_add, ← Finset.mul_sum, mul_div_assoc]
theorem tax_neg_iff (u : LocalIndex K → ℝ) :
    tax u < 0 ↔ ∑ σ, (u (some σ) + u none) < 0 := by
  rw [tax, div_lt_iff₀ (by positivity), zero_mul]
private theorem prod_lb (y : K) (hi : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ y‖ := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ y‖)
      (fun τ => ‖τ y‖) (fun _ => rfl),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  let z : NumberField.RingOfIntegers K := ⟨y, hi⟩
  rw [show y = z from rfl, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr
    (show z ≠ 0 from fun h => hy (congrArg Subtype.val h)))
theorem exit_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2:ℝ) ^ (u (some σ)))
    (hd : DyadicBound (u none) x) : x = 0 := by
  by_contra hx
  refine lt_irrefl (1:ℝ) <| lt_of_le_of_lt
    (prod_lb _ (hd.int_floor hi) (mul_ne_zero hx (zpow_ne_zero _ (by norm_num)))) ?_
  have h : (2:ℝ) ^ (∑ σ, (u (some σ) + u none)) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((tax_neg_iff _).mp hu)
  rw [Real.rpow_sum_of_pos (by norm_num)] at h
  refine lt_of_le_of_lt (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => ?_) h
  rw [map_mul, norm_mul, map_zpow₀, map_ofNat, norm_zpow, Complex.norm_ofNat,
    ← Real.rpow_intCast, Real.rpow_add (by norm_num)]
  exact mul_le_mul (ha σ)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
    (by positivity) (by positivity)
end
variable {X Y : Type} [Fintype X] [Fintype Y]
theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..
theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | none => ∀ x, DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2
namespace LocalBound
variable {t : LocalIndex K} {σ : K →+* ℂ} {a b : ℝ} {v w : X → K}
theorem zero : LocalBound t (0 : X → K) a := by
  cases t with
  | none => exact fun x => DyadicBound.zero
  | some => simp [LocalBound, sq_nonneg]
theorem neg (h : LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | none => exact fun x => (h x).neg
  | some => simpa [LocalBound] using h
theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | none => exact fun x => (h x).mono e
  | some =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)
theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | none => exact fun x => h _
  | some =>
    simp only [LocalBound, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
theorem entry (h : LocalBound (some σ) v a) (x) :
    ‖σ (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)
variable [CharZero K]
theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | none => exact fun _ => (h _).mul (k _)
  | some =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
theorem add (h : LocalBound t v a) (k : LocalBound t w a) :
    LocalBound t (v+w) (a+1) := by
  cases t with
  | none => exact fun x => ((h x).add (k x)).mono (by linarith)
  | some σ =>
    simp only [LocalBound, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z+u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]
end LocalBound
def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)
omit [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)
lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))
open NumberField in
theorem clear [NumberField K] (v : X → K) :
    ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property
omit [Fintype X] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)
theorem IntegralEntries.fits [NumberField K] {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, LocalBound t v a := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun σ : K →+* ℂ => ∑ x, ‖σ (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (_|σ)
  · exact fun x => (DyadicBound.of_int (h x)).mono (by positivity)
  · simp only [LocalBound, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | none => exact fun _ => DyadicBound.of_int isIntegral_one
  | some => simp [LocalBound]
theorem LocalBound.pow [CharZero K] {t : LocalIndex K} {v : X → K} {a}
    (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    have eq : tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Span ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
abbrev WeightTest (K S : Type) [Field K] := Obj K S → ℤ → Prop
def LocalExpansion (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  IntegralEntries v ∧ ∃ u : LocalIndex K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, LocalBound t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))
def SpanBound (L : Layout S X) (v : X → K) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2:ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, LocalExpansion L (y i) (a + bits X) b W
def HasSpanBound (r : Obj K S) (a b : ℝ) (W : WeightTest K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → SpanBound L v a b W
variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : WeightTest K S}
namespace LocalExpansion
theorem mono (h : LocalExpansion L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : LocalExpansion L v a' b' W' := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, j, e, g⟩ := h t
  exact ⟨I, tI, hi.trans (two_mono eb), w, j, e,
    fun i => ⟨(g i).1, fun h => ew _ _ ((g i).2 h)⟩⟩
theorem trivial (hv : IntegralEntries v) (h : ∀ t, LocalBound t v a)
    (hw : W (Raw.of L v).obj 0) : LocalExpansion L v a 0 W := by
  refine ⟨hv, (fun _ => a), (tax_const a).le, fun t => ?_⟩
  exact ⟨Unit, inferInstance, by simp, (fun _ => v), (fun _ => 0),
    by simp, fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩
theorem prod (hv : LocalExpansion L v a b W) (hz : LocalExpansion M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    LocalExpansion (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨hv, u, hu, h⟩ := hv
  obtain ⟨hz, u', hu', h'⟩ := hz
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, e, g⟩ := h t
  obtain ⟨J, tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × J, inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)), (fun p => i p.1 + j p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    rw [Int.cast_add, add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x * y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn
theorem comap (h : LocalExpansion L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    LocalExpansion M (v ∘ e) a b W := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, f, g⟩ := h t
  refine ⟨I, tI, hi, (fun k => w k ∘ e), i, fun y => f _, fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g k).2
end LocalExpansion
namespace SpanBound
theorem zero : SpanBound L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simp; positivity, Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩
theorem mono (h : SpanBound L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : SpanBound L v a' b' W' := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e,
    fun i => (g i).mono (by gcongr) eb ew⟩
theorem prod [Nonempty X] [Nonempty Y]
    (hv : SpanBound L v a b W) (hz : SpanBound M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    SpanBound (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨I, tI, hi, c, w, e, g⟩ := hv
  obtain ⟨J, tJ, hj, c', w', e', g'⟩ := hz
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod, add_add_add_comm]
    exact (g _).prod (g' _) hw
theorem comap (h : SpanBound L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    SpanBound M (v ∘ e) a b W := by
  obtain ⟨I, tI, hi, c, y, f, g⟩ := h
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he
theorem liquid (h : SpanBound L v a b W) :
    HasSpanBound (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero
end SpanBound
namespace HasSpanBound
variable {x y : Obj K S}
theorem mono (h : HasSpanBound x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : HasSpanBound x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew
theorem zero : HasSpanBound (0 : Obj K S) a b W := by
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact SpanBound.zero
theorem one (hw : W 1 0) : HasSpanBound (1 : Obj K S) 0 0 W := by
  apply SpanBound.liquid (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial (fun _ => isIntegral_one) (fun _ => LocalBound.unit _) hw
theorem mul (hx : HasSpanBound x a b W) (hy : HasSpanBound y a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    HasSpanBound (x*y) (a+a') (b+b') W'' := by
  by_cases e : x*y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid
end HasSpanBound
section LocalFinite
open Filter
variable {I : Type*} {V : I → WeightTest K S} {l : Filter I}
theorem LocalExpansion.finite_mono (h : LocalExpansion L v a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, LocalExpansion L v a b (V i) := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t,
    fun k => ⟨(g t k).1, gi t k⟩⟩⟩
theorem HasSpanBound.finite_mono {x : Obj K S} (h : HasSpanBound x a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, HasSpanBound x a b (V i) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J, tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact SpanBound.liquid (L:=r.lay) (v:=r.val) ⟨J, tJ, hi, c, y, e, gi⟩
end LocalFinite
section DiskExit
variable {c : ℝ} {A : Set (Obj K S)}
theorem LocalExpansion.exit (h : LocalExpansion L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (LocalIndex K) + b) L v := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add, rpow_bits]
    calc
      _ ≤ ∑ t, ((R t).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : LocalIndex K, (2:ℝ)^b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y hy
    obtain ⟨t, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hj, hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simp_rw [e t, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x, f x * w t i x = 0) ∨ LocalBound t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h|h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b+c+bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      linarith only [hu, hneg]
    · intro σ
      let t := some σ
      rw [eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2:ℝ)^(bits X) * (2^c * 2^(u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h|h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2:ℝ)^c * 2^(u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2:ℝ)^b * (2^(bits X) * (2^c * 2^(u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add, two_add, two_add]; dsimp [t]; ring
    · rw [eq none]
      apply DyadicBound.sum
      intro i _
      rcases hterm none i with h|h
      · rw [h]; exact DyadicBound.zero
      refine DyadicBound.sum _ _ fun x _ =>
        ((DyadicBound.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb, hc, bits_nonneg X]
theorem SpanBound.exit (h : SpanBound L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (LocalIndex K) + b)) L v := by
  obtain ⟨I, tI, hi, d, y, e, g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i, ((R i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2:ℝ)^(bits (LocalIndex K) + b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
end DiskExit
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Powers ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
def charge (d n : ℕ) : ℝ :=
  d * bits (Fin (n+1))
theorem charge_nonneg (d n) : 0 ≤ charge d n :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)
theorem charge_add (d e n) :
    charge (d+e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]
theorem two_charge (d n) :
    (2:ℝ) ^ charge d n = ↑(n+1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]
open Filter in
theorem eventually_charge_le (d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp ((two_charge d n).le.trans hn)
private def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)
variable {σ : K →+* ℂ}
omit [NumberField K] [Fintype Y] in
private theorem entry_act (d : X × Y → ℤ) (v : X → K) (z : ℂ) (y) :
    z * σ (act d v y) = ∑ x, (z * σ (v x)) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]
private theorem fits_act_none (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound none v a) : LocalBound none (act d v) a := by
  intro y
  refine DyadicBound.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (DyadicBound.of_int (isIntegral_intCast (B:=K) (d (x, y))))
omit [NumberField K] in
private theorem fits_scaled {v : X → K} (a g : ℝ) :
    LocalBound (some σ) v (g+a) ↔
      ∑ x, ‖↑((2:ℝ)^(-a)) * σ (v x)‖ ^ 2 ≤ ((2:ℝ)^g) ^ 2 := by
  simp only [LocalBound, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num), inv_pow, inv_mul_le_iff₀ (by positivity), two_add,
    mul_pow, mul_comm (((2:ℝ)^g) ^ 2)]
variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}
private theorem liquid_of_tintable {a b c : ℝ}
    (h : LocalExpansion L v a b W)
    (stable : ∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tintable :
      ∀ (E : Type) [Fintype E] (f : E → X → ℂ),
        ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (2:ℝ) ^ c ∧
        ∃ (p : B → K) (d : B → X × Y → ℤ),
        (∀ y, z y = ∑ i, p i * act (d i) v y) ∧
        ∀ i, (L.prod M).Pure (d i) ∧
          ∑ e, ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2 ≤
            Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2) :
    HasSpanBound (Raw.of M z).obj (a + (bits (K →+* ℂ) + b)) (b+c) W := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : K →+* ℂ, I (some σ)
  let wt (e : E) : ℝ := u (some e.1) + j (some e.1) e.2
  let f (e : E) (x : X) : ℂ :=
    ↑((2:ℝ)^(-wt e)) * e.1 (w (some e.1) e.2 x)
  obtain ⟨B, tB, hB, p, d, ez, h⟩ := tintable E f
  let r := bits (K →+* ℂ) + b
  let extra := bits Y + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2:ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ:=e.1) (wt e) 0 (v:=w (some e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2:ℝ)^extra)^2 := by
    calc
      _ ≤ (2:ℝ)^extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  apply SpanBound.liquid
  refine ⟨B, tB, hB.trans (two_mono (le_add_of_nonneg_left hb)), p,
    (fun i => act (d i) v), ez, fun i => ?_⟩
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨I t, tI t, (hi t).trans (two_mono (le_add_of_nonneg_right hc)),
    (fun k => act (d i) (w t k)), j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | none => exact (fits_act_none _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | some σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2:ℝ)^(-(u (some σ)+ j (some σ) k))) *
          σ (w (some σ) k x) = f ⟨σ, k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f:=fun e =>
        ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩:E))
  · have rel : Obj.Res (Raw.of L (w t k)).obj
        (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn
private theorem liquid_power [Fintype S] [Nonempty X]
    (res : L.Res v M z) :
    ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : WeightTest K S),
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj ^ n)
        (a + (bits (K →+* ℂ) + b)) (b + charge d n) W := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S,
    fun n a b W hb stable h => ?_⟩
  rw [←Raw.power_obj]
  refine liquid_of_tintable (M:=M.pow n) (z:=tpow z n) h stable hb (charge_nonneg ..) ?_
  intro E tE f
  obtain ⟨B, tB, hB, p, d, e, pure⟩ := benign_power hm n f
  refine ⟨B, tB, by rw [two_charge]; exact_mod_cast hB, p, d, fun y => ?_, pure⟩
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum, tpow_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..
universe u
structure WeightedPrices (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i
variable {I : Type u}
def WeightedPrices.within (P : WeightedPrices K S I) (b : I → ℝ) : WeightTest K S :=
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i
def PowerBound (P : WeightedPrices K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n : ℕ, LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      (P.within (fun i => n * b i))
namespace PowerBound
variable {P : WeightedPrices K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}
lemma zero : PowerBound P (0 : Obj K S) a b := fun h => (h rfl).elim
lemma mono (h : PowerBound P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩
lemma res (h : PowerBound P x a b) (rel : x.Res y) :
    PowerBound P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h (rel.ne hy)
  exact ⟨X, tX, L, v, r.trans rel, g⟩
private theorem via_obj {α β}
    (eq : (Raw.of L v).obj = (Raw.of M z).obj)
    (ne : (Raw.of L v).obj ≠ 0)
    (h : LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he
lemma mul (hx : PowerBound P x a b) (hy : PowerBound P y a' b') :
    PowerBound P (x*y) (a+a') (fun i => b i + b' i) := by
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c+d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj, Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i, hy i, (P.price i).mul_le x y]
lemma of_fits (hv : IntegralEntries v) (g : ∀ t, LocalBound t v a) :
    PowerBound P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine LocalExpansion.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]
lemma one : PowerBound P (1 : Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => LocalBound.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le
lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, PowerBound P (x j) (a j) (b j)) :
    PowerBound P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P:=P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))
lemma pow (h : PowerBound P x a b) (n : ℕ) :
    PowerBound P (x^n) (n*a) (fun i => n * b i) := by
  induction n with
  | zero => simpa using (one (P:=P))
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
theorem crude (x : Obj K S) :
    ∃ a, ∀ {T : Type} {J : Type u} (P : WeightedPrices K T J) (f : S → T),
      PowerBound P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel : x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv : y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L:=L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)
private theorem liquidity_core [Fintype S] (h : PowerBound P x a b) (hx : x ≠ 0) :
    ∃ d, ∀ n : ℕ,
      let e := bits (K →+* ℂ) + charge d n
      HasSpanBound (x^n) (n*a + e) e (P.within (fun i => n * b i)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c+d, fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j, Obj.Res r s → P.within (fun i => n * b i) r j →
      s ≠ 0 → P.within (fun i => n * b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  linarith only [charge_nonneg d n]
lemma liquid [Finite S] (h : PowerBound P x a b) :
    ∃ e, HasSpanBound x (a+e) e (P.within b) := by
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨0, HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  exact ⟨bits (K →+* ℂ) + charge d 1, by simpa using g 1⟩
open Filter in
lemma liquid_pow [Finite S] (h : PowerBound P x a b) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      HasSpanBound (x^n) (n*a + ε*n) (ε*n) (P.within (fun i => n * b i)) := by
  by_cases hx : x = 0
  · exact ⟨1, by decide, by rw [hx, pow_one]; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (bits (K →+* ℂ) / (ε/2)))
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le : bits (K →+* ℂ) + charge d n ≤ ε*n := by
    linarith only [(div_le_iff₀ (half_pos he)).mp hn, cn]
  exact ⟨n, np, (g n).mono (by gcongr) le (fun _ _ => id)⟩
end PowerBound
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Expansion ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]
variable {t : LocalIndex K}
lemma LocalBound.sum [CharZero K] {v : Y → X → K} {a : ℝ}
    (h : ∀ y, LocalBound t (v y) a) :
    LocalBound t (∑ y, v y) (a + bits Y) := by
  cases t with
  | none =>
    intro x
    rw [Finset.sum_apply]
    exact (DyadicBound.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | some σ =>
    have entry (x : X) :
        ‖σ ((∑ y, v y) x)‖ ^ 2 ≤ 2 ^ bits Y * ∑ y, ‖σ (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply, map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun y => ‖σ (v y x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, two_add,
      mul_pow, pow_two ((2:ℝ)^bits Y), mul_assoc]
    gcongr
    exact card_le_rpow_bits _
lemma DyadicBound.prod [CharZero K] {I : Type*} (s : Finset I)
    (a : I → ℝ) (v : I → K) (h : ∀ i, DyadicBound (a i) (v i)) :
    DyadicBound (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .of_int isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih
lemma LocalBound.pi [CharZero K] [DecidableEq Y] {v : Y → X → K} {a : Y → ℝ}
    (h : ∀ y, LocalBound t (v y) (a y)) :
    LocalBound t (tpi v) (∑ y, a y) := by
  cases t with
  | none => exact fun x => .prod _ _ _ (fun y => h y _)
  | some σ =>
    simp only [LocalBound, tpi_apply, map_prod, norm_prod,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun y _ => h y)
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop :=
  x ≠ 0 → p x ≤ b
variable {p : Price K S} {x : Obj K S} {b b' : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}
lemma AtMost.zero : AtMost p 0 b := fun h => (h rfl).elim
lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le
lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    AtMost p (∏ i, x i) (∑ i, b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))
lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h
variable [Laws]
lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e
omit [Laws] in
private lemma tally [DecidableEq Y] {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property
omit [Laws] in
private lemma fiber_le {n : ℕ} (a : Bool → Fin (n+1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f, rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool, Real.rpow_neg_one]; norm_num)
theorem PowerBound.binary [NumberField K]
    {D : Type*} {P : WeightedPrices K S D} {v : X → K} {u : LocalIndex K → ℝ}
    {a : ℝ} {b : D → ℝ}
    (hv : IntegralEntries v) (hg : L.supp ⊆ Set.range g) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k * j i)) :
    PowerBound P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨w, j, eq, e⟩ := split t
  let T := Bool → Fin (n+1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ _ := fiber_le r
  constructor
  · have each (f : F) : LocalBound t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using LocalBound.pi (fun i => (e (f.val i)).1)
    exact (LocalBound.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Defect ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
structure PriceDefect (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1}
      (f : S → T) (P : WeightedPrices K T I) (scale err : I → ℝ) :
    (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    PowerBound P (Obj.map f tile) (-1)
      (fun i => scale i * (p tile - 20) + 2 * err i)
variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}
private lemma discount_binary (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty (PriceDefect p) := by
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a : LocalIndex K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_, hn, insert bit (Finset.univ.image F), _, hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine PowerBound.binary hv supp hu (fun t => ⟨w t, j t, eq t, fun i =>
    ⟨(h t i).1, fun k live => ?_⟩⟩)
  have width : (P.price k).width f ≤ scale k * p.width id + err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx : x ≠ 0 := fun e => live (by rw [e, map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t,i), Finset.mem_univ _, rfl⟩))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]
omit [NumberField K] in
private lemma cost_other (e : X → K)
    (h : AtMost p (Raw.of L (v-e)).obj (p (Raw.of L v).obj)) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  have rel : Obj.Res (Raw.of L (v-e)).obj (Raw.of L (-(v-e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v-e) = (fun i => (v-e) i * (-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v-e))).obj := by rw [← sub_eq_add_neg, sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n : (Raw.of L (v-e)).obj = 0
      · rw [n, p.zero]; exact p.nonneg _
      · exact h n
open Filter
def FiniteObstruction (K S : Type) [Field K] [NumberField K] (p : Price K S) : Prop :=
  ∀ {X} [Fintype X] (L : Layout S X) (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a : LocalIndex K → ℝ), tax a < 0 → ∀ δ : ℝ, 0 < δ →
      ¬ ∀ᶠ n : ℕ in atTop, ∀ t, ∃ e, LocalBound t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n * (p (Raw.of L v).obj - δ))
omit [Laws] in
lemma eventually_large {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a / c))] with _ hn
  exact (div_le_iff₀ hc).mp hn
omit [Laws] in
private theorem fits_shift (hv : IntegralEntries v) (a : LocalIndex K → ℝ) :
    ∃ C : ℕ, (0:ℝ) < C ∧ ∀ t, LocalBound t v (a t + C) := by
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C, (le_max_right ..).trans_lt hc, fun t => (hb t).mono
    (by have h : b - a t ≤ m := hm ⟨t,rfl⟩
        linarith only [h, (le_max_left ..).trans hc.le])⟩
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  let r := δ/2 / C
  have hr : 0 < r := div_pos (half_pos hd) hc
  have rC : r * C = δ / 2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M, hM⟩ := (eventually_large hr (20 + 2 * p.width id)).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and
    ((eventually_large (neg_pos.mpr ha) (M+3)).and
    (eventually_large (half_pos hd) (20 + p.width id)))).exists
  have block : (Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj ^ n :=
    (Raw.of L v).power_obj n
  have live : (Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n * a t + ((M:ℝ)+2)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e, he, low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n*C else -(M:ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only), fun _ => ?_⟩
    have weak : AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
    refine ⟨?_, low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α:=ℝ) M]
    · rw [block, p.pow, mul_left_comm r, rC]
      linarith only [room]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
lemma eu_nonneg (x : X → ℂ) : 0 ≤ eu x := norm_nonneg _
@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero
lemma eu_pos {x : X → ℂ} (hx : x ≠ 0) : 0 < eu x := norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h))
lemma eu_add (x y : X → ℂ) : eu (x + y) ≤ eu x + eu y :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)
lemma eu_smul (c : ℂ) (x : X → ℂ) : eu (c • x) = ‖c‖ * eu x :=
  norm_smul c (WithLp.toLp 2 x)
lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop
lemma eu_sq (x : X → ℂ) : eu x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)
lemma norm_le_eu (x : X → ℂ) (i : X) : ‖x i‖ ≤ eu x := by
  rw [← sq_le_sq₀ (norm_nonneg _) (eu_nonneg _), eu_sq]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
lemma eu_sum (s : Finset I) (x : I → X → ℂ) :
    eu (∑ i ∈ s, x i) ≤ ∑ i ∈ s, eu (x i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (eu_add ..).trans (by gcongr)
lemma eu_tmul (x : X → ℂ) (y : Y → ℂ) :
    eu (tmul x y) = eu x * eu y := by
  apply (sq_eq_sq₀ (eu_nonneg _) (mul_nonneg (eu_nonneg _) (eu_nonneg _))).mp
  rw [mul_pow, eu_sq, eu_sq, eu_sq, Fintype.sum_prod_type]
  simp only [tmul, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
lemma eu_tpi [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → ℂ) : eu (tpi x) = ∏ i, eu (x i) := by
  apply (sq_eq_sq₀ (eu_nonneg _) (Finset.prod_nonneg fun _ _ => eu_nonneg _)).mp
  simp only [eu_sq, ← Finset.prod_pow, Fintype.prod_sum, tpi, norm_prod]
lemma eu_tpow (x : X → ℂ) (n : ℕ) : eu (tpow x n) = eu x ^ n := by
  simp [tpow, eu_tpi]
@[simp]
lemma eu_single [DecidableEq X] (i : X) (c : ℂ) : eu (Pi.single i c : X → ℂ) = ‖c‖ := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (norm_nonneg _), eu_sq, Finset.sum_eq_single i] <;> simp +contextual
@[simp]
lemma eu_conj (x : X → ℂ) : eu (conj ∘ x) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]; simp
lemma eu_comp_equiv (x : X → ℂ) (e : Y ≃ X) : eu (x ∘ e) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  exact e.sum_comp (fun i => ‖x i‖ ^ 2)
lemma eu_comp_le (x : X → ℂ) {f : Y → X} (hf : Function.Injective f) :
    eu (x ∘ f) ≤ eu x := by
  rw [← sq_le_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.image f))
    (f := fun i => ‖x i‖ ^ 2) (fun i _ _ => sq_nonneg _)
  rwa [Finset.sum_image hf.injOn] at this
lemma op_iff [DecidableEq Y] (M : Matrix X Y ℂ) (b : ℝ) : Op M b ↔ ‖M‖ ≤ b := by
  constructor
  · rintro ⟨h, hm⟩
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ h (fun v => hm v.ofLp)
  · exact fun h => ⟨(norm_nonneg _).trans h, fun x =>
      (M.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_right h (eu_nonneg _))⟩
namespace Op
variable {M : Matrix X Y ℂ} {a b : ℝ}
lemma norm [DecidableEq Y] (M : Matrix X Y ℂ) : Op M ‖M‖ := (op_iff ..).mpr le_rfl
lemma mono (h : Op M a) (hle : a ≤ b) : Op M b := (op_iff ..).mpr (((op_iff ..).mp h).trans hle)
lemma sq (h : Op M a) (x) : eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (eu_nonneg _) (h.2 x) 2
lemma of_sq (h : 0 ≤ a) (hm : ∀ x, eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2) : Op M a :=
  ⟨h, fun x => (sq_le_sq₀ (eu_nonneg _) (mul_nonneg h (eu_nonneg _))).mp (by rw [mul_pow]; exact hm x)⟩
lemma one [DecidableEq X] : Op (1 : Matrix X X ℂ) 1 := ⟨zero_le_one, by simp⟩
lemma mul {N : Matrix Y Z ℂ} (h : Op M a) (g : Op N b) : Op (M * N) (a * b) := by
  rw [op_iff] at *
  exact (M.l2_opNorm_mul N).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))
lemma sum (s : Finset I) {M : I → Matrix X Y ℂ} {a : I → ℝ} (h : ∀ i ∈ s, Op (M i) (a i)) :
    Op (∑ i ∈ s, M i) (∑ i ∈ s, a i) := by
  simp only [op_iff] at *
  exact norm_sum_le_of_le _ h
lemma conjTranspose (h : Op M a) : Op Mᴴ a := by
  rwa [op_iff, Matrix.l2_opNorm_conjTranspose, ← op_iff]
lemma conj_map (h : Op M a) : Op (M.map conj) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (conj ∘ x)
  rw [eu_conj, ← eu_conj (M *ᵥ _)] at h'
  convert h' using 2
  ext; simp [Matrix.mulVec, dotProduct]
lemma transpose (h : Op M a) : Op Mᵀ a := by
  convert h.conj_map.conjTranspose using 1
  ext; simp
lemma diagonal [DecidableEq X] (x : X → ℂ) (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ b) :
    Op (Matrix.diagonal x) b := by
  rwa [op_iff, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]
lemma reindex (h : Op M a) (e : Z ≃ X) (f : W ≃ Y) : Op (M.submatrix e f) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (x ∘ f.symm)
  rw [eu_comp_equiv, ← eu_comp_equiv (M *ᵥ _) e] at h'
  rwa [Matrix.submatrix_mulVec_equiv]
lemma col (x : X → ℂ) [Unique Y] :
    Op (Matrix.of (fun i (_ : Y) => x i)) (eu x) := by
  refine ⟨eu_nonneg _, fun y => ?_⟩
  rw [show _ *ᵥ y = y default • x from ?_, eu_smul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (norm_le_eu ..) (eu_nonneg _)
  · ext; simp [Matrix.mulVec, dotProduct, mul_comm]
end Op
omit [Fintype X] in
lemma kronecker_one_mulVec [DecidableEq Z] (M : Matrix X Y ℂ) (y : Y × Z → ℂ) (i : X) (j : Z) :
    ((M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ y) (i,j) = (M *ᵥ (fun k => y (k,j))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
lemma Op.kronecker_one {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op (M ⊗ₖ (1 : Matrix Z Z ℂ)) a := by
  refine .of_sq h.1 fun y => ?_
  rw [eu_sq, Fintype.sum_prod_type_right, eu_sq, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [kronecker_one_mulVec]
  simpa only [eu_sq] using h.sq (fun k => y (k,j))
lemma Op.one_kronecker {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op ((1 : Matrix Z Z ℂ) ⊗ₖ M) a := by
  convert (h.kronecker_one (Z := Z)).reindex (Equiv.prodComm Z X) (Equiv.prodComm Z Y) using 1
  ext; exact mul_comm ..
lemma Op.kronecker {M : Matrix X Y ℂ} {N : Matrix Z W ℂ} {a b : ℝ}
    (h : Op M a) (g : Op N b) :
    Op (M ⊗ₖ N) (a * b) := by
  simpa [← Matrix.mul_kronecker_mul] using h.kronecker_one.mul g.one_kronecker
lemma Op.pi [Fintype I] [DecidableEq I] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    {M : ∀ i, Matrix (A i) (B i) ℂ} {a : I → ℝ} (h : ∀ i, Op (M i) (a i)) :
    Op (Matrix.of (fun (x : ∀ i, A i) (y : ∀ i, B i) => ∏ i, M i (x i) (y i))) (∏ i, a i) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n IH =>
    rcases isEmpty_or_nonempty I with e|hne
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine Op.of_sq zero_le_one fun v => ?_
      simp [eu_sq, Matrix.mulVec, dotProduct]
    · obtain ⟨i⟩ := hne
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← ‹Fintype.card I = n›]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      have k := IH _ lt (A := fun j => A j.val) (B := fun j => B j.val)
        (fun j : {j // j ≠ i} => h j) rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne a i]
      convert ((h i).kronecker k).reindex (Equiv.piSplitAt i A) (Equiv.piSplitAt i B) using 1
      ext x y
      exact Fintype.prod_eq_mul_prod_subtype_ne (fun j => M j (x j) (y j)) i
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Plane ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open Filter
theorem fence_plane {K} [Field K] [NumberField K] (H : Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → Plane), FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨S, _, _, f, g, _, eg⟩ := Tropical.finite_sites _ L.finite_supp
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  filter_upwards [fail] with n h
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := h t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz
theorem height_of_fence (K : Subfield ℂ) [NumberField K]
    (H : Price K Plane) (p : Flat.Profile)
    (match_price : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (v : X → K),
      p.ρ L (K.subtype ∘ v) = H.ρ (Raw.of L v).obj)
    (fence : FiniteObstruction K Plane H) : ThermalPrice.Height K p := by
  intro X tX ne L v hn hv a b δ hd ha fail
  have ice : ThermalPrice.ice p L (K.subtype ∘ v) = H (Raw.of L v).obj * Real.log 2 := by
    rw [ThermalPrice.ice, match_price, H.ρ_of (mt Raw.obj_zero.mp hn),
      Real.log_rpow (by norm_num)]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (t : LocalIndex K) : ℝ := t.elim b a / Real.log 2
  have hu : tax u < 0 := by
    rw [tax_neg_iff]
    simp only [u, Option.elim, ← add_div, ← Finset.sum_div]
    exact div_neg_of_neg_of_pos ha hp
  apply fence L v hn hv u hu (δ / Real.log 2) (div_pos hd hp)
  filter_upwards [fail] with n h
  have cheap (e : (Fin n → X) → K)
      (he : p.ρ (L.pow n) (K.subtype ∘ (tpow v n - e)) ≤
        Real.exp (n * (ThermalPrice.ice p L (K.subtype ∘ v) - δ))) :
      AtMost H (Raw.of (L.pow n) (tpow v n - e)).obj
        (n * (H (Raw.of L v).obj - δ / Real.log 2)) := by
    intro nz
    rw [match_price, H.ρ_of nz, ice, Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 2), Real.exp_le_exp] at he
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc (n:ℝ), sub_mul, div_mul_cancel₀ δ hp.ne']
  have conv (t) : 2 ^ (n * u t) = Real.exp (n * t.elim b a) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm, mul_comm (Real.log 2),
      div_mul_cancel₀ _ hp.ne']
  intro t
  cases t with
  | none =>
    obtain ⟨e, he, k, d, odd, sz, hi⟩ := h.2
    refine ⟨e, fun i => ⟨-k, ?_, d, odd, hi i⟩, cheap e he⟩
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
    rw [conv, Real.rpow_intCast]
    exact sz
  | some σ =>
    obtain ⟨e, he, sz⟩ := h.1 σ
    refine ⟨e, ?_, cheap e he⟩
    rw [LocalBound, conv]
    exact (ThermalPrice.eu_sq (σ ∘ e)).symm.trans_le
      (pow_le_pow_left₀ (ThermalPrice.eu_nonneg _) sz 2)
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.FiniteGeneration ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Multiplicative
variable {M : Type*} [CommMonoid M]
def cut (w : M →* Multiplicative ℤ) (P : Submonoid M) : Submonoid M where
  carrier := {x ∈ P | 0 ≤ toAdd (w x)}
  one_mem' := ⟨P.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨P.mul_mem hx hy, by rw [map_mul, toAdd_mul]; exact add_nonneg h k⟩
theorem fg_cut (w : M →* Multiplicative ℤ) {P : Submonoid M} (hP : P.FG) :
    (cut w P).FG := by
  obtain ⟨s, rfl⟩ := hP
  let G := Multiplicative (Option s → ℕ)
  have : WellQuasiOrderedLE G := inferInstanceAs (WellQuasiOrderedLE (Option s → ℕ))
  let eval : G →* M :=
    { toFun := fun x => ∏ a : s, (a:M) ^ (toAdd x (some a))
      map_one' := by simp [G]
      map_mul' := by
        intro x y
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => pow_add .. }
  let balance : G →* Multiplicative ℤ :=
    { toFun := fun x => ofAdd (toAdd x none)
      map_one' := rfl
      map_mul' := by
        intro x y
        exact congrArg ofAdd (Int.natCast_add ..) }
  suffices cut w (Submonoid.closure s) =
      Submonoid.map eval ((w.comp eval).eqLocusM balance) by
    rw [this]
    exact (Submonoid.fg_eqLocusM ..).map _
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨n, _, hn⟩ := Submonoid.mem_closure_finset.mp hx
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw
    let v : G := ofAdd (fun i => i.elim a (fun j => n j))
    have eq : eval v = x := (s.prod_attach (fun i => i ^ n i)).trans hn
    refine ⟨v, ?_, eq⟩
    change w (eval v) = ofAdd (a:ℤ)
    rw [eq, ← ha]
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Submonoid.prod_mem _ fun a _ => pow_mem
      (Submonoid.subset_closure a.property) _, ?_⟩
    change w (eval v) = balance v at hv
    rw [hv]
    exact Int.natCast_nonneg _
variable {A : Type*}
structure Batch (P : M → Set A → ℝ → Prop) : Prop where
  mono {x s t b c} : P x s b → s ⊆ t → b ≤ c → P x t c
  one : P 1 ∅ 0
  mul {s x y b c} : P x s b → P y s c → P (x*y) s (b+c)
namespace Batch
variable {P : M → Set A → ℝ → Prop} (h : Batch P)
include h
theorem pow {x s b} (hx : P x s b) (n : ℕ) :
    P (x ^ n) s (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact h.mono h.one (Set.empty_subset s) le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul ih hx
theorem allpowers {x : M} {s : Set A} {b : ℝ} {d : ℕ}
    (hx : P x s b) (hd : 0 < d) (hfree : P (x^d) s 0) :
    ∃ c : ℝ, ∀ n : ℕ, P (x^n) s c := by
  refine ⟨d * max 0 b, fun n => ?_⟩
  rw [← Nat.mod_add_div n d, pow_add, pow_mul]
  refine h.mono (h.mul (h.pow hx _) (h.pow hfree _)) Set.Subset.rfl ?_
  rw [mul_zero, add_zero]
  exact mul_le_mul_of_nonneg (Nat.cast_le.mpr (Nat.mod_lt n hd).le)
    (le_max_right _ _) (Nat.cast_nonneg _) (le_max_left _ _)
private theorem uniformly_finset
    (U : Finset M)
    (g : ∀ x ∈ U,
      ∃ (s : Set A) (_ : s.Finite) (b : ℝ), ∀ n : ℕ, P (x^n) s b) :
    ∃ (s : Set A) (_ : s.Finite) (b : ℝ),
      ∀ x ∈ Submonoid.closure (U : Set M), P x s b := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Submonoid.closure_empty]
    refine ⟨∅, Set.finite_empty, 0, ?_⟩
    rintro _ rfl
    exact h.one
  | insert x s hx ih =>
    obtain ⟨u, hu, b, p⟩ := g x (Finset.mem_insert_self ..)
    obtain ⟨v, hv, c, q⟩ := ih fun y hy => g y (Finset.mem_insert_of_mem hy)
    refine ⟨u ∪ v, hu.union hv, b+c, fun a ha => ?_⟩
    obtain ⟨n, _, rfl⟩ := Submonoid.mem_closure_finset.mp ha
    rw [Finset.prod_insert hx]
    exact h.mul (h.mono (p _) Set.subset_union_left le_rfl)
      (h.mono (q _ (Submonoid.prod_mem _ fun y hy =>
        pow_mem (Submonoid.subset_closure hy) _)) Set.subset_union_right le_rfl)
theorem uniformly {U : Set M} (hf : U.Finite)
    (single : ∀ x ∈ U, ∃ (s : Set A) (_ : s.Finite) (b : ℝ), P x s b)
    (large : ∀ x ∈ U, ∃ (s : Set A) (_ : s.Finite) (n : ℕ), 0 < n ∧ P (x^n) s 0) :
    ∃ (s : Set A) (_ : s.Finite) (b : ℝ), ∀ x ∈ Submonoid.closure U, P x s b := by
  rw [← hf.coe_toFinset]
  refine h.uniformly_finset _ fun x hx => ?_
  have hx' : x ∈ U := hf.mem_toFinset.mp hx
  obtain ⟨s, hs, b, p⟩ := single x hx'
  obtain ⟨t, ht, n, hn, q⟩ := large x hx'
  exact ⟨s ∪ t, hs.union ht,
    h.allpowers (h.mono p Set.subset_union_left le_rfl) hn
      (h.mono q Set.subset_union_right le_rfl)⟩
end Batch
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Weights ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative
abbrev GradedTensor (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ
variable {K S : Type} [Field K] {I : Type*}
abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : GradedTensor K S :=
  ((ofAdd n, x), ofAdd j)
def WeightedPrices.bank (P : WeightedPrices K S I) (b : I → ℝ) : Submonoid (GradedTensor K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1 * b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_, fun _ => rfl⟩
    change P.price i 1 + _ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n, x⟩, j⟩ ⟨⟨m, y⟩, k⟩ ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, Nat.cast_add]
      linarith only [h i, g i, (P.price i).mul_le x y]
    · change toAdd (n*m) = 0 → x * y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a, b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)
def issues (M : Submonoid (GradedTensor K S)) (n : ℕ) : WeightTest K S :=
  fun x j => issue n x j ∈ M
variable [NumberField K]
private def reserve (P : WeightedPrices K S I) (b : I → ℝ)
    (s : Set (GradedTensor K S)) : Submonoid (GradedTensor K S) :=
  Submonoid.closure (s ∩ P.bank b)
private def Cashable (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : Set (GradedTensor K S)) (c : ℝ) : Prop :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a + (n*δ+c)) (n*δ+c) (issues (reserve P b s) n)
private lemma batch (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact HasSpanBound.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add,
      add_mul] at *
    rw [add_add_add_comm (_*δ), add_add_add_comm (_*a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)
variable {P : WeightedPrices K S I} {b : I → ℝ} {a δ : ℝ}
private lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ}
    (hn : 0 < n)
    (h : HasSpanBound x (n*a + e) e (P.within (fun i => n * b i)))
    (le : e ≤ n*δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (GradedTensor K S) in atTop,
      HasSpanBound x (n*a + e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩
theorem stock [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (hd : 0 < δ) :
    ∃ M : Submonoid (GradedTensor K S), M.FG ∧ M ≤ P.bank b ∧
      ∃ c : ℝ, ∀ n, ∀ x ∈ Words A n,
        HasSpanBound x (n*a + (n*δ+c)) (n*δ+c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s, fs, c, g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c, fun n x hx => g (ofAdd n, x) (words_iff.mp hx)⟩
    have f := fs.inter_of_left (P.bank b)
    exact ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    obtain ⟨c, h⟩ := (hb n x hx).liquid
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s, fs, c, g⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    change 0 < n at hn
    obtain ⟨m, hm, h⟩ := (hb n x hx).liquid_pow
      (by positivity : (0:ℝ) < n*δ)
    simp only [← mul_assoc (m:ℝ), ← Nat.cast_mul] at h
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul, add_zero]; exact le_of_eq (by ring))
    refine ⟨s, fs, m, hm, ?_⟩
    have eq : (ofAdd n, x)^m = (ofAdd (m*n), x^m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g
omit [NumberField K] in
theorem withdraw {M : Submonoid (GradedTensor K S)}
    (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : GradedTensor K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs⟩ := fg_cut w fg
  let B : Alpha K S := (fun t => (toAdd t.1.1, t.1.2)) '' (s : Set (GradedTensor K S))
  have good (t) (ht : t ∈ (s : Set (GradedTensor K S))) :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h : t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1, h.2⟩
  refine ⟨B, s.finite_toSet.image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz, hz]; exact word_one
        · exact word_single ⟨t, ht, rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h,hj⟩
theorem redeem [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (room : a + ε/2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c*n) (ε/2*n) (r.obj ^ n) →
        DualBound (Words B n) (c*n) (ε*n) (r.obj ^ n) := by
  have hd : 0 < ε/8 := by positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n*(ε/8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d), large (d + bits (LocalIndex K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, bits_nonneg (LocalIndex K)]
  · linarith only [h2, bits_nonneg (LocalIndex K)]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.UniformBounds ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S T : Type} [Field K] [NumberField K] {I : Type*}
open Filter
open scoped Pointwise
def UniformBound (P : WeightedPrices K S I) (U : Set (Obj K S)) (a : ℝ) (b : I → ℝ) : Prop :=
  ∀ x ∈ U, PowerBound P x a b
namespace UniformBound
variable {P : WeightedPrices K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}
lemma singleton {x : Obj K S} (h : PowerBound P x a b) : UniformBound P {x} a b := by
  rintro _ rfl
  exact h
lemma mono (h : UniformBound P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    UniformBound P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb
lemma mul (h : UniformBound P U a b) (k : UniformBound P V a' b') :
    UniformBound P (U*V) (a+a') (fun i => b i + b' i) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul (k _ hy)
lemma pow (h : UniformBound P U a b) (n : ℕ) :
    UniformBound P (U^n) (n*a) (fun i => n * b i) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact singleton PowerBound.one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h
private lemma pad {x : Obj K S} {J : ℕ}
    (hj : 0 < J) (h : UniformBound P U (J*a) (fun i => J * b i))
    (buy : AsymptoticSpan (x^J) U) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧
      (∀ n y, (n,y) ∈ A → PowerBound P y (n*a) (fun i => n * b i)) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J*n)) (c*(J*n : ℕ)) (ε*(J*n : ℕ)) (x^(J*n)) := by
  obtain ⟨B, fb, hb, yes⟩ := buy (c*J) (ε*J) (by positivity)
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  · rintro n y ⟨⟨m,z⟩, hz, e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨w, hw, rel⟩ := hb hz
    simp only [Nat.mul_comm J, Nat.cast_mul, mul_assoc]
    exact (h.pow m w hw).res rel
  · intro n t
    rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    exact t.mono (words_pad hj) le_rfl le_rfl
end UniformBound
theorem engine [Laws] [Finite S] [Nonempty S]
    (x : Obj K S) (V : Set (Obj K S)) (b : Price K S → ℝ)
    (live : Live V) (finite : ∀ n : ℕ, (V^n).Finite)
    (budget : ∀ i, ∃ y ∈ V, b i ≤ i y)
    (finance : ∀ a : ℝ,
      ∃ (J : ℕ) (_ : 0 < J),
      ∃ (T : Type) (_ : Finite T) (f : S → T) (_ : Function.Injective f),
      ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ i, (P.price i).pull f = i),
      ∃ (U : Set (Obj K T)), UniformBound P U (J*a) (fun i => J * b i) ∧
        AsymptoticSpan ((Obj.map f x)^J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply Laws.splice _ _ live
  intro c hc ε he
  let a := -(ε/2 + c + 2 * bits r.X)
  obtain ⟨J, hj, T, _, f, hf, P, ext, U, fund, buy⟩ := finance a
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c (half_pos he)
  have room : a + ε/2 + c + 2 * bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa hb (r.map f) hc he room
  refine ⟨J, hj, B.pre f, Alpha.finite_pre fb hg, fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (finite m) (live.pow m) (fun i => ?_)
    obtain ⟨z, hz, low⟩ := budget i
    have hi : i y ≤ m * b i :=
      (congrArg (fun q : Price K S => q y) (ext i)).symm.trans_le
        (cheap m (Obj.map f y) hy i)
    exact ⟨z^m, Set.pow_mem_pow hz, hi.trans (by rw [i.pow]; gcongr)⟩
  · have tend : Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
    filter_upwards [tickets, tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Comparison ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Pointwise Classical
variable {K S : Type} [Field K] [NumberField K]
def PriceComparison (lo hi : Price K S → ℝ) : Prop :=
  ∀ a : ℝ,
    ∃ (J : ℕ) (_ : 0 < J),
    ∃ (T : Type) (_ : Finite T) (i : S → T) (_ : Function.Injective i),
    ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ p, (P.price p).pull i = p),
    ∃ U : Menu K T, UniformBound P U (J*a) (fun p => J * hi p) ∧
      ∀ q : Price K T, J * lo (q.pull i) ≤ q.pay U
def Finance (D Y : Menu K S) : Prop :=
  PriceComparison (fun p => p.pay D) (fun p => p.pay Y)
universe u
theorem crude (d : Menu K S) :
    ∃ a, ∀ {T} {I : Type u} (P : WeightedPrices K T I) (i : S → T),
      UniformBound P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => PowerBound.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (h ⟨x,hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)
namespace Finance
variable {D Y : Menu K S}
lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D^n) (Y^n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a/n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U^n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)
lemma credit (s : Menu K S)
    (h : PriceComparison (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a-b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s)^J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]
lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s*D) (s*Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h
variable [Laws]
lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
    exact ⟨y, hy, eq.le⟩
  · intro a
    obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h a
    have : Nonempty T := Nonempty.map i inferInstance
    refine ⟨J, hj, T, ft, i, hi, P, ext, U, fund,
      buy_of_prices _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
    refine ⟨y, hy, le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)
lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel
end Finance
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Boundary ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open TensorPrice
open Filter Topology
variable {K S : Type} [Field K]
private lemma separate_of_lt {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (x : Menu K S) (lt : p.pay x < q.pay x) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right pos).mpr lt)
  let a : ℚ≥0 := ⟨r, by
    exact_mod_cast (div_nonneg (p.pay_nonneg _) pos.le).trans hr.le⟩
  have ad : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [show (r:ℝ) = (a:ℝ) by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  refine ⟨x^a.den, base^a.num, ?_, ?_⟩
  · rwa [p.pay_pow, p.pay_pow, mul_comm]
  · rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ (q.pay x)]
private lemma separate {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (ne : p ≠ q) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Price.ext_pay ne)
  rcases lt_or_gt_of_ne hx with lt|gt
  · exact separate_of_lt base same pos x lt
  obtain ⟨y, z, h, g⟩ := separate_of_lt base same.symm (pos.trans_eq same) x gt
  exact ⟨z, y, g, h⟩
theorem penalty (p : Price K S) (base : Menu K S) (pos : 0 < p.pay base)
    {R : Set (Price K S)} (compact : IsCompact R)
    (norm : ∀ q ∈ R, q.pay base = p.pay base)
    (away : p ∉ R)
    {f : Price K S → ℝ} (cont : Continuous f) :
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on (p:=fun s =>
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ s, f q ≤ q.pay y - q.pay x) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, rfl, fun _ => le_rfl, by simp⟩
  · rintro s t le ⟨x,y,h,g,k⟩
    exact ⟨x,y,h,g, fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x,y,h,g,k⟩ ⟨x',y',h',g',k'⟩
    refine ⟨x*x', y*y', by simp [h,h'], fun q => ?_, fun q hq => ?_⟩
    · rw [q.pay_mul, q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul, q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq, g' q]
      · linarith only [k' _ hq, g q]
  · intro q hq
    obtain ⟨y,x,h,g⟩ := separate base (norm q hq).symm pos (by rintro rfl; contradiction)
    obtain ⟨n, hn⟩ := exists_nat_gt (f q / (q.pay y - q.pay x))
    rw [div_lt_iff₀ (by exact sub_pos.mpr g), mul_sub] at hn
    let z := x^n ⊔ y^n
    have loc : f q < q.pay z - q.pay (x^n) := by
      simp only [z, q.pay_sup, q.pay_pow]
      exact hn.trans_le (sub_le_sub (le_max_right ..) le_rfl)
    refine ⟨{q | f q < q.pay z - q.pay (x^n)}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont ((Price.pay_continuous z).sub
          (Price.pay_continuous (x^n)))).mem_nhds loc),
      x^n, z, ?_, fun q => q.pay_mono le_sup_left, fun _ e => le_of_lt e⟩
    simp only [z, p.pay_sup, p.pay_pow]
    exact (max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))).symm
variable [Finite S]
private def ruler : Menu K S :=
  Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)
private lemma ruler_pay (p : Price K S) : p.pay ruler = p.width id :=
  p.pay_single _
private lemma width_cont : Continuous (fun p : Price K S => p.width id) :=
  Price.continuous_eval _
def BoundaryBound (U : Set (Price K S)) (γ R : ℝ) (D C Y : Menu K S) (q : Price K S) : Prop :=
  (∃ (t : ℝ) (ht : 0 < t), q.scale t ht.le ∈ U ∧
    t * q.pay D ≤ t * q.pay C + (γ - 1) ∧
    t * q.pay C + (γ - 10) ≤ t * q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y)
namespace BoundaryBound
variable {p : Price K S} {U : Set (Price K S)} {γ R : ℝ} {D C Y : Menu K S}
lemma unscale {t : ℝ} (ht : 0 < t) (h : BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u, hu, mem, d, y⟩ | ⟨d,y⟩
  · left
    have eq : p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      apply Price.ext; intro _; simp [mul_assoc]
    refine ⟨u*t, mul_pos hu ht, by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale, mul_assoc] using d
    · simpa only [Price.pay_scale, mul_assoc] using y
  · right
    simp only [Price.pay_scale, Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d, (mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add, mul_left_comm t R]
variable [Laws]
lemma all {w : ℝ} (hw : 0 < w) (h : ∀ q : Price K S, q.width id = w → BoundaryBound U γ R D C Y q)
    (p : Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero : p = 0 := by
      apply Price.ext; intro x
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r, rfl⟩ := x.exists_rep
      exact (Laws.cost p r id (by simp)).trans (by rw [← he, zero_mul])
    right
    rw [← he, zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']))
end BoundaryBound
private lemma compact_slice [Laws] (w : ℝ) :
    IsCompact {p : Price K S | p.width id = w} :=
  (Laws.compact (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (Laws.d_width p id a b).trans (le_of_eq hp))
omit [Finite S] in
private lemma seed_coupon (p : Price K S) {γ : ℝ} (hg : 0 ≤ γ)
    {a b : S} (one : p.d a b = 1) :
    ∃ d c y : Menu K S, p.pay y < p.pay d ∧
      p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor : p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1), A^4, A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨lt_add_one _, by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩
theorem coupons [Laws] (p : Price K S) {a b : S} (one : p.d a b = 1)
    {U : Set (Price K S)} (mem : U ∈ 𝓝 p)
    {γ : ℝ} (hg : 0 ≤ γ) (R : ℝ) :
    ∃ D C Y : Menu K S, p.pay Y < p.pay D ∧ ∀ q, BoundaryBound U γ R D C Y q := by
  have pos : 0 < p.width id :=
    (lt_of_lt_of_eq zero_lt_one one.symm).trans_le (Laws.d_width p id a b)
  obtain ⟨d,c,y, gap, hd, hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c + (γ - 1) ∧ q.pay c + (γ - 10) < q.pay y}
  have near_mem : near ∈ 𝓝 p := by
    refine inter_mem mem (inter_mem ?_ ?_)
    · exact (isOpen_lt (Price.pay_continuous d)
        ((Price.pay_continuous c).add continuous_const)).mem_nhds hd
    · exact (isOpen_lt ((Price.pay_continuous c).add continuous_const)
        (Price.pay_continuous y)).mem_nhds hy
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp near_mem
  have cont : Continuous (fun q : Price K S =>
      max (q.pay d - q.pay c) (q.pay c + R*q.width id - q.pay y)) :=
    ((Price.pay_continuous d).sub (Price.pay_continuous c)).max
      (((Price.pay_continuous c).add (continuous_const.mul width_cont)).sub
        (Price.pay_continuous y))
  obtain ⟨x,z, eq, mono, big⟩ := penalty p ruler (by rwa [ruler_pay])
    ((compact_slice (p.width id)).diff opn)
    (fun _ h => by rw [ruler_pay, ruler_pay]; exact h.1) (fun h => h.2 pin) cont
  refine ⟨d*x*x, c*x*z, y*z*z, ?_, BoundaryBound.all pos (fun q norm => ?_)⟩
  · simp only [p.pay_mul, eq]
    linarith only [gap]
  · by_cases h : q ∈ N
    · obtain ⟨mem, low, high⟩ := sub h
      left
      have e : q.scale 1 zero_le_one = q := by apply Price.ext; intro _; simp
      refine ⟨1, zero_lt_one, by rwa [e], ?_, ?_⟩
      · simp only [q.pay_mul, one_mul]
        linarith only [low, mono q]
      · simp only [q.pay_mul, one_mul]
        linarith only [high, mono q]
    · obtain ⟨low, high⟩ := max_le_iff.mp (big q ⟨norm,h⟩)
      right
      simp only [q.pay_mul]
      exact ⟨by linarith only [low], by linarith only [high]⟩
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Amplification ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice Cube
open scoped Classical
variable {K S B : Type} [Field K]
private lemma bond_sparse [NumberField K] (r : Raw K S)
    (ind : ∀ x, r.val x = 0 ∨ r.val x = 1) {n : ℕ}
    (sp : (Function.support r.val).ncard ≤ 2 ^ n)
    {I : Type*} (P : WeightedPrices K S I) :
    PowerBound P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid : IntegralEntries r.val := by
    intro x
    rcases ind x with h | h
    · rw [h]; exact isIntegral_zero
    · rw [h]; exact isIntegral_one
  refine PowerBound.of_fits (L:=r.lay) solid ?_
  intro t
  cases t with
  | none =>
    exact fun x => (DyadicBound.of_int (solid x)).mono (by positivity)
  | some σ =>
    rw [Set.ncard_eq_toFinset_card] at sp
    let s := (Function.support r.val).toFinite.toFinset
    calc
      ∑ x, ‖σ (r.val x)‖ ^ 2
        = ∑ x ∈ s, ‖σ (r.val x)‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
          intro x _ hx
          simp [s] at hx
          simp [hx]
      _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
        rcases ind x with h|h <;> simp [h])
      _ ≤ (2:ℝ) ^ (n:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast]
        exact_mod_cast sp
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))
private def grid (d : Device K S B) (z : Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i, d.place i z
private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz
private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) :
    grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)
private lemma grid_price (d : Device K S B) {z : Obj K S} (hz : z ≠ 0)
    (q : Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i, q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live),
    q.prod _ _ (fun i _ => placed hz i)]
section Square
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B}
  {D C Y : Menu K w.B}
private lemma lower (h : Good w s z L d) (hz : z ≠ 0)
    (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz, q.scale_apply] at g
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)
private lemma rates {I : Type} [Fintype I] {N J : ℕ}
    (card : Fintype.card I = N*J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t)
    {e : I → ℝ} (he : (∑ i, e i) ≤ (N:ℝ)*J)
    (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N:ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N:ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0:ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J))) := by gcongr
    _ = _ := by
      rw [show (N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
          2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J)) =
          t⁻¹ * ((N:ℝ) * (N:ℝ)⁻¹ * (J * (x - 18))) by ring,
        mul_inv_cancel₀ np.ne', one_mul, mul_inv_cancel_left₀ ht.ne']
private lemma upper (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp : (0:ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
    let q := q'.pull (Sum.map f id)
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N:ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N:ℝ)⁻¹ * e i), ?_, by positivity, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      rw [ext]
      apply Price.ext; intro _
      rw [Price.scale_apply, Price.scale_apply, inv_mul_cancel_left₀ ht.ne']
    dsimp only
    constructor
    · intro i x hx
      change t⁻¹ * q (d.place i x) ≤ _
      rw [← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr (low i x hx))
        (by positivity)
    · change t⁻¹ * q d.scaffold.obj + _ ≤ _
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add, mul_inv_cancel_left₀ ht.ne']
      refine (add_le_add sp (rates d.card d.Npos ht he _)).trans ?_
      rw [← mul_add, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
  · obtain ⟨q', ext, sp, low⟩ := h.rough f p
    refine ⟨q', 0, (fun _ => 0), ext, le_rfl, ?_⟩
    dsimp only
    refine ⟨fun i x _ => by rw [low, zero_mul, add_zero], ?_⟩
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Price.width_pull, Function.comp_id] at yield
    refine sp.trans ?_
    rw [mul_comm (w.C:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
end Square
variable [NumberField K]
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {D C Y : Menu K w.B}
private lemma grid_finance (sale : PriceDefect (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (w.β + H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  apply Finance.credit (Menu.map f C)
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C:ℝ) - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C:ℝ) - d.N ≤ a :=
    sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using
    fun p => upper h f p (off (p.pull f))
  let P : WeightedPrices K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope),
      fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live : Obj.map F (grid d sale.tile) ≠ 0 := by
    simpa using grid_live d sale.live
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P, ext,
    Menu.single _ live, UniformBound.singleton ?_, fun q' => ?_⟩
  · have tiles (i : d.Tile) :
        PowerBound P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      apply sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl)
      intro p x hx
      rw [← Obj.map_map]
      exact track p i x hx
    have scaf : PowerBound P (Obj.map F d.scaffold.obj) ↑(w.C * d.J : ℕ)
        (fun p => (P.price p) (Obj.map F d.scaffold.obj)) :=
      bond_sparse (d.scaffold.map F) d.indicator h.sparse P
    rw [grid, map_mul, map_prod]
    refine (scaf.mul (PowerBound.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ (fun p => ?_)
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact hi p
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull]
    have eq : (q'.pull Sum.inl).pull f = (q'.pull F).pull Sum.inl := by
      rw [← q'.pull_comp, ← q'.pull_comp]
      rfl
    rw [eq]
    exact lower h sale.live (q'.pull F) (off _)
theorem fence_square [Laws] (H : Price K Plane) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Plane) :
    FiniteObstruction K S (H.pull s) := by
  apply fence_of_no_discount
  intro sale
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
theorem HeightObstruction.of_estimates : TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence Tensor
variable {K : Type} [Field K] [NumberField K]
def ArchOnly (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∃ E Z, tpow T n = E + Z ∧
        (∀ w, archEu w E ≤ Real.exp (-n)) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Mask ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
namespace Cap
lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp
  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]
structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p
namespace Code
abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)
variable {k m : ℕ}
def entry (x : Vec k m) (i : Fin k) : ℤ := x i
lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega
def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))
def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))
def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))
lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp
lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp
lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]
  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)
end Code
theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le
  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
structure Reso where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  L : Layout Plane X
  T : X → ℂ
instance (A : Reso) : Fintype A.X := A.fin
instance (A : Reso) : Nonempty A.X := A.ne
namespace Reso
variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]
def mul (A B : Reso) : Reso where
  X := A.X × B.X
  L := A.L.prod B.L
  T := tmul A.T B.T
def pi (f : J → Reso) : Reso where
  X := ∀ i, (f i).X
  L := Layout.pi (fun i => (f i).L)
  T := tpi (fun i => (f i).T)
abbrev pow (A : Reso) (n : ℕ) := pi fun _ : Fin n => A
def price (v : Profile) (A : Reso) := v.ρ A.L A.T
abbrev ints := (Int.castRingHom ℂ).range
structure Relay (A B : Reso) (p b : ℝ) where
  k : A.X × B.X → ℂ
  int (z) : k z ∈ ints
  budget : TP (A.L.prod B.L) k p
  amp (x) : ∑ y, ‖k (x, y)‖ ≤ 2 ^ b
  send (y) : ∑ x, A.T x * k (x, y) = B.T y
abbrev Gives (A B : Reso) (p b : ℝ) := Nonempty (Relay A B p b)
namespace Gives
lemma mono (h : A.Gives B p b) (hp : p ≤ q) (hb : b ≤ c) : A.Gives B q c :=
  ⟨⟨_, h.some.int, h.some.budget.mono hp, fun x => (h.some.amp x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb), h.some.send⟩⟩
lemma push (h : Push A.L A.T B.L B.T) : A.Gives B 0 0 := by
  obtain ⟨f, hf, e⟩ := h.formula
  refine ⟨⟨_, ?_, (Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
    ?_, fun y => (e y).symm⟩⟩
  · intro z; split <;> simp
  · intro x; simp [apply_ite norm]
lemma equiv (e : A.X ≃ B.X) (he : A.L.Local B.L e) (eq : ∀ x, A.T x = B.T (e x)) :
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  ⟨push ⟨e, he, fun g => Fintype.sum_equiv e _ _ (fun x => by rw [eq])⟩,
   push ⟨e.symm, he.symm, fun g => Fintype.sum_equiv e.symm _ _ (fun y => by rw [eq (e.symm y), e.apply_symm_apply])⟩⟩
lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩
lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)
lemma sum_amp (r : Relay A B p b) (f : A.X → ℂ) :
    ∑ y, ‖∑ x, f x * r.k (x, y)‖ ≤ (∑ x, ‖f x‖) * 2 ^ b := by
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)
lemma trans (h : A.Gives B p b) (g : B.Gives C q c) :
    A.Gives C (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  refine ⟨⟨fun z => ∑ y, r.k (z.1, y) * s.k (y, z.2), fun z => sum_mem fun _ _ =>
    mul_mem (r.int _) (s.int _), ?_, fun x => ?_, fun z => ?_⟩⟩
  · have he : ((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
        (fun x => ((x.1.1, x.2), x.2, x.1.2)) :=
      fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.2, e.1.2⟩
    exact ((r.budget.tmul s.budget).pull he).contract
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (sum_amp s (fun y => r.k (x, y))).trans
      (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, r.send, s.send]
lemma pre (h : B.Gives C p b) (g : A.Gives B 0 0) : A.Gives C p b := by
  simpa using g.trans h
lemma post (h : A.Gives B p b) (g : B.Gives C 0 0) : A.Gives C p b := by
  simpa using h.trans g
lemma mul {D : Reso} (h : A.Gives B p b) (g : C.Gives D q c) :
    (A.mul C).Gives (B.mul D) (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  have he : ((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
      (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩
  unfold Reso.mul
  refine ⟨⟨_, fun _ => mul_mem (r.int _) (s.int _), (r.budget.tmul s.budget).pull he,
    fun x => ?_, fun z => ?_⟩⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
  · simp only [Fintype.sum_prod_type, tmul_apply, ← r.send, ← s.send]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)
lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _
lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)
lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)
lemma fold_pi (f : J → Reso) (n : ℕ) :
    let A := (Reso.pi f).pow n
    let B := Reso.pi (fun i => (f i).pow n)
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  equiv (Equiv.piComm _) (fun _ _ _ e i j => e j i) (fun x =>
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (f i).T (x j i)))
end Gives
def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p
def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)
lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T
lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  v.pow A.L A.T n
lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩
lemma Done.pi {f : J → Reso} {P : J → ℝ} (h : ∀ i, (f i).Done (P i)) :
    (Reso.pi f).Done (∑ i, P i) := by
  refine ⟨IsTarget.pi (fun i => (h i).1), fun v hv => ?_⟩
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (f i).L) (fun i => (f i).T)).trans
    (Finset.prod_congr rfl (fun i _ => (h i).2 v hv))
namespace Ready
lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩
lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩
lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩
lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
lemma pi {f : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Ready (P i) (S i)) :
    (Reso.pi f).Ready (∑ i, P i) (∑ i, S i) := by
  intro ε he
  let δ := ε / (Fintype.card J + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g Q hg e using fun i => h i δ hd
  refine ⟨_, _, Done.pi hg, ?_⟩
  filter_upwards [eventually_all.mpr e] with n hn
  refine (((Gives.pi hn).pre (Gives.fold_pi f n).1).post (Gives.fold_pi g n).2).mono ?_
    (by rw [Finset.sum_mul])
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hm : δ * (Fintype.card J + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, hm]) (Nat.cast_nonneg _)
end Ready
lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht
lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]
end Reso
open Reso
namespace Cap
def label (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := s → I
  L := sh s I
  T := shared _ _ _
def edge (a b : Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := I × I
  L := Layout.wire a b I
  T := wire I ℂ
lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩
variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]
lemma label_fold (s : Finset Plane) (n : ℕ) :
    let A := label s (Fin n → I)
    let B := (label s I).pow n
    A.Gives B 0 0 ∧ B.Gives A 0 0 := by
  refine Gives.equiv (Equiv.piComm _)
    (fun _ _ _ h i j t => congrFun (h j t) i) ?_
  intro x
  simp [label, pow, Reso.pi, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma edge_fold (a b : Plane) (n : ℕ) :
    (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0 := by
  refine (Gives.equiv (B := edge a b (Fin n → I)) (A := (edge a b I).pow n)
    (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e, fun e => funext fun i => (h i).2 e⟩) ?_).2
  simp [edge, pow, Reso.pi, wire, Finset.prod_boole, funext_iff]
  exact fun _ => if_congr Iff.rfl rfl rfl
variable {I}
lemma graft {A B : Reso} {p : ℝ} (d : B.X → A.X) (hd : B.L.Local A.L d)
    (g : B.X → I) (hin : ∀ y z, d y = d z → g y = g z → y = z) (m : B.X → Prop)
    (hm : TP B.L (fun y => if m y then 1 else 0) p)
    (h : ∀ y, A.T (d y) * (if m y then 1 else 0) = B.T y) : A.Gives B p (bits I) := by
  refine ⟨⟨fun z => (if d z.2 = z.1 then 1 else 0) * if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro z; split <;> split <;> simp
  · rw [← zero_add p]
    exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
      (hm.pull (A.L.local_snd B.L))
  · intro x
    simp only [apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      rpow_bits]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
      (fun y hy z hz => hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
  · intro y
    simpa using h y
lemma insert_gives (ha : a ∈ s) (hb : b ∈ s) {p : ℝ}
    (m : Mask a b c I p) :
    (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3 * bits I) := by
  let t := insert c s
  let j (x : s) : t := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, ha⟩
  let ib : s := ⟨b, hb⟩
  let ic : t := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : t) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  rw [show 3 * bits I = bits (I × I × I) by rw [bits_prod, bits_prod]; ring]
  refine graft (fun z i => z.1 (j i)) (fun _ _ _ h i => h.1 (j i))
    (fun z => (z.1 ic, z.2)) ?_
    (fun z => m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
    (m.tp (fun _ _ h => h.1 (j ia) rfl) (fun _ _ h => h.2.1 rfl)
      (fun _ _ h => h.1 (j ib) rfl) (fun _ _ h => h.2.2 rfl)
      (fun _ _ h => h.1 ic rfl)) ?_
  · intro y z hd hg
    refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
    rcases sites w with rfl|⟨x, rfl⟩
    · exact (Prod.mk.inj hg).1
    · exact congrFun hd x
  rintro ⟨y, u, v⟩
  simp only [label, Reso.mul, edge, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩
variable (I)
lemma Step.relay (h : Step s t a b c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
        ((perim3 a b c * bits I + ε) * n) (3 * bits I * n) := by
  filter_upwards [eventually_mask a b c I he] with n hm
  have drop : (label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
    Gives.push (Push.sh_drop h.sub h.ne)
  have post := ((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
  rw [add_zero] at post
  have g := ((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
  exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))
variable {k : ℕ}
lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he
lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]
variable {v : Profile}
lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm
lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]
  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]
lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)
end Cap
theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))
namespace Label
variable (l : Label)
lemma cost_eq : l.cost = width l.S * bits (Fin l.size) := by simp [cost, bits_eq]
abbrev resource := Cap.label l.S (Fin l.size)
lemma coeff (x : l.Index) : l.resource.T x = ↑(l.tensor x) := by
  change shared _ _ ℂ x = ↑(shared _ _ ℤ x)
  unfold shared
  split <;> simp
lemma price {v : Profile} (hv : v.Tight) : l.resource.price v = 2 ^ l.cost := by
  rw [l.cost_eq, ← hv.overhead]
  exact v.sh_eq_exp ..
lemma ready : l.resource.Ready l.cost (10 * bits l.Index) := by
  rw [l.cost_eq]
  exact Cap.ready _ l.nonempty
end Label
namespace Target
variable (t : Target)
def val : t.Index → ℂ := fun x => ↑(t.Y x)
def resource : Reso where
  X := t.Index
  L := t.layout
  T := t.val
lemma resource_eq : t.resource = Reso.pi (fun i => (t.label i).resource) := by
  have eq : t.val = tpi (fun i => (t.label i).resource.T) := by
    funext x
    erw [val, Y, tpi_apply, Int.cast_prod, tpi_apply]
    exact Finset.prod_congr rfl fun i _ => ((t.label i).coeff (x i)).symm
  unfold resource
  rw [eq]
  rfl
theorem ready : t.resource.Ready t.cost (10 * bits t.Index) := by
  rw [resource_eq, bits_pi, Finset.mul_sum]
  exact Ready.pi (fun i => (t.label i).ready)
lemma supp : t.layout.supp ⊆ t.support :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (sh_supp ..).trans (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
theorem price {v : Profile} (hv : v.Tight) :
    v.ρ t.layout t.val = 2 ^ t.cost := by
  change t.resource.price v = _
  rw [resource_eq, cost, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (t.label i).resource.L) (fun i => (t.label i).resource.T)).trans
    (Finset.prod_congr rfl (fun i _ => (t.label i).price hv))
lemma cost_nn {v : Profile} (hv : v.Tight) : 0 ≤ t.cost := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [Label.cost_eq, ← hv.overhead]
  exact mul_nonneg (v.overhead_nn _) (bits_nonneg _)
end Target
namespace Profile
variable (v : Profile) {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
  {s : Finset Plane} {T U : X → ℂ} {p q : ℝ}
lemma bound_add (hL : L.supp ⊆ s) (ht : v.ρ L T ≤ 2 ^ p) (hu : v.ρ L U ≤ 2 ^ p) :
    v.ρ L (T + U) ≤ 2 ^ (p + v.overhead s) := by
  simpa [Fintype.sum_bool] using v.bound_sum hL (T := fun i => cond i T U)
    (fun | true => ht | false => hu)
lemma bound_any (hL : L.supp ⊆ s) (T : X → ℂ) :
    v.ρ L T ≤ 2 ^ (v.overhead s * bits X) := by
  let := Fintype.ofFinite X
  let d (x y : X) := (if x = y then 1 else 0) * T x
  have eq : T = ∑ x, d x := by funext; simp [d]
  rw [eq, ← zero_add (v.overhead s * bits X)]
  refine v.bound_sum hL (fun x => ?_)
  rw [Real.rpow_zero]
  exact v.le_one ((Layout.pure_eq (L.local_const _ x) L.local_id).mul (L.pure_const _))
lemma ftp_add (hw : width s ≤ 3) (hL : L.supp ⊆ s) (ht : FTP L T p) (hu : FTP L U q) :
    FTP L (T + U) (max p q + 3) := by
  refine ftp_iff.mpr fun w h => (w.bound_add hL
    (ht.mono (le_max_left p q) h.test) (hu.mono (le_max_right p q) h.test)).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
end Profile
lemma Target.ftp_any (t : Target) (hw : width t.support ≤ 3) {B : ℝ}
    (hB : bits t.Index ≤ B) (T : t.Index → ℂ) :
    FTP t.layout T (t.cost + 3 * B) := by
  refine Profile.ftp_iff.mpr fun v h => (v.bound_any t.supp T).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_add_of_nonneg_of_le (t.cost_nn h) (mul_le_mul hw hB (bits_nonneg _) (by norm_num)))
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch ===
section
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor
open NumberField
variable {K X Y I : Type} [Field K]
section
variable (v : InfinitePlace K)
lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _
@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]
@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]
lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]
lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl
lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩
lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _
lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _
lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]
lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]
lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]
end
variable [NumberField K]
lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]
lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel
variable (v : Profile) {X I : Type} [Fintype I]
open scoped Classical in
private def fee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥
private lemma fee_empty [IsEmpty X] (L : Layout Plane X) (T) :
    fee v L T = ⊥ := if_neg (not_nonempty_iff.mpr inferInstance)
variable [Finite X]
private lemma fee_zero (L : Layout Plane X) : fee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact fee_empty ..
  · rw [fee, if_pos h, v.zero, logBot_zero]
private lemma exp_fee [Nonempty X] (L : Layout Plane X) (T) :
    expBot (fee v L T) = v.ρ L T := by
  rw [fee, if_pos (by infer_instance), expBot_logBot (v.nonneg ..)]
private lemma fee_eq_log (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    fee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [fee, if_pos this, logBot_of_ne_zero hpos.ne']
private def flex : FlexPrice Plane (trivAV ℂ) where
  val := fee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · simp [fee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_fee, exp_fee, exp_fee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [fee_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_fee, exp_fee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, fee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)
private lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]
private lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · 
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm
private def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]
variable (ht : v.Tight) (hv : Score.Conic v) {K : Subfield ℂ}
private lemma tpUpper : ((cold v ht hv).restrict K.subtype).tpUpper := by
  intro X _ L T p hp
  rw [ColdPrice.restrict_val]
  change fee v _ _ ≤ _
  rcases isEmpty_or_nonempty X with h | h
  · simp [fee_empty]
  rw [← expBot_le_expBot, exp_fee, expBot_coe, mul_comm,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ht.good.tp hp
private lemma archOnly [NumberField K] (hf : ThermalPrice.Height K v) :
    ArchOnly ((cold v ht hv).restrict K.subtype) := by
  intro X _ L T hT hi hall
  let := Fintype.ofFinite X
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let H := (cold v ht hv).restrict K.subtype
  have hice : ThermalPrice.ice v L (K.subtype ∘ T) = H.real L T := by
    have h : K.subtype ∘ T ≠ 0 := by simpa [funext_iff] using hT
    apply WithBot.coe_eq_coe.mp
    rw [← H.val_eq_real L hT]
    exact (fee_eq_log _ _ h).symm
  have hmean : ∑ _σ : K →+* ℂ, (-1 + 0 : ℝ) < 0 :=
    Finset.sum_neg (by simp) Finset.univ_nonempty
  apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨E, Z, heq, he, hz⟩ := hall n
  dsimp only
  constructor
  · 
    intro σ
    refine ⟨E, ?_, ?_⟩
    · rw [heq, add_sub_cancel_left, hice, ← exp_fee]
      exact expBot_strictMono.monotone hz
    · simpa only [ThermalPrice.eu, archEu_mk, mul_neg_one] using he (.mk σ)
  · 
    refine ⟨tpow T n, ?_, 0, 1, odd_one, by simp, fun x => ?_⟩
    · rw [sub_self, show K.subtype ∘ (0 : (Fin n → X) → K) = 0 from funext (by simp), v.zero]
      positivity
    · simp only [neg_zero, zpow_zero, mul_one, Nat.cast_one]
      exact IsIntegral.prod _ (fun i _ => hi (x i))
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export System (abv IsArch mean)
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
abbrev Light (f : P → ℝ) : Prop := System.light f
def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g
structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x
def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Minima ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}
def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}
structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.NF ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K : Type u} [Field K] [NumberField K]
instance : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport
@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl
@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl
theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl
theorem light_place (f : Place K → ℝ) :
    Light f ↔ Function.HasFiniteSupport f := Iff.rfl
variable {V : Type v}
def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}
theorem mem_ball {g : Place K → V → ℝ} {t : ℝ} {x : V} :
    x ∈ ball g t ↔ ∀ w, g w x ≤ exp (arch w t) := Iff.rfl
structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x
variable [AddCommGroup V] [Module K V]
abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)
variable (K)
def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})
def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K
theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..
theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)
variable {K}
def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)
class ScalarCover : Prop where
  cover {K : Type u} [Field K] [NumberField K] {R : Place K → ℝ} (hR : Light R)
    (hfinite : ∀ w : Place K, ¬ w.IsInf → ∃ a : K, w.abv a = exp (R w))
    (hmean : fieldLoss K ≤ mean R) (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ a : K, a ≠ 0 ∧ ∀ w, w.abv (a - c w) ≤ exp (R w)
class MinkowskiLaws : Prop where
  finite {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) (t : ℝ) :
    (ball g t).Finite
  height_le {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {t : ℝ} {x : V}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t
  represent {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (t : ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}
lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]
lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]
lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
 lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g : P → ℝ}
lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)
lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma Light.max (hf : Light f) (hg : Light g) : Light fun v => max (f v) (g v) := by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))
lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)
lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]
end
structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m
theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩
section
variable [Laws P] {f g : P → ℝ} {a b : ℝ}
theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩
theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩
theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩
theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩
theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma mean_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) :
    mean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq
lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v
theorem isSeminorm_zero (v : P) : IsSeminorm v (fun _ : V => 0) where
  nonneg _ := le_rfl
  add_le := by simp
  smul := by simp
  nonarch _ _ _ := le_max_left ..
variable {v : P}
namespace IsSeminorm
variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg
theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0
theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x
theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)
theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc
theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)
theorem submodule (S : Submodule K V) : IsGauge v (fun x : S => g x) :=
  hg.comp S.subtype_injective
theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)
end IsGauge
namespace Good
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩
theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx
theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero
theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)
theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem scale {E : P → ℝ} (hE : Light E) :
    Good (fun v x => exp (E v) * g v x) := by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]
theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))
theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩
theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc
theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _
theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i
theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h
theorem test_nonneg (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : 0 ≤ test v f x :=
  sup_nonneg v (f x)
theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf
theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this
theorem height_test_nonneg [Laws P] [Finite ι] (f : V →ₗ[K] (ι → K)) (x : V) :
    0 ≤ height (fun v : P => test v f) x :=
  height_sup_nonneg (f x)
theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)
theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩
theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le
theorem IsGauge.bound_map [FiniteDimensional K V]
    {g : V → ℝ} {h : W → ℝ} (hg : IsGauge v g) (hh : IsSeminorm v h) (f : V →ₗ[K] W) :
    ∃ c : ℝ, ∀ x, h (f x) ≤ exp c * g x := by
  let b := Module.finBasis K V
  obtain ⟨c, hc⟩ := exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d, hd⟩ := hg.lower_basis b
  exact ⟨_, (hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩
theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Det ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}
def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl
theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]
section
variable {L : Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]
theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl
private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α : AbsoluteValue L ℝ}
theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h
theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}
theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)
theorem det_tests_le (hα : IsSeminorm v α) (f : ι → V →ₗ[K] L)
    (hf : ∀ x i, α (f i x) ≤ g x) (b : Basis ι K V) :
    α (evalMatrix f b).det ≤
      exp (logDet v g b + finrank K V * arch v (log (finrank K V))) := by
  by_cases hd : (evalMatrix f b).det = 0
  · rw [hd, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (α.pos hd), ← sub_le_iff_le_add]
  simpa using tests_le_logDet (g := g) hα f (fun _ => 0) (by simpa) b hd
end
section
variable {g : V → ℝ}
theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v : P) (g : V → ℝ) (h : W → ℝ)
theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
theorem frameCost_map (f : V ≃ₗ[K] W) (b a : Basis ι K V) :
    frameCost v h (b.map f) (a.map f) = frameCost v (fun x => h (f x)) b a := by
  unfold frameCost
  rw [Basis.det_map, show f.symm ∘ (a.map f) = ⇑a from funext (by simp)]
  simp
theorem logDet_map (f : V ≃ₗ[K] W) (b : Basis ι K V) :
    logDet v h (b.map f) = logDet v (fun x => h (f x)) b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.map f) :=
    fun a => ⟨a.map f.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_map v h f b)
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h : V → ℝ}
lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
theorem logDet_mono (hle : ∀ x, g x ≤ h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b := by
  simpa using hg.logDet_le_add (h := h) 0 (by simpa) b
theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b
end IsGauge
end
namespace Good
variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg
theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dif_pos this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]
theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩
omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)
variable [FiniteDimensional K V]
theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
theorem cost_mono (hh : Good h) (hle : ∀ v x, g v x ≤ h v x) : cost g ≤ cost h :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    (hh.hasMean_logDet (Module.finBasis K V)) (fun v => (hg.isGauge v).logDet_mono (hle v) _)
theorem cost_scale {E : P → ℝ} (hE : Light E) :
    cost (fun v x => exp (E v) * g v x) = cost g + finrank K V * mean E := by
  let b := Module.finBasis K V
  rw [(hg.scale hE).cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_scale (E v) b]
  exact ((hg.hasMean_logDet b).add (hE.hasMean.const_mul _)).eq
theorem cost_equiv (f : W ≃ₗ[K] V) :
    cost (fun v x => g v (f x)) = cost g := by
  have := f.symm.finiteDimensional
  let b := Module.finBasis K W
  have h : Good (fun v x => g v (f x)) := hg.comp (f := f.toLinearMap) f.injective
  rw [h.cost_eq b, hg.cost_eq (b.map f)]
  simp_rw [logDet_map]
theorem cost_le_of_equiv {h : P → W → ℝ} (hh : Good h) (f : W ≃ₗ[K] V)
    {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v (f x) ≤ exp (E v) * h v x) :
    cost g ≤ cost h + finrank K V * mean E := by
  rw [← hg.cost_equiv f, ← f.finrank_eq]
  have := f.symm.finiteDimensional
  exact (hg.comp (f := f.toLinearMap) f.injective).cost_le_add hh hE hle
theorem cost_eq_of_equiv {h : P → W → ℝ} (f : W ≃ₗ[K] V)
    (heq : ∀ v x, g v (f x) = h v x) : cost g = cost h := by
  rw [← hg.cost_equiv f, show (fun v x => g v (f x)) = h from funext fun v => funext (heq v)]
end Good
theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem cost_abv [Laws P] : cost (fun v : P => abv v) = 0 :=
  (good_abv.cost_line (by simp) (one_ne_zero (α := K))).trans (product_formula 1)
theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e
def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem Good.height_scale [Laws P] {g : P → V → ℝ} (hg : Good g)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) :
    height (fun v x => exp (E v) * g v x) x = height g x + mean E := by
  have h v : log (exp (E v) * g v x) = log (g v x) + E v := by
    rw [log_mul (exp_pos _).ne' (hg.pos v hx).ne', log_exp, add_comm]
  unfold height
  simp_rw [h]
  exact mean_add (hg.light_log x) hE
theorem Good.height_le_add [Laws P] {g : P → V → ℝ} {h : P → W → ℝ}
    (hg : Good g) (hh : Good h)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) {y : W}
    (hle : ∀ v, g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))
open Filter
variable [NumberField K]
theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl
theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf
theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)
instance : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [if_pos h, arch_eq h]
    · rw [if_neg h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..
theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf
theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => if_pos hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩
theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : ∀ v, IsGauge v (g v)) (hh : Good h) (he : g =ᶠ[cofinite] h) : Good g where
  seminorm v := (hg v).toIsSeminorm
  upper x := by
    apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
      (fun _ => ⟨_, le_exp_log _⟩)
    obtain ⟨E, hE, hbound⟩ := hh.upper x
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
  lower f := by
    apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E, hE, hbound⟩ := hh.lower f
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : Good g) (hh : Good h) : g =ᶠ[cofinite] h := by
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)
variable {ι : Type*} {v : Place K}
theorem isSeminorm_completion (v : Place K) : IsSeminorm v (fun x : v.Completion => ‖x‖) where
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul a x := by rw [Algebra.smul_def, norm_mul, Place.norm_algebraMap, abv_place]
  nonarch hv := by
    have := v.isUltrametricDist hv
    exact IsUltrametricDist.isNonarchimedean_norm
variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}
theorem denseRange_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) :
    DenseRange (evalMatrix (κ := ι) f) := by
  have h₁ : Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_, Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂ : DenseRange (fun M : Matrix ι ι K => M.map (algebraMap K v.Completion)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h := h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M, rfl⟩
  obtain ⟨x, rfl⟩ := b.toMatrixEquiv.surjective M
  exact ⟨x, (evalMatrix_mul b f x).symm⟩
theorem exists_basis_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis ι K V, exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j, ‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε) := by
  let U : Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j, ‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm : (1 : Matrix ι ι v.Completion) ∈ U := by
    refine ⟨by simpa, fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, norm_one, ← exp_add, neg_add_cancel_left, one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij, norm_zero]
      positivity
  obtain ⟨x, hxdet, hx⟩ := (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1, hm⟩
  have hb : b.det x ≠ 0 := by
    intro h
    rw [← det_evalMatrix_mul b, h, map_zero, mul_zero, norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a, rfl⟩ := exists_basis_det b hb
  exact ⟨a, hxdet, fun i j => (hx i j).le⟩
theorem le_logDet_weighted
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    log ‖(evalMatrix f b).det‖ + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  tests_le_logDet (α := NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd
theorem IsGauge.logDet_le_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ t) :
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i, w i) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / (1 + Fintype.card ι)
  have hδ : 0 < δ := by unfold δ; positivity
  have eδ : δ * (1 + Fintype.card ι) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a, ha, hf⟩ := exists_basis_evalMatrix b f hd w hδ
  have hdet := (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a, norm_mul, Place.norm_algebraMap, ← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu := hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ
theorem isGauge_of_weighted (hg : IsSeminorm v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) : IsGauge v g := by
  let M := evalMatrix f b
  obtain ⟨c, hc⟩ := exists_exp_upper (fun ij : ι × ι => ‖M⁻¹ ij.1 ij.2‖ * exp (-w ij.2))
  refine isGauge_of_basis hg b (arch v (log (Fintype.card ι)) + c) (fun x i => ?_)
  have e : algebraMap K v.Completion (b.repr x i) = ∑ j, M⁻¹ i j * f j x := by
    have hmat := Matrix.nonsing_inv_mul_cancel_left M
      ((b.toMatrix (fun _ : Unit => x)).map (algebraMap K v.Completion))
      (isUnit_iff_ne_zero.mpr hd)
    unfold M at hmat
    rw [evalMatrix_mul] at hmat
    exact congrArg (fun N => N i ()) hmat.symm
  rw [abv_place, ← Place.norm_algebraMap, e, exp_add, mul_assoc]
  refine (isSeminorm_completion v).sum_bound' (mul_nonneg (exp_pos _).le (hg.nonneg _))
    (fun j => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h x j) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc (i,j)) (hg.nonneg _)
theorem IsGauge.logDet_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) (c : ℝ)
    (hl : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x)
    (hu : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ exp c * t) :
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i, w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c) := by
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h := (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h
universe u
theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩
omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    ∃ a : K, v.abv a = sup v x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩
theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _
theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) : ∃ E, Rounds g E := by
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}
lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩
lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2
lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)
namespace DiscreteCost
variable (d : DiscreteCost K S h)
include d
lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz
variable [FiniteDimensional K V]
private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩
lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩
lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl
lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht
theorem minimum_mono {i j : ℕ} (hij : i ≤ j) (hj : j < finrank K V) :
    minimum K S h i ≤ minimum K S h j :=
  d.minimum_le (lt_of_le_of_lt hij (d.lt_finrank j hj))
lemma minimum_le_of_li {i : ℕ} {t : ℝ}
    {ι : Type*} [Fintype ι] {b : ι → V}
    (hi : i < Fintype.card ι) (hli : LinearIndependent K b)
    (hb : ∀ j, b j ∈ S) (ht : ∀ j, h (b j) ≤ t) :
    minimum K S h i ≤ t := by
  have le : Submodule.span K (Set.range b) ≤ lowSpan K S h t :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => mem_lowSpan (hb j) (ht j))
  rw [← finrank_span_eq_card hli] at hi
  exact d.minimum_le (hi.trans_le (Submodule.finrank_mono le))
lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩
theorem lowSpan_eq {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i) (t : ℝ) :
    lowSpan K S h t = Submodule.span K
      (b '' {i : Fin n | minimum K S h i ≤ t}) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact mem_lowSpan (hb i) ((hc i).trans_le hi)
  have hn := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hle := (lowSpan K S h t).finrank_le.trans_eq hn
  have : {i : Fin n | minimum K S h i ≤ t} = Set.range (Fin.castLE hle) := by
    rw [Fin.range_castLE]
    exact Set.ext fun i => d.minimum_le_iff (hn.symm ▸ i.isLt)
  rw [this, ← Set.range_comp, finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hle)), Fintype.card_fin]
lemma minimum_le_of_repr {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i)
    {x : V} (hx : x ∈ S) {i : Fin n} (hne : b.repr x i ≠ 0) :
    minimum K S h i ≤ h x := by
  have hmem : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  rw [d.lowSpan_eq b hb hc, b.mem_span_image] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hne)
theorem minimum_compare
    {T : Set V} {k : V → ℝ} (d' : DiscreteCost K T k)
    {i : ℕ} (hi : i < finrank K V) {t : ℝ}
    (hsub : lowSpan K T k (minimum K T k i) ≤ lowSpan K S h t) :
    minimum K S h i ≤ t :=
  d.minimum_le ((d'.lt_finrank i hi).trans_le (Submodule.finrank_mono hsub))
lemma minimum_le_add
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → h x ≤ k x + C)
    {i : ℕ} (hi : i < finrank K V) :
    minimum K S h i ≤ minimum K S k i + C := by
  refine d.minimum_compare d' hi (lowSpan_le fun x hx ht => ?_)
  by_cases hz : x = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  exact mem_lowSpan hx ((hC x hx hz).trans (by gcongr))
lemma minimum_abs_sub_le
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → |h x - k x| ≤ C)
    {i : ℕ} (hi : i < finrank K V) :
    |minimum K S h i - minimum K S k i| ≤ C := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add'] at *
  exact ⟨d.minimum_le_add d' (fun x hx hn => (hC x hx hn).1) hi,
    d'.minimum_le_add d (fun x hx hn => (hC x hx hn).2) hi⟩
lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩
lemma minimum_zero_le {x : V} (hx : x ∈ S) (hne : x ≠ 0) :
    minimum K S h 0 ≤ h x := by
  apply d.minimum_le
  refine Submodule.one_le_finrank_iff.mpr (fun he => hne ?_)
  have hx' : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  simpa [he] using hx'
end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
open MeasureTheory
abbrev latticeMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) : ℕ → ℝ :=
  minimum ℝ (L : Set E) (‖·‖)
lemma finite_inter_discrete {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ L).Finite := by
  have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  change (s ∩ L.toAddSubgroup).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    AddSubgroup.isClosed_of_discrete
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
lemma discreteCost_lattice : DiscreteCost ℝ (L : Set E) (‖·‖) where
  span := IsZLattice.span_top
  finite t := ((finite_inter_discrete L
    (Metric.isBounded_closedBall (x := (0 : E)) (r := t))).subset
      (fun x h => ⟨by simpa using h.2, h.1⟩)).image _
lemma latticeMin_pos {i : ℕ} (hi : i < finrank ℝ E) : 0 < latticeMin L i := by
  obtain ⟨x, _, hx, he⟩ := (discreteCost_lattice L).exists_eq hi
  exact (norm_pos_iff.mpr hx).trans_le he.le
end
def gonError (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ ((n + 2)^3)
theorem gonError_ge (n) : 1 ≤ gonError n := one_le_pow₀ (by linarith)
open Fintype
universe u
class GonLaws : Prop where
  count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 ≤ r) :
    let N := (Metric.closedBall (0 : ι → ℝ) r ∩ L).ncard
    let P := ∏ i ∈ Finset.range (card ι), max 1 (r / latticeMin L i)
    P ≤ gonError (card ι) * N ∧ (N : ℝ) ≤ gonError (card ι) * P
  covolume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    let P := ∏ i ∈ Finset.range (card ι), latticeMin L i
    let V := ZLattice.covolume L volume
    P ≤ gonError (card ι) * V ∧ V ≤ gonError (card ι) * P
  basis {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖
  volume_le_count {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    volume.real s ≤ (t ∩ L).ncard * ZLattice.covolume L volume
  count_le_volume {ι : Type u} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s t : Set (ι → ℝ)} (ht : Bornology.IsBounded t)
    (h : ∀ x ∈ s, Metric.closedBall x
      (gonError (card ι) * latticeMin L (card ι - 1)) ⊆ t) :
    (s ∩ L).ncard * ZLattice.covolume L volume ≤ volume.real t
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Mahler ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open Matrix
universe u
class MahlerCompact : Prop where
  compact (n : Type u) [DecidableEq n] [Fintype n] (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (GL n ℝ), IsCompact S ∧ ∀ L : GL n ℝ, |L.val.det| ≤ d →
      (∀ x : n → ℤ, x ≠ 0 → δ ≤ ‖L.val *ᵥ (Int.cast ∘ x)‖) →
      ∃ M : GL n ℤ, L * GeneralLinearGroup.map (Int.castRingHom ℝ) M ∈ S
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Count ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open Function
universe u
namespace Parity
variable {V : Type u} [AddCommGroup V]
def Bound (B : Set V) (r : ℝ) : Prop :=
  ∀ (X : Type u) [Fintype X] (f : X → V), Injective f →
    (∀ x y, f x - f y ∈ B) → Fintype.card X ≤ r
theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop
theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs
variable [Module.IsTorsionFree ℤ V]
theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))
theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this
variable {ι : Type*}
private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _
end Parity
theorem prod_le_card_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S : Set V} (hS : S.Finite) (b : Basis ι K V) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (u : ι → Finset K) (hu : ∀ i, q i ≤ (u i).card)
    (h : ∀ a : ι → K, (∀ i, a i ∈ u i) → (∑ i, a i • b i) ∈ S) :
    ∏ i, q i ≤ S.ncard := by
  refine (Finset.prod_le_prod (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn
namespace GoN
open Metric
variable {E : Type*} [NormedAddCommGroup E]
def points (L : Submodule ℤ E) (r : ℝ) := closedBall (0 : E) r ∩ (L : Set E)
theorem mem_points {L : Submodule ℤ E} {r : ℝ} {x : E} :
    x ∈ points L r ↔ x ∈ L ∧ ‖x‖ ≤ r := by
  simp [points, and_comm]
theorem points_finite [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    (points L r).Finite := finite_inter_discrete L isBounded_closedBall
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
theorem card_le (r : ℝ) :
    (points L r).ncard ≤
      ∏ i ∈ Finset.range (finrank ℝ E), max 1 (2 * ((2 * r) / latticeMin L i)) := by
  have span t : Submodule.span ℤ (points L t) ≤ L :=
    Submodule.span_le.mpr fun _ h => h.2
  have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℝ
  rw [← pow_one (∏ _ ∈ _, _)]
  refine (Parity.count _ 1 (points L) (fun t i => t / latticeMin L i) (· / 2)
    (fun t i => by ring) (points_finite L) ?_ ?_ (2*r)).ncard_le (points_finite L r) ?_
  · intro t x hx h
    rw [mem_points] at h ⊢
    rw [← two_smul ℝ, norm_smul, Real.norm_ofNat] at h
    exact ⟨span _ hx, by linarith [h.2]⟩
  · intro t
    have hd : DiscreteTopology (Submodule.span ℤ (points L t)) :=
      (Topology.IsEmbedding.inclusion (t := (L : Set E)) (span t)).discreteTopology
    change (points L t).finrank ℤ ≤ _
    have hf := Finset.filter_congr (fun i hi =>
      show 1 ≤ t / latticeMin L i ↔ minimum ℝ (L : Set E) (‖·‖) i ≤ t from
      one_le_div (latticeMin_pos L (Finset.mem_range.mp hi)))
    rw [← Real.finrank_eq_int_finrank_of_discrete hd, hf,
      (discreteCost_lattice L).range_filter, Finset.card_range, mul_one]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun x hx =>
      mem_lowSpan (mem_points.mp hx).1 (mem_points.mp hx).2)
  · intro x hx y hy
    rw [mem_points] at *
    exact ⟨L.sub_mem hx.1 hy.1, (norm_sub_le ..).trans (by linarith [hx.2, hy.2])⟩
theorem le_card (r : ℝ) (hr : 0 ≤ r) :
    ∏ i ∈ Finset.range (finrank ℝ E), max 1 ((r / (finrank ℝ E + 1)) / latticeMin L i) ≤
      (points L r).ncard := by
  let C := r / (finrank ℝ E + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨b, hb, he⟩ := (discreteCost_lattice L).exists_basis rfl
  let u (i : Fin (finrank ℝ E)) : Finset ℝ :=
    (Finset.range (⌊C / latticeMin L i⌋₊ + 1)).image Nat.cast
  have hb_i (i) (a) (ha : a ∈ u i) : a • b i ∈ L ∧ ‖a • b i‖ ≤ C := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    constructor
    · rw [Nat.cast_smul_eq_nsmul]; exact L.toAddSubgroup.nsmul_mem (hb i) j
    have hpos := latticeMin_pos L i.isLt
    rw [norm_smul, Real.norm_natCast, he]
    exact (le_div_iff₀ hpos).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
        (Nat.floor_le (div_nonneg hC hpos.le)))
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_le_card_of_basis (points_finite L r) b (fun _ => by positivity) u ?_ ?_
  · intro i
    unfold u
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    exact max_le (by simp) (Nat.lt_floor_add_one _).le
  intro a ha
  refine mem_points.mpr ⟨L.sum_mem (fun i _ => (hb_i i _ (ha i)).1), ?_⟩
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_sum (fun i _ => (hb_i i _ (ha i)).2)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC).trans
    (mul_div_cancel₀ _ (by positivity)).le
def k (n m : ℕ) : ℝ := ((n : ℝ) + 2) ^ m
lemma k_one (n) : k n 1 = n + (2:ℝ) := pow_one _
lemma k_le (n) : Monotone (k n) := fun _ _ h => pow_le_pow_right₀ (by linarith) h
lemma one_le_k (n m) : 1 ≤ k n m := one_le_pow₀ (by linarith)
lemma k_pos (n m) : 0 < k n m := one_pos.trans_le (one_le_k ..)
lemma k_mul (n a b) : k n a * k n b = k n (a+b) := (pow_add ..).symm
lemma k_pow (n a b) : k n a ^ b = k n (a*b) := (pow_mul ..).symm
lemma two_le_k (n) : 2 ≤ k n 1 := by rw [k_one]; simp
lemma nat_le_k (n) : n ≤ k n 1 := by rw [k_one]; simp
lemma k_le_error (n m) (h : m ≤ (n+2)^3) : k n m ≤ gonError n := k_le n h
def profile (r : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (finrank ℝ E), max 1 (r / latticeMin L i)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_nonneg (r) : 0 ≤ profile L r := Finset.prod_nonneg (fun _ _ => by positivity)
omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_scale {c a : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (r : ℝ) :
    profile L (c*r) ≤ a^(finrank ℝ E) * profile L r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ha _) (profile_nonneg L r))
  unfold profile
  nth_rw 2 [← Finset.card_range (finrank ℝ E)]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
  rw [mul_div_assoc]
  exact max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))
theorem card_le_profile (r : ℝ) :
    (points L r).ncard ≤ k (finrank ℝ E) (2 * finrank ℝ E) * profile L r := by
  rw [← k_pow]
  refine (card_le L r).trans (le_trans ?_ (profile_scale L (c := 4) (by norm_num) ?_ r))
  · simp_rw [← mul_div_assoc, ← mul_assoc, show (2:ℝ) * 2 = 4 by norm_num]; exact le_rfl
  · rw [show 4 = (2:ℝ)^2 by norm_num]; unfold k; gcongr; simp
theorem profile_le_card (r : ℝ) (hr : 0 ≤ r) :
    profile L r ≤ k (finrank ℝ E) (finrank ℝ E) * (points L r).ncard := by
  have h := profile_scale L (c := finrank ℝ E + 1) (a := finrank ℝ E + 2)
    (by linarith) (by linarith) (r / (finrank ℝ E + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_card L r hr) (by positivity))
theorem count (r : ℝ) (hr : 0 ≤ r) {n} (hn : finrank ℝ E = n) :
    let N := (points L r).ncard
    let P := ∏ i ∈ Finset.range n, max 1 (r / latticeMin L i)
    P ≤ gonError n * N ∧ (N : ℝ) ≤ gonError n * P := by
  subst n
  exact ⟨(profile_le_card L r hr).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (Nat.cast_nonneg _)),
    (card_le_profile L r).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (profile_nonneg ..))⟩
omit [IsZLattice ℝ L] in
private theorem exists_reduced {n : ℕ} (R : Fin n → ℝ)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ points L (R i)) :
    ∃ a : Basis (Fin n) ℝ E, (∀ i, a i ∈ points L (R i)) ∧
      ∀ i, ∀ x ∈ points L (R i), |a.repr x i| < 1 → a.repr x i = 0 := by
  have hs : {a : Basis (Fin n) ℝ E | ∀ i, a i ∈ points L (R i)}.Finite :=
    (Set.Finite.pi' (fun i => points_finite L (R i))).preimage
      (DFunLike.coe_injective.injOn)
  obtain ⟨a, ha, hm⟩ := Set.exists_min_image _ (fun a : Basis (Fin n) ℝ E => |b.det a|) hs ⟨b, hb⟩
  refine ⟨a, ha, fun i x hx he => ?_⟩
  by_contra hn
  obtain ⟨c, hc⟩ := Gauge.exists_basis_det a
    (show a.det (update (⇑a) i x) ≠ 0 by rwa [Gauge.det_update])
  have h := hm c (fun j => by
    rw [hc]
    rcases eq_or_ne j i with rfl | hji
    · rwa [update_self]
    · rw [update_of_ne hji]; exact ha j)
  rw [← b.det_mul_det a c, abs_mul, hc, Gauge.det_update] at h
  exact h.not_gt (mul_lt_of_lt_one_right (abs_pos.mpr (b.isUnit_det a).ne_zero) he)
theorem lattice_basis_of_small_box {n : ℕ} (hn : finrank ℝ E = n)
    (a : Basis (Fin n) ℝ E) (ha : ∀ i, a i ∈ L)
    (h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, (b i : E) = a i := by
  let z (i) : L := ⟨a i, ha i⟩
  have hs : ⊤ ≤ Submodule.span ℤ (Set.range z) := by
    intro x _
    let m (i) := round (a.repr x i)
    let y := ∑ i, m i • z i
    have ey : (y : E) = ∑ i, (m i : ℝ) • a i := by simp [y, z, Int.cast_smul_eq_zsmul]
    have he : (x : E) - y = 0 := by
      apply h _ (L.sub_mem x.prop y.prop)
      intro i
      rw [map_sub, Finsupp.sub_apply, ey, a.repr_sum_self]
      exact abs_sub_round _
    rw [show x = y from Subtype.ext (sub_eq_zero.mp he)]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hi := linearIndependent_of_top_le_span_of_card_le_finrank hs
    (by rw [Fintype.card_fin, ZLattice.rank ℝ, hn])
  exact ⟨Basis.mk hi hs, fun i => by rw [Basis.coe_mk]⟩
theorem short_basis {n} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, ‖b i‖ ≤ k n n * latticeMin L i := by
  have hi (i : Fin n) : i.val < finrank ℝ E := hn.symm ▸ i.isLt
  let R (i : Fin n) := k n i.val * latticeMin L i
  have hR i : 0 < R i := mul_pos (k_pos ..) (latticeMin_pos L (hi i))
  have hmono (j i : Fin n) (hji : j < i) : k n 1 * R j ≤ R i := by
    unfold R
    rw [← mul_assoc, mul_comm (k n 1), k_mul]
    exact mul_le_mul (k_le n hji)
      ((discreteCost_lattice L).minimum_mono (Fin.le_def.mp hji.le) (hi i))
      (latticeMin_pos L (hi j)).le (k_pos ..).le
  obtain ⟨d, hd, he⟩ := (discreteCost_lattice L).exists_basis hn
  obtain ⟨a, ha, ha'⟩ := exists_reduced L R d (fun i =>
    mem_points.mpr ⟨hd i, (he i).trans_le (le_mul_of_one_le_left
      (latticeMin_pos L (hi i)).le (one_le_k ..))⟩)
  simp_rw [mem_points] at ha
  suffices h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0 by
    obtain ⟨b, hb⟩ := lattice_basis_of_small_box L hn a (fun i => (ha i).1) h
    refine ⟨b, fun i => ?_⟩
    rw [← Submodule.norm_coe, hb]
    exact (ha i).2.trans (mul_le_mul_of_nonneg_right (k_le n i.isLt.le)
      (latticeMin_pos L (hi i)).le)
  intro x hx h
  by_contra hne
  obtain ⟨i, himem, himax⟩ := Finset.exists_max_image (a.repr x).support id
    (Finsupp.support_nonempty_iff.mpr (by simpa))
  refine (Finsupp.mem_support_iff.mp himem)
    (ha' i x (mem_points.mpr ⟨hx, ?_⟩) ((h i).trans_lt (by norm_num)))
  rw [← a.sum_repr x]
  refine (norm_sum_le ..).trans ?_
  have hj j : ‖a.repr x j • a j‖ ≤ R j / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
    exact mul_le_mul (h j) (ha j).2 (norm_nonneg _) (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_halves (R i)]
  refine add_le_add (hj i) ((mul_le_mul_iff_right₀ (k_pos n 1)).mp ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (R i / 2) (fun j hj' => ?_)).trans ?_
  · by_cases hz : a.repr x j = 0
    · rw [hz, zero_smul, norm_zero, mul_zero]
      exact (half_pos (hR i)).le
    have hle : j ≤ i := himax j (Finsupp.mem_support_iff.mpr hz)
    refine (mul_le_mul_of_nonneg_left (hj j) (k_pos ..).le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hmono j i (hle.lt_of_ne (Finset.mem_erase.mp hj').1)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (nat_le_k n)) (half_pos (hR i)).le
    exact_mod_cast (Finset.card_erase_le ..).trans_eq (by simp)
open MeasureTheory Bornology
open scoped Pointwise ENNReal
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
omit [MeasurableSpace E] [BorelSpace E] in
theorem min_nonneg (i) : 0 ≤ latticeMin L i := by
  by_cases h : i < finrank ℝ E
  · exact (latticeMin_pos L h).le
  unfold latticeMin minimum
  rw [Set.eq_empty_of_forall_notMem (s := {t | i < finrank ℝ
    (lowSpan ℝ (L : Set E) (‖·‖) t)}) (fun _ ht => h (lt_of_lt_of_le ht (Submodule.finrank_le _))),
    Real.sInf_empty]
def radius (n : ℕ) : ℝ := gonError n * latticeMin L (n-1)
omit [MeasurableSpace E] [BorelSpace E] in
lemma radius_nonneg (n) : 0 ≤ radius L n :=
  mul_nonneg (by linarith [gonError_ge n]) (min_nonneg ..)
omit [μ.IsAddHaarMeasure] in
theorem domain {n} (hn : finrank ℝ E = n) :
    ∃ F, IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall (0 : E) (radius L n) := by
  obtain ⟨b, hb⟩ := short_basis L hn
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨_, ZLattice.isAddFundamentalDomain b μ, fun x hx => ?_⟩
  have hw (i : Fin n) : ‖a.repr x i • a i‖ ≤ k n n * latticeMin L (n-1) := by
    obtain ⟨hl, hu⟩ := (ZSpan.mem_fundamentalDomain a).mp hx i
    rw [norm_smul, Real.norm_of_nonneg hl]
    unfold a; rw [Basis.ofZLatticeBasis_apply, Submodule.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans ((hb i).trans ?_)
    exact mul_le_mul_of_nonneg_left ((discreteCost_lattice L).minimum_mono
      (by omega) (by have := i.isLt; omega)) (k_pos ..).le
  rw [mem_closedBall, dist_zero_right, ← a.sum_repr x]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, radius]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (nat_le_k n)
    (k_pos n n).le).trans ?_) (min_nonneg ..)
  rw [k_mul]
  exact k_le_error _ _ (by ring_nf; omega)
omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
lemma tsum_points {s : Set E} (hs : IsBounded s) (v : ℝ≥0∞) :
    (∑' x : L, if (x : E) ∈ s then v else 0) = (s ∩ L).ncard * v := by
  let t := {x : L | (x : E) ∈ s}
  have e : Subtype.val '' t = s ∩ L := by ext; simp [t, and_comm]
  have ht : t.Finite := Set.Finite.of_finite_image
    (e.symm ▸ finite_inter_discrete L hs) Subtype.val_injective.injOn
  rw [← e, Set.ncard_image_of_injective _ Subtype.val_injective,
    tsum_eq_sum (s := ht.toFinset)
      (fun x hx => if_neg (fun h : (x:E) ∈ s => hx (ht.mem_toFinset.mpr h)))]
  rw [Set.ncard_eq_toFinset_card t ht, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => if_pos (ht.mem_toFinset.mp hx))
theorem measure_compare {n} (hn : finrank ℝ E = n)
    {s t : Set E} (ht : IsBounded t)
    (h : ∀ x ∈ s, closedBall x (radius L n) ⊆ t) :
    μ.real s ≤ (t ∩ L).ncard * ZLattice.covolume L μ ∧
    (s ∩ L).ncard * ZLattice.covolume L μ ≤ μ.real t := by
  have : VAddInvariantMeasure L E μ := ⟨fun x u _ => measure_preimage_vadd μ (x:E) u⟩
  obtain ⟨F, hF, hf⟩ := domain L μ hn
  have hdist (x : L) {y : E} (hy : y ∈ x +ᵥ F) : dist y x ≤ radius L n := by
    obtain ⟨z, hz, rfl⟩ := hy
    change dist ((x:E) + z) x ≤ _
    simpa using hf hz
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  constructor
  · have : μ s ≤ (t ∩ L).ncard * μ F := by
      rw [hF.measure_eq_tsum', ← tsum_points L ht]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      · exact (measure_mono Set.inter_subset_right).trans_eq (measure_vadd μ x F)
      next hx =>
        have he : s ∩ (x +ᵥ F) = ∅ := Set.eq_empty_of_forall_notMem (fun y hy =>
          hx (h y hy.1 (mem_closedBall'.mpr (hdist x hy.2))))
        rw [he, measure_empty]
    have hfb := isBounded_closedBall.subset hf
    simpa [measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hfb.measure_lt_top.ne) this
  · have hs : IsBounded s := ht.subset
      (fun x hx => h x hx (mem_closedBall_self (radius_nonneg ..)))
    have : (s ∩ L).ncard * μ F ≤ μ t := by
      rw [hF.measure_eq_tsum' t, ← tsum_points L hs]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      next hx =>
        exact (measure_vadd μ x F).symm.trans_le
          (measure_mono (fun y hy => ⟨h x hx (hdist x hy), hy⟩))
      exact zero_le
    simpa [measureReal_def] using ENNReal.toReal_mono ht.measure_lt_top.ne this
def prodMin (n : ℕ) := ∏ i ∈ Finset.range n, latticeMin L i
omit [MeasurableSpace E] [BorelSpace E] in
lemma prodMin_pos {n} (hn : finrank ℝ E = n) : 0 < prodMin L n :=
  Finset.prod_pos fun _ hi => latticeMin_pos L (by rw [hn]; exact Finset.mem_range.mp hi)
omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_mul {n} (hn : finrank ℝ E = n) {r : ℝ} (hr : radius L n ≤ r) :
    profile L r * prodMin L n = r^n := by
  subst n
  unfold profile prodMin
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Finset.card_range (finrank ℝ E), ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hpos := latticeMin_pos L hi
  have hle : latticeMin L i ≤ r :=
    ((discreteCost_lattice L).minimum_mono (j := finrank ℝ E - 1)
      (by omega) (by omega)).trans
        ((le_mul_of_one_le_left (min_nonneg ..) (gonError_ge _)).trans hr)
  rw [max_eq_right ((one_le_div hpos).mpr hle), div_mul_cancel₀ _ hpos.ne']
theorem covol_estimate {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 ≤ r → μ.real (closedBall (0 : E) r) = (2*r)^n) :
    prodMin L n ≤ k n (2*n) * ZLattice.covolume L μ ∧
    ZLattice.covolume L μ ≤ k n (3*n) * prodMin L n := by
  let r := radius L n + 1
  have hr : radius L n < r := lt_add_one _
  have hr0 := (radius_nonneg L n).trans_lt hr
  have h2r : r ≤ 2*r := by linarith
  obtain ⟨h₁, h₂⟩ := measure_compare L μ hn
    (s := closedBall (0:E) r) (t := closedBall (0:E) (2*r)) isBounded_closedBall
    (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))
  rw [hμ r hr0.le] at h₁
  rw [hμ _ (hr0.le.trans h2r), ← mul_assoc, mul_pow] at h₂
  have hv := ZLattice.covolume_pos L μ
  have hp t : 0 < profile L t := Finset.prod_pos (fun _ _ => by positivity)
  constructor
  · apply (mul_le_mul_iff_right₀ (hp (2*r))).mp
    rw [profile_mul L hn (hr.le.trans h2r), ← mul_assoc, mul_comm _ (k _ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right (hn ▸ card_le_profile L (2*r)) hv.le)
  · apply (mul_le_mul_iff_right₀ (hp r)).mp
    rw [mul_left_comm (profile _ r) (k n _), profile_mul L hn hr.le]
    have h := profile_le_card L r hr0.le
    rw [hn] at h
    refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₂ (k_pos ..).le).trans ?_
    rw [show 3*n = n + 2*n by omega, ← k_mul, ← k_pow, ← mul_assoc]
    have : 2 * 2 ≤ k n 2 := by
      rw [← k_mul n 1 1]
      exact mul_self_le_mul_self zero_le_two (two_le_k n)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) this _) (k_pos ..).le) (by positivity)
end GoN
open MeasureTheory Fintype
namespace GoN
variable {ι : Type*} [Fintype ι]
variable (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
theorem covol_pi :
    prodMin L (card ι) ≤ k (card ι) (2 * card ι) * ZLattice.covolume L volume ∧
    ZLattice.covolume L volume ≤ k (card ι) (3 * card ι) * prodMin L (card ι) :=
  covol_estimate L volume (Module.finrank_fintype_fun_eq_card ℝ) (fun r hr => by
    rw [measureReal_def, Real.volume_pi_closedBall _ hr,
      ENNReal.toReal_ofReal (by positivity)])
theorem det_le [DecidableEq ι] (x : ι → ι → ℝ) :
    |(Pi.basisFun ℝ ι).det x| ≤ k (card ι) (card ι) * ∏ i, ‖x i‖ := by
  rw [Basis.det_apply, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (∏ i, ‖x i‖) (fun σ _ => ?_)).trans ?_
  · rw [abs_mul, ← Int.cast_abs, show |(Equiv.Perm.sign σ : ℤ)| = 1 by simp, Int.cast_one,
      one_mul, Finset.abs_prod]
    simp_rw [Basis.toMatrix_apply, Pi.basisFun_repr]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => norm_le_pi_norm (x i) (σ i))
  · rw [nsmul_eq_mul, Finset.card_univ, card_perm]
    gcongr
    refine le_trans (b := (card ι : ℝ) ^ card ι) (by exact_mod_cast Nat.factorial_le_pow _) ?_
    unfold k; gcongr; simp
theorem det_short [DecidableEq ι] (e : ι ≃ Fin (card ι)) (x : ι → ι → ℝ)
    (h : ∀ i, ‖x i‖ ≤ k (card ι) (card ι) * latticeMin L (e i)) :
    |(Pi.basisFun ℝ ι).det x| ≤ gonError (card ι) * ZLattice.covolume L volume := by
  have hm : ∏ i, latticeMin L (e i) = prodMin L (card ι) :=
    (e.prod_comp (fun i => latticeMin L i.val)).trans (Fin.prod_univ_eq_prod_range ..)
  refine (det_le x).trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => norm_nonneg _) (fun i _ => h i)) (k_pos ..).le).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hm,
    k_pow, ← mul_assoc, k_mul]
  refine (mul_le_mul_of_nonneg_left (covol_pi L).1 (k_pos ..).le).trans ?_
  rw [← mul_assoc, k_mul]
  exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
    (ZLattice.covolume_pos L volume).le
theorem covol_mul_det [DecidableEq ι] (b : Basis ι ℤ L) (x : ι → ι → ℝ) :
    ZLattice.covolume L volume * |(b.ofZLatticeBasis ℝ L).det x| =
      |(Pi.basisFun ℝ ι).det x| := by
  rw [ZLattice.covolume_eq_det L b, ← Pi.basisFun_det_apply]
  have e : ((↑) : L → _) ∘ b = ⇑(b.ofZLatticeBasis ℝ L) :=
    funext (fun _ => (Basis.ofZLatticeBasis_apply ..).symm)
  rw [e, ← abs_mul, Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]
theorem basis (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖ := by
  have hn : finrank ℝ (ι → ℝ) = card ι := Module.finrank_fintype_fun_eq_card ℝ
  obtain ⟨d, hd⟩ := short_basis L hn
  let b := d.reindex e.symm
  have hb i : ‖b i‖ ≤ k (card ι) (card ι) * latticeMin L (e i) := by
    rw [show b i = d (e i) from Basis.reindex_apply ..]
    exact hd _
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨b, fun i => ⟨(hb i).trans ?_, fun x => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega)) (min_nonneg ..)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' := norm_pos_iff.mpr hx
  let c := latticeMin L (e i) / ‖x‖
  have hc : 0 ≤ c := div_nonneg (min_nonneg ..) hx'.le
  have hj (j) : ‖update (⇑a) i (c • x) j‖ ≤ k (card ι) (card ι) * latticeMin L (e j) := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self, norm_smul, Real.norm_of_nonneg hc]
      unfold c
      rw [div_mul_cancel₀ _ hx'.ne']
      exact le_mul_of_one_le_left (min_nonneg ..) (one_le_k ..)
    · unfold a
      rw [update_of_ne h, Basis.ofZLatticeBasis_apply]
      exact hb j
  have h := det_short L e _ hj
  unfold a at h
  rw [← covol_mul_det L b, Gauge.det_update, mul_comm (gonError _),
    mul_le_mul_iff_right₀ (ZLattice.covolume_pos L volume), map_smul, Finsupp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg hc] at h
  exact (div_le_iff₀ hx').mp (by rwa [mul_div_right_comm])
end GoN
open GoN
theorem GonLaws.assemblyStep : GonLaws where
  count L _ _ r hr := GoN.count L r hr (Module.finrank_fintype_fun_eq_card ℝ)
  basis L _ _ := GoN.basis L
  volume_le_count L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).1
  count_le_volume L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).2
  covolume L _ _ :=
    ⟨(covol_pi L).1.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (ZLattice.covolume_pos L volume).le),
     (covol_pi L).2.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (prodMin_pos L (Module.finrank_fintype_fun_eq_card ℝ)).le)⟩
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator in
theorem GoN.isCompact_box (B D : ℝ) (hD : 0 < D) :
    IsCompact {g : GL ι ℝ | (∀ i j, |g.val i j| ≤ B) ∧ D ≤ |g.val.det|} := by
  have hc : IsCompact {M : Matrix ι ι ℝ | ∀ i j, |M i j| ≤ B} := by
    have hp : IsCompact {x : ι → ι → ℝ | ∀ i j, |x i j| ≤ B} :=
      isCompact_pi_infinite (fun _ : ι => isCompact_pi_infinite (fun _ : ι =>
        show IsCompact {a : ℝ | |a| ≤ B} by simp only [abs_le]; exact isCompact_Icc))
    exact hp
  have he : Topology.IsEmbedding (Units.val : GL ι ℝ → Matrix ι ι ℝ) :=
    (Units.isOpenEmbedding_val (R := Matrix ι ι ℝ)).isEmbedding
  refine he.isCompact_preimage' (hc.inter_right
    (isClosed_le continuous_const continuous_id.matrix_det.abs)) ?_
  rintro M ⟨-, hm⟩
  exact (M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp (hD.trans_le hm))))
namespace GoN
private theorem exists_lattice (g : GL ι ℝ) :
    ∃ (L : Submodule ℤ (ι → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
        (b : Basis ι ℤ L), ∀ i j, (b j : ι → ℝ) i = g.val i j := by
  let c := fun j i => g.val i j
  obtain ⟨a, ha⟩ := Gauge.exists_basis_det (Pi.basisFun ℝ ι)
    (show (Pi.basisFun ℝ ι).det c ≠ 0 by
      rw [Pi.basisFun_det_apply, show of c = g.val.transpose from rfl, det_transpose]
      exact (g.val.isUnit_iff_isUnit_det.mp g.isUnit).ne_zero)
  exact ⟨_, inferInstance, inferInstance, a.restrictScalars ℤ,
    fun i j => by rw [Basis.restrictScalars_apply, ha]⟩
variable {L : Submodule ℤ (ι → ℝ)} (b : Basis ι ℤ L) (g : GL ι ℝ)
variable (hb : ∀ i j, (b j : ι → ℝ) i = g.val i j)
include hb
private theorem mul_repr (x : L) (i : ι) :
    (∑ j, g.val i j * (b.repr x j : ℝ)) = (x : ι → ℝ) i := by
  have h := congrArg (fun y : L => (y : ι → ℝ) i) (b.sum_repr x)
  simpa [-Basis.sum_repr, hb, mul_comm] using h
private theorem exists_change (c : Basis ι ℤ L) :
    ∃ m : GL ι ℤ, ∀ i j, (c j : ι → ℝ) i =
      (g * GeneralLinearGroup.map (Int.castRingHom ℝ) m).val i j := by
  have hu := b.isUnit_det c
  rw [Basis.det_apply, ← isUnit_iff_isUnit_det] at hu
  refine ⟨hu.unit, fun i j => ?_⟩
  rw [Units.val_mul, mul_apply]
  simp only [GeneralLinearGroup.map_apply, IsUnit.unit_spec, Basis.toMatrix_apply]
  exact (mul_repr b g hb (c j) i).symm
variable [DiscreteTopology L] [IsZLattice ℝ L]
private theorem covol_gl : ZLattice.covolume L volume = |g.val.det| := by
  rw [ZLattice.covolume_eq_det L b,
    show of (((↑) : L → _) ∘ b) = g.val.transpose from Matrix.ext (fun i j => hb j i),
    det_transpose]
private theorem leMin {δ : ℝ}
    (hx : ∀ x : ι → ℤ, x ≠ 0 → δ ≤ ‖g.val *ᵥ (Int.cast ∘ x)‖)
    (i : ℕ) (hi : i ∈ Finset.range (card ι)) : δ ≤ latticeMin L i := by
  obtain ⟨x, hL, hne, he⟩ := (discreteCost_lattice L).exists_eq (i := i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact Finset.mem_range.mp hi)
  let z := fun j => b.repr (⟨x, hL⟩ : L) j
  have e : g.val *ᵥ (Int.cast ∘ z) = x :=
    funext (mul_repr b g hb (⟨x, hL⟩ : L))
  have hz : z ≠ 0 := by
    intro h
    have ez : Int.cast (R := ℝ) ∘ z = 0 := by rw [h]; ext; simp
    exact hne (by rw [← e, ez, mulVec_zero])
  exact (show δ ≤ ‖x‖ by rw [← e]; exact hx z hz).trans_eq he
end GoN
theorem MahlerCompact.assemblyStep : MahlerCompact where
  compact ι _ _ d δ hδ := by
    let n := card ι
    let C := k n (2*n)
    have hc := k_pos n (2*n)
    refine ⟨_, isCompact_box (gonError n * (C*d / δ^(n-1))) (δ^n / C)
      (div_pos (pow_pos hδ _) hc), fun g hd hx => ?_⟩
    obtain ⟨L, _, _, b, hb⟩ := exists_lattice g
    have hd' : ZLattice.covolume L volume ≤ d := by rwa [covol_gl b g hb]
    have hprod : prodMin L n ≤ C * d :=
      (covol_pi L).1.trans (mul_le_mul_of_nonneg_left hd' hc.le)
    have hl := leMin b g hb hx
    have hdlo : δ^n ≤ prodMin L n := by
      exact (show δ ^ n = ∏ _ ∈ Finset.range n, δ from by simp).trans_le
        (Finset.prod_le_prod (fun _ _ => hδ.le) hl)
    have hu (i) (hi : i ∈ Finset.range n) : latticeMin L i ≤ C*d / δ^(n-1) := by
      refine (le_div_iff₀ (pow_pos hδ _)).mpr (le_trans ?_ hprod)
      rw [prodMin, ← Finset.mul_prod_erase _ _ hi]
      refine mul_le_mul_of_nonneg_left ?_ (min_nonneg ..)
      rw [show n-1 = ((Finset.range n).erase i).card by rw [Finset.card_erase_of_mem hi,
        Finset.card_range], ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hδ.le)
        (fun j hj => hl j (Finset.mem_erase.mp hj).2)
    let e := Fintype.equivFin ι
    obtain ⟨b', hb'⟩ := GoN.basis L e
    obtain ⟨m, hm⟩ := exists_change b g hb b'
    refine ⟨m, fun i j => ?_, ?_⟩
    · rw [← hm]
      exact (norm_le_pi_norm (b' j : ι → ℝ) i).trans ((hb' j).1.trans
        (mul_le_mul_of_nonneg_left (hu (e j) (Finset.mem_range.mpr (e j).isLt))
          (zero_le_one.trans (gonError_ge n))))
    · rw [← covol_gl b' _ hm]
      exact (div_le_iff₀' hc).mpr (hdlo.trans (covol_pi L).1)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Operations ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}
open Function (Surjective)
section
variable {p : V →ₗ[K] W} {g : V → ℝ}
theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))
theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)
namespace IsSeminorm
variable (hg : IsSeminorm v g)
include hg
theorem quotient_le (p : V →ₗ[K] W) (x) : quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩
theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))
end IsSeminorm
theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x
theorem IsGauge.exists_lift (hg : IsGauge v g) (hp : Surjective p)
    (y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, p x = y ∧ g x ≤ exp ε * Gauge.quotient g p y := by
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy], by rw [hy, hg.map_zero, (hg.quotient hp).map_zero, mul_zero]⟩
  obtain ⟨x, hpx, hx⟩ := exists_lift_lt hp
    (lt_mul_of_one_lt_left ((hg.quotient hp).pos hy) (one_lt_exp_iff.mpr hε))
  exact ⟨x, hpx, hx.le⟩
theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x
end
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
private theorem ratio_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) (x) : abv v (f x) / g x ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  exact (div_le_iff₀ (hg.pos hx)).mpr (h x)
private theorem ratio_bdd (f : V →ₗ[K] K) :
    BddAbove (Set.range fun x => abv v (f x) / g x) := by
  obtain ⟨c, hc⟩ := hg.bound_exp f
  exact ⟨exp c, by rintro _ ⟨x, rfl⟩; exact hg.ratio_le (exp_pos _).le hc x⟩
theorem dual_le {f : V →ₗ[K] K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, abv v (f x) ≤ C * g x) : dual v g f ≤ C :=
  ciSup_le (hg.ratio_le hC h)
theorem apply_le_dual (f : V →ₗ[K] K) (x) :
    abv v (f x) ≤ dual v g f * g x := by
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  exact (div_le_iff₀ (hg.pos hx)).mp (le_ciSup (hg.ratio_bdd f) x)
theorem dual_seminorm : IsSeminorm v (dual v g) := by
  refine isSeminorm_iSup (fun x => ?_) hg.ratio_bdd
  simp_rw [div_eq_inv_mul]
  exact ((isSeminorm_abv v).comp (Module.Dual.eval K V x)).scale
    (inv_nonneg.mpr (hg.nonneg _))
theorem dual_nonneg (f) : 0 ≤ dual v g f := hg.dual_seminorm.nonneg f
theorem dual [FiniteDimensional K V] : IsGauge v (dual v g) := by
  refine ⟨hg.dual_seminorm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
  exact ⟨g x, fun l => (hg.apply_le_dual l x).trans_eq (mul_comm ..)⟩
end IsGauge
theorem Good.dual [FiniteDimensional K V] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => dual v (g v)) := by
  refine ⟨fun v => (hg.isGauge v).dual_seminorm, fun l => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.lower l
    exact ⟨E, hE, fun v => (hg.isGauge v).dual_le (exp_pos _).le (h v)⟩
  · obtain ⟨x, rfl⟩ := (Module.evalEquiv K V).surjective f
    obtain ⟨E, hE, h⟩ := hg.upper x
    refine ⟨E, hE, fun v l => ((hg.isGauge v).apply_le_dual l x).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h v) ((hg.isGauge v).dual_nonneg _)
section
variable {g : V → ℝ} {h : W → ℝ}
private abbrev Candidates (v : P) (g : V → ℝ) (h : W → ℝ) :=
  {r : V ⊗[K] W → ℝ // IsSeminorm v r ∧ ∀ x y, r (x ⊗ₜ y) ≤ g x * h y}
private lemma tensor_eq : tensor v g h = fun z => ⨆ r : Candidates v g h, r.val z := by
  funext z
  unfold tensor iSup
  congr 1
  ext a
  constructor
  · rintro ⟨r, h₁, h₂, ha⟩; exact ⟨⟨r,h₁,h₂⟩, ha⟩
  · rintro ⟨⟨r,h₁,h₂⟩, ha⟩; exact ⟨r,h₁,h₂,ha⟩
private lemma tensor_bdd (z : V ⊗[K] W) :
    BddAbove (Set.range (fun r : Candidates v g h => r.val z)) := by
  induction z with
  | zero => exact ⟨0, by rintro _ ⟨r, rfl⟩; have h0 := r.2.1.smul 0 0; simp at h0; linarith⟩
  | tmul x y => exact ⟨g x * h y, by rintro _ ⟨r, rfl⟩; exact r.2.2 ..⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (r.2.1.add_le ..).trans (add_le_add (ha ⟨r,rfl⟩) (hb ⟨r,rfl⟩))
theorem isSeminorm_tensor (v : P) (g : V → ℝ) (h : W → ℝ) : IsSeminorm v (tensor v g h) := by
  rw [tensor_eq]
  exact isSeminorm_iSup (fun r => r.2.1) tensor_bdd
theorem tensor_nonneg (v : P) (g : V → ℝ) (h : W → ℝ) (z) :
    0 ≤ tensor v g h z :=
  (isSeminorm_tensor v g h).nonneg _
namespace IsSeminorm
theorem tensor_tmul_le (hg : IsSeminorm v g) (hh : IsSeminorm v h) (x y) :
    tensor v g h (x ⊗ₜ y) ≤ g x * h y := by
  rw [tensor_eq]
  exact Real.iSup_le (fun r => r.2.2 ..) (mul_nonneg (hg.nonneg _) (hh.nonneg _))
theorem le_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    (hb : ∀ x y, r (x ⊗ₜ y) ≤ g x * h y) (z) :
    r z ≤ tensor v g h z := by
  rw [tensor_eq]
  exact le_ciSup (tensor_bdd _) ⟨r,hr,hb⟩
theorem le_mul_tensor {r : V ⊗[K] W → ℝ} (hr : IsSeminorm v r)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x y, r (x ⊗ₜ y) ≤ C * (g x * h y)) (z) :
    r z ≤ C * tensor v g h z := by
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul] at hb ⊢
    induction z with
    | zero => have h0 := hr.smul 0 0; simp at h0; linarith
    | tmul x y => exact hb ..
    | add x y hx hy => exact (hr.add_le ..).trans (add_nonpos hx hy)
  rw [← inv_mul_le_iff₀ hC]
  exact (hr.scale (inv_pos.mpr hC).le).le_tensor
    (fun x y => (inv_mul_le_iff₀ hC).mpr (hb x y)) z
theorem map_le_mul_tensor
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V ⊗[K] W →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (x ⊗ₜ y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v g h z :=
  (hr.comp f).le_mul_tensor hC hf z
variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
theorem tensor_map_le {g' : V' → ℝ} {h' : W' → ℝ}
    (hg' : IsSeminorm v g') (hh' : IsSeminorm v h')
    {f : V →ₗ[K] V'} {l : W →ₗ[K] W'} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ x, g' (f x) ≤ C * g x)
    (hl : ∀ y, h' (l y) ≤ D * h y) (z) :
    tensor v g' h' (TensorProduct.map f l z) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_tensor ..).map_le_mul_tensor _ (mul_nonneg hC hD) (fun x y => ?_) z
  rw [TensorProduct.map_tmul, mul_mul_mul_comm C D]
  exact (hg'.tensor_tmul_le hh' ..).trans
    (mul_le_mul (hf _) (hl _) (hh'.nonneg _) ((hg'.nonneg _).trans (hf _)))
end IsSeminorm
variable {ι κ : Type*}
theorem tensor_repr_le (b : Basis ι K V) (c : Basis κ K W)
    {i : ι} {j : κ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hb : ∀ x, abv v (b.repr x i) ≤ C * g x)
    (hc : ∀ y, abv v (c.repr y j) ≤ D * h y) (z) :
    abv v ((b.tensorProduct c).repr z (i,j)) ≤ (C * D) * tensor v g h z := by
  refine (isSeminorm_abv v).map_le_mul_tensor ((b.tensorProduct c).coord (i,j))
    (mul_nonneg hC hD) (fun x y => ?_) z
  rw [Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_comm (c.repr y j), map_mul, mul_mul_mul_comm C D]
  exact mul_le_mul (hb _) (hc _) ((abv v).nonneg _) (((abv v).nonneg _).trans (hb _))
theorem IsGauge.tensor [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : IsGauge v g) (hh : IsGauge v h) : IsGauge v (tensor v g h) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨d, hd⟩ := hg.lower_basis b
  obtain ⟨e, he⟩ := hh.lower_basis c
  apply isGauge_of_basis (isSeminorm_tensor ..) (b.tensorProduct c) (d + e)
  rintro z ⟨i, j⟩
  rw [exp_add]
  exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
    (fun x => hd x i) (fun y => he y j) z
end
theorem Good.tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) :
    Good (fun v => tensor v (g v) (h v)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  obtain ⟨D, hD, hd⟩ := hg.lower_basis b
  obtain ⟨E, hE, he⟩ := hh.lower_basis c
  obtain ⟨B, hB, hb⟩ := hg.upper_finite b
  obtain ⟨F, hF, hf⟩ := hh.upper_finite c
  apply good_of_basis (fun _ => isSeminorm_tensor ..) (b.tensorProduct c)
    (hB.add hF) (hD.add hE)
  · rintro v ⟨i, j⟩
    rw [exp_add, Basis.tensorProduct_apply]
    exact ((hg.seminorm v).tensor_tmul_le (hh.seminorm v) ..).trans
      (mul_le_mul (hb ..) (hf ..) (hh.nonneg ..) (exp_pos _).le)
  · rintro v z ⟨i, j⟩
    rw [exp_add]
    exact tensor_repr_le b c (exp_pos _).le (exp_pos _).le
      (fun x => hd v x i) (fun y => he v y j) z
def evalLeft (f : V →ₗ[K] K) : V ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap.comp (f.rTensor W)
def evalRight (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (f.lTensor V)
@[simp]
theorem evalLeft_tmul (f : V →ₗ[K] K) (x : V) (y : W) :
    evalLeft f (x ⊗ₜ y) = f x • y := by simp [evalLeft]
@[simp]
theorem evalRight_tmul (f : W →ₗ[K] K) (x : V) (y : W) :
    evalRight f (x ⊗ₜ y) = f y • x := by simp [evalRight]
theorem evalLeft_right (f : V →ₗ[K] K) (l : W →ₗ[K] K) (z : V ⊗[K] W) :
    l (evalLeft f z) = f (evalRight l z) := by
  induction z with
  | zero => simp
  | tmul => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
theorem sum_evalLeft {ι : Type*} [Fintype ι] (b : Basis ι K V) (z : V ⊗[K] W) :
    ∑ i, (b i ⊗ₜ evalLeft (b.coord i) z) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalLeft_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
theorem sum_evalRight {ι : Type*} [Fintype ι] (b : Basis ι K W) (z : V ⊗[K] W) :
    ∑ i, (evalRight (b.coord i) z ⊗ₜ b i) = z := by
  induction z with
  | zero => simp
  | tmul =>
    simp only [evalRight_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
variable {g : V → ℝ} {h : W → ℝ}
theorem IsSeminorm.evalLeft_le (hh : IsSeminorm v h) (f : V →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, abv v (f x) ≤ C * g x) (z) :
    h (evalLeft f z) ≤ C * tensor v g h z := by
  refine hh.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalLeft_tmul, hh.smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf x) (hh.nonneg _)
theorem IsSeminorm.evalRight_le (hg : IsSeminorm v g) (f : W →ₗ[K] K)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, abv v (f y) ≤ C * h y) (z) :
    g (evalRight f z) ≤ C * tensor v g h z := by
  refine hg.map_le_mul_tensor _ hC (fun x y => ?_) z
  rw [evalRight_tmul, hg.smul, mul_comm (g x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg.nonneg _)
theorem map_le_tensor_quotient
    (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {p : V →ₗ[K] V'} {q : W →ₗ[K] W'}
    (hp : Surjective p) (hq : Surjective q)
    {U : Type*} [AddCommGroup U] [Module K U]
    {r : U → ℝ} (hr : IsSeminorm v r) (f : V' ⊗[K] W' →ₗ[K] U)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x y, r (f (p x ⊗ₜ q y)) ≤ C * (g x * h y)) (z) :
    r (f z) ≤ C * tensor v (quotient g p) (quotient h q) z := by
  refine hr.map_le_mul_tensor _ hC (fun x' y' => ?_) z
  rw [mul_comm (quotient g p x'), ← mul_assoc]
  apply le_mul_quotient hp (mul_nonneg hC ((hh.quotient hq).nonneg _))
  rintro x rfl
  rw [mul_right_comm]
  apply le_mul_quotient hq (mul_nonneg hC (hg.nonneg _))
  rintro y rfl
  rw [mul_assoc]
  exact hf x y
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Exact ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Function (Exact Injective Surjective)
variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}
section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def CompatibleDet (i : U →ₗ[K] V) (p : V →ₗ[K] W) (b : Basis ι K U) (c : Basis κ K W)
    (d : Basis (ι ⊕ κ) K V) : Prop :=
  ∀ (x : ι → U) (y : κ → V), d.det (Sum.elim (i ∘ x) y) = b.det x * c.det (p ∘ y)
theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]
lemma le_of_small_loss (C : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  apply le_of_forall_pos_le_add
  intro t ht
  rcases le_or_gt C 0 with hc | hc
  · linear_combination h 1 one_pos + hc + ht
  simpa only [mul_div_cancel₀ _ hc.ne'] using h (t / C) (by positivity)
variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}
theorem IsGauge.logDet_exact_le (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hp : Surjective p) :
    logDet v g d ≤ logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c := by
  apply le_of_small_loss (2 + Fintype.card κ)
  intro ε hε
  let q := Gauge.quotient g p
  obtain ⟨a, ha⟩ := exists_frame v (fun x => g (i x)) b hε
  obtain ⟨a', ha'⟩ := exists_frame v q c hε
  choose y hy he using fun j => hg.exists_lift hp (a' j) hε
  have hd := h a y
  rw [show p ∘ y = ⇑a' from funext hy] at hd
  obtain ⟨A, hA⟩ := exists_basis_det (x := Sum.elim (i ∘ a) y) d
    (by rw [hd]; exact mul_ne_zero (b.isUnit_det a).ne_zero (c.isUnit_det a').ne_zero)
  refine (hg.logDet_le_frameCost d A).trans ?_
  rw [frameCost, hA, hd, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne',
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have hpos j : y j ≠ 0 := by
    have := A.ne_zero (.inr j)
    rwa [hA, Sum.elim_inr] at this
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    log_le_of_le_exp_mul (hg.pos (hpos j)) (he j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold frameCost at ha ha'
  linear_combination hs + ha + ha'
private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca
theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs
end
namespace Good
variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem cost_exact_le (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost g ≤ cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (hg.hasMean_logDet d).le
    (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _))
    (fun v => (hg.isGauge v).logDet_exact_le hd hp)
theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)
theorem cost_submodule_quotient_le (S : Submodule K V) :
    cost g ≤ cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ) :=
  hg.cost_exact_le (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)
variable {h : P → W → ℝ} {r : P → U → ℝ} {E F : P → ℝ}
theorem le_cost_exact_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, r v x ≤ exp (E v) * g v (i x))
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost r + cost h ≤ cost g + finrank K U * (mean E + log (finrank K V))
      + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  have hf' (v) (z) : h v z ≤ exp (F v) * Gauge.quotient (g v) p z := by
    apply le_mul_quotient hp (exp_pos _).le
    rintro y rfl
    exact hf ..
  linear_combination hr.cost_le_add (hg.comp hi) hE he +
    hh.cost_le_add (hg.quotient hp) hF hf' + hg.le_cost_exact hi hp hip
theorem cost_exact_le_of_bound
    (hr : Good r) (hh : Good h) (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v (i x) ≤ exp (E v) * r v x)
    (hf : ∀ v z, Gauge.quotient (g v) p z ≤ exp (F v) * h v z) :
    cost g ≤ cost r + cost h + finrank K U * mean E + finrank K W * mean F := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  linear_combination (hg.comp hi).cost_le_add hr hE he +
    (hg.quotient hp).cost_le_add hh hF hf + hg.cost_exact_le hi hp hip
theorem le_cost_of_surjective
    (hh : Good h) (hp : Surjective p) (hF : Light F)
    (hf : ∀ v y, h v (p y) ≤ exp (F v) * g v y) :
    cost (fun v (x : LinearMap.ker p) => g v x) + cost h
      ≤ cost g + finrank K (LinearMap.ker p) * log (finrank K V) + finrank K W * mean F := by
  simpa only [mean_zero, zero_add] using hg.le_cost_exact_of_bound
    (hg.submodule (LinearMap.ker p)) hh (LinearMap.ker p).subtype_injective hp
    (LinearMap.exact_subtype_ker_map p) light_zero hF (by simp) hf
end Good
variable {g : P → V → ℝ} {h : P → W → ℝ} {E F : P → ℝ}
private lemma nonbot_map {p : W →ₗ[K] V} (hp : Injective p)
    {S : Submodule K W} (hS : S ≠ ⊥) : S.map p ≠ ⊥ := by
  intro he
  apply hS
  exact Submodule.map_injective_of_injective hp (he.trans (Submodule.map_bot p).symm)
namespace Detect
variable (d : Detect g E)
include d
theorem comp {p : W →ₗ[K] V} (hp : Injective p) : Detect (fun v x => g v (p x)) E := by
  intro S hS
  obtain ⟨f, ⟨_, ⟨x,hx,rfl⟩, hf⟩, hb⟩ := d _ (nonbot_map hp hS)
  exact ⟨f.comp p, ⟨x,hx,hf⟩, fun v y hy => hb v _ ⟨y,hy,rfl⟩⟩
theorem submodule (S : Submodule K V) : Detect (fun v (x : S) => g v x) E :=
  d.comp S.subtype_injective
theorem of_bound {h : P → V → ℝ}
    (hb : ∀ v x, g v x ≤ exp (F v) * h v x) : Detect h (fun v => E v + F v) := by
  intro S hS
  obtain ⟨f, hf, hb'⟩ := d S hS
  refine ⟨f,hf,fun v x hx => (hb' v x hx).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ..) (exp_pos _).le
theorem neg_le_height [Laws P] (hg : Good g) (hE : Light E) {x : V} (hx : x ≠ 0) :
    - mean E ≤ height g x := by
  obtain ⟨f, ⟨y,hy,hyf⟩, hf⟩ := d _ (Submodule.span_singleton_eq_bot.not.mpr hx)
  have hne : f x ≠ 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    intro h
    exact hyf (by rw [map_smul, h, smul_zero])
  exact hg.neg_le_height hne hE (fun v => hf v _ (Submodule.mem_span_singleton_self x))
end Detect
theorem detect_test [Finite ι] {f : V →ₗ[K] (ι → K)} (hf : Injective f) :
    Detect (fun v => test v f) (fun _ : P => 0) := by
  intro S hS
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by simpa [funext_iff] using ((map_ne_zero_iff f hf).mpr hx0)
  exact ⟨(LinearMap.proj i).comp f, ⟨x,hx,hi⟩, fun v y _ => by
    rw [exp_zero, one_mul]; exact le_test v f y i⟩
namespace Detect
variable [FiniteDimensional K V]
theorem exists_line [Nontrivial V] (d : Detect g E) :
    ∃ S : Submodule K V, finrank K S = 1 ∧
      Detect (fun v => quotient (g v) S.mkQ) E := by
  let P' (S : Submodule K V) := ∀ T : Submodule K V, ¬ T ≤ S →
    ∃ f : V →ₗ[K] K, S ≤ LinearMap.ker f ∧ ¬ T ≤ LinearMap.ker f ∧
      ∀ v, ∀ x ∈ T, abv v (f x) ≤ exp (E v) * g v x
  obtain ⟨S, ⟨hS, hP⟩, hmin⟩ := (measure (fun S : Submodule K V => finrank K S)).wf.has_min
    {S | S ≠ ⊥ ∧ P' S} ⟨⊤, top_ne_bot, fun _ h => (h le_top).elim⟩
  refine ⟨S, le_antisymm ?_ (Submodule.one_le_finrank_iff.mpr hS), ?_⟩
  · obtain ⟨f, ⟨x,hx,hxf⟩, hf⟩ := d S hS
    let R := S ⊓ LinearMap.ker f
    have hRS : R < S := lt_of_le_not_ge inf_le_left (fun he => hxf (he hx).2)
    have hbot : R = ⊥ := by
      by_contra hn
      refine hmin R ⟨hn, ?_⟩ (Submodule.finrank_lt_finrank_of_lt hRS)
      intro T hT
      by_cases ht : T ≤ S
      · exact ⟨f,inf_le_right,fun h => hT (le_inf ht h), fun _ _ hy => hf _ _ (ht hy)⟩
      · obtain ⟨f',hf',h⟩ := hP T ht
        exact ⟨f',hRS.le.trans hf',h⟩
    have hin : Injective (f.comp S.subtype) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy' : y.val ∈ R := ⟨y.prop, hy⟩
      rw [hbot, Submodule.mem_bot] at hy'
      exact Subtype.ext hy'
    simpa using LinearMap.finrank_le_finrank_of_injective hin
  · intro T hT
    have hn : ¬ T.comap S.mkQ ≤ S := by
      intro h
      apply hT
      rw [← le_bot_iff]
      intro y hy
      obtain ⟨x,rfl⟩ := S.mkQ_surjective y
      have hx : x ∈ LinearMap.ker S.mkQ := by rw [Submodule.ker_mkQ]; exact h hy
      rw [Submodule.mem_bot]; exact hx
    obtain ⟨f,hS,hf,h⟩ := hP _ hn
    refine ⟨S.liftQ f hS, ?_, ?_⟩
    · by_contra! he
      exact hf (fun x hx => he (S.mkQ x) hx)
    · intro v y hy
      apply le_mul_quotient S.mkQ_surjective (exp_pos _).le
      rintro x rfl
      exact h v x hy
open scoped QuotientGroup
private theorem bound_aux [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E)
    (N : ℕ) (hN : finrank K V ≤ N) :
    -(finrank K V * (mean E + log N)) ≤ cost g := by
  induction n : finrank K V using Nat.strong_induction_on generalizing V with
  | h n' ih =>
    cases subsingleton_or_nontrivial V
    · simp [cost_subsingleton, ← n, Module.finrank_zero_of_subsingleton]
    obtain ⟨S,hS,hd⟩ := d.exists_line
    have hr := S.finrank_quotient_add_finrank
    rw [hS] at hr
    have hq := ih _ (show finrank K (V ⧸ S) < n' by omega) hd (hg.quotient S.mkQ_surjective)
      (by omega) rfl
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank K S by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have hx' := (d.submodule S).neg_le_height (hg.submodule S) hE hx
    have he := hg.le_cost_submodule_quotient S
    rw [(hg.submodule S).cost_line hS hx, hS, Nat.cast_one, one_mul] at he
    have hl := Real.log_le_log (by exact_mod_cast Module.finrank_pos (R := K) (M := V))
      (Nat.cast_le (α := ℝ) |>.mpr hN)
    rw [← n, ← hr, Nat.cast_add, Nat.cast_one]
    linear_combination hq + hx' + he + hl
theorem le_cost [Laws P] (d : Detect g E) (hg : Good g) (hE : Light E) :
    -(finrank K V * (mean E + log (finrank K V))) ≤ cost g :=
  d.bound_aux hg hE _ le_rfl
end Detect
lemma le_of_le_all_exp_mul {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ ε, 0 < ε → x ≤ exp ε * y) : x ≤ y := by
  by_contra! hx
  rcases hy.eq_or_lt with e | hy
  · have h' := h 1 one_pos
    rw [← e, mul_zero] at h'
    exact hx.not_ge (h'.trans e.le)
  have hl := le_of_forall_pos_le_add (fun ε he =>
    log_le_of_le_exp_mul (hy.trans hx) (h ε he))
  exact hl.not_gt (Real.log_lt_log hy hx)
theorem evalLeft_le_of_components [FiniteDimensional K W]
    {g : V → ℝ} {h : W → ℝ} (hg : IsSeminorm v g) (hh : IsGauge v h)
    (f : V →ₗ[K] K) {C : ℝ} (hC : 0 ≤ C)
    (z : V ⊗[K] W) (hf : ∀ l : W →ₗ[K] K,
      abv v (f (evalRight l z)) ≤ C * g (evalRight l z)) :
    h (evalLeft f z) ≤
      exp (arch v (log (finrank K W))) * (C * tensor v g h z) := by
  have h0 := mul_nonneg hC (tensor_nonneg v g h z)
  apply le_of_le_all_exp_mul (mul_nonneg (exp_pos _).le h0)
  intro ε hε
  obtain ⟨a,ha⟩ := hh.exists_auerbach hε
  rw [mul_left_comm]
  refine hh.le_of_basis a (mul_nonneg (exp_pos _).le h0) (fun i => ?_)
  rw [← Basis.coord_apply, evalLeft_right]
  have hi := hh.pos (a.ne_zero i)
  rw [← le_div_iff₀ hi, mul_left_comm, mul_div_assoc]
  apply (hf _).trans (mul_le_mul_of_nonneg_left _ hC)
  have hb := hg.evalRight_le (a.coord i) (exp_pos _).le (fun y => ha.repr_le hh y i) z
  rwa [exp_sub, exp_log hi, div_mul_eq_mul_div] at hb
theorem Detect.tensor [FiniteDimensional K W] (d : Detect g E) (d' : Detect h F)
    (hg : Good g) (hh : Good h) :
    Detect (fun v => tensor v (g v) (h v))
      (fun v => E v + F v + arch v (log (finrank K W))) := by
  intro S hS
  let T := ⨆ l : W →ₗ[K] K, S.map (evalRight l)
  have hT' (l : W →ₗ[K] K) (z) (hz : z ∈ S) : evalRight l z ∈ T :=
    (le_iSup (fun l => S.map (evalRight l)) l) ⟨z,hz,rfl⟩
  have hT : T ≠ ⊥ := by
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro he
    have h0 (l : W →ₗ[K] K) : evalRight l z = 0 := by simpa [he] using hT' l z hz
    exact hz0 (by simpa [h0] using (sum_evalRight (Module.finBasis K W) z).symm)
  obtain ⟨f,⟨x,hx,hx0⟩,hf⟩ := d _ hT
  have hn : S.map (evalLeft f) ≠ ⊥ := by
    intro he
    have ht : T ≤ LinearMap.ker f := by
      refine iSup_le fun l => ?_
      rintro _ ⟨z,hz,rfl⟩
      have h0 : evalLeft f z = 0 := by
        have : evalLeft f z ∈ S.map (evalLeft f) := ⟨z,hz,rfl⟩
        simpa [he] using this
      rw [LinearMap.mem_ker, ← evalLeft_right, h0, map_zero]
    exact hx0 (ht hx)
  obtain ⟨l,⟨_,⟨z,hz,rfl⟩,hzl⟩,hl⟩ := d' _ hn
  refine ⟨l.comp (evalLeft f), ⟨z,hz,hzl⟩, fun v y hy => ?_⟩
  apply (hl v _ ⟨y,hy,rfl⟩).trans
  have hy' := evalLeft_le_of_components (hg.seminorm v) (hh.isGauge v) f (exp_pos _).le
    y (fun l => hf v _ (hT' l y hy))
  refine (mul_le_mul_of_nonneg_left hy' (exp_pos _).le).trans_eq ?_
  rw [exp_add, exp_add]
  ring
variable [Fintype ι] [DecidableEq ι]
def Framed (v : P) (g : V → ℝ) (b : Basis ι K V) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : Basis ι K V, ∃ w : ι → ℝ,
    (∀ i, g (a i) ≤ exp (ε + w i)) ∧
    (∀ x i, abv v (a.repr x i) ≤ exp (ε - w i) * g x) ∧
    (∑ i, w i) - log (abv v (b.det a)) = t
theorem IsGauge.framed {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    Framed v g b (logDet v g b) := by
  intro ε hε
  cases isEmpty_or_nonempty ι
  · have : Nonempty (Basis ι K V) := ⟨b⟩
    exact ⟨b,0, isEmptyElim, fun _ => isEmptyElim, by simp [logDet, frameCost]⟩
  obtain ⟨a, ha⟩ := exists_frame v g b hε
  let c := (frameCost v g b a - logDet v g b) / Fintype.card ι
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn' := zero_lt_one.trans_le hn
  have hc0 := sub_nonneg.mpr (hg.logDet_le_frameCost b a)
  have hc : 0 ≤ c := div_nonneg hc0 hn'.le
  have hc' : c ≤ ε := (div_le_self hc0 hn).trans (sub_le_iff_le_add'.mpr ha)
  refine ⟨a, fun i => log (g (a i)) - c, fun i => ?_, fun x i => ?_, ?_⟩
  · exact (le_exp_log _).trans (exp_le_exp.mpr (by linear_combination hc'))
  · exact ((hg.auerbach ha).repr_le hg x i).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr <| by linear_combination hc) (hg.nonneg _))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hn'.ne', frameCost]
    ring
theorem IsGauge.logDet_of_framed {g : V → ℝ} (hg : IsGauge v g)
    {b : Basis ι K V} {t} (h : Framed v g b t) :
    logDet v g b ≤ t ∧
    t ≤ logDet v g b + finrank K V * arch v (log (finrank K V)) := by
  constructor <;> apply le_of_small_loss (Fintype.card ι) <;> intro ε hε
  · obtain ⟨a,w,hg',-,he⟩ := h ε hε
    have h' := hg.logDet_le_of_basis a _ hg'
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' + he
  · obtain ⟨a,w,-,hr,he⟩ := h ε hε
    have h' := le_logDet_of_repr (g := g) (v := v) a (fun i => w i - ε) (by simpa)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hg.logDet_change b a] at h'
    linear_combination h' - he
theorem Good.cost_of_framed [Laws P] (hg : Good g) {b : Basis ι K V}
    {T : P → ℝ} {t} (hm : HasMean T t)
    (h : ∀ v, Framed v (g v) b (T v)) :
    cost g ≤ t ∧ t ≤ cost g + finrank K V * log (finrank K V) := by
  have h' v := (hg.isGauge v).logDet_of_framed (h v)
  have hc := hg.hasMean_logDet b
  exact ⟨hc.le hm (fun v => (h' v).1),
    hm.le (hc.add ((hasMean_arch _).const_mul _)) (fun v => (h' v).2)⟩
variable [Fintype κ] [DecidableEq κ]
theorem det_tensorProduct (b a : Basis ι K V) (c d : Basis κ K W) :
    (b.tensorProduct c).det (a.tensorProduct d) =
      b.det a ^ Fintype.card κ * c.det d ^ Fintype.card ι := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Basis.toMatrix_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  rfl
theorem Framed.tensor {g : V → ℝ} {h : W → ℝ}
    {b : Basis ι K V} {c : Basis κ K W}
    {s t} (hs : Framed v g b s) (ht : Framed v h c t)
    (hg : IsSeminorm v g) (hh : IsSeminorm v h) :
    Framed v (tensor v g h) (b.tensorProduct c) (finrank K W * s + finrank K V * t) := by
  intro ε hε
  obtain ⟨a, u, ha, hr, rfl⟩ := hs _ (half_pos hε)
  obtain ⟨d, w, hd, hd', rfl⟩ := ht _ (half_pos hε)
  refine ⟨a.tensorProduct d, fun i => u i.1 + w i.2, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    rw [Basis.tensorProduct_apply,
      show ε + (u i + w j) = (ε/2 + u i) + (ε/2 + w j) by ring, exp_add]
    exact (hg.tensor_tmul_le hh ..).trans
      (mul_le_mul (ha i) (hd j) (hh.nonneg _) (exp_pos _).le)
  · rintro z ⟨i,j⟩
    rw [show ε - (u i + w j) = (ε/2 - u i) + (ε/2 - w j) by ring, exp_add]
    exact tensor_repr_le a d (exp_pos _).le (exp_pos _).le
      (fun x => hr x i) (fun y => hd' y j) z
  · rw [det_tensorProduct, map_mul, map_pow, map_pow,
      log_mul (pow_ne_zero _ (det_pos ..).ne') (pow_ne_zero _ (det_pos ..).ne'),
      log_pow, log_pow, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c,
      Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem Good.cost_tensor [Laws P] [FiniteDimensional K V] [FiniteDimensional K W]
    (hg : Good g) (hh : Good h) :
    cost (fun v => Gauge.tensor v (g v) (h v)) ≤ finrank K W * cost g + finrank K V * cost h ∧
    finrank K W * cost g + finrank K V * cost h ≤
      cost (fun v => Gauge.tensor v (g v) (h v))
      + finrank K (V ⊗[K] W) * log (finrank K (V ⊗[K] W)) := by
  let b := Module.finBasis K V
  let c := Module.finBasis K W
  exact (hg.tensor hh).cost_of_framed
    (((hg.hasMean_logDet b).const_mul _).add ((hh.hasMean_logDet c).const_mul _))
    (fun v => ((hg.isGauge v).framed b).tensor ((hh.isGauge v).framed c)
      (hg.seminorm v) (hh.seminorm v))
theorem det_dualBasis (b a : Basis ι K V) :
    b.dualBasis.det a.dualBasis = (b.det a)⁻¹ := by
  have hi := Basis.det_mul_det b a b
  rw [Basis.det_self] at hi
  rw [← eq_inv_of_mul_eq_one_right hi, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_transpose (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.dualBasis_repr]
theorem Framed.dual {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsGauge v g) :
    Framed v (dual v g) b.dualBasis (-t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨a.dualBasis, fun i => - w i, fun i => ?_, fun f i => ?_, ?_⟩
  · rw [← sub_eq_add_neg]
    exact hg.dual_le (exp_pos _).le (fun x => by simpa using hr x i)
  · rw [Basis.dualBasis_repr, sub_neg_eq_add, mul_comm]
    exact (hg.apply_le_dual f (a i)).trans
      (mul_le_mul_of_nonneg_left (ha i) (hg.dual_nonneg _))
  · rw [Finset.sum_neg_distrib, det_dualBasis, map_inv₀, log_inv]
    ring
theorem Good.cost_dual [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.dual v (g v)) ≤ - cost g ∧
    - cost g ≤ cost (fun v => Gauge.dual v (g v)) + finrank K V * log (finrank K V) := by
  let b := Module.finBasis K V
  have h := hg.dual.cost_of_framed (hg.hasMean_logDet b).neg
    (fun v => ((hg.isGauge v).framed b).dual (hg.isGauge v))
  rwa [show finrank K (V →ₗ[K] K) = _ from Subspace.dual_finrank_eq] at h
theorem det_pi_basis (b a : Basis ι K V) :
    (Pi.basis (fun _ : κ => b)).det (Pi.basis (fun _ : κ => a)) =
      b.det a ^ Fintype.card κ := by
  let e := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm ..)
  have he : (Pi.basis (fun _ : κ => b)).toMatrix (Pi.basis (fun _ : κ => a)) =
      (Matrix.blockDiagonal (fun _ : κ => b.toMatrix a)).submatrix e e := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Basis.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, Matrix.submatrix_apply]
    change (b.repr ((Pi.single j (a l) : κ → V) i)) k = Matrix.blockDiagonal _ (k,i) (l,j)
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Matrix.blockDiagonal_apply_eq, Basis.toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, map_zero, Matrix.blockDiagonal_apply_ne _ _ _ h]
      rfl
  rw [Basis.det_apply, he, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal,
    Finset.prod_const, Finset.card_univ, Basis.det_apply]
theorem Framed.copies {g : V → ℝ} {b : Basis ι K V} {t}
    (ht : Framed v g b t) (hg : IsSeminorm v g) :
    Framed v (copies g) (Pi.basis (fun _ : κ => b)) (Fintype.card κ * t) := by
  intro ε hε
  obtain ⟨a,w,ha,hr,rfl⟩ := ht ε hε
  refine ⟨Pi.basis (fun _ : κ => a), fun i => w i.2, fun i => ?_, fun x i => ?_, ?_⟩
  · rw [Pi.basis_apply, hg.copies_single]
    exact ha _
  · rw [Pi.basis_repr]
    exact (hr ..).trans (mul_le_mul_of_nonneg_left (le_copies ..) (exp_pos _).le)
  · rw [det_pi_basis, map_pow, log_pow, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_sub]
omit [DecidableEq κ] in
theorem Good.cost_copies [Laws P] [FiniteDimensional K V] (hg : Good g) :
    cost (fun v => Gauge.copies (ι := κ) (g v)) ≤ Fintype.card κ * cost g ∧
    Fintype.card κ * cost g ≤ cost (fun v => Gauge.copies (ι := κ) (g v)) +
      finrank K (κ → V) * log (finrank K (κ → V)) := by
  let b := Module.finBasis K V
  exact hg.copies.cost_of_framed ((hg.hasMean_logDet b).const_mul _)
    (fun v => ((hg.isGauge v).framed b).copies (hg.seminorm v))
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Infinity ===
section
/-! # Infinite-place completions, orienting by a square root of -1

* Bridge `Place.inf` completions to Mathlib's `InfinitePlace` completions.
* Real normed-algebra structure, equivalences with ℝ or ℂ as appropriate.
* When `K` contains a square root of -1 (specified using `RootI`),
  `RootI.embedding` and `RootI.equiv` are oriented embeddings to ℂ.
-/

noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place.Infinity

open NumberField.InfinitePlace

variable (v : InfinitePlace K)

def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl

lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl

def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom

lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)

@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)

@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x

variable {v}

def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)

@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _

lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)

def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)

lemma ringEquivComplex_apply (hv : v.IsComplex) (x) :
    ringEquivComplex hv x = embedding v x := rfl

variable (v)

lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩

instance : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]

@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r

variable {v}

def equivReal (hv : v.IsReal) : (Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __ := ringEquivReal hv
  commutes' x := Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))

@[simp] lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x

lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv

@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x

@[simp] lemma equivReal_algebraMap (hv : v.IsReal) (x : K) :
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp)

def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v

lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl

lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v

@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _

@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _

variable (v)

lemma finrank : Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]

instance : FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)

lemma proper : ProperSpace (Place.inf v).Completion := inferInstance

end Place.Infinity

/-- A chosen square root of -1. -/
structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1

lemma RootI.ext {K : Type*} [Field K] {a b : RootI K} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl

namespace RootI
open NumberField.InfinitePlace

variable (i : RootI K) (v : InfinitePlace K)
include i

section
omit i
variable {A B : Type*} [Field A] [Field B]

def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]

@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl

end

omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]

omit [NumberField K] in
lemma mult_eq : v.mult = 2 := mult_isComplex ⟨v, i.isComplex v⟩

lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]

def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose

def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv

def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)

lemma isometry_equiv : Isometry (i.equiv v) :=
  (i.exists_equiv v).choose_spec.1

@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2

@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl

@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x

lemma algEquiv_apply (x) :
    i.algEquiv v x = i.equiv v x := rfl

@[simp] lemma norm_equiv (x) : ‖i.equiv v x‖ = ‖x‖ :=
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x

@[simp] lemma norm_equiv_symm (x) : ‖(i.equiv v).symm x‖ = ‖x‖ := by
  rw [← i.norm_equiv v, RingEquiv.apply_symm_apply]

@[simp] lemma norm_embedding (x) : ‖i.embedding v x‖ = v x := by
  rw [← equiv_algebraMap, norm_equiv, Place.norm_algebraMap]
  rfl

@[simp] lemma mk_embedding : InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)

lemma embedding_injective : Function.Injective i.embedding :=
  Function.LeftInverse.injective (i.mk_embedding)

lemma embedding_eq_iff (σ : K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _, i.embedding_val _⟩
  · rintro ⟨h, hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e, ComplexEmbedding.conjugate_coe_eq, i.embedding_val, Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs

lemma embedding_mk (σ : K →+* ℂ) (hσ : σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl, hσ⟩

lemma embedding_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedding (w.comap f) = ((i.map f).embedding w).comp f := by
  rw [embedding_eq_iff, ← InfinitePlace.comap_mk, mk_embedding]
  exact ⟨rfl, (i.map f).embedding_val w⟩

lemma embedding_map_apply (f : K →+* L) (w : InfinitePlace L) (x : K) :
    (i.map f).embedding w (f x) = i.embedding (w.comap f) x :=
  RingHom.congr_fun (i.embedding_comap f w).symm x

lemma place_abv (w : Place K) : w.abv i.val = 1 := by
  apply (sq_eq_sq₀ (w.abv.nonneg _) zero_le_one).mp
  rw [← map_pow, i.sq]
  simp

lemma infinitePlace_apply : v i.val = 1 := i.place_abv (.inf v)

end RootI

end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Approx ===
section
/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

instance (v : Place K) : ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma denseRange_diagonal (K : Type*) [Field K] [NumberField K] :
    DenseRange (algebraMap K ((v : Place K) → v.Completion)) :=
  denseRange_algebraMap_pi injective_id

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/-- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v

lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩

variable (v : FinPlace K)

lemma approx_integer (a : v.place.Completion) (ha : ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩

lemma exists_abv_eq_norm (a : v.place.Completion) : ∃ x, v.abv x = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩

lemma norm_eq_step {a : v.place.Completion} (ha : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩

lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]

lemma exists_norm_eq_step_zpow (n : ℤ) : ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa⟩

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

-- Name with no local notation involving section variables.
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

/-- Local radius of a fractional ideal: the maximum absolute value it attains. -/
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [if_neg (mul_ne_zero hI hJ), if_neg hI, if_neg hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  if_neg hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma approx_fracIdeal (hI : I ≠ 0) (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ v, ‖a v‖ ≤ v.radius I) {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x ∈ I, ∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v := by
  let R v := if v ∈ s then min (ε v / 2) (v.radius I) else v.radius I
  have ha' : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1 :=
    (eventually_radius hI).mono fun v hv => (ha v).trans hv.le
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · exact (lt_min (half_pos (hε v hv)) (v.radius_pos hI)).trans_le (if_pos hv).symm.le
    · exact (v.radius_pos hI).trans_le (if_neg hv).symm.le
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  obtain ⟨x,hx⟩ := strong_approx a ha' hR (by
    filter_upwards [hs', eventually_radius hI] with v hv e; simp [R,hv,e])
  refine ⟨x, mem_iff_le_radius.mpr fun v => ?_, fun v hv => ?_⟩
  · have h := IsUltrametricDist.norm_add_le_max (algebraMap K _ x - a v) (a v)
    rw [sub_add_cancel, Place.norm_algebraMap] at h
    exact h.trans (max_le ((hx v).trans (by unfold R; split <;> simp)) (ha v))
  · have h := hx v
    simp [R,hv] at h
    exact h.1.trans_lt (half_lt_self (hε v hv))

lemma exists_abv_eq_radius (I : FracIdeal K) : ∃ x ∈ I, v.abv x = v.radius I := by
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨0, by simp, by simp⟩
  choose a ha using (fun w : FinPlace K =>
    show ∃ y : w.place.Completion, ‖y‖ = w.radius I by
      rw [radius_eq _ hI]
      exact w.exists_norm_eq_step_zpow _)
  obtain ⟨x,hx,h⟩ := approx_fracIdeal hI a (fun w => (ha w).le) (Set.finite_singleton v)
    (ε := fun w => w.radius I) (fun w _ => w.radius_pos hI)
  have hlt : ‖algebraMap K _ x - a v‖ < ‖a v‖ := (h v rfl).trans_le (ha v).ge
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, ha, Place.norm_algebraMap] at e
  exact ⟨x,hx,e⟩

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

/-- Round down a log-radius, in steps. -/
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋

@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma exp_lt_step_floorLog_mul (r : ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step := by
  rw [← zpow_add_one₀ v.step_pos.ne', ← not_le, ← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

/-- Fractional ideal of a box. The input should have finite support. -/
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/-! ### Maps on completions -/

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {u : Place M} {v : Place K} {w : Place L}

lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp)

lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : v.Completion →+* E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))

/-- Map on completions when one place extends another. -/
def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _

lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..

lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous

@[simp] lemma map_id (v : Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)

lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp)

lemma map_comp_apply (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  RingHom.congr_fun (map_comp i j h h') _

lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __ := map e.toRingHom h
  invFun := map e.symm.toRingHom (comap_symm_eq e h)
  left_inv := map_symm_apply_apply e h
  right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h)

lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

/-- Not an instance; scalar extension between compatible completions. -/
abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra := (map i h).toAlgebra
  norm_smul_le x y := by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul, norm_map]

lemma mapAlgebra_finite (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    FiniteDimensional v.Completion w.Completion := by
  let := mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _

lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]

lemma map_commutes_real (i : K →+* L) {z : InfinitePlace K} {z' : InfinitePlace L}
    (h : (inf z').comap i = inf z) (y : ℝ) :
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  map_commutes_of_dense Rat.denseRange_cast _ _ _

lemma deg_eq_mul_finrank (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion := by
  subst v
  cases w with
  | inf z =>
    let v := inf (z.comap i)
    let := mapAlgebra (v := v) (w := inf z) i rfl
    have : IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z' := z) (z := z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v, Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p := z.resPrime.val
    have : Fact p.Prime := ⟨z.resPrime.property⟩
    let y : PPlace L p := ⟨z,rfl⟩
    let x := y.comap i
    let := mapAlgebra (v := x.place) (w := y.place) i rfl
    have : IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v := x.place) (w := y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm

section
variable (K) [Algebra K L]

/-- Non-instance for a subfield acting. -/
abbrev subAlgebra (w : Place L) : Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)

omit [NumberField K] in
lemma subAlgebra_tower (w : Place L) :
    letI := w.subAlgebra K
    IsScalarTower K L w.Completion := by
  let := w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end

lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)

end Place

namespace PPlace

variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}

lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)

lemma place_comap (i : K →+* L) (w : PPlace L p) :
    (w.comap i).place = w.place.comap i := rfl

lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm

@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id

lemma comap_comp (j : L →+* M) (i : K →+* L) (u : PPlace M p) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  place_injective (u.place.comap_comp j i)

lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]

lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))

variable [Fact p.Prime]

def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _

lemma map_apply (i : K →+* L) (h : w.comap i = v) (x) :
    map i h x = Place.map i ((comap_eq_iff i).mp h) x := rfl

@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x

@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x

@[simp] lemma map_id (v : PPlace K p) :
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  v.algHom_ext (by simp)

lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  v.algHom_ext (by simp)

def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes' := (map e.toRingHom h).commutes

lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl

@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl

end PPlace

namespace RootI

open Place

variable (i : RootI K) (j : K →+* L) (w : InfinitePlace L)

lemma equiv_map (x : (inf (w.comap j)).Completion) :
    (i.map j).equiv w (Place.map j (w := inf w) (v := inf (w.comap j)) rfl x) =
      i.equiv (w.comap j) x := by
  refine (inf (w.comap j)).denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((isometry_equiv _ _).continuous.comp (continuous_map _ _))
      (isometry_equiv _ _).continuous
  · intro a
    erw [Place.map_algebraMap j (v := inf (w.comap j)) (w := inf w) rfl a]
    exact i.embedding_map_apply j w a

lemma map_equiv_symm (z : ℂ) :
    Place.map j (w := inf w) (v := inf (w.comap j)) rfl ((i.equiv (w.comap j)).symm z) =
      ((i.map j).equiv w).symm z :=
  ((i.map j).equiv w).injective (by rw [equiv_map]; simp)

end RootI

end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
open Filter NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos
theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))
open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal
private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _
private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)
theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w
variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop
theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h
private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1
theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w
theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha
theorem cover_ne {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : fieldLoss K - 50 ≤ mean R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    (y : K) :
    ∃ a : K, a ≠ y ∧ ∀ v, v.abv (a - c v) ≤ exp (R v) := by
  obtain ⟨s, hcard, hs⟩ := cover_many hR hf c hc le_rfl (by rwa [zero_add])
  rw [mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨x, hx, z, hz, hxz⟩ := Finset.one_lt_card.mp hcard
  rcases eq_or_ne x y with rfl | h
  · exact ⟨z, hxz.symm, hs z hz⟩
  · exact ⟨x, h, hs x hx⟩
theorem ScalarCover.assemblyStep : ScalarCover where
  cover hR hf hm c hc := cover_ne hR hf (by linarith) c
    ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv])) _
theorem finite_box {R : Place K → ℝ} (hR : Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))
variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}
theorem ball_mono : Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))
theorem Rounds.mean_nonneg (h : Rounds g E) : 0 ≤ mean E :=
  hasMean_zero.le h.light.hasMean h.nonneg
variable [AddCommGroup V] [Module K V]
theorem Good.zero_mem_ball (hg : Good g) (t) : (0 : V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le
theorem Good.height_le_of_mem (hg : Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)
theorem Good.finite [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (ball g t).Finite := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)
theorem Good.card_pos [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)
def baseLoss (E : Place K → ℝ) : ℝ := fieldLoss K + mean E - 40
theorem Good.cover_smul (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]
theorem Good.represent (hg : Good g) (hE : Rounds g E) (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v
theorem Good.discrete [FiniteDimensional K V] (hg : Good g) :
    DiscreteCost K Set.univ (height g) where
  span := Submodule.span_univ
  finite t := by
    obtain ⟨E, hE⟩ := hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hg.represent hE x
    exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩
theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl
omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))
theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)
theorem Rounds.quotient_line (hE : Rounds g E) (hg : Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light := hE.light
  nonneg := hE.nonneg
  up v hv y := by
    obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z
theorem Good.fiber_many (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact if_pos ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]
private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)
def logCount (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  log (ball g t).ncard / finrank ℚ K
variable [FiniteDimensional K V]
theorem Good.logCount_nonneg (hg : Good g) (t : ℝ) : 0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le
theorem Good.logCount_le_iff (hg : Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]
theorem Good.le_logCount_iff (hg : Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]
theorem Good.fiber_count (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))
theorem Good.eventually_le_logCount (hg : Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN
theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank
theorem Good.finrank_ball (hg : Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)
omit [FiniteDimensional K V] in
theorem Good.half (hg : Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx
def profile (g : Place K → V → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)
theorem Good.bound (hg : Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]
omit [FiniteDimensional K V] in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))
theorem Good.logCount_le (hg : Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))
theorem Good.le_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E) := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  have h (i : Fin (finrank K V)) : ∃ u : Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u, a • b i ∈ ball g (t + baseLoss E - 1) := by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0}, by simp, by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u, hu, hu'⟩ := hg.cover_smul hE (b.ne_zero i)
      (t := t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm, add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u, hu.le, fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff, profile, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add, exp_le_exp, ← arch_add, Fintype.card_fin]
  apply arch_mono
  have hlog : log (finrank K V) ≤ log (finrank K V + 1) := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]
theorem Good.abs_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E := by
  have hL : 2 ≤ loss (finrank K V) E := by
    unfold loss
    linarith [fieldLoss_ge K, hE.mean_nonneg, log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t := t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)
theorem Good.cost_le_sum_min (hg : Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))
theorem Good.sum_minHeight (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'
theorem MinkowskiLaws.assemblyStep : MinkowskiLaws where
  finite := Good.finite
  height_le hg := hg.height_le_of_mem
  represent hg := hg.represent
  discrete := Good.discrete
  sum_minHeight hg := hg.sum_minHeight
  log_count hg := hg.abs_logCount
end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Budget ===
section


/- # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

variable (v : Place K)

/-- Local sup of a tuple (intended for finite range). -/
def abvMax (x : ι → K) : ℝ := ⨆ i, v.abv (x i)

lemma abvMax_nonneg (x : ι → K) : 0 ≤ v.abvMax x :=
  Real.iSup_nonneg (fun _ => v.abv.nonneg _)

@[simp] lemma abvMax_zero : v.abvMax (0 : ι → K) = 0 := by
  simp only [abvMax, Pi.zero_apply, map_zero, Real.iSup_const_zero]

variable {x : ι → K}

lemma le_abvMax (hx : (Set.range x).Finite) (i : ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma abvMax_pos (hx : (Set.range x).Finite) (hx0 : x ≠ 0) : 0 < v.abvMax x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  exact (v.abv.pos hi).trans_le (v.le_abvMax hx i)

lemma exists_eq_abvMax [Nonempty ι] (hx : (Set.range x).Finite) :
    ∃ i, v.abv (x i) = v.abvMax x := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.exists_max_image _ v.abv hx (Set.range_nonempty x)
  exact ⟨i, (v.le_abvMax hx i).antisymm (v.abvMax_le (v.abv.nonneg _) (fun j => h _ ⟨j,rfl⟩))⟩

lemma eventually_abvMax_le_one (hx : (Set.range x).Finite) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ z ∈ Set.range x, v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

lemma eventually_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abvMax x = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  filter_upwards [eventually_abvMax_le_one hx, eventually_one hi] with v hv hv'
  exact hv.antisymm (hv'.symm.le.trans (v.le_abvMax hx i))

lemma hasFiniteMulSupport_abvMax (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x :=
  eventually_cofinite.mp (eventually_abvMax hx hx0)

lemma hasFiniteSupport_log_abvMax (hx : (Set.range x).Finite) :
    HasFiniteSupport fun v : Place K => Real.log (v.abvMax x) := by
  apply (eventually_cofinite (p := fun v : Place K => Real.log (v.abvMax x) = 0)).mp
  by_cases hx0 : x = 0
  · simp [hx0]
  filter_upwards [eventually_abvMax hx hx0] with v hv
  rw [hv, Real.log_one]

lemma abvMax_fin_pow [Nonempty ι] (w : FinPlace K) (hx : (Set.range x).Finite) :
    (fin w).abvMax x ^ w.deg = ⨆ i, w.mathlib (x i) := by
  obtain ⟨i, hi⟩ := (fin w).exists_eq_abvMax hx
  have h j : w.mathlib (x j) ≤ (fin w).abvMax x ^ w.deg := by
    rw [← w.abv_pow_deg]
    exact pow_le_pow_left₀ (w.abv.nonneg _) ((fin w).le_abvMax hx j) _
  refine le_antisymm ?_ (ciSup_le h)
  rw [← hi, abv_fin, w.abv_pow_deg]
  exact le_ciSup (f := fun j => w.mathlib (x j))
    ⟨(fin w).abvMax x ^ w.deg, by rintro _ ⟨j,rfl⟩; exact h j⟩ i

lemma hasFiniteMulSupport_abvMax_pow (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    HasFiniteMulSupport fun v : Place K => v.abvMax x ^ v.deg := by
  refine (hasFiniteMulSupport_abvMax hx hx0).subset ?_
  intro v hv (he : v.abvMax x = 1)
  exact hv (by simp [he])

lemma mulHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Height.mulHeight x = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  have : Nonempty ι := (Function.ne_iff.mp hx0).nonempty
  rw [finprod_split (hasFiniteMulSupport_abvMax_pow hx hx0), NumberField.mulHeight_eq hx0]
  refine congrArg₂ _ rfl ?_
  simp_rw [deg_fin, abvMax_fin_pow _ hx]
  exact (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm

lemma logHeight_eq_finsum (hx : (Set.range x).Finite) :
    Height.logHeight x = ∑ᶠ v : Place K, v.deg * Real.log (v.abvMax x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  rw [Height.logHeight, mulHeight_eq hx hx0,
    Real.log_finprod (fun v => pow_pos (v.abvMax_pos hx hx0) _)]
  simp_rw [Real.log_pow]

lemma logHeight_eq (x : ι → K) (hx : (Set.range x).Finite) :
    Height.logHeight x / Module.finrank ℚ K =
      ∑ᶠ v : Place K, v.weight * Real.log (⨆ i, v.abv (x i)) := by
  rw [logHeight_eq_finsum hx, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [weight, abvMax]
  ring

end Place

lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      w.isNonarchimedean.apply_natCast_le_one

end FinPlace

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

variable {x : ι → K}

namespace Emb

variable {E : Type*} [Field E]

lemma light_log_abvMax (i : K →+* E) (hx : (Set.range x).Finite) :
    light fun σ => Real.log (⨆ j, σ.abv (i (x j))) := by
  simpa only [Place.abvMax, place_abv, abv_comap] using
    light_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

lemma mean_log_abvMax [CharZero E] [Algebra.IsAlgebraic ℚ E]
    (i : K →+* E) (hx : (Set.range x).Finite) :
    mean E (fun σ => Real.log (⨆ j, σ.abv (i (x j)))) =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [Place.logHeight_eq x hx]
  simpa only [Place.abvMax, place_abv, abv_comap] using
    mean_comp_place i _ (Place.hasFiniteSupport_log_abvMax hx)

end Emb

lemma Place.normalized_logHeight_comp {L : Type*} [Field L] [NumberField L]
    (i : K →+* L) (hx : (Set.range x).Finite) :
    Height.logHeight (i ∘ x) / Module.finrank ℚ L =
      Height.logHeight x / Module.finrank ℚ K := by
  rw [← Emb.mean_log_abvMax i hx]
  exact (Emb.mean_log_abvMax (RingHom.id L) (x := i ∘ x)
    (by rw [Set.range_comp]; exact hx.image _)).symm

end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Arithmetic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith Gauge
variable {K X : Type} [Field K] [NumberField K] [Finite X]
def cost (K : Type) [Field K] [NumberField K] : ℝ :=
  |log (discr K)| / Module.finrank ℚ K + 1
theorem rescale {U : X → K} (hU : U ≠ 0)
    {r : Place K → ℝ} {μ : ℝ} (hr : HasMean r μ) (hμ : μ < -cost K)
    (hu : ∀ (v : FinPlace K) (x : X), v.abv (U x) ≤ exp (r (.fin v))) :
    ∃ c : K, c ≠ 0 ∧ (∀ x, IsIntegral ℤ ((c • U) x)) ∧
      ∀ w : InfinitePlace K, w c ≤ exp (-r (.inf w)) := by
  classical
  let R (v : Place K) := if v.IsInf then r v else log (v.abvMax U)
  have hR : Light R := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [Place.eventually_iff_fin.mp
      (Place.eventually_abvMax (Set.finite_range _) hU)] with v hv
    simp [R, hv]
  have pos (v : Place K) := v.abvMax_pos (Set.finite_range _) hU
  have hRle : mean R ≤ μ := hR.hasMean.le hr (by
    rintro (w | v)
    · simp [R]
    · simp only [R, Place.not_isInf_fin, ↓reduceIte]
      exact (log_le_iff_le_exp (pos _)).mpr (Place.abvMax_le _ (exp_pos _).le (hu v)))
  have hm : cost K < mean (fun v => -R v) := by rw [mean_neg hR]; linarith
  have hexp (v : Place K) (hv : ¬ v.IsInf) :
      exp (-R v) = (v.abvMax U)⁻¹ := by rw [exp_neg]; simp [R, hv, exp_log (pos v)]
  have hexact (v : Place K) (hv : ¬ v.IsInf) : ∃ a, v.abv a = exp (-R v) := by
    have : Nonempty X := (Function.ne_iff.mp hU).nonempty
    obtain ⟨x, hx⟩ := v.exists_eq_abvMax (Set.finite_range U)
    exact ⟨(U x)⁻¹, by rw [map_inv₀, hx, hexp v hv]⟩
  obtain ⟨c, hc, h⟩ := exists_small_scalar hR.neg hexact hm
  refine ⟨c, hc, fun x => ?_, fun w => by
    simpa [R, InfinitePlace.coe_apply] using h (.inf w)⟩
  rw [FinPlace.isIntegral_iff]
  intro v
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  have hv := h (.fin v)
  rw [hexp _ (by simp)] at hv
  exact (mul_le_mul hv (Place.le_abvMax _ (Set.finite_range U) x)
    (v.abv.nonneg _) (inv_nonneg.mpr (pos _).le)).trans (inv_mul_cancel₀ (pos _).ne').le
lemma abv_sum_le (v : FinPlace K) {ι : Type} {s : Finset ι} {f : ι → K} {r : ℝ}
    (h : ∀ i ∈ s, v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s, f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos r).le
  · obtain ⟨i, hi, h'⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f hs
    exact h'.trans (h i hi)
open scoped Classical in
private lemma cutoff {r : FinPlace K → ℝ} (hr : ∀ᶠ v in cofinite, r v = 0)
    (w : FinPlace K) (z : X → K) :
    ∃ d : K, ∀ v x, v.abv (((if v = w then 1 else 0) - d) * z x) ≤ exp (r v) := by
  let M (v : FinPlace K) := max 1 (v.place.abvMax z)
  let R v := exp (r v) / M v
  have hM v : 0 < M v := zero_lt_one.trans_le (le_max_left ..)
  have hR v : 0 < R v := div_pos (exp_pos _) (hM v)
  have event : ∀ᶠ v in cofinite, 1 ≤ R v := by
    filter_upwards [hr, Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
    simp [R, M, hv, hv']
  obtain ⟨d, hone, hoff⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun v _ => hR v) hR event
  refine ⟨d, fun v x => ?_⟩
  rw [map_mul]
  have hx : v.abv (z x) ≤ M v :=
    (v.place.le_abvMax (Set.finite_range z) x).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_left hx (v.abv.nonneg _)).trans ((le_div_iff₀ (hM v)).mp ?_)
  by_cases hv : v = w
  · rw [if_pos hv, ← neg_sub, map_neg_eq_map]
    exact (hone v hv).le
  · rw [if_neg hv, zero_sub, map_neg_eq_map]
    exact hoff v hv
lemma glue {s : Finset (FinPlace K)} {r : FinPlace K → ℝ} (hr : ∀ v ∉ s, r v = 0)
    {T : X → K} (hi : ∀ x, IsIntegral ℤ (T x)) {Z : s → X → K}
    (h : ∀ (w : s) x, w.val.abv ((T - Z w) x) ≤ exp (r w)) :
    ∃ d : s → K, ∀ v x, v.abv ((T - ∑ w, d w • Z w) x) ≤ exp (r v) := by
  classical
  have he := s.eventually_cofinite_notMem.mono hr
  choose d hd using fun w : s => cutoff he w (Z w)
  refine ⟨d, fun v x => ?_⟩
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  let y := ∑ w : s, (if v = w then (1 : K) else 0) * Z w x
  rw [← sub_add_sub_cancel (T x) y]
  refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
  · by_cases hv : v ∈ s
    · have hy : y = Z ⟨v, hv⟩ x := by
        unfold y
        rw [Finset.sum_eq_single (⟨v, hv⟩ : s)]
        · simp
        · intro w _ hw
          rw [if_neg (fun e => hw (Subtype.ext e.symm)), zero_mul]
        · simp
      rw [hy]
      exact h ⟨v, hv⟩ x
    · have hy : y = 0 := Finset.sum_eq_zero (fun w _ => by
        rw [if_neg (show v ≠ w from fun e => hv (e ▸ w.property)), zero_mul])
      rw [hy, sub_zero, hr v hv, exp_zero]
      exact (FinPlace.isIntegral_iff _).mp (hi x) v
  · unfold y
    rw [← Finset.sum_sub_distrib]
    exact abv_sum_le v fun w _ => by rw [← sub_mul]; exact hd w v x
lemma hasMean_of_support (s : Finset (FinPlace K))
    {r : Place K → ℝ} (hr : ∀ v ∉ s, r (.fin v) = 0) :
    HasMean r ((∑ v : s, v.val.place.weight * r (.fin v)) +
      ∑ w : InfinitePlace K, (Place.inf w).weight * r (.inf w)) := by
  have h : Light r := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    exact s.eventually_cofinite_notMem.mono hr
  refine ⟨h, ?_⟩
  have hs : Function.HasFiniteSupport fun v => v.weight * r v :=
    h.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs, add_comm,
    finsum_eq_sum_of_support_subset _ (s := s), ← Finset.sum_attach]
  · rfl
  · intro v hv
    by_contra hv'
    exact hv (by simp only [hr v hv', mul_zero])
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real
def toll (s : Finset Plane) : ℝ := Flat.width s * log 2
variable {K X : Type} [Field K] {n : ℕ}
private def count (f : Fin n → Bool) : ℝ := ∑ i, cond (f i) (1 : ℝ) 0
private lemma sum_letters (f : Fin n → Bool) (a d : ℝ) :
    ∑ i, cond (f i) (a + d) a = n * a + count f * d := by
  have h (b : Bool) : cond b (a + d) a = a + cond b 1 0 * d := by cases b <;> simp
  simp_rw [h]
  simp only [Finset.sum_add_distrib, count, Finset.sum_mul, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
section
variable (E Z : X → K)
private def part (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    (Fin n → X) → K :=
  ∑ f, if P f then tpi (fun i => cond (f i) Z E) else 0
def low (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  part E Z (fun f => count f < n * θ)
def high (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  part E Z (fun f => ¬ count f < n * θ)
lemma tpow_split (n : ℕ) (θ : ℝ) :
    tpow (E + Z) n = low E Z n θ + high E Z n θ := by
  unfold low high part
  rw [← Finset.sum_add_distrib]
  funext x
  rw [Finset.sum_apply]
  have h (i : Fin n) : (E + Z) (x i) = ∑ b, cond b Z E (x i) := by simp [add_comm]
  simp_rw [tpow_apply, h, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : count f < n * θ <;> simp [hf]
end
variable {E Z : X → K} {a d : ℝ}
private lemma cost_low {θ : ℝ} {f : Fin n → Bool} (hf : count f < n * θ) (hd : 0 ≤ d) :
    n * a + count f * d ≤ n * (a + θ * d) := by
  rw [mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hf.le hd)
lemma fin_low [NumberField K] (n : ℕ) (θ : ℝ) (v : FinPlace K) (hd : 0 ≤ d)
    (hE : ∀ x, v.abv (E x) ≤ exp a)
    (hZ : ∀ x, v.abv (Z x) ≤ exp (a + d)) (x) :
    v.abv (low E Z n θ x) ≤ exp (n * (a + θ * d)) := by
  rw [low, part, Finset.sum_apply]
  refine abv_sum_le v (fun f _ => ?_)
  split
  · rename_i hf
    refine le_trans ?_ (exp_le_exp.mpr (cost_low hf hd))
    rw [← sum_letters, exp_sum, tpi_apply, map_prod]
    refine Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun i _ => ?_)
    cases f i
    · exact hE _
    · exact hZ _
  · simpa using (exp_pos _).le
variable [Finite X]
private lemma arch_part (w : InfinitePlace K)
    (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp (a + d))
    {r : ℝ} (hr : ∀ f, P f → n * a + count f * d ≤ n * r) :
    archEu w (part E Z P) ≤ exp (n * (r + log 2)) := by
  refine (archEu_sum_le w _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (exp (n * r)) ?_).trans_eq ?_
  · intro f _
    split
    · rename_i hf
      refine le_trans ?_ (exp_le_exp.mpr (hr f hf))
      rw [← sum_letters, exp_sum, archEu_tpi]
      refine Finset.prod_le_prod (fun _ _ => archEu_nonneg ..) (fun i _ => ?_)
      cases f i
      · exact hE
      · exact hZ
    · simpa using (exp_pos _).le
  · rw [add_comm, mul_add, exp_add, exp_nat_mul (log 2), exp_log (by norm_num)]
    simp
lemma arch_low (n : ℕ) (θ : ℝ) (w : InfinitePlace K) (hd : 0 ≤ d)
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp (a + d)) :
    archEu w (low E Z n θ) ≤ exp (n * (a + θ * d + log 2)) :=
  arch_part _ _ hE hZ (fun _ hf => cost_low hf hd)
lemma arch_high (n : ℕ) (θ : ℝ) (w : InfinitePlace K)
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp a) :
    archEu w (high E Z n θ) ≤ exp (n * (a + log 2)) :=
  arch_part (d := 0) _ _ hE (by simpa) (by simp)
lemma val_high (n : ℕ) (θ : ℝ) {s : Finset Plane}
    {H : ColdPrice K} {L : Layout Plane X}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {p g : ℝ} (hg : 0 ≤ g) (hE : H.val L E ≤ ↑p) (hZ : H.val L Z ≤ ↑(p - g)) :
    H.val (L.pow n) (high E Z n θ) ≤ ↑((n : ℝ) * (p - θ * g + toll s)) := by
  unfold high part
  refine (H.val_sum_le hs ((L.supp_pow n).trans hL)
    (b := ↑((n : ℝ) * (p - θ * g))) ?_).trans_eq ?_
  · intro f
    split
    · rename_i hf
      have h : n * p + count f * (-g) ≤ n * (p - θ * g) := by
        linarith only [mul_le_mul_of_nonneg_right (not_lt.mp hf) hg]
      refine le_trans ?_ (WithBot.coe_le_coe.mpr h)
      rw [← sum_letters, WithBot.coe_sum, Layout.pow, H.val_tpi]
      refine Finset.sum_le_sum (fun i _ => ?_)
      cases f i
      · exact hE
      · exact hZ
    · simp
  · rw [← WithBot.coe_add, WithBot.coe_eq_coe]
    simp [log_pow, toll]
    ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}
private lemma val_smul_eq (H : ColdPrice K) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (T) : H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]
private lemma val_smul_le (H : ColdPrice K) (L : Layout Plane X)
    (c : K) (T) : H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (val_smul_eq _ _ hc _).le
private lemma val_tpow_eq (n : ℕ) (hp : H.val L T = ↑h) :
    H.val (L.pow n) (tpow T n) = ↑(n * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]
private lemma arch_tpow_le (n : ℕ) {w : InfinitePlace K} {a : ℝ} (ha : archEu w T ≤ exp a) :
    archEu w (tpow T n) ≤ exp (n * a) := by
  rw [archEu_tpow, exp_nat_mul]
  exact pow_le_pow_left₀ (archEu_nonneg ..) ha _
private lemma gap_gt (hθ : θ ∈ Set.Ioo 0 1) {b : ℝ} (hb : 0 ≤ b)
    (hg : 2 * b + 1 ≤ θ * g) : b < g :=
  lt_of_mul_lt_mul_left (by
    linarith only [hg, hb, mul_le_mul_of_nonneg_right hθ.2.le hb]) hθ.1.le
private lemma stability (hs : S.Nonempty) (hL : L.supp ⊆ S) (hb : 0 ≤ toll S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g)) (hg : toll S < g) :
    ↑(h - toll S) ≤ H.val L (T - Z) ∧ H.val L (T - Z) ≤ ↑(h + toll S) := by
  constructor
  · have hbound : ↑(h - toll S) ≤ max (H.val L (T - Z)) (H.val L Z) := by
      have h' := H.val_add_le hs hL (T - Z) Z
      rw [sub_add_cancel, hp] at h'
      apply WithBot.le_of_add_le_add_right (z := ↑(toll S)) (by simp)
      rw [← WithBot.coe_add, sub_add_cancel]
      exact h'
    have hlt : H.val L Z < ↑(h - toll S) :=
      hz.trans_lt (WithBot.coe_lt_coe.mpr (by linarith only [hg]))
    exact (le_max_iff.mp hbound).resolve_right hlt.not_ge
  · rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
    refine (H.val_add_le hs hL ..).trans (add_le_add (max_le hp.le ?_) le_rfl)
    exact (val_smul_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hg, hb])))
variable [NumberField K]
private structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))
private lemma Pair.amplify (p : Pair H L T Z r h g)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hi : ∀ x, IsIntegral ℤ (T x)) (n : ℕ) :
    Pair H (L.pow n) (tpow T n) (high (T - Z) Z n θ)
      (fun v => n * (r v + θ * |r v|)) (n * h) n where
  price := val_tpow_eq n p.price
  arch w := arch_tpow_le n ((p.arch w).trans (exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg hθ.1.le (abs_nonneg _)))))
  fin v x := by
    have he := tpow_split (T - Z) Z n θ
    rw [sub_add_cancel] at he
    rw [he, add_sub_cancel_right]
    refine fin_low _ _ _ (abs_nonneg _) (p.fin v) (fun y => ?_) _
    rw [show Z y = T y + -((T - Z) y) by simp]
    refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
    · exact ((FinPlace.isIntegral_iff _).mp (hi y) v).trans
        (one_le_exp_iff.mpr (by linarith only [neg_le_abs (r (.fin v))]))
    · rw [map_neg_eq_map]
      exact (p.fin v y).trans (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))
  cheap := by
    have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
    have hg := gap_gt hθ hb hgap
    have hu := (stability hs hL hb p.price p.cheap hg).2
    have hz : H.val L Z ≤ ↑(h + toll S - g) :=
      p.cheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hb]))
    refine (val_high n θ hs hL (hb.trans hg.le) hu hz).trans (WithBot.coe_le_coe.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)]
private lemma Pair.endgame (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    {D : ℝ} (hD : 0 ≤ D) (hz : ∀ w, archEu w Z ≤ exp (r (.inf w) + D))
    (hr : HasMean r μ) (hμ : μ + (θ * D + log 2 + 1) < -cost K) : False := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have hg := gap_gt hθ hb hgap
  have hexpensive := (stability hs hL hb p.price p.cheap hg).1
  have hnz : T - Z ≠ 0 := fun e => by simp [e] at hexpensive
  let extra := θ * D + log 2 + 1
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (hr.add (hasMean_arch extra)) hμ (by
    simpa [Gauge.arch] using p.fin)
  let Y := c • (T - Z)
  have hy : h - toll S ≤ H.real L Y := by
    refine WithBot.coe_le_coe.mp (le_trans ?_ (H.val_le_real L Y))
    rwa [val_smul_eq H L hc]
  apply ho L (T := Y) (smul_ne_zero hc hnz) hi
  intro n
  refine ⟨_, _, (show Y = c • T + (-c) • Z by simp [Y, smul_sub, sub_eq_add_neg]) ▸
    tpow_split (c • T) ((-c) • Z) n θ, ?_, ?_⟩
  · intro w
    have hc' : w c ≤ exp (-(r (.inf w) + extra)) := by simpa [Gauge.arch] using hw w
    have he : archEu w (c • T) ≤ exp (-extra) := by
      rw [archEu_smul]
      refine (mul_le_mul hc' (p.arch w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    have he' : archEu w ((-c) • Z) ≤ exp (-extra + D) := by
      rw [neg_smul, archEu_neg, archEu_smul]
      refine (mul_le_mul hc' (hz w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    exact (arch_low n θ w hD he he').trans_eq (congrArg exp (by dsimp [extra]; ring))
  · refine (val_high n θ hs hL (hb.trans hg.le)
      ((val_smul_le ..).trans p.price.le) ((val_smul_le ..).trans p.cheap)).trans ?_
    exact WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hy, hgap]) (Nat.cast_nonneg n))
private lemma small (hμ : μ < 0) (x : ℝ) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, μ + t * x < 0 := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have ht : Tendsto (fun t => μ + t * x) (𝓝[>] 0) (𝓝 (μ + 0 * x)) :=
    (continuous_const.add (continuous_id'.mul continuous_const)).continuousAt.continuousWithinAt
  rw [zero_mul, add_zero] at ht
  exact (h₁.and (ht.eventually (gt_mem_nhds hμ))).exists
private lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b < n * a :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop b
omit [Finite X] in
private lemma arch_bound (r : Place K → ℝ) (E Z : X → K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w,
      max (archEu w E) (archEu w Z) ≤ exp (r (.inf w) + D) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun w =>
    max (archEu w E) (archEu w Z) - r (.inf w)).bddAbove
  refine ⟨max d 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hd (Set.mem_range_self w), le_max_left d 0]
private lemma Pair.obstruction (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hr : HasMean (fun v => r v + θ * |r v|) μ) (hμ : μ < 0) : False := by
  obtain ⟨D, hD, hw⟩ := arch_bound r (T - Z) Z
  obtain ⟨θ', hθ', hμ'⟩ := small hμ (D + log 2)
  obtain ⟨n, hgap', hn⟩ := ((large hθ'.1 (2 * toll S + 1)).and
    (large (neg_pos.mpr hμ') (cost K + log 2 + 1))).exists
  rw [mul_comm _ θ'] at hgap'
  have hD' : 0 ≤ n * (D + log 2) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hD (log_nonneg (by norm_num)))
  refine (p.amplify hs hL hθ hgap hi n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' hgap'.le hD' ?_ (hr.const_mul n) (by linarith only [hn])
  intro w
  obtain ⟨he, hz⟩ := max_le_iff.mp (hw w)
  refine (arch_high n θ w he hz).trans (exp_le_exp.mpr ?_)
  linarith only [mul_nonneg (Nat.cast_nonneg n)
    (mul_nonneg hθ.1.le (abs_nonneg (r (.inf w))))]
theorem archOnly_height (ho : ArchOnly H) : H.height := by
  classical
  intro X _ L T hT hi s a δ hδ hfreq
  let r : Place K → ℝ
    | .inf w => log (archEu w T)
    | .fin v => if hv : v ∈ s then a ⟨v, hv⟩ else 0
  have rin (v : s) : r (.fin v) = a v := dif_pos v.property
  have rout (v : FinPlace K) (hv : v ∉ s) : r (.fin v) = 0 := dif_neg hv
  have hr := hasMean_of_support s rout
  simp_rw [rin] at hr
  apply le_of_not_gt
  intro hneg
  obtain ⟨θ, hθ, hsmall⟩ := small hneg (mean fun v => |r v|)
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := by simp [S]
  let C := Flat.width S * log (Fintype.card s)
  have he : ∀ᶠ n : ℕ in atTop, 2 * toll S + 1 ≤ θ * (n * δ - C) := by
    filter_upwards [large (mul_pos hθ.1 hδ) (2 * toll S + 1 + θ * C)] with n hn
    linarith only [hn]
  obtain ⟨n, ha, hgap, hn⟩ := (hfreq.and_eventually (he.and (eventually_gt_atTop 0))).exists
  have hL' := (L.supp_pow n).trans hL
  have hi' (x) : IsIntegral ℤ (tpow T n x) :=
    IsIntegral.prod _ (fun i _ => hi (x i))
  choose Z hz hf using ha
  obtain ⟨d, hd⟩ := glue (Z := Z) (r := fun v => n * r (.fin v))
    (fun v hv => by rw [rout v hv, mul_zero]) hi' (by simpa only [rin])
  have p : Pair H (L.pow n) (tpow T n) (∑ v, d v • Z v)
      (fun v => n * r v) (n * H.real L T) (n * δ - C) := by
    refine ⟨val_tpow_eq n (H.val_eq_real L hT), ?_, hd, ?_⟩
    · refine (H.val_sum_le hs hL' (fun v => (val_smul_le ..).trans (hz v))).trans_eq ?_
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]
      dsimp only [C]
      ring
    · exact fun w => arch_tpow_le n (exp_log (archEu_pos w hT)).symm.le
  have hr' := hr.add (hr.light.abs.hasMean.const_mul θ)
  refine p.obstruction ho hs hL' hθ hgap hi' ?_
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hsmall)
  have heq : (fun v => n * r v + θ * |n * r v|) = (fun v => n * (r v + θ * |r v|)) := by
    funext v
    rw [abs_mul, Nat.abs_cast]
    ring
  rw [heq]
  exact hr'.const_mul n
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end


theorem OMA.solution : OMA.R_mo_262396_R2_H1_R1_H3_R1_H1_R1.H4 := by
  intro hLaws hAmp K _ h
  obtain ⟨H, ho, ht⟩ :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.exists_of_heightObstruction
      (OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction.of_estimates hLaws hAmp) K h
  exact ⟨H, OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.archOnly_height ho, ht⟩
