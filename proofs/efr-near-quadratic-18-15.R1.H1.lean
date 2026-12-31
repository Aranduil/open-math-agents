import OMAReductions.R_efr_near_quadratic_18_15_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Proof of step H1 of reduction R1 for efr-near-quadratic-18-15

Credit: @chelindos-eng

Proves both conjuncts of `OMA.R_efr_near_quadratic_18_15_R1.H1`:
1. `exists_behrend_pair_subset`: for every `C ≥ 1` and sufficiently large `p`, constructs a
   pair set `P ⊆ S_B × S_B` over `ZMod p` with `S_B` strictly `(2C)`-convex-independent,
   `S_diff ⊇ {y - x : (x, y) ∈ P}` strictly `C`-convex-independent, and
   `p² * exp(-(18 + 9 log(4C)) * √(log p)) ≤ |P|`.
2. `exists_minimal_3partite`: any 3-partite 3-uniform `(6, 3)`-free hypergraph on `Fin (3 * m)`
   that is not `(18, 15)`-free contains a minimal `(e + 3, e)` subhypergraph `F` with
   `e ∈ {6, 8, 9, 10, 11, 12, 13, 14, 15}`, `|V(F)| = e + 3`, minimum degree `δ(F) ≥ 2`,
   and `2 * |V_i(F)| ≤ e` for every part `i : Fin 3`.
-/

namespace EFR1815R1H1

/-- Strict `C`-convex-independence of a subset `S ⊆ ZMod p`:
any equality `∑ w_j s_j = (∑ w_j) s₀` with `w_j : ℕ`, `∑ w_j ≤ C`, and `s_j, s₀ ∈ S`
forces `s_j = s₀` for every `j` with `w_j > 0`. -/
def IsConvexIndep {p : ℕ} (C : ℕ) (S : Finset (ZMod p)) : Prop :=
  ∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S) →
  ∀ s₀ ∈ S, ∀ (w : Fin m → ℕ), ∑ j, w j ≤ C →
    ∑ j : Fin m, (w j : ZMod p) * s j = ((∑ j : Fin m, w j : ℕ) : ZMod p) * s₀ →
    ∀ j : Fin m, 0 < w j → s j = s₀

lemma IsConvexIndep.mono {p C₁ C₂ : ℕ} {S : Finset (ZMod p)} (h : C₁ ≤ C₂)
    (hS : IsConvexIndep C₂ S) : IsConvexIndep C₁ S :=
  fun s hs s₀ hs₀ w hw heq => hS s hs s₀ hs₀ w (le_trans hw h) heq

lemma IsConvexIndep.three_ap_free {p C : ℕ} {S : Finset (ZMod p)} (hC : 2 ≤ C)
    (hS : IsConvexIndep C S) {a b c : ZMod p} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hap : a + c = 2 * b) : a = b ∧ c = b := by
  have h := hS (![a, c]) (fun j => by fin_cases j <;> simpa) b hb (![1, 1])
    (by simp [Fin.sum_univ_two]; omega)
    (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_one, one_mul, Nat.cast_add]
      simpa [one_add_one_eq_two] using hap)
  exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩

section BehrendSphere

/-- Squared Euclidean norm of a digit vector. -/
def sqNorm {k D : ℕ} (a : Fin k → Fin D) : ℕ :=
  ∑ i : Fin k, (a i : ℕ) ^ 2

/-- Euclidean inner product of two digit vectors. -/
def innerProd {k D : ℕ} (a b : Fin k → Fin D) : ℕ :=
  ∑ i : Fin k, (a i : ℕ) * (b i : ℕ)

/-- Digit vectors in `{0, ..., D-1}^k` lying on the sphere of squared radius `R`. -/
def sphereFiber (k D R : ℕ) : Finset (Fin k → Fin D) :=
  Finset.univ.filter (fun a => sqNorm a = R)

/-- Base-`B` integer value of a digit vector `a : Fin k → Fin D`. -/
def digitVal {k D : ℕ} (B : ℕ) (a : Fin k → Fin D) : ℕ :=
  ∑ i : Fin k, (a i : ℕ) * B ^ (i : ℕ)

/-- Strict upper bound for base-`B` expansions with digits `< B`. -/
lemma sum_mul_pow_lt {B : ℕ} :
    ∀ {k : ℕ} (c : Fin k → ℕ), (∀ i, c i < B) →
      ∑ i : Fin k, c i * B ^ (i : ℕ) < B ^ k
  | 0, _, _ => by simp
  | k + 1, c, hc => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have htail : ∑ i : Fin k, c i.succ * (B * B ^ (i : ℕ)) =
        B * ∑ i : Fin k, c i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [htail]
    have h0 : c 0 < B := hc 0
    have hlt : ∑ i : Fin k, c i.succ * B ^ (i : ℕ) < B ^ k :=
      sum_mul_pow_lt (fun i => c i.succ) (fun i => hc i.succ)
    have hle : ∑ i : Fin k, c i.succ * B ^ (i : ℕ) + 1 ≤ B ^ k := hlt
    calc
      c 0 + B * ∑ i : Fin k, c i.succ * B ^ (i : ℕ)
          < B + B * ∑ i : Fin k, c i.succ * B ^ (i : ℕ) := by omega
      _ = B * (∑ i : Fin k, c i.succ * B ^ (i : ℕ) + 1) := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_left B hle

/-- Uniqueness of base-`B` expansions when every digit is strictly less than `B`. -/
lemma base_unique {B : ℕ} :
    ∀ {k : ℕ} (c₁ c₂ : Fin k → ℕ),
      (∀ i, c₁ i < B) → (∀ i, c₂ i < B) →
      ∑ i : Fin k, c₁ i * B ^ (i : ℕ) = ∑ i : Fin k, c₂ i * B ^ (i : ℕ) →
      ∀ i, c₁ i = c₂ i
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | k + 1, c₁, c₂, h₁, h₂, heq, i => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h₁ 0)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have ht1 : ∑ j : Fin k, c₁ j.succ * (B * B ^ (j : ℕ)) =
        B * ∑ j : Fin k, c₁ j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have ht2 : ∑ j : Fin k, c₂ j.succ * (B * B ^ (j : ℕ)) =
        B * ∑ j : Fin k, c₂ j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [ht1, ht2] at heq
    have h0 : c₁ 0 = c₂ 0 := by
      have hm := congrArg (· % B) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ 0),
        Nat.mod_eq_of_lt (h₂ 0)] at hm
      exact hm
    have htail_eq : ∑ j : Fin k, c₁ j.succ * B ^ (j : ℕ) =
        ∑ j : Fin k, c₂ j.succ * B ^ (j : ℕ) := by
      have : B * ∑ j : Fin k, c₁ j.succ * B ^ (j : ℕ) =
          B * ∑ j : Fin k, c₂ j.succ * B ^ (j : ℕ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB this
    refine Fin.cases h0 ?_ i
    intro j
    exact base_unique (fun j => c₁ j.succ) (fun j => c₂ j.succ)
      (fun j => h₁ j.succ) (fun j => h₂ j.succ) htail_eq j

/-- Every digit vector `a : Fin k → Fin D` has squared norm strictly in `range (k * D ^ 2 + 1)`. -/
lemma sqNorm_lt {k D : ℕ} (a : Fin k → Fin D) : sqNorm a < k * D ^ 2 + 1 := by
  have hle : sqNorm a ≤ ∑ _i : Fin k, D ^ 2 :=
    Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (le_of_lt (a i).isLt) 2
  simp [Finset.sum_const, Fintype.card_fin] at hle
  omega

/-- Pigeonhole principle: some sphere radius `R ≤ k * D ^ 2` captures at least
`D ^ k / (k * D ^ 2 + 1)` digit vectors. -/
lemma exists_good_radius (k D : ℕ) :
    ∃ R ∈ Finset.range (k * D ^ 2 + 1),
      D ^ k ≤ (k * D ^ 2 + 1) * (sphereFiber k D R).card := by
  have hne : (Finset.range (k * D ^ 2 + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image (Finset.range (k * D ^ 2 + 1))
    (fun r => (sphereFiber k D r).card) hne
  refine ⟨R, hR, ?_⟩
  have hpart : (Finset.univ : Finset (Fin k → Fin D)).card =
      ∑ r ∈ Finset.range (k * D ^ 2 + 1), (sphereFiber k D r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp [sphereFiber]
      exact Nat.le_of_lt_succ (sqNorm_lt a)
    · intro r₁ _ r₂ _ hne'
      change Disjoint (sphereFiber k D r₁) (sphereFiber k D r₂)
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [sphereFiber, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hne' (ha₁.symm.trans ha₂)
  have hcard : (Finset.univ : Finset (Fin k → Fin D)).card = D ^ k := by
    simp [Fintype.card_fin]
  calc
    D ^ k = ∑ r ∈ Finset.range (k * D ^ 2 + 1), (sphereFiber k D r).card := by
      rw [← hcard, hpart]
    _ ≤ ∑ _r ∈ Finset.range (k * D ^ 2 + 1), (sphereFiber k D R).card :=
      Finset.sum_le_sum fun r hr => hmax r hr
    _ = (k * D ^ 2 + 1) * (sphereFiber k D R).card := by
      simp [Finset.sum_const, Finset.card_range]

/-- Behrend dimension `k(p) = max 1 ⌊√(log₂ p)⌋`. -/
def behrendDim (p : ℕ) : ℕ :=
  max 1 (Nat.sqrt (Nat.log 2 p))

/-- Largest digit bound `D ≤ p` such that `C * (C * D) ^ k ≤ p`. -/
def behrendDigit (p C k : ℕ) : ℕ :=
  Nat.findGreatest (fun D => C * (C * D) ^ k ≤ p) p

/-- A pigeonhole-optimal sphere radius for `(k, D)`. -/
noncomputable def behrendRadius (k D : ℕ) : ℕ :=
  Classical.choose (exists_good_radius k D)

lemma behrendRadius_mem (k D : ℕ) :
    behrendRadius k D ∈ Finset.range (k * D ^ 2 + 1) :=
  (Classical.choose_spec (exists_good_radius k D)).1

lemma behrendRadius_le (k D : ℕ) : behrendRadius k D ≤ k * D ^ 2 :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (behrendRadius_mem k D))

lemma behrendRadius_card_ge (k D : ℕ) :
    D ^ k ≤ (k * D ^ 2 + 1) * (sphereFiber k D (behrendRadius k D)).card :=
  (Classical.choose_spec (exists_good_radius k D)).2

lemma behrendDigit_spec (p C k : ℕ) :
    C * (C * behrendDigit p C k) ^ k ≤ p ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    unfold behrendDigit
    exact Nat.findGreatest_spec (P := fun D => C * (C * D) ^ k ≤ p)
      (Nat.zero_le p) (by rw [mul_zero, zero_pow hk, mul_zero]; exact Nat.zero_le p)

lemma behrendDigit_spec_of_pos {p C k : ℕ} (hk : 1 ≤ k) :
    C * (C * behrendDigit p C k) ^ k ≤ p :=
  (behrendDigit_spec p C k).resolve_right (by omega)

/-- Generic Behrend sphere set in `ZMod p` for explicit parameters `(C, k, D, R)`. -/
def behrendSetOf (p C k D R : ℕ) : Finset (ZMod p) :=
  (sphereFiber k D R).image (fun a => (digitVal (C * D) a : ZMod p))

/-- The concrete Behrend sphere set `S_Behrend(p, C) ⊆ ZMod p`. -/
noncomputable def behrendSet (p C : ℕ) : Finset (ZMod p) :=
  let k := behrendDim p
  let D := behrendDigit p C k
  behrendSetOf p C k D (behrendRadius k D)

/-- `digitVal (C * D)` is bounded strictly by `(C * D) ^ k`. -/
lemma digitVal_lt {C k D : ℕ} (hC : 1 ≤ C) (a : Fin k → Fin D) :
    digitVal (C * D) a < (C * D) ^ k :=
  sum_mul_pow_lt (fun i => (a i : ℕ)) fun i =>
    lt_of_lt_of_le (a i).isLt (by simpa using Nat.mul_le_mul_right D hC)

/-- Injectivity of the base-`C*D` encoding into `ZMod p` whenever `C * (C * D) ^ k ≤ p`. -/
lemma digitVal_injOn {p C k D : ℕ} (hC : 1 ≤ C) (hp : C * (C * D) ^ k ≤ p)
    {a b : Fin k → Fin D} (hab : (digitVal (C * D) a : ZMod p) = (digitVal (C * D) b : ZMod p)) :
    a = b := by
  have hltA : digitVal (C * D) a < p :=
    lt_of_lt_of_le (digitVal_lt hC a) (by
      calc (C * D) ^ k = 1 * (C * D) ^ k := (one_mul _).symm
        _ ≤ C * (C * D) ^ k := Nat.mul_le_mul_right _ hC
        _ ≤ p := hp)
  have hltB : digitVal (C * D) b < p :=
    lt_of_lt_of_le (digitVal_lt hC b) (by
      calc (C * D) ^ k = 1 * (C * D) ^ k := (one_mul _).symm
        _ ≤ C * (C * D) ^ k := Nat.mul_le_mul_right _ hC
        _ ≤ p := hp)
  have heq : digitVal (C * D) a = digitVal (C * D) b := by
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt hltA, ZMod.val_natCast_of_lt hltB] at hv
  funext i
  exact Fin.ext (base_unique (fun j => (a j : ℕ)) (fun j => (b j : ℕ))
    (fun j => lt_of_lt_of_le (a j).isLt (by simpa using Nat.mul_le_mul_right D hC))
    (fun j => lt_of_lt_of_le (b j).isLt (by simpa using Nat.mul_le_mul_right D hC))
    heq i)

lemma behrendSetOf_card_eq {p C k D R : ℕ} (hC : 1 ≤ C) (hp : C * (C * D) ^ k ≤ p) :
    (behrendSetOf p C k D R).card = (sphereFiber k D R).card :=
  Finset.card_image_of_injOn fun _ _ _ _ hab => digitVal_injOn hC hp hab

/-- Exact weighted sum-of-squares identity on an integer sphere:
if every `v_j ∈ ℤ^k` has `∑_i v_{ji}^2 = T`, and `∑_j w_j v_{ji} = (∑_j w_j) v_{0i}` for all `i`,
then `w_j > 0 → v_j = v_0`. -/
lemma int_sphere_convex_indep {k m : ℕ} {T : ℤ}
    (v : Fin m → Fin k → ℤ) (hv : ∀ j, ∑ i : Fin k, (v j i) ^ 2 = T)
    (v₀ : Fin k → ℤ) (hv₀ : ∑ i : Fin k, (v₀ i) ^ 2 = T)
    (w : Fin m → ℕ)
    (hcoord : ∀ i : Fin k, ∑ j : Fin m, (w j : ℤ) * v j i =
      ((∑ j : Fin m, w j : ℕ) : ℤ) * v₀ i) :
    ∀ j : Fin m, 0 < w j → v j = v₀ := by
  have hzero :
      ∑ j : Fin m, (w j : ℤ) * ∑ i : Fin k, (v j i - v₀ i) ^ 2 = 0 := by
    have hexpand : ∀ j : Fin m,
        (w j : ℤ) * ∑ i : Fin k, (v j i - v₀ i) ^ 2 =
        (w j : ℤ) * (∑ i : Fin k, (v j i) ^ 2) -
        2 * (∑ i : Fin k, v₀ i * ((w j : ℤ) * v j i)) +
        (w j : ℤ) * (∑ i : Fin k, (v₀ i) ^ 2) := by
      intro j
      have hterm : ∑ i : Fin k, (v j i - v₀ i) ^ 2 =
          (∑ i : Fin k, (v j i) ^ 2) -
          2 * (∑ i : Fin k, v₀ i * v j i) +
          (∑ i : Fin k, (v₀ i) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hterm, mul_add, mul_sub]
      have hmid_j : (w j : ℤ) * (2 * ∑ i : Fin k, v₀ i * v j i) =
          2 * ∑ i : Fin k, v₀ i * ((w j : ℤ) * v j i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmid_j]
    simp_rw [hexpand, hv, hv₀]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_comm]
    have hmid :
        ∑ i : Fin k, ∑ j : Fin m, v₀ i * ((w j : ℤ) * v j i) =
        (∑ j : Fin m, (w j : ℤ)) * T := by
      calc
        ∑ i : Fin k, ∑ j : Fin m, v₀ i * ((w j : ℤ) * v j i)
            = ∑ i : Fin k, v₀ i * ∑ j : Fin m, (w j : ℤ) * v j i :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin k, v₀ i * (((∑ j : Fin m, w j : ℕ) : ℤ) * v₀ i) :=
              Finset.sum_congr rfl fun i _ => by rw [hcoord i]
        _ = (∑ j : Fin m, (w j : ℤ)) * ∑ i : Fin k, (v₀ i) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        _ = (∑ j : Fin m, (w j : ℤ)) * T := by rw [hv₀]
    rw [hmid]
    ring
  intro j hwj
  have hterm : (w j : ℤ) * ∑ i : Fin k, (v j i - v₀ i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).mp
      hzero j (Finset.mem_univ j)
  have hsum_i : ∑ i : Fin k, (v j i - v₀ i) ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (by exact_mod_cast Nat.ne_of_gt hwj)
  funext i
  have hi : (v j i - v₀ i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => sq_nonneg _).mp
      hsum_i i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hi]

/-- **Strict `C`-convex-independence** for `behrendSetOf`. -/
theorem behrendSetOf_convex_indep {p C k D R : ℕ}
    (hC : 1 ≤ C) (hp : C * (C * D) ^ k ≤ p) :
    IsConvexIndep C (behrendSetOf p C k D R) := by
  intro m s hs s₀ hs₀ w hw heq
  by_cases hD : D = 0
  · subst hD
    cases k with
    | zero =>
      have : ∀ x ∈ behrendSetOf p C 0 0 R, x = 0 := by
        intro x hx
        simp only [behrendSetOf, Finset.mem_image] at hx
        obtain ⟨a, _, rfl⟩ := hx; simp [digitVal]
      intro j _
      rw [this (s j) (hs j), this s₀ hs₀]
    | succ k' =>
      intro j _
      have := hs j
      simp only [behrendSetOf, Finset.mem_image] at this
      obtain ⟨a, _, _⟩ := this
      exact (Fin.elim0 (a 0))
  have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD
  have pick : ∀ x ∈ behrendSetOf p C k D R,
      ∃ a : Fin k → Fin D, sqNorm a = R ∧ (digitVal (C * D) a : ZMod p) = x := by
    intro x hx
    simp only [behrendSetOf, sphereFiber, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    exact hx
  choose a ha_sq ha_val using fun j => pick (s j) (hs j)
  obtain ⟨a₀, ha₀_sq, ha₀_val⟩ := pick s₀ hs₀
  have hBpos : 0 < C * D := Nat.mul_pos (by omega) (by omega)
  have heq' :
      ∑ j : Fin m, (w j : ZMod p) * (∑ i : Fin k, ((a j i : ℕ) : ZMod p) * ((C * D : ℕ) : ZMod p) ^ (i : ℕ)) =
      ∑ _j : Fin 1, ((∑ r : Fin m, w r : ℕ) : ZMod p) *
        (∑ i : Fin k, ((a₀ i : ℕ) : ZMod p) * ((C * D : ℕ) : ZMod p) ^ (i : ℕ)) := by
    have hcast : ∀ b : Fin k → Fin D,
        (digitVal (C * D) b : ZMod p) =
          ∑ i : Fin k, ((b i : ℕ) : ZMod p) * ((C * D : ℕ) : ZMod p) ^ (i : ℕ) := by
      intro b; simp [digitVal, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    simp_rw [← hcast, ha_val, ha₀_val]
    exact heq
  have hcoord : ∀ i : Fin k,
      ∑ j : Fin m, (w j : ℤ) * ((a j i : ℕ) : ℤ) =
        ((∑ j : Fin m, w j : ℕ) : ℤ) * ((a₀ i : ℕ) : ℤ) := by
    intro i
    by_cases hk : k = 0
    · subst hk; exact Fin.elim0 i
    have hrow : ∀ {m' : ℕ} (c : Fin m' → Fin k → ℕ) (w' : Fin m' → ℕ),
        (∀ j i, c j i < D) → ∑ j, w' j ≤ C →
        ∀ i' : Fin k, ∑ j : Fin m', w' j * c j i' < C * D := by
      intro m' c w' hc hw' i'
      calc
        ∑ j : Fin m', w' j * c j i'
            ≤ ∑ j : Fin m', w' j * (D - 1) :=
              Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hc j i'))
        _ = (∑ j : Fin m', w' j) * (D - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ C * (D - 1) := Nat.mul_le_mul_right _ hw'
        _ < C * D := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hval_lt : ∀ {m' : ℕ} (c : Fin m' → Fin k → ℕ) (w' : Fin m' → ℕ),
        (∀ j i, c j i < D) → ∑ j, w' j ≤ C →
        ∑ j : Fin m', w' j * (∑ i' : Fin k, c j i' * (C * D) ^ (i' : ℕ)) < p := by
      intro m' c w' hc hw'
      by_cases h0 : ∑ j : Fin m', w' j = 0
      · have hz : ∀ j, w' j = 0 := fun j =>
          (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
        have hs' : ∑ j : Fin m', w' j * (∑ i' : Fin k, c j i' * (C * D) ^ (i' : ℕ)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hz j]
        rw [hs']; exact lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos hBpos k)) hp
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m', 0 < w' j₀ := by
          by_contra hall; push Not at hall
          exact h0 (Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j))
        have hcell : ∀ j, ∑ i' : Fin k, c j i' * (C * D) ^ (i' : ℕ) < (C * D) ^ k := fun j =>
          sum_mul_pow_lt (fun i' => c j i') fun i' =>
            lt_of_lt_of_le (hc j i') (by simpa using Nat.mul_le_mul_right D hC)
        calc
          ∑ j : Fin m', w' j * (∑ i' : Fin k, c j i' * (C * D) ^ (i' : ℕ))
              < ∑ j : Fin m', w' j * (C * D) ^ k :=
                Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (le_of_lt (hcell j)))
                  ⟨j₀, Finset.mem_univ j₀, Nat.mul_lt_mul_of_pos_left (hcell j₀) hj₀⟩
          _ = (∑ j : Fin m', w' j) * (C * D) ^ k := (Finset.sum_mul _ _ _).symm
          _ ≤ C * (C * D) ^ k := Nat.mul_le_mul_right _ hw'
          _ ≤ p := hp
    have hnat : ∑ j : Fin m, w j * digitVal (C * D) (a j) =
        ∑ _j : Fin 1, (∑ r : Fin m, w r) * digitVal (C * D) a₀ := by
      have heqN : ((∑ j : Fin m, w j * digitVal (C * D) (a j) : ℕ) : ZMod p) =
          ((∑ _j : Fin 1, (∑ r : Fin m, w r) * digitVal (C * D) a₀ : ℕ) : ZMod p) := by
        simpa only [digitVal, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using heq'
      have hv := congrArg ZMod.val heqN
      unfold digitVal at hv
      rwa [ZMod.val_natCast_of_lt (hval_lt (fun j i => (a j i : ℕ)) w (fun j i => (a j i).isLt) hw),
        ZMod.val_natCast_of_lt (hval_lt (fun _ i => (a₀ i : ℕ)) (fun _ => ∑ r : Fin m, w r)
          (fun _ i => (a₀ i).isLt) (by simpa using hw))] at hv
    have hswap : ∀ {m' : ℕ} (c : Fin m' → Fin k → ℕ) (w' : Fin m' → ℕ),
        ∑ j : Fin m', w' j * (∑ i' : Fin k, c j i' * (C * D) ^ (i' : ℕ)) =
        ∑ i' : Fin k, (∑ j : Fin m', w' j * c j i') * (C * D) ^ (i' : ℕ) := by
      intro m' c w'
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    unfold digitVal at hnat
    rw [hswap, hswap] at hnat
    have hcN := base_unique _ _
      (hrow (fun j i' => (a j i' : ℕ)) w (fun j i' => (a j i').isLt) hw)
      (hrow (fun _ i' => (a₀ i' : ℕ)) (fun _ => ∑ r : Fin m, w r)
        (fun _ i' => (a₀ i').isLt) (by simpa using hw)) hnat i
    have hcZ := congrArg (fun n : ℕ => (n : ℤ)) hcN
    simpa [Nat.cast_sum, Nat.cast_mul] using hcZ
  have hveq := int_sphere_convex_indep
    (T := (R : ℤ))
    (fun j i => ((a j i : ℕ) : ℤ))
    (fun j => by simpa [sqNorm, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) (ha_sq j))
    (fun i => ((a₀ i : ℕ) : ℤ))
    (by simpa [sqNorm, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) ha₀_sq)
    w hcoord
  intro j hwj
  have haeq : a j = a₀ := funext fun i => Fin.ext (by
    have := congrFun (hveq j hwj) i
    exact_mod_cast this)
  rw [← ha_val j, haeq, ha₀_val]

/-- **Strict `C`-convex-independence for `behrendSet p C`** (unconditional in `p`). -/
theorem behrendSet_convex_indep {p C : ℕ} (hC : 1 ≤ C) :
    IsConvexIndep C (behrendSet p C) :=
  behrendSetOf_convex_indep hC (behrendDigit_spec_of_pos (le_max_left 1 _))

/-- **3-AP-freeness** of `behrendSet p C` for any `C ≥ 2`. -/
theorem behrendSet_three_ap_free {p C : ℕ} (hC : 2 ≤ C)
    {a b c : ZMod p} (ha : a ∈ behrendSet p C) (hb : b ∈ behrendSet p C)
    (hc : c ∈ behrendSet p C) (hap : a + c = 2 * b) :
    a = b ∧ c = b :=
  IsConvexIndep.three_ap_free hC (behrendSet_convex_indep (by omega)) ha hb hc hap

/-- Key size bound: `behrendDigit p C k` satisfies `p < C * (2 * C) ^ k * D ^ k` when `1 ≤ D`. -/
lemma behrendDigit_upper {p C k : ℕ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hD : 1 ≤ behrendDigit p C k) :
    p < C * (2 * C) ^ k * (behrendDigit p C k) ^ k := by
  set D := behrendDigit p C k
  have hnext : p < C * (C * (D + 1)) ^ k := by
    by_cases hle : D + 1 ≤ p
    · have hnot : ¬ C * (C * (D + 1)) ^ k ≤ p :=
        fun h => absurd
          (Nat.le_findGreatest (P := fun d => C * (C * d) ^ k ≤ p) hle h)
          (by change ¬ D + 1 ≤ D; omega)
      exact lt_of_not_ge hnot
    · have hD_eq : D = p := by
        have hle_p : D ≤ p := Nat.findGreatest_le p
        omega
      have hCD_pos : 1 ≤ C * (D + 1) := Nat.mul_pos (by omega) (by omega)
      calc
        p < D + 1 := by omega
        _ ≤ C * (D + 1) := by simpa using Nat.mul_le_mul_right (D + 1) hC
        _ = (C * (D + 1)) ^ 1 := (pow_one _).symm
        _ ≤ (C * (D + 1)) ^ k := Nat.pow_le_pow_right hCD_pos hk
        _ = 1 * (C * (D + 1)) ^ k := (one_mul _).symm
        _ ≤ C * (C * (D + 1)) ^ k := Nat.mul_le_mul_right _ hC
  have hstep : C * (D + 1) ≤ 2 * C * D := by
    have : D + 1 ≤ 2 * D := by omega
    calc C * (D + 1) ≤ C * (2 * D) := Nat.mul_le_mul_left C this
      _ = 2 * C * D := by ring
  calc
    p < C * (C * (D + 1)) ^ k := hnext
    _ ≤ C * (2 * C * D) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hstep k)
    _ = C * (2 * C) ^ k * D ^ k := by rw [mul_pow]; ring

/-- Joint Behrend sphere cardinality and optimal radius upper bound:
for every `C ≥ 1`, there exists `p₀ ≥ 4` such that for all `p ≥ p₀`, setting
`cC := 6 + 3 * log (2 * C)` and `s := √(log p)`:
1. `p * exp (-cC * s) ≤ |behrendSet p C|`, AND
2. `behrendRadius (behrendDim p) (behrendDigit p C (behrendDim p)) + 1 ≤ exp (cC * s)`. -/
theorem behrendSet_card_and_radius_bound (C : ℕ) (hC : 1 ≤ C) :
    ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      (p : ℝ) * Real.exp (-(6 + 3 * Real.log (2 * (C : ℝ))) * Real.sqrt (Real.log p)) ≤
        ((behrendSet p C).card : ℝ) ∧
      ((behrendRadius (behrendDim p) (behrendDigit p C (behrendDim p)) + 1 : ℕ) : ℝ) ≤
        Real.exp ((6 + 3 * Real.log (2 * (C : ℝ))) * Real.sqrt (Real.log p)) := by
  set cC : ℝ := 6 + 3 * Real.log (2 * (C : ℝ))
  have h2C_ge : (2 : ℝ) ≤ 2 * (C : ℝ) := by
    have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    linarith
  have hlog2C_pos : 0 < Real.log (2 * (C : ℝ)) := Real.log_pos (by linarith)
  set p₀ : ℕ := max 4 (Nat.ceil (Real.exp ((4 * Real.log (2 * (C : ℝ))) ^ 2)))
  refine ⟨p₀, le_max_left _ _, fun p hp => ?_⟩
  have hp4 : 4 ≤ p := le_trans (le_max_left _ _) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogp_ge_1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; ring
      _ = Real.log 4 := by norm_num
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) h4
  set s : ℝ := Real.sqrt (Real.log (p : ℝ))
  have hs_ge_1 : (1 : ℝ) ≤ s := by
    have : Real.sqrt 1 ≤ Real.sqrt (Real.log (p : ℝ)) := Real.sqrt_le_sqrt hlogp_ge_1
    rwa [Real.sqrt_one] at this
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = Real.log (p : ℝ) := Real.sq_sqrt (by linarith)
  set k : ℕ := behrendDim p
  have hlog2p_ge2 : 2 ≤ Nat.log 2 p :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  have hsqrt_ge1 : 1 ≤ Nat.sqrt (Nat.log 2 p) := Nat.le_sqrt.mpr (by omega)
  have hk_eq : k = Nat.sqrt (Nat.log 2 p) := max_eq_right hsqrt_ge1
  have hk_ge1 : 1 ≤ k := by rw [hk_eq]; exact hsqrt_ge1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_sq_le : k ^ 2 ≤ Nat.log 2 p := by rw [hk_eq, pow_two]; exact Nat.sqrt_le _
  have hlog2p_lt : Nat.log 2 p < (k + 1) ^ 2 := by rw [hk_eq, pow_two]; exact Nat.lt_succ_sqrt _
  have hpow_le : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hp_lt_pow : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hk_le_2s : (k : ℝ) ≤ 2 * s := by
    have h1 : (k : ℝ) ^ 2 * Real.log 2 ≤ Real.log (p : ℝ) := by
      have hp1 : ((2 ^ Nat.log 2 p : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpow_le
      have hlog1 : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
        have := Real.log_le_log (by positivity) hp1
        rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
      have hk1 : (k : ℝ) ^ 2 ≤ (Nat.log 2 p : ℝ) := by exact_mod_cast hk_sq_le
      nlinarith
    have h2 : (k : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    nlinarith
  have hs_le_2k : s ≤ 2 * (k : ℝ) := by
    have hp2 : (p : ℝ) ≤ ((2 ^ (Nat.log 2 p + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt hp_lt_pow
    have hlog2 : Real.log (p : ℝ) ≤ ((Nat.log 2 p + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_le_log hp_pos hp2
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    have hbound : Nat.log 2 p + 1 ≤ 5 * k ^ 2 := by
      have : k ^ 2 ≥ k := by nlinarith
      nlinarith
    have hboundR : ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ 5 * (k : ℝ) ^ 2 := by exact_mod_cast hbound
    have h1 : s ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by nlinarith
    nlinarith
  set D : ℕ := behrendDigit p C k
  have hD_ge1 : 1 ≤ D := by
    have hlogp_big : (4 * Real.log (2 * (C : ℝ))) ^ 2 ≤ Real.log (p : ℝ) := by
      have hp_exp : Real.exp ((4 * Real.log (2 * (C : ℝ))) ^ 2) ≤ (p : ℝ) := by
        have hc : Nat.ceil (Real.exp ((4 * Real.log (2 * (C : ℝ))) ^ 2)) ≤ p :=
          le_trans (le_max_right _ _) hp
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hc)
      have := Real.log_le_log (Real.exp_pos _) hp_exp
      rwa [Real.log_exp] at this
    have hs_big : 4 * Real.log (2 * (C : ℝ)) ≤ s := by
      have hsq : (4 * Real.log (2 * (C : ℝ))) ^ 2 ≤ s ^ 2 := by linarith
      nlinarith
    have hCCk_le : C * (C * 1) ^ k ≤ p := by
      have hlogC : Real.log (C : ℝ) ≤ Real.log (2 * (C : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < C by omega)) (by
          have : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
          linarith)
      have hl : Real.log ((C * (C * 1) ^ k : ℕ) : ℝ) ≤ Real.log (p : ℝ) := by
        push_cast
        rw [mul_one, ← pow_succ', Real.log_pow]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 4 * s := by push_cast; linarith
        nlinarith
      have hposL : (0 : ℝ) < ((C * (C * 1) ^ k : ℕ) : ℝ) := by positivity
      have hR : ((C * (C * 1) ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by
        rwa [← Real.exp_log hposL, ← Real.exp_log hp_pos, Real.exp_le_exp]
      exact_mod_cast hR
    exact Nat.le_findGreatest (by omega) hCCk_le
  have hspec : C * (C * D) ^ k ≤ p := behrendDigit_spec_of_pos hk_ge1
  have hupper : p < C * (2 * C) ^ k * D ^ k := behrendDigit_upper hC hk_ge1 hD_ge1
  have hcard_eq : (behrendSet p C).card = (sphereFiber k D (behrendRadius k D)).card :=
    behrendSetOf_card_eq hC hspec
  have hpig : D ^ k ≤ (k * D ^ 2 + 1) * (behrendSet p C).card := by
    rw [hcard_eq]; exact behrendRadius_card_ge k D
  have hD_pow_le : (D : ℝ) ^ k ≤ (p : ℝ) := by
    have : D ^ k ≤ p := calc
      D ^ k = 1 * (1 * D) ^ k := by simp
      _ ≤ C * (C * D) ^ k := Nat.mul_le_mul hC (Nat.pow_le_pow_left (Nat.mul_le_mul_right D hC) k)
      _ ≤ p := hspec
    exact_mod_cast this
  have hD2_le : (D : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 / (k : ℝ)) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have hD_le : (D : ℝ) ≤ (p : ℝ) ^ (1 / (k : ℝ)) := by
      have h1 : ((D : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ (p : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hD_pow_le (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_pos),
        mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one] at h1
      exact h1
    calc
      (D : ℝ) ^ 2 ≤ ((p : ℝ) ^ (1 / (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hD_pos) hD_le 2
      _ = ((p : ℝ) ^ (1 / (k : ℝ))) ^ (2 : ℝ) := by norm_cast
      _ = (p : ℝ) ^ (2 / (k : ℝ)) := by rw [← Real.rpow_mul (le_of_lt hp_pos)]; ring_nf
  set F : ℝ := (2 * (C : ℝ)) * (2 * (C : ℝ)) ^ k * (k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ))
  have hF_pos : 0 < F := by positivity
  have h3 : (k : ℝ) * (D : ℝ) ^ 2 + 1 ≤ 2 * (k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge1
    nlinarith
  have hp_le_FS : (p : ℝ) ≤ F * ((behrendSet p C).card : ℝ) := by
    have h1 : (p : ℝ) ≤ (C : ℝ) * (2 * (C : ℝ)) ^ k * (D : ℝ) ^ k := by
      exact_mod_cast le_of_lt hupper
    have h2 : (D : ℝ) ^ k ≤ ((k : ℝ) * (D : ℝ) ^ 2 + 1) * ((behrendSet p C).card : ℝ) := by
      exact_mod_cast hpig
    calc
      (p : ℝ) ≤ (C : ℝ) * (2 * (C : ℝ)) ^ k * (D : ℝ) ^ k := h1
      _ ≤ (C : ℝ) * (2 * (C : ℝ)) ^ k *
            (((k : ℝ) * (D : ℝ) ^ 2 + 1) * ((behrendSet p C).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (C : ℝ) * (2 * (C : ℝ)) ^ k *
            ((2 * (k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ))) * ((behrendSet p C).card : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)) (by positivity)
      _ = F * ((behrendSet p C).card : ℝ) := by ring
  have hlogF : Real.log F ≤ cC * s := by
    have hF_rw : Real.log F =
        Real.log (2 * (C : ℝ)) + (k : ℝ) * Real.log (2 * (C : ℝ)) +
        Real.log (k : ℝ) + (2 / (k : ℝ)) * Real.log (p : ℝ) := by
      dsimp only [F]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hp_pos]
    rw [hF_rw]
    have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
    have hdiv : (2 / (k : ℝ)) * Real.log (p : ℝ) ≤ 4 * s := by
      rw [← hs_sq, div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      calc 2 * s ^ 2 = (2 * s) * s := by ring
        _ ≤ (2 * s) * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hs_le_2k (by linarith)
        _ = 4 * s * (k : ℝ) := by ring
    have h1 : Real.log (2 * (C : ℝ)) ≤ s * Real.log (2 * (C : ℝ)) := by
      calc Real.log (2 * (C : ℝ)) = 1 * Real.log (2 * (C : ℝ)) := (one_mul _).symm
        _ ≤ s * Real.log (2 * (C : ℝ)) := mul_le_mul_of_nonneg_right hs_ge_1 (le_of_lt hlog2C_pos)
    have h2 : (k : ℝ) * Real.log (2 * (C : ℝ)) ≤ 2 * s * Real.log (2 * (C : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le_2s (le_of_lt hlog2C_pos)
    have hcC_rw : cC * s = 6 * s + 3 * s * Real.log (2 * (C : ℝ)) := by dsimp only [cC]; ring
    rw [hcC_rw]; linarith
  have hF_le : F ≤ Real.exp (cC * s) := by
    rw [← Real.exp_log hF_pos]; exact Real.exp_le_exp.mpr hlogF
  refine ⟨?_, ?_⟩
  · calc
      (p : ℝ) * Real.exp (-cC * s)
          ≤ (F * ((behrendSet p C).card : ℝ)) * Real.exp (-cC * s) :=
        mul_le_mul_of_nonneg_right hp_le_FS (le_of_lt (Real.exp_pos _))
      _ = ((behrendSet p C).card : ℝ) * (F * Real.exp (-cC * s)) := by ring
      _ ≤ ((behrendSet p C).card : ℝ) * (Real.exp (cC * s) * Real.exp (-cC * s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hF_le (le_of_lt (Real.exp_pos _))) (Nat.cast_nonneg _)
      _ = ((behrendSet p C).card : ℝ) := by rw [← Real.exp_add]; ring_nf; simp
  · have hR_le_kD : ((behrendRadius k D + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (D : ℝ) ^ 2 + 1 := by
      exact_mod_cast Nat.add_le_add_right (behrendRadius_le k D) 1
    have h2k_le_F : 2 * (k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ)) ≤ F := by
      have h1 : (1 : ℝ) ≤ (2 * (C : ℝ)) ^ k := one_le_pow₀ (by linarith)
      have h2 : (2 : ℝ) ≤ (2 * (C : ℝ)) * (2 * (C : ℝ)) ^ k := by
        calc (2 : ℝ) = 2 * 1 := by ring
          _ ≤ (2 * (C : ℝ)) * (2 * (C : ℝ)) ^ k :=
            mul_le_mul (by linarith) h1 (by norm_num) (by linarith)
      have hpos : 0 ≤ (k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ)) := by positivity
      calc
        2 * (k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ))
            = 2 * ((k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ))) := by ring
        _ ≤ ((2 * (C : ℝ)) * (2 * (C : ℝ)) ^ k) * ((k : ℝ) * (p : ℝ) ^ (2 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_right h2 hpos
        _ = F := by dsimp only [F]; ring
    exact le_trans hR_le_kD (le_trans h3 (le_trans h2k_le_F hF_le))

/-- **Explicit Behrend sphere lower bound:**
for every `C ≥ 1`, there exists `p₀ ≥ 4` such that for all `p ≥ p₀`,
`p * exp (-(6 + 3 * log (2 * C)) * √(log p)) ≤ |behrendSet p C|`. -/
theorem behrendSet_card_ge (C : ℕ) (hC : 1 ≤ C) :
    ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      (p : ℝ) * Real.exp (-(6 + 3 * Real.log (2 * (C : ℝ))) * Real.sqrt (Real.log p)) ≤
        ((behrendSet p C).card : ℝ) := by
  obtain ⟨p₀, hp₀, h⟩ := behrendSet_card_and_radius_bound C hC
  exact ⟨p₀, hp₀, fun p hp => (h p hp).1⟩

end BehrendSphere

section ThreeSetBehrendPair

/-- By AM-GM (`2 a_i b_i ≤ a_i^2 + b_i^2`), the inner product of two vectors on the sphere of
squared radius `R` satisfies `⟨a, b⟩ ≤ R`. -/
lemma innerProd_le_of_sqNorm {k D R : ℕ} {a b : Fin k → Fin D}
    (ha : sqNorm a = R) (hb : sqNorm b = R) : innerProd a b ≤ R := by
  have h2 : 2 * innerProd a b ≤ sqNorm a + sqNorm b := by
    unfold innerProd sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    zify
    nlinarith [sq_nonneg (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ))]
  omega

/-- Pairs of digit vectors on the sphere of squared radius `R` with fixed inner product `t`. -/
def pairFiber (k D R t : ℕ) : Finset ((Fin k → Fin D) × (Fin k → Fin D)) :=
  ((sphereFiber k D R) ×ˢ (sphereFiber k D R)).filter (fun ab => innerProd ab.1 ab.2 = t)

/-- Exact squared Euclidean norm of `b - a` in `ℤ^k` for `(a, b) ∈ pairFiber k D R t`. -/
lemma sqNorm_diff_eq {k D R t : ℕ} {a b : Fin k → Fin D}
    (ha : sqNorm a = R) (hb : sqNorm b = R) (ht : innerProd a b = t) :
    ∑ i : Fin k, (((b i : ℕ) : ℤ) - ((a i : ℕ) : ℤ)) ^ 2 = 2 * (R : ℤ) - 2 * (t : ℤ) := by
  have haZ : ∑ i : Fin k, ((a i : ℕ) : ℤ) ^ 2 = (R : ℤ) := by
    simpa [sqNorm, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) ha
  have hbZ : ∑ i : Fin k, ((b i : ℕ) : ℤ) ^ 2 = (R : ℤ) := by
    simpa [sqNorm, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℤ) hb
  have htZ : ∑ i : Fin k, ((a i : ℕ) : ℤ) * ((b i : ℕ) : ℤ) = (t : ℤ) := by
    simpa [innerProd, Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℤ) ht
  have hexp : ∑ i : Fin k, (((b i : ℕ) : ℤ) - ((a i : ℕ) : ℤ)) ^ 2 =
      (∑ i : Fin k, ((b i : ℕ) : ℤ) ^ 2) -
      2 * (∑ i : Fin k, ((a i : ℕ) : ℤ) * ((b i : ℕ) : ℤ)) +
      (∑ i : Fin k, ((a i : ℕ) : ℤ) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, haZ, hbZ, htZ]; ring

/-- **Pigeonhole over inner products:** some `t ∈ [0, R]` captures at least
`|sphereFiber k D R|^2 / (R + 1)` pairs `(a, b)` on the sphere with `⟨a, b⟩ = t`. -/
lemma exists_good_innerProd (k D R : ℕ) :
    ∃ t ∈ Finset.range (R + 1),
      (sphereFiber k D R).card ^ 2 ≤ (R + 1) * (pairFiber k D R t).card := by
  have hne : (Finset.range (R + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (R + 1))
    (fun r => (pairFiber k D R r).card) hne
  refine ⟨t, ht, ?_⟩
  have hpart : ((sphereFiber k D R) ×ˢ (sphereFiber k D R)).card =
      ∑ r ∈ Finset.range (R + 1), (pairFiber k D R r).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ab
      simp only [Finset.mem_biUnion, Finset.mem_range, pairFiber, Finset.mem_filter,
        Finset.mem_product, sphereFiber, Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨innerProd ab.1 ab.2, Nat.lt_succ_of_le (innerProd_le_of_sqNorm h.1 h.2), h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    · intro r₁ _ r₂ _ hne'
      change Disjoint (pairFiber k D R r₁) (pairFiber k D R r₂)
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [pairFiber, Finset.mem_filter] at h1 h2
      exact hne' (h1.2.symm.trans h2.2)
  have hsq : ((sphereFiber k D R) ×ˢ (sphereFiber k D R)).card = (sphereFiber k D R).card ^ 2 := by
    rw [Finset.card_product, sq]
  calc
    (sphereFiber k D R).card ^ 2
        = ∑ r ∈ Finset.range (R + 1), (pairFiber k D R r).card := by rw [← hsq, hpart]
    _ ≤ ∑ _r ∈ Finset.range (R + 1), (pairFiber k D R t).card :=
        Finset.sum_le_sum fun r hr => hmax r hr
    _ = (R + 1) * (pairFiber k D R t).card := by simp [Finset.sum_const, Finset.card_range]

/-- Difference-sphere set in `ZMod p` induced by `pairFiber k D R t` with base `B = 2 * C * D`. -/
def diffSphereSetOf (p C k D R t : ℕ) : Finset (ZMod p) :=
  (pairFiber k D R t).image
    (fun ab => (digitVal (2 * C * D) ab.2 : ZMod p) - (digitVal (2 * C * D) ab.1 : ZMod p))

/-- Pair subset of `ZMod p × ZMod p` induced by `pairFiber k D R t` with base `B = 2 * C * D`. -/
def behrendPairSetOf (p C k D R t : ℕ) : Finset (ZMod p × ZMod p) :=
  (pairFiber k D R t).image
    (fun ab => ((digitVal (2 * C * D) ab.1 : ZMod p), (digitVal (2 * C * D) ab.2 : ZMod p)))

/-- **Strict `C`-convex-independence of the difference sphere `diffSphereSetOf`!**
Every element `v - u` lifts via shift `+(D - 1)` into base `B = 2 * C * D` without carries,
and satisfies `‖b - a‖² = 2R - 2t` in `ℤ^k`. -/
theorem diffSphereSetOf_convex_indep {p C k D R t : ℕ}
    (hC : 1 ≤ C) (hp : C * (2 * C * D) ^ k ≤ p) :
    IsConvexIndep C (diffSphereSetOf p C k D R t) := by
  intro m s hs s₀ hs₀ w hw heq
  by_cases hD : D = 0
  · subst hD
    cases k with
    | zero =>
      have : ∀ x ∈ diffSphereSetOf p C 0 0 R t, x = 0 := by
        intro x hx
        simp only [diffSphereSetOf, Finset.mem_image] at hx
        obtain ⟨ab, _, rfl⟩ := hx; simp [digitVal]
      intro j _
      rw [this (s j) (hs j), this s₀ hs₀]
    | succ k' =>
      intro j _
      have := hs j
      simp only [diffSphereSetOf, Finset.mem_image] at this
      obtain ⟨ab, _, _⟩ := this
      exact (Fin.elim0 (ab.1 0))
  have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD
  have hBpos : 0 < 2 * C * D := by positivity
  have pick : ∀ x ∈ diffSphereSetOf p C k D R t,
      ∃ ab : (Fin k → Fin D) × (Fin k → Fin D),
        sqNorm ab.1 = R ∧ sqNorm ab.2 = R ∧ innerProd ab.1 ab.2 = t ∧
        (digitVal (2 * C * D) ab.2 : ZMod p) - (digitVal (2 * C * D) ab.1 : ZMod p) = x := by
    intro x hx
    simp only [diffSphereSetOf, pairFiber, sphereFiber, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and] at hx
    obtain ⟨ab, ⟨⟨h1, h2⟩, ht⟩, hval⟩ := hx
    exact ⟨ab, h1, h2, ht, hval⟩
  choose ab hab1 hab2 habT habVal using fun j => pick (s j) (hs j)
  obtain ⟨ab₀, hab₀1, hab₀2, hab₀T, hab₀Val⟩ := pick s₀ hs₀
  -- Shifted nonnegative digits c_i = b_i + (D - 1) - a_i ∈ [0, 2D - 2].
  let cShift (x : (Fin k → Fin D) × (Fin k → Fin D)) (i : Fin k) : ℕ :=
    (x.2 i : ℕ) + (D - 1) - (x.1 i : ℕ)
  have hcShift_lt : ∀ x i, cShift x i < 2 * D := fun x i => by
    dsimp only [cShift]
    have h1 := (x.1 i).isLt
    have h2 := (x.2 i).isLt
    omega
  have hcShift_Z : ∀ x i, (cShift x i : ℤ) =
      ((x.2 i : ℕ) : ℤ) - ((x.1 i : ℕ) : ℤ) + ((D - 1 : ℕ) : ℤ) := fun x i => by
    dsimp only [cShift]
    have h1 := (x.1 i).isLt
    omega
  set shiftZ : ZMod p := ∑ i : Fin k, ((D - 1 : ℕ) : ZMod p) * ((2 * C * D : ℕ) : ZMod p) ^ (i : ℕ)
  have hshift_eq : ∀ x,
      ((∑ i : Fin k, cShift x i * (2 * C * D) ^ (i : ℕ) : ℕ) : ZMod p) =
      ((digitVal (2 * C * D) x.2 : ZMod p) - (digitVal (2 * C * D) x.1 : ZMod p)) + shiftZ := by
    intro x
    have hZ : ((∑ i : Fin k, cShift x i * (2 * C * D) ^ (i : ℕ) : ℕ) : ℤ) =
        ∑ i : Fin k, (((x.2 i : ℕ) : ℤ) - ((x.1 i : ℕ) : ℤ) + ((D - 1 : ℕ) : ℤ)) *
          ((2 * C * D : ℕ) : ℤ) ^ (i : ℕ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => by rw [hcShift_Z x i]
    have hmod := congrArg (Int.cast : ℤ → ZMod p) hZ
    simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub,
      Int.cast_pow] at hmod
    rw [hmod]
    unfold digitVal shiftZ
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have heq_shift :
      ∑ j : Fin m, (w j : ZMod p) *
        ((∑ i : Fin k, cShift (ab j) i * (2 * C * D) ^ (i : ℕ) : ℕ) : ZMod p) =
      ∑ _j : Fin 1, ((∑ r : Fin m, w r : ℕ) : ZMod p) *
        ((∑ i : Fin k, cShift ab₀ i * (2 * C * D) ^ (i : ℕ) : ℕ) : ZMod p) := by
    simp_rw [hshift_eq, habVal, hab₀Val, mul_add]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_smul, ← Finset.sum_mul, Nat.cast_sum]
    rw [← Nat.cast_sum, heq, Nat.cast_sum]
  have hrow : ∀ {m' : ℕ} (x : Fin m' → (Fin k → Fin D) × (Fin k → Fin D)) (w' : Fin m' → ℕ),
      ∑ j, w' j ≤ C → ∀ i : Fin k, ∑ j : Fin m', w' j * cShift (x j) i < 2 * C * D := by
    intro m' x w' hw' i
    calc
      ∑ j : Fin m', w' j * cShift (x j) i
          ≤ ∑ j : Fin m', w' j * (2 * D - 1) :=
            Finset.sum_le_sum fun j _ =>
              Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hcShift_lt (x j) i))
      _ = (∑ j : Fin m', w' j) * (2 * D - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (2 * D - 1) := Nat.mul_le_mul_right _ hw'
      _ < C * (2 * D) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = 2 * C * D := by ring
  have hval_lt : ∀ {m' : ℕ} (x : Fin m' → (Fin k → Fin D) × (Fin k → Fin D)) (w' : Fin m' → ℕ),
      ∑ j, w' j ≤ C →
      ∑ j : Fin m', w' j * (∑ i : Fin k, cShift (x j) i * (2 * C * D) ^ (i : ℕ)) < p := by
    intro m' x w' hw'
    by_cases h0 : ∑ j : Fin m', w' j = 0
    · have hz : ∀ j, w' j = 0 := fun j =>
        (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
      have hs' : ∑ j : Fin m', w' j * (∑ i : Fin k, cShift (x j) i * (2 * C * D) ^ (i : ℕ)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hz j]
      rw [hs']; exact lt_of_lt_of_le (Nat.mul_pos (by omega) (pow_pos hBpos k)) hp
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m', 0 < w' j₀ := by
        by_contra hall; push Not at hall
        exact h0 (Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j))
      have hcell : ∀ j, ∑ i : Fin k, cShift (x j) i * (2 * C * D) ^ (i : ℕ) < (2 * C * D) ^ k :=
        fun j => sum_mul_pow_lt (fun i => cShift (x j) i) fun i => by
          have h1 := hcShift_lt (x j) i
          have h2 : 2 * D ≤ 2 * C * D := by
            calc 2 * D = 1 * (2 * D) := (one_mul _).symm
              _ ≤ C * (2 * D) := Nat.mul_le_mul_right _ hC
              _ = 2 * C * D := by ring
          exact lt_of_lt_of_le h1 h2
      calc
        ∑ j : Fin m', w' j * (∑ i : Fin k, cShift (x j) i * (2 * C * D) ^ (i : ℕ))
            < ∑ j : Fin m', w' j * (2 * C * D) ^ k :=
              Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (le_of_lt (hcell j)))
                ⟨j₀, Finset.mem_univ j₀, Nat.mul_lt_mul_of_pos_left (hcell j₀) hj₀⟩
        _ = (∑ j : Fin m', w' j) * (2 * C * D) ^ k := (Finset.sum_mul _ _ _).symm
        _ ≤ C * (2 * C * D) ^ k := Nat.mul_le_mul_right _ hw'
        _ ≤ p := hp
  have hnat : ∑ j : Fin m, w j * (∑ i : Fin k, cShift (ab j) i * (2 * C * D) ^ (i : ℕ)) =
      ∑ _j : Fin 1, (∑ r : Fin m, w r) * (∑ i : Fin k, cShift ab₀ i * (2 * C * D) ^ (i : ℕ)) := by
    have heqN : ((∑ j : Fin m, w j * (∑ i : Fin k, cShift (ab j) i * (2 * C * D) ^ (i : ℕ)) : ℕ) : ZMod p) =
        ((∑ _j : Fin 1, (∑ r : Fin m, w r) * (∑ i : Fin k, cShift ab₀ i * (2 * C * D) ^ (i : ℕ)) : ℕ) : ZMod p) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using heq_shift
    have hv := congrArg ZMod.val heqN
    rwa [ZMod.val_natCast_of_lt (hval_lt ab w hw),
      ZMod.val_natCast_of_lt (hval_lt (fun _ => ab₀) (fun _ => ∑ r : Fin m, w r) (by simpa using hw))] at hv
  have hswap : ∀ {m' : ℕ} (x : Fin m' → (Fin k → Fin D) × (Fin k → Fin D)) (w' : Fin m' → ℕ),
      ∑ j : Fin m', w' j * (∑ i : Fin k, cShift (x j) i * (2 * C * D) ^ (i : ℕ)) =
      ∑ i : Fin k, (∑ j : Fin m', w' j * cShift (x j) i) * (2 * C * D) ^ (i : ℕ) := by
    intro m' x w'
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hswap, hswap] at hnat
  have hcoord : ∀ i : Fin k,
      ∑ j : Fin m, (w j : ℤ) * (((ab j).2 i : ℕ) - ((ab j).1 i : ℕ) : ℤ) =
      ((∑ j : Fin m, w j : ℕ) : ℤ) * (((ab₀.2 i : ℕ) : ℤ) - ((ab₀.1 i : ℕ) : ℤ)) := by
    intro i
    have hcN := base_unique _ _ (hrow ab w hw)
      (hrow (fun _ => ab₀) (fun _ => ∑ r : Fin m, w r) (by simpa using hw)) hnat i
    have hcZ : ∑ j : Fin m, (w j : ℤ) * (cShift (ab j) i : ℤ) =
        ((∑ r : Fin m, w r : ℕ) : ℤ) * (cShift ab₀ i : ℤ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℤ) hcN
    simp_rw [hcShift_Z, mul_add] at hcZ
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hcZ
    push_cast at hcZ ⊢
    linarith
  have hveq := int_sphere_convex_indep
    (T := 2 * (R : ℤ) - 2 * (t : ℤ))
    (fun j i => ((ab j).2 i : ℤ) - ((ab j).1 i : ℤ))
    (fun j => sqNorm_diff_eq (hab1 j) (hab2 j) (habT j))
    (fun i => ((ab₀.2 i : ℕ) : ℤ) - ((ab₀.1 i : ℕ) : ℤ))
    (sqNorm_diff_eq hab₀1 hab₀2 hab₀T)
    w hcoord
  intro j hwj
  have hdiff_eq :
      (digitVal (2 * C * D) (ab j).2 : ZMod p) - (digitVal (2 * C * D) (ab j).1 : ZMod p) =
      (digitVal (2 * C * D) ab₀.2 : ZMod p) - (digitVal (2 * C * D) ab₀.1 : ZMod p) := by
    unfold digitVal
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrFun (hveq j hwj) i
    have hiM := congrArg (Int.cast : ℤ → ZMod p) hi
    simp only [Int.cast_sub, Int.cast_natCast] at hiM
    have hpow := congrArg (fun x : ZMod p => x * ((2 * C * D : ℕ) : ZMod p) ^ (i : ℕ)) hiM
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hpow ⊢
    linear_combination hpow
  rw [← habVal j, hdiff_eq, hab₀Val]

/-- **3-Set Behrend Sphere Pair Density Lemma (Variant D):**
For every `C ≥ 1`, there exists `p₀ ≥ 4` such that for all `p ≥ p₀`, setting
`S_B := behrendSet p (2 * C)`, there exist a difference-sphere set `S_diff ⊆ ZMod p`
and a pair set `P ⊆ S_B ×ˢ S_B` such that:
1. `∀ uv ∈ P, uv.1 ∈ S_B ∧ uv.2 ∈ S_B ∧ uv.2 - uv.1 ∈ S_diff`,
2. `IsConvexIndep (2 * C) S_B ∧ IsConvexIndep C S_diff`,
3. `S_B.card ^ 2 ≤ (behrendRadius (behrendDim p) (behrendDigit p (2 * C) (behrendDim p)) + 1) * P.card`,
4. `p ^ 2 * exp (-(18 + 9 * log (4 * C)) * √(log p)) ≤ P.card`. -/
theorem exists_behrend_pair_subset (C : ℕ) (hC : 1 ≤ C) :
    ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      let S_B := behrendSet p (2 * C)
      ∃ (S_diff : Finset (ZMod p)) (P : Finset (ZMod p × ZMod p)),
        (∀ uv ∈ P, uv.1 ∈ S_B ∧ uv.2 ∈ S_B ∧ uv.2 - uv.1 ∈ S_diff) ∧
        IsConvexIndep (2 * C) S_B ∧
        IsConvexIndep C S_diff ∧
        S_B.card ^ 2 ≤
          (behrendRadius (behrendDim p) (behrendDigit p (2 * C) (behrendDim p)) + 1) * P.card ∧
        (p : ℝ) ^ 2 *
            Real.exp (-(18 + 9 * Real.log (4 * (C : ℝ))) * Real.sqrt (Real.log p)) ≤
          (P.card : ℝ) := by
  obtain ⟨p₀, hp₀, hbound⟩ := behrendSet_card_and_radius_bound (2 * C) (by omega)
  refine ⟨p₀, hp₀, fun p hp => ?_⟩
  set k := behrendDim p
  set D := behrendDigit p (2 * C) k
  set R := behrendRadius k D
  set S_B := behrendSet p (2 * C)
  obtain ⟨t, _, ht_pig⟩ := exists_good_innerProd k D R
  set S_diff := diffSphereSetOf p C k D R t
  set P := behrendPairSetOf p C k D R t
  have hspec2C : (2 * C) * (2 * C * D) ^ k ≤ p := behrendDigit_spec_of_pos (le_max_left 1 _)
  have hspecC : C * (2 * C * D) ^ k ≤ p :=
    le_trans (Nat.mul_le_mul_right _ (by omega : C ≤ 2 * C)) hspec2C
  have hS_card : S_B.card = (sphereFiber k D R).card :=
    behrendSetOf_card_eq (by omega) hspec2C
  have hP_card : P.card = (pairFiber k D R t).card := by
    unfold P behrendPairSetOf
    refine Finset.card_image_of_injOn ?_
    intro ab₁ _ ab₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (digitVal_injOn (by omega) hspec2C h1) (digitVal_injOn (by omega) hspec2C h2)
  have hR_pig : S_B.card ^ 2 ≤ (R + 1) * P.card := by
    rw [hS_card, hP_card]; exact ht_pig
  have hmem : ∀ uv ∈ P, uv.1 ∈ S_B ∧ uv.2 ∈ S_B ∧ uv.2 - uv.1 ∈ S_diff := by
    intro uv huv
    simp only [P, behrendPairSetOf, pairFiber, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at huv
    obtain ⟨ab, ⟨⟨ha, hb⟩, ht⟩, rfl⟩ := huv
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨ab.1, ha, rfl⟩
    · exact Finset.mem_image.mpr ⟨ab.2, hb, rfl⟩
    · exact Finset.mem_image.mpr ⟨ab, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ht⟩, rfl⟩
  have ⟨hSB_ge, hR_le⟩ := hbound p hp
  have h4C : (2 : ℝ) * ((2 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  have hSB_ge' : (p : ℝ) * Real.exp (-(6 + 3 * Real.log (4 * (C : ℝ))) * Real.sqrt (Real.log p)) ≤
      (S_B.card : ℝ) := by
    rwa [h4C] at hSB_ge
  have hR_le' : ((R + 1 : ℕ) : ℝ) ≤
      Real.exp ((6 + 3 * Real.log (4 * (C : ℝ))) * Real.sqrt (Real.log p)) := by
    rwa [h4C] at hR_le
  set c := 6 + 3 * Real.log (4 * (C : ℝ))
  set s := Real.sqrt (Real.log p)
  have hdens : (p : ℝ) ^ 2 * Real.exp (-(18 + 9 * Real.log (4 * (C : ℝ))) * s) ≤ (P.card : ℝ) := by
    have hsq : ((p : ℝ) * Real.exp (-c * s)) ^ 2 ≤ (S_B.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hSB_ge' 2
    have hRp : (S_B.card : ℝ) ^ 2 ≤ ((R + 1 : ℕ) : ℝ) * (P.card : ℝ) := by exact_mod_cast hR_pig
    have hchain : (p : ℝ) ^ 2 * Real.exp (-2 * c * s) ≤ Real.exp (c * s) * (P.card : ℝ) := by
      have hl : ((p : ℝ) * Real.exp (-c * s)) ^ 2 = (p : ℝ) ^ 2 * Real.exp (-2 * c * s) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [← hl]
      exact le_trans hsq (le_trans hRp (mul_le_mul_of_nonneg_right hR_le' (Nat.cast_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left hchain (le_of_lt (Real.exp_pos (-c * s)))
    have hL : Real.exp (-c * s) * ((p : ℝ) ^ 2 * Real.exp (-2 * c * s)) =
        (p : ℝ) ^ 2 * Real.exp (-(18 + 9 * Real.log (4 * (C : ℝ))) * s) := by
      calc
        Real.exp (-c * s) * ((p : ℝ) ^ 2 * Real.exp (-2 * c * s))
            = (p : ℝ) ^ 2 * (Real.exp (-c * s) * Real.exp (-2 * c * s)) := by ring
        _ = (p : ℝ) ^ 2 * Real.exp (-c * s + -2 * c * s) := by rw [← Real.exp_add]
        _ = (p : ℝ) ^ 2 * Real.exp (-(18 + 9 * Real.log (4 * (C : ℝ))) * s) := by
            congr 2; dsimp only [c]; ring
    have hR : Real.exp (-c * s) * (Real.exp (c * s) * (P.card : ℝ)) = (P.card : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rwa [hL, hR] at hmul
  exact ⟨S_diff, P, hmem, behrendSet_convex_indep (by omega),
    diffSphereSetOf_convex_indep hC hspecC, hR_pig, hdens⟩

end ThreeSetBehrendPair


/-- Helper: in a 3-uniform hypergraph, `¬ OMA.S_efr_near_quadratic_18_15.IsFree v e H` yields an `e`-edge subset with
union size at most `v`. -/
lemma exists_bad_subset_of_not_isFree {n v e : ℕ} {H : Finset (Finset (Fin n))}
    (hH3 : ∀ h ∈ H, h.card = 3) (hnot : ¬ OMA.S_efr_near_quadratic_18_15.IsFree v e H) :
    ∃ T ⊆ H, T.card = e ∧ (T.biUnion id).card ≤ v := by
  unfold OMA.S_efr_near_quadratic_18_15.IsFree at hnot
  push Not at hnot
  exact hnot hH3

/-- Helper: sum of vertex degrees equals `3 * F.card` in any 3-uniform hypergraph. -/
lemma sum_deg_eq_three_mul_card {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF3 : ∀ h ∈ F, h.card = 3) :
    ∑ v ∈ F.biUnion id, (F.filter (fun e => v ∈ e)).card = 3 * F.card := by
  calc
    ∑ v ∈ F.biUnion id, (F.filter (fun e => v ∈ e)).card
        = ∑ v ∈ F.biUnion id, ∑ e ∈ F, if v ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_filter]
    _ = ∑ e ∈ F, ∑ v ∈ F.biUnion id, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ F, (e.filter (fun _ => True)).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [← Finset.card_filter]
            congr 1
            ext v
            simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_true]
            exact ⟨fun h => h.2, fun hv => ⟨⟨e, he, hv⟩, hv⟩⟩
    _ = ∑ e ∈ F, 3 := by
            refine Finset.sum_congr rfl fun e he => ?_
            simpa using hF3 e he
    _ = 3 * F.card := by simp [Finset.sum_const, mul_comm]

/-- Removing an edge containing a degree-1 vertex drops the vertex count by at least 1. -/
lemma biUnion_erase_deg_one_card_le {n : ℕ} {F : Finset (Finset (Fin n))}
    {v : Fin n} {e₀ : Finset (Fin n)} (he₀ : e₀ ∈ F)
    (hdeg : (F.filter (fun e => v ∈ e)).card = 1) (hv : v ∈ e₀) :
    ((F.erase e₀).biUnion id).card + 1 ≤ (F.biUnion id).card := by
  have huniq : ∀ e ∈ F, v ∈ e → e = e₀ := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg
    have h1 : e₀ ∈ F.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he₀, hv⟩
    rw [hu, Finset.mem_singleton] at h1
    intro e he hve
    have h2 : e ∈ F.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he, hve⟩
    rw [hu, Finset.mem_singleton] at h2
    exact h2.trans h1.symm
  have hsub : (F.erase e₀).biUnion id ⊆ (F.biUnion id).erase v := by
    intro w hw
    simp only [Finset.mem_erase, Finset.mem_biUnion, id_eq] at hw ⊢
    obtain ⟨e, ⟨hne, he⟩, hwe⟩ := hw
    refine ⟨?_, ⟨e, he, hwe⟩⟩
    intro rfl
    exact hne (huniq e he hwe)
  have hv_mem : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨e₀, he₀, hv⟩
  have hle : ((F.erase e₀).biUnion id).card ≤ (F.biUnion id).card - 1 := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hv_mem] at this
  have hpos : 1 ≤ (F.biUnion id).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
  omega

/-- **Theorem 1a (General Minimal Subhypergraph Reduction Lemma):**
If a 3-uniform `(6, 3)`-free hypergraph `H` is not `(eMax + 3, eMax)`-free (`eMax ≥ 4`),
then `H` contains a minimal `(e + 3, e)` subhypergraph `F` with:
- `6 ≤ |F| ≤ eMax` (automatically ruling out `e = 4, 5`!)
- `|V(F)| = |F| + 3`
- `|V(F')| ≥ |F'| + 4` for every proper `F' ⊂ F` with `|F'| ≥ 3`
- minimum degree `δ(F) ≥ 2`. -/
theorem exists_minimal_subhypergraph {n eMax : ℕ} (heMax : 4 ≤ eMax)
    {H : Finset (Finset (Fin n))}
    (hH3 : ∀ h ∈ H, h.card = 3)
    (h63 : OMA.S_efr_near_quadratic_18_15.IsFree 6 3 H)
    (hnot : ¬ OMA.S_efr_near_quadratic_18_15.IsFree (eMax + 3) eMax H) :
    ∃ F ⊆ H,
      6 ≤ F.card ∧ F.card ≤ eMax ∧
      (F.biUnion id).card = F.card + 3 ∧
      (∀ F' ⊆ F, 3 ≤ F'.card → F' ≠ F → F'.card + 4 ≤ (F'.biUnion id).card) ∧
      (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (fun e => v ∈ e)).card) := by
  obtain ⟨T, hT_sub, hT_card, hT_vert⟩ := exists_bad_subset_of_not_isFree hH3 hnot
  set cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun F => 4 ≤ F.card ∧ F.card ≤ eMax ∧ (F.biUnion id).card ≤ F.card + 3)
  have hne : cands.Nonempty := ⟨T, by
    simp only [cands, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hT_sub, by omega, by omega, by omega⟩⟩
  obtain ⟨F, hF_mem, hF_min⟩ := Finset.exists_min_image cands (fun G => G.card) hne
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hF_mem
  obtain ⟨hF_sub, hF_ge4, hF_le, hF_vert_le⟩ := hF_mem
  have hproper : ∀ F' ⊆ F, 3 ≤ F'.card → F' ≠ F → F'.card + 4 ≤ (F'.biUnion id).card := by
    intro F' hF'_sub hF'_ge3 hF'_ne
    have hlt : F'.card < F.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, hF'_ne⟩)
    by_cases h3 : F'.card = 3
    · have hgt := h63.2 F' (hF'_sub.trans hF_sub) h3
      omega
    · have hge4 : 4 ≤ F'.card := by omega
      by_contra hbad
      push Not at hbad
      have hmem' : F' ∈ cands := by
        simp only [cands, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hF'_sub.trans hF_sub, hge4, by omega, by omega⟩
      have hle' := hF_min F' hmem'
      omega
  have hF_vert_eq : (F.biUnion id).card = F.card + 3 := by
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    have hsub : F.erase e₀ ⊆ F := Finset.erase_subset e₀ F
    have hcard_er : (F.erase e₀).card = F.card - 1 := Finset.card_erase_of_mem he₀
    have hge := hproper (F.erase e₀) hsub (by omega) (Finset.erase_ne_self.mpr he₀)
    have hmono : ((F.erase e₀).biUnion id).card ≤ (F.biUnion id).card :=
      Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left id hsub)
    omega
  have hmin_deg : ∀ v ∈ F.biUnion id, 2 ≤ (F.filter (fun e => v ∈ e)).card := by
    intro v hv
    by_contra hlt
    push Not at hlt
    simp only [Finset.mem_biUnion, id_eq] at hv
    obtain ⟨e₀, he₀, hve₀⟩ := hv
    have hpos : 1 ≤ (F.filter (fun e => v ∈ e)).card :=
      Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hve₀⟩⟩
    have hdeg1 : (F.filter (fun e => v ∈ e)).card = 1 := by omega
    have her_vert := biUnion_erase_deg_one_card_le he₀ hdeg1 hve₀
    have hsub : F.erase e₀ ⊆ F := Finset.erase_subset e₀ F
    have hcard_er : (F.erase e₀).card = F.card - 1 := Finset.card_erase_of_mem he₀
    have hge := hproper (F.erase e₀) hsub (by omega) (Finset.erase_ne_self.mpr he₀)
    omega
  have hF_ge6 : 6 ≤ F.card := by
    have hsum := sum_deg_eq_three_mul_card (fun h hh => hH3 h (hF_sub hh))
    have hlb : 2 * (F.biUnion id).card ≤ ∑ v ∈ F.biUnion id, (F.filter (fun e => v ∈ e)).card := by
      calc 2 * (F.biUnion id).card
          = ∑ _v ∈ F.biUnion id, 2 := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ v ∈ F.biUnion id, (F.filter (fun e => v ∈ e)).card :=
            Finset.sum_le_sum fun v hv => hmin_deg v hv
    omega
  exact ⟨F, hF_sub, hF_ge6, hF_le, hF_vert_eq, hproper, hmin_deg⟩


/-- In a 3-partite hypergraph on `Fin (3 * m)` where each edge meets each part in exactly 1
vertex, the sum of degrees over vertices in part `i` equals `F.card`. -/
lemma sum_deg_3partite_eq_card {m : ℕ}
    {F : Finset (Finset (Fin (3 * m)))}
    (hpart : ∀ e ∈ F, ∀ i : Fin 3, (e.filter (fun v => v.val / m = i.val)).card = 1)
    (i : Fin 3) :
    ∑ v ∈ (F.biUnion id).filter (fun v => v.val / m = i.val),
      (F.filter (fun e => v ∈ e)).card = F.card := by
  calc
    ∑ v ∈ (F.biUnion id).filter (fun v => v.val / m = i.val),
      (F.filter (fun e => v ∈ e)).card
        = ∑ v ∈ (F.biUnion id).filter (fun v => v.val / m = i.val),
            ∑ e ∈ F, if v ∈ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    _ = ∑ e ∈ F, ∑ v ∈ (F.biUnion id).filter (fun v => v.val / m = i.val),
            if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ F, (e.filter (fun v => v.val / m = i.val)).card := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨e, he, h.1⟩, h.2⟩, h.1⟩⟩
    _ = ∑ _e ∈ F, 1 := Finset.sum_congr rfl fun e he => hpart e he i
    _ = F.card := by simp

/-- Every 3-partite 3-uniform hypergraph on `Fin (3 * m)` with `m > 0` partitions its vertex
set into the three blocks `v.val / m = 0, 1, 2`. -/
lemma sum_parts_3partite_eq_card {m : ℕ}
    (V : Finset (Fin (3 * m))) :
    ∑ i : Fin 3, (V.filter (fun v => v.val / m = i.val)).card = V.card := by
  have := Finset.card_eq_sum_card_fiberwise
    (s := V) (t := (Finset.univ : Finset (Fin 3)))
    (f := fun v => (⟨v.val / m, by
      have hv : v.val < 3 * m := v.isLt
      exact Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin 3))
    (fun _ _ => Finset.mem_univ _)
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext v
  simp [Fin.ext_iff]

/-- Minimal subhypergraph reduction for 3-partite 3-uniform `(6, 3)`-free hypergraphs. -/
theorem exists_minimal_3partite (m : ℕ) (H : Finset (Finset (Fin (3 * m))))
    (_hm : 0 < m)
    (hpart : ∀ e ∈ H, ∀ i : Fin 3, (e.filter (fun v => v.val / m = i.val)).card = 1)
    (h63 : OMA.S_efr_near_quadratic_18_15.IsFree 6 3 H)
    (hnot : ¬ OMA.S_efr_near_quadratic_18_15.IsFree 18 15 H) :
    ∃ F ⊆ H,
      F.card ∈ ({6, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) ∧
      (F.biUnion id).card = F.card + 3 ∧
      (∀ F' ⊆ F, 3 ≤ F'.card → F' ≠ F → F'.card + 4 ≤ (F'.biUnion id).card) ∧
      (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (fun e => v ∈ e)).card) ∧
      (∀ i : Fin 3, 2 * ((F.biUnion id).filter (fun v => v.val / m = i.val)).card ≤ F.card) := by
  obtain ⟨F, hF_sub, hF_ge6, hF_le15, hF_vert, hproper, hdeg⟩ :=
    exists_minimal_subhypergraph (by norm_num : 4 ≤ 15) h63.1 h63 hnot
  have hpart_le : ∀ i : Fin 3,
      2 * ((F.biUnion id).filter (fun v => v.val / m = i.val)).card ≤ F.card := by
    intro i
    have hsum := sum_deg_3partite_eq_card (fun e he => hpart e (hF_sub he)) i
    calc
      2 * ((F.biUnion id).filter (fun v => v.val / m = i.val)).card
          = ∑ _v ∈ (F.biUnion id).filter (fun v => v.val / m = i.val), 2 := by
              simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v ∈ (F.biUnion id).filter (fun v => v.val / m = i.val),
            (F.filter (fun e => v ∈ e)).card :=
              Finset.sum_le_sum fun v hv => hdeg v (Finset.mem_filter.mp hv).1
      _ = F.card := hsum
  have hsum_parts := sum_parts_3partite_eq_card (F.biUnion id)
  rw [Fin.sum_univ_three] at hsum_parts
  have hne7 : F.card ≠ 7 := by
    intro h7
    have h0 := hpart_le 0
    have h1 := hpart_le 1
    have h2 := hpart_le 2
    omega
  have hmem : F.card ∈ ({6, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨F, hF_sub, hmem, hF_vert, hproper, hdeg, hpart_le⟩

theorem exists_behrend_pair_unfolded (C : ℕ) (hC : 1 ≤ C) :
    ∃ p₀ : ℕ, 4 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      ∃ (S_B S_diff : Finset (ZMod p)) (P : Finset (ZMod p × ZMod p)),
        (∀ uv ∈ P, uv.1 ∈ S_B ∧ uv.2 ∈ S_B ∧ uv.2 - uv.1 ∈ S_diff) ∧
        (∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S_B) → ∀ s₀ ∈ S_B,
          ∀ w : Fin m → ℕ, ∑ j, w j ≤ 2 * C →
            ∑ j, (w j : ZMod p) * s j = ((∑ j, w j : ℕ) : ZMod p) * s₀ →
            ∀ j, 0 < w j → s j = s₀) ∧
        (∀ {m : ℕ} (s : Fin m → ZMod p), (∀ j, s j ∈ S_diff) → ∀ s₀ ∈ S_diff,
          ∀ w : Fin m → ℕ, ∑ j, w j ≤ C →
            ∑ j, (w j : ZMod p) * s j = ((∑ j, w j : ℕ) : ZMod p) * s₀ →
            ∀ j, 0 < w j → s j = s₀) ∧
        (p : ℝ) ^ 2 *
          Real.exp (-(18 + 9 * Real.log (4 * (C : ℝ))) * Real.sqrt (Real.log (p : ℝ))) ≤
          (P.card : ℝ) := by
  obtain ⟨p₀, hp₀, h⟩ := exists_behrend_pair_subset C hC
  refine ⟨p₀, hp₀, fun p hp => ?_⟩
  obtain ⟨S_diff, P, hmem, hSB, hSdiff, _, hdens⟩ := h p hp
  exact ⟨behrendSet p (2 * C), S_diff, P, hmem, hSB, hSdiff, hdens⟩

end EFR1815R1H1

theorem OMA.solution : OMA.R_efr_near_quadratic_18_15_R1.H1 :=
  ⟨EFR1815R1H1.exists_behrend_pair_unfolded, EFR1815R1H1.exists_minimal_3partite⟩
