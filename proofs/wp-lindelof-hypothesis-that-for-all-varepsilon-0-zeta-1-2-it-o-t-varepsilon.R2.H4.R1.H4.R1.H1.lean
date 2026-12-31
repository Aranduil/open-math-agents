import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H4.R1.H4.R1.H1.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Expr ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
inductive Expr (C L : Type)
  | diag (z : ℤ) (keep : C → Bool)
  | block (i j : C) (l : L)
  | add (f g : Expr C L)
  | mul (f g : Expr C L)
namespace Expr
variable {C L : Type}
def eval {R : Type*} [Ring R] [Fintype C] [DecidableEq C]
    (T : L → Matrix C C R) : Expr C L → Matrix C C R
  | diag z keep => Matrix.diagonal fun i => if keep i then z else 0
  | block i j l => Matrix.single i j (T l i j)
  | add f g => f.eval T + g.eval T
  | mul f g => f.eval T * g.eval T
def leaves : Expr C L → ℕ
  | diag .. => 0
  | block .. => 1
  | add f g => f.leaves + g.leaves
  | mul f g => f.leaves + g.leaves
def mass : Expr C L → ℕ
  | diag z _ => max 1 z.natAbs
  | block .. => 1
  | add f g => f.mass + g.mass
  | mul f g => f.mass * g.mass
theorem mass_pos (f : Expr C L) : 0 < f.mass := by
  induction f with
  | diag z _ => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 z.natAbs)
  | block => exact Nat.zero_lt_one
  | add _ _ hf hg => exact Nat.add_pos_left hf _
  | mul _ _ hf hg => exact Nat.mul_pos hf hg
def deg (w : L → ℕ) : Expr C L → ℕ
  | diag .. => 0
  | block _ _ l => w l
  | add f g => max (f.deg w) (g.deg w)
  | mul f g => f.deg w + g.deg w
def Forces (P : C → C → L → Prop) : Expr C L → Prop
  | diag z _ => z = 0
  | block i j l => P i j l
  | add f g => f.Forces P ∧ g.Forces P
  | mul f g => f.Forces P ∨ g.Forces P
def Homogeneous (w : L → ℕ) : Expr C L → ℕ → Prop
  | diag z _, n => z = 0 ∨ n = 0
  | block _ _ l, n => w l = n
  | add f g, n => f.Homogeneous w n ∧ g.Homogeneous w n
  | mul f g, n => ∃ n₁ n₂, n₁ + n₂ = n ∧ f.Homogeneous w n₁ ∧ g.Homogeneous w n₂
theorem Homogeneous.eval_scale
    {R k : Type*} [Ring R] [CommSemiring k] [Algebra k R] [Fintype C] [DecidableEq C]
    {w : L → ℕ} {f : Expr C L} {n : ℕ} (h : f.Homogeneous w n)
    (T : L → Matrix C C R) (γ : k) :
    f.eval (fun l => γ ^ w l • T l) = γ ^ n • f.eval T := by
  induction f generalizing n with
  | diag z keep =>
    obtain rfl | rfl := h <;> simp [eval]
  | block i j l =>
    change w l = n at h
    simp [eval, h]
  | add _ _ hf hg =>
    rw [eval, eval, hf h.1, hg h.2, smul_add]
  | mul _ _ hf hg =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := h
    rw [eval, eval, hf h₁, hg h₂, smul_mul_smul_comm, pow_add]
end Expr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']
structure IsSplit (hold : C → R → Prop) (x : R) (xs : C → R) : Prop where
  sum_eq : (∑ c, xs c) = x
  held : ∀ c, hold c (xs c)
theorem IsSplit.map {hold : C → R → Prop} {x : R} {xs : C → R}
    (hs : IsSplit hold x xs) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c x, hold c x → hold' c (f x)) :
    IsSplit hold' (f x) (fun c => f (xs c)) :=
  ⟨by rw [← map_sum, hs.sum_eq], fun c => hf c _ (hs.held c)⟩
variable [DecidableEq C]
inductive Run (hold : C → R → Prop) (letters : L → R) :
    Expr C L → (C → R) → (C → R) → Prop
  | diag (z : ℤ) (keep : C → Bool) (x : C → R) :
      Run hold letters (.diag z keep) x (fun c => (if keep c then z else 0) • x c)
  | block {dst src : C} {l : L} {x ys : C → R}
      (hs : IsSplit hold (letters l * x src) ys) :
      Run hold letters (.block dst src l) x (Pi.single dst (ys dst))
  | add {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F x y) (hG : Run hold letters G x z) :
      Run hold letters (.add F G) x (y + z)
  | mul {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F y z) (hG : Run hold letters G x y) :
      Run hold letters (.mul F G) x z
variable {hold : C → R → Prop} {letters : L → R} {e : Expr C L} {x y : C → R}
theorem Run.map (h : Run hold letters e x y) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Run hold' (fun l => f (letters l)) e (fun c => f (x c)) (fun c => f (y c)) := by
  induction h with
  | diag z keep x =>
    simp only [map_zsmul]
    exact .diag ..
  | @block dst src l x ys hs =>
    have hmap := hs.map f hf
    rw [map_mul] at hmap
    have heq : (fun c => f ((Pi.single dst (ys dst) : C → R) c)) =
        Pi.single dst (f (ys dst)) := by
      ext c
      simp only [Pi.single_apply, apply_ite f, map_zero]
    rw [heq]
    exact .block (ys := fun c => f (ys c)) hmap
  | add _ _ ih jh =>
    simp only [Pi.add_apply, map_add]
    exact Run.add ih jh
  | mul _ _ ih jh =>
    exact .mul ih jh
theorem Run.held (h : Run hold letters e x y) (hx : ∀ c, hold c (x c))
    (hz : ∀ c, hold c 0)
    (ha : ∀ c u v, hold c u → hold c v → hold c (u + v))
    (hm : ∀ c (n : ℤ) u, hold c u → hold c (n • u)) :
    ∀ c, hold c (y c) := by
  induction h with
  | diag => exact fun c => hm _ _ _ (hx c)
  | block hs =>
    intro c
    rw [Pi.single_apply]
    split
    · subst c
      exact hs.held _
    · exact hz _
  | add _ _ ih jh => exact fun c => ha _ _ _ (ih hx c) (jh hx c)
  | mul _ _ ih jh => exact ih (jh hx)
def Trace (hold : C → R → Prop) (letters : L → R) (anchor : R)
    (e : Expr C L) (ends : Finset C) (r : R) : Prop :=
  ∃ x z, IsSplit hold anchor x ∧ Run hold letters e x z ∧ r = ∑ c ∈ ends, z c
theorem Trace.map {anchor : R} {ends : Finset C} {r : R}
    (h : Trace hold letters anchor e ends r) (f : R →+* R')
    {hold' : C → R' → Prop} (hf : ∀ c z, hold c z → hold' c (f z)) :
    Trace hold' (fun l => f (letters l)) (f anchor) e ends (f r) := by
  obtain ⟨_, _, hs, hr, rfl⟩ := h
  exact ⟨_, _, hs.map f hf, hr.map f hf, map_sum f _ _⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
structure Params where
  q : ℕ
  m : ℕ
  M : ℝ
  B : ℕ
  q_lower : 1000000 ≤ q
  B_lower : q ≤ B
  m_lower : B ^ 500 ≤ m
  M_lower : 1000 * (q : ℝ) ≤ M
  m_upper : (m : ℝ) ≤ Real.exp B
  M_upper : M ≤ Real.exp B
namespace Params
variable (p : Params)
def k : ℕ := 4 * p.m * p.B
def d : ℕ := 2 * p.m * p.B
def a : ℝ := 1 / (10 * (p.q : ℝ) * p.k)
def b : ℝ := 10 / ((p.q : ℝ) * p.k)
def V : ℝ := ((p.m : ℝ) * p.M) ^ 40
def Z : ℝ := ((p.m : ℝ) * p.M) ^ 60
def r : ℕ := p.B ^ 400
def tol : ℝ := Real.exp (-((p.B : ℝ) ^ 40))
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩
theorem bounds :
    (1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M) ∧
    ((p.m : ℝ) ≤ Real.exp p.B ∧ p.M ≤ Real.exp p.B) :=
  ⟨p.lower, p.m_upper, p.M_upper⟩
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Chunks ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
variable (p : Params)
def chunkStart (u : ℝ) (i : Fin p.B) : ℝ := 16 ^ i.val / u
def freq (u : ℝ) (i : Fin p.B) : ℝ := chunkStart p u i * p.a / 8
private theorem exists_chunk {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, chunkStart p u i ≤ l ∧ l < 16 * chunkStart p u i := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near ((div_le_iff₀ hu).mp hl)
    (by norm_num : (1 : ℝ) < 16)
  have bound : i < p.B := by
    by_contra h
    have h : p.B ≤ i := Nat.le_of_not_lt h
    have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have h2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      have hmul : Real.exp (1 / 3) * Real.exp (-(1 / 3)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 3 : ℝ)]
    have hexp2 : Real.exp 2 < 16 := by
      calc Real.exp 2 = Real.exp (1 / 3) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
        _ < 16 := by norm_num
    have hlt : Real.exp 2 ^ p.B < 16 ^ p.B :=
      pow_lt_pow_left₀ hexp2 (Real.exp_pos _).le hB.ne'
    have hle : (16 : ℝ) ^ p.B ≤ 16 ^ i := pow_le_pow_right₀ (by norm_num) h
    have hlu : l * u ≤ Real.exp 2 ^ p.B := by
      calc l * u ≤ (p.m : ℝ) ^ 2 := by nlinarith
        _ ≤ Real.exp p.B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p.m_upper 2
        _ = Real.exp 2 ^ p.B := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
    linarith
  refine ⟨⟨i, bound⟩, (div_le_iff₀ hu).mpr hi, ?_⟩
  unfold chunkStart
  rw [← mul_div_assoc]
  exact (lt_div_iff₀ hu).mpr (by simpa only [pow_succ'] using hi')
theorem freq_pos {u : ℝ} (hu : 0 < u) (i : Fin p.B) : 0 < freq p u i := by
  have hq : 0 < p.q := lt_of_lt_of_le (by decide) p.q_lower
  have hB : 0 < p.B := hq.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB 500).trans_le p.m_lower
  unfold freq chunkStart Params.a Params.k
  positivity
theorem exists_good_freq {u : ℝ} (hu : 0 < u) (hu' : u ≤ p.m) {l : ℝ}
    (hl : 1 / u ≤ l) (hl' : l ≤ u) :
    ∃ i : Fin p.B, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      freq p u i < l * s ∧ l * s < p.q * freq p u i ∧ 1 < p.V * s := by
  obtain ⟨i, hi, hi'⟩ := exists_chunk p hu hu' hl hl'
  refine ⟨i, fun s hs hs' => ?_⟩
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hBm : (p.B : ℝ) ≤ p.m := by
    have hB1 : 1 ≤ p.B := le_trans (by decide) (p.q_lower.trans p.B_lower)
    exact_mod_cast (le_self_pow₀ hB1 (by decide : 500 ≠ 0)).trans p.m_lower
  have hq0 : (0 : ℝ) < p.q := by linarith
  have hB0 : (0 : ℝ) < p.B := by linarith
  have hm0 : (0 : ℝ) < p.m := by linarith
  have hcs : 0 < chunkStart p u i := by unfold chunkStart; positivity
  have ha : 0 < p.a := by unfold Params.a Params.k; push_cast; positivity
  have hb : p.b = 100 * p.a := by unfold Params.a Params.b; ring
  have hs0 : 0 < s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold freq; nlinarith
  · have h1 : l * s < (16 * chunkStart p u i) * (800 * p.a) := by nlinarith
    have h2 : 102400 * freq p u i ≤ p.q * freq p u i :=
      mul_le_mul_of_nonneg_right (by linarith) (by unfold freq; positivity)
    unfold freq at h2 ⊢
    linarith
  · have hM : 1000 * (p.q : ℝ) ≤ p.M := p.M_lower
    have hm1 : (1 : ℝ) ≤ p.m := by linarith
    have hM1 : (1 : ℝ) ≤ p.M := by linarith
    have hdenom : 160 * (p.q : ℝ) * p.m * p.B < p.V := by
      have hqM : 160 * (p.q : ℝ) < p.M := by linarith
      calc 160 * (p.q : ℝ) * p.m * p.B
          = (160 * (p.q : ℝ)) * (p.m * p.B) := by ring
        _ < p.M * (p.m * p.B) := mul_lt_mul_of_pos_right hqM (by positivity)
        _ ≤ p.M * (p.m * p.m) := by gcongr
        _ ≤ p.M ^ 2 * (p.m * p.m) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = ((p.m : ℝ) * p.M) ^ 2 := by ring
        _ ≤ ((p.m : ℝ) * p.M) ^ 40 := pow_le_pow_right₀ (by nlinarith) (by decide)
    have hpa : p.a / 4 = 1 / (160 * (p.q : ℝ) * p.m * p.B) := by
      unfold Params.a Params.k; push_cast; ring
    have h1 : 1 < p.V * (p.a / 4) := by
      rw [hpa, mul_one_div, one_lt_div (by positivity)]
      exact hdenom
    have hV : 0 < p.V := by unfold Params.V; positivity
    nlinarith
theorem inv_freq_le {u : ℝ} (hu : 0 < u) (i : Fin p.B) :
    (freq p u i)⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hpow : (1 : ℝ) ≤ 16 ^ i.val := one_le_pow₀ (by norm_num)
  have hfreq : freq p u i = (16 : ℝ) ^ i.val / (320 * p.q * p.m * p.B * u) := by
    unfold freq chunkStart Params.a Params.k; push_cast; ring
  rw [hfreq, inv_div]
  calc 320 * (p.q : ℝ) * p.m * p.B * u / 16 ^ i.val
      ≤ 320 * (p.q : ℝ) * p.m * p.B * u := div_le_self (by positivity) hpow
    _ ≤ p.m * (p.B : ℝ) ^ 3 * u := by
        have h320 : 320 * (p.q : ℝ) ≤ (p.B : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h320 (show 0 ≤ (p.m : ℝ) * p.B * u by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
inductive Letter (B : ℕ)
  | bit
  | low (j : Fin B)
  | pad (j : Fin B)
  deriving DecidableEq
namespace Letter
variable {B : ℕ}
@[simp]
def scaled : Letter B → ℕ
  | bit => 0
  | low _ | pad _ => 1
@[simp]
def cost : Letter B → ℕ
  | bit | pad _ => 0
  | low _ => 1
def isPad (x : Letter B) : Prop :=
  ∃ j, x = pad j
def equiv (B : ℕ) : Letter B ≃ Option (Fin B ⊕ Fin B) where
  toFun
    | bit => none
    | low j => some (.inl j)
    | pad j => some (.inr j)
  invFun
    | none => bit
    | some (.inl j) => low j
    | some (.inr j) => pad j
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl
instance : Fintype (Letter B) := Fintype.ofEquiv _ (equiv B).symm
@[simp]
theorem card (B : ℕ) : Fintype.card (Letter B) = 2 * B + 1 := by
  simp [Fintype.card_congr (equiv B), two_mul]
end Letter
noncomputable section
variable {C R : Type*} [Ring R] {B : ℕ}
open Classical in
def mask (p : C → C → Prop) : Matrix C C R →+ Matrix C C R where
  toFun M := Matrix.of fun i j => if p i j then M i j else 0
  map_zero' := by ext; simp
  map_add' := by intro M N; ext; simp; split <;> simp
open Classical in
theorem mask_apply (p : C → C → Prop) (M : Matrix C C R) (i j : C) :
    mask p M i j = if p i j then M i j else 0 :=
  rfl
variable [Fintype C] [DecidableEq C]
structure Pot (C R : Type*) [Ring R] [Fintype C] [DecidableEq C] where
  grade : ℕ → ℕ → AddSubgroup (Matrix C C R)
  mono {d e c g : ℕ} : d ≤ e → g ≤ c → grade d c ≤ grade e g
  one_mem : 1 ∈ grade 0 0
  mul_mem {d e c g : ℕ} {x y : Matrix C C R} :
    x ∈ grade d c → y ∈ grade e g → x * y ∈ grade (d + e) (c + g)
  mask_mem {d c : ℕ} (p : C → C → Prop) {x : Matrix C C R} :
    x ∈ grade d c → mask p x ∈ grade d c
structure WindowTest (t : C → ℝ) (a b : ℝ) (m : ℕ) (T : Letter B → Matrix C C R)
    (p : Pot C R) where
  chunk : Fin B
  lo : Matrix C C R
  mid : Matrix C C R
  hi : Matrix C C R
  pool : Set (Matrix C C R)
  commute {x y} : x ∈ pool → y ∈ pool → Commute x y
  letter_pool x : T x ∈ pool
  lo_pool : lo ∈ pool
  mid_pool : mid ∈ pool
  hi_pool : hi ∈ pool
  idem : T .bit * T .bit = T .bit
  low_sub_pad j : T (.low j) - T (.pad j) = T .bit
  split : lo + mid + hi = T (.low chunk)
  letter_mem x : T x ∈ p.grade 1 0
  lo_mem : lo ∈ p.grade 1 0
  mid_mem : mid ∈ p.grade 1 1
  hi_mem : hi ∈ p.grade 1 0
  lo_mask_mem : mask (fun i j => a ≤ t i - t j) lo ∈ p.grade 1 m
  hi_mask_mem : mask (fun i j => t i - t j < b) hi ∈ p.grade 1 m
def Criterion (t : C → ℝ) (a b : ℝ) (m k : ℕ) (T : Letter B → Matrix C C R)
    (corr : Matrix C C R) : Prop :=
  ∀ (p : Pot C R), WindowTest t a b m T p →
    ∃ x ∈ p.grade (2*k) m, ∃ y ∈ p.grade (2*k) 0,
      T .bit - corr = x + y ∧ ∀ i j : C, y i j ≠ 0 → t i - t j < 2 * k * a
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
structure IsCorrection (p : Params) {C : Type} [Fintype C] [DecidableEq C]
    (t : C → ℝ) (f : Expr C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ 2 * p.k
  cost : f.deg Letter.cost ≤ p.d - p.m
  homogeneous : f.Homogeneous Letter.scaled p.d
  leaves : (f.leaves : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30)
  mass : (f.mass : ℝ) ≤ Real.exp (p.m * (p.B : ℝ) ^ 30)
  forces : f.Forces (fun i j l => l.isPad ∧ p.a ≤ t i - t j)
  criterion {R : Type} [Ring R] (T : Letter p.B → Matrix C C R) :
    Criterion t p.a p.b p.m p.k T (f.eval T)
def FormulaThm : Prop :=
  ∀ (p : Params) {C : Type} [Fintype C] [DecidableEq C] (t : C → ℝ),
    (Fintype.card C : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) →
    (∀ i j, t i - t j ≤ 4 / p.q) →
    ∃ f, IsCorrection p t f
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Rep ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
structure Setup extends Params where
  C : Type
  [finite : Fintype C]
  [dec : DecidableEq C]
  t : C → ℝ
  cells : (Fintype.card C : ℝ) ≤ Real.exp ((B : ℝ) ^ 4)
  span (i j : C) : t i - t j ≤ 4 / q
noncomputable instance _inst_setup_fin (s : Setup) : Fintype s.C := s.finite
noncomputable instance _inst_setup_dec (s : Setup) : DecidableEq s.C := s.dec
def Setup.base (p : Setup) : ℕ :=
  max (max 100 (Fintype.card p.C ^ 2)) ((2 * p.k + 1) ^ (2 * p.B + 4))
lemma Setup.base_ge (p : Setup) : 100 ≤ p.base :=
  le_trans (le_max_left ..) (le_max_left ..)
lemma Setup.base_pos (p : Setup) : 0 < p.base := by
  have := p.base_ge
  omega
lemma Setup.blocks_le_base (p : Setup) : Fintype.card p.C ^ 2 ≤ p.base :=
  le_trans (le_max_right ..) (le_max_left ..)
structure Input (p : Setup) where
  R : Type
  [ring : Ring R]
  T : Letter p.B → Matrix p.C p.C R
noncomputable instance _inst_input_ring {p : Setup} (i : Input p) : Ring i.R := i.ring
abbrev Val (p : Setup) := ∀ τ : Input p, Matrix p.C p.C τ.R
def Mark {p : Setup} (i j : p.C) (l : Letter p.B) : Prop :=
  l.isPad ∧ p.a ≤ p.t i - p.t j
structure Charge where
  deg : ℕ
  low : ℕ
  scaled : ℕ
  force : Prop
namespace Charge
instance : Zero Charge := ⟨⟨0, 0, 0, False⟩⟩
instance : Add Charge := ⟨fun x y =>
  ⟨x.deg + y.deg, x.low + y.low, x.scaled + y.scaled, x.force ∨ y.force⟩⟩
@[simp] lemma zero_deg : (0 : Charge).deg = 0 := rfl
@[simp] lemma zero_low : (0 : Charge).low = 0 := rfl
@[simp] lemma zero_scaled : (0 : Charge).scaled = 0 := rfl
@[simp] lemma zero_force : ¬ (0 : Charge).force := not_false
@[simp] lemma add_deg (x y : Charge) : (x + y).deg = x.deg + y.deg := rfl
@[simp] lemma add_low (x y : Charge) : (x + y).low = x.low + y.low := rfl
@[simp] lemma add_scaled (x y : Charge) : (x + y).scaled = x.scaled + y.scaled := rfl
@[simp] lemma add_force (x y : Charge) : (x + y).force ↔ x.force ∨ y.force := .rfl
theorem ext {x y : Charge} (h1 : x.deg = y.deg) (h2 : x.low = y.low)
    (h3 : x.scaled = y.scaled) (h4 : x.force = y.force) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
instance : AddCommMonoid Charge where
  nsmul := nsmulRec
  zero_add _ := by apply Charge.ext <;> simp
  add_zero _ := by apply Charge.ext <;> simp
  add_assoc _ _ _ := by apply Charge.ext <;> simp [add_assoc, or_assoc]
  add_comm _ _ := by apply Charge.ext <;> simp [add_comm, or_comm]
end Charge
variable {p : Setup}
structure Cert (v : ℕ) (c : Charge) (x : Val p) (f : Expr p.C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ c.deg
  cost : f.deg Letter.cost ≤ c.low
  homogeneous : f.Homogeneous Letter.scaled c.scaled
  forces : c.force → f.Forces Mark
  leaves : f.leaves ≤ v * c.deg
  mass : f.mass ≤ v ^ c.deg
  eq (τ : Input p) : f.eval τ.T = x τ
def Rep (n : ℕ) (c : Charge) (x : Val p) : Prop :=
  ∃ f, Cert (p.base ^ n) c x f
namespace Rep
variable {n : ℕ} {c d : Charge} {x y : Val p}
lemma weaken (h : Rep n c x) (hdeg : c.deg ≤ d.deg) (hlow : c.low ≤ d.low)
    (hscaled : c.scaled = d.scaled) (hforce : d.force → c.force) : Rep n d x := by
  have hp : 1 ≤ p.base ^ n := one_le_pow₀ p.base_pos
  obtain ⟨f, hf⟩ := h
  exact ⟨f, {
    deg := hf.deg.trans hdeg
    cost := hf.cost.trans hlow
    homogeneous := hscaled ▸ hf.homogeneous
    forces := fun hd => hf.forces (hforce hd)
    leaves := hf.leaves.trans (Nat.mul_le_mul_left _ hdeg)
    mass := hf.mass.trans (pow_le_pow_right₀ hp hdeg)
    eq := hf.eq
  }⟩
private lemma increase {v w : ℕ} {f : Expr p.C (Letter p.B)}
    (h : Cert v c x f) (hle : v ≤ w) : Cert w c x f :=
  { h with
    leaves := h.leaves.trans (Nat.mul_le_mul_right _ hle)
    mass := h.mass.trans (Nat.pow_le_pow_left hle _) }
lemma mono {n' : ℕ} (h : Rep n c x) (hle : n ≤ n') : Rep n' c x := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, increase hf (pow_le_pow_right₀ p.base_pos hle)⟩
lemma zero : Rep n c (0 : Val p) := by
  refine ⟨.diag 0 (fun _ => false), ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inl rfl
  · exact fun _ => rfl
  · exact Nat.zero_le _
  · exact one_le_pow₀ (one_le_pow₀ p.base_pos)
  · simp [Expr.eval]
private lemma add_cert {v w : ℕ} {f g : Expr p.C (Letter p.B)}
    (hf : Cert v c x f) (hg : Cert w c y g) (hc : 0 < c.deg) :
    Cert (v + w) c (x + y) (f.add g) where
  deg := max_le hf.deg hg.deg
  cost := max_le hf.cost hg.cost
  homogeneous := And.intro hf.homogeneous hg.homogeneous
  forces h := And.intro (hf.forces h) (hg.forces h)
  leaves := by
    rw [add_mul]
    exact add_le_add hf.leaves hg.leaves
  mass := (add_le_add hf.mass hg.mass).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hc.ne')
  eq τ := by rw [Pi.add_apply, Expr.eval, hf.eq, hg.eq]
lemma sum {ι : Type*} {s : Finset ι} {u : ι → Val p}
    (hc : 0 < c.deg) (hs : s.card ≤ p.base)
    (hu : ∀ i ∈ s, Rep n c (u i)) :
    Rep (n + 1) c (∑ i ∈ s, u i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    exact zero
  have h : ∃ f, Cert (p.base ^ n * s.card) c (∑ i ∈ s, u i) f := by
    clear hs
    induction hne using Finset.Nonempty.cons_induction with
    | singleton i => simpa [Rep] using hu i (Finset.mem_singleton_self i)
    | cons i s hi _ ih =>
        obtain ⟨f, hf⟩ := hu i (by simp)
        obtain ⟨g, hg⟩ := ih (fun j hj => hu j (by simp [hj]))
        rw [Finset.sum_cons, Finset.card_cons, mul_add, mul_one, add_comm _ (p.base ^ n)]
        exact ⟨_, add_cert hf hg hc⟩
  obtain ⟨f, hf⟩ := h
  refine ⟨f, increase hf ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hs
lemma add (hc : 0 < c.deg) (hx : Rep n c x) (hy : Rep n c y) :
    Rep (n + 1) c (x + y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨_, increase (add_cert hf hg hc) ?_⟩
  rw [← mul_two, pow_succ]
  exact Nat.mul_le_mul_left _ (by have := p.base_ge; omega)
open Expr
lemma mul (hx : Rep n c x) (hy : Rep n d y) :
    Rep n (c + d) (x * y) := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨g, hg⟩ := hy
  refine ⟨f.mul g, ?_⟩
  constructor
  · exact add_le_add hf.deg hg.deg
  · exact add_le_add hf.cost hg.cost
  · exact ⟨_, _, rfl, hf.homogeneous, hg.homogeneous⟩
  · exact Or.imp hf.forces hg.forces
  · rw [Charge.add_deg, mul_add]
    exact add_le_add hf.leaves hg.leaves
  · rw [Charge.add_deg, pow_add]
    exact Nat.mul_le_mul hf.mass hg.mass
  · intro τ
    rw [Pi.mul_apply, eval, hf.eq, hg.eq]
lemma diag (z : ℤ) (hz : z.natAbs ≤ 1) (b : p.C → Bool) :
    Rep (p := p) n 0 (fun τ => Matrix.diagonal fun i => if b i then (z : τ.R) else 0) := by
  refine ⟨.diag z b, ?_⟩
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inr rfl
  · exact False.elim
  · exact Nat.zero_le _
  · simpa [mass] using hz
  · intro τ
    simp [eval]
lemma one : Rep n 0 (1 : Val p) := by
  convert diag (p := p) (n := n) 1 le_rfl (fun _ => true) using 1
  funext τ
  simp
lemma neg (hx : Rep n c x) : Rep n c (-x) := by
  have h : Rep n 0 (-1 : Val p) := by
    convert diag (p := p) (n := n) (-1) le_rfl (fun _ => true) using 1
    funext τ
    ext i j
    by_cases h : i = j <;> simp [h]
  simpa using h.mul hx
lemma zsmul (hx : Rep n c x) (z : ℤ) (hz : z.natAbs ≤ p.base ^ c.deg) :
    Rep (n + 1) c (z • x) := by
  let a : Expr p.C (Letter p.B) := .diag z (fun _ => true)
  have ha : a.mass ≤ p.base ^ c.deg := max_le (one_le_pow₀ p.base_pos) hz
  obtain ⟨f, hf⟩ := hx
  refine ⟨a.mul f, ?_⟩
  constructor
  · simpa [Expr.deg, a] using hf.deg
  · simpa [Expr.deg, a] using hf.cost
  · exact ⟨0, _, zero_add _, Or.inr rfl, hf.homogeneous⟩
  · exact fun h => Or.inr (hf.forces h)
  · simpa [Expr.leaves, a] using
      hf.leaves.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ p.base_pos (Nat.le_succ n)))
  · rw [pow_succ', mul_pow]
    exact Nat.mul_le_mul ha hf.mass
  · intro τ
    have hae : a.eval τ.T = z • 1 := by
      ext i j
      by_cases h : i = j <;> simp [a, eval, h]
    rw [Pi.smul_apply, Expr.eval, hae, smul_mul_assoc, one_mul, hf.eq]
lemma nsmul (hx : Rep n c x) (k : ℕ) (hk : k ≤ p.base ^ c.deg) :
    Rep (n + 1) c (k • x) := by
  simpa using hx.zsmul k hk
private lemma of_blocks (hc : 0 < c.deg)
    (h : ∀ i j, Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c x := by
  have he : x = ∑ ij : p.C × p.C, fun τ => Matrix.single ij.1 ij.2 (x τ ij.1 ij.2) := by
    funext τ
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact sum hc (by simpa [pow_two] using p.blocks_le_base) (fun _ _ => h _ _)
private lemma mask_of_blocks (hc : 0 < c.deg)
    (P : p.C → p.C → Prop)
    (h : ∀ i j, P i j → Rep n c (fun τ => Matrix.single i j (x τ i j))) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  apply of_blocks hc
  intro i j
  simp only [mask_apply]
  by_cases hp : P i j
  · simpa [hp] using h i j hp
  · simp only [hp, ↓reduceIte, Matrix.single_zero]
    exact zero
lemma masked (hx : Rep n c x) (hc : 0 < c.deg) (P : p.C → p.C → Prop) :
    Rep (n + 1) c (fun τ => mask P (x τ)) := by
  have e (i : p.C) : Rep (p := p) n 0 (fun _ => Matrix.single i i 1) := by
    convert diag (p := p) (n := n) 1 le_rfl (fun j => decide (i = j)) using 1
    funext τ
    ext r s
    simp [Matrix.single_apply, Matrix.diagonal_apply]
    grind
  apply mask_of_blocks hc
  intro i j _
  convert ((e i).mul hx).mul (e j) using 1
  · simp
  · funext τ
    simp
private lemma block (i j : p.C) (l : Letter p.B) (P : Prop) (h : P → Mark i j l) :
    Rep (p := p) 0 ⟨1, l.cost, l.scaled, P⟩
      (fun τ => Matrix.single i j (τ.T l i j)) := by
  refine ⟨.block i j l, ?_⟩
  constructor
  · exact le_rfl
  · exact le_rfl
  · rfl
  · exact h
  · simp [Expr.leaves]
  · simp [mass]
  · simp [Expr.eval]
lemma letter (l : Letter p.B) : Rep (p := p) 1 ⟨1, l.cost, l.scaled, False⟩ (fun τ => τ.T l) :=
  of_blocks Nat.zero_lt_one fun i j => block i j l False False.elim
lemma masked_pad (j : Fin p.B) :
    Rep (p := p) 1 ⟨1, 0, 1, True⟩
      (fun τ => mask (fun i j => p.a ≤ p.t i - p.t j) (τ.T (.pad j))) :=
  mask_of_blocks (x := fun τ : Input p => τ.T (.pad j)) Nat.zero_lt_one _
    fun i i' hi => block i i' (.pad j) True fun _ => ⟨⟨j, rfl⟩, hi⟩
end Rep
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Estimates ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
open Real
variable (p : Params)
def Q : ℝ := exp ((p.B : ℝ) ^ 50)
def overhead : ℝ := 10000 * (log (Q p)) ^ 2
theorem base_le_Q : (p.B : ℝ) ≤ Q p := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast le_trans (by decide) (p.q_lower.trans p.B_lower)
  unfold Q
  calc (p.B : ℝ) ≤ (p.B : ℝ) ^ 50 := le_self_pow₀ hB (by decide)
    _ ≤ exp ((p.B : ℝ) ^ 50) := by linarith [add_one_le_exp ((p.B : ℝ) ^ 50)]
theorem cells_le_Q : exp ((p.B : ℝ) ^ 4) ≤ Q p := by
  have hB : (1 : ℝ) ≤ p.B := by exact_mod_cast le_trans (by decide) (p.q_lower.trans p.B_lower)
  exact exp_le_exp.mpr (pow_le_pow_right₀ hB (by decide))
theorem walls_le_Q : p.Z ≤ Q p := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hM0 : 0 ≤ p.M := le_trans (by positivity) p.M_lower
  unfold Q Params.Z
  calc ((p.m : ℝ) * p.M) ^ 60
      ≤ (exp p.B * exp p.B) ^ 60 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul p.m_upper p.M_upper hM0 (exp_pos _).le) 60
    _ = exp (120 * (p.B : ℝ)) := by
        rw [← exp_add, ← exp_nat_mul]; push_cast; ring_nf
    _ ≤ exp ((p.B : ℝ) ^ 50) := exp_le_exp.mpr <|
        (by nlinarith : 120 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide))
theorem overhead_nonneg : 0 ≤ overhead p := by unfold overhead; positivity
theorem birth {n : ℕ} (hn : n ≤ exp ((p.B : ℝ) ^ 30)) :
    1 / Q p + n * (1 / Q p) ≤ p.tol := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have h1 : (1 : ℝ) ≤ exp ((p.B : ℝ) ^ 30) := one_le_exp (by positivity)
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hnum : 1 + (n : ℝ) ≤ exp (1 + (p.B : ℝ) ^ 30) := by
    calc 1 + (n : ℝ) ≤ 2 * exp ((p.B : ℝ) ^ 30) := by linarith
      _ ≤ exp 1 * exp ((p.B : ℝ) ^ 30) := mul_le_mul_of_nonneg_right h2e (exp_pos _).le
      _ = exp (1 + (p.B : ℝ) ^ 30) := (exp_add ..).symm
  have hexp : 1 + (p.B : ℝ) ^ 30 - (p.B : ℝ) ^ 50 ≤ -((p.B : ℝ) ^ 40) := by
    have h1' : (1 : ℝ) ≤ (p.B : ℝ) ^ 40 := one_le_pow₀ (by linarith)
    have h30 : (p.B : ℝ) ^ 30 ≤ (p.B : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by decide)
    have h40 : 3 * (p.B : ℝ) ^ 40 ≤ (p.B : ℝ) ^ 50 := by
      calc 3 * (p.B : ℝ) ^ 40 ≤ p.B * (p.B : ℝ) ^ 40 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (p.B : ℝ) ^ 41 := by ring
        _ ≤ (p.B : ℝ) ^ 50 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith
  unfold Q Params.tol
  calc 1 / exp ((p.B : ℝ) ^ 50) + n * (1 / exp ((p.B : ℝ) ^ 50))
      = (1 + (n : ℝ)) / exp ((p.B : ℝ) ^ 50) := by ring
    _ ≤ exp (1 + (p.B : ℝ) ^ 30) / exp ((p.B : ℝ) ^ 50) :=
        div_le_div_of_nonneg_right hnum (exp_pos _).le
    _ = exp (1 + (p.B : ℝ) ^ 30 - (p.B : ℝ) ^ 50) := (exp_sub ..).symm
    _ ≤ exp (-((p.B : ℝ) ^ 40)) := exp_le_exp.mpr hexp
variable (η : ℝ) {C : Type}
def splitCharge (f : Expr C (Letter p.B)) : ℝ :=
  f.deg (fun _ => 1) * ((p.B : ℝ) ^ 3 + overhead p) + f.deg Letter.cost * η
def charge (f : Expr C (Letter p.B)) : ℝ :=
  log f.mass + splitCharge p η f
variable {η}
theorem charge_nonneg (hη : 0 ≤ η) (f : Expr C (Letter p.B)) : 0 ≤ charge p η f := by
  have hm : 0 ≤ log f.mass := log_nonneg (by exact_mod_cast f.mass_pos)
  have := overhead_nonneg p
  unfold charge splitCharge
  positivity
theorem exp_charge (f : Expr C (Letter p.B)) :
    exp (charge p η f) = f.mass * exp (splitCharge p η f) := by
  rw [charge, exp_add, exp_log (Nat.cast_pos.mpr f.mass_pos)]
variable (η)
theorem charge_diag (z : ℤ) (keep : C → Bool) (i : C) :
    |((if keep i then z else 0 : ℤ) : ℝ)| ≤ exp (charge p η (.diag z keep)) := by
  rw [exp_charge]
  split <;> simp [Expr.mass, splitCharge, Expr.deg]
theorem charge_block (i j : C) (l : Letter p.B) :
    charge p η (.block i j l) = ((p.B : ℝ) ^ 3 + l.cost * η) + overhead p := by
  simp [charge, splitCharge, Expr.mass, Expr.deg]
  ring
theorem charge_mul (f g : Expr C (Letter p.B)) :
    charge p η (.mul f g) = charge p η f + charge p η g := by
  have hm (e : Expr C (Letter p.B)) : (e.mass : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr e.mass_pos.ne'
  simp only [charge, splitCharge, Expr.mass, Expr.deg, Nat.cast_mul, Nat.cast_add]
  rw [log_mul (hm _) (hm _)]
  ring
variable {η}
theorem charge_add (hη : 0 ≤ η) (h : ℝ) (f g : Expr C (Letter p.B)) :
    exp (h + charge p η f) + exp (h + charge p η g) ≤
      exp (h + charge p η (.add f g)) := by
  have := overhead_nonneg p
  rw [exp_add, exp_add, exp_add, ← mul_add, exp_charge, exp_charge, exp_charge,
    Expr.mass, Nat.cast_add, add_mul]
  simp only [splitCharge, Expr.deg]
  gcongr <;> simp
theorem width_with_charge [Fintype C] [DecidableEq C] {t : C → ℝ}
    (hη : 0 ≤ η) {f : Expr C (Letter p.B)} (hf : IsCorrection p t f) :
    p.B + overhead p + charge p η f + (p.B : ℝ) ^ 4 ≤
      ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 := by
  have hB_nat : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast hB_nat
  have hm : (1 : ℝ) ≤ p.m := by
    exact_mod_cast (pow_pos (by omega : 0 < p.B) 500).trans_le p.m_lower
  have hmd : p.m ≤ p.d := by
    unfold Params.d
    have : 1 ≤ 2 * p.B := by omega
    nlinarith
  have hc : (f.deg Letter.cost : ℝ) ≤ (p.d : ℝ) - p.m := by exact_mod_cast hf.cost
  unfold charge splitCharge overhead Q
  rw [log_exp]
  have hlog : log (f.mass : ℝ) ≤ p.m * (p.B : ℝ) ^ 30 :=
    (log_le_log (Nat.cast_pos.mpr f.mass_pos) hf.mass).trans_eq (log_exp _)
  have hdeg : (f.deg (fun _ => 1) : ℝ) ≤ 8 * p.m * p.B := by
    have h1 : (f.deg (fun _ => 1) : ℝ) ≤ 2 * p.k := by exact_mod_cast hf.deg
    unfold Params.k at h1
    push_cast at h1
    linarith
  have hcost : (f.deg Letter.cost : ℝ) * η ≤ ((p.d : ℝ) - p.m) * η :=
    mul_le_mul_of_nonneg_right hc hη
  have hB1 : (p.B : ℝ) ≤ (p.B : ℝ) ^ 100 := le_self_pow₀ (by linarith) (by decide)
  have hB3 : (p.B : ℝ) ^ 3 ≤ (p.B : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  have hB4 : (p.B : ℝ) ^ 4 ≤ (p.B : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  have hB30 : (p.B : ℝ) ^ 30 ≤ (p.B : ℝ) ^ 100 := pow_le_pow_right₀ (by linarith) (by decide)
  have hB100 : ((p.B : ℝ) ^ 50) ^ 2 = (p.B : ℝ) ^ 100 := by ring
  have hdeg_term : (f.deg (fun _ => 1) : ℝ) * ((p.B : ℝ) ^ 3 + 10000 * ((p.B : ℝ) ^ 50) ^ 2) ≤
      8 * p.m * p.B * (10001 * (p.B : ℝ) ^ 100) := by
    rw [hB100]
    exact mul_le_mul hdeg (by linarith) (by positivity) (by positivity)
  have hcoeff : 10002 + (p.m : ℝ) + 80008 * p.m * p.B ≤ p.m * (p.B : ℝ) ^ 2 := by nlinarith
  have hmain : (10002 + (p.m : ℝ) + 80008 * p.m * p.B) * (p.B : ℝ) ^ 100 ≤ p.m * (p.B : ℝ) ^ 200 := by
    calc (10002 + (p.m : ℝ) + 80008 * p.m * p.B) * (p.B : ℝ) ^ 100
        ≤ p.m * (p.B : ℝ) ^ 2 * (p.B : ℝ) ^ 100 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = p.m * (p.B : ℝ) ^ 102 := by ring
      _ ≤ p.m * (p.B : ℝ) ^ 200 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
  have hmass : (p.m : ℝ) * (p.B : ℝ) ^ 30 ≤ p.m * (p.B : ℝ) ^ 100 :=
    mul_le_mul_of_nonneg_left hB30 (by positivity)
  linarith
theorem width_le_Q (hη : 0 ≤ η) (hη' : η ≤ (p.B : ℝ) ^ 402) :
    ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200 ≤ Q p := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hdm : (p.d : ℝ) - p.m ≤ 2 * p.m * p.B := by
    unfold Params.d; push_cast; linarith [Nat.cast_nonneg (α := ℝ) p.m]
  have h1 : ((p.d : ℝ) - p.m) * η ≤ 2 * p.m * (p.B : ℝ) ^ 403 := by
    calc ((p.d : ℝ) - p.m) * η ≤ (2 * p.m * p.B) * (p.B : ℝ) ^ 402 :=
          mul_le_mul hdm hη' hη (by positivity)
      _ = 2 * p.m * (p.B : ℝ) ^ 403 := by ring
  have h2 : (p.B : ℝ) ^ 200 ≤ (p.B : ℝ) ^ 403 := pow_le_pow_right₀ (by linarith) (by decide)
  have h3 : (p.m : ℝ) * (p.B : ℝ) ^ 200 ≤ p.m * (p.B : ℝ) ^ 403 :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hBe : (p.B : ℝ) ≤ exp p.B := by linarith [add_one_le_exp (p.B : ℝ)]
  unfold Q
  calc ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200
      ≤ 3 * p.m * (p.B : ℝ) ^ 403 := by linarith
    _ ≤ p.m * (p.B : ℝ) ^ 404 := by
        calc 3 * (p.m : ℝ) * (p.B : ℝ) ^ 403
            = p.m * (3 * (p.B : ℝ) ^ 403) := by ring
          _ ≤ p.m * (p.B * (p.B : ℝ) ^ 403) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
          _ = p.m * (p.B : ℝ) ^ 404 := by ring
    _ ≤ exp p.B * exp p.B ^ 404 :=
        mul_le_mul p.m_upper (pow_le_pow_left₀ (by positivity) hBe 404) (by positivity) (exp_pos _).le
    _ = exp (405 * (p.B : ℝ)) := by rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
    _ ≤ exp ((p.B : ℝ) ^ 50) := exp_le_exp.mpr <|
        (by nlinarith : 405 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
def Series (α R : Type*) := Multiset α → R
namespace Series
variable {α β R : Type*} [Ring R]
instance : AddCommGroup (Series α R) := inferInstanceAs (AddCommGroup (Multiset α → R))
def coeff (s : Multiset α) : Series α R →+ R where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl
theorem ext {f g : Series α R} (h : ∀ s, coeff s f = coeff s g) : f = g :=
  funext h
def ofCoeff (p : Multiset α → R) : Series α R := p
@[simp]
theorem coeff_ofCoeff (p : Multiset α → R) (s : Multiset α) : coeff s (ofCoeff p) = p s :=
  rfl
instance : Mul (Series α R) where
  mul f g := ofCoeff fun s => (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum
theorem coeff_mul (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum :=
  rfl
@[simp]
theorem coeff_mul_empty (f g : Series α R) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]
instance : NonUnitalNonAssocRing (Series α R) where
  zero_mul _ := by apply Series.ext; intro _; simp [coeff_mul]
  mul_zero _ := by apply Series.ext; intro _; simp [coeff_mul]
  left_distrib _ _ _ := by apply Series.ext; intro _; simp [coeff_mul, mul_add, Multiset.sum_map_add]
  right_distrib _ _ _ := by apply Series.ext; intro _; simp [coeff_mul, add_mul, Multiset.sum_map_add]
def D (x : α) : Series α R →+ Series α R where
  toFun f := ofCoeff (fun s => coeff (x ::ₘ s) f)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem coeff_D (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f :=
  rfl
theorem D_mul (x : α) (f g : Series α R) :
    D x (f * g) = D x f * g + f * D x g := by
  apply Series.ext; intro _
  simp [coeff_mul, coeff_D, add_comm]
open Classical in
def const : R →+ Series α R where
  toFun r := ofCoeff fun s => if s = 0 then r else 0
  map_zero' := by apply Series.ext; intro _; simp
  map_add' _ _ := by apply Series.ext; intro _; simp; split <;> simp
open Classical in
theorem coeff_const (s : Multiset α) (r : R) :
    coeff s (const r) = if s = 0 then r else 0 :=
  rfl
@[simp]
theorem coeff_const_empty (r : R) :
    coeff (0 : Multiset α) (const r) = r := by
  simp [coeff_const]
@[simp]
theorem D_const (x : α) (r : R) : D x (const r) = 0 := by
  apply Series.ext; intro _
  simp [coeff_D, coeff_const]
theorem coeff_const_mul (s : Multiset α) (r : R) (f : Series α R) :
    coeff s (const r * f) = r * coeff s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, zero_mul, zero_add, ih]
theorem coeff_mul_const (s : Multiset α) (f : Series α R) (r : R) :
    coeff s (f * const r) = coeff s f * r := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, mul_zero, add_zero, ih]
instance : Ring (Series α R) where
  mul_assoc f g h := by
    apply Series.ext; intro s
    induction s using Multiset.induction_on generalizing f g h with
    | empty => simp [mul_assoc]
    | cons x s ih =>
      rw [← coeff_D, ← coeff_D]
      simp only [D_mul, add_mul, mul_add, map_add, ih, add_assoc]
  one := const 1
  one_mul f := by apply Series.ext; intro _; exact (coeff_const_mul _ _ _).trans (one_mul _)
  mul_one f := by apply Series.ext; intro _; exact (coeff_mul_const _ _ _).trans (mul_one _)
@[simp]
theorem const_one : const (1 : R) = (1 : Series α R) :=
  rfl
open Classical in
theorem coeff_one (s : Multiset α) :
    coeff s (1 : Series α R) = if s = 0 then 1 else 0 :=
  rfl
@[simp]
theorem coeff_one_empty :
    coeff 0 (1 : Series α R) = 1 :=
  coeff_const_empty _
@[simp]
theorem D_one (x : α) : D x (1 : Series α R) = 0 :=
  D_const _ _
theorem const_mul (x y : R) :
    const (x * y) = (const x : Series α R) * const y := by
  apply Series.ext; intro _
  rw [coeff_const_mul, coeff_const, coeff_const]
  split <;> simp
def pull (σ : β → α) : Series α R →+ Series β R where
  toFun f := ofCoeff (fun s => coeff (s.map σ) f)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem coeff_pull (σ : β → α) (s : Multiset β) (f : Series α R) :
    coeff s (pull σ f) = coeff (s.map σ) f :=
  rfl
theorem D_pull (σ : β → α) (x : β) (f : Series α R) :
    D x (pull σ f) = pull σ (D (σ x) f) := by
  apply Series.ext; intro _; simp [coeff_D, coeff_pull]
@[simp]
theorem pull_one (σ : β → α) : pull σ (1 : Series α R) = 1 := by
  apply Series.ext; intro _
  rw [coeff_pull, coeff_one, coeff_one]
  classical
  exact if_congr Multiset.map_eq_zero rfl rfl
theorem pull_mul (σ : β → α) (f g : Series α R) :
    pull σ (f * g) = pull σ f * pull σ g := by
  apply Series.ext; intro s
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp [coeff_pull]
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D]
    simp only [D_pull, D_mul, map_add, ih]
def expo (T : α → R) : Series α R :=
  ofCoeff (fun s => (s.toList.map T).prod)
variable {T : α → R}
theorem coeff_expo (s : Multiset α) (T : α → R) :
    coeff s (expo T) = (s.toList.map T).prod :=
  rfl
@[simp]
theorem coeff_expo_empty (T : α → R) : coeff 0 (expo T) = 1 := by
  simp [coeff_expo]
theorem coeff_expo_list (hc : ∀ x y, Commute (T x) (T y)) (l : List α) :
    coeff (l : Multiset α) (expo T) = (l.map T).prod := by
  have h : List.Perm l (l : Multiset α).toList := Multiset.coe_eq_coe.mp (by simp)
  refine ((h.map T).prod_eq' ?_).symm
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc
theorem coeff_expo_cons (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = T x * coeff s (expo T) := by
  simpa only [coeff_expo, ← Multiset.cons_coe, Multiset.coe_toList, List.map_cons,
    List.prod_cons] using coeff_expo_list hc (x :: s.toList)
theorem coeff_expo_cons' (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = coeff s (expo T) * T x := by
  have e : ((s.toList ++ [x]) : Multiset α) = x ::ₘ s := by
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
  rw [← e, coeff_expo_list hc]
  simp [coeff_expo]
theorem D_expo (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = expo T * const (T x) := by
  apply Series.ext; intro _; rw [coeff_D, coeff_mul_const, coeff_expo_cons' hc]
theorem D_expo' (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = const (T x) * expo T := by
  apply Series.ext; intro _; rw [coeff_D, coeff_const_mul, coeff_expo_cons hc]
theorem pull_expo (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α) :
    pull σ (expo T) = expo (T ∘ σ) := by
  apply Series.ext; intro s
  rw [coeff_pull]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, coeff_expo_cons hc, coeff_expo_cons (T := T ∘ σ) (fun _ _ => hc _ _), ih]
    rfl
end Series
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
inductive Side
  | fast
  | slow
def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u
def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : (Series α (Matrix C C R)) →+ (Series α (Matrix C C R)) where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by apply Series.ext; intro _; simp
  map_add' _ _ := by apply Series.ext; intro _; simp
theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl
variable (t : C → ℝ)
def iterate (u : ℝ) (T : α → (Matrix C C R)) : ℕ → (Series α (Matrix C C R)) × (Series α (Matrix C C R))
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let err := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 err) * v.1,
      v.2 * (1 - cut .slow t u 0 err))
theorem coeff_iterate_empty (u : ℝ) (T : α → (Matrix C C R)) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]
def fast (u : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1
def slow (u : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2
def window (a b : ℝ) (T : α → (Matrix C C R)) : (Series α (Matrix C C R)) :=
  fast t a T * expo T * slow t b T
def mark (u : ℝ) (T : α → (Matrix C C R)) (L : (Matrix C C R)) : (Series α (Matrix C C R)) :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)
def insertWindow (a b : ℝ) (T : α → (Matrix C C R)) (x : α) : (Series α (Matrix C C R)) :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T
structure Term (B : ℕ) where
  slots : Multiset (Letter B)
  pad : Fin B
  high : ℕ
  extra : Bool
variable {B : ℕ}
namespace Term
theorem ext {x y : Term B} (h1 : x.slots = y.slots) (h2 : x.pad = y.pad)
    (h3 : x.high = y.high) (h4 : x.extra = y.extra) : x = y := by
  cases x; cases y; simp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4; rfl
def eval (a b : ℝ) (T : Letter B → (Matrix C C R)) (e : Term B) : (Matrix C C R) :=
  coeff e.slots (insertWindow t a b T (.pad e.pad)) *
    coeff (Multiset.replicate e.high .bit) (fast t b T) *
    (if e.extra then T .bit else 1)
structure Bounds (m k : ℕ) (e : Term B) : Prop where
  degree : e.slots.card + 1 + e.high + 1 ≤ 2 * k
  scaled : (e.slots.map Letter.scaled).sum + 1 = 2 * m * B
  cost : (e.slots.map Letter.cost).sum ≤ 2 * m * B - m
end Term
def HasTemplate (B : ℕ) (a b : ℝ) (m k : ℕ) : Prop :=
  ∃ (s : Finset (Term B)) (c : Term B → ℤ),
    s.card ≤ (2 * k + 1) ^ (2 * B + 4) ∧
    (∀ e ∈ s, Term.Bounds m k e) ∧
    (∀ e, (c e).natAbs ≤ 2 ^ (12 * k)) ∧
    ∀ {R : Type*} [Ring R] (T : Letter B → Matrix C C R),
      Criterion t a b m k T (∑ e ∈ s, c e • e.eval t a b T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Counting ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
variable {α : Type*} [DecidableEq α] {n B : ℕ}
private def counts (s : Multiset α) (h : s.card ≤ n) : α → Fin (n + 1) :=
  fun x => ⟨s.count x, Nat.lt_succ_of_le ((s.count_le_card x).trans h)⟩
private theorem counts_inj {s t : Multiset α} {hs : s.card ≤ n} {ht : t.card ≤ n}
    (e : counts s hs = counts t ht) : s = t :=
  Multiset.ext.mpr fun x => congrArg Fin.val (congrFun e x)
theorem card_antidiagonal_le [Fintype α] {s : Multiset α} (h : s.card ≤ n) :
    s.antidiagonal.toFinset.card ≤ (n + 1) ^ Fintype.card α := by
  have ha (x : s.antidiagonal.toFinset) : x.val.1 + x.val.2 = s :=
    Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp x.property)
  have hc (x : s.antidiagonal.toFinset) : x.val.1.card ≤ n :=
    calc
      _ ≤ x.val.1.card + x.val.2.card := Nat.le_add_right _ _
      _ ≤ n := by rw [← Multiset.card_add, ha]; exact h
  let f := fun x => counts _ (hc x)
  have hi : Function.Injective f := by
    intro x y e
    have e₁ := counts_inj e
    have eq := (ha x).trans (ha y).symm
    rw [e₁] at eq
    exact Subtype.ext (Prod.ext e₁ (add_left_cancel eq))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi
theorem exists_term_finset (m k : ℕ) (hk : 0 < k) (hB : B ≤ 2 * k) :
    ∃ s : Finset (Term B), (∀ e, e ∈ s ↔ Term.Bounds m k e) ∧
      s.card ≤ (2 * k + 1) ^ (2 * B + 4) := by
  let P (e : Term B) := Term.Bounds m k e
  let f (x : Subtype P) :
      ((Letter B → Fin (2 * k + 1)) × Fin B × Fin (2 * k + 1) × Bool) :=
    (counts x.val.slots (by have := x.property.degree; omega),
      x.val.pad, ⟨x.val.high, by have := x.property.degree; omega⟩, x.val.extra)
  have hi : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Term.ext (counts_inj h.1) h.2.1 h.2.2.1 h.2.2.2)
  let := Fintype.ofInjective f hi
  refine ⟨Finset.univ.map (Function.Embedding.subtype P), ?_, ?_⟩
  · intro e
    simp [P]
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Letter.card] at h
  rw [Finset.card_map, Finset.card_univ]
  apply h.trans
  rw [show 2 * B + 4 = 2 * B + 1 + (1 + (1 + 1)) by omega, pow_add _ (2 * B + 1)]
  apply Nat.mul_le_mul_left
  rw [pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Newton ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
variable {R α : Type*} [Ring R]
namespace Series
def Vanishes (n : ℕ) (f : Series α R) : Prop :=
  ∀ s : Multiset α, s.card < n → coeff s f = 0
variable {n m : ℕ} {f g : Series α R}
theorem Vanishes.mul (hf : Vanishes n f) (hg : Vanishes m g) :
    Vanishes (n + m) (f * g) := by
  intro s hs
  rw [coeff_mul]
  apply Multiset.sum_eq_zero
  intro _ hx
  obtain ⟨⟨p, q⟩, h, rfl⟩ := Multiset.mem_map.mp hx
  have hpq : p + q = s := Multiset.mem_antidiagonal.mp h
  change coeff p f * coeff q g = 0
  rw [← hpq, Multiset.card_add] at hs
  by_cases hp : p.card < n
  · rw [hf _ hp, zero_mul]
  · rw [hg _ (by omega), mul_zero]
theorem Vanishes.sub (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f - g) := by
  intro s hs
  rw [map_sub, hf _ hs, hg _ hs, sub_self]
theorem Vanishes.add (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f + g) := by
  intro s hs
  rw [map_add, hf _ hs, hg _ hs, add_zero]
theorem vanishes_zero (f : Series α R) : Vanishes 0 f := by
  intro _ h
  exact ((Nat.not_lt_zero _) h).elim
theorem Vanishes.mul_left (hf : Vanishes n f) (g : Series α R) : Vanishes n (g * f) := by
  simpa using (vanishes_zero g).mul hf
theorem Vanishes.mul_right (hf : Vanishes n f) (g : Series α R) : Vanishes n (f * g) :=
  hf.mul (vanishes_zero g)
theorem vanishes_one : Vanishes 1 f ↔ coeff 0 f = 0 := by
  simp [Vanishes]
theorem eq_zero_of_vanishes (hf : ∀ n, Vanishes n f) : f = 0 := by
  apply Series.ext; intro s
  rw [map_zero, hf (s.card + 1) s (Nat.lt_succ_self _)]
theorem leftRightInverse (h : f * g = 1) (hf : coeff 0 f = 1) :
    g * f = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  induction n with
  | zero => apply vanishes_zero
  | succ n ih =>
    have h₁ : Vanishes 1 (1 - f) := vanishes_one.mpr (by simp [hf])
    have e : (1 - f) * (g * f - 1) = g * f - 1 := by
      rw [sub_mul, one_mul, mul_sub f, ← mul_assoc f, h, one_mul,
        mul_one, sub_self, sub_zero]
    rw [Nat.add_comm, ← e]
    exact h₁.mul ih
end Series
open Series
variable {C : Type*} [Fintype C] [DecidableEq C]
variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)
theorem Series.Vanishes.cut {f : (Series α (Matrix C C R))} {n : ℕ} (h : Vanishes n f)
    (side : Side) : Vanishes n (Window.cut side t u 0 f) := by
  intro s hs
  rw [coeff_cut, h s hs, map_zero]
theorem cut_fast_add_slow (n : ℕ) (f : (Series α (Matrix C C R))) :
    cut .fast t u n f + cut .slow t u n f = f := by
  apply Series.ext; intro s; ext i j
  rw [map_add, coeff_cut, coeff_cut, Matrix.add_apply, mask_apply, mask_apply]
  simp only [Side.allows, ← not_le]
  split <;> simp_all
private theorem quadratic {x p q : Series α R} {n : ℕ}
    (h : Vanishes n (x - 1)) (hp : Vanishes n p) (hq : Vanishes n q)
    (he : p + q = x - 1) :
    Vanishes (n + n) ((1 - p) * x * (1 - q) - 1) := by
  have ex : x = p + q + 1 := by rw [he, sub_add_cancel]
  have e : (1 - p) * x * (1 - q) - 1 =
      p * x * q - p * (x - 1) - (x - 1) * q := by rw [ex]; noncomm_ring
  rw [e]
  exact (((hp.mul_right _).mul hq).sub (hp.mul h)).sub (h.mul hq)
private theorem vanish_error (n : ℕ) : Vanishes (2 ^ n)
    ((iterate t u T n).1 * expo T * (iterate t u T n).2 - 1) := by
  induction n with
  | zero => simp [iterate, vanishes_one]
  | succ n ih =>
    rw [iterate, pow_succ, mul_two]
    simpa only [mul_assoc] using
      quadratic ih (ih.cut t u .fast) (ih.cut t u .slow) (cut_fast_add_slow _ _ _ _)
private theorem stable (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T (n + 1)).1 = coeff s (iterate t u T n).1 ∧
    coeff s (iterate t u T (n + 1)).2 = coeff s (iterate t u T n).2 := by
  have h := vanish_error t u T n
  rw [iterate]
  constructor
  · dsimp only
    rw [sub_mul, one_mul, map_sub, (h.cut t u .fast).mul_right _ s hs, sub_zero]
  · dsimp only
    rw [mul_sub, mul_one, map_sub, (h.cut t u .slow).mul_left _ s hs, sub_zero]
theorem coeff_iterate (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
    coeff s (iterate t u T n).2 = coeff s (slow t u T) := by
  have h (k l : ℕ) (hk : s.card < 2 ^ k) (hl : k ≤ l) :
      coeff s (iterate t u T l).1 = coeff s (iterate t u T k).1 ∧
      coeff s (iterate t u T l).2 = coeff s (iterate t u T k).2 := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ l hl ih =>
      have hh : s.card < 2 ^ l := hk.trans_le (Nat.pow_le_pow_right (by decide) hl)
      obtain ⟨h₁, h₂⟩ := stable t u T l s hh
      rw [h₁, h₂]
      exact ih
  obtain hl | hl := le_total s.card n
  · exact h _ _ (Nat.lt_two_pow_self) hl
  · exact ⟨(h _ _ hs hl).1.symm, (h _ _ hs hl).2.symm⟩
@[simp]
theorem coeff_fast_empty : coeff 0 (fast t u T) = 1 :=
  (coeff_iterate_empty t u T 0).1
@[simp]
theorem coeff_slow_empty : coeff 0 (slow t u T) = 1 :=
  (coeff_iterate_empty t u T 0).2
theorem sandwich :
    fast t u T * expo T * slow t u T = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  let x := (iterate t u T n).1
  let y := (iterate t u T n).2
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have ha : Vanishes n (fast t u T - x) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).1]
    exact sub_self _
  have hb : Vanishes n (slow t u T - y) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).2]
    exact sub_self _
  have hc : Vanishes n (x * expo T * y - 1) :=
    fun s hs => vanish_error _ _ _ _ s (hs.trans hlt)
  have e :
      fast t u T * expo T * slow t u T - 1 =
        (fast t u T - x) * expo T * slow t u T +
        x * expo T * (slow t u T - y) + (x * expo T * y - 1) := by noncomm_ring
  rw [e]
  exact (((ha.mul_right _).mul_right _).add (hb.mul_left _)).add hc
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Packed ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window Series
def charge {B : ℕ} (s : Multiset (Letter B)) : Charge :=
  ⟨s.card, (s.map Letter.cost).sum, (s.map Letter.scaled).sum, False⟩
@[simp] lemma charge_deg {B : ℕ} (s : Multiset (Letter B)) :
    (charge s).deg = s.card := rfl
@[simp] lemma charge_zero (B : ℕ) : charge (0 : Multiset (Letter B)) = 0 := by
  apply Charge.ext <;> simp [charge]
lemma charge_add {B : ℕ} (s t : Multiset (Letter B)) :
    charge (s + t) = charge s + charge t := by
  apply Charge.ext <;> simp [charge]
abbrev Family (p : Setup) := ∀ τ : Input p, Series (Letter p.B) (Matrix p.C p.C τ.R)
variable {p : Setup}
def Packed (n : ℕ) (c : Charge) (f : Family p) : Prop :=
  ∀ s : Multiset (Letter p.B), s.card ≤ 2 * p.k →
    Rep n (c + charge s) (fun τ => coeff s (f τ))
namespace Packed
variable {c d : Charge} {n n' : ℕ} {f g : Family p}
lemma mono (hf : Packed n c f) (h : n ≤ n') : Packed n' c f :=
  fun _ hs => (hf _ hs).mono h
lemma const {x : Val p} (hx : Rep n c x) : Packed n c (fun τ => const (x τ)) := by
  intro s _
  by_cases hs : s = 0
  · simpa [hs]
  · simp only [coeff_const, if_neg hs]
    exact Rep.zero
lemma one : Packed n 0 (1 : Family p) :=
  const Rep.one
lemma expo : Packed (p := p) 1 0 (fun τ => expo τ.T) := by
  have aux (l : List (Letter p.B)) :
      Rep (p := p) 1 (charge (l : Multiset (Letter p.B))) (fun τ => (l.map τ.T).prod) := by
    induction l with
    | nil =>
      simp only [Multiset.coe_nil, charge_zero, List.map_nil, List.prod_nil]
      exact Rep.one
    | cons a l ih =>
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, charge_add]
      simp only [List.map_cons, List.prod_cons]
      apply Rep.mul _ ih
      simpa [charge] using Rep.letter (p := p) a
  intro s _
  simpa [coeff_expo] using aux s.toList
lemma sub (hf : Packed n c f) (hg : Packed n c g) (hc : 0 < c.deg) :
    Packed (n + 1) c (f - g) := by
  intro s hs
  simp only [Pi.sub_apply, map_sub]
  simp only [sub_eq_add_neg]
  exact Rep.add (by simp; omega) (hf s hs) (hg s hs).neg
lemma mul (hf : Packed n c f) (hg : Packed n d g) : Packed (n + 2) (c + d) (f * g) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    simp only [Pi.mul_apply, coeff_mul_empty]
    apply Rep.mono (n := n) _ (by omega)
    simpa only [charge_zero, add_zero] using! (hf _ hs).mul (hg _ hs)
  have hpos : 0 < s.card := Multiset.card_pos.mpr h
  let pairs := s.antidiagonal
  have hcard : pairs.toFinset.card ≤ p.base :=
    calc
      _ ≤ (2 * p.k + 1) ^ Fintype.card (Letter p.B) := card_antidiagonal_le hs
      _ ≤ (2 * p.k + 1) ^ (2 * p.B + 4) :=
        Nat.pow_le_pow_right (by omega) (by rw [Letter.card]; omega)
      _ ≤ _ := le_max_right ..
  let term (ij : Multiset (Letter p.B) × Multiset (Letter p.B)) : Val p :=
    (fun τ => coeff ij.1 (f τ) * coeff ij.2 (g τ))
  have he : (fun τ => coeff s ((f * g) τ)) = ∑ ij ∈ pairs.toFinset, pairs.count ij • term ij := by
    funext τ
    rw [Pi.mul_apply, coeff_mul, Finset.sum_multiset_map_count, Finset.sum_apply]
    rfl
  rw [he]
  apply Rep.sum (by simp only [Charge.add_deg, charge_deg]; omega) hcard
  rintro ⟨i, j⟩ hij
  have hsum : i + j = s := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hij)
  apply Rep.nsmul
  · have hbound : i.card + j.card ≤ 2 * p.k := by rwa [← Multiset.card_add, hsum]
    rw [← hsum, charge_add, add_add_add_comm]
    exact (hf _ (by omega)).mul (hg _ (by omega))
  · calc
      _ ≤ pairs.card := Multiset.count_le_card _ _
      _ = 2 ^ s.card := Multiset.card_antidiagonal s
      _ ≤ p.base ^ (c + d + charge s).deg := by
        simp only [Charge.add_deg, charge_deg]
        have := p.base_ge
        gcongr <;> omega
lemma cut (hf : Packed n c f) (hc : 0 < c.deg) (side : Side) (u : ℝ) (offset : ℕ) :
    Packed (n + 1) c (fun τ => cut side p.t u offset (f τ)) := by
  intro s hs
  simp only [coeff_cut]
  exact (hf _ hs).masked (by simp; omega) _
lemma correct (hf : Packed n 0 f) (h : ∀ τ, coeff 0 (f τ) = 1) (side : Side) (u : ℝ) :
    Packed (n + 1) 0 (fun τ => 1 - Window.cut side p.t u 0 (f τ - 1)) := by
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0, coeff_cut, h]
    exact Rep.one
  · simp only [map_sub, coeff_one, coeff_cut, if_neg hs0, map_zero, sub_zero, zero_sub]
    exact ((hf _ hs).masked (by simp [Multiset.card_pos.mpr hs0]) _).neg
lemma newton (p : Setup) (u : ℝ) (n : ℕ) :
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).1) ∧
    Packed (7 * n + 1) 0 (fun τ => (iterate p.t u τ.T n).2) := by
  induction n with
  | zero => exact ⟨one, one⟩
  | succ n ih =>
    let x : Family p := fun τ => (iterate p.t u τ.T n).1
    let y : Family p := fun τ => (iterate p.t u τ.T n).2
    let sandwich : Family p := fun τ => x τ * Series.expo τ.T * y τ
    have he : Packed (7 * n + 5) 0 sandwich := by
      simpa only [add_zero] using!
        (ih.1.mul (expo.mono (by omega))).mul (ih.2.mono (by omega))
    have he0 (τ) : coeff 0 (sandwich τ) = 1 := by simp [sandwich, x, y, coeff_iterate_empty]
    rw [show 7 * (n + 1) + 1 = 7 * n + 5 + 1 + 2 from by omega]
    constructor
    · simpa only [add_zero] using! (he.correct he0 .fast u).mul (ih.1.mono (by omega))
    · have hy : Packed (7 * n + 5 + 1) 0 y := ih.2.mono (by omega)
      simpa only [add_zero] using! hy.mul (he.correct he0 .slow u)
lemma factors (hn : 2 * p.k < 2 ^ n) (u : ℝ) :
    Packed (7 * n + 1) 0 (fun τ => fast p.t u τ.T) ∧
    Packed (7 * n + 1) 0 (fun τ => slow p.t u τ.T) := by
  obtain ⟨hx, hy⟩ := newton p u n
  constructor
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).1]
    exact hx s hs
  · intro s hs
    simp_rw [← (coeff_iterate p.t u _ n s (hs.trans_lt hn)).2]
    exact hy s hs
lemma insert (hn : 2 * p.k < 2 ^ n) (j : Fin p.B) :
    Packed (7 * n + 11) ⟨1, 0, 1, True⟩
      (fun τ => insertWindow p.t p.a p.b τ.T (.pad j)) := by
  let shift : Charge := ⟨1, 0, 1, True⟩
  let l : Val p := fun τ => mask (fun r s => p.a ≤ p.t r - p.t s) (τ.T (.pad j))
  let w : Family p := fun τ => window p.t p.a p.b τ.T
  have hpre (u : ℝ) : Packed (7 * n + 3) 0 (fun τ => fast p.t u τ.T * Series.expo τ.T) := by
    simpa only [add_zero] using! (factors hn u).1.mul (expo.mono (by omega))
  have hw : Packed (7 * n + 5) 0 w := by
    simpa only [add_zero] using! (hpre p.a).mul ((factors hn p.b).2.mono (by omega))
  have hm (u : ℝ) : Packed (7 * n + 8) shift (fun τ => mark p.t u τ.T (l τ)) := by
    have hl : Rep 1 shift l := Rep.masked_pad j
    have h := ((hpre u).mul ((const hl).mono (by omega))).mul
      ((factors hn u).2.mono (by omega))
    rw [add_zero, zero_add] at h
    exact h.cut Nat.zero_lt_one .fast u 1
  replace hw : Packed (7 * n + 8) 0 w := hw.mono (by omega)
  have h₁ := hw.mul (hm p.b)
  have h₂ := (hm p.a).mul hw
  rw [zero_add] at h₁
  rw [add_zero] at h₂
  exact h₁.sub h₂ Nat.zero_lt_one
end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Assemble ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
open Window Series
variable (p : Setup)
private def rounds : ℕ := p.B ^ 2
private theorem two_k_add_one_le : (2 * p.k + 1 : ℝ) ≤ Real.exp (9 * p.B) := by
  have h1 : (1 : ℝ) ≤ Real.exp p.B := Real.one_le_exp (Nat.cast_nonneg _)
  have h8 : 8 * (p.B : ℝ) + 1 ≤ Real.exp (8 * p.B) := by
    linarith [Real.add_one_le_exp (8 * (p.B : ℝ))]
  calc (2 * p.k + 1 : ℝ) = 8 * p.B * p.m + 1 := by unfold Params.k; push_cast; ring
    _ ≤ 8 * p.B * Real.exp p.B + 1 * Real.exp p.B := by
        nlinarith [p.m_upper, Nat.cast_nonneg (α := ℝ) p.B]
    _ = (8 * p.B + 1) * Real.exp p.B := by ring
    _ ≤ Real.exp (8 * p.B) * Real.exp p.B :=
        mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
    _ = Real.exp (9 * p.B) := by rw [← Real.exp_add]; ring_nf
private theorem covers : 2 * p.k < 2 ^ rounds p := by
  have hB : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 4 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hR : ((2 * p.k : ℕ) : ℝ) < ((2 ^ rounds p : ℕ) : ℝ) := by
    calc ((2 * p.k : ℕ) : ℝ) < (2 * p.k + 1 : ℝ) := by push_cast; linarith
      _ ≤ Real.exp (9 * p.B) := two_k_add_one_le p
      _ = Real.exp 1 ^ (9 * p.B) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; ring_nf
      _ ≤ (4 : ℝ) ^ (9 * p.B) := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 _
      _ = (2 : ℝ) ^ (18 * p.B) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (9 * p.B) = 18 * p.B by omega]
      _ ≤ (2 : ℝ) ^ (p.B ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((2 ^ rounds p : ℕ) : ℝ) := by unfold rounds; push_cast; rfl
  exact_mod_cast hR
private def total : Charge := ⟨2 * p.k, p.d - p.m, p.d, True⟩
private theorem base_bound : (p.base : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 8) := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  unfold Setup.base
  simp only [Nat.cast_max]
  apply max_le
  · apply max_le
    · have : (100 : ℝ) ≤ (p.B : ℝ) ^ 8 :=
        (by linarith : (100 : ℝ) ≤ p.B).trans (le_self_pow₀ (by linarith) (by decide))
      push_cast
      linarith [Real.add_one_le_exp ((p.B : ℝ) ^ 8)]
    · calc ((Fintype.card p.C ^ 2 : ℕ) : ℝ) = (Fintype.card p.C : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ Real.exp ((p.B : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p.cells 2
        _ = Real.exp (2 * (p.B : ℝ) ^ 4) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        _ ≤ Real.exp ((p.B : ℝ) ^ 8) := Real.exp_le_exp.mpr <| by
            have hB4 : (2 : ℝ) ≤ (p.B : ℝ) ^ 4 :=
              (by linarith : (2 : ℝ) ≤ p.B).trans (le_self_pow₀ (by linarith) (by decide))
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ p.B) 4]
  · calc (((2 * p.k + 1) ^ (2 * p.B + 4) : ℕ) : ℝ)
        = (2 * p.k + 1 : ℝ) ^ (2 * p.B + 4) := by push_cast; rfl
      _ ≤ Real.exp (9 * p.B) ^ (2 * p.B + 4) :=
          pow_le_pow_left₀ (by positivity) (two_k_add_one_le p) _
      _ = Real.exp ((2 * (p.B : ℝ) + 4) * (9 * p.B)) := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ Real.exp ((p.B : ℝ) ^ 8) := Real.exp_le_exp.mpr <| by
          have h2 : 18 * (p.B : ℝ) + 36 ≤ (p.B : ℝ) ^ 2 := by nlinarith
          have h3 : (2 * (p.B : ℝ) + 4) * (9 * p.B) ≤ (p.B : ℝ) ^ 3 := by
            calc (2 * (p.B : ℝ) + 4) * (9 * p.B) = (18 * p.B + 36) * p.B := by ring
              _ ≤ (p.B : ℝ) ^ 2 * p.B := mul_le_mul_of_nonneg_right h2 (by linarith)
              _ = (p.B : ℝ) ^ 3 := by ring
          exact h3.trans (pow_le_pow_right₀ (by linarith) (by decide))
private theorem capacity :
    ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 16) := by
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  calc ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ)
      = (p.base : ℝ) ^ (7 * rounds p + 13) := by push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 8) ^ (7 * rounds p + 13) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (base_bound p) _
    _ = Real.exp ((7 * (p.B : ℝ) ^ 2 + 13) * (p.B : ℝ) ^ 8) := by
        rw [← Real.exp_nat_mul]; unfold rounds; push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 16) := Real.exp_le_exp.mpr <| by
        have h1 : 7 * (p.B : ℝ) ^ 2 + 13 ≤ (p.B : ℝ) ^ 8 :=
          (by nlinarith : 7 * (p.B : ℝ) ^ 2 + 13 ≤ (p.B : ℝ) ^ 3).trans
            (pow_le_pow_right₀ (by linarith) (by decide))
        calc (7 * (p.B : ℝ) ^ 2 + 13) * (p.B : ℝ) ^ 8
            ≤ (p.B : ℝ) ^ 8 * (p.B : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (p.B : ℝ) ^ 16 := by ring
private theorem leaves_bound :
    ((p.base ^ (7 * rounds p + 13) * (total p).deg : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30) := by
  change ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ) ≤ _
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hk : ((2 * p.k : ℕ) : ℝ) ≤ Real.exp (9 * p.B) := by
    have := two_k_add_one_le p; push_cast; linarith
  calc ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ)
      = ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) * ((2 * p.k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 16) * Real.exp (9 * p.B) :=
        mul_le_mul (capacity p) hk (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((p.B : ℝ) ^ 16 + 9 * p.B) := (Real.exp_add ..).symm
    _ ≤ Real.exp ((p.B : ℝ) ^ 30) := Real.exp_le_exp.mpr <| by
        have h1 : 9 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 16 :=
          (by nlinarith : 9 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 2).trans
            (pow_le_pow_right₀ (by linarith) (by decide))
        calc (p.B : ℝ) ^ 16 + 9 * p.B ≤ 2 * (p.B : ℝ) ^ 16 := by linarith
          _ ≤ (p.B : ℝ) * (p.B : ℝ) ^ 16 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (p.B : ℝ) ^ 17 := by ring
          _ ≤ (p.B : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith) (by decide)
private theorem mass_bound :
    (((p.base ^ (7 * rounds p + 13)) ^ (total p).deg : ℕ) : ℝ) ≤
      Real.exp (p.m * (p.B : ℝ) ^ 30) := by
  change ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ) ≤ _
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  calc ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ)
      = ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ^ (2 * p.k) := by push_cast; rfl
    _ ≤ Real.exp ((p.B : ℝ) ^ 16) ^ (2 * p.k) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (capacity p) _
    _ = Real.exp (((2 * p.k : ℕ) : ℝ) * (p.B : ℝ) ^ 16) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp (p.m * (p.B : ℝ) ^ 30) := Real.exp_le_exp.mpr <| by
        have h1 : 8 * (p.B : ℝ) ^ 17 ≤ (p.B : ℝ) ^ 30 := by
          calc 8 * (p.B : ℝ) ^ 17 ≤ p.B * (p.B : ℝ) ^ 17 :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (p.B : ℝ) ^ 18 := by ring
            _ ≤ (p.B : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith) (by decide)
        calc ((2 * p.k : ℕ) : ℝ) * (p.B : ℝ) ^ 16
            = (p.m : ℝ) * (8 * (p.B : ℝ) ^ 17) := by unfold Params.k; push_cast; ring
          _ ≤ (p.m : ℝ) * (p.B : ℝ) ^ 30 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
private theorem tail (extra : Bool) :
    Rep (p := p) 1 ⟨1, 0, 0, False⟩ (fun τ => if extra then τ.T .bit else 1) := by
  cases extra
  · exact Rep.one.weaken (by simp) (by simp) rfl id
  · exact Rep.letter .bit
private theorem rep_term (e : Term p.B) (h : Term.Bounds p.m p.k e) :
    Rep (7 * rounds p + 11) (total p) (fun τ => e.eval p.t p.a p.b τ.T) := by
  obtain ⟨deg, scaled, cost⟩ := h
  let bits := Multiset.replicate e.high (Letter.bit (B := p.B))
  have hbits : charge bits = ⟨e.high, 0, 0, False⟩ := by
    apply Charge.ext <;> simp [bits, charge]
  have ins := Packed.insert (covers p) e.pad e.slots (by omega)
  have high := (Packed.factors (covers p) p.b).1 bits (by simp [bits]; omega)
  rw [hbits, zero_add] at high
  have core := ins.mul (high.mono (by omega))
  refine (core.mul ((tail p e.extra).mono (by omega))).weaken ?_ ?_ ?_ ?_
  · simp [total]; omega
  · simpa [charge, total, Params.d] using cost
  · simpa [charge, total, Params.d, add_comm] using scaled
  · simp
private theorem solve
    (ht : HasTemplate.{0, 0} p.t p.B p.a p.b p.m p.k) :
    ∃ f, IsCorrection p.toParams p.t f := by
  obtain ⟨s, c, hcard, hb, hc, hcand⟩ := ht
  have hd : 0 < (total p).deg := by
    change 0 < 2 * p.k
    have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hm : 0 < p.m := (pow_pos hB 500).trans_le p.m_lower
    unfold Params.k; positivity
  have hr : Rep (p := p) (7 * rounds p + 13) (total p)
      (∑ e ∈ s, c e • (fun τ => e.eval p.t p.a p.b τ.T)) := by
    apply Rep.sum hd (hcard.trans (le_max_right ..))
    intro e he
    apply (rep_term p e (hb _ he)).zsmul
    apply (hc e).trans
    change 2 ^ (12 * p.k) ≤ p.base ^ (2 * p.k)
    rw [show 12 * p.k = 6 * (2 * p.k) from by omega, pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by decide) p.base_ge) _
  obtain ⟨f, hf⟩ := hr
  refine ⟨f, {
    deg := hf.deg
    cost := hf.cost
    homogeneous := hf.homogeneous
    leaves := (Nat.cast_le.mpr hf.leaves).trans (leaves_bound p)
    mass := (Nat.cast_le.mpr hf.mass).trans (mass_bound p)
    forces := hf.forces trivial
    criterion := ?_
  }⟩
  intro R _ T
  have he := hf.eq { R, T }
  simp only [Finset.sum_apply, Pi.smul_apply] at he
  rw [he]
  exact hcand T
theorem of_template
    (template : ∀ {C : Type} [Fintype C] [DecidableEq C] {t : C → ℝ} {a b : ℝ}
      {B m k : ℕ},
      0 < m → 0 < B → k = 4 * m * B → 0 < a → a ≤ b →
      (∀ i j, t i - t j < 2 * (m : ℝ) * B * b) →
      HasTemplate.{0, 0} t B a b m k) :
    FormulaThm := by
  intro p C _ _ t cells span
  apply solve { p with C, t, cells, span }
  change HasTemplate t p.B p.a p.b p.m p.k
  have hq : 0 < p.q := lt_of_lt_of_le (by decide) p.q_lower
  have hB : 0 < p.B := hq.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB 500).trans_le p.m_lower
  apply template
  · exact hm
  · exact hB
  · rfl
  · unfold Params.a Params.k; positivity
  · have ha : 0 < p.a := by unfold Params.a Params.k; positivity
    have hb : p.b = 100 * p.a := by unfold Params.a Params.b; ring
    linarith
  · intro i j
    refine (span _ _).trans_lt ?_
    unfold Params.b Params.k
    push_cast
    have hEq : 2 * (p.m : ℝ) * p.B * (10 / (p.q * (4 * p.m * p.B))) = 5 / p.q := by
      field_simp; ring
    rw [hEq]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Slope ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {α R : Type*} [Ring R]
namespace Series
variable {ι : Type*} [AddCommMonoid ι]
def Graded (G : ι → AddSubgroup R) (w : Multiset α →+ ι) (d : ι) (f : Series α R) : Prop :=
  ∀ s, coeff s f ∈ G (w s + d)
variable {G : ι → AddSubgroup R} {w : Multiset α →+ ι} {d e : ι} {f g : Series α R}
theorem Graded.sub (hf : Graded G w d f) (hg : Graded G w d g) :
    Graded G w d (f - g) := by
  intro s
  rw [map_sub]
  exact sub_mem (hf s) (hg s)
theorem graded_const {r : R} (h : r ∈ G d) : Graded G w d (const r) := by
  intro s
  rw [coeff_const]
  split
  · subst s; rwa [map_zero, zero_add]
  · exact zero_mem _
variable [SetLike.GradedMonoid G]
theorem graded_one : Graded G w 0 1 :=
  graded_const (SetLike.one_mem_graded G)
theorem Graded.mul (hf : Graded G w d f) (hg : Graded G w e g) :
    Graded G w (d + e) (f * g) := by
  intro s
  rw [coeff_mul]
  apply multiset_sum_mem
  intro _ hx
  obtain ⟨p, h, rfl⟩ := Multiset.mem_map.mp hx
  rw [← Multiset.mem_antidiagonal.mp h, map_add, add_add_add_comm]
  exact SetLike.mul_mem_graded (hf _) (hg _)
theorem Graded.mul_left (hf : Graded G w 0 f) (hg : Graded G w d g) :
    Graded G w d (f * g) := by simpa only [zero_add] using hf.mul hg
theorem Graded.mul_right (hf : Graded G w d f) (hg : Graded G w 0 g) :
    Graded G w d (f * g) := by simpa only [add_zero] using hf.mul hg
theorem Graded.inverse (hf : Graded G w 0 f) (h₁ : coeff 0 f = 1) (h : f * g = 1) :
    Graded G w 0 g := by
  have aux (n : ℕ) : ∃ p, Graded G w 0 p ∧ Vanishes n (g - p) := by
    induction n with
    | zero => exact ⟨_, graded_one, vanishes_zero _⟩
    | succ n ih =>
      obtain ⟨p, hp, hv⟩ := ih
      refine ⟨1 - (f - 1) * p, graded_one.sub ((hf.sub graded_one).mul_left hp), ?_⟩
      have e : g - (1 - (f - 1) * p) = (1 - f) * (g - p) := by
        rw [mul_sub, sub_mul _ _ g, one_mul, h, ← neg_sub f 1, neg_mul,
          sub_neg_eq_add, sub_add]
      rw [e, Nat.add_comm]
      exact (vanishes_one.mpr (by simp [h₁])).mul hv
  intro s
  obtain ⟨p, hp, hv⟩ := aux (s.card + 1)
  have he := hv s (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hp s
theorem graded_expo {T : α → R} (h : ∀ x, T x ∈ G (w {x})) :
    Graded G w 0 (expo T) := by
  have aux (l : List α) : (l.map T).prod ∈ G (w (l : Multiset α)) := by
    induction l with
    | nil => simpa using SetLike.one_mem_graded G
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      exact SetLike.mul_mem_graded (h x) ih
  intro s
  rw [add_zero, coeff_expo]
  simpa using aux s.toList
end Series
variable {C : Type*}
def Side.possible (side : Side) (u : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  side.allows u n d ∨ (n = 0 ∧ d = 0)
theorem Side.possible.add {side : Side} {u d d' : ℝ} {n n' : ℕ}
    (h : side.possible u n d) (h' : side.possible u n' d') :
    side.possible u (n + n') (d + d') := by
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · left
      cases side with
      | fast => simpa only [allows, Nat.cast_add, add_mul] using add_le_add h h'
      | slow => simpa only [allows, Nat.cast_add, add_mul] using add_lt_add h h'
    · rw [add_zero, add_zero]
      exact .inl h
  · simpa using h'
def slope (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : AddSubgroup (Matrix C C R) where
  carrier := {M | ∀ i j, M i j ≠ 0 → side.possible u n (t i - t j)}
  zero_mem' _ _ h := (h rfl).elim
  neg_mem' h i j hne := h i j (by simpa using hne)
  add_mem' := by
    intro M N h h' i j hne
    by_cases hM : M i j = 0
    · exact h' i j (by simpa [hM] using hne)
    · exact h i j hM
theorem allows_of_mem_slope {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ} {M : (Matrix C C R)}
    (h : M ∈ slope side t u n) (hn : n ≠ 0) {i j} (hij : M i j ≠ 0) :
    side.allows u n (t i - t j) :=
  (h i j hij).resolve_right (fun h' => hn h'.1)
variable [Fintype C] [DecidableEq C]
instance (side : Side) (t : C → ℝ) (u : ℝ) :
    SetLike.GradedMonoid (slope (R := R) side t u) where
  one_mem := by
    intro i j h
    have : i = j := by
      by_contra hij
      exact h (by rw [Matrix.one_apply, if_neg hij])
    exact .inr ⟨rfl, by rw [this, sub_self]⟩
  mul_mem := by
    intro n n' M N h h' i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [← sub_add_sub_cancel (t i) (t k) (t j)]
    exact (h i k (left_ne_zero_of_mul hk)).add (h' k j (right_ne_zero_of_mul hk))
abbrev OnSide (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) : Prop :=
  Series.Graded (slope side t u) Multiset.cardHom n f
theorem onSide_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : (Series α (Matrix C C R))) :
    OnSide side t u n (cut side t u n f) := by
  intro s i j h
  rw [coeff_cut, mask_apply] at h
  split at h
  · exact .inl ‹_›
  · exact (h rfl).elim
theorem OnSide.derivative {side : Side} {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide side t u 0 f) (x : α) : OnSide side t u 1 (D x f) := by
  intro s
  rw [coeff_D]
  simpa using hf (x ::ₘ s)
theorem OnSide.cut_eq {side : Side} {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide side t u 1 f) : cut side t u 1 f = f := by
  apply Series.ext; intro s; ext i j
  rw [coeff_cut, mask_apply]
  by_cases h : coeff s f i j = 0
  · simp [h]
  · exact if_pos (allows_of_mem_slope (hf s) (Nat.succ_ne_zero _) h)
theorem OnSide.cut_fast {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide .slow t u 1 f) : cut .fast t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f
theorem OnSide.cut_slow {t : C → ℝ} {u : ℝ} {f : (Series α (Matrix C C R))}
    (hf : OnSide .fast t u 1 f) : cut .slow t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f
variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)
def fastFactor : (Series α (Matrix C C R)) := expo T * slow t u T
def slowFactor : (Series α (Matrix C C R)) := fast t u T * expo T
theorem fast_mul_fastFactor : fast t u T * fastFactor t u T = 1 := by
  rw [fastFactor, ← mul_assoc, sandwich]
theorem fastFactor_mul_fast : fastFactor t u T * fast t u T = 1 :=
  leftRightInverse (fast_mul_fastFactor ..) (coeff_fast_empty ..)
theorem slowFactor_mul_slow : slowFactor t u T * slow t u T = 1 :=
  sandwich ..
theorem slow_mul_slowFactor : slow t u T * slowFactor t u T = 1 :=
  leftRightInverse (slowFactor_mul_slow ..) (by simp [slowFactor])
theorem factorization : expo T = fastFactor t u T * slowFactor t u T := by
  rw [slowFactor, ← mul_assoc, fastFactor_mul_fast, one_mul]
private theorem onSide_iterate (n : ℕ) :
    OnSide .fast t u 0 (iterate t u T n).1 ∧ OnSide .slow t u 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    exact ⟨(graded_one.sub (onSide_cut _ t u 0 _)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (onSide_cut _ t u 0 _))⟩
theorem onSide_fast : OnSide .fast t u 0 (fast t u T) :=
  fun s => (onSide_iterate t u T s.card).1 s
theorem onSide_slow : OnSide .slow t u 0 (slow t u T) :=
  fun s => (onSide_iterate t u T s.card).2 s
theorem onSide_fastFactor : OnSide .fast t u 0 (fastFactor t u T) :=
  (onSide_fast t u T).inverse (coeff_fast_empty ..) (fast_mul_fastFactor ..)
theorem onSide_slowFactor : OnSide .slow t u 0 (slowFactor t u T) :=
  (onSide_slow t u T).inverse (coeff_slow_empty ..) (slow_mul_slowFactor ..)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Cancellation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)
theorem window_eq_fast :
    window t a b T = fast t a T * fastFactor t b T := mul_assoc ..
theorem window_eq_slow :
    window t a b T = slowFactor t a T * slow t b T := rfl
theorem fastFactor_mul_window :
    fastFactor t a T * window t a b T = fastFactor t b T := by
  rw [window_eq_fast, ← mul_assoc, fastFactor_mul_fast, one_mul]
theorem window_mul_fast :
    window t a b T * fast t b T = fast t a T := by
  rw [window_eq_fast, mul_assoc, fastFactor_mul_fast, mul_one]
theorem window_mul_slowFactor :
    window t a b T * slowFactor t b T = slowFactor t a T := by
  rw [window_eq_slow, mul_assoc, slow_mul_slowFactor, mul_one]
theorem slow_mul_window :
    slow t a T * window t a b T = slow t b T := by
  rw [window_eq_slow, ← mul_assoc, slow_mul_slowFactor, one_mul]
def X : (Matrix C C R) →+ (Series α (Matrix C C R)) where
  toFun L := cut .fast t u 1 (slowFactor t u T * const L * slow t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]
def Y : (Matrix C C R) →+ (Series α (Matrix C C R)) where
  toFun L := cut .slow t u 1 (fast t u T * const L * fastFactor t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]
theorem X_apply (L : (Matrix C C R)) :
    X t u T L = cut .fast t u 1 (slowFactor t u T * const L * slow t u T) := rfl
theorem Y_apply (L : (Matrix C C R)) :
    Y t u T L = cut .slow t u 1 (fast t u T * const L * fastFactor t u T) := rfl
variable {u a b}
theorem X_mask (h : a ≤ u) (L : (Matrix C C R)) :
    X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L := by
  rw [← sub_eq_zero, ← map_sub, X_apply]
  refine OnSide.cut_fast (((onSide_slowFactor t u T).mul_left (graded_const ?_)).mul_right
    (onSide_slow t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using (lt_of_not_ge hn).trans_le h
theorem Y_mask (h : u ≤ b) (L : (Matrix C C R)) :
    Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L := by
  rw [← sub_eq_zero, ← map_sub, Y_apply]
  refine OnSide.cut_slow (((onSide_fast t u T).mul_left (graded_const ?_)).mul_right
    (onSide_fastFactor t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using h.trans (le_of_not_gt hn)
variable (u a b) {T}
variable (hc : ∀ x y, Commute (T x) (T y)) (x : α)
include hc
theorem insertion :
    X t u T (T x) = fast t u T * D x (fastFactor t u T) ∧
    Y t u T (T x) = D x (slowFactor t u T) * slow t u T := by
  have hf : OnSide .fast t u 1 (fast t u T * D x (fastFactor t u T)) :=
    (onSide_fast t u T).mul_left ((onSide_fastFactor t u T).derivative x)
  have hs : OnSide .slow t u 1 (D x (slowFactor t u T) * slow t u T) :=
    ((onSide_slowFactor t u T).derivative x).mul_right (onSide_slow t u T)
  have h : fast t u T * D x (expo T) * slow t u T =
      fast t u T * D x (fastFactor t u T) + D x (slowFactor t u T) * slow t u T := by
    rw [factorization t u, D_mul, mul_add, add_mul, ← mul_assoc _ (fastFactor t u T),
      fast_mul_fastFactor, one_mul, mul_assoc, mul_assoc, slowFactor_mul_slow, mul_one]
  constructor
  · rw [X_apply, slowFactor, mul_assoc (fast t u T), ← D_expo hc, h, map_add, hf.cut_eq,
      hs.cut_fast, add_zero]
  · rw [Y_apply, fastFactor, ← mul_assoc, mul_assoc (fast t u T), ← D_expo' hc, h, map_add,
      hf.cut_slow, hs.cut_eq, zero_add]
theorem D_window_fast :
    D x (window t a b T) =
      window t a b T * X t b T (T x) - X t a T (T x) * window t a b T := by
  rw [(insertion t b hc x).1, (insertion t a hc x).1, ← mul_assoc, window_mul_fast,
    ← fastFactor_mul_window t a b T, D_mul, mul_add, ← mul_assoc, ← mul_assoc,
    fast_mul_fastFactor, one_mul, add_sub_cancel_left]
theorem D_window_slow :
    D x (window t a b T) =
      Y t a T (T x) * window t a b T - window t a b T * Y t b T (T x) := by
  rw [(insertion t a hc x).2, (insertion t b hc x).2, mul_assoc, slow_mul_window,
    ← window_mul_slowFactor t a b T, D_mul, add_mul, mul_assoc, mul_assoc,
    slowFactor_mul_slow, mul_one, add_sub_cancel_right]
theorem window_multilinear (s : Multiset α) :
    ∃ h : (Matrix C C R) →+ (Matrix C C R), ∀ x, coeff (x ::ₘ s) (window t a b T) = h (T x) := by
  let h : (Matrix C C R) →+ (Series α (Matrix C C R)) :=
    { toFun := fun L => window t a b T * X t b T L - X t a T L * window t a b T
      map_zero' := by simp
      map_add' := by intro; simp [mul_add, add_mul, add_sub_add_comm] }
  exact ⟨(coeff s).comp h, fun x => congrArg (coeff s) (D_window_fast t a b hc x)⟩
variable {a b}
theorem insertWindow_eq (hab : a ≤ b) :
    insertWindow t a b T x = D x (window t a b T) := by
  rw [D_window_fast t a b hc, ← X_mask t T hab, ← X_mask t T (le_refl a)]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Credit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
open Series
variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]
variable (t : C → ℝ) (u a b : ℝ)
section
variable {T : α → Matrix C C R}
section
variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)
theorem pull_cut (side : Side) (n : ℕ) (f : (Series α (Matrix C C R))) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  apply Series.ext; intro _; simp [coeff_cut, coeff_pull]
include hc
theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]
theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  apply Series.ext; intro s
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]
theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  apply Series.ext; intro s
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]
theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]
end
def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup (Matrix C C R) := p.grade d.1 d.2
instance (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem
abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : (Series α (Matrix C C R))) : Prop :=
  Series.Graded (pathGrade p) (Multiset.cardHom.prod c) d f
variable {p : Pot C R} {c : Multiset α →+ ℕ}
theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x
theorem scored_cut {f : (Series α (Matrix C C R))} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)
variable (he : Scored p c 0 (expo T))
include he
private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩
theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s
theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s
theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)
theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he
theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)
variable {a b} (hc : ∀ x y, Commute (T x) (T y)) (hab : a ≤ b) {m : ℕ}
include hc hab
theorem scored_slot {x : α}
    (h : mask (fun i j => a ≤ t i - t j) (T x) ∈ p.grade 1 m ∨
         mask (fun i j => t i - t j < b) (T x) ∈ p.grade 1 m) :
    Scored p c (1, m) (D x (window t a b T)) := by
  have hw := scored_window t a b he
  rcases h with h | h
  · rw [D_window_fast t a b hc]
    have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T (T x)) := by
      rw [← X_mask t T hu, X_apply]
      exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
        (scored_slow t u he))
    exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)
  · rw [D_window_slow t a b hc]
    have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T (T x)) := by
      rw [← Y_mask t T hu, Y_apply]
      exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
        (scored_fastFactor t u he))
    exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))
private theorem full_credit_aux {low lo mid hi : α}
    (split : T lo + T mid + T hi = T low)
    (hlo : mask (fun i j => a ≤ t i - t j) (T lo) ∈ p.grade 1 m)
    (hmid : c {mid} = 1)
    (hhi : mask (fun i j => t i - t j < b) (T hi) ∈ p.grade 1 m)
    (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at hs
    rw [Multiset.replicate_zero, zero_add, zero_add]
    exact p.mono le_rfl hs (scored_window t a b he s)
  | succ n ih =>
    obtain ⟨_, h⟩ := window_multilinear t a b hc (Multiset.replicate n low + s)
    rw [Multiset.replicate_succ, Multiset.cons_add, h, ← split, map_add, map_add, ← h, ← h, ← h]
    have side {x : α} (hx : Scored p c (1, m) (D x (window t a b T))) :
        coeff (x ::ₘ (Multiset.replicate n low + s)) (window t a b T) ∈
        p.grade (n + 1 + s.card) m :=
      p.mono (show (Multiset.replicate n low + s).card + 1 ≤ _ by
        rw [Multiset.card_add, Multiset.card_replicate, Nat.add_right_comm])
        (Nat.le_add_left _ _) (hx _)
    refine add_mem (add_mem (side (scored_slot t he hc hab (.inl hlo))) ?_)
      (side (scored_slot t he hc hab (.inr hhi)))
    rw [← Multiset.add_cons, Nat.add_right_comm, Nat.add_assoc, ← Multiset.card_cons mid]
    apply ih
    rwa [← Multiset.singleton_add, map_add, hmid, ← Nat.add_assoc]
end
private structure Color (p : Pot C R) (pool : Set (Matrix C C R)) where
  val : (Matrix C C R)
  score : ℕ
  mem : val ∈ p.grade 1 score
  pool_mem : val ∈ pool
variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}
variable (test : WindowTest t a b m T p)
theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  let σ (x : Letter B) : Color p test.pool := ⟨T x, 0, test.letter_mem x, test.letter_pool x⟩
  have hc (x y : Color p test.pool) : Commute x.val y.val := test.commute x.pool_mem y.pool_mem
  let c : Multiset (Color p test.pool) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Color.score)
  have hscore x : c {x} = x.score := by simp [c]
  have he : Scored p c 0 (expo Color.val) :=
    scored_expo (fun x => by rw [hscore]; exact x.mem)
  change coeff s (window t a b (Color.val ∘ σ)) ∈ _
  obtain ⟨r, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hs)
  rw [← pull_window t a b hc, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact full_credit_aux t he hc hab
    (lo := ⟨_, _, test.lo_mem, test.lo_pool⟩)
    (mid := ⟨_, _, test.mid_mem, test.mid_pool⟩)
    (hi := ⟨_, _, test.hi_mem, test.hi_pool⟩)
    test.split test.lo_mask_mem (hscore _) test.hi_mask_mem m _ (Nat.le_add_right ..)
include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Span ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
universe u v
open Series
structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  terms : Finset (Term B)
  mem_terms (e) : e ∈ terms ↔ Term.Bounds m k e
namespace Series
variable {α R : Type*} [Ring R]
theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]
end Series
namespace Problem
variable {C : Type u} (q : Problem C)
def d : ℕ := 2 * q.m * q.B
theorem k_eq : q.k = 2 * q.d := q.hk'
variable [Fintype C] [DecidableEq C]
structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p
noncomputable instance _inst_test_ring {C : Type u} {q : Problem C} [Fintype C] [DecidableEq C] (t : Test q) : Ring t.R := t.ring
abbrev Family := (x : q.Test) → Matrix C C x.R
def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))
def Good (n : ℕ) (f : q.Family) : Prop :=
  ∃ c : Term q.B → ℤ, (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ q.terms, c e • e.eval q.t q.a q.b x.T ∈ q.err x
variable {q}
variable {f g : q.Family} {n : ℕ}
theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute (x.data.letter_pool _) (x.data.letter_pool _)
theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f :=
  ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩
theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f := by
  classical
  refine ⟨(fun t => if t = e then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]
theorem Good.mono (hf : q.Good n f) {n' : ℕ} (h : n ≤ n') : q.Good n' f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨c, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩
theorem Good.congr (hf : q.Good n f) (h : ∀ x, f x = g x) : q.Good n g := by
  rwa [← funext h]
theorem Good.neg (hf : q.Good n f) : q.Good n (-f) := by
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨(fun e => -c e), by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)
theorem Good.add (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f + g) := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨d, hd, hdg⟩ := hg
  refine ⟨(fun e => c e + d e), fun e => ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)
theorem Good.sub (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
section
variable {B : ℕ}
private def slots (r : ℕ) (l p : Multiset (Fin B)) : Multiset (Letter B) :=
  Multiset.replicate r Letter.bit + (l.map Letter.low + p.map Letter.pad)
variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)
private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]
private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']
private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']
private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)
private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]
private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]
private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]
end
variable (q)
private def batch : Multiset (Fin q.B) := (2 * q.m) • Finset.univ.val
omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, d, Multiset.card_nsmul]
omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]
def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1
private def block (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) : q.Family :=
  fun x =>
    coeff s (window q.t q.a q.b x.T) *
    coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) *
    q.tailBit extra x
private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]
private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l p : Multiset (Fin q.B)) (h : l + p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) := by
  have hcard : l.card + p.card = q.d := by rw [← Multiset.card_add, h, card_batch]
  by_cases hp : q.m ≤ p.card
  ·
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (q.hm.trans_le hp)
    obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hi
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  ·
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := p.count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))
private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo l p : Multiset (Fin q.B)) (h : todo + (l + p) = q.batch) :
    q.Good todo.card (q.block (slots (r + todo.card) l p) j extra) := by
  induction todo using Multiset.induction_on generalizing l p with
  | empty =>
    rw [zero_add] at h
    rw [Multiset.card_zero, Nat.add_zero]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [Multiset.card_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [Multiset.cons_add] at h
    apply Good.sub <;> apply ih <;> simpa using h
private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) := by
  by_cases hi : q.d ≤ i
  ·
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [slots, card_batch] using assign q r j extra hdeg q.batch 0 0 (by simp)
  ·
    rw [q.k_eq] at h
    have hj : q.d < j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost
end Problem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Template ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
universe u v
open Series
variable {C : Type u} [Fintype C] [DecidableEq C]
namespace Problem
noncomputable section
variable (q : Problem C)
private def bit : q.Family :=
  fun x => x.T .bit
private theorem bit_idem : q.bit * q.bit = q.bit :=
  funext fun x => x.data.idem
private def H (i j : ℕ) : q.Family :=
  fun x => coeff (Multiset.replicate i .bit)
    ((D .bit)^[j] (fast q.t q.a x.T) * expo x.T)
private def f (i j : ℕ) : q.Family := q.H i j * q.bit
private theorem H_step (i j : ℕ) :
    q.H (i + 1) j = q.H i (j + 1) + q.f i j := by
  funext x
  rw [H, Multiset.replicate_succ, ← coeff_D, D_mul, D_expo x.comm, ← mul_assoc, map_add,
      coeff_mul_const, Pi.add_apply, H, Function.iterate_succ_apply']
  rfl
private theorem f_step (i j : ℕ) :
    q.f (i + 1) j = q.f i (j + 1) + q.f i j := by
  rw [f, H_step, add_mul, f, mul_assoc, bit_idem]
  rfl
private theorem H_diagonal (i j : ℕ) :
    q.H i j * (1 - q.bit) = q.H 0 (i + j) * (1 - q.bit) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [H_step, add_mul, ih, Nat.add_right_comm, Nat.add_assoc, f, mul_assoc,
        mul_sub q.bit 1, mul_one, bit_idem, sub_self, mul_zero, add_zero]
private theorem f_axis (i : ℕ) : q.f i 0 = q.H i 0 - (q.H 0 i - q.f 0 i) := by
  have e := q.H_diagonal i 0
  rw [Nat.add_zero, mul_sub, mul_one, mul_sub, mul_one] at e
  rw [f, f, ← e, sub_sub_cancel]
private theorem H_zero (j : ℕ) (x : q.Test) :
    q.H 0 j x = coeff (Multiset.replicate j .bit) (fast q.t q.a x.T) := by
  simp [H, coeff_empty_iterate_D]
private theorem good_f_zero (j : ℕ) (hj : q.k ≤ j) (h : j < 2 * q.k) :
    q.Good (3 * q.k) (q.f 0 j) := by
  apply (q.good_fast true j hj h).congr
  intro x
  rw [f, Pi.mul_apply, H_zero]
  rfl
private theorem good_slow (i n : ℕ) (hi : q.k ≤ i) (h : i < 2 * q.k) :
    q.Good n (q.H i 0) := by
  apply good_of_err
  intro x
  apply AddSubgroup.mem_sup_right
  constructor
  · apply x.p.mono h.le le_rfl
    have hs := scored_slowFactor q.t q.a (test_scored x.data) (Multiset.replicate i .bit)
    change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ x.p.grade i 0
    simpa [pathGrade] using hs
  · have hs : q.H i 0 x ∈ slope .slow q.t q.a i := by
      change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ _
      simpa using onSide_slowFactor q.t q.a x.T (Multiset.replicate i .bit)
    intro u v huv
    left
    have hlt : q.t u - q.t v < (i : ℝ) * q.a :=
      allows_of_mem_slope hs (q.hk.trans_le hi).ne' huv
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) q.ha.le)
private theorem good_f_right (i j : ℕ) (hj : q.k ≤ j) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + i) (q.f i j) := by
  induction i generalizing j with
  | zero => exact good_f_zero q j hj (by omega)
  | succ i ih =>
    rw [f_step]
    exact (ih (j + 1) (by omega) (by omega)).add (ih j hj (by omega))
private theorem good_f_left (i j : ℕ) (hi : q.k ≤ i) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + 2 + j) (q.f i j) := by
  induction j generalizing i with
  | zero =>
    rw [f_axis, Nat.add_zero]
    rw [Nat.add_zero] at h
    exact (good_slow q i (3 * q.k + 1) hi h).sub
      (((q.good_fast false i hi h).congr (g := q.H 0 i) (by
        intro x; simp [H_zero, tailBit])).sub (good_f_zero q i hi h))
  | succ j ih =>
    rw [eq_sub_of_add_eq (f_step q i j).symm]
    exact (ih (i + 1) (by omega) (by omega)).sub (ih i hi (by omega))
private theorem good_f (i j n : ℕ) (h : i + j + n + 1 = 2 * q.k) :
    q.Good (6 * q.k + n) (q.f i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases hi : q.k ≤ i
    · exact (good_f_left q i j hi (by omega)).mono (by omega)
    · exact (good_f_right q i j (by omega) (by omega)).mono (by omega)
  | succ n ih =>
    rw [eq_sub_of_add_eq' (f_step q i j).symm]
    exact (ih (i + 1) j (by omega)).sub (ih i (j + 1) (by omega))
private theorem good_bit : q.Good (12 * q.k) q.bit := by
  have := q.hk
  apply ((good_f q 0 0 (2 * q.k - 1) (by omega)).mono (n' := 12 * q.k) (by omega)).congr
  intro x
  simp [f, H_zero]
private theorem to_template (hcard : q.terms.card ≤ (2 * q.k + 1) ^ (2 * q.B + 4)) :
    HasTemplate.{u, v} q.t q.B q.a q.b q.m q.k := by
  obtain ⟨c, hc, herr⟩ := good_bit.{u, v} q
  refine ⟨q.terms, c, hcard, fun e => (q.mem_terms e).mp, hc, ?_⟩
  intro R _ T p test
  let x : q.Test := ⟨R, T, p, test⟩
  obtain ⟨z, hz, y, hy, heq⟩ := AddSubgroup.mem_sup.mp (herr x)
  refine ⟨z, hz, y, hy.1, heq.symm, ?_⟩
  intro i j hij
  have := q.hk
  have h := allows_of_mem_slope hy.2 (by omega) hij
  simpa [Side.allows] using h
end
end Problem
theorem hasTemplate {t : C → ℝ} {a b : ℝ} {B m k : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hk : k = 4 * m * B) (ha : 0 < a) (hab : a ≤ b)
    (hspan : ∀ i j, t i - t j < (2 * (m : ℝ) * B) * b) :
    HasTemplate t B a b m k := by
  have hBk : B ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm)
  have hkpos := hB.trans_le hBk
  obtain ⟨terms, hmem, hcard⟩ := exists_term_finset m k hkpos (show B ≤ 2 * k by omega)
  let q : Problem C :=
    { t, a, b, ha, hab, B, m, k, hm, terms
      hk := hkpos
      hk' := by rw [hk, ← mul_assoc, ← mul_assoc]; rfl
      span := by simpa using hspan
      mem_terms := hmem }
  exact q.to_template hcard
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
variable (K : Type*) [Field K] [NumberField K]
private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv
def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1
lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity
variable {K}
private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _
private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le
variable {h : ℝ}
private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx
lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i
variable {x : 𝓞 K}
lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i
lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Expansion ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
private def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h
private def signedDigit {n : ℕ} (x : ℤ) (i : Bool × Fin n) : Fin 2 :=
  digit n (if i.1 then x.toNat else (-x).toNat) i.2
private def coeff {n : ℕ} (i : Bool × Fin n) : ℤ :=
  if i.1 then 2 ^ i.2.val else -(2 ^ i.2.val)
private theorem coeff_abs {n : ℕ} (i : Bool × Fin n) : |coeff i| ≤ 2 ^ n := by
  have h : |coeff i| = 2 ^ i.2.val := by
    unfold coeff
    split <;> simp
  rw [h]
  exact pow_le_pow_right₀ (by norm_num) i.2.isLt.le
private theorem sum_signedDigit {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Bool × Fin n, ((signedDigit x i).val : ℤ) * coeff i = x := by
  rw [abs_lt] at hx
  have hp : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  have hn : (-x).toNat < 2 ^ n := by
    have : ((-x).toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signedDigit, coeff, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sum_digit hp, sum_digit hn]
  omega
open Module
private theorem sum_signedDigit_basis {I R : Type*} [Fintype I] [CommRing R]
    (b : Basis I ℤ R) (n : ℕ) (x : R) (hx : ∀ i, |b.repr x i| < 2 ^ n) :
    (∑ i : I × Bool × Fin n, coeff i.2 * b i.1 *
      (signedDigit (b.repr x i.1) i.2).val) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← sum_signedDigit _ (hx i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring
open NumberField Filter Real
section
structure Expansion (K : Type) [Field K] [NumberField K] (B : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  bit : Idx → 𝓞 K → 𝓞 K
  c : Idx → 𝓞 K
  bits (i x) : bit i x = 0 ∨ bit i x = 1
  card_le : Fintype.card Idx ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, c i * bit i x = x
  width (i) : WidthLE (c i) ((B : ℝ) ^ 2)
noncomputable instance _inst_exp_fin {K : Type} [Field K] [NumberField K] {B : ℕ} (e : Expansion K B) : Fintype e.Idx := e.fintype
theorem expansion (K : Type) [Field K] [NumberField K] :
    ∀ᶠ B in atTop, Nonempty (Expansion K B) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis I ℤ (𝓞 K) := RingOfIntegers.basis K
  let C := widthCoordCost K
  have h : ∀ᶠ B : ℕ in atTop, exp (B + C) < 2 ^ (4 * B) ∧
      Fintype.card I * (2 * (4 * B)) ≤ B ^ 3 ∧
      2 ^ (4 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    have hexp1 : exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      have hmul : exp (1 / 2) * exp (-(1 / 2)) = 1 := by rw [← exp_add]; norm_num
      have h2 : exp (1 / 2) ≤ 2 := by nlinarith [exp_pos (1 / 2 : ℝ)]
      calc exp 1 = exp (1 / 2) * exp (1 / 2) := by rw [← exp_add]; norm_num
        _ ≤ 4 := by nlinarith [exp_pos (1 / 2 : ℝ)]
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    let N := max (max (⌈exp C⌉₊ + 1) (8 * Fintype.card I + 1)) (max 5 ⌈C⌉₊)
    refine (eventually_ge_atTop N).mono fun B hB => ?_
    have hN1 : ⌈exp C⌉₊ + 1 ≤ B := le_trans (le_trans (le_max_left ..) (le_max_left ..)) hB
    have hN2 : 8 * Fintype.card I + 1 ≤ B := le_trans (le_trans (le_max_right ..) (le_max_left ..)) hB
    have hN3 : 5 ≤ B := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hB
    have hN4 : ⌈C⌉₊ ≤ B := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hB
    refine ⟨?_, ?_, ?_⟩
    · have heB : exp (B : ℝ) ≤ 4 ^ B := by
        calc exp (B : ℝ) = exp 1 ^ B := by rw [← exp_nat_mul, mul_one]
          _ ≤ 4 ^ B := pow_le_pow_left₀ (exp_pos _).le hexp1 B
      have hC : exp C < (4 : ℝ) ^ B := by
        have h1 : exp C < B := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN1)
        have h2 : (B : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast Nat.lt_two_pow_self
        exact h1.trans (h2.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) B))
      calc exp ((B : ℝ) + C) = exp (B : ℝ) * exp C := exp_add _ _
        _ ≤ 4 ^ B * exp C := mul_le_mul_of_nonneg_right heB (exp_pos _).le
        _ < 4 ^ B * 4 ^ B := mul_lt_mul_of_pos_left hC (by positivity)
        _ = (2 : ℝ) ^ (4 * B) := by rw [← mul_pow, show (4 : ℝ) * 4 = 2 ^ 4 by norm_num, ← pow_mul]
    · calc Fintype.card I * (2 * (4 * B))
          = (8 * Fintype.card I) * B := by ring
        _ ≤ B * B := Nat.mul_le_mul_right B (by omega)
        _ = B ^ 2 := by ring
        _ ≤ B ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    · have hCB : C ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hN4)
      have hB5 : (5 : ℝ) ≤ B := by exact_mod_cast hN3
      calc (2 : ℝ) ^ (4 * B) ≤ exp 1 ^ (4 * B) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = exp ((4 * B : ℕ) : ℝ) := by rw [← exp_nat_mul, mul_one]
        _ ≤ exp ((B : ℝ) ^ 2 - C) := exp_le_exp.mpr (by push_cast; nlinarith)
  filter_upwards [h] with B hB
  refine ⟨⟨I × Bool × Fin (4 * B),
    fun i x => (signedDigit (b.repr x i.1) i.2).val,
    fun i => coeff i.2 * b i.1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    generalize signedDigit (b.repr x i.1) i.2 = z
    fin_cases z <;> simp
  · simpa using hB.2.1
  · intro x hx
    refine sum_signedDigit_basis b (4 * B) x ?_
    intro i
    exact_mod_cast ((hx.coord i).trans_lt hB.1)
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C, ← zsmul_eq_mul]
    refine WidthLE.of_coord fun j => le_trans ?_ hB.2.2
    change |(b.repr (_ • b _) j : ℝ)| ≤ _
    rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split
    · rw [smul_eq_mul, mul_one]
      exact_mod_cast coeff_abs i.2
    · simp
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Geometry ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.Transcendence.Tensor (Plane)
structure PeelGeom (p : Params) (u : Plane → ℝ)
    {C : Type} (inside : C → Set Plane) (time : C → ℝ) (ends : Finset C)
    (h : Plane → ℝ) : Prop where
  nonneg (P) : 0 ≤ h P
  add (P Q) : h (P + Q) ≤ h P + h Q
  wall (P) : h P ≤ p.Z * ‖P‖
  letter (P) : h P ≤ u P
  read (i) : i ∈ ends → ∀ P ∈ inside i, P 0 ≤ h P
  slow (src dst) (fast : p.a ≤ time dst - time src) (P Q : Plane) :
    P ∈ inside src → P + Q ∈ inside dst → h (P + Q) ≤ max (u Q) (p.V * Q 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Cuts ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]
structure Cuts (A : SpectralAlgebra k m) (cone : C → Set Momentum) where
  proj : C → Module.End k A
  sum_proj (x : A) : ∑ i, proj i x = x
  spec_proj (i : C) (r : ℕ) (x : A) :
    A.spec r (proj i x) ⊆ A.spec r x ∩ cone i
namespace Cuts
variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)
def cut (x : A) (i : C) : A := D.proj i x
def mat : A →ₙₐ[k] Matrix C C (Module.End k A) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft k u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]
lemma mat_apply (u x : A) (i j : C) :
    D.mat u i j x = D.proj i (u * x) :=
  rfl
open scoped Matrix.Module in
lemma mat_smul_cut [DecidableEq C] (u x : A) :
    D.mat u • D.cut x = D.cut (u * x) := by
  funext i
  simp only [Matrix.Module.smul_apply, Module.End.smul_def, mat_apply, cut]
  rw [← map_sum, ← Finset.mul_sum, D.sum_proj]
end Cuts
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Speed ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
structure Scene (C : Type) where
  time : C → ℝ
  ends : Finset C
  cone : C → Set Momentum
  safe : C → Set Momentum
  anchor : Set Momentum
  letter : Set Momentum
  endpoint : Set Momentum
  rest : Set Momentum
structure Speed (p : Params) {C : Type} (s : Scene C) where
  forward : ℕ → Set Momentum
  target : ℕ → Set Momentum
  forward_mono : Monotone forward
  target_anti : Antitone target
  anchor_forward : s.anchor ⊆ forward 0
  endpoint_target : s.endpoint ⊆ target (2 * p.k)
  step {n : ℕ} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter) :
    (P ∈ forward n → R ∈ forward (n + 1)) ∧
    (R ∈ target (n + 1) → P ∈ target n)
  speed {n : ℕ} {i j : C} {P Q R : Momentum}
      (hn : n < 2 * p.k) (ha : Q.SumsTo P R) (hq : Q ∈ s.letter)
      (hp : P ∈ forward n) (hr : R ∈ target (n + 1))
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    (Q.s ≤ (↑(p.a / 4) : EReal) → s.time i - s.time j < p.a) ∧
    ((↑(4 * p.b) : EReal) ≤ Q.s → p.b ≤ s.time i - s.time j)
  gap {i j : C} {P R : Momentum}
      (hp : P ∈ s.anchor) (ht : P ∈ target 0) (hr : R ∈ s.endpoint)
      (hj : P ∈ s.cone j) (hi : R ∈ s.cone i) :
    2 * p.k * p.a ≤ s.time i - s.time j
  unique {i j : C} {P : Momentum}
      (ht : P ∈ target 0) (hi : P ∈ s.safe i) (hj : P ∈ s.cone j) : i = j
  mem_ends {i : C} {P : Momentum}
      (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ s.ends
  not_safe {i : C} {P : Momentum}
      (hr : P ∈ s.rest) (hi : i ∈ s.ends) : P ∉ s.safe i
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Grades ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
variable {k : Type} [Field k]
def confined {m : ℕ} (A : SpectralAlgebra k m) (i : ℕ) (S : Set Momentum) :
    Submodule k A where
  carrier := {x | A.spec i x ⊆ S}
  zero_mem' := (A.spec_zero i).subset.trans (Set.empty_subset S)
  add_mem' hx hy := (A.spec_add i _ _).trans (Set.union_subset hx hy)
  smul_mem' c _ hx := (A.spec_smul_subset i c _).trans hx
namespace Speed
private lemma credit_le_tau {m i : ℕ} {A : SpectralAlgebra k m} {x : A} {P : Momentum}
    (hp : P ∈ A.spec m x) (h : A.Pass i x P) : i ≤ A.tau x P :=
  h.le_tau (lt_of_not_ge fun hle ↦ h.of_le hle hp).le
variable {p : Params} {C : Type} {s : Scene C}
variable (w : Speed p s) (A : SpectralAlgebra k p.m)
def state (i : C) (n h : ℕ) : Submodule k A :=
  confined A p.m (s.cone i ∩ w.forward n) ⊓ confined A h (w.target n)ᶜ
variable {A}
lemma mem_state {i : C} {n h : ℕ} {x : A} :
    x ∈ w.state A i n h ↔
      A.spec p.m x ⊆ s.cone i ∩ w.forward n ∧ A.spec h x ⊆ (w.target n)ᶜ :=
  Iff.rfl
lemma state_mono {i : C} {n n' h h' : ℕ} (hn : n ≤ n') (hh : h' ≤ h) :
    w.state A i n h ≤ w.state A i n' h' := by
  intro x hx
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [w.mem_state]
  constructor
  · intro P hp
    exact ⟨(hf hp).1, w.forward_mono hn (hf hp).2⟩
  · intro P hp hP
    exact ht (A.spec_mono hh hp) (w.target_anti hn hP)
variable (A)
def grade (d c : ℕ) : AddSubgroup (Matrix C C (Module.End k A)) where
  carrier := {M | ∀ (i j : C) (n h : ℕ), n + d ≤ 2 * p.k →
    ∀ x ∈ w.state A j n h, M i j x ∈ w.state A i (n + d) (h + c)}
  zero_mem' _ _ _ _ _ _ _ := Submodule.zero_mem _
  add_mem' hM hN i j n h hn x hx :=
    Submodule.add_mem _ (hM i j n h hn x hx) (hN i j n h hn x hx)
  neg_mem' hM i j n h hn x hx :=
    Submodule.neg_mem _ (hM i j n h hn x hx)
variable [Fintype C] [DecidableEq C]
def pot : Pot C (Module.End k A) where
  grade := w.grade A
  mono hd hc _ hM i j n h hn x hx :=
    w.state_mono (Nat.add_le_add_left hd n) (Nat.add_le_add_left hc h)
      (hM i j n h ((Nat.add_le_add_left hd n).trans hn) x hx)
  one_mem i j n h hn x hx := by
    rw [Matrix.one_apply]
    split
    · subst j
      exact hx
    · exact Submodule.zero_mem _
  mul_mem {d e c g M N} hM hN i j n h hn x hx := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have hne : n + e ≤ 2 * p.k := by omega
    have hned : n + e + d ≤ 2 * p.k := by omega
    rw [add_comm d e, ← add_assoc n e d, add_comm c g, ← add_assoc h g c]
    exact hM i r (n + e) (h + g) hned _ (hN r j n h hne x hx)
  mask_mem t _ hM i j n h hn x hx := by
    rw [mask_apply]
    split
    · exact hM i j n h hn x hx
    · exact Submodule.zero_mem _
variable {A} (D : Cuts A s.cone)
omit [DecidableEq C] in
private lemma block
    {i j : C} {n h c : ℕ} {u x : A}
    (hu : A.spec p.m u ⊆ s.letter) (hn : n < 2 * p.k)
    (hx : x ∈ w.state A j n h)
    (gain : ∀ Q P R : Momentum, Q.SumsTo P R → Q ∈ A.spec p.m u →
      P ∈ w.forward n → R ∈ w.target (n + 1) → P ∈ s.cone j → R ∈ s.cone i →
      c = 0 ∨ (Q ≠ 0 ∧ A.Pass c u Q)) :
    D.mat u i j x ∈ w.state A i (n + 1) (h + c) := by
  obtain ⟨hf, ht⟩ := w.mem_state.mp hx
  rw [D.mat_apply, w.mem_state]
  constructor
  · intro R hR
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
    exact ⟨hi, (w.step hn ha (hu hQ)).1 (hf hP).2⟩
  · intro R hR htarget
    obtain ⟨hprod, hi⟩ := D.spec_proj _ _ _ hR
    refine A.pass_mul_of_forall ?_ hprod
    intro Q hQ P hP ha
    have hPtarget := (w.step hn ha (hu hQ)).2 htarget
    have hcredit : h ≤ A.tau x P :=
      credit_le_tau hP (fun hbad ↦ ht hbad hPtarget)
    obtain ⟨hj, hPf⟩ := hf hP
    rcases gain Q P R ha hQ hPf htarget hj hi with rfl | ⟨hne, hpass⟩
    · exact .inl (hcredit.trans (le_max_right _ _))
    · rw [Nat.add_comm h c]
      exact .inr ⟨.inl hne, add_le_add (credit_le_tau hQ hpass) hcredit⟩
lemma grade_letter {u : A} (hu : A.spec p.m u ⊆ s.letter) :
    D.mat u ∈ (w.pot A).grade 1 0 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun _ _ _ _ _ _ _ _ _ ↦ .inl rfl
lemma grade_mid {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hm : ∀ Q ∈ A.spec p.m u, Q ≠ 0 ∧ A.Pass 1 u Q) :
    D.mat u ∈ (w.pot A).grade 1 1 := by
  intro i j n h hn x hx
  exact w.block D hu hn hx fun Q _ _ _ hQ _ _ _ _ ↦ .inr (hm Q hQ)
lemma grade_lo {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hlo : ∀ Q ∈ A.spec p.m u, Q.s ≤ (↑(p.a / 4) : EReal)) :
    mask (fun i j ↦ p.a ≤ s.time i - s.time j) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hfast
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact ((w.speed hn ha (hu hQ) hf ht hj hi).1 (hlo Q hQ)).not_ge hfast |>.elim
  · exact Submodule.zero_mem _
lemma grade_hi {u : A} (hu : A.spec p.m u ⊆ s.letter)
    (hhi : ∀ Q ∈ A.spec p.m u, (↑(4 * p.b) : EReal) ≤ Q.s) :
    mask (fun i j ↦ s.time i - s.time j < p.b) (D.mat u) ∈ (w.pot A).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i hslow
    apply w.block D hu hn hx
    intro Q P R ha hQ hf ht hj hi
    exact hslow.not_ge ((w.speed hn ha (hu hQ) hf ht hj hi).2 (hhi Q hQ)) |>.elim
  · exact Submodule.zero_mem _
open scoped Matrix.Module
omit [DecidableEq C] in
private lemma anchor_state {y : A} (hy : A.spec p.m y ⊆ s.anchor) (j : C) :
    D.cut y j ∈ w.state A j 0 0 := by
  rw [w.mem_state]
  constructor
  · intro P hp
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact ⟨hj, w.anchor_forward (hy hyP)⟩
  · rw [A.spec_bot]
    exact Set.empty_subset _
lemma full_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) p.m)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hy0 := w.anchor_state D hy j
  have h := hm i j 0 0 (by omega) _ hy0
  simp only [zero_add, w.mem_state] at h
  intro P hp hep
  exact h.2 hp (w.endpoint_target hep)
lemma slow_discard {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {M : Matrix C C (Module.End k A)} (hm : M ∈ (w.pot A).grade (2 * p.k) 0)
    (hslow : ∀ i j, M i j ≠ 0 → s.time i - s.time j < 2 * p.k * p.a)
    (i : C) :
    (M • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  rw [Matrix.Module.smul_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : M i j = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  intro R hr he
  have hy0 := w.anchor_state D hy j
  have hi := ((w.mem_state.mp (hm i j 0 0 (by omega) _ hy0)).1 hr).1
  have hym : D.cut y j ∈ w.state A j 0 p.m := by
    refine w.mem_state.mpr ⟨(w.mem_state.mp hy0).1, ?_⟩
    intro P hp ht
    obtain ⟨hyP, hj⟩ := D.spec_proj j _ _ hp
    exact (hslow i j hz).not_ge (w.gap (hy hyP) ht he hj hi)
  have h := hm i j 0 p.m (by omega) _ hym
  simp only [zero_add, add_zero, w.mem_state] at h
  exact h.2 hr (w.endpoint_target he)
end Speed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Correction ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
variable {k : Type} [Field k] {C : Type}
structure LetterConditions (p : Params) (s : Scene C) {A : SpectralAlgebra k p.m} (γ : k)
    (u : Letter p.B → A) : Prop where
  letter_spec (l : Letter p.B) : A.spec p.m (u l) ⊆ s.letter
  bit_mul : u .bit * u .bit = u .bit
  low_sub_pad (i : Fin p.B) : u (.low i) - u (.pad i) = γ • u .bit
  low_pass : ∃ j : Fin p.B, ∀ P : Momentum,
    (↑(p.a / 4) : EReal) ≤ P.s → P.s ≤ (↑(4 * p.b) : EReal) →
      A.Pass 1 (u (.low j)) P
variable {p : Params} {s : Scene C} {A : SpectralAlgebra k p.m} {γ : k} {u : Letter p.B → A}
private lemma normalize (hγ : γ ≠ 0) (h : LetterConditions p s γ u) :
    ∃ v : Letter p.B → A, LetterConditions p s 1 v ∧
      ∀ l, u l = γ ^ l.scaled • v l := by
  refine ⟨fun l ↦ (γ ^ l.scaled)⁻¹ • u l, ?_, ?_⟩
  · exact {
      letter_spec := fun l ↦ (A.spec_smul_subset _ _ _).trans (h.letter_spec l)
      bit_mul := by simpa using h.bit_mul
      low_sub_pad := fun i ↦ by
        simp only [Letter.scaled, pow_one, ← smul_sub, h.low_sub_pad, pow_zero,
          inv_one, one_smul, inv_smul_smul₀ hγ]
      low_pass := by
        obtain ⟨j, hj⟩ := h.low_pass
        exact ⟨j, fun P hlo hhi ↦ (hj P hlo hhi).smul _⟩
    }
  · intro l
    exact (smul_inv_smul₀ (pow_ne_zero _ hγ) _).symm
private lemma apos (p : Params) : 0 < p.a := by
  have hq := p.q_lower
  have hq' : 0 < p.q := by omega
  have hB : 0 < p.B := hq'.trans_le p.B_lower
  have hm : 0 < p.m := (pow_pos hB _).trans_le p.m_lower
  unfold Params.a Params.k
  positivity
variable [Fintype C] [DecidableEq C]
namespace Speed
variable (w : Speed p s) (D : Cuts A s.cone)
private lemma window_test (h : LetterConditions p s 1 u) :
    Nonempty (WindowTest s.time p.a p.b p.m (fun l ↦ D.mat (u l)) (w.pot A)) := by
  obtain ⟨j, hj⟩ := h.low_pass
  let x := u (.low j)
  have hx := h.letter_spec (.low j)
  obtain ⟨L, R, split, hL, hR⟩ := A.split (EuclideanSpace.single 0 1) (p.a / 4)
  obtain ⟨M, H, split', hM, hH⟩ := A.split (EuclideanSpace.single 0 1) (4 * p.b)
  have hlo : A.spec p.m (L x) ⊆ s.letter := fun _ hp ↦ hx (hL _ _ hp).1
  have hmid : A.spec p.m (M (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hM _ _ hp).1).1
  have hhi : A.spec p.m (H (R x)) ⊆ s.letter :=
    fun _ hp ↦ hx (hR _ _ (hH _ _ hp).1).1
  exact ⟨{
    chunk := j
    lo := D.mat (L x)
    mid := D.mat (M (R x))
    hi := D.mat (H (R x))
    pool := Set.range D.mat
    commute := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact (Commute.all a b).map _
    letter_pool _ := ⟨_, rfl⟩
    lo_pool := ⟨_, rfl⟩
    mid_pool := ⟨_, rfl⟩
    hi_pool := ⟨_, rfl⟩
    idem := by rw [← map_mul, h.bit_mul]
    low_sub_pad i := by rw [← map_sub, h.low_sub_pad, one_smul]
    split := by rw [← map_add, ← map_add, add_assoc, split', split]
    letter_mem l := w.grade_letter D (h.letter_spec l)
    lo_mem := w.grade_letter D hlo
    hi_mem := w.grade_letter D hhi
    mid_mem := by
      apply w.grade_mid D hmid
      intro Q hQ
      have hlow : (↑(p.a / 4) : EReal) ≤ Q.s := (hR _ _ (hM _ _ hQ).1).2
      constructor
      · rintro rfl
        rw [Momentum.zero_s] at hlow
        exact (EReal.coe_pos.mpr (div_pos (apos p) (by norm_num))).not_ge hlow
      · intro hbad
        exact hj Q hlow (hM _ _ hQ).2 (hR _ _ (hM _ _ hbad).1).1
    lo_mask_mem := w.grade_lo D hlo fun _ hp ↦ (hL _ _ hp).2
    hi_mask_mem := w.grade_hi D hhi fun _ hp ↦ (hH _ _ hp).2
  }⟩
open scoped Matrix.Module
include w in
lemma correction {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    (hγ : γ ≠ 0) (h : LetterConditions p s γ u)
    {y : A} (hy : A.spec p.m y ⊆ s.anchor) (i : C) :
    D.cut (γ ^ p.d • (u .bit * y)) i -
      (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i ∈ confined A p.m s.endpointᶜ := by
  obtain ⟨v, hv, hu⟩ := normalize hγ h
  let T := fun l ↦ D.mat (v l)
  obtain ⟨X, hX, Y, hY, hid, hslow⟩ :=
    hf.criterion T (w.pot A) (w.window_test D hv).some
  have hu_mat : (fun l ↦ D.mat (u l)) = (fun l ↦ γ ^ l.scaled • T l) := by
    funext l
    rw [hu, map_smul]
  have hbit : u .bit = v .bit := by simpa using hu .bit
  rw [hu_mat, hf.homogeneous.eval_scale, smul_assoc, Pi.smul_apply,
    Cuts.cut, map_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [hbit, ← Cuts.cut, ← D.mat_smul_cut]
  change (T .bit • D.cut y) i - (f.eval T • D.cut y) i ∈ _
  rw [← Pi.sub_apply, ← sub_smul, hid, add_smul, Pi.add_apply]
  exact Submodule.add_mem _ (w.full_discard D hy hX i) (w.slow_discard D hy hY hslow i)
end Speed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Compare ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
open scoped Matrix.Module
variable {k : Type} [Field k] {C : Type} {p : Params} {A : SpectralAlgebra k p.m} {s : Scene C}
def safeHold (s : Scene C) {m : ℕ} (A : SpectralAlgebra k m) (i : C) (x : A) : Prop :=
  A.spec m x ⊆ s.safe i
namespace Speed
variable (w : Speed p s) (A)
private def errors (n : ℕ) : Submodule k A :=
  confined A p.m (w.target n)ᶜ
private lemma errors_mono : Monotone (w.errors A) :=
  fun _ _ hn _ hx _ hp ht ↦ hx hp (w.target_anti hn ht)
variable {A} [Fintype C] (D : Cuts A s.cone)
private lemma split_error {y : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) y ys) (i : C) :
    D.proj i y - ys i ∈ w.errors A 0 := by
  classical
  have off {a b : C} (hne : b ≠ a) :
      D.proj a (ys b) ∈ w.errors A 0 := by
    intro P hp ht
    obtain ⟨hp', ha⟩ := D.spec_proj a _ _ hp
    exact hne (w.unique ht (hs.held b hp') ha)
  rw [← D.sum_proj (ys i), ← hs.sum_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases h : j = i
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  exact Submodule.sub_mem _ (off h) (off (Ne.symm h))
private lemma block_error {x v u : A} {ys : C → A}
    (hs : IsSplit (safeHold s A) (u * x) ys)
    (hu : A.spec p.m u ⊆ s.letter)
    {n : ℕ} (hn : n < 2 * p.k) (hx : v - x ∈ w.errors A n) (i : C) :
    D.proj i (u * v) - ys i ∈ w.errors A (n + 1) := by
  rw [← sub_add_sub_cancel (D.proj i (u * v)) (D.proj i (u * x)), ← map_sub, ← mul_sub]
  refine Submodule.add_mem _ ?_
    (w.errors_mono A (Nat.zero_le _) (w.split_error D hs i))
  intro R hr ht
  have hprod := (D.spec_proj i _ _ hr).1
  obtain ⟨Q, hQ, P, hP, ha, -⟩ := A.spec_mul hprod
  exact hx hP ((w.step hn ha (hu hQ)).2 ht)
variable [DecidableEq C] {L : Type}
private lemma run_error {u : L → A} (hu : ∀ l, A.spec p.m (u l) ⊆ s.letter)
    {e : Expr C L} {x y : C → A} (run : Run (safeHold s A) u e x y)
    {v : C → A} {n : ℕ} (hn : n + e.deg (fun _ ↦ 1) ≤ 2 * p.k)
    (hx : ∀ i, v i - x i ∈ w.errors A n) (i : C) :
    (e.eval (fun l ↦ D.mat (u l)) • v) i - y i ∈ w.errors A (n + e.deg (fun _ ↦ 1)) := by
  induction run generalizing n v i with
  | diag z keep x =>
    rw [Expr.eval, Expr.deg, add_zero, Matrix.Module.smul_apply,
      Fintype.sum_eq_single i, Matrix.diagonal_apply_eq]
    · dsimp only
      by_cases h : keep i = true
      · rw [if_pos h, if_pos h, Int.cast_smul_eq_zsmul, ← smul_sub]
        exact zsmul_mem (hx i) _
      · rw [if_neg h, if_neg h, zero_smul, zero_smul, sub_self]
        exact Submodule.zero_mem _
    · intro j h
      rw [Matrix.diagonal_apply_ne _ (Ne.symm h), zero_smul]
  | @block dst src l x ys hs =>
    rw [Expr.eval, Expr.deg, Matrix.Module.single_smul, ← Pi.sub_apply, ← Pi.single_sub,
      Pi.single_apply]
    split
    · exact w.block_error D hs (hu l) hn (hx src) _
    · exact Submodule.zero_mem _
  | add _ _ ihF ihG =>
    rw [Expr.deg] at hn
    rw [Expr.eval, Expr.deg, add_smul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact Submodule.add_mem _
      (w.errors_mono A (Nat.add_le_add_left (le_max_left _ _) n) (ihF (by omega) hx i))
      (w.errors_mono A (Nat.add_le_add_left (le_max_right _ _) n) (ihG (by omega) hx i))
  | @mul F G _ _ _ _ _ ihF ihG =>
    rw [Expr.eval, mul_smul]
    rw [Expr.deg, add_comm (F.deg _) (G.deg _), ← add_assoc] at hn ⊢
    exact ihF hn (ihG (by omega) hx) i
include w D in
theorem trace_tag {u : Letter p.B → A} {γ : k} (hγ : γ ≠ 0)
    (h : LetterConditions p s γ u) {y : A} (hy : A.spec p.m y ⊆ s.anchor)
    {f : Expr C (Letter p.B)} (hf : IsCorrection p s.time f)
    {r : A} (ht : Trace (safeHold s A) u y f s.ends r) :
    A.spec p.m (γ ^ p.d • (u .bit * y) - r) ⊆ s.endpointᶜ ∧
      A.spec p.m r ⊆ s.restᶜ := by
  obtain ⟨x, z, hs, run, rfl⟩ := ht
  let g := γ ^ p.d • (u .bit * y)
  constructor
  · change g - (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    rw [← D.sum_proj g, ← Finset.univ_inter s.ends, ← Finset.filter_mem_eq_inter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ s.ends
    · let v := (f.eval (fun l ↦ D.mat (u l)) • D.cut y) i
      rw [if_pos hi, ← sub_add_sub_cancel _ v]
      refine Submodule.add_mem _ (w.correction D hf hγ h hy i) ?_
      have hn : 0 + f.deg (fun _ ↦ 1) ≤ 2 * p.k := by rw [zero_add]; exact hf.deg
      have herr : v - z i ∈ w.errors A (2 * p.k) :=
        w.errors_mono A hn (w.run_error D h.letter_spec run hn (w.split_error D hs) i)
      intro P hp he
      exact herr hp (w.endpoint_target he)
    · rw [if_neg hi, sub_zero]
      intro P hp he
      exact hi (w.mem_ends he (D.spec_proj _ _ _ hp).2)
  · have held : ∀ i, safeHold s A i (z i) :=
      run.held hs.held
        (fun i ↦ (confined A p.m (s.safe i)).zero_mem)
        (fun i _ _ ↦ (confined A p.m (s.safe i)).add_mem)
        (fun i n _ ↦ (confined A p.m (s.safe i)).smul_of_tower_mem n)
    change (∑ i ∈ s.ends, z i) ∈ confined A p.m _
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    intro P hp hr
    exact w.not_safe hr hi (held i hp)
end Speed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Propagate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace PeelGeom
variable {p : Params} {C : Type} {u : Plane → ℝ} {inside : C → Set Plane}
  {time : C → ℝ} {ends : Finset C} {h : Plane → ℝ}
  (geo : PeelGeom p u inside time ends h)
  {w : C → Plane → ℝ}
  (wbig : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ w i P)
variable {E : Type} {V : View Plane E} {n : ℕ}
include geo wbig
variable (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
include disj in
private theorem component [Fintype C] {y : E → ZMod (p.q ^ n)} {ys : C → E → ZMod (p.q ^ n)}
    (hs : IsSplit (fun i x => V.Knows p.q x (w i)) y ys) (i : C) {f : Plane → ℝ}
    (hy : V.Knows p.q y f) (hf : ∀ P ∈ inside i, h P ≤ f P) :
    V.Knows p.q (ys i) h := by
  rw [← hs.sum_eq] at hy
  apply hy.recover hs.held
  intro P
  by_cases hP : P ∈ inside i
  · exact Or.inr ⟨hf P hP, fun j hj => (geo.wall P).trans
      (wbig j P fun hP' => hj (disj j i P hP' hP))⟩
  · exact Or.inl ((geo.wall P).trans (wbig i P hP))
variable [NeZero p.q]
variable (wpos : ∀ i P, 0 ≤ w i P)
include wpos
private theorem mul_pad {src dst : C} (fast : p.a ≤ time dst - time src)
    {x a : E → ZMod (p.q ^ n)} (hx : V.Knows p.q x (w src)) (ha : V.Knows p.q a u)
    (hrevealed : V.Knows p.q a (fun Q => p.V * Q 0)) :
    V.Knows p.q (a * x) ((inside dst).indicator h) := by
  rw [mul_comm]
  refine hx.mul (ha.sup hrevealed) ?_
  intro P Q
  have haQ : h Q ≤ max (u Q) (p.V * Q 0) := (geo.letter Q).trans (le_max_left _ _)
  by_cases hout : P + Q ∈ inside dst
  · rw [Set.indicator_of_mem hout]
    by_cases hin : P ∈ inside src
    · exact (geo.slow src dst fast P Q hin hout).trans (le_add_of_nonneg_left (wpos src P))
    · exact (geo.add P Q).trans (add_le_add ((geo.wall P).trans (wbig src P hin)) haQ)
  · rw [Set.indicator_of_notMem hout]
    exact add_nonneg (wpos src P) ((geo.nonneg Q).trans haQ)
variable [Fintype C] [DecidableEq C]
    {operand : Letter p.B → E → ZMod (p.q ^ n)}
    (hu : ∀ l, V.Knows p.q (operand l) u)
    (hr : ∀ j, V.Knows p.q (operand (.pad j)) (fun Q => p.V * Q 0))
include disj hu hr
private theorem run_free {x y : C → E → ZMod (p.q ^ n)} {e : Expr C (Letter p.B)}
    (run : Run (fun i x => V.Knows p.q x (w i)) operand e x y)
    (walls : ∀ i, V.Knows p.q (x i) (w i))
    (start : (∀ i, V.Knows p.q (x i) h) ∨
      e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src)) :
    ∀ i, V.Knows p.q (y i) h := by
  induction run with
  | diag z keep x =>
    intro i
    rcases start with all | force
    · exact (all i).zsmul _
    · simp only [show z = 0 from force, ite_self, zero_smul]
      exact .zero
  | @block dst src l x ys hs =>
    intro i
    rw [Pi.single_apply]
    split
    · rcases start with all | force
      · have hm : V.Knows p.q (operand l * x src) h :=
          ((hu l).weaken geo.letter).mul (all src) geo.add
        exact component geo wbig disj hs dst hm (fun _ _ => le_rfl)
      · obtain ⟨⟨j, rfl⟩, fast⟩ := force
        exact component geo wbig disj hs dst
          (mul_pad geo wbig wpos fast (walls src) (hu _) (hr j))
          (fun _ hP => by rw [Set.indicator_of_mem hP])
    · exact .zero
  | add _ _ ihf ig =>
    intro i
    exact (ihf walls (start.imp_right And.left) i).add
      (ig walls (start.imp_right And.right) i)
  | mul _ hg ihf ig =>
    apply ihf (hg.held walls (fun _ => .zero)
      (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z))
    rcases start with all | force
    · exact .inl (ig walls (.inl all))
    · rcases force with hf | hg
      · exact .inr hf
      · exact .inl (ig walls (.inr hg))
theorem peel_trace (horiz : ∀ P : Plane, P 0 ≤ p.Z * ‖P‖)
    {e : Expr C (Letter p.B)} {anchor r : E → ZMod (p.q ^ n)}
    (force : e.Forces (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src))
    (trace : Trace (fun i x => V.Knows p.q x (w i)) operand anchor e ends r) :
    V.Knows p.q r (fun P => max (P 0) 0) := by
  obtain ⟨x, y, init, run, rfl⟩ := trace
  refine .sum fun i hi => ?_
  have confined := run.held init.held (fun _ => .zero)
    (fun _ _ _ => View.Knows.add) (fun _ z _ hx => hx.zsmul z)
  have free := run_free geo wbig disj wpos hu hr run init.held (.inr force) i
  apply (free.sup (confined i)).weaken_pos
  intro P
  refine max_le_max ?_ le_rfl
  by_cases hP : P ∈ inside i
  · exact (geo.read i hi P hP).trans (le_max_left _ _)
  · exact (horiz P).trans ((wbig i P hP).trans (le_max_right _ _))
end PeelGeom
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Spectral ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
variable {n : ℕ} (f : Fan n) {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m)
private lemma decompose_aux {path : Finset Plane} {d : ℕ} (h : f.Search path d)
    (a : Module.End k A)
    (ha : ∀ j x, A.spec j (a x) ⊆ A.spec j x ∩ {P | ∀ v ∈ path, 0 ≤ P.coord v}) :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = a x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} := by
  induction h generalizing a with
  | leaf i hi =>
    refine ⟨fun b => if b = i then a else 0, ?_, ?_⟩
    · intro x
      simp [apply_ite (fun l : Module.End k A => l x)]
    intro b j x
    dsimp only
    split
    next e =>
      subst b
      intro P hp
      exact ⟨(ha j x hp).1, fun v hv => (ha j x hp).2 v (hi hv)⟩
    · simp
  | branch v _ _ _ plus minus =>
    obtain ⟨L, R, hLR, hL, hR⟩ := A.split v 0
    obtain ⟨p, hp, hp'⟩ := minus (L.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hL j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq, Momentum.coord_neg]
        simpa using hc
      · exact (ha j x hp0).2 w hw)
    obtain ⟨q, hq, hq'⟩ := plus (R.comp a) (by
      intro j x P hp
      obtain ⟨hp0, hc⟩ := hR j (a x) hp
      refine ⟨(ha j x hp0).1, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with eq | hw
      · rw [eq]; exact hc
      · exact (ha j x hp0).2 w hw)
    refine ⟨fun i => p i + q i, ?_, ?_⟩
    · intro x
      simpa only [LinearMap.add_apply, Finset.sum_add_distrib, hp, hq,
        LinearMap.comp_apply] using hLR (a x)
    · intro i j x
      exact (A.spec_add j (p i x) (q i x)).trans (Set.union_subset (hp' ..) (hq' ..))
theorem decompose :
    ∃ p : Bin n → Module.End k A,
      (∀ x, (∑ i, p i x) = x) ∧
      ∀ i j x, A.spec j (p i x) ⊆ A.spec j x ∩ {P | ∀ v ∈ f.sides i, 0 ≤ P.coord v} :=
  decompose_aux f A (f.search (n + 2) (Nat.lt_two_pow_self.le)) LinearMap.id (by simp)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable (p : Params)
def ρ : ℝ := 1 / p.q
def L : ℝ := 1 - ρ p
def H : ℝ := 1 + 3 * ρ p
def δ : ℝ := p.a / 100
lemma rates :
    0 < ρ p ∧ ρ p ≤ 1 / 1000 ∧
      0 < p.a ∧ p.a ≤ ρ p ∧ p.a ≤ p.b ∧
      L p = 1 - ρ p ∧ H p = 1 + 3 * ρ p ∧ δ p = p.a / 100 := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hB : 1 ≤ p.B := le_trans (by decide) (p.q_lower.trans p.B_lower)
  have hm : 1 ≤ p.m := le_trans (one_le_pow₀ hB) p.m_lower
  have hk : (1 : ℝ) ≤ p.k := by
    unfold Params.k
    exact_mod_cast (show 1 ≤ 4 * p.m * p.B by nlinarith)
  have hρ : 0 < ρ p ∧ ρ p ≤ 1 / 1000 := by
    unfold ρ
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  refine ⟨hρ.1, hρ.2, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold Params.a; positivity
  · unfold Params.a ρ
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · unfold Params.a Params.b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
lemma two_k_mul_a : 2 * p.k * p.a = ρ p / 5 := by
  have hq : 0 < (p.q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_lower)
  have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
  have hm : 0 < p.m := lt_of_lt_of_le (pow_pos hB _) p.m_lower
  have hk : 0 < (p.k : ℝ) := by unfold Params.k; positivity
  unfold Params.a ρ
  field_simp
  ring
lemma cum_slack {i : ℕ} (hi : i ≤ 2 * p.k) :
    0 ≤ i * δ p ∧ i * δ p ≤ ρ p / 100 := by
  have hi' : (i : ℝ) ≤ 2 * p.k := by exact_mod_cast hi
  unfold δ
  constructor
  · exact mul_nonneg (by positivity) (div_nonneg (by linarith only [rates p]) (by norm_num))
  · have h := mul_le_mul_of_nonneg_right hi' (rates p).2.2.1.le
    rw [two_k_mul_a] at h
    linarith only [h, (rates p).1]
lemma M_large : 1000 ≤ p.M := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  linarith [p.M_lower]
structure Frame where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
namespace Frame
variable {p} (c : Frame p)
def gap : ℝ := c.Iy.lo - c.Ix.hi
lemma gap_pos : 0 < c.gap :=
  (one_div_pos.mpr (by linarith only [M_large p])).trans_le c.triple.mg
def normal : Plane :=
  c.gap⁻¹ • (EuclideanSpace.single 1 1 - c.Ix.hi • axis)
def normalLag (t : ℝ) : Plane := axis - t • c.normal
def ell (P : Plane) : ℝ := ⟪c.normal, P⟫
def lag (t : ℝ) (P : Plane) : ℝ := P 0 - t * c.ell P
lemma normal_1 : c.normal 1 = c.gap⁻¹ := by
  simp [normal]
lemma normal_ne : c.normal ≠ 0 := by
  intro h
  have he := c.normal_1
  rw [h] at he
  exact (inv_pos.mpr c.gap_pos).ne he
lemma normalLag_ne (t : ℝ) : c.normalLag t ≠ 0 := by
  intro h
  have hf := congrArg (fun P : Plane ↦ P 1) h
  simp [normalLag, c.normal_1, c.gap_pos.ne'] at hf
  subst t
  have hf := congrArg (fun P : Plane ↦ P 0) h
  simp [normalLag] at hf
lemma ell_eq (P : Plane) : c.ell P = (P 1 - c.Ix.hi * P 0) / c.gap := by
  simp [ell, normal, real_inner_smul_left, inner_sub_left,
    EuclideanSpace.inner_single_left]
  ring
lemma lag_inner (t : ℝ) (P : Plane) : ⟪c.normalLag t, P⟫ = c.lag t P := by
  rw [normalLag, inner_sub_left, real_inner_smul_left, axis_inner]
  rfl
lemma ell_add (P Q : Plane) : c.ell (P + Q) = c.ell P + c.ell Q :=
  inner_add_right ..
lemma lag_add (t : ℝ) (P Q : Plane) : c.lag t (P + Q) = c.lag t P + c.lag t Q := by
  simp only [← lag_inner, inner_add_right]
lemma lag_sep (t t' : ℝ) (P : Plane) :
    c.lag t P = c.lag t' P + (t' - t) * c.ell P := by
  unfold lag
  ring
lemma abs_ell_le (P : Plane) : |c.ell P| ≤ p.M ^ 3 * ‖P‖ := by
  have ha : |c.Ix.hi| ≤ p.M :=
    abs_le.mpr ⟨c.triple.Mx.1.trans c.Ix.sep.le, c.triple.Mx.2⟩
  have hg : 1 / p.M ≤ c.gap := c.triple.mg
  have hx (i : Fin 2) : |P i| ≤ ‖P‖ := PiLp.norm_apply_le P i
  have hM : 1000 ≤ p.M := M_large p
  rw [c.ell_eq, abs_div, abs_of_pos c.gap_pos, div_le_iff₀ c.gap_pos]
  calc
    |P 1 - c.Ix.hi * P 0| ≤ |P 1| + |c.Ix.hi| * |P 0| := by
      simpa [abs_mul] using abs_sub (P 1) (c.Ix.hi * P 0)
    _ ≤ ‖P‖ + p.M * ‖P‖ := by gcongr; exact hx 1; exact hx 0
    _ = (1 + p.M) * ‖P‖ := by ring
    _ ≤ p.M ^ 2 * ‖P‖ := by gcongr; nlinarith
    _ = p.M ^ 3 * ‖P‖ * (1 / p.M) := by field_simp
    _ ≤ p.M ^ 3 * ‖P‖ * c.gap := by gcongr
lemma abs_lag_le {t : ℝ} (ht : |t| ≤ 2) (P : Plane) :
    |c.lag t P| ≤ p.M ^ 4 * ‖P‖ := by
  have hx : |P 0| ≤ ‖P‖ := PiLp.norm_apply_le P 0
  have hM : 1000 ≤ p.M := M_large p
  unfold lag
  calc
    |P 0 - t * c.ell P| ≤ |P 0| + |t| * |c.ell P| := by
      simpa [abs_mul] using abs_sub (P 0) (t * c.ell P)
    _ ≤ ‖P‖ + 2 * (p.M ^ 3 * ‖P‖) := by gcongr; exact c.abs_ell_le P
    _ = (1 + 2 * p.M ^ 3) * ‖P‖ := by ring
    _ ≤ p.M ^ 4 * ‖P‖ := by
      gcongr
      have h1 : 1 ≤ p.M ^ 3 := one_le_pow₀ (by linarith)
      have h2 : 3 * p.M ^ 3 ≤ p.M ^ 4 := by
        rw [show p.M ^ 4 = p.M * p.M ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
def ratio (t : ℝ) : ℝ := (t - c.Ix.hi) / c.gap
lemma strictMono_ratio : StrictMono c.ratio := by
  intro a b hab
  exact (div_lt_div_iff_of_pos_right c.gap_pos).mpr (by linarith)
lemma ell_of_ratio {P : Plane} (h : 0 < P 0) :
    c.ell P = c.ratio (P 1 / P 0) * P 0 := by
  rw [ell_eq, ratio]
  field_simp
lemma ell_bit {P : Plane} (hx : c.Ix.interior P) :
    -(ρ p ^ 2) * P 0 ≤ c.ell P ∧ c.ell P ≤ 0 := by
  rw [c.ell_of_ratio hx.1]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hx.1.le, mul_nonpos_of_nonpos_of_nonneg ?_ hx.1.le⟩
  · apply (le_div_iff₀ c.gap_pos).mpr
    have h : c.Ix.hi - c.Ix.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.nx
    linarith only [h, hx.2.1]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2.2]) c.gap_pos.le
lemma ell_anchor {P : Plane} (hy : c.Iy.interior P) :
    P 0 ≤ c.ell P ∧ c.ell P ≤ (1 + ρ p ^ 2) * P 0 := by
  rw [c.ell_of_ratio hy.1]
  constructor
  · apply le_mul_of_one_le_left hy.1.le
    apply (le_div_iff₀ c.gap_pos).mpr
    rw [gap]
    linarith only [hy.2.1]
  · refine mul_le_mul_of_nonneg_right ((div_le_iff₀ c.gap_pos).mpr ?_) hy.1.le
    have h : c.Iy.hi - c.Iy.lo ≤ ρ p ^ 2 * c.gap := by
      rw [ρ, div_pow, one_pow, one_div_mul_eq_div]
      exact c.triple.ny
    linarith only [h, hy.2.2, show c.gap = c.Iy.lo - c.Ix.hi from rfl]
lemma ratio_output {t : ℝ} (ht : t ∈ Set.Icc c.Iw.lo c.Iw.hi) :
    c.ratio t ∈ Set.Icc (1 - 2 * ρ p) (1 - ρ p / 2) := by
  unfold ρ
  rw [show 2 * (1 / (p.q : ℝ)) = 2 / p.q by ring,
    show 1 / (p.q : ℝ) / 2 = 1 / (2 * p.q) by ring]
  exact c.triple.fw t ht
lemma ell_output {P : Plane} (hw : c.Iw.interior P) :
    (1 - 2 * ρ p) * P 0 ≤ c.ell P := by
  rw [c.ell_of_ratio hw.1]
  exact mul_le_mul_of_nonneg_right (c.ratio_output ⟨hw.2.1.le, hw.2.2.le⟩).1 hw.1.le
def openTime : ℝ := (c.ratio c.Iw.hi)⁻¹
def closeTime : ℝ := (c.ratio c.Iw.lo)⁻¹
private lemma ratio_lo : 1 - 2 * ρ p ≤ c.ratio c.Iw.lo :=
  (c.ratio_output ⟨le_rfl, c.Iw.sep.le⟩).1
private lemma ratio_hi : c.ratio c.Iw.hi ≤ 1 - ρ p / 2 :=
  (c.ratio_output ⟨c.Iw.sep.le, le_rfl⟩).2
private lemma pos_lo : 0 < c.ratio c.Iw.lo := by
  linarith only [rates p, c.ratio_lo]
private lemma pos_hi : 0 < c.ratio c.Iw.hi :=
  c.pos_lo.trans (c.strictMono_ratio c.Iw.sep)
lemma output_times :
    1 + ρ p / 2 ≤ c.openTime ∧ c.openTime < c.closeTime ∧
      c.closeTime ≤ 1 + 2.5 * ρ p := by
  rcases rates p with ⟨hr, hr', _⟩
  refine ⟨?_, (inv_lt_inv₀ c.pos_hi c.pos_lo).mpr (c.strictMono_ratio c.Iw.sep), ?_⟩
  · rw [openTime, ← one_div]
    apply (le_div_iff₀ c.pos_hi).mpr
    refine (mul_le_mul_of_nonneg_left c.ratio_hi (by positivity)).trans ?_
    nlinarith
  · rw [closeTime, ← one_div]
    apply (div_le_iff₀ c.pos_lo).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c.ratio_lo (by positivity))
    nlinarith
lemma interior_output_iff {P : Plane} (h : 0 < P 0) :
    c.Iw.interior P ↔ c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
  rw [openTime, closeTime, inv_mul_lt_iff₀ c.pos_hi, lt_inv_mul_iff₀ c.pos_lo,
    ell_of_ratio _ h, mul_lt_mul_iff_left₀ h, mul_lt_mul_iff_left₀ h,
    c.strictMono_ratio.lt_iff_lt, c.strictMono_ratio.lt_iff_lt]
  exact ((and_iff_right h).trans and_comm)
lemma norm_bit {P : Plane} (hx : c.Ix.interior P) : ‖P‖ ≤ (1 + p.M) * P 0 := by
  have h1 := (lt_div_iff₀ hx.1).mp (c.triple.Mx.1.trans_lt hx.2.1)
  have h2 := (div_lt_iff₀ hx.1).mp (hx.2.2.trans_le c.triple.Mx.2)
  have hp := hx.1
  have hm : 0 ≤ p.M := by linarith only [M_large p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_sq]
  have : P 1 ^ 2 ≤ (p.M * P 0) ^ 2 := sq_le_sq' (by linarith only [h1]) h2.le
  linarith only [this, mul_nonneg hm (sq_nonneg (P 0))]
end Frame
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params}
structure Grid (c : Frame p) where
  n : ℕ
  size : (n : ℝ) + 3 ≤ Real.exp ((p.B : ℝ) ^ 4)
  cut : Fin (n + 1) → ℝ
  mono : Monotone cut
  first : cut 0 = L p
  last : cut (Fin.last _) = H p
  small (i : Fin n) : cut i.succ - cut i.castSucc ≤ δ p
  has_openTime : c.openTime ∈ Set.range cut
  has_closeTime : c.closeTime ∈ Set.range cut
private def ramp (x : ℝ) : ℝ := Set.projIcc 0 1 zero_le_one x
private lemma ramp_mono : Monotone ramp := Set.monotone_projIcc zero_le_one
private lemma ramp_bound {x y : ℝ} (h : y ≤ x) :
    ramp x - ramp y ≤ x - y :=
  (le_abs_self _).trans ((Set.abs_projIcc_sub_projIcc zero_le_one).trans_eq
    (abs_of_nonneg (sub_nonneg.mpr h)))
private lemma interpolate {l a b h : ℝ} (hla : l ≤ a) (hab : a ≤ b) (hbh : b ≤ h) :
    ∃ f : ℝ → ℝ, Monotone f ∧ f 0 = l ∧ f 1 = a ∧ f 2 = b ∧ f 3 = h ∧
      ∀ x y : ℝ, x ≤ y → f y - f x ≤ (h - l) * (y - x) := by
  refine ⟨fun x ↦ l + (a - l) * ramp x + (b - a) * ramp (x - 1) + (h - b) * ramp (x - 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp
    gcongr <;> apply ramp_mono <;> linarith
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · norm_num [ramp, Set.projIcc]
  · intro x y hxy
    linarith only [
      mul_le_mul_of_nonneg_left (ramp_bound hxy) (sub_nonneg.mpr hla),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 1)) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left (ramp_bound (sub_le_sub_right hxy 2)) (sub_nonneg.mpr hbh)]
lemma Frame.exists_grid (c : Frame p) : Nonempty (Grid c) := by
  have hL : L p ≤ c.openTime := by linarith only [rates p, c.output_times]
  have hH : c.closeTime ≤ H p := by linarith only [rates p, c.output_times]
  obtain ⟨f, fm, f0, f1, f2, f3, hf⟩ := interpolate hL c.output_times.2.1.le hH
  let N : ℕ := p.m ^ 2
  have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
  have hm : 0 < p.m := lt_of_lt_of_le (pow_pos hB _) p.m_lower
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  refine ⟨⟨3 * N, ?_, fun i ↦ f ((i.val : ℝ) / N), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hB1 : (1000000 : ℝ) ≤ p.B := by exact_mod_cast (p.q_lower.trans p.B_lower)
    have h6 : (6 : ℝ) ≤ Real.exp p.B := by linarith [Real.add_one_le_exp (p.B : ℝ)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from pow_pos hm 2)
    have hNle : (N : ℝ) ≤ Real.exp (2 * p.B) := by
      calc (N : ℝ) = (p.m : ℝ) ^ 2 := by simp [N]
        _ ≤ Real.exp p.B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p.m_upper 2
        _ = Real.exp (2 * p.B) := by rw [← Real.exp_nat_mul]; norm_num
    calc
      ((3 * N : ℕ) : ℝ) + 3 = 3 * (N : ℝ) + 3 := by push_cast; ring
      _ ≤ 6 * (N : ℝ) := by linarith
      _ ≤ Real.exp p.B * Real.exp (2 * p.B) := by gcongr
      _ = Real.exp (3 * p.B) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((p.B : ℝ) ^ 4) := by
        apply Real.exp_le_exp.mpr
        have : (3 : ℝ) ≤ (p.B : ℝ) ^ 3 :=
          (by linarith : (3 : ℝ) ≤ p.B).trans (le_self_pow₀ (by linarith) (by decide))
        calc 3 * (p.B : ℝ) ≤ (p.B : ℝ) ^ 3 * p.B := by gcongr
          _ = (p.B : ℝ) ^ 4 := by ring
  · intro i j hij
    apply fm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN.le
  · simpa
  · simpa [hN.ne']
  · intro i
    refine (hf _ _ (by gcongr; exact Nat.le_succ _)).trans ?_
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_div, add_sub_cancel_left]
    have hspan : H p - L p = 4 * ρ p := by rw [H, L]; ring
    rw [hspan]
    have hB1 : (1000000 : ℝ) ≤ p.B := by exact_mod_cast (p.q_lower.trans p.B_lower)
    have hq : (0 : ℝ) < p.q := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_lower)
    have hmb : 16000 * (p.B : ℝ) ≤ p.m := by
      have hm_lo : (p.B : ℝ) ^ 500 ≤ p.m := by exact_mod_cast p.m_lower
      have hB2 : (p.B : ℝ) ^ 2 ≤ (p.B : ℝ) ^ 500 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    unfold ρ δ Params.a Params.k
    dsimp [N]
    push_cast
    rw [show 4 * (1 / (p.q : ℝ)) * (1 / (p.m : ℝ) ^ 2) = 4 / ((p.q : ℝ) * (p.m : ℝ) ^ 2) by ring,
      show 1 / (10 * (p.q : ℝ) * (4 * (p.m : ℝ) * (p.B : ℝ))) / 100 =
        1 / (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 4 * (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)) =
        (p.q : ℝ) * (p.m : ℝ) * (16000 * (p.B : ℝ)) := by ring
    rw [this, one_mul, show (p.q : ℝ) * (p.m : ℝ) ^ 2 = (p.q : ℝ) * (p.m : ℝ) * (p.m : ℝ) by ring]
    gcongr
  · exact ⟨⟨N, by omega⟩, by simpa [hN.ne']⟩
  · exact ⟨⟨2 * N, by omega⟩, by simpa [hN.ne']⟩
namespace Grid
variable {c : Frame p} (g : Grid c)
def fan : Fan g.n where
  x := c.normal
  y := axis
  x_ne_zero := c.normal_ne
  diff_ne := c.normalLag_ne
  cut := g.cut
  mono := g.mono
abbrev Bin := Fan.Bin g.n
lemma card_le : (Fintype.card g.Bin : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) := by
  simpa [Bin] using g.size
def time : g.Bin → ℝ
  | .back | .low => L p
  | .mid i => g.cut i.castSucc
  | .high => H p
lemma time_bounds (i : g.Bin) : L p ≤ g.time i ∧ g.time i ≤ H p := by
  have h : L p ≤ H p := by linarith only [rates p]
  cases i with
  | mid i =>
    rw [← g.first, ← g.last]
    exact ⟨g.mono (Fin.zero_le _), g.mono (Fin.le_last _)⟩
  | _ => simp [time, h]
lemma span (i j : g.Bin) : g.time i - g.time j ≤ 4 / p.q := by
  have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
  exact (sub_le_sub (g.time_bounds i).2 (g.time_bounds j).1).trans_eq h
def IsEnd : g.Bin → Prop
  | .mid i => c.openTime ≤ g.cut i.castSucc ∧ g.cut i.succ ≤ c.closeTime
  | _ => False
open scoped Classical in
def ends : Finset g.Bin := Finset.univ.filter g.IsEnd
lemma mem_ends {i : g.Bin} : i ∈ g.ends ↔ g.IsEnd i := by
  simp [ends]
lemma end_time_ge {i : g.Bin} (h : i ∈ g.ends) : 1 + ρ p / 2 ≤ g.time i := by
  replace h := g.mem_ends.mp h
  cases i with
  | mid i => exact c.output_times.1.trans h.1
  | _ => exact h.elim
lemma end_of_cover {i : g.Bin} {P : Plane} (h : P ∈ g.fan.cover i)
    (hw : c.Iw.interior P) : i ∈ g.ends := by
  have he : 0 < c.ell P :=
    (mul_pos (by linarith only [rates p]) hw.1).trans_le (c.ell_output hw)
  obtain ⟨hlo, hhi⟩ := (c.interior_output_iff hw.1).mp hw
  apply g.mem_ends.mpr
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    have hs : P 0 ≤ L p * c.ell P := by
      rw [← axis_inner, ← g.first]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hs)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | high =>
    have hs : H p * c.ell P ≤ P 0 := by
      rw [← axis_inner, ← g.last]
      exact h.2
    have hlt := (mul_lt_mul_iff_left₀ he).mp (hs.trans_lt hhi)
    exfalso
    linarith only [hlt, c.output_times, rates p]
  | mid i =>
    have hbounds : g.cut i.castSucc * c.ell P ≤ P 0 ∧ P 0 ≤ g.cut i.succ * c.ell P := by
      rw [← axis_inner]
      exact h.2
    constructor
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hlo.trans_le hbounds.2)
      obtain ⟨j, hj⟩ := g.has_openTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono (Nat.le_of_lt_succ this)
    · have hlt := (mul_lt_mul_iff_left₀ he).mp (hbounds.1.trans_lt hhi)
      obtain ⟨j, hj⟩ := g.has_closeTime
      rw [← hj] at hlt ⊢
      have := g.mono.reflect_lt hlt
      exact g.mono this
lemma end_inside {i : g.Bin} {P : Plane} (hi : i ∈ g.ends)
    (h : P ∈ g.fan.inside i) : c.Iw.interior P := by
  replace hi := g.mem_ends.mp hi
  cases i with
  | mid i =>
    have he : 0 < c.ell P := h.1
    have hb : c.openTime * c.ell P < P 0 ∧ P 0 < c.closeTime * c.ell P := by
      rw [← axis_inner]
      exact ⟨(mul_le_mul_of_nonneg_right hi.1 he.le).trans_lt h.2.1,
        h.2.2.trans_le (mul_le_mul_of_nonneg_right hi.2 he.le)⟩
    refine (c.interior_output_iff ?_).mpr hb
    exact (mul_pos (by linarith only [c.output_times, rates p]) he).trans hb.1
  | _ => exact hi.elim
lemma stamp {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i) :
    (g.time i = L p ∨ g.time i * c.ell P ≤ P 0) ∧
    (g.time i = H p ∨ P 0 ≤ (g.time i + δ p) * c.ell P) := by
  cases i with
  | back => exact (he.not_ge h).elim
  | low =>
    refine ⟨.inl rfl, .inr ?_⟩
    rw [← axis_inner]
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ he.le)
    change g.cut 0 ≤ L p + _
    linarith only [g.first, rates p]
  | high =>
    refine ⟨.inr ?_, .inl rfl⟩
    rw [← axis_inner, time, ← g.last]
    exact h.2
  | mid i =>
    rw [← axis_inner]
    refine ⟨.inr h.2.1, .inr (h.2.2.trans (mul_le_mul_of_nonneg_right ?_ he.le))⟩
    change g.cut i.succ ≤ g.cut i.castSucc + _
    linarith only [g.small i]
lemma lag_of_cover {P : Plane} {i : g.Bin} (he : 0 < c.ell P)
    (h : P ∈ g.fan.cover i)
    (hl : L p * c.ell P ≤ P 0) (hh : P 0 ≤ H p * c.ell P) :
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ δ p * c.ell P := by
  unfold Frame.lag
  constructor
  · exact sub_nonneg.mpr ((g.stamp he h).1.elim (fun heq ↦ heq.symm ▸ hl) id)
  · rcases (g.stamp he h).2 with heq | hle
    · rw [heq]
      exact (sub_nonpos.mpr hh).trans
        (mul_nonneg (by linarith only [rates p]) he.le)
    · linarith only [hle]
end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Motion ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params}
def L' (p : Params) : ℝ := 1 - ρ p / 2
namespace Frame
variable (c : Frame p)
def Forward (n : ℕ) (P : Plane) : Prop :=
  -(ρ p / 100) - n * δ p ≤ c.lag (L' p) P
def Target (n : ℕ) (P : Plane) : Prop :=
  0.8 + n * δ p ≤ c.ell P ∧
  P 0 ≤ 1.2 - n * δ p ∧
  c.lag (H p) P ≤ -(n * δ p)
def Anchor (P : Plane) : Prop :=
  c.Iy.interior P ∨ p.M ^ 10 * ‖P‖ ≤ 1
def Letter (P : Plane) : Prop :=
  c.Ix.interior P ∨ p.Z * ‖P‖ ≤ 1
lemma tiny {P : Plane} {ε : ℝ} (h : p.M ^ 4 * ‖P‖ ≤ ε) :
    |P 0| ≤ ε ∧ |c.ell P| ≤ ε ∧ ∀ t : ℝ, |t| ≤ 2 → |c.lag t P| ≤ ε := by
  have hM : 1 ≤ p.M := by linarith only [M_large p]
  refine ⟨le_trans (PiLp.norm_apply_le P 0) (le_trans ?_ h),
    (c.abs_ell_le _).trans (le_trans ?_ h),
    fun t ht ↦ (c.abs_lag_le ht _).trans h⟩
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) (by positivity)
private lemma tiny_anchor {P : Plane} (h : p.M ^ 10 * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ ρ p / 100 := by
  have hM : 1000 ≤ p.M := M_large p
  have hq : (0 : ℝ) < p.q := by exact_mod_cast (lt_of_lt_of_le (by decide) p.q_lower)
  unfold ρ
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    p.M ^ 4 * ‖P‖ * ((p.q : ℝ) * 100) = (100 * (p.q : ℝ) * p.M ^ 4) * ‖P‖ := by ring
    _ ≤ p.M ^ 10 * ‖P‖ := by
      gcongr
      have h1 : 100 * (p.q : ℝ) ≤ p.M := by linarith [p.M_lower]
      have h2 : p.M ≤ p.M ^ 6 := le_self_pow₀ (by linarith) (by decide)
      calc 100 * (p.q : ℝ) * p.M ^ 4 ≤ p.M ^ 6 * p.M ^ 4 := by gcongr; exact h1.trans h2
        _ = p.M ^ 10 := by ring
    _ ≤ 1 := h
lemma tiny_letter {P : Plane} (h : p.Z * ‖P‖ ≤ 1) :
    p.M ^ 4 * ‖P‖ ≤ δ p := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hqB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hBm : (p.B : ℝ) ≤ p.m := by
    exact_mod_cast (le_self_pow₀ (le_trans (by decide) (p.q_lower.trans p.B_lower))
      (by decide : 500 ≠ 0)).trans p.m_lower
  have hM : 1000 ≤ p.M := M_large p
  have hBpos : (0 : ℝ) < p.B := by linarith
  have hmpos : (0 : ℝ) < p.m := by linarith
  unfold δ Params.a Params.k
  push_cast
  rw [show 1 / (10 * (p.q : ℝ) * (4 * (p.m : ℝ) * (p.B : ℝ))) / 100 =
    1 / (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)) by ring, le_div_iff₀ (by positivity)]
  calc
    p.M ^ 4 * ‖P‖ * (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ))
        = (4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ) * p.M ^ 4) * ‖P‖ := by ring
    _ ≤ p.Z * ‖P‖ := by
      gcongr
      unfold Params.Z
      rw [mul_pow]
      have h1 : 4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ) ≤ (p.m : ℝ) ^ 4 := by
        have h4 : (4000 : ℝ) ≤ p.m := by linarith
        have hqm : (p.q : ℝ) ≤ p.m := by linarith
        calc 4000 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ)
            ≤ (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) := by gcongr
          _ = (p.m : ℝ) ^ 4 := by ring
      have h2 : (p.m : ℝ) ^ 4 ≤ (p.m : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
      have h3 : p.M ^ 4 ≤ p.M ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
      exact mul_le_mul (h1.trans h2) h3 (pow_nonneg (by linarith) _) (pow_nonneg hmpos.le _)
    _ ≤ 1 := h
lemma anchor_forward {P : Plane} (hy : c.Anchor P) : c.Forward 0 P := by
  have hr := (rates p).1
  have hl : 0 < L' p ∧ L' p ≤ 1 := by
    unfold L'
    constructor <;> linarith only [rates p]
  simp only [Forward, Nat.cast_zero, zero_mul, sub_zero]
  rcases hy with hy | hy
  ·
    have hl' : L' p * (1 + ρ p ^ 2) ≤ 1 := by
      unfold L'
      have := mul_le_mul_of_nonneg_left (rates p).2.1 hr.le
      linarith only [this, pow_nonneg hr.le 3, hr]
    unfold lag
    have := mul_le_mul_of_nonneg_left (c.ell_anchor hy).2 hl.1.le
    linarith only [this, mul_le_mul_of_nonneg_right hl' hy.1.le, hr]
  · exact neg_le_of_abs_le ((c.tiny (tiny_anchor hy)).2.2 _ (by rw [abs_of_pos hl.1]; linarith))
lemma anchor_interior {P : Plane} (hy : c.Anchor P) (ht : c.Target 0 P) :
    c.Iy.interior P := by
  rcases hy with hy | hy
  · exact hy
  · have he := le_of_abs_le (c.tiny (tiny_anchor hy)).2.1
    have hlow : 0.8 ≤ c.ell P := by simpa using ht.1
    linarith only [hlow, he, rates p]
lemma endpoint_target {P : Plane} (hs : P 0 ∈ Set.Icc 0.9 1.1) (hw : c.Iw.interior P) :
    c.Target (2 * p.k) P := by
  have he : 0.85 ≤ c.ell P := by
    apply le_trans _ (c.ell_output hw)
    refine le_trans (b := (0.99 : ℝ) * 0.9) (by norm_num) ?_
    exact mul_le_mul (by linarith only [rates p]) hs.1 (by norm_num) (by linarith only [rates p])
  have herr := (cum_slack p le_rfl).2
  refine ⟨by linarith only [he, herr, rates p], by linarith only [hs.2, herr, rates p], ?_⟩
  have hm := ((c.interior_output_iff hw.1).mp hw).2
  have hgap : ρ p / 2 ≤ H p - c.closeTime := by linarith only [c.output_times, rates p]
  have hr := (rates p).1
  have h := mul_le_mul hgap he (by norm_num) (by linarith only [hgap, hr])
  unfold lag
  linarith only [hm, h, hr, herr]
lemma letter_geometry {Q : Plane} (hq : c.Letter Q) :
    -δ p ≤ Q 0 ∧ c.ell Q ≤ δ p ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 2,
      -δ p ≤ c.lag t Q ∧
      (Q 0 ≤ p.a / 4 → c.lag t Q ≤ p.a / 2) ∧
      (4 * p.b ≤ Q 0 → 4 * p.b ≤ c.lag t Q) := by
  rcases hq with hx | hx
  · have ⟨hlo, hhi⟩ := c.ell_bit hx
    have hd : 0 < δ p := by linarith only [rates p]
    have hs := hx.1
    refine ⟨(neg_nonpos.mpr hd.le).trans hs.le, hhi.trans hd.le, fun t ht ↦ ?_⟩
    have hlow : Q 0 ≤ c.lag t Q := by
      unfold lag
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hhi]
    refine ⟨(neg_nonpos.mpr hd.le).trans (hs.le.trans hlow), fun h ↦ ?_, fun h ↦ h.trans hlow⟩
    unfold lag
    have h1 : ρ p ^ 2 ≤ 1 / 2 := by nlinarith only [(rates p).1, (rates p).2.1]
    linarith only [hlo, h, mul_le_mul_of_nonneg_right h1 hs.le,
      mul_le_mul_of_nonpos_right ht.2 hhi]
  · obtain ⟨hs, he, ht⟩ := c.tiny (tiny_letter hx)
    refine ⟨neg_le_of_abs_le hs, le_of_abs_le he, fun t ht' ↦ ?_⟩
    specialize ht t (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
    refine ⟨neg_le_of_abs_le ht, fun _ ↦
      (le_of_abs_le ht).trans (by linarith only [rates p]), fun h ↦ ?_⟩
    linarith only [le_of_abs_le hs, h, rates p]
lemma step {P Q : Plane} (hq : c.Letter Q) {n : ℕ} :
    (c.Forward n P → c.Forward (n + 1) (Q + P)) ∧
    (c.Target (n + 1) (Q + P) → c.Target n P) := by
  obtain ⟨hs, he, hlag⟩ := c.letter_geometry hq
  unfold Forward Target
  rw [c.lag_add, c.ell_add, c.lag_add]
  push_cast
  constructor
  · have hl : L' p ∈ Set.Icc (0 : ℝ) 2 := by
      unfold L'; constructor <;> linarith only [rates p]
    intro hf
    linarith only [(hlag _ hl).1, hf]
  · have hh : H p ∈ Set.Icc (0 : ℝ) 2 := by constructor <;> linarith only [rates p]
    rintro ⟨hte, hts, htl⟩
    change Q 0 + P 0 ≤ _ at hts
    exact ⟨by linarith only [he, hte], by linarith only [hs, hts],
      by linarith only [htl, (hlag _ hh).1]⟩
lemma pin {P : Plane} {n : ℕ} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
      L p * c.ell P ≤ P 0 ∧ P 0 ≤ H p * c.ell P := by
  obtain ⟨he, hs, hlag⟩ := ht
  have herr := cum_slack p hn
  have he' : 0.8 ≤ c.ell P := by linarith only [he, herr.1]
  have hl : L p * c.ell P ≤ P 0 := by
    have hr := (rates p).1
    unfold L
    unfold Forward lag L' at hf
    linarith only [mul_le_mul_of_nonneg_left he' hr.le, hf, herr.2, hr]
  have he'' : 0.99 * c.ell P ≤ P 0 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [rates p]) (by linarith only [he'])) hl
  unfold lag at hlag
  exact ⟨⟨he', by linarith only [he'', hs, herr.1]⟩, hl, by linarith only [hlag, herr.1]⟩
end Frame
namespace Grid
variable {c : Frame p} (g : Grid c)
lemma anchor_time {P : Plane} {i : g.Bin}
    (hy : c.Anchor P) (ht : c.Target 0 P) (hi : P ∈ g.fan.cover i) :
    g.time i ≤ 1 := by
  obtain ⟨⟨he, -⟩, hl, hh⟩ := c.pin (by omega) (c.anchor_forward hy) ht
  have he' : 0 < c.ell P := by linarith only [he]
  have hlag := (g.lag_of_cover he' hi hl hh).1
  apply (mul_le_mul_iff_left₀ he').mp
  rw [one_mul]
  exact (sub_nonneg.mp hlag).trans (c.ell_anchor (c.anchor_interior hy ht)).1
lemma tracked {P : Plane} {n : ℕ} {i : g.Bin} (hn : n ≤ 2 * p.k)
    (hf : c.Forward n P) (ht : c.Target n P) (hi : P ∈ g.fan.cover i) :
    (0.8 ≤ c.ell P ∧ c.ell P ≤ 2) ∧
    0 ≤ c.lag (g.time i) P ∧ c.lag (g.time i) P ≤ p.a / 10 := by
  obtain ⟨he, hl, hh⟩ := c.pin hn hf ht
  have e := g.lag_of_cover (by linarith only [he.1]) hi hl hh
  refine ⟨he, e.1, e.2.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left he.2 (show 0 ≤ δ p by linarith only [rates p]), rates p]
lemma speed {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  have hp := (g.tracked hn.le hf ((c.step hq).2 ht) hj).2
  have hr := g.tracked hn ((c.step hq).1 hf) ht hi
  have htime : g.time j ∈ Set.Icc (0 : ℝ) 2 := by
    constructor <;> linarith only [g.time_bounds j, rates p]
  have hl := ((c.letter_geometry hq).2.2 _ htime).2
  have hid := c.lag_sep (g.time j) (g.time i) (Q + P)
  rw [c.lag_add] at hid
  have he : 0 < c.ell (Q + P) := by linarith only [hr.1.1]
  constructor
  · intro hs
    apply (mul_lt_mul_iff_left₀ he).mp
    have ha := (rates p).2.2.1
    linarith only [hid, hl.1 hs, hp.2, hr.2.1, ha, mul_le_mul_of_nonneg_left hr.1.1 ha.le]
  · intro hs
    apply (mul_le_mul_iff_left₀ he).mp
    have hb : 0 ≤ p.b := by linarith only [rates p]
    linarith only [hid, hl.2 hs, hp.1, hr.2.2, rates p, mul_le_mul_of_nonneg_left hr.1.2 hb]
end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Peel ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params} {c : Frame p} (g : Grid c)
lemma Grid.control_fast {src dst : g.Bin} {P Q : Plane}
    (hs : P ∈ g.fan.cover src) (hd : P + Q ∈ g.fan.cover dst)
    (h : p.a ≤ g.time dst - g.time src) (he : 0 < c.ell (P + Q)) :
    p.a / 2 * c.ell (P + Q) ≤ p.M ^ 4 * ‖Q‖ := by
  have ha := (rates p).2.2.1
  by_cases hp : 0 < c.ell P
  · let t := g.time src + δ p
    have hSrc : c.lag t P ≤ 0 :=
      sub_nonpos.mpr ((g.stamp hp hs).2.resolve_left
        (by linarith only [h, ha, g.time_bounds dst]))
    have hDst : 0 ≤ c.lag (g.time dst) (P + Q) :=
      sub_nonneg.mpr ((g.stamp he hd).1.resolve_left
        (by linarith only [h, ha, g.time_bounds src]))
    have ht : |t| ≤ 2 := by
      dsimp [t]
      rw [abs_le]
      constructor <;> linarith only [g.time_bounds src, rates p]
    calc
      _ ≤ (g.time dst - t) * c.ell (P + Q) :=
        mul_le_mul_of_nonneg_right (by dsimp [t]; linarith only [h, rates p]) he.le
      _ ≤ c.lag t (P + Q) := by
        rw [c.lag_sep t (g.time dst)]
        linarith only [hDst]
      _ ≤ c.lag t Q := by rw [c.lag_add]; linarith only [hSrc]
      _ ≤ _ := le_of_abs_le (c.abs_lag_le ht _)
  · calc
      _ ≤ c.ell (P + Q) := mul_le_of_le_one_left he.le (by linarith only [rates p])
      _ ≤ c.ell Q := by rw [c.ell_add]; linarith only [hp]
      _ ≤ p.M ^ 3 * ‖Q‖ := le_of_abs_le (c.abs_ell_le Q)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith only [M_large p]) (by decide)) (norm_nonneg _)
def Frame.h (c : Frame p) (P : Plane) : ℝ := max (10 * c.ell P) 0
variable {u : Plane → ℝ}
private lemma Frame.h_wall (c : Frame p) (P : Plane) :
    c.h P ≤ p.Z * ‖P‖ := by
  have he := le_of_abs_le (c.abs_ell_le P)
  have hM : 1000 ≤ p.M := M_large p
  have hm : (1000000 : ℝ) ≤ p.m := by
    exact_mod_cast (p.q_lower.trans p.B_lower).trans
      ((le_self_pow₀ (le_trans (by decide) (p.q_lower.trans p.B_lower))
        (by decide : 500 ≠ 0)).trans p.m_lower)
  apply max_le
  · calc
      10 * c.ell P ≤ 10 * (p.M ^ 3 * ‖P‖) := by gcongr
      _ = (10 * p.M ^ 3) * ‖P‖ := by ring
      _ ≤ p.Z * ‖P‖ := by
        gcongr
        unfold Params.Z
        rw [mul_pow]
        have h1 : (10 : ℝ) ≤ (p.m : ℝ) ^ 60 :=
          (by linarith : (10 : ℝ) ≤ p.m).trans (le_self_pow₀ (by linarith) (by decide))
        have h2 : p.M ^ 3 ≤ p.M ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
        exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg _) _)
  · unfold Params.Z; positivity
private lemma Frame.pay (c : Frame p)
    (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P)
    (Q : Plane) :
    (20 / p.a * p.M ^ 4) * ‖Q‖ ≤ max (u Q) (p.V * Q 0) := by
  have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
  have hqB : (p.q : ℝ) ≤ p.B := by exact_mod_cast p.B_lower
  have hBm : (p.B : ℝ) ≤ p.m := by
    exact_mod_cast (le_self_pow₀ (le_trans (by decide) (p.q_lower.trans p.B_lower))
      (by decide : 500 ≠ 0)).trans p.m_lower
  have hM : 1000 ≤ p.M := M_large p
  have hbase : 20 / p.a ≤ (p.m : ℝ) ^ 4 := by
    unfold Params.a Params.k
    push_cast
    rw [div_div_eq_mul_div, div_one]
    have h800 : (800 : ℝ) ≤ p.m := by linarith
    have hqm : (p.q : ℝ) ≤ p.m := by linarith
    calc 20 * (10 * (p.q : ℝ) * (4 * (p.m : ℝ) * (p.B : ℝ)))
        = 800 * (p.q : ℝ) * (p.m : ℝ) * (p.B : ℝ) := by ring
      _ ≤ (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) * (p.m : ℝ) := by gcongr
      _ = (p.m : ℝ) ^ 4 := by ring
  by_cases h : c.Ix.interior Q
  · apply le_max_of_le_right
    calc
      _ ≤ (20 / p.a * p.M ^ 4) * ((1 + p.M) * Q 0) :=
        mul_le_mul_of_nonneg_left (c.norm_bit h)
          (mul_nonneg (div_nonneg (by norm_num) (rates p).2.2.1.le) (by positivity))
      _ = (20 / p.a * (p.M ^ 4 * (1 + p.M))) * Q 0 := by ring
      _ ≤ p.V * Q 0 := by
        have hQ : 0 ≤ Q 0 := h.1.le
        gcongr
        unfold Params.V
        rw [mul_pow]
        have h1 : (p.m : ℝ) ^ 4 ≤ (p.m : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : p.M ^ 4 * (1 + p.M) ≤ p.M ^ 40 := by
          calc p.M ^ 4 * (1 + p.M) ≤ p.M ^ 4 * p.M ^ 2 := by gcongr; nlinarith
            _ = p.M ^ 6 := by ring
            _ ≤ p.M ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
        exact mul_le_mul (hbase.trans h1) h2
          (mul_nonneg (pow_nonneg (by linarith) _) (by linarith)) (pow_nonneg (Nat.cast_nonneg _) _)
  · apply le_max_of_le_left
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (wx Q h)
    unfold Params.Z
    rw [mul_pow]
    have h1 : (p.m : ℝ) ^ 4 ≤ (p.m : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : p.M ^ 4 ≤ p.M ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    exact mul_le_mul (hbase.trans h1) h2
      (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg _) _)
theorem Grid.peel
    (hu : ∀ P, 0 ≤ u P) (wx : ∀ P, ¬ c.Ix.interior P → p.Z * ‖P‖ ≤ u P) :
    PeelGeom p u g.fan.inside g.time g.ends c.h where
  nonneg _ := le_max_right _ _
  add P Q := by
    unfold Frame.h
    rw [c.ell_add, mul_add]
    exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  wall := c.h_wall
  letter P := by
    by_cases h : c.Ix.interior P
    · exact max_le ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.ell_bit h).2).trans (hu P))
        (hu P)
    · exact (c.h_wall P).trans (wx P h)
  read i hi P hp := by
    have hw := g.end_inside hi hp
    have h := c.ell_output hw
    apply le_max_of_le_left
    linarith only [h, mul_le_mul_of_nonneg_right
      (show 1 / 10 ≤ 1 - 2 * ρ p by linarith only [rates p]) hw.1.le]
  slow src dst fast P Q hs hd := by
    have h0 := le_max_of_le_left (c := p.V * Q 0) (hu Q)
    refine max_le ?_ h0
    by_cases he : 0 < c.ell (P + Q)
    · refine le_trans ?_ (c.pay wx Q)
      rw [mul_assoc, div_mul_eq_mul_div]
      apply (le_div_iff₀ (rates p).2.2.1).mpr
      have cover := g.fan.inside_subset_cover
      linarith only [g.control_fast (cover _ hs) (cover _ hd) fast he]
    · linarith only [he, h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Transfer ===
section
section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
variable {p : Params}
namespace Frame
variable (c : Frame p)
private def Testable (P : Momentum) (f : Plane → Prop) : Prop :=
  ∀ᶠ x in P.rigid, f x → ∀ᶠ y in P.rigid, f y
private lemma testable {P : Momentum} {f : Plane → Prop} {r : Prop}
    (h : ∀ᶠ x in P.rigid, f x ↔ r) :
    Testable P f :=
  h.mono fun _ hx hx' ↦ h.mono fun _ hy ↦ hy.mpr (hx.mp hx')
private lemma test_forward (P : Momentum) (n : ℕ) : Testable P (c.Forward n) := by
  unfold Forward
  simp only [← c.lag_inner]
  exact testable (P.eventually_inner_ge_iff ..)
private lemma Testable.and {P : Momentum} {f g : Plane → Prop}
    (hf : Testable P f) (hg : Testable P g) : Testable P (fun x ↦ f x ∧ g x) :=
  (Eventually.and hf hg).mono fun _ h hx ↦ (h.1 hx.1).and (h.2 hx.2)
private lemma test_target (P : Momentum) (n : ℕ) : Testable P (c.Target n) := by
  unfold Target ell
  simp only [← axis_inner, ← c.lag_inner]
  exact (testable (P.eventually_inner_ge_iff ..)).and
    ((testable (P.eventually_inner_le_iff ..)).and (testable (P.eventually_inner_le_iff ..)))
private lemma step_rigid {n : ℕ} {P Q R : Momentum} (h : Q.SumsTo P R)
    (hq : ∀ᶠ y in Q.rigid, c.Letter y) :
    ((∀ᶠ x in P.rigid, c.Forward n x) → ∀ᶠ z in R.rigid, c.Forward (n + 1) z) ∧
    ((∀ᶠ z in R.rigid, c.Target (n + 1) z) → ∀ᶠ x in P.rigid, c.Target n x) := by
  constructor
  · intro hf
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq hf (c.test_forward _ (n + 1))
    exact hz ((c.step hy).1 hx)
  · intro ht
    obtain ⟨y, x, hy, hx, hz⟩ := h.realize hq (c.test_target _ n) ht
    exact hx ((c.step hy).2 hz)
end Frame
namespace Grid
variable {c : Frame p} (g : Grid c)
structure Fits (s : Tag.Scene g.Bin) : Prop where
  time : s.time = g.time
  ends : s.ends = g.ends
  anchor {P} (h : P ∈ s.anchor) : ∀ᶠ x in P.rigid, c.Anchor x
  letter {P} (h : P ∈ s.letter) : ∀ᶠ x in P.rigid, c.Letter x
  cone {i P} (h : P ∈ s.cone i) : ∀ᶠ x in P.rigid, x ∈ g.fan.cover i
  safe {i P} (h : P ∈ s.safe i) : ∀ᶠ x in P.rigid, x ∈ g.fan.inside i ∨ p.Z * ‖x‖ ≤ 1
  endpoint {P} (h : P ∈ s.endpoint) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ c.Iw.interior x
  rest {P} (h : P ∈ s.rest) :
    ∀ᶠ x in P.rigid, x 0 ∈ Set.Icc 0.9 1.1 ∧ ¬ c.Iw.interior x
variable {g} {s : Tag.Scene g.Bin}
private lemma endpoint_bin (h : g.Fits s) {P : Momentum} {i : g.Bin}
    (he : P ∈ s.endpoint) (hi : P ∈ s.cone i) : i ∈ g.ends := by
  obtain ⟨x, ⟨-, hx⟩, hx'⟩ := ((h.endpoint he).and (h.cone hi)).exists
  exact g.end_of_cover hx' hx
private lemma slack_mono (p : Params) {n m : ℕ} (h : n ≤ m) : n * δ p ≤ m * δ p :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [rates p])
theorem speed_scene (h : g.Fits s) :
    Nonempty (Tag.Speed p s) := by
  exact ⟨{
    forward n := {P | ∀ᶠ x in P.rigid, c.Forward n x}
    target n := {P | ∀ᶠ x in P.rigid, c.Target n x}
    forward_mono := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Forward at hx ⊢
      linarith only [slack_mono p hnm, hx]
    target_anti := by
      intro n m hnm P hp
      refine Eventually.mono hp fun x hx ↦ ?_
      unfold Frame.Target at hx ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith only [slack_mono p hnm, hx]
    anchor_forward := fun _ hp ↦ (h.anchor hp).mono fun _ ↦ c.anchor_forward
    endpoint_target := fun _ hp ↦ (h.endpoint hp).mono fun _ hx ↦ c.endpoint_target hx.1 hx.2
    step := fun _ ha hq ↦ c.step_rigid ha (h.letter hq)
    speed := by
      intro n i j P Q R hn ha hq hp hr hj hi
      have hlow := Q.eventually_inner_le_iff (EuclideanSpace.single 0 1) (p.a / 4)
      have hhigh := Q.eventually_inner_ge_iff (EuclideanSpace.single 0 1) (4 * p.b)
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
        at hlow hhigh
      obtain ⟨y, x, ⟨hy, hyl, hyh⟩, ⟨hx, hx'⟩, hz, hz'⟩ := ha.realize
        ((h.letter hq).and (hlow.and hhigh))
        (Eventually.and hp (h.cone hj))
        (Eventually.and hr (h.cone hi))
      have hs := g.speed hn hy hx hz hx' hz'
      rw [h.time]
      exact ⟨fun hl ↦ hs.1 (hyl.mpr hl), fun hh ↦ hs.2 (hyh.mpr hh)⟩
    gap := by
      intro i j P R hp ht hr hj hi
      obtain ⟨x, hx, hxt, hx'⟩ := ((h.anchor hp).and (Eventually.and ht (h.cone hj))).exists
      rw [h.time, two_k_mul_a]
      linarith only [(rates p).1, g.anchor_time hx hxt hx', g.end_time_ge (endpoint_bin h hr hi)]
    unique := by
      intro i j P ht hi hj
      obtain ⟨x, hxt, hxi, hxj⟩ := (Eventually.and ht ((h.safe hi).and (h.cone hj))).exists
      rcases hxi with hxi | he
      · exact g.fan.unique hxi hxj
      · have hl : 0.8 ≤ c.ell x := by simpa using hxt.1
        linarith only [rates p, hl, le_of_abs_le (c.tiny (Frame.tiny_letter he)).2.1]
    mem_ends := by rw [h.ends]; exact fun he hi ↦ endpoint_bin h he hi
    not_safe := by
      rw [h.ends]
      intro i P hr hi hp
      obtain ⟨x, ⟨hs, hw⟩, hxi⟩ := ((h.rest hr).and (h.safe hp)).exists
      rcases hxi with hxi | he
      · exact hw (g.end_inside hi hxi)
      · linarith only [rates p, hs.1, le_of_abs_le (c.tiny (Frame.tiny_letter he)).1]
  }⟩
end Grid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
structure Pitch (p : Params) where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
  Ux : Cell
  Uy : Cell
  wx : ∀ P, ¬ Ix.interior P → p.Z * ‖P‖ ≤ Ux.support P
  wy : ∀ P, ¬ Iy.interior P → p.M ^ 10 * ‖P‖ ≤ Uy.support P
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Scene ===
section
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
open Fan (Bin)
variable {p : Params}
def scene (j : Pitch p) {n} (fan : Fan n)
    (time : Bin n → ℝ) (ends : Finset (Bin n)) (walls : Bin n → Cell) :
    Tag.Scene (Bin n) where
  time := time
  ends := ends
  cone i := {P | ∀ v ∈ fan.sides i, 0 ≤ P.coord v}
  safe i := {P | ∀ᶠ x in P.rigid, (walls i).support x ≤ 3 / 4}
  anchor := {P | ∀ᶠ x in P.rigid, j.Uy.support x ≤ 3 / 4}
  letter := {P | ∀ᶠ x in P.rigid, j.Ux.support x ≤ 3 / 4}
  endpoint := {P | j.Iw.Endpoint P}
  rest := {P | P.ClockHoriz ∧ ¬ j.Iw.Endpoint P}
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Theorem ===
section
section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
open Fan (Bin)
open Geometry
variable {p : Params}
private theorem or_tiny {D : ℝ} {U : Cell} {region : Plane → Prop} {P : Momentum}
    (wall : ∀ x, ¬ region x → D * ‖x‖ ≤ U.support x)
    (h : ∀ᶠ x in P.rigid, U.support x ≤ 3 / 4) :
    ∀ᶠ x in P.rigid, region x ∨ D * ‖x‖ ≤ 1 :=
  h.mono fun x hx ↦ or_iff_not_imp_left.mpr fun h' ↦
    (wall x h').trans (hx.trans (by norm_num))
theorem exists_geometry (j : Pitch p) :
    ∃ (n : ℕ) (fan : Fan n) (time : Bin n → ℝ) (ends : Finset (Bin n)),
      (Fintype.card (Bin n) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) ∧
      (∀ i j, time i - time j ≤ 4 / p.q) ∧
      (∃ h, PeelGeom p j.Ux.support fan.inside time ends h) ∧
      (∀ walls : Bin n → Cell,
        (∀ i P, P ∉ fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P) →
          Nonempty (Tag.Speed p (j.scene fan time ends walls))) := by
  let c : Frame p := ⟨j.Ix, j.Iy, j.Iw, j.triple⟩
  obtain ⟨g⟩ := c.exists_grid
  refine ⟨g.n, g.fan, g.time, g.ends, g.card_le, g.span,
    ⟨_, g.peel j.Ux.support_nonneg_apply j.wx⟩, fun walls hw ↦ ?_⟩
  apply Grid.speed_scene (g := g)
  exact {
    time := rfl
    ends := rfl
    anchor := or_tiny j.wy
    letter := or_tiny j.wx
    cone := by
      intro i P h
      simp only [g.fan.mem_cover_iff]
      apply (eventually_all_finite (g.fan.sides i).finite_toSet).mpr
      intro v hv
      exact (P.eventually_inner_ge_iff v 0).mono fun _ h' ↦ h'.mpr (h v hv)
    safe := fun {i} ↦ or_tiny (region := (· ∈ g.fan.inside i)) (hw i)
    endpoint := fun h ↦
      (j.Iw.stable_endpoint.eventually h).mono fun _ hx ↦ ClockSector.endpoint_of.mp hx
    rest := fun h ↦
      ((Momentum.stable_clockHoriz.and j.Iw.stable_endpoint.not).eventually h).mono
        fun _ hx ↦
          let hs := Momentum.clockHoriz_of.mp hx.1
          ⟨hs, fun hw ↦ hx.2 (ClockSector.endpoint_of.mpr ⟨hs, hw⟩)⟩
  }
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job ===
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
variable {K : Type} [Field K]
structure Job (p : Params) (γ : 𝓞 K) (E : Type) extends Pitch p where
  y : E → 𝓞 K
  bit : E → 𝓞 K
  pad : Fin p.B → E → 𝓞 K
  bit_idem : ∀ e, bit e * bit e = bit e
namespace Job
variable {p : Params} {γ : 𝓞 K} {E E' : Type} (j : Job p γ E)
def low (i : Fin p.B) (e : E) : 𝓞 K := γ * j.bit e + j.pad i e
def letter : Letter p.B → (E → 𝓞 K)
  | .bit => j.bit
  | .low i => j.low i
  | .pad i => j.pad i
def Held (T : View Plane E) : Prop :=
  T.center.HoldsOn j.Uy j.y ∧ ∀ l, T.center.HoldsOn j.Ux (j.letter l)
def Small (η : ℝ) : Prop :=
  (∀ e, WidthLE (j.y e) p.B) ∧
    ∀ (l : Letter p.B) e, WidthLE (j.letter l e) ((p.B : ℝ) ^ 3 + l.cost * η)
def widthGoal (p : Params) (η : ℝ) : ℝ :=
  ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200
def comap (f : E' → E) : Job p γ E' where
  toPitch := j.toPitch
  y := j.y ∘ f
  bit := j.bit ∘ f
  pad i := j.pad i ∘ f
  bit_idem _ := j.bit_idem _
@[simp]
theorem comap_letter (f : E' → E) (l : Letter p.B) :
    (j.comap f).letter l = j.letter l ∘ f := by
  cases l <;> rfl
variable {j} {η : ℝ} {T : View Plane E} {T' : View Plane E'}
theorem Small.comap (hj : j.Small η) (f : E' → E) : (j.comap f).Small η := by
  refine ⟨fun e => hj.1 _, fun l e => ?_⟩
  rw [comap_letter]
  exact hj.2 _ _
theorem Held.comap (hj : j.Held T) (f : E' → E) (hf : T.center.comap f ≤ T'.center) :
    (j.comap f).Held T' := by
  refine ⟨hj.1.pull hf, fun l => ?_⟩
  rw [comap_letter]
  exact (hj.2 l).pull hf
end Job
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobPeel ===
section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
variable {K : Type} [Field K] {p : Params} {γ : 𝓞 K} {E : Type}
def Peel (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime p.q)] (red : 𝓞 K →+* ZMod (p.q ^ N)) (U : View Plane E),
    T.center ≤ U.center →
    (∀ i, U.center.Holds !₂[p.V, 0] (j.pad i)) →
    U.Knows p.q (red ∘ r) (fun P => max (P 0) 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTag ===
section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}
def Tag (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (k : Type) [Field k] (A : SpectralAlgebra k p.m) (t : CoreTest K A E),
    t.Available T → t.red γ ≠ 0 →
    ∀ i : Fin p.B,
      (∀ P : Momentum, ↑(p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * p.b : ℝ) →
        A.Pass 1 (t.eval (j.low i)) P) →
      (∀ P, j.Iw.Endpoint P →
        A.Pass p.m (t.eval (fun e => γ ^ p.d * (j.bit e * j.y e) - r e)) P) ∧
      (∀ P : Momentum, P.ClockHoriz → ¬ j.Iw.Endpoint P →
        A.Pass p.m (t.eval r) P)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Sizing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open NumberField Primes Real
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
def D (C : ℕ) : ℕ := 100 * (C + 1)
structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c
  margin (d : Digit s) : Q.C + (log d.R) ^ C + log 2 ≤ (log d.R) ^ (D C)
private def slack (C m : ℕ) : ℕ := ⌈(log m) ^ (C + 5)⌉₊
private lemma pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / n.factorial ≤ exp x :=
  (Finset.single_le_sum (f := fun k => x ^ k / k.factorial)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
    (sum_le_exp_of_nonneg hx (n + 1))
private lemma slack_ok (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  let N := 500 * (C + 5)
  let K0 : ℝ := (2 * (sa.J : ℝ) ^ (C + 5)) ^ 500
  let L : ℝ := 1 + B₀ + Q.q + Q.C + 1 / Q.c + C + K0 * ((N + 1).factorial : ℝ)
  refine (Filter.eventually_ge_atTop ⌈exp L⌉₊).mono fun b hb m hm => ?_
  have hQC : 0 < Q.C := Q.C_pos
  have hQc : 0 < Q.c := Q.c_pos
  have hK0 : 0 ≤ K0 :=
    pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) 500
  have hL_ge : 1 ≤ L ∧ (B₀ : ℝ) ≤ L ∧ (Q.q : ℝ) ≤ L ∧ Q.C ≤ L ∧ 1 / Q.c ≤ L ∧
      (C : ℝ) ≤ L ∧ K0 * ((N + 1).factorial : ℝ) ≤ L := by
    have haux (a1 a2 a3 a4 a5 a6 a7 : ℝ) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
        (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) :
        let s := a1 + a2 + a3 + a4 + a5 + a6 + a7
        a1 ≤ s ∧ a2 ≤ s ∧ a3 ≤ s ∧ a4 ≤ s ∧ a5 ≤ s ∧ a6 ≤ s ∧ a7 ≤ s := by
      intro s; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    exact haux 1 B₀ Q.q Q.C (1 / Q.c) C (K0 * ((N + 1).factorial : ℝ))
      zero_le_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) hQC.le
      (by positivity) (Nat.cast_nonneg _) (mul_nonneg hK0 (Nat.cast_nonneg _))
  have hexp : exp L ≤ (b : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have hbpos : (0 : ℝ) < b := (exp_pos L).trans_le hexp
  have hlogb : L ≤ log b := by
    rw [← log_exp L]
    exact log_le_log (exp_pos L) hexp
  have hlogb1 : 1 ≤ log b := hL_ge.1.trans hlogb
  have hJ1 : (1 : ℝ) ≤ sa.J := by exact_mod_cast (le_trans (by decide) sa.J_large)
  have hlogm_eq : log m = (sa.J : ℝ) * log b := by rw [hm, Nat.cast_pow, log_pow]
  have hlogb_le_m : log b ≤ log m := by
    rw [hlogm_eq]
    exact le_mul_of_one_le_left (zero_le_one.trans hlogb1) hJ1
  have hlogm1 : 1 ≤ log m := hlogb1.trans hlogb_le_m
  have hs_lo : (log m) ^ (C + 5) ≤ (slack C m : ℝ) := Nat.le_ceil _
  have hlogm_le_s : log m ≤ (slack C m : ℝ) :=
    (le_self_pow₀ hlogm1 (by omega : C + 5 ≠ 0)).trans hs_lo
  have hL_le_s : L ≤ (slack C m : ℝ) := hlogb.trans (hlogb_le_m.trans hlogm_le_s)
  have hmpos : (0 : ℝ) < m := by rw [hm, Nat.cast_pow]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_le.mp (hL_ge.2.1.trans hL_le_s)
  · exact Nat.cast_le.mp (hL_ge.2.2.1.trans hL_le_s)
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    have hs_hi : (slack C m : ℝ) ≤ 2 * (log m) ^ (C + 5) := by
      have h1 : (1 : ℝ) ≤ (log m) ^ (C + 5) := one_le_pow₀ hlogm1
      have hlt : (slack C m : ℝ) < (log m) ^ (C + 5) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow : (slack C m : ℝ) ^ 500 ≤ K0 * (log b) ^ N := by
      calc (slack C m : ℝ) ^ 500 ≤ (2 * (log m) ^ (C + 5)) ^ 500 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hs_hi 500
        _ = (2 * ((sa.J : ℝ) ^ (C + 5) * (log b) ^ (C + 5))) ^ 500 := by
            rw [hlogm_eq, mul_pow (sa.J : ℝ)]
        _ = K0 * (log b) ^ N := by
            dsimp [K0, N]
            rw [← mul_assoc, mul_pow, ← pow_mul, mul_comm (C + 5) 500]
    have hfact_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfact := (div_le_iff₀ hfact_pos).mp (pow_div_fact_le_exp (by linarith : 0 ≤ log b) (N + 1))
    rw [exp_log hbpos] at hfact
    refine hpow.trans (le_of_mul_le_mul_right ?_ hfact_pos)
    calc K0 * (log b) ^ N * ((N + 1).factorial : ℝ)
        = (K0 * ((N + 1).factorial : ℝ)) * (log b) ^ N := by ring
      _ ≤ log b * (log b) ^ N := by
          gcongr
          exact hL_ge.2.2.2.2.2.2.trans hlogb
      _ = (log b) ^ (N + 1) := by rw [pow_succ']
      _ ≤ (b : ℝ) * ((N + 1).factorial : ℝ) := hfact
  · rw [← exp_log hmpos]
    exact exp_le_exp.mpr hlogm_le_s
  · calc (m : ℝ) ^ C = (exp (log m)) ^ C := by rw [exp_log hmpos]
      _ = exp ((C : ℝ) * log m) := (exp_nat_mul _ _).symm
      _ ≤ exp (slack C m) := by
          apply exp_le_exp.mpr
          have hC_le : (C : ℝ) ≤ log m := hL_ge.2.2.2.2.2.1.trans (hlogb.trans hlogb_le_m)
          calc (C : ℝ) * log m ≤ log m * log m := by gcongr
            _ = (log m) ^ 2 := (sq _).symm
            _ ≤ (log m) ^ (C + 5) := pow_le_pow_right₀ hlogm1 (by omega)
            _ ≤ (slack C m : ℝ) := hs_lo
  · exact (pow_le_pow_right₀ hlogm1 (by omega)).trans hs_lo
  · exact hL_ge.2.2.2.1.trans hL_le_s
  · have hspos : (0 : ℝ) < slack C m := by linarith [hL_ge.1.trans hL_le_s]
    have h1 : 1 / Q.c ≤ (slack C m : ℝ) := hL_ge.2.2.2.2.1.trans hL_le_s
    rw [div_le_iff₀ hspos]
    have := (div_le_iff₀ hQc).mp h1
    linarith
private lemma margin_ok (c : ℝ) (C : ℕ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ R : ℝ, (1 + log m) ^ 20 ≤ R →
      c + (log R) ^ C + log 2 ≤ (log R) ^ (D C) := by
  let M : ℝ := max 1 (c + log 2 + 1)
  refine (Filter.eventually_ge_atTop (exp (exp M))).mono fun m hm R hR => ?_
  have hexpM : exp M ≤ log m := by
    rw [← log_exp (exp M)]
    exact log_le_log (exp_pos _) hm
  have h1 : 1 ≤ exp M := one_le_exp (le_trans zero_le_one (le_max_left _ _))
  have hR' : exp M ≤ R := calc
    exp M ≤ 1 + log m := by linarith
    _ ≤ (1 + log m) ^ 20 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ R := hR
  have hx : M ≤ log R := by
    rw [← log_exp M]
    exact log_le_log (exp_pos _) hR'
  have hx1 : 1 ≤ log R := (le_max_left _ _).trans hx
  have hxc : c + log 2 + 1 ≤ log R := (le_max_right _ _).trans hx
  have hpow : (log R) ^ (C + 1) ≤ (log R) ^ (D C) :=
    pow_le_pow_right₀ hx1 (by unfold D; omega)
  have h1c : 1 ≤ (log R) ^ C := one_le_pow₀ hx1
  calc
    c + (log R) ^ C + log 2 ≤ (log R - 1) * 1 + (log R) ^ C := by linarith
    _ ≤ (log R - 1) * (log R) ^ C + (log R) ^ C := by gcongr
    _ = (log R) ^ (C + 1) := by rw [pow_succ']; ring
    _ ≤ (log R) ^ (D C) := hpow
lemma eventually_size (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C B₀ : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ sz : Size Q s C, B₀ ≤ sz.B := by
  filter_upwards [Scale.tendsto_b.eventually (slack_ok Q sa C B₀),
    Scale.tendsto_m_real.eventually (margin_ok Q.C C)] with s h mar
  obtain ⟨hle, hq', hb, hm, hp, hw, hC, hc⟩ := h s.m s.m_eq
  exact ⟨⟨slack C s.m, hq, hq', hb, hm, hp, hw, hC, hc,
    fun d => mar d.R d.R_lower⟩, hle⟩
namespace Size
variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)
section
variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)
def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le
lemma depth_le (d : Digit s) (hd : ¬ d.low) :
    ((sz.params lo hi)).r * ((sz.params lo hi)).d ≤ d.j := by
  have hj : s.N ≤ 2 * d.j := le_of_not_gt hd
  have h : 2 * (((sz.params lo hi)).r * ((sz.params lo hi)).d) ≤ s.m * s.b ^ 2 := by
    dsimp only [Params.d, Params.r, params]
    have hB : 4 ≤ sz.B := le_trans (by decide) (sz.q_large.trans sz.q_le)
    have hB1 : 1 ≤ sz.B := le_trans (by decide) hB
    have hpow : 4 * sz.B ^ 401 ≤ s.b ^ 2 := by
      have h1 : sz.B ^ 400 ≤ s.b := (Nat.pow_le_pow_right hB1 (by omega)).trans sz.B_small
      have h2 : 4 * sz.B ≤ s.b := calc
        4 * sz.B ≤ sz.B * sz.B := Nat.mul_le_mul_right _ hB
        _ = sz.B ^ 2 := (sq _).symm
        _ ≤ sz.B ^ 500 := Nat.pow_le_pow_right hB1 (by omega)
        _ ≤ s.b := sz.B_small
      calc 4 * sz.B ^ 401 = (4 * sz.B) * sz.B ^ 400 := by
            rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
        _ ≤ s.b * s.b := Nat.mul_le_mul h2 h1
        _ = s.b ^ 2 := (sq _).symm
    have hmul : 2 * (sz.B ^ 400 * (2 * s.m * sz.B)) = s.m * (4 * sz.B ^ 401) := by
      rw [pow_succ]
      let t := sz.B ^ 400
      change 2 * (t * (2 * s.m * sz.B)) = s.m * (4 * (t * sz.B))
      ring
    exact hmul.le.trans (Nat.mul_le_mul_left s.m hpow)
  exact Nat.le_of_mul_le_mul_left (h.trans hj) (by decide)
lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ ((sz.params lo hi)).B ^ 3) :
    nw * (n * (nb * ((sz.params lo hi)).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  have hB : (1000000 : ℝ) ≤ sz.B := by exact_mod_cast (sz.q_large.trans sz.q_le)
  have hnw : (nw : ℝ) ≤ exp sz.B := (by exact_mod_cast hw : (nw : ℝ) ≤ (s.m : ℝ) ^ C).trans sz.poly_le
  have hB3 : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
    have h4 := pow_div_fact_le_exp (Nat.cast_nonneg sz.B) 4
    have h24 : (4 : ℕ).factorial = 24 := by decide
    rw [h24] at h4
    push_cast at h4
    have : (sz.B : ℝ) ^ 3 ≤ (sz.B : ℝ) ^ 4 / 24 := by
      rw [le_div_iff₀ (by norm_num), show (sz.B : ℝ) ^ 4 = (sz.B : ℝ) ^ 3 * (sz.B : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
    exact this.trans h4
  have hnb : (nb : ℝ) ≤ exp sz.B := (by exact_mod_cast hb : (nb : ℝ) ≤ (sz.B : ℝ) ^ 3).trans hB3
  have hR : d.R ≤ exp (100 * sz.B) := calc
    d.R ≤ (s.m : ℝ) ^ 100 := d.R_upper
    _ ≤ (exp sz.B) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) sz.m_le 100
    _ = exp (100 * sz.B) := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (exp_pos _) d.R_pos, one_mul]
  calc
    (nw : ℝ) * (nb : ℝ) * d.R ≤ exp sz.B * exp sz.B * exp (100 * sz.B) := by
      have hR0 := d.R_pos.le
      exact mul_le_mul (mul_le_mul hnw hnb (Nat.cast_nonneg _) (exp_pos _).le) hR hR0 (by positivity)
    _ = exp (102 * sz.B) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp ((sz.B : ℝ) ^ 40) := by
      apply exp_le_exp.mpr
      have h2 : (sz.B : ℝ) ^ 2 ≤ (sz.B : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
lemma width_packet (j : ℕ) :
    j * Q.c - ((sz.params lo hi)).d * (((sz.params lo hi)).r * Q.c) + (((sz.params lo hi)).d + 1) * Q.C +
      (((((sz.params lo hi)).B : ℝ) ^ 2 + Job.widthGoal (sz.params lo hi) (((sz.params lo hi)).r * Q.c)) + ((sz.params lo hi)).B) ≤
    j * Q.c - sz.B := by
  change _ ≤ _ - (((sz.params lo hi)).B : ℝ)
  have h :
      (((sz.params lo hi)).d + 1) * Q.C + (((sz.params lo hi)).B : ℝ) ^ 2 + 2 * (((sz.params lo hi)).B : ℝ) +
          ((sz.params lo hi)).m * (((sz.params lo hi)).B : ℝ) ^ 200 ≤ ((sz.params lo hi)).m * (((sz.params lo hi)).r * Q.c) := by
    dsimp only [Params.d, Params.r, params]
    have hB : (1000000 : ℝ) ≤ sz.B := by exact_mod_cast (sz.q_large.trans sz.q_le)
    have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
    have hBpos : (0 : ℝ) < sz.B := by linarith
    have hB2_le : (sz.B : ℝ) ^ 2 ≤ (sz.B : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by omega)
    have hB201 : (sz.B : ℝ) ^ 201 ≤ (sz.B : ℝ) ^ 399 := pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : (((2 * s.m * sz.B : ℕ) : ℝ) + 1) * Q.C ≤ 3 * (s.m : ℝ) * (sz.B : ℝ) ^ 2 := by
      push_cast
      have h3 : 2 * (s.m : ℝ) * (sz.B : ℝ) + 1 ≤ 3 * (s.m : ℝ) * (sz.B : ℝ) := by nlinarith
      calc (2 * (s.m : ℝ) * (sz.B : ℝ) + 1) * Q.C
          ≤ (3 * (s.m : ℝ) * (sz.B : ℝ)) * (sz.B : ℝ) :=
            mul_le_mul h3 sz.C_le Q.C_pos.le (by positivity)
        _ = 3 * (s.m : ℝ) * (sz.B : ℝ) ^ 2 := by ring
    have h2 : (sz.B : ℝ) ^ 2 + 2 * (sz.B : ℝ) ≤ 2 * (s.m : ℝ) * (sz.B : ℝ) ^ 2 := by nlinarith
    have h3 : 6 * (s.m : ℝ) * (sz.B : ℝ) ^ 200 ≤ (s.m : ℝ) * (sz.B : ℝ) ^ 399 := by
      have h6 : 6 * (sz.B : ℝ) ^ 200 ≤ (sz.B : ℝ) ^ 201 := by
        rw [show (sz.B : ℝ) ^ 201 = (sz.B : ℝ) * (sz.B : ℝ) ^ 200 by rw [pow_succ']]
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hBpos.le 200)
      calc 6 * (s.m : ℝ) * (sz.B : ℝ) ^ 200 = (s.m : ℝ) * (6 * (sz.B : ℝ) ^ 200) := by ring
        _ ≤ (s.m : ℝ) * (sz.B : ℝ) ^ 399 :=
            mul_le_mul_of_nonneg_left (h6.trans hB201) (by linarith)
    have hrhs : (s.m : ℝ) * (sz.B : ℝ) ^ 399 ≤ (s.m : ℝ) * (((sz.B ^ 400 : ℕ) : ℝ) * Q.c) := by
      push_cast
      have h400 : (sz.B : ℝ) ^ 399 = (sz.B : ℝ) ^ 400 * (1 / (sz.B : ℝ)) := by
        rw [show (400 : ℕ) = 399 + 1 from rfl, pow_succ]
        field_simp
      rw [h400]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left sz.c_lower (pow_nonneg hBpos.le 400)) (by linarith)
    have hmB2 : (s.m : ℝ) * (sz.B : ℝ) ^ 2 ≤ (s.m : ℝ) * (sz.B : ℝ) ^ 200 :=
      mul_le_mul_of_nonneg_left hB2_le (by linarith)
    linarith
  unfold Job.widthGoal
  linear_combination h
end
lemma bits_le_exp : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
  have hB : (1000000 : ℝ) ≤ sz.B := by exact_mod_cast (sz.q_large.trans sz.q_le)
  have h4 := pow_div_fact_le_exp (Nat.cast_nonneg sz.B) 4
  have h24 : (4 : ℕ).factorial = 24 := by decide
  rw [h24] at h4
  push_cast at h4
  have : (sz.B : ℝ) ^ 3 ≤ (sz.B : ℝ) ^ 4 / 24 := by
    rw [le_div_iff₀ (by norm_num), show (sz.B : ℝ) ^ 4 = (sz.B : ℝ) ^ 3 * (sz.B : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
  exact this.trans h4
end Size
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Statement ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField OAI.NumberTheory.Transcendence.Tensor
abbrev Bits.Idx (X : Type) (n : ℕ) (Bit : Type) (p : Params) :=
  X × Fin n × Bit × Fin p.B
structure Bits {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (p : Params)
    (C u : ℕ) {E : Type} [Finite E] (V : View Plane E) (n : ℕ)
    {X : Type} [Fintype X] (x : X → Fin n → E → 𝓞 K) (U : X → Cell) where
  Fresh : Type
  [finite : Finite Fresh]
  [nonempty : Nonempty Fresh]
  fresh : View Plane Fresh
  freshPlus : View Plane Fresh
  Bit : Type
  [fintype : Fintype Bit]
  bit : X → Fin n → Bit → E × Fresh → 𝓞 K
  c : Bit → 𝓞 K
  card_le : Fintype.card Bit ≤ p.B ^ 3
  rep (a j e) : ∑ b, c b * bit a j b e = x a j e.1
  c_width (b) : WidthLE (c b) ((p.B : ℝ) ^ 2)
  bit_idem (a j b e) : bit a j b e = 0 ∨ bit a j b e = 1
  bit_held (a j b) : (V.prod fresh).center.HoldsOn (U a) (bit a j b)
  pad : X → Fin n → Bit → Fin p.B → E × Fresh → 𝓞 K
  pad_width (a j b i e) : WidthLE (pad a j b i e) ((p.B : ℝ) ^ 2)
  pad_held (a j b i) : (V.prod fresh).center.HoldsOn (U a) (pad a j b i)
  pad_at (a j b i) : (V.prod freshPlus).center.Has (p.V • axis) (pad a j b i)
  low : Bits.Idx X n Bit p → Low Q (E × Fresh)
  lowOK : LowOK (V.prod fresh) n low (p.m * (u : ℝ) ^ 10)
    ((p.m : ℝ) ^ (100 * (C + 1)))
  low_x (a j b i e) :
    (low (a, j, b, i)).x e = Q.β p.r * bit a j b e + pad a j b i e
  low_width (k e) : WidthLE ((low k).x e) ((p.B : ℝ) ^ 2 + p.r * Q.c)
  eta_le : p.r * Q.c ≤ (p.B : ℝ) ^ 402
  low_cell (k) : (low k).cell = U k.1
  low_v (k) : (low k).v = p.V
  cover (l : ℝ) (hl : 1 / (u : ℝ) ≤ l) (hl' : l ≤ u) :
    ∃ i, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      (∀ a j b, l * s ∈ interior (low (a, j, b, i)).S.carrier) ∧ 1 < p.V * s
  withLows_eq : (V.prod fresh).withLows low = V.prod freshPlus
  price (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    J.center freshPlus = H.center fresh + charge low
noncomputable instance _inst_bits_fin {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [Finite E] {V : View Plane E} {n : ℕ} {X : Type} [Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (b : Bits Q p C u V n x U) : Finite b.Fresh := b.finite
noncomputable instance _inst_bits_ne {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [Finite E] {V : View Plane E} {n : ℕ} {X : Type} [Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (b : Bits Q p C u V n x U) : Nonempty b.Fresh := b.nonempty
noncomputable instance _inst_bits_ft {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [Finite E] {V : View Plane E} {n : ℕ} {X : Type} [Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (b : Bits Q p C u V n x U) : Fintype b.Bit := b.fintype
def BitsThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
  ∃ B₀ : ℕ,
  ∀ (p : Params), B₀ ≤ p.B → Q.q = p.q →
  ∀ (C u : ℕ), p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
  ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ p.m ^ C →
  ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
  (∀ a j e, WidthLE (x a j e) p.B) →
  (∀ a j, V.center.HoldsOn (U a) (x a j)) →
  (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
    ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
  Nonempty (Bits Q p C u V n x U)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Job ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField
private theorem horiz (p : Params) (P : Plane) : P 0 ≤ p.Z * ‖P‖ := by
  have hZ : 1 ≤ p.Z := by
    have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
    have hm : (1 : ℝ) ≤ p.m := by
      have hB : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
      exact_mod_cast (pow_pos hB 500).trans_le p.m_lower
    have hM : (1 : ℝ) ≤ p.M := by linarith [p.M_lower]
    unfold Params.Z
    exact one_le_pow₀ (by nlinarith : (1 : ℝ) ≤ (p.m : ℝ) * p.M)
  rw [← axis_inner]
  exact (real_inner_le_norm axis P).trans
    (mul_le_mul_of_nonneg_right (by simpa using hZ) (norm_nonneg P))
variable {K : Type} [Field K]
  {p : Params} {γ : 𝓞 K} {E : Type}
  {C : Type} [Fintype C] [DecidableEq C]
  {inside : C → Set Plane} {time : C → ℝ} {ends : Finset C}
  {h : Plane → ℝ} {wall : C → Cell}
  {e : Expr C (Letter p.B)}
theorem Job.peel (j : Job p γ E)
    (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)
    (geo : PeelGeom p j.Ux.support inside time ends h)
    (hw : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ (wall i).support P)
    (he : IsCorrection p time e)
    {T : View Plane E} (held : j.Held T) {r : E → 𝓞 K}
    (trace : Trace (fun i => T.center.HoldsOn (wall i)) j.letter j.y e ends r) :
    j.Peel T r := by
  intro n _ red V leV hpad
  let w i : Plane → ℝ := (wall i).support
  have run : Trace (fun i x => V.Knows p.q x (w i)) (fun l => red ∘ j.letter l)
      (red ∘ j.y) e ends (red ∘ r) :=
    trace.map (red.compLeft E) fun _ _ hx => ((hx.mono leV).map red).knows
  refine geo.peel_trace hw disj (fun i => (wall i).support_nonneg) ?_ ?_ (horiz p) he.forces run
  · intro l
    exact (((held.2 l).mono leV).map red).knows
  · intro k
    have hp := View.Knows.of_holds_single (q := p.q) ((hpad k).map red)
    refine hp.weaken fun Q => le_max_of_le_left ?_
    simp [plane_inner]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess ===
section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Birth
variable {K : Type} [Field K] [NumberField K]
structure Job.Success {p : Params} {γ : 𝓞 K} {E : Type}
    (j : Job p γ E) (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.Tag T r
  peel : j.Peel T r
variable (K)
def JobConclusion (p : Params) : Prop :=
  ∀ (γ : 𝓞 K) (η : ℝ), 0 ≤ η → η ≤ (p.B : ℝ) ^ 402 →
    ∀ (S : State) (j : Job p γ S.E), j.Held S.view → j.Small η →
      Can S p.tol (fun T f => (j.comap f).Success T.view η)
def JobThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ b : ℕ, ∀ p : Params,
    b ≤ p.B → JobConclusion K p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Realization ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Birth NumberField Real
namespace Realization
variable {C R : Type} [Fintype C] [CommRing R]
def CanSplit (p : Params) (hold : (S : State) → C → (S.E → R) → Prop) : Prop :=
  ∀ (S : State) (x : S.E → R) {h : ℝ}, 0 ≤ h → h ≤ Q p → (∀ i, WidthLE (x i) h) →
    Can S (1 / Q p) fun T f (xs : T.E → C → R) =>
      (∀ i c, WidthLE (xs i c) (h + overhead p)) ∧
      IsSplit (hold T) (x ∘ f) (Function.swap xs)
variable [DecidableEq C] {p : Params} {η : ℝ} {hold : (S : State) → C → (S.E → R) → Prop}
theorem canRun (hsplit : CanSplit p hold) (hη : 0 ≤ η)
    (e : Expr C (Letter p.B))
    {h : ℝ} (hh : 0 ≤ h) (hbudget : h + charge p η e ≤ Q p)
    (S : State) (letters : Letter p.B → S.E → R) (x : S.E → C → R)
    (hl : ∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η))
    (hx : ∀ i c, WidthLE (x i c) h) :
    Can S (e.leaves * (1 / Q p)) fun T f (y : T.E → C → R) =>
      (∀ i c, WidthLE (y i c) (h + charge p η e)) ∧
      Run (hold T) (fun l => letters l ∘ f) e (Function.swap (x ∘ f)) (Function.swap y) := by
  induction e generalizing h S with
  | diag z keep =>
    refine Can.pure (fun i c => (if keep c then z else 0) • x i c) (by simp [Expr.leaves]) ?_
    intro T f
    refine ⟨fun i c => ?_, .diag ..⟩
    rw [Function.comp_apply, zsmul_eq_mul, add_comm]
    exact (WidthLE.intCast (charge_diag p η z keep c)).mul (hx _ _)
  | block dst src l =>
    rw [charge_block, ← add_assoc] at hbudget ⊢
    have hp := hsplit S (letters l * fun i => x i src) (by positivity)
      (le_trans (le_add_of_nonneg_right (overhead_nonneg p)) hbudget)
      (fun i => by rw [add_comm]; exact (hl _ _).mul (hx _ _))
    rw [Expr.leaves, Nat.cast_one, one_mul]
    refine hp.map (fun _ v => Pi.single dst (v dst)) ?_
    rintro T f v ⟨hv, hs⟩
    refine ⟨fun i c => ?_, ?_⟩
    · simp only [Pi.single_apply]
      split
      · exact hv _ _
      · exact .zero
    · have heq :
          Function.swap (fun i => (Pi.single dst (v i dst) : C → R)) =
            Pi.single dst (Function.swap v dst) := by
        ext c i
        by_cases hc : c = dst <;> simp [hc, Function.swap]
      rw [heq]
      exact .block hs
  | add a b ia ib =>
    have hab := charge_add p hη h a b
    have ha := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans hab)
    have hb := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans hab)
    rw [Expr.leaves, Nat.cast_add, add_mul]
    have hp := (ia hh (ha.trans hbudget) S letters x hl hx).prod
      (ib hh (hb.trans hbudget) S letters x hl hx)
    refine hp.map (fun _ z => z.1 + z.2) ?_
    rintro T f z ⟨⟨hu, hurun⟩, ⟨hv, hvrun⟩⟩
    exact ⟨fun i c => (hu i c).add_of_le (hv i c) hab, hurun.add hvrun⟩
  | mul a b ia ib =>
    rw [charge_mul, add_comm (charge p η a), ← add_assoc] at hbudget ⊢
    have hb := (le_add_of_nonneg_right (charge_nonneg p hη a)).trans hbudget
    rw [Expr.leaves, Nat.cast_add, add_mul, add_comm (_ * (1 / Q p))]
    refine (ib hh hb S letters x hl hx).bind _ le_rfl ?_
    intro T f y hy
    refine (ia (add_nonneg hh (charge_nonneg p hη b)) hbudget T (fun l => letters l ∘ f) y
      (fun _ _ => hl _ _) (hy T (.id T)).1).weaken ?_
    rintro U g z ⟨hz, hzrun⟩
    exact ⟨hz, hzrun.mul (hy U g).2⟩
end Realization
open Realization
open Fan (Bin)
theorem realization (hsplit : Fan.SplittingThm) (K : Type) [Field K] [NumberField K] :
    ∃ B₀ : ℕ, ∀ p : Params, B₀ ≤ p.B →
      ∀ {n} (fan : Fan n)
      (_ : (Fintype.card (Bin n) : ℝ) ≤ exp ((p.B : ℝ) ^ 4))
      {t : Bin n → ℝ} {e} (_ : IsCorrection p t e)
      (ends : Finset (Bin n)) {η : ℝ} (_ : 0 ≤ η) (_ : η ≤ (p.B : ℝ) ^ 402)
      (S : State) (letters : Letter p.B → S.E → 𝓞 K) (y : S.E → 𝓞 K),
      (∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η)) →
      (∀ i, WidthLE (y i) p.B) →
      ∃ wall : Bin n → Cell, (∀ c P, P ∉ fan.inside c → p.Z * ‖P‖ ≤ (wall c).support P) ∧
      Can S p.tol fun T f (r : T.E → 𝓞 K) =>
        (∀ i, WidthLE (r i) (((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200)) ∧
        Trace (fun c => T.center.HoldsOn (wall c)) (fun l => letters l ∘ f) (y ∘ f) e ends r := by
  obtain ⟨C, hC⟩ := hsplit K
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge C
  refine ⟨B₀, ?_⟩
  intro p hp n fan hcard t e he ends η hη hη' S letters y hl hy
  have hCQ := (hB₀.trans (Nat.cast_le.mpr hp)).trans (base_le_Q p)
  have hn : n ≤ Fintype.card (Bin n) := by simp
  obtain ⟨wall, hwall, hw⟩ := (hC _ hCQ).split fan
    ((Nat.cast_le.mpr hn).trans (hcard.trans (cells_le_Q p)))
  refine ⟨wall, fun c P h => ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (walls_le_Q p) (norm_nonneg _)) (hwall c P h)
  have canSplit : CanSplit (R := 𝓞 K) p (fun T c => T.center.HoldsOn (wall c)) := by
    intro T z h hlo hhi hz
    have hcan := hw T ⊥ z hlo hhi hz (by
      rintro _ rfl
      exact T.view.holds_zero _)
    simp only [bot_sup_eq] at hcan
    refine hcan.weaken ?_
    rintro U g v ⟨hs, hv, hvw⟩
    exact ⟨hvw, ⟨by funext i; rw [Finset.sum_apply]; exact hs i, hv⟩⟩
  refine (canSplit S y (Nat.cast_nonneg _) (base_le_Q p) hy).bind _ (birth p he.leaves) ?_
  intro T f x hx
  have hwidth := width_with_charge p hη he
  have hbudget := le_trans (le_add_of_nonneg_right (by positivity))
    (hwidth.trans (width_le_Q p hη hη'))
  have hrun := canRun canSplit hη e
    (add_nonneg (Nat.cast_nonneg _) (overhead_nonneg p)) hbudget T (fun l => letters l ∘ f) x
    (fun _ _ => hl _ _) (hx T (.id T)).1
  refine hrun.map (fun _ z => ∑ c ∈ ends, z c) ?_
  rintro U g z ⟨hz, hzrun⟩
  refine ⟨fun i => ?_, _, _, (hx U g).2, hzrun, by funext i; rw [Finset.sum_apply]⟩
  have hends : ends.card ≤ exp ((p.B : ℝ) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_univ ends)).trans hcard
  exact (WidthLE.sum_of_card (fun c _ => hz i c) hends).mono hwidth
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Packet ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red s.N ∘ z) (fun P => max (P 0) 0)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (P : Momentum) (h : P.ClockHoriz) :
    A.Pass s.m (t.eval (Q.β d.j • w - z)) P
structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Valid Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux
lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  rw [Momentum.s, show axis = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp]
variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}
private lemma beta_tag_ne {k E : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E)
    (r : ℕ) : t.red (Q.β r) ≠ 0 := by
  apply ne_zero_of_dvd_ne_zero (pow_ne_zero r t.q_ne)
  rw [← Nat.cast_pow, ← map_natCast t.red]
  exact map_dvd _ (Q.red_eq_zero.mp (by rw [map_natCast, ZMod.natCast_self]))
namespace Batch
variable (b : Batch Q s C n)
abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper
abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh
abbrev η : ℝ := b.p.r * Q.c
def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]
section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm
lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)
lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)
end
variable {T : State}
abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f
def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f
lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1
private lemma chunk (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T)
    {k' : Type} [Field k'] {A : SpectralAlgebra k' s.m}
    (t : TagTest Q s A T.E) (ht : t.Good T.view (b.lows f)) :
    ∃ i : Fin b.p.B, ∀ P : Momentum,
      ↑(b.p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * b.p.b : ℝ) →
      A.Pass 1 (t.eval (((b.job a j k).comap f).low i)) P := by
  have hl := s.regL.subset (s.regL.core_subset t.mem)
  obtain ⟨i, hi⟩ := b.bits.cover t.l hl.1 hl.2
  refine ⟨i, fun P h₁ h₂ => ?_⟩
  have eq : (P.s.toReal : EReal) = P.s := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁)
  have h₄ : 4 * b.p.b ≤ 8 * b.p.b :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold Params.b; positivity)
  rw [← eq, EReal.coe_le_coe_iff] at h₁ h₂
  obtain ⟨mem, gap⟩ := hi _ h₁ (h₂.trans h₄)
  change A.Pass 1 (t.eval ((b.job a j k).low i ∘ f)) P
  rw [job_low]
  apply ht.low (b.bank.key a, j, k, i) eq.symm (interior_subset (mem _ _ _))
  rw [Low.dest, lows, Low.v_comap, b.bits.low_v,
    Momentum.coord_smul, coord_axis, ← eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact lt_trans (by norm_num) gap
private lemma pads (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T) (i : Fin b.p.B) :
    (T.view.withLows (b.lows f)).center.Holds
      !₂[b.p.V, 0] (((b.job a j k).comap f).pad i) := by
  have at_pad := b.bits.pad_at (b.bank.key a) j k i
  rw [← b.bits.withLows_eq] at at_pad
  rw [show !₂[b.p.V, 0] = b.p.V • axis by ext i; fin_cases i <;> simp]
  exact at_pad.holds.pull (f := f) (by
    simp only [View.center_withLows, View.comap_withLows]
    exact View.withLows_mono _ f.map)
abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d
def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k
private lemma endpoint_identity
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K) :
    Q.β d.j • (b.bank.w a j ∘ b.back f) - (b.combine d ∘ r) =
      Q.β d.j •
        ((b.bank.w a j - b.bank.x (b.bank.key a) j * b.bank.y a j) ∘ b.back f) +
      b.u d • ∑ k, b.bits.c k •
        (fun e => Q.β b.p.r ^ b.p.d *
          ((b.job a j k).bit (f e) * b.bank.y a j (b.back f e)) - r e k) := by
  have hu : b.u d * Q.β b.p.r ^ b.p.d = Q.β d.j :=
    Q.quotPow_mul (b.sz.depth_le _ _ d hd)
  funext e
  have rep : (∑ k, b.bits.c k * (b.job a j k).bit (f e)) =
      b.bank.x (b.bank.key a) j (b.back f e) :=
    b.bits.rep _ _ _
  simp only [combine, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  have rearr (c g x y z : 𝓞 K) : c * (g * (x * y) - z) = g * ((c * x) * y) - c * z := by
    ring
  simp_rw [rearr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, rep, ← hu]
  ring
lemma correct
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K)
    (hr : ∀ k, ((b.job a j k).comap f).Success T.view b.η (fun e => r e k)) :
    Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) (b.combine d ∘ r) where
  width e := by
    refine WidthLE.mono ?_ (b.sz.width_packet b.valid.M_lower b.valid.M_upper d.j)
    refine (Q.width_quotPow _ _ _).mul (WidthLE.sum_of_card ?_ ?_)
    · exact fun k _ => (b.bits.c_width k).mul ((hr k).width e)
    · rw [Finset.card_univ]
      refine le_trans ?_ b.sz.bits_le_exp
      exact_mod_cast b.bits.card_le
  peel := by
    have each (k : b.bits.Bit) :
        (T.view.withLows (b.lows f)).Knows Q.q (fun e => Q.red s.N (r e k))
          (fun P => max (P 0) 0) := by
      let : Fact (Nat.Prime b.p.q) := ⟨Q.prime_q⟩
      exact (hr k).peel s.N (Q.red s.N) _
        (View.center_mono (View.le_withLows ..)) (b.pads a j k f)
    have := View.Knows.sum_apply (s := Finset.univ) (fun k _ =>
      (each k).const_mul (Q.red s.N (b.bits.c k)))
    exact (this.const_mul (Q.red s.N (b.u d))).congr fun e => by simp [combine]
  tag {k'} _ {A} t ht P h := by
    have avail := ht.available.project (b.base_le f)
    choose i hi using (fun k => b.chunk a j k f t ht)
    have jobPass := fun k => (hr k).tag k' A t.toCoreTest ht.available
      (beta_tag_ne t _) (i k) (hi k)
    by_cases hp : (b.bank.Iw a).Endpoint P
    ·
      rw [b.endpoint_identity d hd]
      simp only [map_add, CoreTest.eval_smul, map_sum]
      exact ((b.valid.agree _ avail a j P hp).smul _).add
        ((A.pass_sum fun k _ => ((jobPass k).1 P hp).smul _).smul _)
    ·
      rw [show b.combine d ∘ r = b.u d • ∑ k, b.bits.c k • (fun e => r e k)
          from funext fun e => by simp [combine]]
      simp only [map_sub, CoreTest.eval_smul, map_sum]
      exact ((b.valid.localize _ avail a j P h hp).smul _).sub
        ((A.pass_sum fun k _ => ((jobPass k).2 P h hp).smul _).smul _)
end Batch
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Merge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} {V : View Plane E}
section
variable {π : E → Equiv.Perm (Fin n)}
private lemma trichotomy_aux {X Y Z : Momentum} (h : X.SumsTo Y Z) :
    (↑(1 : ℝ) ≤ X.coord ((1000 : ℝ) • axis) ∨ ↑(1 : ℝ) ≤ X.coord ((-1000 : ℝ) • axis)) ∨ Y.ClockHoriz ∨
      (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s) := by
  unfold Momentum.ClockHoriz
  refine h.induction (p := fun X Y Z =>
    (↑(1 : ℝ) ≤ X.coord ((1000 : ℝ) • axis) ∨ ↑(1 : ℝ) ≤ X.coord ((-1000 : ℝ) • axis)) ∨
    (↑(0.9 : ℝ) ≤ Y.s ∧ Y.s ≤ ↑(1.1 : ℝ)) ∨
    (Z.s ≤ ↑(0.99 : ℝ) ∨ ↑(1.01 : ℝ) ≤ Z.s)) ?_ ?_
  · simp only [Set.ofPred_or, Set.ofPred_and]
    have hc1 : Continuous fun v : Momentum × Momentum × Momentum => v.1.coord ((1000 : ℝ) • axis) :=
      (Momentum.continuous_coord _).comp continuous_fst
    have hc2 : Continuous fun v : Momentum × Momentum × Momentum => v.1.coord ((-1000 : ℝ) • axis) :=
      (Momentum.continuous_coord _).comp continuous_fst
    have hys : Continuous fun v : Momentum × Momentum × Momentum => v.2.1.s :=
      Momentum.continuous_s.comp (continuous_fst.comp continuous_snd)
    have hzs : Continuous fun v : Momentum × Momentum × Momentum => v.2.2.s :=
      Momentum.continuous_s.comp (continuous_snd.comp continuous_snd)
    exact ((isClosed_le continuous_const hc1).union (isClosed_le continuous_const hc2)).union
      (((isClosed_le continuous_const hys).inter (isClosed_le hys continuous_const)).union
        ((isClosed_le hzs continuous_const).union (isClosed_le continuous_const hzs)))
  · intro x y
    rw [Momentum.of_s, Momentum.of_s]
    simp only [Momentum.of_coord, real_inner_smul_left, axis_inner,
      PiLp.add_apply, EReal.coe_le_coe_iff]
    refine or_iff_not_imp_left.mpr fun hX => or_iff_not_imp_right.mpr fun hZ => ?_
    push Not at hX hZ
    constructor <;> linarith
private lemma pass_scramble {m : ℕ} {k : Type} [Field k] {A : SpectralAlgebra k m}
    {t : CoreTest K A E} (ht : t.Available V)
    (hpos : V.center.Holds ((1000 : ℝ) • axis) π) (hneg : V.center.Holds ((-1000 : ℝ) • axis) π)
    (x : Sig n E (𝓞 K))
    (hx : ∀ j (P : Momentum), P.ClockHoriz → A.Pass m (t.eval (x j)) P)
    (i : Fin n) {Z : Momentum} (hz : Z.s = 1) :
    A.Pass m (t.eval (scramble π x i)) Z := by
  rw [scramble_apply_eq_sum, map_sum]
  refine A.pass_sum fun j _ => ?_
  rw [map_mul]
  intro hfail
  obtain ⟨X, hX, Y, hY, h, _⟩ := A.spec_mul hfail
  have not_high (u : Plane) (hπ : V.center.Holds u π) (hu : ↑(1 : ℝ) ≤ X.coord u) :
      False :=
    have he : V.center.Holds u (permEntry (𝓞 K) π i j) :=
      hπ.map (fun σ => if j = σ.symm i then 1 else 0)
    ht.pass he (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hu) hX
  rcases trichotomy_aux h with (high | high) | hY' | bad
  · exact not_high _ hpos high
  · exact not_high _ hneg high
  · exact hx _ _ hY' hY
  · rw [hz, ← EReal.coe_one] at bad
    simp only [EReal.coe_le_coe_iff] at bad
    norm_num at bad
private lemma knows_scramble {q : ℕ} {R : Type} [CommRing R] [Finite R]
    (hpos : V.center.Holds ((1000 : ℝ) • axis) π) {x : Sig n E R}
    (hx : ∀ j, V.Knows q (x j) (fun P => max (P 0) 0)) (i : Fin n) :
    V.Knows q (scramble π x i) (fun P => max (P 0) 0) := by
  rw [scramble_apply_eq_sum]
  refine View.Knows.sum (fun j _ => ?_)
  have he : V.center.Holds ((1000 : ℝ) • axis) (permEntry R π i j) :=
    hpos.map (fun σ => if j = σ.symm i then 1 else 0)
  refine (View.Knows.of_holds_single he).mul (hx j) ?_
  intro P Q
  rw [real_inner_smul_left, axis_inner, PiLp.add_apply]
  grind
end
variable {sa : ScaleParams} {Q : DigitPrime K} {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}
  {s : Scale Q.q sa} {C : ℕ} {F : Profile}
theorem merge [Finite E] {ι : Type} [Fintype ι] {lows : ι → Low Q E}
    {o : Sig n E (𝓞 K)}
    (sz : Size Q s C)
    (d : Digit s) (hd : ¬ d.low)
    (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (o i e) ((Real.log d.R) ^ C))
    (bank : SeedBank K n E)
    (valid : bank.Valid Q.q s.m C V o)
    (corr : bank.W → Sig n E (𝓞 K))
    (hc : ∀ a j, Correct Q d sz.B V lows (bank.w a j) (corr a j))
    (low : LowOK V n lows ((s.m : ℝ) * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ (D C)))
    (birth : H.center V + charge lows ≤
      J.center (V.withLows lows) + n * ((D C : ℝ) / d.R))
    (sat : Saturation Q J (D C) d F (V.withLows lows) o) :
    ∃ z, FullDigit Q H J (D C) d F V lows o z := by
  let total (i : Fin n) := ∑ a, scramble (bank.perm a) (corr a) i
  let z (i : Fin n) := Q.β d.j • o i - total i
  refine ⟨z, low, ?_, ?_, birth, ?_, sat⟩
  · intro i e
    rw [if_neg hd, one_mul]
    have wt : WidthLE (total i e) (d.j * Q.c) := by
      rw [← sub_add_cancel (d.j * Q.c) (sz.B : ℝ)]
      simp only [total, Finset.sum_apply]
      refine WidthLE.sum_of_card (fun a _ => (hc a _).width _) ?_
      rw [Finset.card_univ]
      refine le_trans ?_ sz.poly_le
      exact_mod_cast valid.card_W
    refine (((Q.width_β d.j).mul (height i e)).sub wt).mono ?_
    have nonneg := pow_nonneg (zero_le_one.trans d.one_le_log_R) C
    rw [max_eq_left (by linarith only [nonneg, Q.C_pos])]
    linarith only [sz.margin d]
  · intro k _ A t ht i P _ hs
    have hz : z i = ∑ a, scramble (bank.perm a) (Q.β d.j • bank.w a - corr a) i := by
      dsimp only [z, total]
      rw [valid.eq, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [hz, map_sum]
    exact A.pass_sum fun a _ =>
      pass_scramble ht.available (valid.perm_pos a) (valid.perm_neg a) _
        (fun j => (hc a j).tag t ht) i (by rw [Momentum.of_s, hs, EReal.coe_one])
  · intro i
    have perm (a : bank.W) :
        (V.withLows lows).Knows Q.q (Q.red s.N ∘ scramble (bank.perm a) (corr a) i)
          (fun P => max (P 0) 0) :=
      knows_scramble
        ((valid.perm_pos a).mono (View.center_mono (V.le_withLows lows)))
        (fun j => (hc a j).peel) i
    have known := View.Knows.sum (s := Finset.univ) (fun a _ => perm a)
    refine (known.neg.weaken hF.le).congr fun e => ?_
    simp only [z, total, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left,
      Pi.neg_apply, Finset.sum_apply, Function.comp_apply, map_neg, map_sum]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Job ===
section
section
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Tag
open Fan (Bin)
variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}
theorem Job.tag (j : Job p γ E)
    {n : ℕ} {fan : Fan n} {time : Bin n → ℝ} {ends : Finset (Bin n)} {walls : Bin n → Cell}
    {f : Expr (Bin n) (Letter p.B)} {T : View Plane E} {r : E → 𝓞 K}
    (w : Speed p (j.toPitch.scene fan time ends walls))
    (hf : IsCorrection p time f) (held : j.Held T)
    (trace : Trace (fun i ↦ T.center.HoldsOn (walls i)) j.letter j.y f ends r) :
    j.Tag T r := by
  intro k _ A t havail hγ i hlow
  let s := j.toPitch.scene fan time ends walls
  obtain ⟨proj, hsum, hspec⟩ := fan.decompose A
  let D : Cuts A s.cone := ⟨proj, hsum, hspec⟩
  have h : LetterConditions p s (t.red γ) (fun l ↦ t.eval (j.letter l)) := {
    letter_spec := fun l _ hp ↦ havail.eventually_support_le (held.2 l) hp
    bit_mul := by
      change t.eval j.bit * t.eval j.bit = t.eval j.bit
      rw [← map_mul, show j.bit * j.bit = j.bit from funext j.bit_idem]
    low_sub_pad := fun c ↦ by
      change t.eval (γ • j.bit + j.pad c) - t.eval (j.pad c) = t.red γ • t.eval j.bit
      rw [map_add, add_sub_cancel_right, t.eval_smul]
    low_pass := ⟨i, hlow⟩
  }
  have hy : A.spec p.m (t.eval j.y) ⊆ s.anchor :=
    fun _ hp ↦ havail.eventually_support_le held.1 hp
  obtain ⟨hagrees, hrest⟩ := w.trace_tag D hγ h hy hf
    (trace.map t.eval fun _ _ hx _ hp ↦ havail.eventually_support_le hx hp)
  constructor
  · intro P hP
    change A.Pass p.m (t.eval (γ ^ p.d • (j.bit * j.y) - r)) P
    rw [map_sub, t.eval_smul, map_pow, map_mul]
    exact fun hp ↦ hagrees hp hP
  · exact fun _ hh he hp ↦ hrest hp ⟨hh, he⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {F : Profile} {C n : ℕ}
def HasDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    FullDigit Q H J C d F V lows o z
variable {s : Scale Q.q sa}
namespace Batch
variable (b : Batch Q s C n)
lemma can (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) :
    Can b.start (n * (1 / d.R)) fun T f (x : T.E → b.bank.W → Fin n → 𝓞 K) =>
      ∀ a j, Correct Q d b.sz.B T.view (b.lows f)
        (b.bank.w a j ∘ b.back f) (fun e => x e a j) := by
  have lane (a : b.bank.W) (j : Fin n) :
      Can b.start (∑ _k : b.bits.Bit, b.p.tol) fun T f =>
        Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) := by
    have hη : 0 ≤ b.η := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
    have hbits := Can.pi fun k => jobs _ b.η hη b.bits.eta_le b.start
      (b.job a j k) (b.held a j k) (b.small a j k)
    exact hbits.map (fun _ => b.combine d) (fun _ => b.correct d hd a j)
  refine (Can.pi fun a => Can.pi (lane a)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact b.sz.total_error _ _ d n _ _ b.valid.card_W b.bits.card_le
lemma budget (C : ℕ) (d : Digit s) (n : ℕ) :
    n * (1 / d.R) + n * (C / d.R) ≤ n * (D C / d.R) := by
  rw [← mul_add, ← add_div]
  have := d.R_pos
  gcongr
  exact_mod_cast show 1 + C ≤ D C by unfold D; omega
noncomputable def reads : View Plane b.start.E :=
  View.join (fun i => View.copy (b.bits.low i).dest (b.bits.low i).res)
lemma birth
    (d : Digit s)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    H.center T.view + charge (b.lows f) ≤
      J.center (T.view.withLows (b.lows f)) + n * (D C / d.R) := by
  have start : H.center b.start.view + charge (b.lows f) ≤
      J.center (b.start.view.withLows b.bits.low) + n * (C / d.R) := by
    change H.center (b.base.view.prod b.bits.fresh) + charge b.bits.low ≤ _
    rw [b.bits.withLows_eq, H.center_prod, J.center_prod, b.bits.price H J]
    linarith only [birth₀]
  obtain ⟨c, hc⟩ := hf.nominal
  have more :
      c ≤ J.center (T.view.withLows (b.lows f)) -
        J.center (b.start.view.withLows b.bits.low) :=
    (hc.interval_more b.reads J).1
  linarith only [start, more, (hc.interval H).2, budget C d n]
lemma finish [FiniteRead] (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log d.R) ^ C))
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    (sat₀ : Saturation Q J C d F b.base.view b.o) :
    HasDigit Q H J (D C) d F n := by
  obtain ⟨T, f, hf, x, hx⟩ := b.can jobs d hd
  refine ⟨T.E, inferInstance, inferInstance, _, inferInstance, T.view, b.lows f,
    fun i => b.o i ∘ b.back f, ?_⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  refine merge b.sz d hd hF (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    (hx T (.id T))
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (b.birth d birth₀ hf) ?_
  have sat : Saturation Q J C d F (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst) := by
    rw [b.bits.withLows_eq]
    exact le_trans sat₀ (J.readCost_prod_fst b.base.view b.bits.freshPlus _ _).ge
  have := Saturation.pull (f := f.more b.reads) (hf.more b.reads) sat (budget C d n)
  exact this
end Batch
lemma HasDigit.mono {C' : ℕ} {d : Digit s}
    (h : HasDigit Q H J C d F n) (le : C ≤ C') : HasDigit Q H J C' d F n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact ⟨_, inferInstance, inferInstance, _, inferInstance, _, _, _, _, hd.mono le⟩
lemma walls {E : Type} {bank : SeedBank K n E} {V : View Plane E} {o : Sig n E (𝓞 K)}
    {q m : ℕ} {Z : ℝ}
    (h : bank.ValidAt q m C Z V o) (P : Plane) :
    ∃ t : Finset bank.X, t.card ≤ 2 ∧ ∀ a ∉ t, Z * ‖P‖ ≤ (bank.Ux a).support P := by
  classical
  refine ⟨Finset.univ.filter (fun a => (bank.Ix a).interior P), ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h.overlap P
  · exact fun a ha => h.x_wall a P (by simpa using ha)
theorem digit [FiniteRead] (bits : BitsThm) (jobs : JobThm)
    (hq : 1000000 ≤ Q.q)
    (lo : CanLowDigit Q sa H J) (seeds : CanSeed Q sa H J) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨B₁, bit⟩ := bits K Q
  obtain ⟨B₂, job⟩ := jobs K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, eventually_size Q hq sa C (max B₁ B₂)]
    with s lows highs sz0
  obtain ⟨sz, large⟩ := sz0
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact b.finish (job p lb₂) d hd hF seed.height seed.birth seed.standalone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical
namespace Bits.Build
private lemma lowOK {X Bit K E : Type} [Fintype X] [Fintype Bit] [Field K] [NumberField K]
    {Q : DigitPrime K} {V : View Plane E} {p : Params} {C u n : ℕ}
    (hu : p.B ^ 500 ≤ u) (hu' : u ≤ p.m)
    (hM : p.M ≤ (p.m : ℝ) ^ C)
    (hX : Fintype.card X ≤ p.m ^ C) (hBit : Fintype.card Bit ≤ p.B ^ 3)
    {U : X → Cell}
    (hwall : ∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
      ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P)
    (L : Idx X n Bit p → Low Q E)
    (hh : ∀ k, (L k).h ≤ (p.B : ℝ) ^ 403)
    (hv : ∀ k, (L k).v = p.V)
    (hc : ∀ k, (L k).cell = U k.1)
    (hs : ∀ k, (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u)
    (hS : ∀ k, (L k).S.card = 1)
    (hholds : ∀ k, V.center.HoldsOn (L k).cell (L k).x) :
    LowOK V n L (p.m * (u : ℝ) ^ 10) ((p.m : ℝ) ^ (100 * (C + 1))) where
  holds := hholds
  budget := by
    have hq : (1000000 : ℝ) ≤ p.q := by exact_mod_cast p.q_lower
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
    have hm_nat : 1 ≤ p.m := (pow_pos hB0 500).trans_le p.m_lower
    have hm : (1 : ℝ) ≤ p.m := by exact_mod_cast hm_nat
    have hM1 : (1000000 : ℝ) ≤ p.M := by linarith [p.M_lower]
    have hz : 2 * p.V ≤ p.Z := by
      unfold Params.V Params.Z
      have hmM : (2 : ℝ) ≤ p.m * p.M := by nlinarith
      calc 2 * ((p.m : ℝ) * p.M) ^ 40
          ≤ ((p.m : ℝ) * p.M) ^ 20 * ((p.m : ℝ) * p.M) ^ 40 :=
            mul_le_mul_of_nonneg_right (hmM.trans (le_self_pow₀ (by linarith) (by decide))) (by positivity)
        _ = ((p.m : ℝ) * p.M) ^ 60 := by ring
    have bound (j) : ∑ a, (L (a, j)).budget ≤ (2 : ℕ) * ((p.m * (u : ℝ) ^ 2) * 2) := by
      refine Low.sum_budget_le _ ?_ (by positivity) (fun a => ?_)
      · intro P
        obtain ⟨t, ht, hw⟩ := hwall P
        refine ⟨t, ht, fun a ha => ?_⟩
        rw [hv, hc]
        exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (hw a ha)
      · have hhu : (1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3 ≤ u := by
          have h1 : (1 : ℝ) ≤ (p.B : ℝ) ^ 403 := one_le_pow₀ (by linarith)
          have h2 : (1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3 ≤ (p.B : ℝ) ^ 407 := by
            calc (1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3
                ≤ (p.B * (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
              _ = (p.B : ℝ) ^ 407 := by ring
          have hu' : (p.B : ℝ) ^ 500 ≤ u := by exact_mod_cast hu
          exact h2.trans ((pow_le_pow_right₀ (by linarith) (by decide)).trans hu')
        rw [div_eq_mul_inv]
        calc (1 + (L (a, j)).h) * (L (a, j)).s⁻¹
            ≤ (1 + (p.B : ℝ) ^ 403) * (p.m * (p.B : ℝ) ^ 3 * u) :=
              mul_le_mul (by linarith [hh (a, j)]) (hs (a, j))
                (inv_nonneg.mpr (L (a, j)).s_pos.le) (by positivity)
          _ = p.m * ((1 + (p.B : ℝ) ^ 403) * (p.B : ℝ) ^ 3) * u := by ring
          _ ≤ p.m * u * u := by gcongr
          _ = p.m * (u : ℝ) ^ 2 := by ring
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    have h4 : 4 * (Fintype.card Bit : ℝ) * p.B ≤ (u : ℝ) ^ 8 := by
      have hBitR : (Fintype.card Bit : ℝ) ≤ (p.B : ℝ) ^ 3 := by exact_mod_cast hBit
      have huR : (p.B : ℝ) ^ 500 ≤ u := by exact_mod_cast hu
      have hu1 : (1 : ℝ) ≤ u := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ p.B)).trans huR
      calc 4 * (Fintype.card Bit : ℝ) * p.B
          ≤ p.B * (p.B : ℝ) ^ 3 * p.B := by gcongr; linarith
        _ = (p.B : ℝ) ^ 5 := by ring
        _ ≤ (p.B : ℝ) ^ 500 := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ u := huR
        _ ≤ (u : ℝ) ^ 8 := le_self_pow₀ hu1 (by decide)
    calc ((n * (Fintype.card Bit * p.B) : ℕ) : ℝ) * ((2 : ℕ) * (p.m * (u : ℝ) ^ 2 * 2))
        = (n : ℝ) * p.m * (u : ℝ) ^ 2 * (4 * (Fintype.card Bit : ℝ) * p.B) := by push_cast; ring
      _ ≤ (n : ℝ) * p.m * (u : ℝ) ^ 2 * (u : ℝ) ^ 8 := by gcongr
      _ = (n : ℝ) * (p.m * (u : ℝ) ^ 10) := by ring
  card := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hB1 : 1 ≤ p.B := hB0
    have hm1 : 1 ≤ p.m := (pow_pos hB0 500).trans_le p.m_lower
    have hnat : Fintype.card X * (n * (Fintype.card Bit * p.B)) ≤
        n * p.m ^ (100 * (C + 1)) := by
      have h1 : Fintype.card X * (Fintype.card Bit * p.B) ≤ p.m ^ (100 * (C + 1)) := by
        calc Fintype.card X * (Fintype.card Bit * p.B)
            ≤ p.m ^ C * (p.B ^ 3 * p.B) :=
              Nat.mul_le_mul hX (Nat.mul_le_mul_right _ hBit)
          _ = p.m ^ C * p.B ^ 4 := by ring
          _ ≤ p.m ^ C * p.B ^ 500 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by decide))
          _ ≤ p.m ^ C * p.m := Nat.mul_le_mul_left _ p.m_lower
          _ = p.m ^ (C + 1) := by ring
          _ ≤ p.m ^ (100 * (C + 1)) := Nat.pow_le_pow_right hm1 (by omega)
      calc Fintype.card X * (n * (Fintype.card Bit * p.B))
          = n * (Fintype.card X * (Fintype.card Bit * p.B)) := by ring
        _ ≤ n * p.m ^ (100 * (C + 1)) := Nat.mul_le_mul_left _ h1
    exact_mod_cast hnat
  v_le k := by
    rw [hv]
    have hm1 : (1 : ℝ) ≤ p.m := by
      have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
      exact_mod_cast (pow_pos hB0 500).trans_le p.m_lower
    have hM0 : 0 ≤ p.M := le_trans (by positivity) p.M_lower
    unfold Params.V
    calc ((p.m : ℝ) * p.M) ^ 40
        ≤ ((p.m : ℝ) * (p.m : ℝ) ^ C) ^ 40 := by gcongr
      _ = (p.m : ℝ) ^ (40 * (C + 1)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ (p.m : ℝ) ^ (100 * (C + 1)) := pow_le_pow_right₀ hm1 (by omega)
  inv_s_le k := by
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hB1 : 1 ≤ p.B := hB0
    have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast (pow_pos hB0 500).trans_le p.m_lower
    have hB3 : (p.B : ℝ) ^ 3 ≤ p.m := by
      exact_mod_cast (Nat.pow_le_pow_right hB1 (by decide : 3 ≤ 500)).trans p.m_lower
    have huR : (u : ℝ) ≤ p.m := by exact_mod_cast hu'
    calc (L k).s⁻¹ ≤ p.m * (p.B : ℝ) ^ 3 * u := hs k
      _ ≤ p.m * p.m * p.m := by gcongr
      _ = (p.m : ℝ) ^ 3 := by ring
      _ ≤ (p.m : ℝ) ^ (100 * (C + 1)) := pow_le_pow_right₀ hm1 (by omega)
  card_S_le k := by
    rw [hS]
    have hB0 : 0 < p.B := lt_of_lt_of_le (by decide) (p.q_lower.trans p.B_lower)
    have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast (pow_pos hB0 500).trans_le p.m_lower
    simpa using one_le_pow₀ hm1
variable {K : Type} [Field K] [NumberField K]
private def pads (Q : DigitPrime K) {I : Type} [Finite I] (sites : I → Finset Plane) :
    View Plane (I → ZMod Q.q) :=
  View.pi (fun i => View.copies (sites i) id)
private lemma pads_withLows {I E : Type} [Finite I] {Q : DigitPrime K} (V : View Plane E)
    (L : I → Low Q (E × (I → ZMod Q.q)))
    (hr : ∀ k e, (L k).res e = e.2 k) :
    (V.prod (pads Q (fun k => (L k).cell.vertices))).withLows L =
      V.prod (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) := by
  apply View.ext; intro _ _ _
  simp only [pads, View.rel_withLows, View.rel_prod, View.rel_pi,
    View.rel_copies, id_eq, hr, Finset.mem_insert,
    or_imp, forall_and, and_assoc]
  exact and_congr_right fun _ => and_comm
private lemma price {I E : Type} [Fintype I]
    {Q : DigitPrime K} (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (L : I → Low Q E) :
    J.center (pads Q (fun k => insert (L k).dest (L k).cell.vertices)) =
      H.center (pads Q (fun k => (L k).cell.vertices)) + charge L := by
  unfold pads charge
  rw [Price.center_pi, Price.center_pi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Price.center_copies, Price.center_copies, Nat.card_zmod,
    ← Cell.width_hull, ← Cell.width_hull, Cell.hull_insert,
    Cell.hull_vertices, Low.charge_eq, sup_comm]
  ring
variable {p : Params} {Q : DigitPrime K}
private def height (Q : DigitPrime K) (p : Params) : ℝ := (p.B : ℝ) ^ 2 + p.r * Q.c
private lemma low_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B)
    {b : 𝓞 K} (hb : b = 0 ∨ b = 1) (x : ZMod Q.q) :
    WidthLE (Q.β p.r * b + Q.repOne x) (height Q p) := by
  have wb : WidthLE b 0 := by
    rcases hb with rfl | rfl
    · exact .zero
    · exact .one
  refine ((Q.width_β p.r).mul wb).add_of_le (Q.width_repOne x) ?_
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
  have hrc : 0 ≤ (p.r : ℝ) * Q.c := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
  have h1 : Real.exp ((p.r : ℝ) * Q.c + Q.C + 0) ≤ Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) :=
    Real.exp_le_exp.mpr (by linarith [hq.1])
  have h2 : Real.exp (Q.c + Q.C) ≤ Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) :=
    Real.exp_le_exp.mpr (by linarith [hq.1, hq.2])
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold height
  calc Real.exp ((p.r : ℝ) * Q.c + Q.C + 0) + Real.exp (Q.c + Q.C)
      ≤ 2 * Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) := by linarith
    _ ≤ Real.exp 1 * Real.exp ((p.r : ℝ) * Q.c + 2 * p.B) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = Real.exp (1 + ((p.r : ℝ) * Q.c + 2 * p.B)) := (Real.exp_add ..).symm
    _ ≤ Real.exp ((p.B : ℝ) ^ 2 + (p.r : ℝ) * Q.c) := Real.exp_le_exp.mpr (by nlinarith)
private lemma pad_width (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) (x : ZMod Q.q) :
    WidthLE (Q.repOne x) ((p.B : ℝ) ^ 2) :=
  (Q.width_repOne x).mono <| by
    have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast p.q_lower.trans p.B_lower
    nlinarith [hq.1, hq.2]
private lemma basic_bounds (hq : Q.C ≤ p.B ∧ Q.c ≤ p.B) {u : ℕ} (hu : p.B ^ 500 ≤ u) :
    0 < p.V ∧ 0 < (u : ℝ) ∧ 0 < p.r ∧
    p.r * Q.c ≤ (p.B : ℝ) ^ 402 ∧ 0 ≤ height Q p ∧ height Q p ≤ (p.B : ℝ) ^ 403 := by
  have hB_nat : 1000000 ≤ p.B := p.q_lower.trans p.B_lower
  have hB : (1000000 : ℝ) ≤ p.B := by exact_mod_cast hB_nat
  have hq0 : (0 : ℝ) < p.q := by exact_mod_cast lt_of_lt_of_le (by decide) p.q_lower
  have hm0 : 0 < p.m := (pow_pos (by omega : 0 < p.B) 500).trans_le p.m_lower
  have hM0 : 0 < p.M := by linarith [p.M_lower]
  have hu0 : 0 < u := (pow_pos (by omega : 0 < p.B) 500).trans_le hu
  have hr_pos : 0 < p.r := pow_pos (by omega : 0 < p.B) 400
  have heta : (p.r : ℝ) * Q.c ≤ (p.B : ℝ) ^ 402 := by
    unfold Params.r
    calc ((p.B ^ 400 : ℕ) : ℝ) * Q.c = (p.B : ℝ) ^ 400 * Q.c := by push_cast; rfl
      _ ≤ (p.B : ℝ) ^ 400 * p.B := mul_le_mul_of_nonneg_left hq.2 (by positivity)
      _ = (p.B : ℝ) ^ 401 := by ring
      _ ≤ (p.B : ℝ) ^ 402 := pow_le_pow_right₀ (by linarith) (by decide)
  have hh0 : 0 ≤ height Q p := by
    unfold height
    exact add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)
  have hh : height Q p ≤ (p.B : ℝ) ^ 403 := by
    unfold height
    have hB2 : (p.B : ℝ) ^ 2 ≤ (p.B : ℝ) ^ 402 := pow_le_pow_right₀ (by linarith) (by decide)
    calc (p.B : ℝ) ^ 2 + (p.r : ℝ) * Q.c
        ≤ 2 * (p.B : ℝ) ^ 402 := by linarith
      _ ≤ p.B * (p.B : ℝ) ^ 402 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p.B : ℝ) ^ 403 := by ring
  exact ⟨by unfold Params.V; positivity, by exact_mod_cast hu0, hr_pos, heta, hh0, hh⟩
end Bits.Build
open Bits Build in
theorem bits_thm : BitsThm := by
  intro K _ _ Q
  have hlarge : ∀ᶠ B : ℕ in atTop, Q.C ≤ B ∧ Q.c ≤ B :=
    (eventually_ge_atTop ⌈max Q.C Q.c⌉₊).mono fun B hB => by
      have h : max Q.C Q.c ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hB)
      exact ⟨(le_max_left ..).trans h, (le_max_right ..).trans h⟩
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlarge.and (expansion K))
  refine ⟨B₀, ?_⟩
  intro p hp heq C u hu hu' hM E _ V n X _ hX x U wx hx hwall
  obtain ⟨hq, ⟨d⟩⟩ := hB₀ p.B hp
  obtain ⟨hv, hu₀, hr, heta, hh₀, hh⟩ := basic_bounds hq hu
  have hq₁ : (1 : ℝ) < Q.q := by exact_mod_cast Q.prime_q.one_lt
  let I := Idx X n d.Idx p
  let Fresh := I → ZMod Q.q
  let fresh : View Plane Fresh := pads Q (fun k : I => (U k.1).vertices)
  let bit a j b (e : E × Fresh) := d.bit b (x a j e.1)
  let pad (k : I) (e : E × Fresh) := Q.repOne (e.2 k)
  have bit_held a j b : (V.prod fresh).center.HoldsOn (U a) (bit a j b) :=
    ((hx a j).map (d.bit b)).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1)
  have pad_held k : (V.prod fresh).center.HoldsOn (U k.1) (pad k) := by
    rw [← (U k.1).convexHull_vertices]
    exact View.HoldsOn.convexHull fun _ hvtx =>
      .actual fun _ _ h => congrArg Q.repOne (h.1.2 k hvtx)
  have F (i) := freq_pos p hu₀ i
  have F' (i) := lt_mul_of_one_lt_left (F i) hq₁
  let band (i) := Band.single (F i) (F' i)
  let L (k : I) : Low Q (E × Fresh) :=
    { x := fun e => Q.β p.r * bit k.1 k.2.1 k.2.2.1 e + pad k e
      h := height Q p
      cell := U k.1
      S := band k.2.2.2
      s := freq p u k.2.2.2
      v := p.V
      h_nonneg := hh₀
      width := fun _ => Build.low_width hq (d.bits _ _) _
      fundamental := Band.fundamental_single (F _) (F' _) hq₁ rfl
      s_pos := F _
      s_le := by simp only [band, Band.carrier_single]; exact fun {_} h => h.1
      v_pos := hv }
  have res (k e) : (L k).res e = e.2 k := by
    simp only [Low.res, L, pad, Function.comp_apply, map_add, map_mul,
      Q.res_eq_zero.mpr (Q.α_dvd_β hr), zero_mul, zero_add, Q.res_repOne]
  refine ⟨{
    Fresh := Fresh
    fresh := fresh
    freshPlus := pads Q (fun k => insert (L k).dest (L k).cell.vertices)
    Bit := d.Idx
    bit := bit
    c := d.c
    card_le := d.card_le
    rep := fun _ _ _ => d.rep _ (wx _ _ _)
    c_width := d.width
    bit_idem := fun _ _ _ _ => d.bits _ _
    bit_held := bit_held
    pad := fun a j b i => pad (a, j, b, i)
    pad_width := fun _ _ _ _ _ => Build.pad_width hq _
    pad_held := fun a j b i => pad_held (a, j, b, i)
    pad_at := ?_
    low := L
    lowOK := ?_
    low_x := fun _ _ _ _ _ => rfl
    low_width := fun k => (L k).width
    eta_le := heta
    low_cell := fun _ => rfl
    low_v := fun _ => rfl
    cover := ?_
    withLows_eq := pads_withLows V L res
    price := fun H J => Build.price H J L }⟩
  · intro a j b i e e' h
    exact congrArg Q.repOne (h.1.2 (a, j, b, i) (Finset.mem_insert_self ..))
  · exact Build.lowOK hu hu' hM hX d.card_le hwall L (fun _ => hh)
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_freq_le p hu₀ _)
      (fun _ => Band.card_single (F _) (F' _))
      (fun k => (bit_held k.1 k.2.1 k.2.2.1).map₂ (pad_held k)
        (fun b a => Q.β p.r * b + a))
  · intro l hl hl'
    obtain ⟨i, hi⟩ := exists_good_freq p hu₀ (by exact_mod_cast hu') hl hl'
    refine ⟨i, fun s hs hs' => ?_⟩
    obtain ⟨hlo, hhi, h⟩ := hi s hs hs'
    refine ⟨fun _ _ _ => ?_, h⟩
    change l * s ∈ interior (band i).carrier
    unfold band
    rw [Band.carrier_single, interior_Icc, heq]
    exact ⟨hlo, hhi⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Digit ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Primes
theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit bits_thm (jobThm split) hq lo seeds
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end


theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H4_R1.H1 := by
  intro hFR hF K _ _ Q hq sa H J hP
  haveI := hFR
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.digit hF hP Q hq sa H J
