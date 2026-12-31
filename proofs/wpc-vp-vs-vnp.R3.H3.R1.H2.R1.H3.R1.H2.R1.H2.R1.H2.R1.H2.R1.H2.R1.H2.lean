import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- 
源自 anthropics/formal-math 的 vp-vnp 目录，版本 6bb031d7ecd6f25331359cd20e5d4333f389da9b。
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
保留精确 Hamilton 圈下界所需部分，将实例标记改写为实例声明，展开局部矩阵化简，
对给定的域直接应用两种情形的估计，再与任意给定次数比较。
-/

/- 在明确给出有限交换恒等式的条件下，使用程序切分、对角化和统一电路模拟。
为本题改写交换恒等式的输入接口，并将增长率转为逐个自然数次数的下界。 -/

-- Nc.LowDegree
section
namespace Nc
open Finset
section Circuits
variable {F : Type*} [CommSemiring F] {σ : Type*}
def IsStep (l : ℕ → MvPolynomial σ F) (k : ℕ) : Prop :=
  (∃ i : σ, l k = MvPolynomial.X i) ∨ (∃ a : F, l k = MvPolynomial.C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)
def Computes (p : MvPolynomial σ F) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial σ F, (∀ k < s, IsStep l k) ∧ ∃ k < s, l k = p
end Circuits
variable {F : Type*} [Field F] {σ : Type*} {s : ℕ}
section Proof
noncomputable def line (u : σ → F) : MvPolynomial σ F →ₐ[F] Polynomial F :=
  MvPolynomial.aeval fun l => Polynomial.C (u l) * Polynomial.X
theorem eval_one_line (u : σ → F) (p : MvPolynomial σ F) :
    (line u p).eval 1 = MvPolynomial.eval u p := by
  have : ((Polynomial.evalRingHom (1 : F)).comp (line u).toRingHom) =
      (MvPolynomial.eval u : MvPolynomial σ F →+* F) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [line]
    · intro i; simp [line]
  exact DFunLike.congr_fun this p
end Proof
end Nc
end

-- Nc.PermValiant
section
namespace Nc
open Finset MvPolynomial
variable {F : Type*} [Field F]
variable {ι α θ : Type*} [Fintype ι] [Fintype α] [Fintype θ] [DecidableEq ι] [DecidableEq α] [DecidableEq θ]
def IsAffine (p : MvPolynomial ι F) : Prop := (∃ b, p = C b) ∨ ∃ i a b, p = C a * X i + C b
section Proof
noncomputable def affIn (o : Option ι) : Submodule F (MvPolynomial ι F) :=
  match o with
  | none => Submodule.span F {1}
  | some i => Submodule.span F {X i, 1}
omit [Fintype ι] [DecidableEq ι] in
theorem one_mem_affIn (o : Option ι) : (1 : MvPolynomial ι F) ∈ affIn (F := F) o := by
  cases o
  · exact Submodule.subset_span rfl
  · exact Submodule.subset_span (by simp)
omit [Fintype ι] [DecidableEq ι] in
theorem C_mem_affIn (o : Option ι) (b : F) : (C b : MvPolynomial ι F) ∈ affIn (F := F) o := by
  have := (affIn (F := F) o).smul_mem b (one_mem_affIn o)
  rwa [MvPolynomial.smul_eq_C_mul, mul_one] at this
end Proof
section Circuits
omit [Fintype ι] [DecidableEq ι] in
theorem Computes.aeval {κ : Type*} {p : MvPolynomial κ F} {s : ℕ} (h : Computes p s)
    (E : κ → MvPolynomial ι F) (hE : ∀ k, IsAffine (E k)) : Computes (MvPolynomial.aeval E p) (5 * s) := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  have hblock : ∀ n, n < s → ∃ b : ℕ → MvPolynomial ι F, b 4 = MvPolynomial.aeval E (l n) ∧
      ∀ m : ℕ → MvPolynomial ι F, (∀ i < n, m (5 * i + 4) = MvPolynomial.aeval E (l i)) →
        (∀ t < 5, m (5 * n + t) = b t) → ∀ t < 5, IsStep m (5 * n + t) := by
    intro n hn
    have hconst : ∀ a : F, ∃ b : ℕ → MvPolynomial ι F, b 4 = C a ∧
      ∀ m : ℕ → MvPolynomial ι F, (∀ i < n, m (5 * i + 4) = MvPolynomial.aeval E (l i)) →
        (∀ t < 5, m (5 * n + t) = b t) → ∀ t < 5, IsStep m (5 * n + t) := fun a =>
      ⟨fun _ => C a, rfl, fun m _ hb t ht => Or.inr (Or.inl ⟨a, hb t ht⟩)⟩
    rcases hl n hn with ⟨x, hx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · rw [hx, aeval_X]
      rcases hE x with ⟨b, hb⟩ | ⟨i, a, b, hab⟩
      · rw [hb]
        exact hconst b
      · rw [hab]
        refine ⟨fun t => if t = 0 then C a else if t = 1 then X i else if t = 2 then C a * X i else
          if t = 3 then C b else C a * X i + C b, rfl, fun m _ hm t ht => ?_⟩
        have h0 := hm 0 (by omega)
        have h1 := hm 1 (by omega)
        have h2 := hm 2 (by omega)
        have h3 := hm 3 (by omega)
        have h4 := hm 4 (by omega)
        simp only [if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, one_ne_zero,
          Nat.reduceEqDiff] at h0 h1 h2 h3 h4
        interval_cases t
        · exact Or.inr (Or.inl ⟨a, h0⟩)
        · exact Or.inl ⟨i, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨5 * n + 0, by omega, 5 * n + 1, by omega, by rw [h0, h1, h2]⟩))
        · exact Or.inr (Or.inl ⟨b, h3⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨5 * n + 2, by omega, 5 * n + 3, by omega, by rw [h2, h3, h4]⟩))
    · rw [ha, algHom_C]
      exact hconst a
    · refine ⟨fun t => if t = 4 then MvPolynomial.aeval E (l n) else 0, rfl, fun m hprev hm t ht => ?_⟩
      by_cases h4 : t = 4
      · subst h4
        refine Or.inr (Or.inr (Or.inl ⟨5 * i + 4, by omega, 5 * j + 4, by omega, ?_⟩))
        have h4 : m (5 * n + 4) = MvPolynomial.aeval E (l n) := hm 4 (by omega)
        rw [h4, hprev i hi, hprev j hj, e, map_add]
      · exact Or.inr (Or.inl ⟨0, (hm t ht).trans ((if_neg h4).trans (map_zero C).symm)⟩)
    · refine ⟨fun t => if t = 4 then MvPolynomial.aeval E (l n) else 0, rfl, fun m hprev hm t ht => ?_⟩
      by_cases h4 : t = 4
      · subst h4
        refine Or.inr (Or.inr (Or.inr ⟨5 * i + 4, by omega, 5 * j + 4, by omega, ?_⟩))
        have h4 : m (5 * n + 4) = MvPolynomial.aeval E (l n) := hm 4 (by omega)
        rw [h4, hprev i hi, hprev j hj, e, map_mul]
      · exact Or.inr (Or.inl ⟨0, (hm t ht).trans ((if_neg h4).trans (map_zero C).symm)⟩)
  choose! b hb4 hb using hblock
  refine ⟨fun q => b (q / 5) (q % 5), fun q hq => ?_, 5 * k + 4, by omega, ?_⟩
  · have hlt : q % 5 < 5 := Nat.mod_lt _ (by omega)
    have := hb (q / 5) (by omega) (fun q => b (q / 5) (q % 5)) (fun i hi => ?_) (fun t ht => ?_) (q % 5) hlt
    · rwa [Nat.div_add_mod] at this
    · have e1 : (5 * i + 4) / 5 = i := by omega
      have e2 : (5 * i + 4) % 5 = 4 := by omega
      simp only [e1, e2]
      exact hb4 i (by omega)
    · have e1 : (5 * (q / 5) + t) / 5 = q / 5 := by omega
      have e2 : (5 * (q / 5) + t) % 5 = t := by omega
      simp only [e1, e2]
  · have e1 : (5 * k + 4) / 5 = k := by omega
    have e2 : (5 * k + 4) % 5 = 4 := by omega
    simp only [e1, e2]
    exact hb4 k hk
end Circuits
end Nc
end

-- Nc.Rate.Defs
section
namespace Nc
open Finset MvPolynomial
def GridComplete (F : Type) [Field F] (G : ∀ S : ℕ, MvPolynomial (Fin S × Fin S) F) (κ : ℕ) : Prop :=
  ∀ {ι N V W' : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Fintype W'] [DecidableEq W']
    (v : N → V) (w : N → W'), Function.Surjective v → Function.Surjective w →
    ∀ (W : N → Bool → Bool → MvPolynomial ι F) (o : W' → Option ι),
    (∀ n x r, W n x r ∈ affIn (F := F) (o (w n))) → ∀ S : ℕ, κ * Fintype.card N ≤ S →
    ∃ M : Fin S × Fin S → MvPolynomial ι F, (∀ q, IsAffine (M q)) ∧
      aeval M (G S) = ∑ x : V → Bool, ∑ r : W' → Bool, ∏ n, W n (x (v n)) (r (w n))
end Nc
end
-- Nc.Flag.Len
section
open Finset Matrix
namespace Nc.Flag
structure Len (G : Type*) [Group G] where
  val : G → ℝ
  one' : val 1 = 0
  inv' : ∀ g, val g⁻¹ = val g
  mul' : ∀ g h, val (g * h) ≤ val g + val h
namespace Len
variable {G : Type*} [Group G] (l : Len G)
theorem nonneg (g : G) : 0 ≤ l.val g := by
  have h := l.mul' g g⁻¹
  rw [mul_inv_cancel, l.one', l.inv'] at h
  linarith
theorem conj (g h : G) : l.val (g * h * g⁻¹) ≤ 2 * l.val g + l.val h := by
  have h1 := l.mul' (g * h) g⁻¹
  have h2 := l.mul' g h
  rw [l.inv'] at h1
  linarith
end Len
abbrev F2 := ZMod 2
end Nc.Flag
end
-- Nc.WidePerm
section
namespace Nc
open Finset MvPolynomial
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
section Wide
variable {α θ : Type*} [Fintype α] [DecidableEq α] [Fintype θ] [DecidableEq θ]
def wideSum (lits : θ → List ((ι ⊕ α) × Bool)) (w : θ → F) (x : ι → Bool) : F :=
  ∑ a : α → Bool, ∏ i, if ∀ l ∈ lits i, Sum.elim x a l.1 = l.2 then w i else 1
noncomputable def mlExtC (c : F) (f : (ι → Bool) → F) : MvPolynomial ι F :=
  ∑ u : ι → Bool, C (f u) * ∏ i, if u i then X i else 1 - C c * X i
end Wide
section Proj
variable {F ι α θ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype θ]
  [DecidableEq θ] {G : ∀ S, MvPolynomial (Fin S × Fin S) F} {κ : ℕ}
end Proj
end Nc
end
-- Paper.Grids
section
namespace Paper
open Finset MvPolynomial Nc
noncomputable def clauseSum {R V K : Type} [CommRing R] [Fintype V] [DecidableEq V] [Fintype K]
    (lits : K → List (V × Bool)) (wt : K → R) : R :=
  ∑ x : V → Bool, ∏ κ, if ∀ l ∈ lits κ, x l.1 = l.2 then wt κ else 1
theorem clauses_of_complete {F : Type} [Field F] {G : ∀ S, MvPolynomial (Fin S × Fin S) F} {c : ℕ}
    (hG : GridComplete F G c) {ι V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (lits : K → List (V × Bool)) (hne : ∀ κ, lits κ ≠ []) (hocc : ∀ b, ∃ κ, ∃ l ∈ lits κ, l.1 = b)
    (wt : K → MvPolynomial ι F) (hwt : ∀ κ, (∃ i, wt κ = X i) ∨ ∃ a, wt κ = C a) {S : ℕ}
    (hS : c * ∑ κ, (lits κ).length ≤ S) :
    ∃ M : Fin S × Fin S → MvPolynomial ι F, (∀ q, IsAffine (M q)) ∧ aeval M (G S) = clauseSum lits wt := by
  classical
  let N := Σ κ, Fin (lits κ).length
  let v : N → V := fun n => ((lits n.1).get n.2).1
  let W : N → Bool → Bool → MvPolynomial ι F := fun n x r =>
    if r then (if x = ((lits n.1).get n.2).2 then (if n.2.1 = 0 then wt n.1 - 1 else 1) else 0) else 1
  let o : K → Option ι := fun κ => if h : ∃ i, wt κ = X i then some h.choose else none
  have hwt' : ∀ κ, wt κ ∈ affIn (F := F) (o κ) := by
    intro κ
    by_cases h : ∃ i, wt κ = X i
    · have key : ∀ i, wt κ = X i → wt κ ∈ affIn (F := F) (some i) := fun i e => by
        rw [e]
        exact Submodule.subset_span (by simp)
      rw [show o κ = some h.choose from dif_pos h]
      exact key _ h.choose_spec
    · obtain ⟨a, ha⟩ := (hwt κ).resolve_left h
      rw [ha]
      exact C_mem_affIn _ _
  have hv : Function.Surjective v := by
    intro b
    obtain ⟨κ, l, hl, rfl⟩ := hocc b
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hl
    exact ⟨⟨κ, i⟩, rfl⟩
  have hW : ∀ n x r, W n x r ∈ affIn (F := F) (o n.1) := fun n x r => by
    simp only [W]
    split_ifs
    · exact Submodule.sub_mem _ (hwt' _) (one_mem_affIn _)
    · exact one_mem_affIn _
    · exact Submodule.zero_mem _
    · exact one_mem_affIn _
  obtain ⟨M, hM, he⟩ := hG v (fun n : N => n.1) hv (fun κ => ⟨⟨κ, ⟨0, List.length_pos_iff.2 (hne κ)⟩⟩, rfl⟩) W o
    hW S (by simpa [N] using hS)
  · refine ⟨M, hM, he.trans (Finset.sum_congr rfl fun x _ => ?_)⟩
    have hp : ∀ r : K → Bool, ∏ n : N, W n (x (v n)) (r n.1) =
        ∏ κ, ∏ i : Fin (lits κ).length, W ⟨κ, i⟩ (x (v ⟨κ, i⟩)) (r κ) := fun r => Fintype.prod_sigma _
    simp only [hp]
    rw [← Fintype.prod_sum fun κ b => ∏ i : Fin (lits κ).length, W ⟨κ, i⟩ (x (v ⟨κ, i⟩)) b]
    refine Finset.prod_congr rfl fun κ _ => ?_
    have hpos := List.length_pos_iff.2 (hne κ)
    rw [Fintype.sum_bool]
    simp only [W, if_true, Bool.false_eq_true, if_false, Finset.prod_const_one]
    by_cases hall : ∀ l ∈ lits κ, x l.1 = l.2
    · rw [if_pos hall]
      have : ∀ i : Fin (lits κ).length, x ((lits κ).get i).1 = ((lits κ).get i).2 := fun i => hall _ (List.get_mem _ _)
      simp only [v, this, if_true]
      rw [Finset.prod_eq_single (⟨0, hpos⟩ : Fin (lits κ).length)]
      · simp
      · intro i _ hi
        exact if_neg fun h => hi (Fin.ext h)
      · simp
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨l, hl, hne'⟩ := hall
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hl
      rw [Finset.prod_eq_zero (mem_univ i) (if_neg hne'), zero_add]
end Paper
end

-- Nc.Final.CClasses
section
namespace Nc
open Finset
section Size
variable {F : Type*} [CommSemiring F] {X Y : Type*}
theorem Computes.mono {p : MvPolynomial X F} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, a, ha, rfl⟩ := h
  refine ⟨fun k => if k < s then l k else MvPolynomial.C 0, fun k hk => ?_, a, by omega, if_pos ha⟩
  by_cases h : k < s
  · have e : ∀ i < k, (if i < s then l i else MvPolynomial.C 0) = l i := fun i hi => if_pos (by omega)
    rcases hl k h with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
    · exact Or.inl ⟨i, by simp only [h, if_true, h1]⟩
    · exact Or.inr (Or.inl ⟨c, by simp only [h, if_true, h1]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simp only [h, if_true, h1, show i < s by omega, show j < s by omega]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simp only [h, if_true, h1, show i < s by omega, show j < s by omega]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp only [h, if_false]⟩)
def CSize (p : MvPolynomial X F) (s d : ℕ) : Prop := Computes p s ∧ p.totalDegree ≤ d
namespace CSize
theorem const (a : F) : CSize (MvPolynomial.C a : MvPolynomial X F) 1 0 := by
  refine ⟨⟨fun _ => MvPolynomial.C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by omega, rfl⟩, ?_⟩
  rw [MvPolynomial.totalDegree_C]
end CSize
end Size
end Nc
end
-- Nc.Tape.Rep
section
namespace Nc
open Finset Matrix
variable {F : Type*} [CommRing F] {Ω : Type*}
abbrev Series (F Ω : Type*) := List Ω → F
namespace Series
def mul (f g : Series F Ω) : Series F Ω := fun o =>
  ∑ k ∈ range (o.length + 1), f (o.take k) * g (o.drop k)
def one : Series F Ω := fun o => if o = [] then 1 else 0
def kstar (f : Series F Ω) : Series F Ω
  | [] => 1
  | a :: o => ∑ k ∈ range (o.length + 1), f (a :: o.take k) * kstar f (o.drop k)
  termination_by o => o.length
  decreasing_by simp
theorem kstar_nil (f : Series F Ω) : kstar f [] = 1 := by rw [kstar]
theorem kstar_cons (f : Series F Ω) (a : Ω) (o : List Ω) : kstar f (a :: o) =
    ∑ k ∈ range (o.length + 1), f (a :: o.take k) * kstar f (o.drop k) := by rw [kstar]
end Series
theorem elim_dot {α β : Type*} [Fintype α] [Fintype β] (a c : α → F) (b d : β → F) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by simp [dotProduct]
structure Rep (F Ω Q : Type*) where
  lam : Q → F
  mu : Ω → Matrix Q Q F
  gam : Q → F
namespace Rep
variable {Q Q₁ Q₂ : Type*} [Fintype Q] [Fintype Q₁] [Fintype Q₂]
def tail (r : Rep F Ω Q) : List Ω → Q → F
  | [] => r.gam
  | a :: o => r.mu a *ᵥ tail r o
def series (r : Rep F Ω Q) : Series F Ω := fun o => r.lam ⬝ᵥ r.tail o
def add (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) : Rep F Ω (Q₁ ⊕ Q₂) where
  lam := Sum.elim r₁.lam r₂.lam
  mu a := Matrix.fromBlocks (r₁.mu a) 0 0 (r₂.mu a)
  gam := Sum.elim r₁.gam r₂.gam
theorem add_tail (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.add r₂).tail o = Sum.elim (r₁.tail o) (r₂.tail o) := by
  induction o with
  | nil => rfl
  | cons a o ih =>
    simp only [tail, ih]
    simp [add, Matrix.fromBlocks_mulVec]
theorem add_series (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.add r₂).series o = r₁.series o + r₂.series o := by
  rw [series, add_tail]
  simp [series, add]
def mul (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) : Rep F Ω (Q₁ ⊕ Q₂) where
  lam := Sum.elim r₁.lam ((r₁.lam ⬝ᵥ r₁.gam) • r₂.lam)
  mu a := Matrix.fromBlocks (r₁.mu a) (Matrix.vecMulVec (r₁.mu a *ᵥ r₁.gam) r₂.lam) 0 (r₂.mu a)
  gam := Sum.elim 0 r₂.gam
theorem mul_tail (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.mul r₂).tail o = Sum.elim
      (∑ k ∈ range o.length, (r₂.series (o.drop (k + 1))) • r₁.tail (o.take (k + 1))) (r₂.tail o) := by
  induction o with
  | nil => simp [tail, mul]
  | cons a o ih =>
    rw [tail, ih]
    simp only [mul, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    congr 1
    rw [List.length_cons, Finset.sum_range_succ']
    congr 1
    · rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [tail, Matrix.mulVec_smul]
    · ext i
      simp [tail, series, Matrix.vecMulVec_mulVec, mul_comm]
theorem mul_series (r₁ : Rep F Ω Q₁) (r₂ : Rep F Ω Q₂) (o : List Ω) :
    (r₁.mul r₂).series o = Series.mul r₁.series r₂.series o := by
  rw [series, mul_tail, Series.mul, Finset.sum_range_succ']
  have e : (r₁.mul r₂).lam = Sum.elim r₁.lam ((r₁.lam ⬝ᵥ r₁.gam) • r₂.lam) := rfl
  rw [e, elim_dot, dotProduct_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [series, mul_comm]
  · simp [series, tail]
def star (r : Rep F Ω Q) : Rep F Ω (Unit ⊕ Q) where
  lam := Sum.elim 1 0
  mu a := Matrix.fromBlocks
    (Matrix.of fun _ _ => r.lam ⬝ᵥ (r.mu a *ᵥ r.gam)) (Matrix.of fun _ q => (r.lam ᵥ* r.mu a) q)
    (Matrix.of fun q _ => (r.mu a *ᵥ r.gam) q) (r.mu a)
  gam := Sum.elim 1 0
theorem star_tail (r : Rep F Ω Q) (o : List Ω) :
    r.star.tail o = Sum.elim (fun _ => Series.kstar r.series o)
      (∑ k ∈ range o.length, (Series.kstar r.series (o.drop (k + 1))) • r.tail (o.take (k + 1))) := by
  induction o with
  | nil => ext q; rcases q with q | q <;> simp [tail, star, Series.kstar_nil]
  | cons a o ih =>
    rw [tail, ih]
    have h2 : ∑ k ∈ range (a :: o).length, (Series.kstar r.series ((a :: o).drop (k + 1))) •
        r.tail ((a :: o).take (k + 1)) = r.mu a *ᵥ (∑ k ∈ range o.length,
          (Series.kstar r.series (o.drop (k + 1))) • r.tail (o.take (k + 1))) +
          (Series.kstar r.series o) • (r.mu a *ᵥ r.gam) := by
      rw [List.length_cons, Finset.sum_range_succ']
      congr 1
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [tail, Matrix.mulVec_smul]
    simp only [star, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · ext _
      rw [Series.kstar_cons, Finset.sum_range_succ']
      simp only [Pi.add_apply]
      rw [add_comm]
      congr 1
      · have : ∀ v : Q → F, ((Matrix.of fun (_ : Unit) q => (r.lam ᵥ* r.mu a) q) *ᵥ v) () =
            r.lam ⬝ᵥ (r.mu a *ᵥ v) := by
          intro v
          rw [Matrix.dotProduct_mulVec]
          simp [Matrix.mulVec, dotProduct]
        rw [this, Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [series, tail, Matrix.mulVec_smul, mul_comm]
      · simp [series, tail, Matrix.mulVec, dotProduct]
    · rw [h2, add_comm]
      congr 1
      ext q
      simp [Matrix.mulVec, dotProduct, mul_comm]
theorem star_series (r : Rep F Ω Q) (o : List Ω) : r.star.series o = Series.kstar r.series o := by
  rw [series, star_tail]
  have e : r.star.lam = Sum.elim (1 : Unit → F) (0 : Q → F) := rfl
  rw [e, elim_dot]
  simp [dotProduct]
end Rep
end Nc
end

-- Nc.Tape.Rat
section
namespace Nc
open Finset Matrix
variable {F : Type*} [CommRing F] {Ω : Type*}
def RatLe (n : ℕ) (f : Series F Ω) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (r : Rep F Ω Q), Fintype.card Q ≤ n ∧ r.series = f
namespace RatLe
theorem mono {n m : ℕ} {f : Series F Ω} (h : RatLe n f) (hm : n ≤ m) : RatLe m f := by
  obtain ⟨Q, _, r, h1, h2⟩ := h
  exact ⟨Q, _, r, h1.trans hm, h2⟩
theorem zero : RatLe 0 (0 : Series F Ω) :=
  ⟨Empty, inferInstance, ⟨0, 0, 0⟩, by simp, by ext o; simp [Rep.series]⟩
theorem add {n m : ℕ} {f g : Series F Ω} (hf : RatLe n f) (hg : RatLe m g) : RatLe (n + m) (f + g) := by
  obtain ⟨Q₁, _, r₁, h1, rfl⟩ := hf
  obtain ⟨Q₂, _, r₂, h2, rfl⟩ := hg
  refine ⟨Q₁ ⊕ Q₂, inferInstance, r₁.add r₂, by simp; omega, ?_⟩
  ext o
  exact Rep.add_series r₁ r₂ o
theorem mul {n m : ℕ} {f g : Series F Ω} (hf : RatLe n f) (hg : RatLe m g) :
    RatLe (n + m) (Series.mul f g) := by
  obtain ⟨Q₁, _, r₁, h1, rfl⟩ := hf
  obtain ⟨Q₂, _, r₂, h2, rfl⟩ := hg
  refine ⟨Q₁ ⊕ Q₂, inferInstance, r₁.mul r₂, by simp; omega, ?_⟩
  ext o
  exact Rep.mul_series r₁ r₂ o
theorem kstar {n : ℕ} {f : Series F Ω} (hf : RatLe n f) : RatLe (n + 1) (Series.kstar f) := by
  obtain ⟨Q₁, _, r₁, h1, rfl⟩ := hf
  refine ⟨Unit ⊕ Q₁, inferInstance, r₁.star, by simp; omega, ?_⟩
  ext o
  exact Rep.star_series r₁ o
theorem smul {n : ℕ} {f : Series F Ω} (c : F) (hf : RatLe n f) : RatLe n (c • f) := by
  obtain ⟨Q, _, r, h1, rfl⟩ := hf
  refine ⟨Q, _, ⟨c • r.lam, r.mu, r.gam⟩, h1, ?_⟩
  ext o
  have : ∀ o, (⟨c • r.lam, r.mu, r.gam⟩ : Rep F Ω Q).tail o = r.tail o := by
    intro o
    induction o with
    | nil => rfl
    | cons a o ih => simp [Rep.tail, ih]
  simp [Rep.series, this]
theorem one : RatLe 1 (Series.one : Series F Ω) := by
  refine ⟨Unit, inferInstance, ⟨1, 0, 1⟩, by simp, ?_⟩
  ext o
  cases o with
  | nil => simp [Rep.series, Rep.tail, Series.one, dotProduct]
  | cons a o => simp [Rep.series, Rep.tail, Series.one]
theorem sum {ι : Type*} (s : Finset ι) (n : ι → ℕ) (f : ι → Series F Ω) (h : ∀ i ∈ s, RatLe (n i) (f i)) :
    RatLe (∑ i ∈ s, n i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end RatLe
def Series.letter [DecidableEq Ω] (a : Ω) : Series F Ω := fun o => if o = [a] then 1 else 0
theorem RatLe.letter [DecidableEq Ω] (a : Ω) : RatLe 2 (Series.letter a : Series F Ω) := by
  refine ⟨Bool, inferInstance, ⟨fun q => if q then 0 else 1,
    fun b => Matrix.of fun q q' => if b = a ∧ q = false ∧ q' = true then 1 else 0,
    fun q => if q then 1 else 0⟩, by simp, ?_⟩
  ext o
  match o with
  | [] => simp [Rep.series, Rep.tail, Series.letter, dotProduct]
  | [b] =>
    by_cases h : b = a <;> simp [Rep.series, Rep.tail, Series.letter, dotProduct, Matrix.mulVec, h]
  | b :: c :: o =>
    simp [Rep.series, Rep.tail, Series.letter, dotProduct, Matrix.mulVec]
theorem RatLe.normal {n : ℕ} {f : Series F Ω} (hf : RatLe n f) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Ω → Matrix Q Q F) (i e : Q),
      Fintype.card Q ≤ n + 2 ∧ ∀ o : List Ω, o ≠ [] → (o.map mu).prod i e = f o := by
  classical
  obtain ⟨Q, _, r, h1, rfl⟩ := hf
  let mu : Ω → Matrix (Option (Option Q)) (Option (Option Q)) F := fun a => Matrix.of fun q q' =>
    match q, q' with
    | none, none => 0
    | none, some none => r.lam ⬝ᵥ (r.mu a *ᵥ r.gam)
    | none, some (some q') => (r.lam ᵥ* r.mu a) q'
    | some none, _ => 0
    | some (some _), none => 0
    | some (some q), some none => (r.mu a *ᵥ r.gam) q
    | some (some q), some (some q') => r.mu a q q'
  refine ⟨Option (Option Q), inferInstance, inferInstance, mu, none, some none, by simp; omega, ?_⟩
  have key : ∀ o : List Ω, ∀ q, o ≠ [] → (o.map mu).prod (some (some q)) (some none) = r.tail o q := by
    intro o
    induction o with
    | nil => simp
    | cons a o ih =>
      intro q _
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_option]
      by_cases ho : o = []
      · subst ho
        simp [mu, Rep.tail, Matrix.one_apply]
      · have h0 : (o.map mu).prod (some none) (some none) = 0 := by
          obtain ⟨b, o', rfl⟩ := List.exists_cons_of_ne_nil ho
          rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
          simp [mu]
        simp only [mu, Matrix.of_apply, zero_mul, zero_add] at *
        rw [h0, mul_zero, zero_add, Rep.tail, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun q' _ => by rw [ih q' ho]
  intro o ho
  obtain ⟨a, o, rfl⟩ := List.exists_cons_of_ne_nil ho
  rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_option, Fintype.sum_option]
  by_cases ho : o = []
  · subst ho
    simp [mu, Rep.series, Rep.tail, Matrix.one_apply]
  · have h0 : (o.map mu).prod (some none) (some none) = 0 := by
      obtain ⟨b, o', rfl⟩ := List.exists_cons_of_ne_nil ho
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      simp [mu]
    rw [Finset.sum_congr rfl fun q' _ => by rw [key o q' ho]]
    simp only [mu, Matrix.of_apply, zero_mul, zero_add] at *
    rw [h0, mul_zero, zero_add, Rep.series, Rep.tail, Matrix.dotProduct_mulVec]
    rfl
end Nc
end

-- Nc.Tape.Hat
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def proj (o : List (Z × Γ)) : Z → List Γ := fun z => (o.filter fun a => a.1 = z).map Prod.snd
@[simp] theorem proj_nil : proj ([] : List (Z × Γ)) = fun _ => [] := rfl
theorem proj_append (o₁ o₂ : List (Z × Γ)) (z : Z) : proj (o₁ ++ o₂) z = proj o₁ z ++ proj o₂ z := by
  simp [proj]
theorem proj_cons (a : Z × Γ) (o : List (Z × Γ)) (z : Z) :
    proj (a :: o) z = if a.1 = z then a.2 :: proj o z else proj o z := by
  by_cases h : a.1 = z <;> simp [proj, h]
theorem sum_length_proj (o : List (Z × Γ)) : ∑ z, (proj o z).length = o.length := by
  induction o with
  | nil => simp
  | cons a o ih =>
    have : ∀ z, (proj (a :: o) z).length = (proj o z).length + if a.1 = z then 1 else 0 := by
      intro z
      rw [proj_cons]
      by_cases h : a.1 = z <;> simp [h]
    simp only [this, Finset.sum_add_distrib, ih]
    simp
noncomputable def fib (v : Z → List Γ) : Finset (List (Z × Γ)) :=
  (show {o : List (Z × Γ) | proj o = v}.Finite from
    (List.finite_length_eq (Z × Γ) (∑ z, (v z).length)).subset (by
      rintro o rfl
      exact (sum_length_proj o).symm)).toFinset
theorem mem_fib {v : Z → List Γ} {o : List (Z × Γ)} : o ∈ fib v ↔ proj o = v := by
  simp [fib]
noncomputable def hat (f : Series F (Z × Γ)) (v : Z → List Γ) : F := ∑ o ∈ fib v, f o
def anti (v : Z → List Γ) : Finset ((Z → List Γ) × (Z → List Γ)) :=
  (Fintype.piFinset fun z => range ((v z).length + 1)).image fun k =>
    (fun z => (v z).take (k z), fun z => (v z).drop (k z))
theorem mem_anti {v : Z → List Γ} {p : (Z → List Γ) × (Z → List Γ)} :
    p ∈ anti v ↔ ∀ z, p.1 z ++ p.2 z = v z := by
  simp only [anti, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨k, -, rfl⟩ z
    simp
  · intro h
    refine ⟨fun z => (p.1 z).length, fun z => ?_, ?_⟩
    · rw [← h z]; simp
    · ext1
      · funext z; simp only; rw [← h z]; simp
      · funext z; simp only; rw [← h z]; simp
theorem hat_add (f g : Series F (Z × Γ)) (v : Z → List Γ) : hat (f + g) v = hat f v + hat g v := by
  simp [hat, Finset.sum_add_distrib]
theorem hat_smul (c : F) (f : Series F (Z × Γ)) (v : Z → List Γ) : hat (c • f) v = c * hat f v := by
  simp [hat, Finset.mul_sum]
theorem hat_sum {ι : Type*} (s : Finset ι) (f : ι → Series F (Z × Γ)) (v : Z → List Γ) :
    hat (∑ i ∈ s, f i) v = ∑ i ∈ s, hat (f i) v := by
  simp only [hat, Finset.sum_apply]
  rw [Finset.sum_comm]
theorem hat_one (v : Z → List Γ) :
    hat (Series.one : Series F (Z × Γ)) v = if v = fun _ => [] then 1 else 0 := by
  simp only [hat, Series.one, Finset.sum_ite_eq', mem_fib, proj_nil]
  by_cases h : v = fun _ => []
  · simp [h]
  · simp [h, Ne.symm h]
theorem hat_mul (f g : Series F (Z × Γ)) (v : Z → List Γ) :
    hat (Series.mul f g) v = ∑ p ∈ anti v, hat f p.1 * hat g p.2 := by
  simp only [hat, Series.mul, Finset.sum_mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij'
    (i := fun x _ => ⟨⟨proj (x.1.take x.2), proj (x.1.drop x.2)⟩, x.1.take x.2, x.1.drop x.2⟩)
    (j := fun y _ => ⟨y.2.1 ++ y.2.2, y.2.1.length⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨o, k⟩ h
    simp only [Finset.mem_sigma, mem_fib, Finset.mem_range] at h
    simp only [Finset.mem_sigma, mem_anti, mem_fib, and_true]
    intro z
    rw [← proj_append, List.take_append_drop, h.1]
  · rintro ⟨⟨v₁, v₂⟩, a, b⟩ h
    simp only [Finset.mem_sigma, mem_anti, mem_fib] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Finset.mem_sigma, mem_fib, Finset.mem_range, List.length_append]
    refine ⟨?_, by omega⟩
    funext z
    rw [proj_append, h2, h3]
    exact h1 z
  · rintro ⟨o, k⟩ h
    simp only [Finset.mem_sigma, mem_fib, Finset.mem_range] at h
    simp only [List.take_append_drop, List.length_take, Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨⟨v₁, v₂⟩, a, b⟩ h
    simp only [Finset.mem_sigma, mem_anti, mem_fib] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp [h2, h3]
  · rintro ⟨o, k⟩ h
    rfl
def Series.ne (f : Series F (Z × Γ)) : Series F (Z × Γ) := fun o => if o = [] then 0 else f o
theorem kstar_eq (f : Series F (Z × Γ)) :
    Series.kstar f = Series.one + Series.mul (Series.ne f) (Series.kstar f) := by
  funext o
  cases o with
  | nil => simp [Series.kstar_nil, Series.one, Series.mul, Series.ne]
  | cons a o =>
    rw [Series.kstar_cons, Pi.add_apply, Series.mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [Series.one, Series.ne]
theorem hat_ne (f : Series F (Z × Γ)) (v : Z → List Γ) :
    hat (Series.ne f) v = if v = fun _ => [] then 0 else hat f v := by
  by_cases h : v = fun _ => []
  · rw [if_pos h, hat]
    refine Finset.sum_eq_zero fun o ho => ?_
    rw [mem_fib, h] at ho
    have : o = [] := by
      have := sum_length_proj o
      rw [ho] at this
      simpa using this.symm
    simp [Series.ne, this]
  · rw [if_neg h, hat, hat]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [mem_fib] at ho
    have : o ≠ [] := by rintro rfl; exact h (by rw [← ho]; rfl)
    simp [Series.ne, this]
theorem hat_kstar (f : Series F (Z × Γ)) (v : Z → List Γ) :
    hat (Series.kstar f) v = (if v = fun _ => [] then 1 else 0) +
      ∑ p ∈ (anti v).filter (fun p => p.1 ≠ fun _ => []), hat f p.1 * hat (Series.kstar f) p.2 := by
  conv_lhs => rw [kstar_eq]
  rw [hat_add, hat_one, hat_mul, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hat_ne]
  by_cases h : p.1 = fun _ => [] <;> simp [h]
end Nc
end

-- Nc.Tape.Loop
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def Series.word {Ω : Type*} [DecidableEq Ω] (w : List Ω) : Series F Ω := fun o => if o = w then 1 else 0
theorem RatLe.word {Ω : Type*} [DecidableEq Ω] (w : List Ω) :
    RatLe (2 * w.length + 1) (Series.word w : Series F Ω) := by
  induction w with
  | nil => exact RatLe.one
  | cons a w ih =>
    have h := (RatLe.letter (F := F) a).mul ih
    have e : Series.mul (Series.letter a) (Series.word w) = (Series.word (a :: w) : Series F Ω) := by
      funext o
      cases o with
      | nil => simp [Series.mul, Series.letter, Series.word]
      | cons b o =>
        rw [Series.mul, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
        have : ∀ k, Series.letter (F := F) a ((b :: o).take (k + 1 + 1)) *
            Series.word w ((b :: o).drop (k + 1 + 1)) = if k + 1 ≤ o.length then 0 else
            Series.letter (F := F) a ((b :: o).take (k + 1 + 1)) *
            Series.word w ((b :: o).drop (k + 1 + 1)) := by
          intro k
          split_ifs with hk
          · obtain ⟨c, o, rfl⟩ : ∃ c o', o = c :: o' := by
              cases o with
              | nil => simp at hk
              | cons c o => exact ⟨c, o, rfl⟩
            simp [Series.letter]
          · rfl
        rw [Finset.sum_congr rfl fun k _ => this k]
        rw [Finset.sum_congr rfl (g := fun _ => (0 : F)) (fun k hk => by
          rw [if_pos (by have := Finset.mem_range.1 hk; omega)])]
        simp only [Finset.sum_const_zero, zero_add]
        by_cases hb : b = a
        · subst hb
          by_cases ho : o = w <;> simp [Series.letter, Series.word, ho]
        · simp [Series.letter, Series.word, hb]
    rw [e] at h
    exact h.mono (by simp; omega)
theorem hat_word (w : List (Z × Γ)) (v : Z → List Γ) :
    hat (Series.word w : Series F (Z × Γ)) v = if v = proj w then 1 else 0 := by
  simp only [hat, Series.word, Finset.sum_ite_eq', mem_fib]
  by_cases h : v = proj w
  · simp [h]
  · simp [h, Ne.symm h]
section Loop
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
def Series.body (wd : κ → List (Z × Γ)) (c : κ → F) : Series F (Z × Γ) :=
  ∑ k, c k • Series.word (wd k)
theorem RatLe.body (wd : κ → List (Z × Γ)) (c : κ → F) :
    RatLe (∑ k, (2 * (wd k).length + 1)) (Series.body wd c) :=
  RatLe.sum _ _ _ fun k _ => (RatLe.word (wd k)).smul (c k)
theorem hat_body (wd : κ → List (Z × Γ)) (c : κ → F) (v : Z → List Γ) :
    hat (Series.body wd c) v = ∑ k, if v = proj (wd k) then c k else 0 := by
  rw [Series.body, hat_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hat_smul, hat_word]
  simp
end Loop
section Phases
end Phases
end Nc
end

-- Nc.Tape.Task
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
inductive Ch (S J : Type*) where
  | tp (s : S) (b : Bool)
  | inp (j : J)
  deriving DecidableEq, Fintype
def tup (W : S → List Γ) (u : J → List Γ) : Ch S J → List Γ
  | .tp s _ => W s
  | .inp j => u j
noncomputable def contents (S Γ : Type*) [Fintype S] [DecidableEq S] [Fintype Γ] (t : ℕ) :
    Finset (S → List Γ) :=
  open Classical in
  (Fintype.piFinset fun _ => (List.finite_length_le Γ t).toFinset).filter fun W => ∑ s, (W s).length ≤ t
theorem mem_contents {t : ℕ} {W : S → List Γ} : W ∈ contents S Γ t ↔ ∑ s, (W s).length ≤ t := by
  classical
  simp only [contents, Finset.mem_filter, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun s => ?_, h⟩
    exact (Finset.single_le_sum (f := fun s => (W s).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)).trans h
noncomputable def val (t : ℕ) (P : Series F (Ch S J × Γ)) (u : J → List Γ) : F :=
  ∑ W ∈ contents S Γ t, hat P (tup W u)
def Bdd (t : ℕ) (P : Series F (Ch S J × Γ)) (u : J → List Γ) : Prop :=
  ∀ W, hat P (tup W u) ≠ 0 → ∑ s, (W s).length ≤ t
theorem val_eq_of_bdd {t t' : ℕ} {P : Series F (Ch S J × Γ)} {u : J → List Γ} (h : Bdd t P u)
    (ht : t ≤ t') : val t' P u = val t P u := by
  classical
  symm
  apply Finset.sum_subset
  · intro W hW
    rw [mem_contents] at hW ⊢
    exact hW.trans ht
  · intro W _ hW
    by_contra hne
    exact hW (mem_contents.2 (h W hne))
end Nc
end

-- Nc.Tape.Run
section
namespace Nc
variable {F : Type*} [CommRing F] {Γ S J Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
abbrev Letter (S J Γ : Type*) := Option (Ch S J × Γ)
def emit (o : List (Letter S J Γ)) : Ch S J → List Γ := proj o.reduceOption
def Matched (o : List (Letter S J Γ)) (u : J → List Γ) : Prop :=
  (∀ s, emit o (.tp s false) = emit o (.tp s true)) ∧ ∀ j, emit o (.inp j) = u j
instance (o : List (Letter S J Γ)) (u : J → List Γ) : Decidable (Matched o u) := by
  unfold Matched; infer_instance
def runVal (mu : Letter S J Γ → Matrix Q Q F) (i e : Q) (t : ℕ) (u : J → List Γ) : F :=
  ∑ o : Fin t → Letter S J Γ, if Matched (List.ofFn o) u then ((List.ofFn o).map mu).prod i e else 0
end Nc
end

-- NS1.Machine
section
namespace NS1
inductive Tree where
  | nil
  | cons (a b : Tree)
  deriving DecidableEq
namespace Tree
def hd : Tree → Tree
  | nil => nil
  | cons a _ => a
def tl : Tree → Tree
  | nil => nil
  | cons _ b => b
def size : Tree → ℕ
  | nil => 1
  | cons a b => a.size + b.size + 1
def len : Tree → ℕ
  | nil => 0
  | cons _ b => b.len + 1
def path : Tree → List Bool
  | nil => []
  | cons a b => decide (a ≠ nil) :: b.path
def toList : Tree → List Tree
  | nil => []
  | cons a b => a :: b.toList
def num : ℕ → Tree
  | 0 => nil
  | k + 1 => cons nil (num k)
def one : Tree := cons nil nil
def bit (b : Bool) : Tree := if b then one else nil
def ofBits : List Bool → Tree
  | [] => nil
  | b :: w => cons (bit b) (ofBits w)
@[simp] theorem hd_cons (a b : Tree) : (cons a b).hd = a := rfl
@[simp] theorem tl_cons (a b : Tree) : (cons a b).tl = b := rfl
@[simp] theorem hd_nil : nil.hd = nil := rfl
@[simp] theorem tl_nil : nil.tl = nil := rfl
@[simp] theorem len_num (k : ℕ) : (num k).len = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [num, len, ih]
theorem size_pos (x : Tree) : 0 < x.size := by cases x <;> simp [size]
theorem size_hd_le (x : Tree) : x.hd.size ≤ x.size := by
  cases x with
  | nil => exact le_rfl
  | cons a b => simp only [hd, size]; omega
theorem size_tl_le (x : Tree) : x.tl.size ≤ x.size := by
  cases x with
  | nil => exact le_rfl
  | cons a b => simp only [tl, size]; omega
@[simp] theorem path_ofBits (w : List Bool) : (ofBits w).path = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [ofBits, path, ih]
    cases b <;> simp [bit, one]
theorem bit_ne_nil {b : Bool} : bit b ≠ nil ↔ b = true := by cases b <;> simp [bit, one]
theorem size_ofBits (w : List Bool) : (ofBits w).size ≤ 4 * w.length + 1 := by
  induction w with
  | nil => simp [ofBits, size]
  | cons b w ih =>
    have : (bit b).size ≤ 3 := by cases b <;> simp [bit, one, size]
    simp only [ofBits, size, List.length_cons]
    omega
end Tree
open _root_.NS1.Tree
inductive Fm where
  | quote (c : Tree)
  | id
  | hd (a : Fm)
  | tl (a : Fm)
  | cons (a b : Fm)
  | ite (a b c : Fm)
  | run (a b : Fm)
  | guess
  | fail
  | theta (a : Fm)
  | mul (a : Fm)
namespace Fm
def code : Fm → Tree
  | quote c => .cons (num 0) c
  | id => .cons (num 1) .nil
  | hd a => .cons (num 2) a.code
  | tl a => .cons (num 3) a.code
  | cons a b => .cons (num 4) (.cons a.code b.code)
  | ite a b c => .cons (num 5) (.cons a.code (.cons b.code c.code))
  | run a b => .cons (num 6) (.cons a.code b.code)
  | guess => .cons (num 7) .nil
  | fail => .cons (num 8) .nil
  | theta a => .cons (num 9) a.code
  | mul a => .cons (num 10) a.code
def ofTree : Tree → Fm
  | .nil => quote .nil
  | .cons o a =>
    match o.len with
    | 0 => quote a
    | 1 => id
    | 2 => hd (ofTree a)
    | 3 => tl (ofTree a)
    | 4 => cons (ofTree a.hd) (ofTree a.tl)
    | 5 => ite (ofTree a.hd) (ofTree a.tl.hd) (ofTree a.tl.tl)
    | 6 => run (ofTree a.hd) (ofTree a.tl)
    | 7 => guess
    | 8 => fail
    | 9 => theta (ofTree a)
    | 10 => mul (ofTree a)
    | _ => fail
  termination_by x => x.size
  decreasing_by
    all_goals
      have h1 := size_hd_le a
      have h2 := size_tl_le a
      have h3 := size_hd_le a.tl
      have h4 := size_tl_le a.tl
      simp only [Tree.size]
      omega
theorem ofTree_code (F : Fm) : ofTree F.code = F := by
  induction F with
  | quote c => rw [code, ofTree]; rfl
  | id => rw [code, ofTree]; rfl
  | hd a ih => rw [code, ofTree]; simp [ih]
  | tl a ih => rw [code, ofTree]; simp [ih]
  | cons a b iha ihb => rw [code, ofTree]; simp [iha, ihb]
  | ite a b c iha ihb ihc => rw [code, ofTree]; simp [iha, ihb, ihc]
  | run a b iha ihb => rw [code, ofTree]; simp [iha, ihb]
  | guess => rw [code, ofTree]; simp
  | fail => rw [code, ofTree]; simp
  | theta a ih => rw [code, ofTree]; simp [ih]
  | mul a ih => rw [code, ofTree]; simp [ih]
end Fm
variable {A : Type} [CommRing A]
structure Run (A : Type) where
  cost : ℕ
  th : A
  bill : List (List Bool)
  out : Tree
namespace Run
def seq (r s : Run A) : Run A := ⟨r.cost + s.cost, r.th * s.th, r.bill ++ s.bill, s.out⟩
def tick (r : Run A) (o : Tree) : Run A := ⟨r.cost + 1, r.th, r.bill, o⟩
def det (k : ℕ) (o : Tree) : Run A := ⟨k, 1, [], o⟩
end Run
inductive Ev (θ : List Bool → A) : Fm → Tree → List (Run A) → Prop
  | quote (c x : Tree) : Ev θ (.quote c) x [.det 1 c]
  | id (x : Tree) : Ev θ .id x [.det 1 x]
  | hd {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l → Ev θ (.hd a) x (l.map fun r => r.tick r.out.hd)
  | tl {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l → Ev θ (.tl a) x (l.map fun r => r.tick r.out.tl)
  | cons {a b : Fm} {x : Tree} {la lb : List (Run A)} : Ev θ a x la → Ev θ b x lb →
      Ev θ (.cons a b) x (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out))
  | ite {a b c : Fm} {x : Tree} {la : List (Run A)} {L : Run A → List (Run A)} : Ev θ a x la →
      (∀ r ∈ la, r.out ≠ .nil → Ev θ b x (L r)) → (∀ r ∈ la, r.out = .nil → Ev θ c x (L r)) →
      Ev θ (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out)
  | run {a b : Fm} {x : Tree} {la lb : List (Run A)} {L : Run A → Run A → List (Run A)} : Ev θ a x la → Ev θ b x lb →
      (∀ r ∈ la, ∀ s ∈ lb, Ev θ (Fm.ofTree r.out) s.out (L r s)) →
      Ev θ (.run a b) x (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
  | guess (x : Tree) : Ev θ .guess x [.det 1 .nil, .det 1 Tree.one]
  | fail (x : Tree) : Ev θ .fail x []
  | theta {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l →
      Ev θ (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩)
  | mul {a : Fm} {x : Tree} {l : List (Run A)} : Ev θ a x l →
      Ev θ (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩)
variable {θ : List Bool → A}
theorem Ev.unique {F : Fm} {x : Tree} {l l' : List (Run A)} (h : Ev θ F x l) (h' : Ev θ F x l') : l = l' := by
  induction h generalizing l' with
  | quote c x => cases h'; rfl
  | id x => cases h'; rfl
  | hd _ ih => cases h' with | hd h => rw [ih h]
  | tl _ ih => cases h' with | tl h => rw [ih h]
  | cons _ _ iha ihb => cases h' with | cons ha hb => rw [iha ha, ihb hb]
  | ite _ _ _ iha ihb ihc =>
    cases h' with
    | ite ha hb hc =>
      obtain rfl := iha ha
      refine List.flatMap_congr fun r hr => ?_
      by_cases h : r.out = .nil
      · rw [ihc r hr h (hc r hr h)]
      · rw [ihb r hr h (hb r hr h)]
  | run _ _ _ iha ihb ih =>
    cases h' with
    | run ha hb h =>
      obtain rfl := iha ha
      obtain rfl := ihb hb
      refine List.flatMap_congr fun r hr => List.flatMap_congr fun s hs => ?_
      rw [ih r hr s hs (h r hr s hs)]
  | guess x => cases h'; rfl
  | fail x => cases h'; rfl
  | theta _ ih => cases h' with | theta h => rw [ih h]
  | mul _ ih => cases h' with | mul h => rw [ih h]
variable (θ) in
def Hl (F : Fm) (x : Tree) : Prop := ∃ l, Ev θ F x l
open Classical in
variable (θ) in
noncomputable def evl (F : Fm) (x : Tree) : List (Run A) := if h : Hl θ F x then h.choose else []
theorem Hl.ev {F : Fm} {x : Tree} (h : Hl θ F x) : Ev θ F x (evl θ F x) := by
  rw [evl, dif_pos h]
  exact h.choose_spec
theorem Ev.hl {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) : Hl θ F x := ⟨l, h⟩
theorem Ev.evl {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) : evl θ F x = l := h.hl.ev.unique h
theorem Ev.run' {a b : Fm} {x : Tree} {la lb : List (Run A)} (ha : Ev θ a x la) (hb : Ev θ b x lb)
    (h : ∀ r ∈ la, ∀ s ∈ lb, Hl θ (Fm.ofTree r.out) s.out) : Ev θ (.run a b) x
      (la.flatMap fun r => lb.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out) :=
  .run ha hb fun r hr s hs => (h r hr s hs).ev
def Dt (θ : List Bool → A) (F : Fm) (x o : Tree) (k : ℕ) : Prop := Ev θ F x [.det k o]
theorem Dt.quote (c x : Tree) : Dt θ (.quote c) x c 1 := Ev.quote c x
theorem Dt.id (x : Tree) : Dt θ .id x x 1 := Ev.id x
theorem Dt.hd {a : Fm} {x o : Tree} {k : ℕ} (h : Dt θ a x o k) : Dt θ (.hd a) x o.hd (k + 1) := Ev.hd h
theorem Dt.tl {a : Fm} {x o : Tree} {k : ℕ} (h : Dt θ a x o k) : Dt θ (.tl a) x o.tl (k + 1) := Ev.tl h
theorem Dt.cons {a b : Fm} {x o p : Tree} {k j : ℕ} (ha : Dt θ a x o k) (hb : Dt θ b x p j) :
    Dt θ (.cons a b) x (.cons o p) (k + j + 1) := by
  have := Ev.cons ha hb
  simpa [Dt, Run.det, Run.seq, Run.tick] using this
def Run.delay (k : ℕ) (r : Run A) : Run A := ⟨k + r.cost, r.th, r.bill, r.out⟩
theorem Ev.ite_true {a b c : Fm} {x o : Tree} {k : ℕ} {l : List (Run A)} (ha : Dt θ a x o k) (ho : o ≠ .nil)
    (hb : Ev θ b x l) : Ev θ (.ite a b c) x (l.map (Run.delay (k + 1))) := by
  have := Ev.ite (c := c) (L := fun _ => l) ha (fun r _ _ => hb) (fun r hr h => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact absurd h ho)
  convert this using 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun r _ => ?_
  simp [Run.delay, Run.det, Run.seq, Run.tick]
  omega
theorem Ev.ite_false {a b c : Fm} {x : Tree} {k : ℕ} {l : List (Run A)} (ha : Dt θ a x .nil k)
    (hc : Ev θ c x l) : Ev θ (.ite a b c) x (l.map (Run.delay (k + 1))) := by
  have := Ev.ite (b := b) (L := fun _ => l) ha (fun r hr h => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact absurd rfl h) (fun r _ _ => hc)
  convert this using 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun r _ => ?_
  simp [Run.delay, Run.det, Run.seq, Run.tick]
  omega
theorem Ev.run_det {a b : Fm} {x p d : Tree} {k j : ℕ} {l : List (Run A)} (ha : Dt θ a x p k) (hb : Dt θ b x d j)
    (h : Ev θ (Fm.ofTree p) d l) : Ev θ (.run a b) x (l.map (Run.delay (k + j + 1))) := by
  have := Ev.run (L := fun _ _ => l) ha hb (fun r hr s hs => by
    simp only [List.mem_singleton] at hr hs
    subst hr hs
    exact h)
  convert this using 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine List.map_congr_left fun r _ => ?_
  simp [Run.delay, Run.det, Run.seq, Run.tick]
  omega
def lett (e body : Fm) : Fm := .run (.quote body.code) e
theorem Ev.lett {e body : Fm} {x : Tree} {le : List (Run A)} (he : Ev θ e x le)
    (h : ∀ s ∈ le, Hl θ body s.out) : Ev θ (lett e body) x
      (le.flatMap fun s => (NS1.evl θ body s.out).map fun t => ⟨s.cost + t.cost + 2, s.th * t.th, s.bill ++ t.bill, t.out⟩) := by
  have := Ev.run' (Dt.quote (θ := θ) body.code x) he (fun r hr s hs => by
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Run.det, Fm.ofTree_code]
    exact h s hs)
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  refine Eq.mp ?_ this
  unfold NS1.lett
  congr 1
  refine List.flatMap_congr fun s _ => ?_
  simp only [Run.det, Fm.ofTree_code]
  refine List.map_congr_left fun r _ => ?_
  simp only [Run.seq, Run.tick, one_mul, List.nil_append, Run.mk.injEq, and_true]
  omega
end NS1
end

-- NS1.Budget
section
namespace NS1
inductive Bt where
  | none
  | leaf (w : List Bool)
  | node (l r : Bt)
def decw : List Bool → Option (List Bool)
  | [] => Option.none
  | true :: w => some (false :: w)
  | false :: w => (decw w).map (true :: ·)
theorem length_decw {w w' : List Bool} (h : decw w = some w') : w'.length = w.length := by
  induction w generalizing w' with
  | nil => simp [decw] at h
  | cons b w ih =>
    cases b with
    | true =>
      simp only [decw, Option.some.injEq] at h
      subst h
      rfl
    | false =>
      simp only [decw, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp [ih hv]
namespace Bt
def dec : List Bool → Bt → Option Bt
  | _, none => Option.none
  | [], leaf w => (decw w).map leaf
  | _ :: _, leaf _ => Option.none
  | [], node _ _ => Option.none
  | true :: p, node l r => (dec p r).map (node l)
  | false :: p, node l r => (dec p l).map fun l' => node l' r
def decAll : List (List Bool) → Bt → Option Bt
  | [], t => some t
  | p :: b, t => (dec p t).bind (decAll b)
def zero : Bt → Bool
  | none => true
  | leaf w => w.all (! ·)
  | node l r => l.zero && r.zero
def ht : Bt → ℕ
  | none => 0
  | leaf w => w.length + 1
  | node l r => max l.ht r.ht + 1
def nds : Bt → ℕ
  | none => 1
  | leaf w => w.length + 1
  | node l r => l.nds + r.nds + 1
def enc : Bt → Tree
  | none => .nil
  | leaf w => .cons .nil (.ofBits w)
  | node l r => .cons (.cons l.enc r.enc) .nil
theorem size_enc (t : Bt) : t.enc.size ≤ 4 * t.nds := by
  induction t with
  | none => simp [enc, Tree.size, nds]
  | leaf w =>
    have := Tree.size_ofBits w
    simp only [enc, Tree.size, nds]
    omega
  | node l r ihl ihr =>
    simp only [enc, Tree.size, nds]
    omega
theorem ht_dec {p : List Bool} {t t' : Bt} (h : dec p t = some t') : t'.ht = t.ht := by
  induction t generalizing p t' with
  | none => simp [dec] at h
  | leaf w =>
    cases p with
    | nil =>
      simp only [dec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp [ht, length_decw hv]
    | cons b p => simp [dec] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [dec] at h
    | cons b p =>
      cases b with
      | true =>
        simp only [dec, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        simp [ht, ihr hv]
      | false =>
        simp only [dec, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        simp [ht, ihl hv]
theorem nds_dec {p : List Bool} {t t' : Bt} (h : dec p t = some t') : t'.nds = t.nds := by
  induction t generalizing p t' with
  | none => simp [dec] at h
  | leaf w =>
    cases p with
    | nil =>
      simp only [dec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      simp [nds, length_decw hv]
    | cons b p => simp [dec] at h
  | node l r ihl ihr =>
    cases p with
    | nil => simp [dec] at h
    | cons b p =>
      cases b with
      | true =>
        simp only [dec, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        simp [nds, ihr hv]
      | false =>
        simp only [dec, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        simp [nds, ihl hv]
theorem decAll_append (b b' : List (List Bool)) (t : Bt) : decAll (b ++ b') t = (decAll b t).bind (decAll b') := by
  induction b generalizing t with
  | nil => rfl
  | cons p b ih =>
    simp only [List.cons_append, decAll, Option.bind_assoc]
    congr 1
    funext t
    exact ih t
theorem ht_decAll {b : List (List Bool)} {t t' : Bt} (h : decAll b t = some t') : t'.ht = t.ht := by
  induction b generalizing t with
  | nil =>
    simp only [decAll, Option.some.injEq] at h
    rw [h]
  | cons p b ih =>
    simp only [decAll, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    rw [ih h, ht_dec hs]
theorem nds_decAll {b : List (List Bool)} {t t' : Bt} (h : decAll b t = some t') : t'.nds = t.nds := by
  induction b generalizing t with
  | nil =>
    simp only [decAll, Option.some.injEq] at h
    rw [h]
  | cons p b ih =>
    simp only [decAll, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, h⟩ := h
    rw [ih h, nds_dec hs]
end Bt
end NS1
end

-- NS1.Interp
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
theorem Dt.ite_true {a b c : Fm} {x o p : Tree} {k j : ℕ} (ha : Dt θ a x o k) (ho : o ≠ .nil) (hb : Dt θ b x p j) :
    Dt θ (.ite a b c) x p (k + 1 + j) := Ev.ite_true (c := c) ha ho hb
theorem Dt.ite_false {a b c : Fm} {x p : Tree} {k j : ℕ} (ha : Dt θ a x .nil k) (hc : Dt θ c x p j) :
    Dt θ (.ite a b c) x p (k + 1 + j) := Ev.ite_false (b := b) ha hc
theorem Dt.run {a b : Fm} {x p d o : Tree} {k j i : ℕ} (ha : Dt θ a x p k) (hb : Dt θ b x d j)
    (h : Dt θ (Fm.ofTree p) d o i) : Dt θ (.run a b) x o (k + j + 1 + i) := Ev.run_det ha hb h
theorem Ev.ite_true_nil {a b c : Fm} {x o : Tree} {k : ℕ} (ha : Dt θ a x o k) (ho : o ≠ .nil)
    (hb : Ev θ b x []) : Ev θ (.ite a b c) x [] := Ev.ite_true (c := c) ha ho hb
theorem Ev.ite_false_nil {a b c : Fm} {x : Tree} {k : ℕ} (ha : Dt θ a x .nil k)
    (hc : Ev θ c x []) : Ev θ (.ite a b c) x [] := Ev.ite_false (b := b) ha hc
theorem Ev.run_nil {a b : Fm} {x p d : Tree} {k j : ℕ} (ha : Dt θ a x p k) (hb : Dt θ b x d j)
    (h : Ev θ (Fm.ofTree p) d []) : Ev θ (.run a b) x [] := Ev.run_det ha hb h
theorem Ev.cons_nil_left {a b : Fm} {x : Tree} {l : List (Run A)} (ha : Ev θ a x []) (hb : Ev θ b x l) :
    Ev θ (.cons a b) x [] := Ev.cons ha hb
theorem Ev.cons_nil_right {a b : Fm} {x : Tree} {l : List (Run A)} (ha : Ev θ a x l) (hb : Ev θ b x []) :
    Ev θ (.cons a b) x [] := by
  have := Ev.cons ha hb
  have e : (l.flatMap fun r => ([] : List (Run A)).map fun s => (r.seq s).tick (.cons r.out s.out)) = [] :=
    List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  rw [e] at this
  exact this
section Programs
def DW : Fm := .ite (.tl .id)
  (.ite (.hd (.tl .id)) (.cons (.quote .nil) (.tl (.tl .id)))
    (.cons (.quote one) (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id)))))) .fail
theorem DW_some {w w' : List Bool} (h : decw w = some w') :
    ∃ k ≤ 20 * w.length, Dt θ DW (.cons DW.code (ofBits w)) (ofBits w') k := by
  induction w generalizing w' with
  | nil => simp [decw] at h
  | cons b w ih =>
    cases b with
    | true =>
      simp only [decw, Option.some.injEq] at h
      subst h
      refine ⟨_, ?_, Dt.ite_true (.tl (.id _)) (by simp [ofBits]) (Dt.ite_true (.hd (.tl (.id _)))
        (by simp [ofBits, bit, one]) (.cons (.quote _ _) (.tl (.tl (.id _)))))⟩
      simp only [List.length_cons]
      omega
    | false =>
      simp only [decw, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨k, hk, hd⟩ := ih hv
      have hd' : Dt θ (Fm.ofTree DW.code) (.cons DW.code (ofBits w)) (ofBits v) k := by rwa [Fm.ofTree_code]
      refine ⟨_, ?_, Dt.ite_true (.tl (.id _)) (by simp [ofBits]) (Dt.ite_false (.hd (.tl (.id _)))
        (.cons (.quote _ _) (.run (.hd (.id _)) (.cons (.hd (.id _)) (.tl (.tl (.id _)))) hd')))⟩
      simp only [List.length_cons]
      omega
theorem DW_none {w : List Bool} (h : decw w = none) : Ev θ DW (.cons DW.code (ofBits w)) [] := by
  induction w with
  | nil => exact Ev.ite_false_nil (.tl (.id _)) (.fail _)
  | cons b w ih =>
    cases b with
    | true => simp [decw] at h
    | false =>
      simp only [decw, Option.map_eq_none_iff] at h
      refine Ev.ite_true_nil (.tl (.id _)) (by simp [ofBits]) (Ev.ite_false_nil (.hd (.tl (.id _)))
        (Ev.cons_nil_right (.quote _ _) (Ev.run_nil (.hd (.id _)) (.cons (.hd (.id _)) (.tl (.tl (.id _)))) ?_)))
      simp only [hd_cons, Fm.ofTree_code]
      exact ih h
def DC : Fm :=
  .ite (.tl (.tl .id))
    (.ite (.hd (.tl (.tl .id)))
      (.ite (.hd (.tl .id))
        (.ite (.hd (.hd (.tl .id)))
          (.cons (.cons (.hd (.hd (.tl (.tl .id)))) (.run (.hd .id) (.cons (.hd .id)
            (.cons (.tl (.hd (.tl .id))) (.tl (.hd (.tl (.tl .id)))))))) (.quote .nil))
          (.cons (.cons (.run (.hd .id) (.cons (.hd .id)
            (.cons (.tl (.hd (.tl .id))) (.hd (.hd (.tl (.tl .id))))))) (.tl (.hd (.tl (.tl .id))))) (.quote .nil)))
        .fail)
      (.ite (.hd (.tl .id)) .fail
        (.cons (.quote .nil) (.run (.quote DW.code) (.cons (.quote DW.code) (.tl (.tl (.tl .id))))))))
    .fail
theorem DC_some {t t' : Bt} {x : Tree} (h : Bt.dec x.path t = some t') :
    ∃ k ≤ 60 * t.ht, Dt θ DC (.cons DC.code (.cons x t.enc)) t'.enc k := by
  induction t generalizing x t' with
  | none => simp [Bt.dec] at h
  | leaf w =>
    cases x with
    | cons a b => simp [path, Bt.dec] at h
    | nil =>
      simp only [path, Bt.dec, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨k, hk, hd⟩ := DW_some (θ := θ) hv
      have hd' : Dt θ (Fm.ofTree DW.code) (.cons DW.code (ofBits w)) (ofBits v) k := by rwa [Fm.ofTree_code]
      refine ⟨_, ?_, Dt.ite_true (.tl (.tl (.id _))) (by simp [Bt.enc]) (Dt.ite_false (.hd (.tl (.tl (.id _))))
        (Dt.ite_false (.hd (.tl (.id _))) (.cons (.quote _ _) (.run (.quote _ _) (.cons (.quote _ _)
          (.tl (.tl (.tl (.id _))))) hd'))))⟩
      simp only [Bt.ht]
      omega
  | node l r ihl ihr =>
    cases x with
    | nil => simp [path, Bt.dec] at h
    | cons a b =>
      by_cases ha : a = .nil
      · subst ha
        simp only [path, ne_eq, not_true_eq_false, decide_false, Bt.dec, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        obtain ⟨k, hk, hd⟩ := ihl hv
        have hd' : Dt θ (Fm.ofTree DC.code) (.cons DC.code (.cons b l.enc)) v.enc k := by rwa [Fm.ofTree_code]
        refine ⟨_, ?_, Dt.ite_true (.tl (.tl (.id _))) (by simp [Bt.enc]) (Dt.ite_true (.hd (.tl (.tl (.id _))))
          (by simp [Bt.enc]) (Dt.ite_true (.hd (.tl (.id _))) (by simp) (Dt.ite_false (.hd (.hd (.tl (.id _))))
            (.cons (.cons (.run (.hd (.id _)) (.cons (.hd (.id _)) (.cons (.tl (.hd (.tl (.id _))))
              (.hd (.hd (.tl (.tl (.id _))))))) hd') (.tl (.hd (.tl (.tl (.id _)))))) (.quote _ _)))))⟩
        simp only [Bt.ht]
        omega
      · simp only [path, ne_eq, ha, not_false_eq_true, decide_true, Bt.dec, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        obtain ⟨k, hk, hd⟩ := ihr hv
        have hd' : Dt θ (Fm.ofTree DC.code) (.cons DC.code (.cons b r.enc)) v.enc k := by rwa [Fm.ofTree_code]
        refine ⟨_, ?_, Dt.ite_true (.tl (.tl (.id _))) (by simp [Bt.enc]) (Dt.ite_true (.hd (.tl (.tl (.id _))))
          (by simp [Bt.enc]) (Dt.ite_true (.hd (.tl (.id _))) (by simp) (Dt.ite_true (.hd (.hd (.tl (.id _))))
            (by simpa using ha) (.cons (.cons (.hd (.hd (.tl (.tl (.id _))))) (.run (.hd (.id _)) (.cons (.hd (.id _))
              (.cons (.tl (.hd (.tl (.id _)))) (.tl (.hd (.tl (.tl (.id _))))))) hd')) (.quote _ _)))))⟩
        simp only [Bt.ht]
        omega
theorem DC_none {t : Bt} {x : Tree} (h : Bt.dec x.path t = none) : Ev θ DC (.cons DC.code (.cons x t.enc)) [] := by
  induction t generalizing x with
  | none => exact Ev.ite_false_nil (.tl (.tl (.id _))) (.fail _)
  | leaf w =>
    refine Ev.ite_true_nil (.tl (.tl (.id _))) (by simp [Bt.enc]) (Ev.ite_false_nil (.hd (.tl (.tl (.id _)))) ?_)
    cases x with
    | cons a b => exact Ev.ite_true_nil (.hd (.tl (.id _))) (by simp) (.fail _)
    | nil =>
      simp only [path, Bt.dec, Option.map_eq_none_iff] at h
      refine Ev.ite_false_nil (.hd (.tl (.id _))) (Ev.cons_nil_right (.quote _ _) (Ev.run_nil (.quote _ _)
        (.cons (.quote _ _) (.tl (.tl (.tl (.id _))))) ?_))
      simp only [Fm.ofTree_code]
      exact DW_none h
  | node l r ihl ihr =>
    refine Ev.ite_true_nil (.tl (.tl (.id _))) (by simp [Bt.enc]) (Ev.ite_true_nil (.hd (.tl (.tl (.id _))))
      (by simp [Bt.enc]) ?_)
    cases x with
    | nil => exact Ev.ite_false_nil (.hd (.tl (.id _))) (.fail _)
    | cons a b =>
      refine Ev.ite_true_nil (.hd (.tl (.id _))) (by simp) ?_
      by_cases ha : a = .nil
      · subst ha
        simp only [path, ne_eq, not_true_eq_false, decide_false, Bt.dec, Option.map_eq_none_iff] at h
        refine Ev.ite_false_nil (.hd (.hd (.tl (.id _)))) (Ev.cons_nil_left (Ev.cons_nil_left (Ev.run_nil (.hd (.id _))
          (.cons (.hd (.id _)) (.cons (.tl (.hd (.tl (.id _)))) (.hd (.hd (.tl (.tl (.id _))))))) ?_)
          (Dt.tl (.hd (.tl (.tl (.id _)))))) (Dt.quote _ _))
        simp only [hd_cons, Fm.ofTree_code]
        exact ihl h
      · simp only [path, ne_eq, ha, not_false_eq_true, decide_true, Bt.dec, Option.map_eq_none_iff] at h
        refine Ev.ite_true_nil (.hd (.hd (.tl (.id _)))) (by simpa using ha) (Ev.cons_nil_left (Ev.cons_nil_right
          (Dt.hd (.hd (.tl (.tl (.id _))))) (Ev.run_nil (.hd (.id _)) (.cons (.hd (.id _))
          (.cons (.tl (.hd (.tl (.id _)))) (.tl (.hd (.tl (.tl (.id _))))))) ?_)) (Dt.quote _ _))
        simp only [hd_cons, Fm.ofTree_code]
        exact ihr h
def AW : Fm := .ite (.tl .id)
  (.ite (.hd (.tl .id)) .fail (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id))))) (.quote .nil)
theorem AW_ev (w : List Bool) : ∃ k ≤ 20 * w.length + 5, ∃ o, Ev θ AW (.cons AW.code (ofBits w))
    (if w.all (! ·) then [.det k o] else []) := by
  induction w with
  | nil => exact ⟨_, by norm_num, _, Dt.ite_false (.tl (.id _)) (.quote _ _)⟩
  | cons b w ih =>
    obtain ⟨k, hk, o, ih⟩ := ih
    cases b with
    | true =>
      refine ⟨0, Nat.zero_le _, .nil, ?_⟩
      simp only [List.all_cons, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
      exact Ev.ite_true_nil (.tl (.id _)) (by simp [ofBits]) (Ev.ite_true_nil (.hd (.tl (.id _)))
        (by simp [ofBits, bit, one]) (.fail _))
    | false =>
      simp only [List.all_cons, Bool.not_false, Bool.true_and]
      by_cases h : w.all (! ·)
      · simp only [h, if_true] at ih ⊢
        have ih' : Dt θ (Fm.ofTree AW.code) (.cons AW.code (ofBits w)) o k := by rwa [Fm.ofTree_code]
        refine ⟨_, ?_, o, Dt.ite_true (.tl (.id _)) (by simp [ofBits]) (Dt.ite_false (.hd (.tl (.id _)))
          (.run (.hd (.id _)) (.cons (.hd (.id _)) (.tl (.tl (.id _)))) ih'))⟩
        simp only [List.length_cons]
        omega
      · simp only [h] at ih ⊢
        refine ⟨0, Nat.zero_le _, .nil, ?_⟩
        refine Ev.ite_true_nil (.tl (.id _)) (by simp [ofBits]) (Ev.ite_false_nil (.hd (.tl (.id _)))
          (Ev.run_nil (.hd (.id _)) (.cons (.hd (.id _)) (.tl (.tl (.id _)))) ?_))
        simp only [hd_cons, Fm.ofTree_code]
        exact ih
def AZ : Fm := .ite (.tl .id)
  (.ite (.hd (.tl .id))
    (.cons (.run (.hd .id) (.cons (.hd .id) (.hd (.hd (.tl .id)))))
      (.run (.hd .id) (.cons (.hd .id) (.tl (.hd (.tl .id))))))
    (.run (.quote AW.code) (.cons (.quote AW.code) (.tl (.tl .id)))))
  (.quote .nil)
theorem AZ_ev (t : Bt) : ∃ k ≤ 40 * t.nds, ∃ o, Ev θ AZ (.cons AZ.code t.enc) (if t.zero then [.det k o] else []) := by
  induction t with
  | none => exact ⟨_, by simp [Bt.nds], _, Dt.ite_false (.tl (.id _)) (.quote _ _)⟩
  | leaf w =>
    obtain ⟨k, hk, o, h⟩ := AW_ev (θ := θ) w
    simp only [Bt.zero]
    by_cases hz : w.all (! ·)
    · simp only [hz, if_true] at h ⊢
      have h' : Dt θ (Fm.ofTree AW.code) (.cons AW.code (ofBits w)) o k := by rwa [Fm.ofTree_code]
      refine ⟨_, ?_, o, Dt.ite_true (.tl (.id _)) (by simp [Bt.enc]) (Dt.ite_false (.hd (.tl (.id _)))
        (.run (.quote _ _) (.cons (.quote _ _) (.tl (.tl (.id _)))) h'))⟩
      simp only [Bt.nds]
      omega
    · simp only [hz] at h ⊢
      refine ⟨0, Nat.zero_le _, .nil, ?_⟩
      refine Ev.ite_true_nil (.tl (.id _)) (by simp [Bt.enc]) (Ev.ite_false_nil (.hd (.tl (.id _)))
        (Ev.run_nil (.quote _ _) (.cons (.quote _ _) (.tl (.tl (.id _)))) ?_))
      simp only [Fm.ofTree_code]
      exact h
  | node l r ihl ihr =>
    obtain ⟨kl, hkl, ol, hl⟩ := ihl
    obtain ⟨kr, hkr, or, hr⟩ := ihr
    have el : Ev θ (.run (.hd .id) (.cons (.hd .id) (.hd (.hd (.tl .id))))) (.cons AZ.code (Bt.node l r).enc)
        ((if l.zero then [.det kl ol] else []).map (Run.delay 10)) := by
      refine Ev.run_det (k := 2) (j := 7) (.hd (.id _)) (.cons (.hd (.id _)) (.hd (.hd (.tl (.id _))))) ?_
      simp only [hd_cons, Fm.ofTree_code]
      exact hl
    have er : Ev θ (.run (.hd .id) (.cons (.hd .id) (.tl (.hd (.tl .id))))) (.cons AZ.code (Bt.node l r).enc)
        ((if r.zero then [.det kr or] else []).map (Run.delay 10)) := by
      refine Ev.run_det (k := 2) (j := 7) (.hd (.id _)) (.cons (.hd (.id _)) (.tl (.hd (.tl (.id _))))) ?_
      simp only [hd_cons, Fm.ofTree_code]
      exact hr
    simp only [Bt.zero]
    by_cases hzl : l.zero
    · by_cases hzr : r.zero
      · simp only [hzl, hzr, if_true, Bool.and_self] at el er ⊢
        refine ⟨_, ?_, _, Dt.ite_true (.tl (.id _)) (by simp [Bt.enc]) (Dt.ite_true (.hd (.tl (.id _)))
          (by simp [Bt.enc]) (Dt.cons (k := 10 + kl) (j := 10 + kr) el er))⟩
        simp only [Bt.nds]
        omega
      · simp only [hzl, hzr, if_true, if_false, Bool.and_false, Bool.false_eq_true, List.map_nil] at el er ⊢
        exact ⟨0, Nat.zero_le _, .nil, Ev.ite_true_nil (.tl (.id _)) (by simp [Bt.enc])
          (Ev.ite_true_nil (.hd (.tl (.id _))) (by simp [Bt.enc]) (Ev.cons_nil_right el er))⟩
    · simp only [hzl, if_false, Bool.false_and, Bool.false_eq_true, List.map_nil] at el er ⊢
      exact ⟨0, Nat.zero_le _, .nil, Ev.ite_true_nil (.tl (.id _)) (by simp [Bt.enc])
        (Ev.ite_true_nil (.hd (.tl (.id _))) (by simp [Bt.enc]) (Ev.cons_nil_left el er))⟩
end Programs
end NS1
end

-- NS1.Eval
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
section Rel
variable {α β γ δ : Type*}
theorem forall₂_flatMap {R : α → β → Prop} {S : γ → δ → Prop} {l : List α} {l' : List β} {f : α → List γ}
    {g : β → List δ} (h : List.Forall₂ R l l') (hf : ∀ a ∈ l, ∀ b ∈ l', R a b → List.Forall₂ S (f a) (g b)) :
    List.Forall₂ S (l.flatMap f) (l'.flatMap g) := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.rel_append (hf _ List.mem_cons_self _ List.mem_cons_self hab) (ih fun a ha b hb =>
      hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
theorem forall₂_exists {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) :
    ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
theorem lett_rel {e body : Fm} {x : Tree} {le : List (Run A)} (he : Ev θ e x le) {Q : List β}
    {R : Run A → β → Prop} (hR : List.Forall₂ R le Q) {Q2 : β → List γ} {R2 : Run A → γ → Prop}
    (h : ∀ s ∈ le, ∀ b ∈ Q, R s b → ∃ l2, Ev θ body s.out l2 ∧
      List.Forall₂ (fun t c => R2 ⟨s.cost + t.cost + 2, s.th * t.th, s.bill ++ t.bill, t.out⟩ c) l2 (Q2 b)) :
    ∃ l, Ev θ (lett e body) x l ∧ List.Forall₂ R2 l (Q.flatMap Q2) := by
  refine ⟨_, Ev.lett he fun s hs => ?_, forall₂_flatMap hR fun s hs b hb hsb => ?_⟩
  · obtain ⟨b, hb, hsb⟩ := forall₂_exists hR hs
    obtain ⟨l2, h2, -⟩ := h s hs b hb hsb
    exact h2.hl
  · obtain ⟨l2, h2, h3⟩ := h s hs b hb hsb
    rw [h2.evl, List.forall₂_map_left_iff]
    exact h3
end Rel
section Cases
def selF : List Fm → Fm → Fm
  | [], _ => .fail
  | c :: cs, b => .ite b (selF cs (.tl b)) c
theorem selF_ev {cs : List Fm} {b : Fm} {x o : Tree} {k : ℕ} (hb : Dt θ b x o k) {l : List (Run A)}
    (h : ∀ c, cs[o.len]? = some c → Ev θ c x l) (h0 : cs.length ≤ o.len → l = []) :
    ∃ k' ≤ cs.length * (k + cs.length + 1), Ev θ (selF cs b) x (l.map (Run.delay k')) := by
  induction cs generalizing b o k with
  | nil =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [h0 (Nat.zero_le _)]
    exact .fail x
  | cons c cs ih =>
    cases o with
    | nil =>
      refine ⟨k + 1, ?_, Ev.ite_false hb (h c rfl)⟩
      simp only [List.length_cons]
      nlinarith
    | cons a o =>
      obtain ⟨k', hk', h'⟩ := ih (b := .tl b) (o := o) hb.tl (fun c hc => h c (by simpa [len] using hc))
        (fun hl => h0 (by simp only [List.length_cons, len]; omega))
      refine ⟨k + 1 + k', ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · have := Ev.ite_true (c := c) hb (by simp) h'
        rw [List.map_map] at this
        refine Eq.mp ?_ this
        congr 1
        refine List.map_congr_left fun r _ => ?_
        simp only [Run.delay, Function.comp_apply, Run.mk.injEq, and_true]
        omega
end Cases
section Code
def fF (b : Fm) : Fm := .hd (.tl b)
def fX (b : Fm) : Fm := .hd (.tl (.tl b))
def fS (b : Fm) : Fm := .tl (.tl (.tl b))
def fO (b : Fm) : Fm := .hd (fF b)
def fA (b : Fm) : Fm := .tl (fF b)
def rec' (b a x s : Fm) : Fm := .run (.hd b) (.cons (.hd b) (.cons a (.cons x s)))
def call1 : Fm := .cons .id (rec' .id (.hd (fA .id)) (fX .id) (fS .id))
def call2 : Fm := .cons .id (rec' (.hd .id) (.tl (fA (.hd .id))) (fX (.hd .id)) (.tl (.tl .id)))
def caseL : List Fm := [
  .cons (fA .id) (fS .id),
  .cons (fX .id) (fS .id),
  lett (rec' .id (fA .id) (fX .id) (fS .id)) (.cons (.hd (.hd .id)) (.tl .id)),
  lett (rec' .id (fA .id) (fX .id) (fS .id)) (.cons (.tl (.hd .id)) (.tl .id)),
  lett call1 (lett call2 (.cons (.cons (.hd (.tl (.hd .id))) (.hd (.tl .id))) (.tl (.tl .id)))),
  lett call1 (.ite (.hd (.tl .id))
    (rec' (.hd .id) (.hd (.tl (fA (.hd .id)))) (fX (.hd .id)) (.tl (.tl .id)))
    (rec' (.hd .id) (.tl (.tl (fA (.hd .id)))) (fX (.hd .id)) (.tl (.tl .id)))),
  lett call1 (lett call2 (rec' (.hd (.hd .id)) (.hd (.tl (.hd .id))) (.hd (.tl .id)) (.tl (.tl .id)))),
  .cons .guess (fS .id),
  .fail,
  lett (rec' .id (fA .id) (fX .id) (fS .id)) (.cons (.theta (.hd .id)) (.tl .id)),
  lett (rec' .id (fA .id) (fX .id) (fS .id)) (.cons (.quote .nil) (.run (.quote DC.code) (.cons (.quote DC.code) .id)))
  ]
def IF : Fm := selF caseL (fO .id)
def env (f x : Tree) (t : Bt) : Tree := .cons IF.code (.cons f (.cons x t.enc))
theorem Dt.fX {b : Fm} {y f x : Tree} {t : Bt} {k : ℕ} (h : Dt θ b y (env f x t) k) : Dt θ (fX b) y x (k + 3) :=
  .hd (.tl (.tl h))
theorem Dt.fS {b : Fm} {y f x : Tree} {t : Bt} {k : ℕ} (h : Dt θ b y (env f x t) k) : Dt θ (fS b) y t.enc (k + 3) :=
  .tl (.tl (.tl h))
theorem Dt.fO {b : Fm} {y f x : Tree} {t : Bt} {k : ℕ} (h : Dt θ b y (env f x t) k) : Dt θ (fO b) y f.hd (k + 3) :=
  .hd (.hd (.tl h))
theorem Dt.fA {b : Fm} {y f x : Tree} {t : Bt} {k : ℕ} (h : Dt θ b y (env f x t) k) : Dt θ (fA b) y f.tl (k + 3) :=
  .tl (.hd (.tl h))
theorem rec_ev {b a x s : Fm} {y g z : Tree} {f' x' : Tree} {t t' : Bt} {kb ka kx ks : ℕ}
    (hb : Dt θ b y (env f' x' t') kb) (ha : Dt θ a y g ka) (hx : Dt θ x y z kx) (hs : Dt θ s y t.enc ks)
    {l : List (Run A)} (h : Ev θ IF (env g z t) l) :
    Ev θ (rec' b a x s) y (l.map (Run.delay (2 * kb + ka + kx + ks + 6))) := by
  have := Ev.run_det (Dt.hd hb) (.cons (.hd hb) (.cons ha (.cons hx hs))) (l := l) (by
    show Ev θ (Fm.ofTree IF.code) _ l
    rw [Fm.ofTree_code]
    exact h)
  refine Eq.mp ?_ this
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Run.delay, Run.mk.injEq, and_true]
  omega
def simS (t : Bt) (l : List (Run A)) : List (Run A × Bt) :=
  l.filterMap fun r => (Bt.decAll r.bill t).map fun t' => (r, t')
theorem mem_simS {t : Bt} {l : List (Run A)} {q : Run A × Bt} (h : q ∈ simS t l) :
    q.1 ∈ l ∧ Bt.decAll q.1.bill t = some q.2 := by
  rw [simS, List.mem_filterMap] at h
  obtain ⟨r, hr, h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨t', ht, rfl⟩ := h
  exact ⟨hr, ht⟩
theorem simS_map {t : Bt} {l : List (Run A)} {G : Run A → Run A} (h : ∀ r, (G r).bill = r.bill) :
    simS t (l.map G) = (simS t l).map fun q => (G q.1, q.2) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [simS, List.map_cons, List.filterMap_cons, h] at ih ⊢
    cases Bt.decAll r.bill t with
    | none => exact ih
    | some t' =>
      simp only [Option.map_some, List.map_cons]
      rw [ih]
theorem simS_append {t : Bt} {l l' : List (Run A)} : simS t (l ++ l') = simS t l ++ simS t l' := by
  simp [simS]
theorem simS_flatMap {t : Bt} {la : List (Run A)} {L : Run A → List (Run A)} {G : Run A → Run A → Run A}
    (h : ∀ r s, (G r s).bill = r.bill ++ s.bill) : simS t (la.flatMap fun r => (L r).map (G r)) =
      (simS t la).flatMap fun q => (simS q.2 (L q.1)).map fun p => (G q.1 p.1, p.2) := by
  have one : ∀ (r : Run A) (l : List (Run A)), simS t (l.map (G r)) =
      ((Bt.decAll r.bill t).toList.map fun t' => (r, t')).flatMap fun q =>
        (simS q.2 l).map fun p => (G q.1 p.1, p.2) := by
    intro r l
    cases hd : Bt.decAll r.bill t with
    | none =>
      simp only [Option.toList_none, List.map_nil, List.flatMap_nil, simS, List.filterMap_map]
      rw [List.filterMap_eq_nil_iff]
      intro s _
      simp [h, Bt.decAll_append, hd]
    | some t' =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      induction l with
      | nil => rfl
      | cons s l ih =>
        simp only [simS, List.map_cons, List.filterMap_cons, h, Bt.decAll_append, hd, Option.bind_some] at ih ⊢
        cases Bt.decAll s.bill t' with
        | none => exact ih
        | some t'' =>
          simp only [Option.map_some, List.map_cons]
          rw [ih]
  induction la with
  | nil => rfl
  | cons r la ih =>
    rw [List.flatMap_cons, simS_append, ih, one]
    simp only [simS, List.filterMap_cons]
    cases Bt.decAll r.bill t with
    | none => simp
    | some t' => simp
end Code
end NS1
end

-- NS1.EvalThm
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
theorem Run.seq_assoc (r s t : Run A) : (r.seq s).seq t = r.seq (s.seq t) := by
  simp [Run.seq, add_assoc, mul_assoc, List.append_assoc]
theorem Fm.ofTree_cases (f : Tree) :
    (f.hd.len = 0 ∧ ofTree f = quote f.tl) ∨ (f.hd.len = 1 ∧ ofTree f = id) ∨
    (f.hd.len = 2 ∧ ofTree f = hd (ofTree f.tl)) ∨ (f.hd.len = 3 ∧ ofTree f = tl (ofTree f.tl)) ∨
    (f.hd.len = 4 ∧ ofTree f = cons (ofTree f.tl.hd) (ofTree f.tl.tl)) ∨
    (f.hd.len = 5 ∧ ofTree f = ite (ofTree f.tl.hd) (ofTree f.tl.tl.hd) (ofTree f.tl.tl.tl)) ∨
    (f.hd.len = 6 ∧ ofTree f = run (ofTree f.tl.hd) (ofTree f.tl.tl)) ∨
    (f.hd.len = 7 ∧ ofTree f = guess) ∨ ((f.hd.len = 8 ∨ 11 ≤ f.hd.len) ∧ ofTree f = fail) ∨
    (f.hd.len = 9 ∧ ofTree f = theta (ofTree f.tl)) ∨ (f.hd.len = 10 ∧ ofTree f = mul (ofTree f.tl)) := by
  cases f with
  | nil => left; exact ⟨rfl, by rw [ofTree]; rfl⟩
  | cons o a =>
    rw [ofTree]
    simp only [hd_cons, tl_cons]
    rcases hn : o.len with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp
structure RelJ (M j : ℕ) (r : Run A) (q : Run A × Bt) : Prop where
  th : r.th = q.1.th
  bill : r.bill = []
  out : r.out = .cons q.1.out q.2.enc
  cost : r.cost + j ≤ M * q.1.cost
def MM (H : ℕ) : ℕ := 1000 + 100 * H
theorem IF_case {f x : Tree} {t : Bt} {c : Fm} (hc : caseL[f.hd.len]? = some c) {M : ℕ}
    {Q : List (Run A × Bt)} (h : ∃ l, Ev θ c (env f x t) l ∧ List.Forall₂ (RelJ M 300) l Q) :
    ∃ l', Ev θ IF (env f x t) l' ∧ List.Forall₂ (RelJ M 0) l' Q := by
  obtain ⟨l, hl, hQ⟩ := h
  obtain ⟨k', hk', h'⟩ := selF_ev (cs := caseL) (b := fO .id) (Dt.fO (Dt.id (θ := θ) (env f x t))) (l := l)
    (fun c' hc' => by
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact hl)
    (fun hlen => by
      rw [List.getElem?_eq_none hlen] at hc
      simp at hc)
  refine ⟨_, h', ?_⟩
  rw [List.forall₂_map_left_iff]
  have hk : k' ≤ 300 := hk'.trans (by simp [caseL])
  refine hQ.imp fun r q hr => ⟨hr.th, hr.bill, hr.out, ?_⟩
  have := hr.cost
  simp only [Run.delay]
  omega
theorem call0 {f x : Tree} {t : Bt} {M : ℕ} {l : List (Run A)}
    (h : ∃ l', Ev θ IF (env f.tl x t) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t l)) {body : Fm}
    {Q2 : Run A × Bt → List (Run A × Bt)}
    (hb : ∀ q ∈ simS t l, ∃ l2, Ev θ body (.cons q.1.out q.2.enc) l2 ∧ List.Forall₂ (fun s p => s.bill = [] ∧
      q.1.th * s.th = p.1.th ∧ s.out = .cons p.1.out p.2.enc ∧ M * q.1.cost + s.cost + 400 ≤ M * p.1.cost) l2 (Q2 q)) :
    ∃ l', Ev θ (lett (rec' .id (fA .id) (fX .id) (fS .id)) body) (env f x t) l' ∧
      List.Forall₂ (RelJ M 300) l' ((simS t l).flatMap Q2) := by
  obtain ⟨l1, h1, h1'⟩ := h
  have e := rec_ev (Dt.id (env f x t)) (Dt.fA (Dt.id _)) (Dt.fX (Dt.id _)) (Dt.fS (Dt.id _)) h1
  refine lett_rel e (Q := simS t l) (R := fun s q => s.th = q.1.th ∧ s.bill = [] ∧ s.out = .cons q.1.out q.2.enc ∧
    s.cost ≤ M * q.1.cost + 30) ?_ ?_
  · rw [List.forall₂_map_left_iff]
    refine h1'.imp fun r q hr => ⟨hr.th, hr.bill, hr.out, ?_⟩
    have := hr.cost
    simp only [Run.delay]
    omega
  · rintro s - q hq ⟨e1, e2, e3, e4⟩
    obtain ⟨l2, h2, h2'⟩ := hb q hq
    rw [← e3] at h2
    refine ⟨l2, h2, h2'.imp fun u p hu => ?_⟩
    obtain ⟨f1, f2, f3, f4⟩ := hu
    refine ⟨?_, ?_, f3, ?_⟩
    · simp only [e1, f2]
    · simp only [e2, f1, List.append_nil]
    · simp only
      omega
theorem call1_rel {f x : Tree} {t : Bt} {M : ℕ} {l : List (Run A)}
    (h : ∃ l', Ev θ IF (env f.tl.hd x t) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t l)) :
    ∃ l', Ev θ call1 (env f x t) l' ∧ List.Forall₂ (fun s q => s.th = q.1.th ∧ s.bill = [] ∧
      s.out = .cons (env f x t) (.cons q.1.out q.2.enc) ∧ s.cost ≤ M * q.1.cost + 30) l' (simS t l) := by
  obtain ⟨l1, h1, h1'⟩ := h
  have e := Ev.cons (Dt.id (θ := θ) (env f x t))
    (rec_ev (Dt.id (env f x t)) (.hd (Dt.fA (Dt.id _))) (Dt.fX (Dt.id _)) (Dt.fS (Dt.id _)) h1)
  refine ⟨_, e, ?_⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff, List.forall₂_map_left_iff]
  refine h1'.imp fun r q hr => ⟨?_, ?_, ?_, ?_⟩
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.th]
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.bill]
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.out]
  · have := hr.cost
    simp only [Run.seq, Run.tick, Run.det, Run.delay]
    omega
theorem call2_rel {f x o : Tree} {t t1 : Bt} {M : ℕ} {l : List (Run A)}
    (h : ∃ l', Ev θ IF (env f.tl.tl x t1) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t1 l)) :
    ∃ l', Ev θ call2 (.cons (env f x t) (.cons o t1.enc)) l' ∧ List.Forall₂ (fun s q => s.th = q.1.th ∧ s.bill = [] ∧
      s.out = .cons (.cons (env f x t) (.cons o t1.enc)) (.cons q.1.out q.2.enc) ∧ s.cost ≤ M * q.1.cost + 30) l'
      (simS t1 l) := by
  obtain ⟨l1, h1, h1'⟩ := h
  have hb : Dt θ (.hd .id) (.cons (env f x t) (.cons o t1.enc)) (env f x t) 2 := .hd (.id _)
  have e := Ev.cons (Dt.id (θ := θ) (.cons (env f x t) (.cons o t1.enc)))
    (rec_ev hb (.tl (Dt.fA hb)) (Dt.fX hb) (t := t1) (.tl (.tl (Dt.id _))) h1)
  refine ⟨_, e, ?_⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff, List.forall₂_map_left_iff]
  refine h1'.imp fun r q hr => ⟨?_, ?_, ?_, ?_⟩
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.th]
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.bill]
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.out]
  · have := hr.cost
    simp only [Run.seq, Run.tick, Run.det, Run.delay]
    omega
theorem flatMap_single {α β : Type*} (l : List α) (g : α → β) : (l.flatMap fun a => [g a]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem interp {H : ℕ} {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) :
    ∀ f, Fm.ofTree f = F → ∀ t : Bt, t.ht ≤ H →
      ∃ l', Ev θ IF (env f x t) l' ∧ List.Forall₂ (RelJ (MM H) 0) l' (simS t l) := by
  have hM : 1000 ≤ MM H := by unfold MM; omega
  induction h with
  | quote c x =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := .cons (fA .id) (fS .id)) (by rw [h1]; rfl) ⟨_, Dt.cons (Dt.fA (Dt.id _)) (Dt.fS (Dt.id _)), ?_⟩
    simp only [simS, Run.det, List.filterMap_cons, Bt.decAll, Option.map_some, List.filterMap_nil]
    refine .cons ⟨rfl, rfl, rfl, ?_⟩ .nil
    simp only
    omega
  | id x =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := .cons (fX .id) (fS .id)) (by rw [h1]; rfl) ⟨_, Dt.cons (Dt.fX (Dt.id _)) (Dt.fS (Dt.id _)), ?_⟩
    simp only [simS, Run.det, List.filterMap_cons, Bt.decAll, Option.map_some, List.filterMap_nil]
    refine .cons ⟨rfl, rfl, rfl, ?_⟩ .nil
    simp only
    omega
  | @hd a x l h ih =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    rw [simS_map (G := fun r => r.tick r.out.hd) (fun _ => rfl), ← flatMap_single]
    refine call0 (ih f.tl rfl t ht) fun q hq => ⟨_, Dt.cons (.hd (.hd (.id _))) (.tl (.id _)), ?_⟩
    refine .cons ⟨rfl, mul_one _, rfl, ?_⟩ .nil
    simp only [Run.tick, Run.det]
    nlinarith
  | @tl a x l h ih =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    rw [simS_map (G := fun r => r.tick r.out.tl) (fun _ => rfl), ← flatMap_single]
    refine call0 (ih f.tl rfl t ht) fun q hq => ⟨_, Dt.cons (.tl (.hd (.id _))) (.tl (.id _)), ?_⟩
    refine .cons ⟨rfl, mul_one _, rfl, ?_⟩ .nil
    simp only [Run.tick, Run.det]
    nlinarith
  | @cons a b x la lb ha hb iha ihb =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    obtain ⟨l1, e1, r1⟩ := call1_rel (iha f.tl.hd rfl t ht)
    rw [simS_flatMap (G := fun r s => (r.seq s).tick (.cons r.out s.out)) (fun _ _ => rfl)]
    refine lett_rel e1 r1 fun s _ q hq hs => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    have hqt : q.2.ht ≤ H := (Bt.ht_decAll (mem_simS hq).2).trans_le ht
    obtain ⟨l2, e2, r2⟩ := call2_rel (f := f) (o := q.1.out) (t := t) (ihb f.tl.tl rfl q.2 hqt)
    rw [← s3] at e2
    rw [← flatMap_single]
    refine lett_rel e2 r2 fun u _ p hp hu => ?_
    obtain ⟨u1, u2, u3, u4⟩ := hu
    rw [u3]
    refine ⟨_, Dt.cons (.cons (.hd (.tl (.hd (.id _)))) (.hd (.tl (.id _)))) (.tl (.tl (.id _))), .cons ⟨?_, ?_, rfl, ?_⟩ .nil⟩
    · simp [Run.det, Run.seq, Run.tick, s1, u1]
    · simp [Run.det, s2, u2]
    · simp only [Run.det, Run.seq, Run.tick]
      nlinarith
  | @ite a b c x la L ha hb hc iha ihb ihc =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    obtain ⟨l1, e1, r1⟩ := call1_rel (iha f.tl.hd rfl t ht)
    rw [simS_flatMap (G := fun r s => (r.seq s).tick s.out) (fun _ _ => rfl)]
    refine lett_rel e1 r1 fun s _ q hq hs => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    have hqt : q.2.ht ≤ H := (Bt.ht_decAll (mem_simS hq).2).trans_le ht
    have hy : Dt θ (.hd .id) s.out (env f x t) 2 := by rw [s3]; exact .hd (.id _)
    have hv : Dt θ (.hd (.tl .id)) s.out q.1.out 3 := by rw [s3]; exact .hd (.tl (.id _))
    have ht' : Dt θ (.tl (.tl .id)) s.out q.2.enc 3 := by rw [s3]; exact .tl (.tl (.id _))
    by_cases hq0 : q.1.out = .nil
    · obtain ⟨l2, e2, r2⟩ := ihc q.1 (mem_simS hq).1 hq0 f.tl.tl.tl rfl q.2 hqt
      refine ⟨_, Ev.ite_false (hq0 ▸ hv) (rec_ev hy (.tl (.tl (Dt.fA hy))) (Dt.fX hy) ht' e2), ?_⟩
      rw [List.forall₂_map_left_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine r2.imp fun u p hu => ⟨?_, ?_, ?_, ?_⟩
      · simp [Run.delay, Run.seq, Run.tick, s1, hu.th]
      · simp [Run.delay, s2, hu.bill]
      · simp [Run.delay, Run.tick, hu.out]
      · have := hu.cost
        simp only [Run.delay, Run.seq, Run.tick]
        nlinarith
    · obtain ⟨l2, e2, r2⟩ := ihb q.1 (mem_simS hq).1 hq0 f.tl.tl.hd rfl q.2 hqt
      refine ⟨_, Ev.ite_true hv hq0 (rec_ev hy (.hd (.tl (Dt.fA hy))) (Dt.fX hy) ht' e2), ?_⟩
      rw [List.forall₂_map_left_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine r2.imp fun u p hu => ⟨?_, ?_, ?_, ?_⟩
      · simp [Run.delay, Run.seq, Run.tick, s1, hu.th]
      · simp [Run.delay, s2, hu.bill]
      · simp [Run.delay, Run.tick, hu.out]
      · have := hu.cost
        simp only [Run.delay, Run.seq, Run.tick]
        nlinarith
  | @run a b x la lb L ha hb hL iha ihb ih =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    obtain ⟨l1, e1, r1⟩ := call1_rel (iha f.tl.hd rfl t ht)
    have hlist : (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out) =
        la.flatMap fun r => (lb.flatMap fun s => (L r s).map fun t => s.seq t).map fun u => (r.seq u).tick u.out := by
      refine List.flatMap_congr fun r _ => ?_
      rw [List.map_flatMap]
      refine List.flatMap_congr fun s _ => ?_
      rw [List.map_map]
      refine List.map_congr_left fun u _ => ?_
      simp only [Function.comp_apply, Run.seq_assoc]
      rfl
    rw [hlist, simS_flatMap (G := fun r s => (r.seq s).tick s.out) (fun _ _ => rfl)]
    refine lett_rel e1 r1 fun s _ q hq hs => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    have hqt : q.2.ht ≤ H := (Bt.ht_decAll (mem_simS hq).2).trans_le ht
    obtain ⟨l2, e2, r2⟩ := call2_rel (f := f) (o := q.1.out) (t := t) (ihb f.tl.tl rfl q.2 hqt)
    rw [← s3] at e2
    rw [simS_flatMap (G := fun r s => r.seq s) (fun _ _ => rfl), List.map_flatMap]
    refine lett_rel e2 r2 fun u _ p hp hu => ?_
    obtain ⟨u1, u2, u3, u4⟩ := hu
    have hpt : p.2.ht ≤ H := (Bt.ht_decAll (mem_simS hp).2).trans_le hqt
    obtain ⟨l3, e3, r3⟩ := ih q.1 (mem_simS hq).1 p.1 (mem_simS hp).1 q.1.out rfl p.2 hpt
    have hy : Dt θ (.hd (.hd .id)) u.out (env f x t) 3 := by rw [u3]; exact .hd (.hd (.id _))
    have hf' : Dt θ (.hd (.tl (.hd .id))) u.out q.1.out 4 := by rw [u3]; exact .hd (.tl (.hd (.id _)))
    have hx : Dt θ (.hd (.tl .id)) u.out p.1.out 3 := by rw [u3]; exact .hd (.tl (.id _))
    have ht' : Dt θ (.tl (.tl .id)) u.out p.2.enc 3 := by rw [u3]; exact .tl (.tl (.id _))
    refine ⟨_, rec_ev hy hf' hx ht' e3, ?_⟩
    rw [List.forall₂_map_left_iff, List.map_map, List.forall₂_map_right_iff]
    refine r3.imp fun v w hv => ⟨?_, ?_, ?_, ?_⟩
    · simp [Run.delay, Run.seq, Run.tick, s1, u1, hv.th]
    · simp [Run.delay, s2, u2, hv.bill]
    · simp [Run.delay, Run.seq, Run.tick, hv.out]
    · have := hv.cost
      simp only [Run.delay, Run.seq, Run.tick, Function.comp_apply]
      nlinarith
  | guess x =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := .cons .guess (fS .id)) (by rw [h1]; rfl) ⟨_, Ev.cons (.guess _) (Dt.fS (Dt.id _)), ?_⟩
    simp only [simS, Run.det, List.filterMap_cons, Bt.decAll, Option.map_some, List.filterMap_nil]
    refine .cons ⟨?_, rfl, rfl, ?_⟩ (.cons ⟨?_, rfl, rfl, ?_⟩ .nil)
    · simp [Run.seq, Run.tick]
    · simp only [Run.seq, Run.tick]; omega
    · simp [Run.seq, Run.tick]
    · simp only [Run.seq, Run.tick]; omega
  | fail x =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    obtain ⟨k', hk', h'⟩ := selF_ev (cs := caseL) (b := fO .id) (Dt.fO (Dt.id (θ := θ) (env f x t))) (l := [])
      (fun c' hc' => by
        rcases h1 with h1 | h1
        · rw [h1] at hc'
          obtain rfl := Option.some.inj hc'
          exact .fail _
        · rw [List.getElem?_eq_none (by simpa [caseL] using h1)] at hc'
          simp at hc')
      (fun _ => rfl)
    exact ⟨_, h', by simp [simS]⟩
  | @theta a x l h ih =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    rw [simS_map (G := fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩) (fun _ => rfl), ← flatMap_single]
    refine call0 (ih f.tl rfl t ht) fun q hq => ⟨_, Ev.cons (Ev.theta (Dt.hd (.id _))) (Dt.tl (.id _)), ?_⟩
    refine .cons ⟨rfl, ?_, rfl, ?_⟩ .nil
    · simp [Run.seq, Run.tick, Run.det]
    · simp only [Run.seq, Run.tick, Run.det]
      nlinarith
  | @mul a x l h ih =>
    intro f hf t ht
    rcases Fm.ofTree_cases f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hf] at h2 <;> try cases h2
    refine IF_case (c := _) (by rw [h1]; rfl) ?_
    have hlist : simS t (l.map fun r => (⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩ : Run A)) =
        (simS t l).flatMap fun q => ((Bt.dec q.1.out.path q.2).map fun t' =>
          ((⟨q.1.cost + 1, q.1.th, q.1.bill ++ [q.1.out.path], .nil⟩ : Run A), t')).toList := by
      clear ih h
      induction l with
      | nil => rfl
      | cons r l ih =>
        simp only [simS, List.map_cons, List.filterMap_cons, Bt.decAll_append] at ih ⊢
        cases hd : Bt.decAll r.bill t with
        | none =>
          simp only [Option.bind_none, Option.map_none]
          exact ih
        | some t1 =>
          simp only [Option.bind_some, Bt.decAll, Option.map_some, List.flatMap_cons]
          cases hd2 : Bt.dec r.out.path t1 with
          | none =>
            simp only [Option.bind_none, Option.map_none, Option.toList_none, List.nil_append]
            exact ih
          | some t2 =>
            simp only [Option.bind_some, Option.map_some, Option.toList_some, List.singleton_append]
            rw [ih]
    rw [hlist]
    refine call0 (ih f.tl rfl t ht) fun q hq => ?_
    have hqt : q.2.ht ≤ H := (Bt.ht_decAll (mem_simS hq).2).trans_le ht
    cases hd : Bt.dec q.1.out.path q.2 with
    | none =>
      refine ⟨_, Ev.cons_nil_right (Dt.quote _ _) (Ev.run_nil (.quote _ _) (.cons (.quote _ _) (.id _)) ?_), .nil⟩
      rw [Fm.ofTree_code]
      exact DC_none hd
    | some t2 =>
      obtain ⟨k, hk, hdc⟩ := DC_some (θ := θ) hd
      refine ⟨_, Dt.cons (.quote _ _) (.run (.quote _ _) (.cons (.quote _ _) (.id _)) (i := k) ?_), .cons ⟨rfl, ?_, rfl, ?_⟩ .nil⟩
      · rw [Fm.ofTree_code]
        exact hdc
      · simp [Run.det]
      · simp only [Run.det]
        have : 60 * q.2.ht + 420 ≤ MM H := by unfold MM; omega
        nlinarith
end NS1
end

-- NS1.Postpone
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R]
inductive KT (R : Type) where
  | none
  | leaf (c : R)
  | node (l r : KT R)
namespace KT
def nds : KT R → ℕ
  | none => 1
  | leaf _ => 1
  | node l r => l.nds + r.nds + 1
def ht : KT R → ℕ
  | none => 0
  | leaf _ => 0
  | node l r => max l.ht r.ht + 1
def lookup : KT R → List Bool → R
  | none, _ => 0
  | leaf c, [] => c
  | leaf _, _ :: _ => 0
  | node _ _, [] => 0
  | node _ r, true :: p => r.lookup p
  | node l _, false :: p => l.lookup p
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | J + 1 => [false, true].flatMap fun b => (words J).map (b :: ·)
def val : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * val w
def budg (J : ℕ) : KT R → List (Bt × R)
  | none => [(.none, 1)]
  | leaf c => (words J).map fun w => (.leaf w, c ^ val w)
  | node l r => (l.budg J).flatMap fun p => (r.budg J).map fun q => (.node p.1 q.1, p.2 * q.2)
end KT
def ok (t : Bt) (b : List (List Bool)) : Bool := ((Bt.decAll b t).map Bt.zero).getD false
theorem ok_nil (t : Bt) : ok t [] = t.zero := rfl
theorem ok_cons (t : Bt) (p : List Bool) (b : List (List Bool)) :
    ok t (p :: b) = ((Bt.dec p t).map fun t' => ok t' b).getD false := by
  unfold ok
  simp only [Bt.decAll]
  cases Bt.dec p t <;> rfl
theorem all_not_iff (w : List Bool) : (w.all (! ·)) = true ↔ KT.val w = 0 := by
  induction w with
  | nil => simp [KT.val]
  | cons b w ih =>
    cases b with
    | true => simp [KT.val]
    | false => simp [KT.val, ← ih]
theorem decw_val (w : List Bool) : (decw w = none ∧ KT.val w = 0) ∨ ∃ w', decw w = some w' ∧ KT.val w = KT.val w' + 1 := by
  induction w with
  | nil => left; simp [decw, KT.val]
  | cons b w ih =>
    cases b with
    | true => right; exact ⟨false :: w, rfl, by simp [KT.val]; omega⟩
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
      · left; simp [decw, h1, KT.val, h2]
      · right
        refine ⟨true :: w', by simp [decw, h1], ?_⟩
        simp only [KT.val, h2]
        simp
        omega
theorem ok_leaf (w : List Bool) (b : List (List Bool)) :
    ok (.leaf w) b = true ↔ (∀ p ∈ b, p = []) ∧ KT.val w = b.length := by
  induction b generalizing w with
  | nil =>
    rw [ok_nil, Bt.zero, all_not_iff]
    simp
  | cons p b ih =>
    rw [ok_cons]
    cases p with
    | cons a p => simp [Bt.dec]
    | nil =>
      rcases decw_val w with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
      · simp only [Bt.dec, h1, Option.map_none, Option.getD_none, Bool.false_eq_true, List.length_cons, false_iff]
        rintro ⟨-, h⟩
        omega
      · simp only [Bt.dec, h1, Option.map_some, Option.getD_some, ih, List.mem_cons, forall_eq_or_imp, true_and,
          List.length_cons]
        refine and_congr_right fun _ => ?_
        omega
def part (a : Bool) (b : List (List Bool)) : List (List Bool) := b.filterMap fun p => match p with
  | [] => none
  | c :: p => if c = a then some p else none
theorem part_cons (a c : Bool) (p : List Bool) (b : List (List Bool)) :
    part a ((c :: p) :: b) = if c = a then p :: part a b else part a b := by
  unfold part
  by_cases h : c = a <;> simp [h]
theorem length_part_le (a : Bool) (b : List (List Bool)) : (part a b).length ≤ b.length :=
  List.length_filterMap_le _ _
theorem ok_node (l r : Bt) (b : List (List Bool)) :
    ok (.node l r) b = true ↔ [] ∉ b ∧ ok l (part false b) = true ∧ ok r (part true b) = true := by
  induction b generalizing l r with
  | nil => simp [ok_nil, part, Bt.zero]
  | cons p b ih =>
    rw [ok_cons]
    cases p with
    | nil => simp [Bt.dec]
    | cons a p =>
      cases a with
      | true =>
        rw [part_cons, part_cons, if_neg (by simp), if_pos rfl, ok_cons]
        cases h : Bt.dec p r with
        | none => simp [Bt.dec, h]
        | some r' => simp [Bt.dec, h, ih]
      | false =>
        rw [part_cons, part_cons, if_pos rfl, if_neg (by simp), ok_cons]
        cases h : Bt.dec p l with
        | none => simp [Bt.dec, h]
        | some l' => simp [Bt.dec, h, ih]
theorem ok_none (b : List (List Bool)) : ok .none b = true ↔ b = [] := by
  cases b with
  | nil => simp [ok_nil, Bt.zero]
  | cons p b => simp [ok_cons, Bt.dec]
theorem sum_words (J n : ℕ) (c : R) :
    ((KT.words J).map fun w => if KT.val w = n then c else 0).sum = if n < 2 ^ J then c else 0 := by
  induction J generalizing n with
  | zero =>
    by_cases h : n = 0
    · subst h
      simp [KT.words, KT.val]
    · have h' : ¬ 0 = n := fun e => h e.symm
      simp [KT.words, KT.val, h, h']
  | succ J ih =>
    have e0 : ((KT.words J).map fun w => if KT.val (false :: w) = n then c else 0).sum =
        if n % 2 = 0 ∧ n < 2 ^ (J + 1) then c else 0 := by
      by_cases h : n % 2 = 0
      · have : ∀ w, (KT.val (false :: w) = n) = (KT.val w = n / 2) := by
          intro w
          simp only [KT.val, Bool.false_eq_true, if_false, zero_add, eq_iff_iff]
          omega
        simp only [this, ih, h, true_and]
        refine if_congr ?_ rfl rfl
        rw [pow_succ]
        omega
      · have : ∀ w, (KT.val (false :: w) = n) = False := by
          intro w
          simp only [KT.val, Bool.false_eq_true, if_false, zero_add, eq_iff_iff, iff_false]
          omega
        simp [this, h]
    have e1 : ((KT.words J).map fun w => if KT.val (true :: w) = n then c else 0).sum =
        if n % 2 = 1 ∧ n < 2 ^ (J + 1) then c else 0 := by
      by_cases h : n % 2 = 1
      · have : ∀ w, (KT.val (true :: w) = n) = (KT.val w = n / 2) := by
          intro w
          simp only [KT.val, if_true, eq_iff_iff]
          omega
        simp only [this, ih, h, true_and]
        refine if_congr ?_ rfl rfl
        rw [pow_succ]
        omega
      · have : ∀ w, (KT.val (true :: w) = n) = False := by
          intro w
          simp only [KT.val, if_true, eq_iff_iff, iff_false]
          omega
        simp [this, h]
    simp only [KT.words, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_map,
      List.sum_append, Function.comp_def]
    rw [e0, e1]
    by_cases hn : n < 2 ^ (J + 1)
    · rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, hn]
    · simp [hn]
theorem sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem prod_lookup_node (l r : KT R) (b : List (List Bool)) : (b.map (KT.node l r).lookup).prod =
    if [] ∈ b then 0 else ((part false b).map l.lookup).prod * ((part true b).map r.lookup).prod := by
  induction b with
  | nil => simp [part]
  | cons p b ih =>
    cases p with
    | nil => simp [KT.lookup]
    | cons a p =>
      rw [List.map_cons, List.prod_cons, ih, part_cons, part_cons]
      cases a with
      | true =>
        by_cases h : [] ∈ b
        · simp [h]
        · simp only [h, KT.lookup, List.mem_cons, if_false, Bool.true_eq_false, if_true, List.map_cons, List.prod_cons,
            reduceCtorEq, or_self]
          ring
      | false =>
        by_cases h : [] ∈ b
        · simp [h]
        · simp only [h, KT.lookup, List.mem_cons, if_false, Bool.false_eq_true, if_true, List.map_cons, List.prod_cons,
            reduceCtorEq, or_self]
          ring
theorem sum_budg (J : ℕ) (K : KT R) (b : List (List Bool)) (hb : b.length < 2 ^ J) :
    ((K.budg J).map fun q => if ok q.1 b = true then q.2 else 0).sum = (b.map K.lookup).prod := by
  induction K generalizing b with
  | none =>
    simp only [KT.budg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ok_none]
    cases b with
    | nil => simp
    | cons p b => simp [KT.lookup]
  | leaf c =>
    simp only [KT.budg, List.map_map, Function.comp_def, ok_leaf]
    by_cases h : ∀ p ∈ b, p = []
    · have e1 : ((KT.words J).map fun w => if (∀ p ∈ b, p = []) ∧ KT.val w = b.length then c ^ KT.val w else 0) =
          (KT.words J).map fun w => if KT.val w = b.length then c ^ b.length else 0 := by
        refine List.map_congr_left fun w _ => ?_
        by_cases h2 : KT.val w = b.length
        · simp [h2, if_pos h]
        · simp [h2]
      rw [e1, sum_words, if_pos hb]
      have : b.map (KT.leaf c).lookup = List.replicate b.length c := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun x hx => ?_⟩
        rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [h p hp]
        rfl
      rw [this, List.prod_replicate]
    · simp only [h, false_and, if_false, List.map_const', List.sum_replicate, smul_zero]
      push Not at h
      obtain ⟨p, hp, hne⟩ := h
      symm
      apply List.prod_eq_zero
      rw [List.mem_map]
      refine ⟨p, hp, ?_⟩
      cases p with
      | nil => exact absurd rfl hne
      | cons a p => rfl
  | node l r ihl ihr =>
    have h1 := ihl (part false b) (lt_of_le_of_lt (length_part_le _ _) hb)
    have h2 := ihr (part true b) (lt_of_le_of_lt (length_part_le _ _) hb)
    rw [prod_lookup_node, ← h1, ← h2]
    simp only [KT.budg, sum_flatMap_map, List.map_map, Function.comp_def, ok_node]
    by_cases h : [] ∈ b
    · simp [h]
    · simp only [h, not_false_eq_true, true_and, if_false]
      rw [← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      by_cases h3 : ok p.1 (part false b) = true <;> by_cases h4 : ok q.1 (part true b) = true <;> simp [h3, h4]
section Weights
variable [Algebra A R]
def wt (κ : List Bool → R) (r : Run A) : R := algebraMap A R r.th * (r.bill.map κ).prod
def val (κ : List Bool → R) (l : List (Run A)) : R := (l.map (wt κ)).sum
def pval (l : List (Run A)) : A := (l.map Run.th).sum
end Weights
def WF : Fm := lett (.cons (.quote AZ.code) (.tl (lett (.cons (.quote IF.code) .id) IF))) AZ
theorem simS_cons (t : Bt) (r : Run A) (l : List (Run A)) :
    simS t (r :: l) = ((Bt.decAll r.bill t).map fun t' => (r, t')).toList ++ simS t l := by
  simp only [simS, List.filterMap_cons]
  cases Bt.decAll r.bill t <;> rfl
theorem map_simS (t : Bt) (l : List (Run A)) :
    ((simS t l).flatMap fun q => if q.2.zero then [q] else []).map (fun q => q.1.th) =
      (l.filter fun r => ok t r.bill).map Run.th := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [simS_cons, List.flatMap_append, List.map_append, ih, List.filter_cons]
    cases hd : Bt.decAll r.bill t with
    | none =>
      have : ok t r.bill = false := by rw [ok, hd]; rfl
      simp [this]
    | some t' =>
      have : ok t r.bill = t'.zero := by rw [ok, hd]; rfl
      rw [this]
      by_cases hz : t'.zero <;> simp [hz]
theorem sum_filter_th (t : Bt) (l : List (Run A)) :
    ((l.filter fun r => ok t r.bill).map Run.th).sum = (l.map fun r => if ok t r.bill = true then r.th else 0).sum := by
  induction l with
  | nil => rfl
  | cons r l ih => cases hr : ok t r.bill <;> simp [hr, ih]
theorem WF_ev {H T : ℕ} {p d : Tree} {l : List (Run A)} (h : Ev θ (Fm.ofTree p) d l) (hT : ∀ r ∈ l, r.cost ≤ T)
    {t : Bt} (ht : t.ht ≤ H) : ∃ l', Ev θ WF (.cons p (.cons d t.enc)) l' ∧
      (∀ r ∈ l', r.bill = [] ∧ r.cost ≤ MM H * T + 40 * t.nds + 40) ∧
      l'.map Run.th = (l.filter fun r => ok t r.bill).map Run.th := by
  obtain ⟨l1, e1, r1⟩ := interp h p rfl t ht
  obtain ⟨l2, e2, r2⟩ := lett_rel (body := IF) (Dt.cons (.quote IF.code (.cons p (.cons d t.enc))) (.id _))
    (Q := [()]) (R := fun s _ => s = .det 3 (env p d t)) (.cons rfl .nil) (Q2 := fun _ => simS t l)
    (R2 := fun r q => r.th = q.1.th ∧ r.bill = [] ∧ r.out = .cons q.1.out q.2.enc ∧ r.cost ≤ MM H * q.1.cost + 5)
    (by
      rintro s - - - rfl
      refine ⟨l1, e1, r1.imp fun r q hr => ⟨?_, ?_, hr.out, ?_⟩⟩
      · simp [Run.det, hr.th]
      · simp [Run.det, hr.bill]
      · have := hr.cost
        simp only [Run.det]
        omega)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at r2
  have e3 := Ev.cons (Dt.quote (θ := θ) AZ.code (.cons p (.cons d t.enc))) (Ev.tl e2)
  obtain ⟨l4, e4, r4⟩ := lett_rel (body := AZ) e3 (Q := simS t l)
    (R := fun r q => r.th = q.1.th ∧ r.bill = [] ∧ r.out = .cons AZ.code q.2.enc ∧ r.cost ≤ MM H * q.1.cost + 10) (by
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff, List.forall₂_map_left_iff]
      refine r2.imp fun r q hr => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [Run.seq, Run.tick, Run.det, h1]
      · simp [Run.seq, Run.tick, Run.det, h2]
      · simp [Run.seq, Run.tick, Run.det, h3]
      · simp only [Run.seq, Run.tick, Run.det]
        omega) (Q2 := fun q => if q.2.zero then [q] else [])
    (R2 := fun r q => r.th = q.1.th ∧ r.bill = [] ∧ r.cost ≤ MM H * q.1.cost + 40 * t.nds + 40) (by
      rintro s - q hq ⟨h1, h2, h3, h4⟩
      obtain ⟨k, hk, o, h5⟩ := AZ_ev (θ := θ) q.2
      rw [← h3] at h5
      refine ⟨_, h5, ?_⟩
      have hn : q.2.nds = t.nds := Bt.nds_decAll (mem_simS hq).2
      by_cases hz : q.2.zero
      · simp only [hz, if_true]
        refine .cons ⟨?_, ?_, ?_⟩ .nil
        · simp [Run.det, h1]
        · simp [Run.det, h2]
        · simp only [Run.det]
          omega
      · simp only [hz]
        exact .nil)
  refine ⟨l4, e4, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, h1, h2, h3⟩ := forall₂_exists r4 hr
    refine ⟨h2, h3.trans ?_⟩
    rw [List.mem_flatMap] at hq
    obtain ⟨q', hq', hq⟩ := hq
    have : q = q' := by
      split_ifs at hq
      · simpa using hq
      · simp at hq
    subst this
    have := hT _ (mem_simS hq').1
    have := Nat.mul_le_mul_left (MM H) this
    omega
  · rw [← map_simS]
    clear e4
    generalize ((simS t l).flatMap fun q => if q.2.zero then [q] else []) = Q at r4
    induction r4 with
    | nil => rfl
    | cons h _ ih => simp [h.1, ih]
variable [Algebra A R]
theorem val_eq_sum_budg {J : ℕ} {K : KT R} {κ : List Bool → R} {l : List (Run A)}
    (hJ : ∀ r ∈ l, r.bill.length < 2 ^ J) (hκ : ∀ r ∈ l, ∀ p ∈ r.bill, κ p = K.lookup p) :
    val κ l = ((K.budg J).map fun q =>
      q.2 * algebraMap A R (l.map fun r => if ok q.1 r.bill = true then r.th else 0).sum).sum := by
  induction l with
  | nil => simp [val]
  | cons r l ih =>
    have h1 := ih (fun r hr => hJ r (List.mem_cons_of_mem _ hr)) fun r hr => hκ r (List.mem_cons_of_mem _ hr)
    have h2 := sum_budg J K r.bill (hJ r List.mem_cons_self)
    have h3 : (r.bill.map κ).prod = (r.bill.map K.lookup).prod := by
      congr 1
      exact List.map_congr_left fun p hp => hκ r List.mem_cons_self p hp
    have h4 : val κ (r :: l) = wt κ r + val κ l := by simp [val]
    rw [h4, h1, wt, h3, ← h2, ← List.sum_map_mul_left, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [List.map_cons, List.sum_cons, map_add, mul_add]
    congr 1
    by_cases h : ok q.1 r.bill = true
    · simp only [h, if_true]
      ring
    · simp [h]
end NS1
end

-- NS1.Guess
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R]
namespace KT
def comb (c : R) : ℕ → KT R
  | 0 => none
  | n + 1 => node (leaf c) (comb (c ^ 2) n)
def expand (B : ℕ) : KT R → KT R
  | none => none
  | leaf c => comb c B
  | node l r => node (l.expand B) (r.expand B)
def combVal (c : R) : List Bool → R
  | [] => 0
  | [false] => c
  | false :: _ :: _ => 0
  | true :: p => combVal (c ^ 2) p
def lk : KT R → List Bool → R
  | none, _ => 0
  | leaf c, p => combVal c p
  | node _ _, [] => 0
  | node _ r, true :: p => r.lk p
  | node l _, false :: p => l.lk p
def pw (b : ℕ) : List Bool := List.replicate b true ++ [false]
def InB (B : ℕ) : KT R → List Bool → Prop
  | none, _ => False
  | leaf _, p => ∃ b < B, p = pw b
  | node _ _, [] => False
  | node _ r, true :: p => r.InB B p
  | node l _, false :: p => l.InB B p
def Leaf : KT R → List Bool → Prop
  | none, _ => False
  | leaf _, p => p = []
  | node _ _, [] => False
  | node _ r, true :: p => r.Leaf p
  | node l _, false :: p => l.Leaf p
theorem Leaf.inB {K : KT R} {p : List Bool} (h : K.Leaf p) {b B : ℕ} (hb : b < B) : K.InB B (p ++ pw b) := by
  induction K generalizing p with
  | none => exact h.elim
  | leaf c =>
    have h : p = [] := h
    subst h
    exact ⟨b, hb, rfl⟩
  | node l r ihl ihr =>
    cases p with
    | nil => exact h.elim
    | cons a p =>
      cases a with
      | true => exact ihr h
      | false => exact ihl h
theorem pw_succ (b : ℕ) : pw (b + 1) = true :: pw b := rfl
theorem combVal_pw (c : R) (b : ℕ) : combVal c (pw b) = c ^ 2 ^ b := by
  induction b generalizing c with
  | zero => simp [pw, combVal]
  | succ b ih => rw [pw_succ, combVal, ih, ← pow_mul, pow_succ' 2 b]
theorem Leaf.lk {K : KT R} {p : List Bool} (h : K.Leaf p) : ∃ c, ∀ i, K.lk (p ++ pw i) = c ^ 2 ^ i := by
  induction K generalizing p with
  | none => exact h.elim
  | leaf c =>
    have h : p = [] := h
    subst h
    exact ⟨c, fun i => combVal_pw c i⟩
  | node l r ihl ihr =>
    cases p with
    | nil => exact h.elim
    | cons a p =>
      cases a with
      | true => exact ihr h
      | false => exact ihl h
theorem lookup_comb (c : R) {B b : ℕ} (h : b < B) : (comb c B).lookup (pw b) = combVal c (pw b) := by
  induction b generalizing c B with
  | zero =>
    cases B with
    | zero => omega
    | succ B => rfl
  | succ b ih =>
    cases B with
    | zero => omega
    | succ B =>
      rw [pw_succ, comb, lookup, combVal]
      exact ih _ (by omega)
theorem lookup_expand {B : ℕ} {K : KT R} {p : List Bool} (h : K.InB B p) : K.lk p = (K.expand B).lookup p := by
  induction K generalizing p with
  | none => exact h.elim
  | leaf c =>
    obtain ⟨b, hb, rfl⟩ := h
    rw [expand, lookup_comb c hb, lk]
  | node l r ihl ihr =>
    cases p with
    | nil => exact h.elim
    | cons a p =>
      cases a with
      | true => exact ihr h
      | false => exact ihl h
theorem InB.mono {B B' : ℕ} (hB : B ≤ B') {K : KT R} {p : List Bool} (h : K.InB B p) : K.InB B' p := by
  induction K generalizing p with
  | none => exact h
  | leaf c =>
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨b, lt_of_lt_of_le hb hB, rfl⟩
  | node l r ihl ihr =>
    cases p with
    | nil => exact h
    | cons a p =>
      cases a with
      | true => exact ihr h
      | false => exact ihl h
theorem nds_comb (c : R) (n : ℕ) : (comb c n).nds = 2 * n + 1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [comb, nds, ih]; omega
theorem nds_pos (K : KT R) : 0 < K.nds := by cases K <;> simp [nds]
theorem nds_expand (B : ℕ) (K : KT R) : (K.expand B).nds ≤ K.nds * (2 * B + 1) := by
  induction K with
  | none => simp [expand, nds]
  | leaf c => simp [expand, nds, nds_comb]
  | node l r ihl ihr =>
    simp only [expand, nds]
    nlinarith
theorem ht_comb (c : R) (n : ℕ) : (comb c n).ht ≤ n := by
  induction n generalizing c with
  | zero => exact le_rfl
  | succ n ih =>
    have := ih (c ^ 2)
    simp only [comb, ht]
    omega
theorem ht_expand (B : ℕ) (K : KT R) : (K.expand B).ht ≤ K.ht + B := by
  induction K with
  | none => simp [expand, ht]
  | leaf c =>
    have := ht_comb c B
    simp only [expand, ht]
    omega
  | node l r ihl ihr =>
    simp only [expand, ht]
    omega
theorem length_words {J : ℕ} {w : List Bool} (h : w ∈ words J) : w.length = J := by
  induction J generalizing w with
  | zero => simp [words] at h; simp [h]
  | succ J ih =>
    simp only [words, List.mem_flatMap, List.mem_map] at h
    obtain ⟨b, -, v, hv, rfl⟩ := h
    simp [ih hv]
theorem ht_budg {J : ℕ} {K : KT R} {q : Bt × R} (h : q ∈ K.budg J) : q.1.ht ≤ K.ht + J + 1 := by
  induction K generalizing q with
  | none =>
    simp only [budg, List.mem_singleton] at h
    subst h
    simp [Bt.ht]
  | leaf c =>
    simp only [budg, List.mem_map] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [Bt.ht, length_words hw, ht]
  | node l r ihl ihr =>
    simp only [budg, List.mem_flatMap, List.mem_map] at h
    obtain ⟨p, hp, q', hq, rfl⟩ := h
    have h1 := ihl hp
    have h2 := ihr hq
    simp only [Bt.ht, ht]
    omega
theorem nds_budg {J : ℕ} {K : KT R} {q : Bt × R} (h : q ∈ K.budg J) : q.1.nds ≤ K.nds * (J + 1) := by
  induction K generalizing q with
  | none =>
    simp only [budg, List.mem_singleton] at h
    subst h
    simp [Bt.nds, nds]
  | leaf c =>
    simp only [budg, List.mem_map] at h
    obtain ⟨w, hw, rfl⟩ := h
    simp [Bt.nds, length_words hw, nds]
  | node l r ihl ihr =>
    simp only [budg, List.mem_flatMap, List.mem_map] at h
    obtain ⟨p, hp, q', hq, rfl⟩ := h
    have h1 := ihl hp
    have h2 := ihr hq
    simp only [Bt.nds, nds]
    nlinarith
end KT
section Formulas
def gbit (p : List Bool) : Fm := .ite .guess (.cons (.mul (.quote (ofBits p))) (.quote .nil)) (.quote .nil)
theorem gbit_ev (p : List Bool) (x : Tree) : Ev θ (gbit p) x [⟨3, 1, [], .nil⟩, ⟨6, 1, [p], one⟩] := by
  have h1 : Ev θ (.cons (.mul (.quote (ofBits p))) (.quote .nil)) x [⟨4, 1, [p], one⟩] := by
    have := Ev.cons (Ev.mul (Ev.quote (θ := θ) (ofBits p) x)) (Ev.quote .nil x)
    simpa [Run.det, Run.seq, Run.tick, one] using this
  have := Ev.ite (L := fun r => if r.out = .nil then [.det 1 .nil] else [⟨4, 1, [p], one⟩]) (Ev.guess (θ := θ) x)
    (b := .cons (.mul (.quote (ofBits p))) (.quote .nil)) (c := .quote .nil)
    (fun r _ h => by rw [if_neg h]; exact h1) (fun r _ h => by rw [if_pos h]; exact Ev.quote .nil x)
  simpa [Run.det, Run.seq, Run.tick, one, gbit] using this
def gw (ν : ℕ → ℕ) (pre : List Bool) (b : ℕ) : ℕ → ℕ → Fm
  | _, 0 => .quote .nil
  | j, n + 1 => .cons (gbit (pre ++ KT.pw (ν (b + j)))) (gw ν pre b (j + 1) n)
def gcomb (ν : ℕ → ℕ) (J : ℕ) (pre : List Bool) : ℕ → ℕ → Fm
  | _, 0 => .quote .nil
  | b, n + 1 => .cons (.cons (.cons (.quote .nil) (gw ν pre b 0 J)) (gcomb ν J pre (b + 1) n)) (.quote .nil)
def gt (ν : ℕ → ℕ) (J B : ℕ) : KT R → List Bool → Fm
  | .none, _ => .quote .nil
  | .leaf _, pre => gcomb ν J pre 0 B
  | .node l r, pre => .cons (.cons (gt ν J B l (pre ++ [false])) (gt ν J B r (pre ++ [true]))) (.quote .nil)
structure RelG (κ : List Bool → R) (P : List Bool → Prop) (c : ℕ) (r : Run A) (q : Bt × R) : Prop where
  th : r.th = 1
  out : r.out = q.1.enc
  bill : (r.bill.map κ).prod = q.2
  names : ∀ p ∈ r.bill, P p
  cost : r.cost ≤ c
variable {κ : List Bool → R} {P : List Bool → Prop} {ν : ℕ → ℕ}
theorem gw_ev {pre : List Bool} {b : ℕ} {c : R} (x : Tree) {n j : ℕ}
    (h : ∀ i < j + n, κ (pre ++ KT.pw (ν (b + i))) = c ^ 2 ^ (b + i) ∧ P (pre ++ KT.pw (ν (b + i)))) :
    ∃ l, Ev θ (gw ν pre b j n) x l ∧ List.Forall₂ (fun r w => r.th = 1 ∧ r.out = ofBits w ∧
      (r.bill.map κ).prod = (c ^ 2 ^ (b + j)) ^ KT.val w ∧ (∀ p ∈ r.bill, P p) ∧ r.cost ≤ 8 * n + 1) l (KT.words n) := by
  induction n generalizing j with
  | zero => exact ⟨_, .quote .nil x, .cons ⟨rfl, rfl, by simp [Run.det, KT.val], by simp [Run.det], by simp [Run.det]⟩ .nil⟩
  | succ n ih =>
    obtain ⟨l, e, hl⟩ := ih (j := j + 1) (fun i hi => h i (by omega))
    obtain ⟨hκ, hP⟩ := h j (by omega)
    refine ⟨_, Ev.cons (gbit_ev _ x) e, ?_⟩
    simp only [KT.words, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hl.imp fun r w hr => ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Run.seq, Run.tick, h1]
      · simp [Run.seq, Run.tick, h2, ofBits, bit]
      · simp only [Run.seq, Run.tick, List.nil_append, h3, KT.val, Bool.false_eq_true, if_false, zero_add, ← pow_mul]
        congr 1
        rw [← add_assoc, pow_succ]
        ring
      · simpa [Run.seq, Run.tick] using h4
      · simp only [Run.seq, Run.tick]
        omega
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hl.imp fun r w hr => ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Run.seq, Run.tick, h1]
      · simp [Run.seq, Run.tick, h2, ofBits, bit]
      · simp only [Run.seq, Run.tick, List.singleton_append, List.map_cons, List.prod_cons, h3, hκ, KT.val, if_true,
          ← pow_mul, ← pow_add]
        congr 1
        rw [← add_assoc, pow_succ]
        ring
      · intro p hp
        simp only [Run.seq, Run.tick, List.singleton_append, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hP
        · exact h4 p hp
      · simp only [Run.seq, Run.tick]
        omega
theorem node_rel {f g : Fm} {x : Tree} {lf lg : List (Run A)} {Qf Qg : List (Bt × R)} {cf cg : ℕ}
    (hf : Ev θ f x lf) (hg : Ev θ g x lg) (rf : List.Forall₂ (RelG κ P cf) lf Qf)
    (rg : List.Forall₂ (RelG κ P cg) lg Qg) : ∃ l, Ev θ (.cons (.cons f g) (.quote .nil)) x l ∧
      List.Forall₂ (RelG κ P (cf + cg + 3)) l
        (Qf.flatMap fun p => Qg.map fun q => (Bt.node p.1 q.1, p.2 * q.2)) := by
  refine ⟨_, Ev.cons (Ev.cons hf hg) (Ev.quote .nil x), ?_⟩
  rw [List.flatMap_assoc]
  refine forall₂_flatMap rf fun r _ p _ hr => ?_
  have e : ((lg.map fun s => (r.seq s).tick (.cons r.out s.out)).flatMap fun u =>
      [Run.det 1 Tree.nil].map fun s => (u.seq s).tick (.cons u.out s.out)) =
      lg.map fun s => ((r.seq s).tick (.cons r.out s.out)).seq (.det 1 .nil) |>.tick (.cons (.cons r.out s.out) .nil) := by
    rw [List.flatMap_map]
    simp only [List.map_cons, List.map_nil]
    exact flatMap_single _ _
  rw [e, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine rg.imp fun s q hs => ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Run.seq, Run.tick, Run.det, hr.th, hs.th]
  · simp [Run.tick, hr.out, hs.out, Bt.enc]
  · simp [Run.seq, Run.tick, Run.det, hr.bill, hs.bill]
  · intro p hp
    simp only [Run.seq, Run.tick, Run.det, List.append_nil, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hr.names p hp
    · exact hs.names p hp
  · have h1 := hr.cost
    have h2 := hs.cost
    simp only [Run.seq, Run.tick, Run.det]
    omega
theorem gcomb_ev {J : ℕ} {pre : List Bool} {c : R} (x : Tree) {n b : ℕ}
    (h : ∀ i < b + n + J, κ (pre ++ KT.pw (ν i)) = c ^ 2 ^ i ∧ P (pre ++ KT.pw (ν i))) :
    ∃ l, Ev θ (gcomb ν J pre b n) x l ∧
      List.Forall₂ (RelG κ P ((8 * J + 10) * n + 1)) l ((KT.comb (c ^ 2 ^ b) n).budg J) := by
  induction n generalizing b with
  | zero =>
    refine ⟨_, .quote .nil x, .cons ⟨rfl, rfl, ?_, ?_, ?_⟩ .nil⟩ <;> simp [Run.det]
  | succ n ih =>
    obtain ⟨lg, eg, rg⟩ := ih (b := b + 1) (fun i hi => h i (by omega))
    obtain ⟨lw, ew, rw'⟩ := gw_ev (θ := θ) (κ := κ) (P := P) (ν := ν) (pre := pre) (b := b) (c := c) x (n := J) (j := 0)
      (fun i hi => h (b + i) (by omega))
    have ef := Ev.cons (Ev.quote (θ := θ) .nil x) ew
    have rf : List.Forall₂ (RelG κ P (8 * J + 3)) ([Run.det 1 Tree.nil].flatMap fun r => lw.map fun s =>
        (r.seq s).tick (.cons r.out s.out)) ((KT.leaf (c ^ 2 ^ b)).budg J) := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, KT.budg]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine rw'.imp fun r w hr => ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Run.seq, Run.tick, Run.det, h1]
      · simp [Run.tick, Run.det, h2, Bt.enc]
      · simpa [Run.seq, Run.tick, Run.det] using h3
      · simpa [Run.seq, Run.tick, Run.det] using h4
      · simp only [Run.seq, Run.tick, Run.det]
        omega
    obtain ⟨l, e, r⟩ := node_rel ef eg rf rg
    refine ⟨l, e, ?_⟩
    have hc : (c ^ 2 ^ b) ^ 2 = c ^ 2 ^ (b + 1) := by rw [← pow_mul, ← pow_succ]
    simp only [KT.comb, KT.budg, hc] at r ⊢
    refine r.imp fun s q hs => ⟨hs.th, hs.out, hs.bill, hs.names, hs.cost.trans ?_⟩
    ring_nf
    omega
theorem gt_ev {J B : ℕ} (x : Tree) (K : KT R) (pre : List Bool)
    (h : ∀ p, K.Leaf p → ∀ i < B + J,
      κ (pre ++ (p ++ KT.pw (ν i))) = K.lk (p ++ KT.pw i) ∧ P (pre ++ (p ++ KT.pw (ν i)))) :
    ∃ l, Ev θ (gt ν J B K pre) x l ∧
      List.Forall₂ (RelG κ P ((8 * J + 10) * (K.expand B).nds)) l ((K.expand B).budg J) := by
  induction K generalizing pre with
  | none =>
    refine ⟨_, .quote .nil x, .cons ⟨rfl, rfl, ?_, ?_, ?_⟩ .nil⟩
    · simp [Run.det]
    · simp [Run.det]
    · simp [Run.det, KT.expand, KT.nds]
  | leaf c =>
    have h' : ∀ i < B + J, κ (pre ++ KT.pw (ν i)) = c ^ 2 ^ i ∧ P (pre ++ KT.pw (ν i)) := by
      intro i hi
      have := h [] rfl i hi
      simpa [KT.lk, KT.combVal_pw] using this
    obtain ⟨l, e, r⟩ := gcomb_ev (θ := θ) (J := J) (pre := pre) (c := c) x (n := B) (b := 0)
      (fun i hi => h' i (by omega))
    refine ⟨l, e, ?_⟩
    simp only [pow_zero, pow_one] at r
    refine r.imp fun s q hs => ⟨hs.th, hs.out, hs.bill, hs.names, hs.cost.trans ?_⟩
    simp only [KT.expand, KT.nds_comb]
    nlinarith
  | node l r ihl ihr =>
    obtain ⟨ll, el, rl⟩ := ihl (pre ++ [false]) (fun p hp i hi => by
      have := h (false :: p) hp i hi
      simpa [KT.lk] using this)
    obtain ⟨lr, er, rr⟩ := ihr (pre ++ [true]) (fun p hp i hi => by
      have := h (true :: p) hp i hi
      simpa [KT.lk] using this)
    obtain ⟨l', e', r'⟩ := node_rel el er rl rr
    refine ⟨l', e', r'.imp fun s q hs => ⟨hs.th, hs.out, hs.bill, hs.names, hs.cost.trans ?_⟩⟩
    simp only [KT.expand, KT.nds]
    nlinarith
end Formulas
section Sizes
theorem size_num (k : ℕ) : (num k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [num, Tree.size, ih]; omega
theorem size_gw (ν : ℕ → ℕ) (pre : List Bool) (b N : ℕ) (n j : ℕ) (h : ∀ i < j + n, ν (b + i) ≤ N) :
    (gw ν pre b j n).code.size ≤ n * (4 * (pre.length + N) + 100) + 4 := by
  induction n generalizing j with
  | zero => simp [gw, Fm.code, Tree.size, size_num]
  | succ n ih =>
    have h1 := ih (j + 1) (fun i hi => h i (by omega))
    have h2 := size_ofBits (pre ++ KT.pw (ν (b + j)))
    have h3 := h j (by omega)
    simp only [KT.pw, List.length_append, List.length_replicate, List.length_singleton] at h2
    simp only [gw, gbit, Fm.code, Tree.size, size_num, KT.pw]
    nlinarith
theorem size_gcomb (ν : ℕ → ℕ) (J : ℕ) (pre : List Bool) (N : ℕ) (n b : ℕ) (h : ∀ i < b + n + J, ν i ≤ N) :
    (gcomb ν J pre b n).code.size ≤ n * ((J + 1) * (4 * (pre.length + N) + 100)) + 4 := by
  induction n generalizing b with
  | zero => simp [gcomb, Fm.code, Tree.size, size_num]
  | succ n ih =>
    have h1 := ih (b + 1) (fun i hi => h i (by omega))
    have h2 := size_gw ν pre b N J 0 (fun i hi => h _ (by omega))
    simp only [gcomb, Fm.code, Tree.size, size_num]
    nlinarith
theorem size_gt (ν : ℕ → ℕ) (J B : ℕ) (K : KT R) (pre : List Bool) (N : ℕ) (h : ∀ i < B + J, ν i ≤ N) :
    (gt ν J B K pre).code.size ≤ (K.expand B).nds * ((J + 1) * (4 * (pre.length + K.ht + N) + 100)) := by
  induction K generalizing pre with
  | none =>
    simp only [gt, Fm.code, Tree.size, size_num, KT.expand, KT.nds, KT.ht]
    nlinarith
  | leaf c =>
    have h1 := size_gcomb ν J pre N B 0 (fun i hi => h i (by omega))
    simp only [gt, KT.expand, KT.nds_comb, KT.ht, add_zero] at h1 ⊢
    refine h1.trans ?_
    have : 100 ≤ (J + 1) * (4 * (pre.length + N) + 100) := by nlinarith
    nlinarith
  | node l r ihl ihr =>
    have h1 := ihl (pre ++ [false])
    have h2 := ihr (pre ++ [true])
    simp only [List.length_append, List.length_singleton] at h1 h2
    simp only [gt, Fm.code, Tree.size, size_num, KT.expand, KT.nds, KT.ht]
    have e1 : (J + 1) * (4 * (pre.length + 1 + l.ht + N) + 100) ≤
        (J + 1) * (4 * (pre.length + (max l.ht r.ht + 1) + N) + 100) := by
      apply Nat.mul_le_mul_left
      have := le_max_left l.ht r.ht
      omega
    have e2 : (J + 1) * (4 * (pre.length + 1 + r.ht + N) + 100) ≤
        (J + 1) * (4 * (pre.length + (max l.ht r.ht + 1) + N) + 100) := by
      apply Nat.mul_le_mul_left
      have := le_max_right l.ht r.ht
      omega
    have e3 : 100 ≤ (J + 1) * (4 * (pre.length + (max l.ht r.ht + 1) + N) + 100) := by nlinarith
    have e4 := h1.trans (Nat.mul_le_mul_left _ e1)
    have e5 := h2.trans (Nat.mul_le_mul_left _ e2)
    nlinarith
end Sizes
end NS1
end

-- NS1.Step
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R] {κ : List Bool → R}
section Values
theorem wt_seq (r s : Run A) : wt κ (r.seq s) = wt κ r * wt κ s := by
  simp only [wt, Run.seq, map_mul, List.map_append, List.prod_append]
  ring
theorem wt_tick (r : Run A) (o : Tree) : wt κ (r.tick o) = wt κ r := rfl
theorem wt_delay (k : ℕ) (r : Run A) : wt κ (r.delay k) = wt κ r := rfl
theorem wt_det (k : ℕ) (o : Tree) : wt κ (Run.det k o : Run A) = 1 := by simp [wt, Run.det]
def sumF (κ : List Bool → R) (l : List (Run A)) (f : Tree → R) : R := (l.map fun r => wt κ r * f r.out).sum
theorem val_eq_sumF (l : List (Run A)) : val κ l = sumF κ l fun _ => 1 := by simp [val, sumF]
theorem sumF_delay (k : ℕ) (l : List (Run A)) (f : Tree → R) : sumF κ (l.map (Run.delay k)) f = sumF κ l f := by
  simp only [sumF, List.map_map]
  rfl
theorem sum_rel {β : Type*} {l : List (Run A)} {Q : List β} {c : β → R} {o : β → Tree} {f : Tree → R}
    (h : List.Forall₂ (fun r q => wt κ r = c q ∧ r.out = o q) l Q) :
    sumF κ l f = (Q.map fun q => c q * f (o q)).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [sumF, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, h.1, h.2]
end Values
section App
def app (p : Tree) (e : Fm) : Fm := .run (.quote p) e
theorem Ev.app {p x : Tree} {e : Fm} {le : List (Run A)} (he : Ev θ e x le)
    (h : ∀ s ∈ le, Hl θ (Fm.ofTree p) s.out) : Ev θ (app p e) x
      (le.flatMap fun s => (NS1.evl θ (Fm.ofTree p) s.out).map fun t => ((Run.det 1 p).seq s).seq t |>.tick t.out) := by
  have := Ev.run' (Dt.quote (θ := θ) p x) he (fun r hr s hs => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact h s hs)
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
  exact this
theorem sumF_app {p : Tree} {le : List (Run A)} {f : Tree → R} :
    sumF κ (le.flatMap fun s => (NS1.evl θ (Fm.ofTree p) s.out).map fun t =>
      ((Run.det 1 p).seq s).seq t |>.tick t.out) f = sumF κ le fun o => sumF κ (NS1.evl θ (Fm.ofTree p) o) f := by
  simp only [sumF]
  rw [sum_flatMap_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  show wt κ (((Run.det 1 p).seq s).seq t) * f t.out = wt κ s * (wt κ t * f t.out)
  rw [wt_seq, wt_seq, wt_det, one_mul, mul_assoc]
theorem mem_app {p : Tree} {le : List (Run A)} {u : Run A}
    (h : u ∈ le.flatMap fun s => (NS1.evl θ (Fm.ofTree p) s.out).map fun t =>
      ((Run.det 1 p).seq s).seq t |>.tick t.out) :
    ∃ s ∈ le, ∃ t ∈ NS1.evl θ (Fm.ofTree p) s.out, u.cost = s.cost + t.cost + 2 ∧ u.bill = s.bill ++ t.bill ∧
      u.out = t.out ∧ u.th = s.th * t.th := by
  rw [List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨s, hs, t, ht, ?_, ?_, rfl, ?_⟩
  · simp only [Run.seq, Run.tick, Run.det]
    omega
  · simp [Run.seq, Run.tick, Run.det]
  · simp [Run.seq, Run.tick, Run.det]
end App
section Loop
def LP (D : Tree) : Fm := .ite (.tl .id)
  (.cons (.run (.quote D) (.hd (.tl .id))) (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id))))) (.quote .nil)
theorem LP_ev {D : Tree} {T : ℕ} {P : List Bool → Prop} (ys : Tree) (h : ∀ y ∈ ys.toList, Hl θ (Fm.ofTree D) y ∧
    ∀ r ∈ evl θ (Fm.ofTree D) y, r.cost ≤ T ∧ ∀ p ∈ r.bill, P p) :
    ∃ l, Ev θ (LP D) (.cons (LP D).code ys) l ∧
      (∀ r ∈ l, r.cost ≤ (T + 30) * ys.toList.length + 10 ∧ ∀ p ∈ r.bill, P p) ∧
      val κ l = (ys.toList.map fun y => val κ (evl θ (Fm.ofTree D) y)).prod := by
  induction ys with
  | nil =>
    refine ⟨_, Dt.ite_false (.tl (.id _)) (.quote _ _), ?_, ?_⟩
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      simp [Run.det]
    · simp [val, wt_det, toList]
  | cons a ys _ ih =>
    obtain ⟨lr, er, hr, vr⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨ha, ha'⟩ := h a List.mem_cons_self
    have e1 := Ev.run_det (Dt.quote (θ := θ) D (.cons (LP D).code (.cons a ys))) (.hd (.tl (.id _))) ha.ev
    have er' : Ev θ (Fm.ofTree (LP D).code) (.cons (LP D).code ys) lr := by rwa [Fm.ofTree_code]
    have e2 := Ev.run_det (Dt.hd (Dt.id (θ := θ) (.cons (LP D).code (.cons a ys)))) (.cons (.hd (.id _))
      (.tl (.tl (.id _)))) er'
    refine ⟨_, Ev.ite_true (.tl (.id _)) (by simp) (Ev.cons e1 e2), ?_, ?_⟩
    · intro r hr0
      simp only [List.mem_map, List.mem_flatMap] at hr0
      obtain ⟨_, ⟨_, ⟨r1, hr1, rfl⟩, ⟨_, ⟨r2, hr2, rfl⟩, rfl⟩⟩, rfl⟩ := hr0
      obtain ⟨c1, p1⟩ := ha' r1 hr1
      obtain ⟨c2, p2⟩ := hr r2 hr2
      refine ⟨?_, ?_⟩
      · simp only [Run.delay, Run.seq, Run.tick, toList, List.length_cons]
        nlinarith
      · intro p hp
        simp only [Run.delay, Run.seq, Run.tick, List.mem_append] at hp
        rcases hp with hp | hp
        · exact p1 p hp
        · exact p2 p hp
    · rw [val_eq_sumF, sumF_delay, toList, List.map_cons, List.prod_cons, ← vr]
      simp only [sumF, mul_one]
      rw [sum_flatMap_map, List.map_map]
      simp only [List.map_map, Function.comp_def, wt_tick, wt_seq, wt_delay]
      simp only [List.sum_map_mul_left]
      rw [List.sum_map_mul_right]
      rfl
end Loop
section Inst
def zq (p z : Tree) (t : Bt) : Tree := .cons WF.code (.cons p (.cons z t.enc))
def ZE (fp g : Fm) : Fm := .cons (.quote WF.code) (.cons fp (.cons .id g))
theorem ZE_ev {fp g : Fm} {p z : Tree} {k cg : ℕ} {P : List Bool → Prop} {lg : List (Run A)} {Q : List (Bt × R)}
    (hp : Dt θ fp z p k) (hg : Ev θ g z lg) (rg : List.Forall₂ (RelG κ P cg) lg Q) :
    ∃ l, Ev θ (ZE fp g) z l ∧ List.Forall₂ (fun r q => wt κ r = q.2 ∧ r.out = zq p z q.1 ∧ (∀ n ∈ r.bill, P n) ∧
      r.cost ≤ cg + k + 5) l Q := by
  refine ⟨_, Ev.cons (Dt.quote _ _) (Ev.cons hp (Ev.cons (Dt.id _) hg)), ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff]
  refine rg.imp fun r q hr => ⟨?_, ?_, ?_, ?_⟩
  · rw [wt_tick, wt_seq, wt_tick, wt_seq, wt_tick, wt_seq, wt_det, wt_det, wt_det]
    simp [wt, hr.th, hr.bill]
  · simp [Run.tick, Run.det, hr.out, zq]
  · simpa [Run.seq, Run.tick, Run.det] using hr.names
  · have := hr.cost
    simp only [Run.seq, Run.tick, Run.det]
    omega
def stepF (D G p : Tree) (g : Fm) : Fm :=
  app (LP D).code (.cons (.quote (LP D).code) (app G (ZE (.quote p) g)))
theorem stepF_ev {D G p z : Tree} {g : Fm} {cg tG tD Ln : ℕ} {P : List Bool → Prop} {lg : List (Run A)}
    {Q : List (Bt × R)} (hg : Ev θ g z lg) (rg : List.Forall₂ (RelG κ P cg) lg Q)
    (hG : ∀ q ∈ Q, Hl θ (Fm.ofTree G) (zq p z q.1) ∧ ∀ r ∈ evl θ (Fm.ofTree G) (zq p z q.1), r.bill = [] ∧
      r.cost ≤ tG ∧ r.out.toList.length ≤ Ln ∧ ∀ y ∈ r.out.toList, Hl θ (Fm.ofTree D) y ∧
        ∀ r ∈ evl θ (Fm.ofTree D) y, r.cost ≤ tD ∧ ∀ n ∈ r.bill, P n) :
    ∃ l, Ev θ (stepF D G p g) z l ∧
      (∀ r ∈ l, r.cost ≤ cg + tG + (tD + 30) * Ln + 30 ∧ ∀ n ∈ r.bill, P n) ∧
      val κ l = (Q.map fun q => q.2 * sumF κ (evl θ (Fm.ofTree G) (zq p z q.1)) fun o =>
        (o.toList.map fun y => val κ (evl θ (Fm.ofTree D) y)).prod).sum := by
  obtain ⟨lZ, eZ, rZ⟩ := ZE_ev (Dt.quote p z) hg rg
  have hZ : ∀ s ∈ lZ, ∃ q ∈ Q, wt κ s = q.2 ∧ s.out = zq p z q.1 ∧ (∀ n ∈ s.bill, P n) ∧ s.cost ≤ cg + 1 + 5 :=
    fun s hs => forall₂_exists rZ hs
  have eG := Ev.app (p := G) eZ fun s hs => by
    obtain ⟨q, hq, -, h, -⟩ := hZ s hs
    rw [h]
    exact (hG q hq).1
  set lG := lZ.flatMap fun s => (evl θ (Fm.ofTree G) s.out).map fun t => ((Run.det 1 G).seq s).seq t |>.tick t.out
    with hlG
  have hmem : ∀ u ∈ lG, u.out.toList.length ≤ Ln ∧ (∀ y ∈ u.out.toList, Hl θ (Fm.ofTree D) y ∧
      ∀ r ∈ evl θ (Fm.ofTree D) y, r.cost ≤ tD ∧ ∀ n ∈ r.bill, P n) ∧ u.cost ≤ cg + tG + 8 ∧ ∀ n ∈ u.bill, P n := by
    intro u hu
    obtain ⟨s, hs, t, ht, h1, h2, h3, -⟩ := mem_app hu
    obtain ⟨q, hq, -, h4, h5, h6⟩ := hZ s hs
    rw [h4] at ht
    obtain ⟨g1, g2, g3, g4⟩ := (hG q hq).2 t ht
    refine ⟨by rw [h3]; exact g3, by rw [h3]; exact g4, by omega, ?_⟩
    rw [h2, g1, List.append_nil]
    exact h5
  have eC := Ev.cons (Dt.quote (θ := θ) (LP D).code z) eG
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil] at eC
  have hLP : ∀ u ∈ lG, ∃ l, Ev θ (LP D) (.cons (LP D).code u.out) l ∧
      (∀ r ∈ l, r.cost ≤ (tD + 30) * u.out.toList.length + 10 ∧ ∀ p ∈ r.bill, P p) ∧
      val κ l = (u.out.toList.map fun y => val κ (evl θ (Fm.ofTree D) y)).prod := fun u hu =>
    LP_ev u.out (hmem u hu).2.1
  have eL := Ev.app (p := (LP D).code) eC fun s hs => by
    rw [List.mem_map] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rw [Fm.ofTree_code]
    obtain ⟨l, hl, -⟩ := hLP u hu
    exact hl.hl
  refine ⟨_, eL, ?_, ?_⟩
  · intro r hr
    obtain ⟨s, hs, t, ht, h1, h2, -, -⟩ := mem_app hr
    rw [List.mem_map] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    rw [Fm.ofTree_code] at ht
    obtain ⟨l, hl, hl2, -⟩ := hLP u hu
    have ht' : t ∈ l := by
      have := hl.evl
      rw [← this]
      exact ht
    obtain ⟨m1, m2, m3, m4⟩ := hmem u hu
    obtain ⟨c1, p1⟩ := hl2 t ht'
    have := Nat.mul_le_mul_left (tD + 30) m1
    refine ⟨?_, ?_⟩
    · simp only [Run.seq, Run.tick, Run.det] at h1
      omega
    · intro n hn
      rw [h2] at hn
      simp only [Run.seq, Run.tick, Run.det, List.nil_append, List.mem_append] at hn
      rcases hn with hn | hn
      · exact m4 n hn
      · exact p1 n hn
  · rw [val_eq_sumF, sumF_app]
    have s1 : sumF κ (lG.map fun s => ((Run.det 1 (LP D).code).seq s).tick (.cons (Run.det 1 (LP D).code : Run A).out s.out))
        (fun o => sumF κ (evl θ (Fm.ofTree (LP D).code) o) fun _ => 1) =
        sumF κ lG fun o => (o.toList.map fun y => val κ (evl θ (Fm.ofTree D) y)).prod := by
      simp only [sumF, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      obtain ⟨l, hl, -, hl3⟩ := hLP u hu
      rw [← hl3, wt_tick, wt_seq, wt_det, one_mul, Fm.ofTree_code]
      congr 1
      have e : (((Run.det 1 (LP D).code).seq u).tick (.cons (Run.det 1 (LP D).code : Run A).out u.out)).out =
          .cons (LP D).code u.out := rfl
      rw [e, hl.evl, val_eq_sumF, sumF]
    rw [s1, hlG, sumF_app]
    exact sum_rel (c := fun q : Bt × R => q.2) (o := fun q : Bt × R => zq p z q.1)
      (rZ.imp fun r q hr => ⟨hr.1, hr.2.1⟩)
end Inst
end NS1
end

-- NS1.Accel
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {R : Type} [CommRing R] [Algebra A R]
def lg (n : ℕ) : ℕ := Nat.log 2 n + 1
def Plain (θ : List Bool → A) (T : ℕ) (z : Tree) : Prop :=
  Hl θ (Fm.ofTree z.hd) z.tl ∧ ∀ r ∈ evl θ (Fm.ofTree z.hd) z.tl, r.bill = [] ∧ r.cost ≤ T
noncomputable def pv (θ : List Bool → A) (z : Tree) : A := pval (evl θ (Fm.ofTree z.hd) z.tl)
structure CutProg (θ : List Bool → A) (H v τ s : ℕ) (G : Tree) : Prop where
  size : G.size ≤ v ^ H
  list : ∀ z, z.size ≤ s → Hl θ (Fm.ofTree G) z ∧ ∀ r ∈ evl θ (Fm.ofTree G) z, r.bill = [] ∧ r.cost * v ^ 24 ≤ τ ∧
    r.out.toList.length * v ^ H ≤ τ * v ^ 2 ∧ ∀ y ∈ r.out.toList, y.size ≤ v ^ (H - 32)
  val : ∀ z, z.size ≤ s → Plain θ τ z →
    (∀ r ∈ evl θ (Fm.ofTree G) z, ∀ y ∈ r.out.toList, Plain θ (v ^ H) y) ∧
    pv θ z = ((evl θ (Fm.ofTree G) z).map fun r => r.th * (r.out.toList.map (pv θ)).prod).sum
def CutHyp (θ : List Bool → A) (H C₀ v₀ : ℕ) : Prop :=
  ∀ v, v₀ ≤ v → ∀ α τ s, lg v ^ (C₀ * α) ≤ v → v ^ H ≤ τ → τ ≤ v ^ (H * α) → s * v ^ 48 ≤ τ →
    ∃ G, CutProg θ H v τ s G
structure IsAccT (θ : List Bool → A) (H v t : ℕ) (K : KT R) (B : ℕ) (D : Tree) : Prop where
  run : ∀ z, z.size ≤ v ^ (H - 32) → Hl θ (Fm.ofTree D) z ∧ ∀ r ∈ evl θ (Fm.ofTree D) z, r.cost ≤ t ∧
    ∀ p ∈ r.bill, K.InB B p
  val : ∀ z, z.size ≤ v ^ (H - 32) → Plain θ (v ^ H) z →
    val K.lk (evl θ (Fm.ofTree D) z) = algebraMap A R (pv θ z)
structure IsPre (θ : List Bool → A) (H v t : ℕ) (K : KT R) (B : ℕ) (D : Tree) : Prop where
  run : ∀ z, z.size ≤ v ^ (H - 32) → Plain θ (v ^ H) z → Hl θ (Fm.ofTree D) z ∧
    ∀ r ∈ evl θ (Fm.ofTree D) z, r.cost ≤ t ∧ ∀ p ∈ r.bill, K.InB B p
  val : ∀ z, z.size ≤ v ^ (H - 32) → Plain θ (v ^ H) z →
    val K.lk (evl θ (Fm.ofTree D) z) = algebraMap A R (pv θ z)
variable {θ : List Bool → A}
theorem IsAccT.pre {H v t : ℕ} {K : KT R} {B : ℕ} {D : Tree} (h : IsAccT θ H v t K B D) : IsPre θ H v t K B D :=
  ⟨fun z hz _ => h.run z hz, h.val⟩
theorem IsPre.mono {H v t t' : ℕ} {K : KT R} {B B' : ℕ} {D : Tree} (h : IsPre θ H v t K B D) (ht : t ≤ t')
    (hB : B ≤ B') : IsPre θ H v t' K B' D :=
  ⟨fun z hz hp => ⟨(h.run z hz hp).1, fun r hr => ⟨((h.run z hz hp).2 r hr).1.trans ht, fun p hp' =>
    (((h.run z hz hp).2 r hr).2 p hp').mono hB⟩⟩, h.val⟩
theorem IsAccT.mono {H v t t' : ℕ} {K : KT R} {B B' : ℕ} {D : Tree} (h : IsAccT θ H v t K B D) (ht : t ≤ t')
    (hB : B ≤ B') : IsAccT θ H v t' K B' D :=
  ⟨fun z hz => ⟨(h.run z hz).1, fun r hr => ⟨((h.run z hz).2 r hr).1.trans ht, fun p hp' =>
    (((h.run z hz).2 r hr).2 p hp').mono hB⟩⟩, h.val⟩
theorem bill_le {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) : ∀ r ∈ l, r.bill.length ≤ r.cost := by
  induction h with
  | quote c x => simp [Run.det]
  | id x => simp [Run.det]
  | hd _ ih =>
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Run.tick]
    exact fun r hr => Nat.le_succ_of_le (ih r hr)
  | tl _ ih =>
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Run.tick]
    exact fun r hr => Nat.le_succ_of_le (ih r hr)
  | cons _ _ iha ihb =>
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r1, h1, r2, h2, rfl⟩ := hr
    have := iha r1 h1
    have := ihb r2 h2
    simp only [Run.tick, Run.seq, List.length_append]
    omega
  | ite _ _ _ iha ihb ihc =>
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r1, h1, r2, h2, rfl⟩ := hr
    have := iha r1 h1
    have : r2.bill.length ≤ r2.cost := by
      by_cases h : r1.out = .nil
      · exact ihc r1 h1 h r2 h2
      · exact ihb r1 h1 h r2 h2
    simp only [Run.tick, Run.seq, List.length_append]
    omega
  | run _ _ _ iha ihb ih =>
    intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r1, h1, r2, h2, r3, h3, rfl⟩ := hr
    have := iha r1 h1
    have := ihb r2 h2
    have := ih r1 h1 r2 h2 r3 h3
    simp only [Run.tick, Run.seq, List.length_append]
    omega
  | guess x => simp [Run.det]
  | fail x => simp
  | theta _ ih =>
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun r hr => Nat.le_succ_of_le (ih r hr)
  | mul _ ih =>
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.length_append,
      List.length_singleton]
    exact fun r hr => Nat.succ_le_succ (ih r hr)
def UF : Fm := .run (.hd .id) (.tl .id)
theorem UF_ev {z : Tree} {l : List (Run A)} (h : Ev θ (Fm.ofTree z.hd) z.tl l) :
    Ev θ UF z (l.map (Run.delay 5)) := Ev.run_det (Dt.hd (Dt.id z)) (Dt.tl (Dt.id z)) h
theorem val_plain {κ : List Bool → R} {l : List (Run A)} (h : ∀ r ∈ l, r.bill = []) :
    val κ l = algebraMap A R (pval l) := by
  rw [val, pval, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  simp [wt, h r hr]
theorem UF_pre (θ : List Bool → A) (H v : ℕ) (K : KT R) (B : ℕ) : IsPre θ H v (v ^ H + 5) K B UF.code := by
  constructor
  · intro z _ hp
    have e := UF_ev hp.1.ev
    rw [Fm.ofTree_code]
    refine ⟨e.hl, fun r hr => ?_⟩
    rw [e.evl, List.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := hp.2 s hs
    refine ⟨?_, ?_⟩
    · simp only [Run.delay]
      omega
    · simp [Run.delay, h1]
  · intro z _ hp
    have e := UF_ev hp.1.ev
    rw [Fm.ofTree_code, e.evl, val_plain]
    · congr 1
      simp [pval, pv, Function.comp_def, Run.delay]
    · intro r hr
      rw [List.mem_map] at hr
      obtain ⟨s, hs, rfl⟩ := hr
      exact (hp.2 s hs).1
theorem zq_plain {p z : Tree} {l : List (Run A)} (h : Ev θ (Fm.ofTree p) z l) {T H τ : ℕ} (hT : ∀ r ∈ l, r.cost ≤ T)
    {t : Bt} (ht : t.ht ≤ H) (hτ : MM H * T + 40 * t.nds + 40 ≤ τ) : Plain θ τ (zq p z t) ∧
      pv θ (zq p z t) = (l.map fun r => if ok t r.bill = true then r.th else 0).sum ∧
      (evl θ (Fm.ofTree (zq p z t).hd) (zq p z t).tl).map Run.th = (l.filter fun r => ok t r.bill).map Run.th := by
  obtain ⟨l', e, h1, h2⟩ := WF_ev h hT ht
  have e' : Ev θ (Fm.ofTree (zq p z t).hd) (zq p z t).tl l' := by
    show Ev θ (Fm.ofTree WF.code) _ l'
    rw [Fm.ofTree_code]
    exact e
  refine ⟨⟨e'.hl, fun r hr => ?_⟩, ?_, by rw [e'.evl, h2]⟩
  · rw [e'.evl] at hr
    exact ⟨(h1 r hr).1, (h1 r hr).2.trans hτ⟩
  · rw [pv, e'.evl, pval, h2, sum_filter_th]
end NS1
end

-- Paper.Postpone
section
namespace Paper
open NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
def postponed (p z : Tree) (e : Bt) : Tree := zq p z e
theorem lem_postpone (p z : Tree) {T J : ℕ} (hJ : T < 2 ^ J) (hh : Hl θ (Fm.ofTree p) z)
    (hc : ∀ r ∈ evl θ (Fm.ofTree p) z, r.cost ≤ T) (L : KT R) (κ : List Bool → R)
    (hκ : ∀ r ∈ evl θ (Fm.ofTree p) z, ∀ n ∈ r.bill, κ n = L.lookup n) :
    val κ (evl θ (Fm.ofTree p) z) = ((L.budg J).map fun e => e.2 * algebraMap A R (pv θ (postponed p z e.1))).sum ∧
      ∀ e ∈ L.budg J,
        Plain θ ((1000 + 100 * (L.ht + J + 1)) * T + 40 * (L.nds * (J + 1)) + 40) (postponed p z e.1) ∧
        (postponed p z e.1).size ≤ WF.code.size + p.size + z.size + 4 * (L.nds * (J + 1)) + 3 ∧
        pv θ (postponed p z e.1) = ((evl θ (Fm.ofTree p) z).map fun r => if ok e.1 r.bill = true then r.th else 0).sum ∧
        (evl θ (Fm.ofTree (postponed p z e.1).hd) (postponed p z e.1).tl).map Run.th =
          ((evl θ (Fm.ofTree p) z).filter fun r => ok e.1 r.bill).map Run.th := by
  have hp : ∀ e ∈ L.budg J, Plain θ ((1000 + 100 * (L.ht + J + 1)) * T + 40 * (L.nds * (J + 1)) + 40) (zq p z e.1) ∧
      pv θ (zq p z e.1) = ((evl θ (Fm.ofTree p) z).map fun r => if ok e.1 r.bill = true then r.th else 0).sum ∧
      (evl θ (Fm.ofTree (zq p z e.1).hd) (zq p z e.1).tl).map Run.th =
        ((evl θ (Fm.ofTree p) z).filter fun r => ok e.1 r.bill).map Run.th :=
    fun e he => zq_plain hh.ev hc (KT.ht_budg he) (by
      have := Nat.mul_le_mul_left 40 (KT.nds_budg he)
      unfold MM
      omega)
  refine ⟨?_, fun e he => ⟨(hp e he).1, ?_, (hp e he).2⟩⟩
  · rw [val_eq_sum_budg (J := J) (K := L) (fun r hr => lt_of_le_of_lt ((bill_le hh.ev r hr).trans (hc r hr)) hJ) hκ]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    rw [← (hp e he).2.1]
    rfl
  · have h1 := Bt.size_enc e.1
    have h2 := KT.nds_budg he
    simp only [postponed, zq, Tree.size]
    omega
end Paper
end

-- NS1.Scale
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
def CutAt (θ : List Bool → A) (H v α : ℕ) : Prop :=
  ∀ τ s, v ^ H ≤ τ → τ ≤ v ^ (H * α) → s * v ^ 48 ≤ τ → ∃ G, CutProg θ H v τ s G
theorem CutHyp.at {H C₀ v₀ v α : ℕ} (h : CutHyp θ H C₀ v₀) (hv : v₀ ≤ v) (hl : lg v ^ (C₀ * α) ≤ v) : CutAt θ H v α :=
  fun τ s => h v hv α τ s hl
theorem Plain.of_le {T T' : ℕ} {z : Tree} (h : Plain θ T z) (hT : T ≤ T') : Plain θ T' z :=
  ⟨h.1, fun r hr => ⟨(h.2 r hr).1, (h.2 r hr).2.trans hT⟩⟩
def cst : ℕ := WF.code.size + UF.code.size + 2000
theorem cst_def : cst = WF.code.size + UF.code.size + 2000 := rfl
theorem size_LP (D : Tree) : (LP D).code.size ≤ D.size + 300 := by
  simp only [LP, Fm.code, Tree.size, size_num]
  omega
theorem size_stepF (D G p : Tree) (g : Fm) :
    (stepF D G p g).code.size ≤ 2 * D.size + G.size + p.size + g.code.size + WF.code.size + 1500 := by
  have := size_LP D
  simp only [stepF, app, ZE, Fm.code, Tree.size, size_num]
  omega
theorem pow_le_pow {u a b : ℕ} (hu : 1 ≤ u) (h : a ≤ b) : u ^ a ≤ u ^ b := Nat.pow_le_pow_right hu h
theorem round {H u v : ℕ} {K : KT R} {B' : ℕ} {D : Tree} (hD : IsAccT θ H u (u ^ (H - 16)) K B' D)
    {p : Tree} {B τ : ℕ} (hp : IsPre θ H v τ K B p) {J : ℕ} (hJ : τ < 2 ^ J) {τ' s t tG Ln : ℕ} {G : Tree}
    (hG : CutProg θ H u τ' s G)
    (hτ' : MM (K.ht + B + J + 1) * τ + 40 * ((K.expand B).nds * (J + 1)) + 40 ≤ τ')
    (hs : WF.code.size + p.size + v ^ (H - 32) + 4 * ((K.expand B).nds * (J + 1)) + 3 ≤ s)
    (htG : ∀ k, k * u ^ 24 ≤ τ' → k ≤ tG) (hLn : ∀ k, k * u ^ H ≤ τ' * u ^ 2 → k ≤ Ln)
    (ht : (8 * J + 10) * (K.expand B).nds + tG + (u ^ (H - 16) + 30) * Ln + 30 ≤ t) :
    IsAccT θ H v t K (max (B + J) B') (stepF D G p (gt id J B K [])).code := by
  have hg : ∀ z : Tree, ∃ l, Ev θ (gt id J B K []) z l ∧ List.Forall₂
      (RelG K.lk (K.InB (max (B + J) B')) ((8 * J + 10) * (K.expand B).nds)) l ((K.expand B).budg J) := by
    intro z
    refine gt_ev z K [] fun q hq i hi => ⟨?_, ?_⟩
    · rfl
    · exact hq.inB (lt_of_lt_of_le hi (le_max_left _ _))
  have hqs : ∀ q ∈ (K.expand B).budg J, q.1.ht ≤ K.ht + B + J + 1 ∧ q.1.nds ≤ (K.expand B).nds * (J + 1) := by
    intro q hq
    have h1 := KT.ht_budg hq
    have h2 := KT.ht_expand B K
    exact ⟨by omega, KT.nds_budg hq⟩
  have hsz : ∀ z : Tree, z.size ≤ v ^ (H - 32) → ∀ q ∈ (K.expand B).budg J, (zq p z q.1).size ≤ s := by
    intro z hz q hq
    have h1 := Bt.size_enc q.1
    have h2 := (hqs q hq).2
    simp only [zq, Tree.size]
    omega
  have key : ∀ z : Tree, z.size ≤ v ^ (H - 32) → ∀ q ∈ (K.expand B).budg J,
      Hl θ (Fm.ofTree G) (zq p z q.1) ∧ ∀ r ∈ evl θ (Fm.ofTree G) (zq p z q.1), r.bill = [] ∧
      r.cost ≤ tG ∧ r.out.toList.length ≤ Ln ∧ ∀ y ∈ r.out.toList, Hl θ (Fm.ofTree D) y ∧
        ∀ r ∈ evl θ (Fm.ofTree D) y, r.cost ≤ u ^ (H - 16) ∧ ∀ n ∈ r.bill, K.InB (max (B + J) B') n := by
    intro z hz q hq
    obtain ⟨h1, h2⟩ := hG.list _ (hsz z hz q hq)
    refine ⟨h1, fun r hr => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := h2 r hr
    refine ⟨a1, htG _ a2, hLn _ a3, fun y hy => ?_⟩
    obtain ⟨b1, b2⟩ := hD.run y (a4 y hy)
    exact ⟨b1, fun r hr => ⟨(b2 r hr).1, fun n hn => ((b2 r hr).2 n hn).mono (le_max_right _ _)⟩⟩
  constructor
  · intro z hz
    obtain ⟨lg, eg, rg⟩ := hg z
    obtain ⟨l, e, h1, -⟩ := stepF_ev (p := p) eg rg (key z hz)
    rw [Fm.ofTree_code]
    refine ⟨e.hl, fun r hr => ?_⟩
    rw [e.evl] at hr
    obtain ⟨c1, c2⟩ := h1 r hr
    exact ⟨c1.trans ht, c2⟩
  · intro z hz hpl
    obtain ⟨lg, eg, rg⟩ := hg z
    obtain ⟨l, e, -, h2⟩ := stepF_ev (p := p) eg rg (key z hz)
    rw [Fm.ofTree_code, e.evl, h2, ← hp.val z hz hpl]
    obtain ⟨hp1, hp2⟩ := hp.run z hz hpl
    obtain ⟨hsum, hze⟩ := Paper.lem_postpone p z hJ hp1 (fun r hr => (hp2 r hr).1) (K.expand B) K.lk
      fun r hr n hn => KT.lookup_expand ((hp2 r hr).2 n hn)
    rw [hsum]
    refine congrArg List.sum (List.map_congr_left fun q hq => congrArg (q.2 * ·) ?_)
    obtain ⟨pl, -, -⟩ := hze q hq
    have hht := KT.ht_expand B K
    have pl' : Plain θ τ' (zq p z q.1) := Plain.of_le pl ((Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (show 1000 + 100 * ((K.expand B).ht + J + 1) ≤ MM (K.ht + B + J + 1) by
        unfold MM; omega)) _) _).trans hτ')
    obtain ⟨v1, v2⟩ := hG.val _ (hsz z hz q hq) pl'
    show sumF K.lk _ _ = algebraMap A R (pv θ (zq p z q.1))
    rw [v2, map_list_sum, List.map_map, sumF]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨a1, a2, a3, a4⟩ := (hG.list _ (hsz z hz q hq)).2 r hr
    simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
    congr 1
    · simp [wt, a1]
    · congr 1
      refine List.map_congr_left fun y hy => ?_
      exact hD.val y (a4 y hy) (v1 r hr y hy)
end NS1
end

-- NS1.Main
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
section Map
variable {R' : Type} [CommRing R'] [Algebra A R']
namespace KT
def map (f : R → R') : KT R → KT R'
  | none => none
  | leaf c => leaf (f c)
  | node l r => node (l.map f) (r.map f)
theorem nds_map (f : R → R') (K : KT R) : (K.map f).nds = K.nds := by
  induction K with
  | none => rfl
  | leaf c => rfl
  | node l r ihl ihr => simp [map, nds, ihl, ihr]
theorem ht_map (f : R → R') (K : KT R) : (K.map f).ht = K.ht := by
  induction K with
  | none => rfl
  | leaf c => rfl
  | node l r ihl ihr => simp [map, ht, ihl, ihr]
theorem combVal_map (f : R →+* R') (c : R) (p : List Bool) : combVal (f c) p = f (combVal c p) := by
  induction p generalizing c with
  | nil => simp [combVal]
  | cons b p ih =>
    cases b with
    | true => rw [combVal, combVal, ← map_pow, ih]
    | false =>
      cases p with
      | nil => rfl
      | cons a p => simp [combVal]
theorem lk_map (f : R →+* R') (K : KT R) (p : List Bool) : (K.map f).lk p = f (K.lk p) := by
  induction K generalizing p with
  | none => simp [map, lk]
  | leaf c => exact combVal_map f c p
  | node l r ihl ihr =>
    cases p with
    | nil => simp [map, lk]
    | cons a p =>
      cases a with
      | true => exact ihr p
      | false => exact ihl p
theorem inB_map (f : R → R') (B : ℕ) (K : KT R) (p : List Bool) : (K.map f).InB B p ↔ K.InB B p := by
  induction K generalizing p with
  | none => exact Iff.rfl
  | leaf c => exact Iff.rfl
  | node l r ihl ihr =>
    cases p with
    | nil => exact Iff.rfl
    | cons a p =>
      cases a with
      | true => exact ihr p
      | false => exact ihl p
def consts : KT R → Set R
  | none => ∅
  | leaf c => {c}
  | node l r => l.consts ∪ r.consts
theorem consts_finite (K : KT R) : K.consts.Finite := by
  induction K with
  | none => exact Set.finite_empty
  | leaf c => exact Set.finite_singleton c
  | node l r ihl ihr => exact ihl.union ihr
theorem exists_lift (S : Subalgebra A R) (K : KT R) (h : K.consts ⊆ S) : ∃ K' : KT S, K'.map S.val = K := by
  induction K with
  | none => exact ⟨none, rfl⟩
  | leaf c => exact ⟨leaf ⟨c, h rfl⟩, rfl⟩
  | node l r ihl ihr =>
    obtain ⟨l', rfl⟩ := ihl fun c hc => h (Or.inl hc)
    obtain ⟨r', rfl⟩ := ihr fun c hc => h (Or.inr hc)
    exact ⟨node l' r', rfl⟩
end KT
theorem val_map (f : R →ₐ[A] R') (K : KT R) (l : List (Run A)) : val (K.map f).lk l = f (val K.lk l) := by
  rw [val, val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [wt, Function.comp_apply, map_mul, AlgHom.commutes, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  exact KT.lk_map (f : R →+* R') K p
theorem IsAccT.map {H v t : ℕ} {K : KT R} {B : ℕ} {D : Tree} (h : IsAccT θ H v t K B D) (f : R →ₐ[A] R') :
    IsAccT θ H v t (K.map f) B D := by
  refine ⟨fun z hz => ⟨(h.run z hz).1, fun r hr => ⟨((h.run z hz).2 r hr).1, fun p hp =>
    (KT.inB_map f B K p).2 (((h.run z hz).2 r hr).2 p hp)⟩⟩, fun z hz hp => ?_⟩
  rw [val_map, h.val z hz hp, AlgHom.commutes]
theorem IsAccT.of_map {H v t : ℕ} {K : KT R} {B : ℕ} {D : Tree} {f : R →ₐ[A] R'} (hf : Function.Injective f)
    (h : IsAccT θ H v t (K.map f) B D) : IsAccT θ H v t K B D := by
  refine ⟨fun z hz => ⟨(h.run z hz).1, fun r hr => ⟨((h.run z hz).2 r hr).1, fun p hp =>
    (KT.inB_map f B K p).1 (((h.run z hz).2 r hr).2 p hp)⟩⟩, fun z hz hp => hf ?_⟩
  rw [← val_map, h.val z hz hp, AlgHom.commutes]
end Map
section Logs
theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) n
theorem lg_mono {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b := Nat.succ_le_succ (Nat.log_mono_right h)
theorem lg_pow_le {n k : ℕ} (hk : 1 ≤ k) : lg (n ^ k) ≤ k * lg n := by
  have h1 : n ^ k < 2 ^ (k * lg n) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (lt_two_pow_lg n) (by omega)
  unfold lg at h1 ⊢
  refine Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow' ?_ h1)
  have : 1 * 1 ≤ k * (Nat.log 2 n + 1) := Nat.mul_le_mul hk (by omega)
  omega
theorem le_lg_pow {n k : ℕ} (hn : n ≠ 0) : k * (lg n - 1) + 1 ≤ lg (n ^ k) := by
  unfold lg
  rw [Nat.add_sub_cancel]
  refine Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) ?_)
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) k
theorem le_lg_of_two_pow_le {n k : ℕ} (h : 2 ^ k ≤ n) : k + 1 ≤ lg n :=
  Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) h)
theorem two_pow_lg_le {n : ℕ} (hn : n ≠ 0) : 2 ^ (lg n - 1) ≤ n := by
  unfold lg
  rw [Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 hn
theorem poly_lg (c k : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → c * lg n ^ k ≤ n := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)
  have h2 : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ k / 2 ^ L < 1 / (2 * (c + 1)) :=
    h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨2 ^ L₀ + 1, fun n hn => ?_⟩
  have hp : 1 ≤ 2 ^ L₀ := Nat.one_le_two_pow
  have hn0 : n ≠ 0 := by omega
  have hL : L₀ ≤ lg n := (Nat.le_succ _).trans (le_lg_of_two_pow_le (by omega))
  have h3 := hL₀ (lg n) hL
  have h4 := two_pow_lg_le hn0
  have hlg : 1 ≤ lg n := by unfold lg; omega
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h3
  have h5 : (c : ℝ) * (lg n : ℝ) ^ k ≤ 2 ^ (lg n - 1) := by
    have e : (2 : ℝ) ^ lg n = 2 * 2 ^ (lg n - 1) := by
      have : lg n = lg n - 1 + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [e] at h3
    have : (0 : ℝ) ≤ (lg n : ℝ) ^ k := by positivity
    nlinarith
  have h6 : c * lg n ^ k ≤ 2 ^ (lg n - 1) := by exact_mod_cast h5
  exact h6.trans h4
end Logs
theorem lg_ge_two {u : ℕ} (hu : 4 ≤ u) : 2 ≤ lg u := le_trans (by norm_num) (le_lg_of_two_pow_le (k := 2) (by omega))
def HasAcc (θ : List Bool → A) (R : Type) [CommRing R] [Algebra A R] (H v s : ℕ) : Prop :=
  ∃ (K : KT R) (B : ℕ) (D : Tree), IsAccT θ H v (v ^ (H - 16)) K B D ∧ K.nds ≤ s ∧ D.size ≤ s ∧
    K.ht ≤ lg (max (v ^ H) s) ^ 2 ∧ B ≤ lg (max (v ^ H) s) ^ 3
end NS1
end

-- Paper.Next
section
namespace Paper
open NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
set_option maxHeartbeats 1000000 in
theorem prop_next_round {h : ℕ} (hh : 17 ≤ h) {u α : ℕ} (hα : 5 ≤ α) (hC : CutAt θ (16 * h) u (2 * α)) (hcst : cst ≤ u) {K : KT R} {B' : ℕ} {D : Tree}
    (hD : IsAccT θ (16 * h) u (u ^ (16 * h - 16)) K B' D) (hK : K.nds ≤ u ^ (h * α)) (hDs : D.size ≤ u ^ (h * α))
    {p : Tree} {B J X e : ℕ} (hp : IsPre θ (16 * h) (u ^ α) (u ^ (e + 8)) K B p) (hps : p.size ≤ u ^ (4 * h * α))
    (hJ : u ^ (e + 8) < 2 ^ J) (hX : K.ht + B + J + 1 ≤ X) (hX10 : 10 ≤ X) (hXu : 1000 * X ^ 3 ≤ u)
    (he1 : α * (16 * h - 32) + 40 ≤ e) (he2 : e + 9 ≤ 16 * h * (2 * α)) :
    ∃ p', IsAccT θ (16 * h) (u ^ α) (u ^ e) K (max (B + J) B') p' ∧
      p'.size ≤ p.size + (u ^ (h * α + 2) + u ^ (16 * h + 1)) := by
  have hX3 : 10 * X ^ 2 ≤ X ^ 3 := by
    have : X ^ 3 = X * X ^ 2 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ hX10
  have hX2 : 10 * X ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hX10
  rw [cst_def] at hcst
  obtain ⟨sU, hsU⟩ : ∃ n, n = UF.code.size := ⟨_, rfl⟩
  obtain ⟨sW, hsW⟩ : ∃ n, n = WF.code.size := ⟨_, rfl⟩
  rw [← hsU, ← hsW] at hcst
  have hu4 : 2000 ≤ u := by omega
  have hu1 : 1 ≤ u := by omega
  have hh1 : 5 * h ≤ h * α := by rw [Nat.mul_comm h α]; exact Nat.mul_le_mul_right _ hα
  have hα32 : α * (16 * h - 32) = 16 * (h * α) - 32 * α := by
    rw [Nat.mul_sub]
    congr 1
    · ring
    · ring
  have hαh : 17 * α ≤ h * α := Nat.mul_le_mul_right _ hh
  have he3 : h * α + 3 ≤ e := by omega
  have he4 : 16 * h ≤ e := by omega
  have hH : 16 * h ≤ e + 9 := by omega
  obtain ⟨nB, hnB⟩ : ∃ n, n = (K.expand B).nds := ⟨_, rfl⟩
  have hnB1 : nB ≤ K.nds * (2 * X) := hnB ▸ (KT.nds_expand B K).trans (Nat.mul_le_mul_left _ (by omega))
  have hnBX : ∀ c, c * X ^ 2 ≤ 1000 * X ^ 3 → nB * (c * X) ≤ 2 * u ^ (h * α + 1) := by
    intro c hc
    calc nB * (c * X) ≤ K.nds * (2 * X) * (c * X) := Nat.mul_le_mul_right _ hnB1
      _ = K.nds * (2 * (c * X ^ 2)) := by ring
      _ ≤ u ^ (h * α) * (2 * u) := Nat.mul_le_mul hK (by omega)
      _ = 2 * u ^ (h * α + 1) := by rw [pow_succ]; ring
  have pu : ∀ a, u ^ (a + 1) = u * u ^ a := fun a => by rw [pow_succ]; ring
  have pbig : ∀ a, 2000 * u ^ a ≤ u ^ (a + 1) := fun a => by rw [pu]; exact Nat.mul_le_mul_right _ hu4
  have ppos : ∀ a, 1 ≤ u ^ a := fun a => Nat.one_le_pow _ _ (by omega)
  obtain ⟨G, hG⟩ := hC (u ^ (e + 9)) (u ^ (α * (16 * h - 32) + 1)) (pow_le_pow hu1 hH)
    (pow_le_pow hu1 he2) (by
      rw [← pow_add]
      exact pow_le_pow hu1 (by omega))
  obtain ⟨f, hf⟩ : ∃ f, e = f + 15 := ⟨e - 15, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, e + 11 = g + 16 * h := ⟨e + 11 - 16 * h, by omega⟩
  have h1 := hnBX 1 (by omega)
  have hJX : J + 1 ≤ X := by omega
  refine ⟨_, round hD hp hJ hG (tG := u ^ f) (Ln := u ^ g) (t := u ^ e) ?_ ?_ ?_ ?_ ?_, ?_⟩
  · 
    rw [← hnB]
    have m1 : MM (K.ht + B + J + 1) + 2 ≤ u := by
      unfold MM
      omega
    have m2 : 40 * (nB * (J + 1)) ≤ u ^ (e + 8) := by
      have := hnBX 40 (by omega)
      calc 40 * (nB * (J + 1)) ≤ 40 * (nB * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hJX)
        _ = nB * (40 * X) := by ring
        _ ≤ 2 * u ^ (h * α + 1) := this
        _ ≤ u ^ (h * α + 1 + 1) := by have := pbig (h * α + 1); omega
        _ ≤ u ^ (e + 8) := pow_le_pow hu1 (by omega)
    have m3 : 40 ≤ u ^ (e + 8) := by
      have h7 : 2000 * u ^ (e + 7) ≤ u ^ (e + 8) := pbig (e + 7)
      have := ppos (e + 7)
      omega
    calc MM (K.ht + B + J + 1) * u ^ (e + 8) + 40 * (nB * (J + 1)) + 40
        ≤ (MM (K.ht + B + J + 1) + 2) * u ^ (e + 8) := by rw [add_mul]; omega
      _ ≤ u * u ^ (e + 8) := Nat.mul_le_mul_right _ m1
      _ = u ^ (e + 9) := (pu (e + 8)).symm
  · 
    rw [← hnB, ← hsW]
    have m1 : sW + 3 ≤ u ^ (α * (16 * h - 32)) := by
      calc sW + 3 ≤ u ^ 1 := by rw [pow_one]; omega
        _ ≤ _ := pow_le_pow hu1 (by omega)
    have m2 : p.size ≤ u ^ (α * (16 * h - 32)) := hps.trans (pow_le_pow hu1 (by
      have : 4 * h * α = 4 * (h * α) := by ring
      omega))
    have m3 : (u ^ α) ^ (16 * h - 32) = u ^ (α * (16 * h - 32)) := by rw [← pow_mul]
    have m4 : 4 * (nB * (J + 1)) ≤ u ^ (α * (16 * h - 32)) := by
      have := hnBX 4 (by omega)
      calc 4 * (nB * (J + 1)) ≤ 4 * (nB * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hJX)
        _ = nB * (4 * X) := by ring
        _ ≤ 2 * u ^ (h * α + 1) := this
        _ ≤ u ^ (h * α + 1 + 1) := by have := pbig (h * α + 1); omega
        _ ≤ _ := pow_le_pow hu1 (by omega)
    have := pbig (α * (16 * h - 32))
    rw [m3]
    omega
  · intro k hk
    rw [show e + 9 = f + 24 by omega, pow_add] at hk
    exact Nat.le_of_mul_le_mul_right hk (ppos 24)
  · intro k hk
    rw [← pow_add, show e + 9 + 2 = g + 16 * h by omega, pow_add] at hk
    exact Nat.le_of_mul_le_mul_right hk (ppos _)
  · 
    rw [← hnB]
    obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have m1 : (8 * J + 10) * nB ≤ u ^ e' := by
      have := hnBX 9 (by omega)
      calc (8 * J + 10) * nB ≤ 9 * X * nB := Nat.mul_le_mul_right _ (by omega)
        _ = nB * (9 * X) := by ring
        _ ≤ 2 * u ^ (h * α + 1) := this
        _ ≤ u ^ (h * α + 1 + 1) := by have := pbig (h * α + 1); omega
        _ ≤ u ^ e' := pow_le_pow hu1 (by omega)
    have m2 : u ^ f ≤ u ^ e' := pow_le_pow hu1 (by omega)
    have m3 : (u ^ (16 * h - 16) + 30) * u ^ g ≤ u ^ e' := by
      have : 30 ≤ 30 * u ^ (16 * h - 16) := by have := ppos (16 * h - 16); omega
      calc (u ^ (16 * h - 16) + 30) * u ^ g ≤ (31 * u ^ (16 * h - 16)) * u ^ g := Nat.mul_le_mul_right _ (by omega)
        _ = 31 * u ^ (16 * h - 16 + g) := by rw [pow_add]; ring
        _ ≤ u ^ (16 * h - 16 + g + 1) := by have := pbig (16 * h - 16 + g); omega
        _ ≤ u ^ e' := pow_le_pow hu1 (by omega)
    have m4 : 30 ≤ u ^ e' := by
      obtain ⟨e'', he''⟩ : ∃ e'', e' = e'' + 1 := ⟨e' - 1, by omega⟩
      have := pbig e''
      have := ppos e''
      rw [he'']
      omega
    have := pbig e'
    rw [he']
    omega
  · 
    have s1 := size_stepF D G p (gt id J B K [])
    rw [← hsW] at s1
    have s2 := hG.size
    have s3 := size_gt id J B K [] (B + J) (fun i hi => (show id i ≤ B + J from hi.le))
    rw [← hnB, List.length_nil] at s3
    obtain ⟨sg, hsg⟩ : ∃ n, n = (gt id J B K []).code.size := ⟨_, rfl⟩
    rw [← hsg] at s1 s3
    have s4 : sg ≤ 2 * u ^ (h * α + 1) := by
      have := hnBX (14 * X) (by
        rw [show 14 * X * X ^ 2 = 14 * X ^ 3 by ring]
        omega)
      calc sg ≤ nB * ((J + 1) * (4 * (0 + K.ht + (B + J)) + 100)) := s3
        _ ≤ nB * (X * (14 * X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hJX (by omega))
        _ = nB * (14 * X * X) := by ring
        _ ≤ 2 * u ^ (h * α + 1) := this
    have s5 : 2 * D.size ≤ 2 * u ^ (h * α) := Nat.mul_le_mul_left _ hDs
    have s6 : sW + 1500 ≤ u ^ (16 * h) := by
      calc sW + 1500 ≤ u ^ 1 := by rw [pow_one]; omega
        _ ≤ _ := pow_le_pow hu1 (by omega)
    have s7 := pbig (16 * h)
    have s8 : 2000 * u ^ (h * α + 1) ≤ u ^ (h * α + 2) := pbig (h * α + 1)
    have s9 : u ^ (h * α) ≤ u ^ (h * α + 1) := pow_le_pow hu1 (Nat.le_succ _)
    omega
set_option maxHeartbeats 1000000 in
theorem prop_next {h : ℕ} (hh : 17 ≤ h) {C₀ v₀ : ℕ} (hcut : CutHyp θ (16 * h) C₀ v₀) (k : ℕ) :
    ∃ C v₁ : ℕ, ∀ (R : Type) [CommRing R] [Algebra A R], ∀ v, v₁ ≤ v → ∀ α, 5 ≤ α → lg v ^ (C * α) ≤ v →
      ∀ (K : KT R) (B : ℕ) (D : Tree),
      IsAccT θ (16 * h) v (v ^ (16 * h - 16)) K B D → K.nds ≤ v ^ (h * α) → D.size ≤ v ^ (h * α) →
      B ≤ (α * lg v) ^ k → K.ht ≤ (α * lg v) ^ k →
      ∃ D', IsAccT θ (16 * h) (v ^ α) ((v ^ α) ^ (16 * h - 17)) K (B + 51 * h * α ^ 2 * lg v) D' ∧
        D'.size ≤ (v ^ α) ^ (4 * h) := by
  refine ⟨2 * C₀ + 6 * (k + 3) + 4, v₀ + cst + 2 ^ (1000 + 100 * h) + 4, fun R _ _ v hv α hα hl K B D hD hK hDs hB hht => ?_⟩
  have hp := Nat.one_le_two_pow (n := 1000 + 100 * h)
  have hl2 : 1000 + 100 * h + 1 ≤ lg v := le_lg_of_two_pow_le (by omega)
  obtain ⟨l, hll⟩ : ∃ l, l = lg v := ⟨_, rfl⟩
  rw [← hll] at hl hB hht hl2 ⊢
  have pw : ∀ m, m ≤ (2 * C₀ + 6 * (k + 3) + 4) * α → l ^ m ≤ v := fun m hm =>
    (Nat.pow_le_pow_right (by omega) hm).trans hl
  have hC : CutAt θ (16 * h) v (2 * α) := CutHyp.at hcut (by omega) (by
    rw [← hll]
    refine pw _ ?_
    calc C₀ * (2 * α) = (2 * C₀) * α := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega))
  obtain ⟨J, hJ⟩ : ∃ J, J = (16 * h * α + 1) * l := ⟨_, rfl⟩
  have hJ2 : v ^ (16 * h * α + 1) < 2 ^ J := by
    rw [hJ, pow_mul' 2]
    exact Nat.pow_lt_pow_left (hll ▸ lt_two_pow_lg v) (Nat.succ_ne_zero _)
  have hJb : (3 * α) * J ≤ 51 * h * α ^ 2 * l := by
    rw [hJ, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc (3 * α) * (16 * h * α + 1) ≤ (3 * α) * (17 * h * α) := Nat.mul_le_mul le_rfl (by nlinarith)
      _ = 51 * h * α ^ 2 := by ring
  have hX : 1000 * (B + (3 * α + 1) * (J + 1) + K.ht + 10) ^ 3 ≤ v := by
    have ha : α * l ≤ l ^ (α + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) α))
    have h1 : (α * l) ^ k ≤ (α * l) ^ (k + 3) := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by omega)
    have h2 : (3 * α + 1) * (J + 1) ≤ 72 * h * (α * l) ^ (k + 3) := by
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega))
        (show 2 ≤ k + 3 by omega)))
      rw [hJ]
      calc (3 * α + 1) * ((16 * h * α + 1) * l + 1) ≤ (4 * α) * (18 * h * α * l) := by
            refine Nat.mul_le_mul (by omega) ?_
            have h5 : 1 ≤ h * α * l := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
            have h6 : l ≤ h * α * l := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
            have h7 : (16 * h * α + 1) * l = 16 * (h * α * l) + l := by ring
            have h8 : 18 * h * α * l = 18 * (h * α * l) := by ring
            omega
        _ = 72 * h * (α ^ 2 * l) := by ring
        _ ≤ 72 * h * (α * l) ^ 2 := Nat.mul_le_mul_left _ (by
            rw [mul_pow]
            exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) l))
    have h3 : 1 ≤ (α * l) ^ (k + 3) := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
    have h4 : B + (3 * α + 1) * (J + 1) + K.ht + 10 ≤ l * (α * l) ^ (k + 3) := by
      calc _ ≤ (12 + 72 * h) * (α * l) ^ (k + 3) := by
            refine le_trans (add_le_add (add_le_add (add_le_add (hB.trans h1) h2) (hht.trans h1))
              (Nat.mul_le_mul_left 10 h3)) (le_of_eq ?_)
            ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc 1000 * (B + (3 * α + 1) * (J + 1) + K.ht + 10) ^ 3 ≤ l * (l * (α * l) ^ (k + 3)) ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h4 3)
      _ ≤ l * (l * (l ^ (α + 1)) ^ (k + 3)) ^ 3 := by gcongr
      _ = l ^ (4 + 3 * ((α + 1) * (k + 3))) := by ring
      _ ≤ v := pw _ (by nlinarith)
  have hcst : cst ≤ v := by omega
  set X := B + (3 * α + 1) * (J + 1) + K.ht + 10 with hXdef
  have hX10 : 10 ≤ X := by omega
  have hX' : X ≤ v := by
    have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
    omega
  have hu4 : 2000 ≤ v := by
    rw [cst_def] at hcst
    exact (Nat.le_add_left _ _).trans hcst
  have hUF : UF.code.size ≤ v := by
    rw [cst_def] at hcst
    exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2000)).trans hcst
  have hu1 : 1 ≤ v := by omega
  have pu : ∀ a, v ^ (a + 1) = v * v ^ a := fun a => by rw [pow_succ]; ring
  have pbig : ∀ a, 2000 * v ^ a ≤ v ^ (a + 1) := fun a => by rw [pu]; exact Nat.mul_le_mul_right _ hu4
  have hαX : 3 * α + 1 ≤ X := by
    have : (3 * α + 1) * 1 ≤ (3 * α + 1) * (J + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hh1 : 5 * h ≤ h * α := by rw [Nat.mul_comm h α]; exact Nat.mul_le_mul_right _ hα
  have hαh : 17 * α ≤ h * α := Nat.mul_le_mul_right _ hh
  have hα32 : α * (16 * h - 32) = 16 * (h * α) - 32 * α := by
    rw [Nat.mul_sub]
    congr 1
    · ring
    · ring
  have hα16 : α * (16 * h - 17) = 16 * (h * α) - 17 * α := by
    rw [Nat.mul_sub]
    congr 1
    · ring
    · ring
  have e16 : 16 * h * α = 16 * (h * α) := by ring
  have e4 : 4 * h * α = 4 * (h * α) := by ring
  have e17 : 16 * h * (2 * α) = 32 * (h * α) := by ring
  have hsize : ∀ n ≤ 3 * α, v + n * (v ^ (h * α + 2) + v ^ (16 * h + 1)) ≤ v ^ (4 * h * α) := by
    intro n hn
    obtain ⟨a, ha⟩ : ∃ a, 4 * h * α = a + 1 := ⟨4 * h * α - 1, by omega⟩
    have t1 : n * (v ^ (h * α + 2) + v ^ (16 * h + 1)) ≤ v * (v ^ (h * α + 2) + v ^ (16 * h + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have t2 : v * (v ^ (h * α + 2) + v ^ (16 * h + 1)) = v ^ (h * α + 3) + v ^ (16 * h + 2) := by
      rw [mul_add, ← pu, ← pu]
    have t3 : v ^ (h * α + 3) ≤ v ^ a := pow_le_pow hu1 (by omega)
    have t4 : v ^ (16 * h + 2) ≤ v ^ a := pow_le_pow hu1 (by omega)
    have t5 : v ^ 1 ≤ v ^ a := pow_le_pow hu1 (by omega)
    have t6 := pbig a
    rw [pow_one] at t5
    rw [ha]
    omega
  have rounds : ∀ n ≤ 3 * α, ∃ p, IsPre θ (16 * h) (v ^ α) (v ^ (16 * h * α + 1 - 8 * n)) K (B + n * J) p ∧
      p.size ≤ v + n * (v ^ (h * α + 2) + v ^ (16 * h + 1)) ∧
      (1 ≤ n → IsAccT θ (16 * h) (v ^ α) (v ^ (16 * h * α + 1 - 8 * n)) K (B + n * J) p) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨UF.code, (UF_pre θ (16 * h) (v ^ α) K (B + 0 * J)).mono ?_ le_rfl, ?_, fun h => absurd h (by norm_num)⟩
      · rw [← pow_mul, Nat.mul_comm α (16 * h), Nat.mul_zero, Nat.sub_zero]
        have := pbig (16 * h * α)
        have : 1 ≤ v ^ (16 * h * α) := Nat.one_le_pow _ _ (by omega)
        omega
      · rw [Nat.zero_mul, Nat.add_zero]
        exact hUF
    | succ n ih =>
      intro hn
      obtain ⟨p, hp, hps, -⟩ := ih (by omega)
      have hnJ : n * J ≤ 3 * α * J := Nat.mul_le_mul_right _ (by omega)
      have e1 : (3 * α + 1) * (J + 1) = 3 * α * J + J + 3 * α + 1 := by ring
      have e2 : (n + 1) * J = n * J + J := by ring
      obtain ⟨p', hp', hps'⟩ := prop_next_round hh hα hC hcst hD hK hDs (p := p) (B := B + n * J) (J := J) (X := X)
        (e := 16 * h * α + 1 - 8 * (n + 1)) (by
          rw [show 16 * h * α + 1 - 8 * (n + 1) + 8 = 16 * h * α + 1 - 8 * n by omega]
          exact hp) (hps.trans (hsize n (by omega))) (lt_of_le_of_lt (pow_le_pow hu1 (by omega)) hJ2) (by omega) hX10
        hX (by omega) (by omega)
      have hB : max (B + n * J + J) B ≤ B + (n + 1) * J := by
        rw [e2]
        omega
      refine ⟨p', (hp'.mono le_rfl hB).pre, ?_, fun _ => hp'.mono le_rfl hB⟩
      have e3 : (n + 1) * (v ^ (h * α + 2) + v ^ (16 * h + 1)) = n * (v ^ (h * α + 2) + v ^ (16 * h + 1)) +
          (v ^ (h * α + 2) + v ^ (16 * h + 1)) := by ring
      omega
  obtain ⟨p, -, hps, hp⟩ := rounds (3 * α) le_rfl
  refine ⟨p, (hp (by omega)).mono ?_ (Nat.add_le_add_left hJb B), ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow hu1 (by omega)
  · rw [← pow_mul, show α * (4 * h) = 4 * h * α by ring]
    exact hps.trans (hsize _ le_rfl)
end Paper
end

-- NS1.Diag
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
def diagF (D : Tree) (g : Fm) : Fm := .ite .guess (.quote .nil) (app D (ZE .id g))
theorem diagF_ev {κ : List Bool → R} {D z : Tree} {g : Fm} {cg tD : ℕ} {P : List Bool → Prop} {lg : List (Run A)}
    {Q : List (Bt × R)} (hg : Ev θ g z lg) (rg : List.Forall₂ (RelG κ P cg) lg Q)
    (hD : ∀ q ∈ Q, Hl θ (Fm.ofTree D) (zq z z q.1) ∧ ∀ r ∈ evl θ (Fm.ofTree D) (zq z z q.1), r.cost ≤ tD ∧
      ∀ n ∈ r.bill, P n) :
    ∃ l, Ev θ (diagF D g) z l ∧ (∀ r ∈ l, r.cost ≤ cg + tD + 30 ∧ ∀ n ∈ r.bill, P n) ∧
      val κ l = 1 + (Q.map fun q => q.2 * val κ (evl θ (Fm.ofTree D) (zq z z q.1))).sum := by
  obtain ⟨lZ, eZ, rZ⟩ := ZE_ev (Dt.id z) hg rg
  have hZ : ∀ s ∈ lZ, ∃ q ∈ Q, wt κ s = q.2 ∧ s.out = zq z z q.1 ∧ (∀ n ∈ s.bill, P n) ∧ s.cost ≤ cg + 1 + 5 :=
    fun s hs => forall₂_exists rZ hs
  have eD := Ev.app (p := D) eZ fun s hs => by
    obtain ⟨q, hq, -, h, -⟩ := hZ s hs
    rw [h]
    exact (hD q hq).1
  set lD := lZ.flatMap fun s => (evl θ (Fm.ofTree D) s.out).map fun t => ((Run.det 1 D).seq s).seq t |>.tick t.out
    with hlD
  have e := Ev.ite (b := .quote .nil) (c := app D (ZE .id g)) (L := fun r => if r.out = .nil then lD else [.det 1 .nil])
    (Ev.guess (θ := θ) z) (fun r _ h => by rw [if_neg h]; exact .quote .nil z) (fun r _ h => by rw [if_pos h]; exact eD)
  have hl : ([.det 1 .nil, .det 1 Tree.one] : List (Run A)).flatMap (fun r =>
      (if r.out = .nil then lD else [.det 1 .nil]).map fun s => (r.seq s).tick s.out) =
      (lD.map fun s => ((Run.det 1 .nil).seq s).tick s.out) ++ [((Run.det 1 Tree.one).seq (.det 1 .nil)).tick .nil] := by
    simp [Run.det, Tree.one]
  rw [hl] at e
  refine ⟨_, e, ?_, ?_⟩
  · intro r hr
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · rw [List.mem_map] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      obtain ⟨s, hs, t, ht, h1, h2, -, -⟩ := mem_app hu
      obtain ⟨q, hq, -, h4, h5, h6⟩ := hZ s hs
      rw [h4] at ht
      obtain ⟨c1, p1⟩ := (hD q hq).2 t ht
      refine ⟨?_, ?_⟩
      · simp only [Run.seq, Run.tick, Run.det] at h1 ⊢
        omega
      · intro n hn
        simp only [Run.seq, Run.tick, Run.det, List.nil_append] at hn
        rw [h2, List.mem_append] at hn
        rcases hn with hn | hn
        · exact h5 n hn
        · exact p1 n hn
    · simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨?_, ?_⟩
      · simp only [Run.seq, Run.tick, Run.det]
        omega
      · simp [Run.seq, Run.tick, Run.det]
  · have s1 : val κ (lD.map fun s => ((Run.det 1 .nil).seq s).tick s.out) = val κ lD := by
      simp [val, Function.comp_def, wt_tick, wt_seq, wt_det]
    have s2 : val κ lD = (Q.map fun q => q.2 * val κ (evl θ (Fm.ofTree D) (zq z z q.1))).sum := by
      rw [val_eq_sumF, hlD, sumF_app]
      simp only [val_eq_sumF]
      exact sum_rel (c := fun q : Bt × R => q.2) (o := fun q : Bt × R => zq z z q.1)
        (rZ.imp fun r q hr => ⟨hr.1, hr.2.1⟩)
    rw [← s2, ← s1]
    simp only [val, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      wt_tick, wt_seq, wt_det, mul_one, add_zero]
    ring
end NS1
end

-- NS1.Finite
section
namespace NS1
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    rw [eq_bot_iff]
    intro x hx
    have h1 := Ideal.mem_jacobson_bot.1 hx x
    rcases Int.isUnit_iff.1 h1 with h2 | h2
    · have : x * x = 0 := by omega
      exact mul_self_eq_zero.1 this
    · nlinarith [mul_self_nonneg x]
  · have : P.IsMaximal := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal
theorem finite_of_finiteType_int (E : Type) [Field E] (h : (Int.castRingHom E).FiniteType) : Finite E := by
  have := isJacobsonRing_int
  have : Algebra.FiniteType ℤ E := by
    rw [← RingHom.finiteType_algebraMap, algebraMap_int_eq]
    exact h
  have hfin : Module.Finite ℤ E := finite_of_finite_type_of_isJacobsonRing ℤ E
  obtain ⟨p, hp⟩ := CharP.exists E
  rcases CharP.char_is_prime_or_zero E p with hprime | h0
  · have : Fact p.Prime := ⟨hprime⟩
    let _ := ZMod.algebra E p
    have : Module.Finite (ZMod p) E := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) E
    exact Module.finite_of_finite (ZMod p)
  · exfalso
    subst h0
    have : CharZero E := CharP.charP_to_charZero E
    have hinj : Function.Injective (algebraMap ℤ E) := by
      rw [algebraMap_int_eq]
      exact Int.cast_injective
    have hint : Algebra.IsIntegral ℤ E := inferInstance
    exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField E))
end NS1
end

-- Paper.NoAcc
section
namespace Paper
open NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
theorem thm_noacc_finite_field [Algebra.FiniteType ℤ A] [Nontrivial R] {H v t : ℕ} {K : KT R} {B : ℕ} {D : Tree}
    (h : IsAccT θ H v t K B D) : ∃ (E : Type) (_ : Field E) (_ : Algebra A E) (_ : Finite E) (K' : KT E),
      IsAccT θ H v t K' B D ∧ K'.nds = K.nds ∧ K'.ht = K.ht := by
  let S : Subalgebra A R := Algebra.adjoin A K.consts
  obtain ⟨K', hK'⟩ := KT.exists_lift S K Algebra.subset_adjoin
  have h1 : IsAccT θ H v t K' B D := by
    rw [← hK'] at h
    exact h.of_map Subtype.val_injective
  have f1 : (Int.castRingHom A).FiniteType := by
    rw [← algebraMap_int_eq, RingHom.finiteType_algebraMap]
    infer_instance
  have f2 : (algebraMap A S).FiniteType := by
    rw [RingHom.finiteType_algebraMap]
    exact .adjoin_of_finite K.consts_finite
  obtain ⟨I, hI⟩ := Ideal.exists_maximal S
  have f3 : (Ideal.Quotient.mk I).FiniteType := RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective
  have f4 : (Int.castRingHom (S ⧸ I)).FiniteType := by
    have := (f3.comp f2).comp f1
    rwa [Subsingleton.elim (((Ideal.Quotient.mk I).comp (algebraMap A S)).comp (Int.castRingHom A))
      (Int.castRingHom (S ⧸ I))] at this
  let _ : Field (S ⧸ I) := Ideal.Quotient.field I
  refine ⟨S ⧸ I, inferInstance, inferInstance, finite_of_finiteType_int _ f4, K'.map (Ideal.Quotient.mkₐ A I), h1.map _, ?_, ?_⟩
  · rw [KT.nds_map, ← hK', KT.nds_map]
  · rw [KT.ht_map, ← hK', KT.ht_map]
theorem thm_noacc_periodic (R : Type) [CommRing R] [Finite R] :
    ∃ (M : ℕ) (red : ℕ → ℕ), (∀ i, red i < M) ∧ ∀ (c : R) i, c ^ 2 ^ red i = c ^ 2 ^ i := by
  classical
  let f : ℕ → R → R := fun i c => c ^ 2 ^ i
  have hfin : (Set.range f).Finite := Set.toFinite _
  let red : ℕ → ℕ := fun i => Nat.find (⟨i, rfl⟩ : ∃ j, f j = f i)
  have hred : ∀ i, f (red i) = f i := fun i => Nat.find_spec (⟨i, rfl⟩ : ∃ j, f j = f i)
  have hinj : ∀ i j, f i = f j → red i = red j := by
    intro i j hij
    simp only [red, hij]
  have hbdd : (Set.range red).Finite := by
    have : Set.range red ⊆ (fun g : R → R => if h : ∃ i, f i = g then red h.choose else 0) '' Set.range f := by
      rintro _ ⟨i, rfl⟩
      refine ⟨f i, ⟨i, rfl⟩, ?_⟩
      have h : ∃ j, f j = f i := ⟨i, rfl⟩
      show (if h : ∃ j, f j = f i then red h.choose else 0) = red i
      rw [dif_pos h]
      exact hinj _ _ h.choose_spec
    exact (hfin.image _).subset this
  obtain ⟨M, hM⟩ := hbdd.bddAbove
  refine ⟨M + 1, red, fun i => Nat.lt_succ_of_le (hM ⟨i, rfl⟩), fun c i => congrFun (hred i) c⟩
set_option maxHeartbeats 1000000 in
theorem thm_noacc_diagonal {h : ℕ} (hh : 17 ≤ h) [Nontrivial R] {v : ℕ} {K : KT R} {B : ℕ} {D : Tree}
    (hD : IsAccT θ (16 * h) v (v ^ (16 * h - 16)) K B D) (hcst : cst ≤ v) (hK : K.nds ≤ v) (hDs : D.size ≤ v ^ (4 * h))
    {M : ℕ} {red : ℕ → ℕ} (hM : ∀ i, red i < M) (hred : ∀ (c : R) i, c ^ 2 ^ red i = c ^ 2 ^ i) {J X : ℕ}
    (hJ : v ^ (16 * h - 15) < 2 ^ J) (hX : K.ht + max B M + J + 1 ≤ X) (hX10 : 10 ≤ X) (hXv : 1000 * X ^ 3 ≤ v) :
    False := by
  set B' := max B M with hB'
  have hX3 : 10 * X ^ 2 ≤ X ^ 3 := by
    have : X ^ 3 = X * X ^ 2 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ hX10
  have hX2 : 10 * X ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hX10
  rw [cst_def] at hcst
  obtain ⟨sU, hsU⟩ : ∃ n, n = UF.code.size := ⟨_, rfl⟩
  obtain ⟨sW, hsW⟩ : ∃ n, n = WF.code.size := ⟨_, rfl⟩
  rw [← hsU, ← hsW] at hcst
  have hv4 : 2000 ≤ v := by omega
  have hv1 : 1 ≤ v := by omega
  have pu : ∀ a, v ^ (a + 1) = v * v ^ a := fun a => by rw [pow_succ]; ring
  have pbig : ∀ a, 2000 * v ^ a ≤ v ^ (a + 1) := fun a => by rw [pu]; exact Nat.mul_le_mul_right _ hv4
  have ppos : ∀ a, 1 ≤ v ^ a := fun a => Nat.one_le_pow _ _ (by omega)
  set nB := (K.expand B').nds with hnB
  have hnB1 : nB ≤ K.nds * (2 * X) := (KT.nds_expand B' K).trans (Nat.mul_le_mul_left _ (by omega))
  have hnBX : ∀ c, c * X ^ 2 ≤ 1000 * X ^ 3 → nB * (c * X) ≤ 2 * v ^ 2 := by
    intro c hc
    calc nB * (c * X) ≤ K.nds * (2 * X) * (c * X) := Nat.mul_le_mul_right _ hnB1
      _ = K.nds * (2 * (c * X ^ 2)) := by ring
      _ ≤ v * (2 * v) := Nat.mul_le_mul hK (by omega)
      _ = 2 * v ^ 2 := by ring
  have hJX : J + 1 ≤ X := by omega
  set g : Fm := gt red J B' K [] with hg
  set p : Tree := (diagF D g).code with hp
  have hps : p.size ≤ v ^ (4 * h + 1) := by
    have s3 := size_gt red J B' K [] M (fun i _ => (hM i).le)
    rw [List.length_nil] at s3
    have s4 : g.code.size ≤ 2 * v ^ 2 := by
      have := hnBX (14 * X) (by
        rw [show 14 * X * X ^ 2 = 14 * X ^ 3 by ring]
        omega)
      calc g.code.size ≤ nB * ((J + 1) * (4 * (0 + K.ht + M) + 100)) := s3
        _ ≤ nB * (X * (14 * X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hJX (by
            have := le_max_right B M
            omega))
        _ = nB * (14 * X * X) := by ring
        _ ≤ 2 * v ^ 2 := this
    have s5 : p.size ≤ D.size + g.code.size + sW + 500 := by
      simp only [hp, diagF, app, ZE, Fm.code, Tree.size, size_num, hsW]
      omega
    have s6 : v ^ 2 ≤ v ^ (4 * h) := pow_le_pow hv1 (by omega)
    have s7 : sW + 500 ≤ v ^ (4 * h) := by
      calc sW + 500 ≤ v ^ 1 := by rw [pow_one]; omega
        _ ≤ _ := pow_le_pow hv1 (by omega)
    have := pbig (4 * h)
    omega
  have hgev : ∀ z : Tree, ∃ l, Ev θ g z l ∧ List.Forall₂ (RelG K.lk (K.InB B') ((8 * J + 10) * nB)) l
      ((K.expand B').budg J) := by
    intro z
    refine gt_ev z K [] fun q hq i _ => ⟨?_, ?_⟩
    · obtain ⟨c, hc⟩ := hq.lk
      rw [List.nil_append, hc, hc, hred]
    · exact hq.inB (lt_of_lt_of_le (hM i) (le_max_right _ _))
  have hqs : ∀ q ∈ (K.expand B').budg J, q.1.ht ≤ K.ht + B' + J + 1 ∧ q.1.nds ≤ nB * (J + 1) := by
    intro q hq
    have h1 := KT.ht_budg hq
    have h2 := KT.ht_expand B' K
    exact ⟨by omega, KT.nds_budg hq⟩
  have hn4 : 4 * (nB * (J + 1)) ≤ 2 * v ^ 2 := by
    have := hnBX 4 (by omega)
    calc 4 * (nB * (J + 1)) ≤ 4 * (nB * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hJX)
      _ = nB * (4 * X) := by ring
      _ ≤ _ := this
  have hsz : ∀ q ∈ (K.expand B').budg J, (zq p p q.1).size ≤ v ^ (16 * h - 32) := by
    intro q hq
    have h1 := Bt.size_enc q.1
    have h2 := (hqs q hq).2
    have s1 : v ^ 2 ≤ v ^ (4 * h + 1) := pow_le_pow hv1 (by omega)
    have s2 : sW + 10 ≤ v ^ (4 * h + 1) := by
      calc sW + 10 ≤ v ^ 1 := by rw [pow_one]; omega
        _ ≤ _ := pow_le_pow hv1 (by omega)
    have s3 := pbig (4 * h + 1)
    have s4 : v ^ (4 * h + 1 + 1) ≤ v ^ (16 * h - 32) := pow_le_pow hv1 (by omega)
    simp only [zq, Tree.size]
    rw [← hsW]
    omega
  obtain ⟨lg, eg, rg⟩ := hgev p
  obtain ⟨l, e, hl, hval⟩ := diagF_ev (D := D) eg rg (tD := v ^ (16 * h - 16)) fun q hq => by
    obtain ⟨a1, a2⟩ := hD.run _ (hsz q hq)
    exact ⟨a1, fun r hr => ⟨(a2 r hr).1, fun n hn => ((a2 r hr).2 n hn).mono (le_max_left _ _)⟩⟩
  have ep : Ev θ (Fm.ofTree p) p l := by rw [hp, Fm.ofTree_code]; exact e
  have hT : ∀ r ∈ l, r.cost ≤ v ^ (16 * h - 15) := by
    intro r hr
    refine (hl r hr).1.trans ?_
    have m1 : (8 * J + 10) * nB ≤ 2 * v ^ 2 := by
      have := hnBX 9 (by omega)
      calc (8 * J + 10) * nB ≤ 9 * X * nB := Nat.mul_le_mul_right _ (by omega)
        _ = nB * (9 * X) := by ring
        _ ≤ _ := this
    have m2 : v ^ 2 ≤ v ^ (16 * h - 16) := pow_le_pow hv1 (by omega)
    have m3 := pbig (16 * h - 16)
    have m4 := ppos (16 * h - 16)
    have m5 : 16 * h - 15 = 16 * h - 16 + 1 := by omega
    rw [m5]
    omega
  have hJ' : ∀ r ∈ l, r.bill.length < 2 ^ J := fun r hr =>
    lt_of_le_of_lt ((bill_le ep r hr).trans (hT r hr)) hJ
  have hbill : ∀ r ∈ l, ∀ n ∈ r.bill, K.lk n = (K.expand B').lookup n := fun r hr n hn => KT.lookup_expand ((hl r hr).2 n hn)
  obtain ⟨hsum, hze⟩ := lem_postpone p p (T := v ^ (16 * h - 15)) hJ ep.hl (by rw [ep.evl]; exact hT)
    (K.expand B') K.lk (by rw [ep.evl]; exact hbill)
  rw [ep.evl] at hsum
  have hpl : ∀ q ∈ (K.expand B').budg J, Plain θ (v ^ (16 * h)) (zq p p q.1) := by
    intro q hq
    obtain ⟨pl, -, -⟩ := hze q hq
    refine Plain.of_le pl ?_
    have hht := KT.ht_expand B' K
    have m1 : 1000 + 100 * ((K.expand B').ht + J + 1) + 2 ≤ v := by omega
    have m2 : 40 * (nB * (J + 1)) ≤ 20 * v ^ 2 := by omega
    have m3 : v ^ 2 ≤ v ^ (16 * h - 16) := pow_le_pow hv1 (by omega)
    have m4 := pbig (16 * h - 16)
    have m5 : 16 * h - 15 = 16 * h - 16 + 1 := by omega
    have m6 : 1 ≤ v ^ (16 * h - 16) := ppos _
    have m7 : 40 * (nB * (J + 1)) + 40 ≤ v ^ (16 * h - 15) := by
      rw [m5]
      omega
    have m8 : v * v ^ (16 * h - 15) ≤ v ^ (16 * h) := by
      rw [← pu]
      exact pow_le_pow hv1 (by omega)
    rw [← hnB]
    calc (1000 + 100 * ((K.expand B').ht + J + 1)) * v ^ (16 * h - 15) + 40 * (nB * (J + 1)) + 40
        ≤ (1000 + 100 * ((K.expand B').ht + J + 1) + 2) * v ^ (16 * h - 15) := by rw [add_mul _ 2]; omega
      _ ≤ v * v ^ (16 * h - 15) := Nat.mul_le_mul_right _ m1
      _ ≤ _ := m8
  have key : val K.lk l = 1 + val K.lk l := by
    conv_lhs => rw [hval]
    congr 1
    rw [hsum]
    refine congrArg List.sum (List.map_congr_left fun q hq => congrArg (q.2 * ·) ?_)
    exact hD.val _ (hsz q hq) (hpl q hq)
  have : (1 : R) = 0 := by
    have := congrArg (· - val K.lk l) key
    simpa using this.symm
  exact one_ne_zero this
structure AllScales (θ : List Bool → A) (h : ℕ) (u : ℕ) (K : KT R) (B : ℕ) (D : Tree) : Prop where
  acc : IsAccT θ (16 * h) u (u ^ (16 * h - 16)) K B D
  nds : K.nds ≤ u
  size : D.size ≤ u ^ (4 * h)
  ht : K.ht ≤ 100000 * h ^ 3 * lg u ^ 3
  B_le : B ≤ 100000 * h ^ 3 * lg u ^ 3
set_option maxHeartbeats 2000000 in
theorem thm_noacc_all_scales {h : ℕ} (hh : 17 ≤ h) {C₀ v₀ : ℕ} (hcut : CutHyp θ (16 * h) C₀ v₀) :
    ∃ C v₁ : ℕ, ∀ (R : Type) [CommRing R] [Algebra A R], ∀ v, v₁ ≤ v → ∀ a, lg v ^ (C * a) ≤ v →
      ∀ (K : KT R) (B : ℕ) (D : Tree), IsAccT θ (16 * h) v (v ^ (16 * h - 16)) K B D → K.nds ≤ v ^ a → D.size ≤ v ^ a →
      K.ht ≤ lg (max (v ^ (16 * h)) (v ^ a)) ^ 2 → B ≤ lg (max (v ^ (16 * h)) (v ^ a)) ^ 3 →
      ∀ n, ∃ u B' D', n ≤ u ∧ AllScales θ h u K B' D' := by
  obtain ⟨C, v₂, hnext⟩ := prop_next hh hcut 4
  obtain ⟨n5, hn5⟩ := poly_lg 1 (C * 5)
  refine ⟨C, v₂ + n5 + 2 ^ (100000 * h ^ 3) + 4, fun R _ _ v hv a ha K B D hD hKn hDs hKh hB => ?_⟩
  have hp : 1 ≤ 2 ^ (100000 * h ^ 3) := Nat.one_le_two_pow
  have hh3 : h ≤ h ^ 3 := Nat.le_self_pow (by norm_num) h
  have hv4 : 4 ≤ v := by omega
  have hv1 : 1 ≤ v := by omega
  have hl2 := lg_ge_two hv4
  have hlbig : 100000 * h ^ 3 + 1 ≤ lg v := le_lg_of_two_pow_le (by omega)
  obtain ⟨l, hl⟩ : ∃ l, l = lg v := ⟨_, rfl⟩
  rw [← hl] at ha hl2 hlbig
  obtain ⟨α, hα⟩ : ∃ α, α = max 5 a := ⟨_, rfl⟩
  have hα5 : 5 ≤ α := hα ▸ le_max_left _ _
  have haα : a ≤ α := hα ▸ le_max_right _ _
  have hlog : l ^ (C * α) ≤ v := by
    rcases le_total 5 a with h5 | h5
    · rw [hα, max_eq_right h5]
      exact ha
    · rw [hα, max_eq_left h5]
      simpa [hl] using hn5 v (by omega)
  obtain ⟨P, hP⟩ : ∃ P, P = h * α * l := ⟨_, rfl⟩
  have hVs : lg (max (v ^ (16 * h)) (v ^ a)) ≤ 16 * P := by
    have hmax : max (v ^ (16 * h)) (v ^ a) ≤ v ^ (16 * h * α) := by
      apply max_le
      · exact pow_le_pow hv1 (Nat.le_mul_of_pos_right _ (by omega))
      · exact pow_le_pow hv1 (haα.trans (Nat.le_mul_of_pos_left _ (by omega)))
    refine (lg_mono hmax).trans ((lg_pow_le (Nat.mul_pos (by omega) (by omega))).trans (le_of_eq ?_))
    rw [hP, ← hl]
    ring
  have hPpos : 1 ≤ P := hP ▸ Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hB3 : B ≤ 4096 * P ^ 3 := hB.trans ((Nat.pow_le_pow_left hVs 3).trans (le_of_eq (by ring)))
  have hK3 : K.ht ≤ 256 * P ^ 3 := by
    refine hKh.trans ((Nat.pow_le_pow_left hVs 2).trans ?_)
    rw [mul_pow]
    exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hPpos (by norm_num))
  have hP4 : 4096 * P ^ 3 ≤ (α * l) ^ 4 := by
    calc 4096 * P ^ 3 = 4096 * h ^ 3 * (α * l) ^ 3 := by rw [hP]; ring
      _ ≤ α * l * (α * l) ^ 3 := Nat.mul_le_mul_right _ (by
          have : l ≤ α * l := Nat.le_mul_of_pos_left _ (by omega)
          omega)
      _ = (α * l) ^ 4 := by ring
  have hah : a ≤ h * α := haα.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨D₁, hD₁, hs₁⟩ := hnext R v (by omega) α hα5 (hl ▸ hlog) K B D hD (hKn.trans (pow_le_pow hv1 hah))
    (hDs.trans (pow_le_pow hv1 hah)) (by rw [← hl]; omega) (by rw [← hl]; omega)
  rw [← hl] at hD₁
  have hinc : 51 * h * α ^ 2 * l ≤ 51 * P ^ 3 := by
    calc 51 * h * α ^ 2 * l ≤ 51 * (h * α * l) ^ 2 := by
          have : h * α ^ 2 * l ≤ h * h * (α ^ 2 * (l * l)) := by
            calc h * α ^ 2 * l = h * 1 * (α ^ 2 * (l * 1)) := by ring
              _ ≤ _ := by gcongr <;> omega
          calc 51 * h * α ^ 2 * l = 51 * (h * α ^ 2 * l) := by ring
            _ ≤ 51 * (h * h * (α ^ 2 * (l * l))) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
      _ ≤ 51 * P ^ 3 := hP ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hP ▸ hPpos) (by norm_num))
  have hlgα : α * l ≤ 2 * lg (v ^ α) := by
    have h1 := le_lg_pow (n := v) (k := α) (by omega)
    have h2 : α * (l - 1) = α * l - α := by rw [Nat.mul_sub, Nat.mul_one]
    have h3 : α * 2 ≤ α * l := Nat.mul_le_mul_left _ hl2
    rw [← hl] at h1
    omega
  have hcBP : 12500 * P ^ 3 ≤ 100000 * h ^ 3 * lg (v ^ α) ^ 3 := by
    calc 12500 * P ^ 3 = 12500 * h ^ 3 * (α * l) ^ 3 := by rw [hP]; ring
      _ ≤ 12500 * h ^ 3 * (2 * lg (v ^ α)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlgα 3)
      _ = _ := by ring
  have hvα : v ≤ v ^ α := Nat.le_self_pow (by omega) v
  have start : AllScales θ h (v ^ α) K (B + 51 * h * α ^ 2 * l) D₁ :=
    ⟨hD₁.mono (pow_le_pow (by omega) (by omega)) le_rfl, hKn.trans (pow_le_pow hv1 haα), hs₁, by omega, by omega⟩
  have step : ∀ u B' D', v ≤ u → AllScales θ h u K B' D' → ∃ B'' D'', AllScales θ h (u ^ 5) K B'' D'' := by
    intro u B' D' hu hI
    have hu1 : 1 ≤ u := by omega
    have hlu : lg v ≤ lg u := lg_mono hu
    have hlu5 : 2 * lg u ≤ lg (u ^ 5) := by
      have := le_lg_pow (n := u) (k := 5) (by omega)
      omega
    have hh5 := hI.ht
    have hB5 := hI.B_le
    obtain ⟨L, hL⟩ : ∃ L, L = lg u := ⟨_, rfl⟩
    rw [← hL] at hlu hlu5 hh5 hB5
    have h4 : 100000 * h ^ 3 * L ^ 3 ≤ (5 * L) ^ 4 := by
      calc 100000 * h ^ 3 * L ^ 3 ≤ L * L ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_left (by omega) _
    obtain ⟨D'', hD'', hs''⟩ := hnext R u (by omega) 5 le_rfl (by simpa [Nat.mul_comm] using hn5 u (by omega)) K B' D'
      hI.acc (hI.nds.trans (Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by norm_num)) u))
      (hI.size.trans (pow_le_pow hu1 (by omega))) (by rw [← hL]; omega) (by rw [← hL]; omega)
    rw [← hL] at hD''
    have h8 : 8 * (100000 * h ^ 3 * L ^ 3) ≤ 100000 * h ^ 3 * lg (u ^ 5) ^ 3 := by
      calc 8 * (100000 * h ^ 3 * L ^ 3) = 100000 * h ^ 3 * (2 * L) ^ 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlu5 3)
    have h6 : 1275 * (h * L) ≤ 100000 * h ^ 3 * L ^ 3 := by
      calc 1275 * (h * L) ≤ 100000 * (h ^ 3 * L ^ 3) :=
            Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul hh3 (Nat.le_self_pow (by norm_num) L))
        _ = _ := by ring
    have e5 : 51 * h * 5 ^ 2 * L = 1275 * (h * L) := by ring
    exact ⟨_, D'', hD''.mono (pow_le_pow (Nat.one_le_pow _ _ (by omega)) (by omega)) le_rfl,
      hI.nds.trans (Nat.le_self_pow (by norm_num) u), hs'', by omega, by omega⟩
  intro n
  suffices ∃ u B' D', n ≤ u ∧ v ≤ u ∧ AllScales θ h u K B' D' by
    obtain ⟨u, B', D', h1, -, h2⟩ := this
    exact ⟨u, B', D', h1, h2⟩
  induction n with
  | zero => exact ⟨_, _, _, Nat.zero_le _, hvα, start⟩
  | succ n ih =>
    obtain ⟨u, B', D', hn, hu, hI⟩ := ih
    obtain ⟨B'', D'', hI'⟩ := step u B' D' hu hI
    have : u * 4 ≤ u ^ 5 := by
      calc u * 4 ≤ u * u ^ 4 := Nat.mul_le_mul_left _ ((show 4 ≤ u by omega).trans (Nat.le_self_pow (by norm_num) u))
        _ = u ^ 5 := by ring
    exact ⟨u ^ 5, B'', D'', by omega, hu.trans (Nat.le_self_pow (by norm_num) u), hI'⟩
set_option maxHeartbeats 2000000 in
theorem thm_noacc {h : ℕ} (hh : 17 ≤ h) [Algebra.FiniteType ℤ A] {C₀ v₀ : ℕ} (hcut : CutHyp θ (16 * h) C₀ v₀) :
    ∃ C v₁ : ℕ, ∀ v, v₁ ≤ v → ∀ a, lg v ^ (C * a) ≤ v → ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra A R],
      ¬ HasAcc θ R (16 * h) v (v ^ a) := by
  obtain ⟨C, v₁, hall⟩ := thm_noacc_all_scales hh hcut
  obtain ⟨n9, hn9⟩ := poly_lg (1000 * (3 * (100000 * h ^ 3)) ^ 3) 9
  refine ⟨C, v₁, fun v hv a ha R _ _ _ hacc => ?_⟩
  obtain ⟨K, B, D, hD, hKn, hDs, hKh, hB⟩ := hacc
  obtain ⟨E, _, _, _, K', hD', hn', hh'⟩ := thm_noacc_finite_field hD
  obtain ⟨M, red, hM, hred⟩ := thm_noacc_periodic E
  obtain ⟨u, B', D', hu, hI⟩ := hall E v hv a ha K' B D hD' (hn'.trans_le hKn) hDs (hh'.trans_le hKh) hB
    (2 ^ (M + 2000 * h) + cst + n9)
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = cst := ⟨_, rfl⟩
  rw [← hcs] at hu
  have hp : 1 ≤ 2 ^ (M + 2000 * h) := Nat.one_le_two_pow
  have hu1 : 1 ≤ u := by omega
  have hl : M + 2000 * h + 1 ≤ lg u := le_lg_of_two_pow_le (by omega)
  have hlt := lt_two_pow_lg u
  have hsmall := hn9 u (by omega)
  have a1 := hI.ht
  have a2 := hI.B_le
  obtain ⟨L, hL⟩ : ∃ L, L = lg u := ⟨_, rfl⟩
  rw [← hL] at hl hlt hsmall a1 a2
  refine thm_noacc_diagonal hh hI.acc (by omega) hI.nds hI.size hM hred (J := 16 * h * L)
    (X := K'.ht + max B' M + 16 * h * L + 10) ?_ (by omega) (by omega) ?_
  · rw [Nat.mul_comm (16 * h) L, pow_mul]
    calc u ^ (16 * h - 15) ≤ u ^ (16 * h) := pow_le_pow hu1 (by omega)
      _ < (2 ^ L) ^ (16 * h) := Nat.pow_lt_pow_left hlt (by omega)
  · refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (m := 3 * (100000 * h ^ 3) * L ^ 3) ?_ 3)) (le_trans (le_of_eq ?_) hsmall)
    · have h1 : 17 * (h * L) ≤ 100000 * (h ^ 3 * L ^ 3) :=
        Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) h) (Nat.le_self_pow (by norm_num) L))
      have h2 : L ≤ h * L := Nat.le_mul_of_pos_left _ (by omega)
      have e1 : 16 * h * L = 16 * (h * L) := by ring
      have e2 : 3 * (100000 * h ^ 3) * L ^ 3 = 3 * (100000 * (h ^ 3 * L ^ 3)) := by ring
      have e3 : 100000 * h ^ 3 * L ^ 3 = 100000 * (h ^ 3 * L ^ 3) := by ring
      omega
    · ring
end Paper
end

-- NS1.Comp
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
def wsum (Q : List (A × Tree)) (φ : Tree → A) : A := (Q.map fun q => q.1 * φ q.2).sum
@[simp] theorem wsum_nil (φ : Tree → A) : wsum ([] : List (A × Tree)) φ = 0 := rfl
@[simp] theorem wsum_cons (q : A × Tree) (Q : List (A × Tree)) (φ : Tree → A) :
    wsum (q :: Q) φ = q.1 * φ q.2 + wsum Q φ := by simp [wsum]
theorem wsum_append (Q Q' : List (A × Tree)) (φ : Tree → A) : wsum (Q ++ Q') φ = wsum Q φ + wsum Q' φ := by
  simp [wsum]
theorem wsum_congr {Q : List (A × Tree)} {φ φ' : Tree → A} (h : ∀ q ∈ Q, φ q.2 = φ' q.2) : wsum Q φ = wsum Q φ' := by
  unfold wsum
  congr 1
  exact List.map_congr_left fun q hq => by rw [h q hq]
def bindW (Q : List (A × Tree)) (R : Tree → List (A × Tree)) : List (A × Tree) :=
  Q.flatMap fun q => (R q.2).map fun p => (q.1 * p.1, p.2)
theorem wsum_bindW (Q : List (A × Tree)) (R : Tree → List (A × Tree)) (φ : Tree → A) :
    wsum (bindW Q R) φ = wsum Q fun o => wsum (R o) φ := by
  unfold wsum bindW
  rw [sum_flatMap_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, mul_assoc]
theorem mem_bindW {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {p : A × Tree} (h : p ∈ bindW Q R) :
    ∃ q ∈ Q, ∃ r ∈ R q.2, p.2 = r.2 ∧ p.1 = q.1 * r.1 := by
  unfold bindW at h
  rw [List.mem_flatMap] at h
  obtain ⟨q, hq, h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨q, hq, r, hr, rfl, rfl⟩
theorem mem_bindW_of {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {q r : A × Tree} (hq : q ∈ Q)
    (hr : r ∈ R q.2) : (q.1 * r.1, r.2) ∈ bindW Q R :=
  List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨r, hr, rfl⟩⟩
def Does (θ : List Bool → A) (F : Fm) (x : Tree) (Q : List (A × Tree)) (c : ℕ) : Prop :=
  ∃ l, Ev θ F x l ∧ (∀ r ∈ l, r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ Q, q.2 = r.out) ∧
    ∀ φ : Tree → A, (l.map fun r => r.th * φ r.out).sum = wsum Q φ
def Gives (θ : List Bool → A) (F : Fm) (x o : Tree) (c : ℕ) : Prop := Does θ F x [(1, o)] c
namespace Does
variable {F G H : Fm} {x : Tree} {Q : List (A × Tree)} {c d : ℕ}
theorem mono (h : Does θ F x Q c) (hc : c ≤ d) : Does θ F x Q d := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2.1.trans hc, (h2 r hr).2.2⟩, h3⟩
theorem congr {Q' : List (A × Tree)} (h : Does θ F x Q c) (h1 : ∀ q ∈ Q, ∃ q' ∈ Q', q'.2 = q.2)
    (h2 : ∀ φ : Tree → A, wsum Q φ = wsum Q' φ) : Does θ F x Q' c := by
  obtain ⟨l, e1, e2, e3⟩ := h
  refine ⟨l, e1, fun r hr => ⟨(e2 r hr).1, (e2 r hr).2.1, ?_⟩, fun φ => (e3 φ).trans (h2 φ)⟩
  obtain ⟨q, hq, hqr⟩ := (e2 r hr).2.2
  obtain ⟨q', hq', e⟩ := h1 q hq
  exact ⟨q', hq', e.trans hqr⟩
theorem hl (h : Does θ F x Q c) : Hl θ F x := by
  obtain ⟨l, h1, -⟩ := h
  exact h1.hl
theorem evl (h : Does θ F x Q c) : (∀ r ∈ NS1.evl θ F x, r.bill = [] ∧ r.cost ≤ c ∧ ∃ q ∈ Q, q.2 = r.out) ∧
    ∀ φ : Tree → A, ((NS1.evl θ F x).map fun r => r.th * φ r.out).sum = wsum Q φ := by
  obtain ⟨l, h1, h2, h3⟩ := h
  rw [h1.evl]
  exact ⟨h2, h3⟩
theorem plain (h : Does θ F x Q c) : Plain θ c (.cons F.code x) ∧ pv θ (.cons F.code x) = (Q.map Prod.fst).sum := by
  obtain ⟨h1, h2⟩ := h.evl
  refine ⟨⟨?_, fun r hr => ?_⟩, ?_⟩
  · simp only [hd_cons, tl_cons, Fm.ofTree_code]
    exact h.hl
  · simp only [hd_cons, tl_cons, Fm.ofTree_code] at hr
    exact ⟨(h1 r hr).1, (h1 r hr).2.1⟩
  · simp only [pv, hd_cons, tl_cons, Fm.ofTree_code, pval]
    have := h2 fun _ => 1
    simpa [wsum] using this
theorem of_dt {o : Tree} (h : Dt θ F x o c) : Does θ F x [(1, o)] c := by
  refine ⟨_, h, ?_, fun φ => ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨rfl, le_rfl, (1, o), List.mem_singleton_self _, rfl⟩
  · simp [Run.det]
theorem cons {R : List (A × Tree)} (hF : Does θ F x Q c) (hG : Does θ G x R d) : Does θ (.cons F G) x
    (Q.flatMap fun q => R.map fun r => (q.1 * r.1, .cons q.2 r.2)) (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  refine ⟨_, Ev.cons e1 f1, ?_, fun φ => ?_⟩
  · intro r hr
    simp only [List.mem_flatMap, List.mem_map] at hr
    obtain ⟨r1, h1, r2, h2, rfl⟩ := hr
    obtain ⟨a1, a2, q, hq, a3⟩ := e2 r1 h1
    obtain ⟨b1, b2, p, hp, b3⟩ := f2 r2 h2
    refine ⟨?_, ?_, (q.1 * p.1, .cons q.2 p.2), List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨p, hp, rfl⟩⟩, ?_⟩
    · simp [Run.seq, Run.tick, a1, b1]
    · simp only [Run.seq, Run.tick]
      omega
    · simp [Run.tick, a3, b3]
  · rw [sum_flatMap_map]
    have h1 : ∀ r : Run A, ((l'.map fun s => (r.seq s).tick (.cons r.out s.out)).map fun u => u.th * φ u.out).sum =
        r.th * wsum R fun o => φ (.cons r.out o) := by
      intro r
      rw [← f3, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    simp only [h1]
    rw [e3 fun o => wsum R fun o' => φ (.cons o o'), wsum, wsum, sum_flatMap_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [wsum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, mul_assoc]
theorem app {p : Tree} {R : Tree → List (A × Tree)} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, Does θ (Fm.ofTree p) q.2 (R q.2) d) : Does θ (app p F) x (bindW Q R) (c + d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  have hG' : ∀ s ∈ l, Does θ (Fm.ofTree p) s.out (R s.out) d := by
    intro s hs
    obtain ⟨-, -, q, hq, h⟩ := e2 s hs
    rw [← h]
    exact hG q hq
  refine ⟨_, Ev.app e1 fun s hs => (hG' s hs).hl, ?_, fun φ => ?_⟩
  · intro u hu
    obtain ⟨s, hs, t, ht, h1, h2, h3, -⟩ := mem_app hu
    obtain ⟨a1, a2, q, hq, a3⟩ := e2 s hs
    obtain ⟨b1, b2, r, hr, b3⟩ := (hG' s hs).evl.1 t ht
    rw [← a3] at hr
    refine ⟨by rw [h2, a1, b1]; rfl, by omega, (q.1 * r.1, r.2), mem_bindW_of hq hr, ?_⟩
    rw [h3, ← b3]
  · rw [wsum_bindW, sum_flatMap_map, ← wsum_congr (φ := fun o => ((NS1.evl θ (Fm.ofTree p) o).map fun t =>
      t.th * φ t.out).sum) (fun q hq => (hG q hq).evl.2 φ), ← e3]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, Run.seq, Run.tick, Run.det, one_mul, mul_assoc]
theorem lett {R : Tree → List (A × Tree)} (hF : Does θ F x Q c) (hG : ∀ q ∈ Q, Does θ G q.2 (R q.2) d) :
    Does θ (lett F G) x (bindW Q R) (c + d + 2) :=
  app (p := G.code) hF (by rw [Fm.ofTree_code]; exact hG)
theorem letk {R : Tree → List (A × Tree)} (hF : Does θ F x Q c) (hG : ∀ q ∈ Q, Does θ G (.cons x q.2) (R q.2) d) :
    Does θ (NS1.lett (.cons .id F) G) x (bindW Q R) (c + d + 4) := by
  have h1 := (of_dt (Dt.id x)).cons hF
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul] at h1
  have h2 := h1.lett (G := G) (R := fun o => R o.tl) (d := d) (by
    intro q hq
    rw [List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact hG q' hq')
  refine (h2.congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
    rw [List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨_, mem_bindW_of hq' hr, h3.symm⟩
  · rw [wsum_bindW, wsum_bindW]
    simp [wsum, Function.comp_def]
theorem run {p y : Tree} {R : List (A × Tree)} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d)
    (h : Does θ (Fm.ofTree p) y R e) : Does θ (.run F G) x R (c + d + e + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have ho : ∀ r ∈ l, r.out = p := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  have ho' : ∀ r ∈ l', r.out = y := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := f2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.run' e1 f1 fun r hr s hs => by rw [ho r hr, ho' s hs]; exact h.hl, ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, t, ht, rfl⟩ := hu
    rw [ho r hr, ho' s hs] at ht
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, -⟩ := f2 s hs
    obtain ⟨c1, c2, c3⟩ := h.evl.1 t ht
    refine ⟨by simp [Run.seq, Run.tick, a1, b1, c1], ?_, c3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out).map fun u => u.th * φ u.out).sum = r.th * wsum R φ := by
      intro r hr
      rw [sum_flatMap_map]
      have h2 : ∀ s ∈ l', (((NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
          ((r.seq s).seq t).tick t.out).map fun u => u.th * φ u.out).sum = s.th * (r.th * wsum R φ) := by
        intro s hs
        rw [ho r hr, ho' s hs, List.map_map, ← h.evl.2 φ, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, Run.seq, Run.tick]
        ring
      rw [List.map_congr_left h2]
      have := f3 fun _ => r.th * wsum R φ
      rw [this]
      simp [wsum]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum R φ
    rw [this]
    simp [wsum]
theorem ite_true {o : Tree} (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : Does θ G x Q d) :
    Does θ (.ite F G H) x Q (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r _ _ => f1) (fun r hr h => absurd ((hout r hr).symm.trans h) ho), ?_,
    fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, b3⟩ := f2 s hs
    refine ⟨by simp [Run.seq, Run.tick, a1, b1], ?_, b3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q φ := by
      intro r _
      rw [List.map_map, ← f3 φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q φ
    rw [this]
    simp [wsum]
theorem ite_false (hF : Gives θ F x .nil c) (hH : Does θ H x Q d) : Does θ (.ite F G H) x Q (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hH
  have hout : ∀ r ∈ l, r.out = .nil := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r hr h => absurd (hout r hr) h) (fun r _ _ => f1), ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, b3⟩ := f2 s hs
    refine ⟨by simp [Run.seq, Run.tick, a1, b1], ?_, b3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q φ := by
      intro r _
      rw [List.map_map, ← f3 φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q φ
    rw [this]
    simp [wsum]
theorem either {R : List (A × Tree)} (hG : Does θ G x Q c) (hH : Does θ H x R d) :
    Does θ (.ite .guess G H) x (Q ++ R) (max c d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hG
  obtain ⟨l', f1, f2, f3⟩ := hH
  refine ⟨_, Ev.ite (L := fun r => if r.out = .nil then l' else l) (Ev.guess x) (fun r _ h => by rw [if_neg h]; exact e1)
    (fun r _ h => by rw [if_pos h]; exact f1), ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, Run.det, Tree.one,
      if_true, reduceCtorEq, if_false] at hu
    rcases hu with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨a1, a2, q, hq, a3⟩ := f2 s hs
      refine ⟨by simp [Run.seq, Run.tick, a1], ?_, q, List.mem_append_right _ hq, a3⟩
      simp only [Run.seq, Run.tick]
      omega
    · obtain ⟨a1, a2, q, hq, a3⟩ := e2 s hs
      refine ⟨by simp [Run.seq, Run.tick, a1], ?_, q, List.mem_append_left _ hq, a3⟩
      simp only [Run.seq, Run.tick]
      omega
  · rw [wsum_append, ← e3 φ, ← f3 φ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
      Run.det, Tree.one, if_true, reduceCtorEq, if_false]
    rw [add_comm]
    congr 1
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, one_mul]
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick, one_mul]
theorem fail (x : Tree) : Does θ .fail x [] 0 := ⟨[], .fail x, by simp, by simp⟩
theorem theta {o : Tree} (h : Gives θ F x o c) : Does θ (.theta F) x [(θ o.path, .nil)] (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.theta e1, ?_, fun φ => ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    exact ⟨a1, by simpa using a2, _, List.mem_singleton_self _, rfl⟩
  · rw [List.map_map]
    have h1 : ∀ r ∈ l, ((fun r : Run A => r.th * φ r.out) ∘ fun r : Run A =>
        (⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩ : Run A)) r = r.th * (θ o.path * φ .nil) := by
      intro r hr
      simp only [Function.comp_apply, hout r hr, mul_assoc]
    rw [List.map_congr_left h1]
    have := e3 fun _ => θ o.path * φ .nil
    rw [this]
    simp [wsum]
theorem hd {o : Tree} (h : Gives θ F x o c) : Gives θ (.hd F) x o.hd (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.hd e1, ?_, fun φ => ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    refine ⟨a1, by simpa [Run.tick] using a2, _, List.mem_singleton_self _, ?_⟩
    simp [Run.tick, hout r hr]
  · rw [List.map_map]
    have h1 : ∀ r ∈ l, ((fun r : Run A => r.th * φ r.out) ∘ fun r : Run A => r.tick r.out.hd) r = r.th * φ o.hd := by
      intro r hr
      simp only [Function.comp_apply, Run.tick, hout r hr]
    rw [List.map_congr_left h1]
    have := e3 fun _ => φ o.hd
    rw [this]
    simp [wsum]
theorem tl {o : Tree} (h : Gives θ F x o c) : Gives θ (.tl F) x o.tl (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.tl e1, ?_, fun φ => ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    refine ⟨a1, by simpa [Run.tick] using a2, _, List.mem_singleton_self _, ?_⟩
    simp [Run.tick, hout r hr]
  · rw [List.map_map]
    have h1 : ∀ r ∈ l, ((fun r : Run A => r.th * φ r.out) ∘ fun r : Run A => r.tick r.out.tl) r = r.th * φ o.tl := by
      intro r hr
      simp only [Function.comp_apply, Run.tick, hout r hr]
    rw [List.map_congr_left h1]
    have := e3 fun _ => φ o.tl
    rw [this]
    simp [wsum]
end Does
namespace Gives
variable {F G H : Fm} {x o o' : Tree} {c d : ℕ}
theorem mono (h : Gives θ F x o c) (hc : c ≤ d) : Gives θ F x o d := Does.mono h hc
theorem id (x : Tree) : Gives θ .id x x 1 := Does.of_dt (Dt.id x)
theorem quote (a x : Tree) : Gives θ (.quote a) x a 1 := Does.of_dt (Dt.quote a x)
theorem hd (h : Gives θ F x o c) : Gives θ (.hd F) x o.hd (c + 1) := Does.hd h
theorem tl (h : Gives θ F x o c) : Gives θ (.tl F) x o.tl (c + 1) := Does.tl h
theorem cons (h : Gives θ F x o c) (h' : Gives θ G x o' d) : Gives θ (.cons F G) x (.cons o o') (c + d + 1) := by
  have := Does.cons h h'
  simpa [Gives] using this
theorem app {p : Tree} (h : Gives θ F x o c) (h' : Gives θ (Fm.ofTree p) o o' d) :
    Gives θ (NS1.app p F) x o' (c + d + 2) := by
  have := Does.app (p := p) (R := fun _ => [(1, o')]) h (d := d) (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact h')
  simpa [Gives, bindW] using this
theorem lett (h : Gives θ F x o c) (h' : Gives θ G o o' d) : Gives θ (NS1.lett F G) x o' (c + d + 2) :=
  app (p := G.code) h (by rw [Fm.ofTree_code]; exact h')
theorem letk (h : Gives θ F x o c) (h' : Gives θ G (.cons x o) o' d) :
    Gives θ (NS1.lett (.cons .id F) G) x o' (c + d + 4) :=
  (((id x).cons h).lett h').mono (by omega)
theorem run {p y : Tree} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d) (h : Gives θ (Fm.ofTree p) y o e) :
    Gives θ (.run F G) x o (c + d + e + 1) := Does.run hF hG h
theorem ite_true (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : Gives θ G x o' d) :
    Gives θ (.ite F G H) x o' (c + d + 1) := Does.ite_true hF ho hG
theorem ite_false (hF : Gives θ F x .nil c) (hH : Gives θ H x o' d) : Gives θ (.ite F G H) x o' (c + d + 1) :=
  Does.ite_false hF hH
theorem after {Q : List (A × Tree)} (h : Does θ F x Q c) {f : Tree → Tree} (h' : ∀ q ∈ Q, Gives θ G q.2 (f q.2) d) :
    Does θ (NS1.lett F G) x (Q.map fun q => (q.1, f q.2)) (c + d + 2) := by
  have := h.lett (R := fun o => [(1, f o)]) h'
  simpa [bindW, flatMap_single] using this
end Gives
theorem Does.of_gives {F G : Fm} {x o : Tree} {Q : List (A × Tree)} {c d : ℕ} (h : Gives θ F x o c)
    (h' : Does θ G o Q d) : Does θ (NS1.lett F G) x Q (c + d + 2) := by
  have := Does.lett (R := fun _ => Q) h (G := G) (d := d) (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact h')
  simpa [bindW] using this
end NS1
end

-- NS1.Lists
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
def listT : List Tree → Tree
  | [] => .nil
  | x :: xs => .cons x (listT xs)
@[simp] theorem toList_listT (xs : List Tree) : (listT xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listT, toList, ih]
theorem listT_toList (x : Tree) : listT x.toList = x := by
  induction x with
  | nil => rfl
  | cons a b _ ih => simp [listT, toList, ih]
theorem listT_ofBits (w : List Bool) : listT (w.map bit) = ofBits w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [listT, ofBits, ih]
theorem Does.runW {F G : Fm} {x p : Tree} {Q : List (A × Tree)} {R : Tree → List (A × Tree)} {c d e : ℕ}
    (hF : Gives θ F x p c) (hG : Does θ G x Q d) (h : ∀ q ∈ Q, Does θ (Fm.ofTree p) q.2 (R q.2) e) :
    Does θ (.run F G) x (bindW Q R) (c + d + e + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have ho : ∀ r ∈ l, r.out = p := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  have hG' : ∀ s ∈ l', Does θ (Fm.ofTree p) s.out (R s.out) e := by
    intro s hs
    obtain ⟨-, -, q, hq, h'⟩ := f2 s hs
    rw [← h']
    exact h q hq
  refine ⟨_, Ev.run' e1 f1 fun r hr s hs => by rw [ho r hr]; exact (hG' s hs).hl, ?_, fun φ => ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, t, ht, rfl⟩ := hu
    rw [ho r hr] at ht
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, q, hq, b3⟩ := f2 s hs
    obtain ⟨c1, c2, q', hq', c3⟩ := (hG' s hs).evl.1 t ht
    rw [← b3] at hq'
    refine ⟨by simp [Run.seq, Run.tick, a1, b1, c1], ?_, (q.1 * q'.1, q'.2), mem_bindW_of hq hq', c3⟩
    simp only [Run.seq, Run.tick]
    omega
  · rw [sum_flatMap_map, wsum_bindW]
    have h1 : ∀ r ∈ l, ((l'.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out).map fun u => u.th * φ u.out).sum = r.th * wsum Q fun o => wsum (R o) φ := by
      intro r hr
      rw [sum_flatMap_map, ← f3 fun o => wsum (R o) φ, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun s hs => ?_
      rw [ho r hr, List.map_map, ← (hG' s hs).evl.2 φ, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_apply, Run.seq, Run.tick]
      ring
    rw [List.map_congr_left h1]
    have := e3 fun _ => wsum Q fun o => wsum (R o) φ
    rw [this]
    simp [wsum]
section Fold
def foldB (step : Fm) : Fm := .ite (.tl (.tl .id))
  (.run (.hd .id) (.cons (.hd .id) (.cons (lett (.cons (.hd (.tl (.tl .id))) (.hd (.tl .id))) step)
    (.tl (.tl (.tl .id)))))) (.hd (.tl .id))
def foldF (step s l : Fm) : Fm := app (foldB step).code (.cons (.quote (foldB step).code) (.cons s l))
def foldW (f : Tree → Tree → List (A × Tree)) : List Tree → Tree → List (A × Tree)
  | [], σ => [(1, σ)]
  | x :: xs, σ => bindW (f x σ) (foldW f xs)
theorem foldB_does {step : Fm} {f : Tree → Tree → List (A × Tree)} {Inv : List Tree → Tree → Prop} {d : Tree → ℕ}
    {xs : List Tree} (h : ∀ x ys σ, x ∈ xs → Inv (x :: ys) σ → Does θ step (.cons x σ) (f x σ) (d x) ∧
      ∀ q ∈ f x σ, Inv ys q.2) {σ : Tree} (hσ : Inv xs σ) :
    Does θ (foldB step) (.cons (foldB step).code (.cons σ (listT xs))) (foldW f xs σ)
      ((xs.map fun x => d x + 30).sum + 10) := by
  induction xs generalizing σ with
  | nil => exact (Does.ite_false (Gives.id _).tl.tl (Gives.id _).tl.hd).mono (by simp)
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := h x xs σ List.mem_cons_self hσ
    have e1 : Does θ (lett (.cons (.hd (.tl (.tl .id))) (.hd (.tl .id))) step)
        (.cons (foldB step).code (.cons σ (listT (x :: xs)))) (f x σ) (8 + d x + 2) :=
      Does.of_gives (Gives.cons (Gives.id _).tl.tl.hd (Gives.id _).tl.hd) h1
    have e2 := Does.cons (Gives.id (θ := θ) (.cons (foldB step).code (.cons σ (listT (x :: xs))))).hd
      (Does.cons e1 (Gives.id (.cons (foldB step).code (.cons σ (listT (x :: xs))))).tl.tl.tl)
    have e3 := Does.runW (R := fun o => foldW f xs o.tl.hd) (e := (xs.map fun x => d x + 30).sum + 10)
      (Gives.id (θ := θ) (.cons (foldB step).code (.cons σ (listT (x :: xs))))).hd e2 (by
      intro q hq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_flatMap,
        List.map_cons, List.map_nil, List.mem_singleton] at hq
      obtain ⟨q1, ⟨q2, hq2, rfl⟩, rfl⟩ := hq
      show Does θ (Fm.ofTree (foldB step).code) (.cons (foldB step).code (.cons q2.2 (listT xs))) _ _
      rw [Fm.ofTree_code]
      exact ih (fun y ys σ hy => h y ys σ (List.mem_cons_of_mem _ hy)) (h2 q2 hq2))
    refine ((Does.ite_true (Gives.id _).tl.tl (by simp [listT]) e3).congr ?_ fun φ => ?_).mono ?_
    · intro p hp
      obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_flatMap,
        List.map_cons, List.map_nil, List.mem_singleton] at hq
      obtain ⟨q1, ⟨q2, hq2, rfl⟩, rfl⟩ := hq
      exact ⟨_, mem_bindW_of hq2 hr, h3.symm⟩
    · rw [foldW, wsum_bindW, wsum_bindW]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      simp only [wsum, List.map_map, one_mul, mul_one, flatMap_single, Function.comp_def, hd_cons, tl_cons]
    · simp only [List.map_cons, List.sum_cons]
      omega
theorem foldF_does {step s l : Fm} {x σ : Tree} {cs cl : ℕ} {f : Tree → Tree → List (A × Tree)}
    {Inv : List Tree → Tree → Prop} {d : Tree → ℕ} {xs : List Tree} (hs : Gives θ s x σ cs)
    (hl : Gives θ l x (listT xs) cl) (h : ∀ x ys σ, x ∈ xs → Inv (x :: ys) σ →
      Does θ step (.cons x σ) (f x σ) (d x) ∧ ∀ q ∈ f x σ, Inv ys q.2) (hσ : Inv xs σ) :
    Does θ (foldF step s l) x (foldW f xs σ) (cs + cl + (xs.map fun x => d x + 30).sum + 20) := by
  have h1 := Gives.cons (Gives.quote (θ := θ) (foldB step).code x) (Gives.cons hs hl)
  have h2 := Does.app (p := (foldB step).code) (R := fun _ => foldW f xs σ) h1 (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [Fm.ofTree_code]
    exact foldB_does h hσ)
  refine (h2.congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
    exact ⟨r, hr, h3.symm⟩
  · rw [wsum_bindW]
    simp [wsum]
theorem foldW_det (g : Tree → Tree → Tree) (xs : List Tree) (σ : Tree) :
    foldW (A := A) (fun x σ => [(1, g x σ)]) xs σ = [(1, xs.foldl (fun σ x => g x σ) σ)] := by
  induction xs generalizing σ with
  | nil => rfl
  | cons x xs ih => simp [foldW, bindW, ih]
theorem foldF_gives {step s l : Fm} {x σ : Tree} {cs cl : ℕ} {g : Tree → Tree → Tree}
    {Inv : List Tree → Tree → Prop} {d : Tree → ℕ} {xs : List Tree} (hs : Gives θ s x σ cs)
    (hl : Gives θ l x (listT xs) cl) (h : ∀ x ys σ, x ∈ xs → Inv (x :: ys) σ →
      Gives θ step (.cons x σ) (g x σ) (d x) ∧ Inv ys (g x σ)) (hσ : Inv xs σ) :
    Gives θ (foldF step s l) x (xs.foldl (fun σ x => g x σ) σ) (cs + cl + (xs.map fun x => d x + 30).sum + 20) := by
  have := foldF_does (f := fun x σ => [(1, g x σ)]) hs hl (fun x ys σ hx hσ => by
    obtain ⟨h1, h2⟩ := h x ys σ hx hσ
    refine ⟨h1, fun q hq => ?_⟩
    rw [List.mem_singleton] at hq
    subst hq
    exact h2) hσ
  rwa [foldW_det] at this
theorem foldl_rev (xs : List Tree) (ys : List Tree) :
    xs.foldl (fun σ x => Tree.cons x σ) (listT ys) = listT (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, show Tree.cons x (listT ys) = listT (x :: ys) from rfl, ih]
    simp
theorem rev_gives {s l : Fm} {x : Tree} {cs cl : ℕ} {xs ys : List Tree} (hs : Gives θ s x (listT ys) cs)
    (hl : Gives θ l x (listT xs) cl) :
    Gives θ (foldF .id s l) x (listT (xs.reverse ++ ys)) (cs + cl + xs.length * 31 + 20) := by
  have := foldF_gives (step := .id) (g := fun x σ => .cons x σ) (Inv := fun _ _ => True) (d := fun _ => 1) hs hl
    (fun x _ σ _ _ => ⟨Gives.id _, trivial⟩) trivial
  rw [foldl_rev] at this
  simpa using this
def appF (a b : Fm) : Fm := foldF .id b (foldF .id (.quote .nil) a)
theorem appF_gives {a b : Fm} {x : Tree} {ca cb : ℕ} {xs ys : List Tree} (ha : Gives θ a x (listT xs) ca)
    (hb : Gives θ b x (listT ys) cb) :
    Gives θ (appF a b) x (listT (xs ++ ys)) (ca + cb + xs.length * 62 + 41) := by
  have h1 := rev_gives (Gives.quote (θ := θ) (listT []) x) ha
  rw [List.append_nil] at h1
  have h2 := rev_gives hb h1
  rw [List.reverse_reverse, List.length_reverse] at h2
  exact h2.mono (by omega)
end Fold
section Map
def mapB (step : Fm) : Fm := .ite (.tl (.tl .id))
  (.cons (lett (.cons (.hd (.tl .id)) (.hd (.tl (.tl .id)))) step)
    (.run (.hd .id) (.cons (.hd .id) (.cons (.hd (.tl .id)) (.tl (.tl (.tl .id))))))) (.quote .nil)
def mapF (step e l : Fm) : Fm := app (mapB step).code (.cons (.quote (mapB step).code) (.cons e l))
theorem mapB_gives {step : Fm} {e : Tree} {g : Tree → Tree} {d : Tree → ℕ} {xs : List Tree}
    (h : ∀ x ∈ xs, Gives θ step (.cons e x) (g x) (d x)) :
    Gives θ (mapB step) (.cons (mapB step).code (.cons e (listT xs))) (listT (xs.map g))
      ((xs.map fun x => d x + 40).sum + 10) := by
  induction xs with
  | nil => exact ((Gives.id _).tl.tl.ite_false (Gives.quote _ _)).mono (by simp)
  | cons x xs ih =>
    have e1 : Gives θ (lett (.cons (.hd (.tl .id)) (.hd (.tl (.tl .id)))) step)
        (.cons (mapB step).code (.cons e (listT (x :: xs)))) (g x) (8 + d x + 2) :=
      Gives.lett (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.hd) (h x List.mem_cons_self)
    have ih' : Gives θ (Fm.ofTree (mapB step).code) (.cons (mapB step).code (.cons e (listT xs))) (listT (xs.map g))
        ((xs.map fun x => d x + 40).sum + 10) := by
      rw [Fm.ofTree_code]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e2 := Gives.run (Gives.id (θ := θ) (.cons (mapB step).code (.cons e (listT (x :: xs))))).hd
      (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.tl)) ih'
    refine (Gives.ite_true (Gives.id _).tl.tl (by simp [listT]) (Gives.cons e1 e2)).mono ?_
    simp only [List.map_cons, List.sum_cons]
    omega
theorem mapF_gives {step ef l : Fm} {x e : Tree} {ce cl : ℕ} {g : Tree → Tree} {d : Tree → ℕ} {xs : List Tree}
    (he : Gives θ ef x e ce) (hl : Gives θ l x (listT xs) cl) (h : ∀ x ∈ xs, Gives θ step (.cons e x) (g x) (d x)) :
    Gives θ (mapF step ef l) x (listT (xs.map g)) (ce + cl + (xs.map fun x => d x + 40).sum + 20) := by
  refine (Gives.app (p := (mapB step).code) (Gives.cons (Gives.quote _ _) (Gives.cons he hl)) (by
    rw [Fm.ofTree_code]
    exact mapB_gives h)).mono (by omega)
end Map
section Eq
def eqB : Fm := .ite (.hd (.tl .id))
  (.ite (.tl (.tl .id))
    (.ite (.run (.hd .id) (.cons (.hd .id) (.cons (.hd (.hd (.tl .id))) (.hd (.tl (.tl .id))))))
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.tl (.tl (.tl .id))))))
      (.quote .nil))
    (.quote .nil))
  (.ite (.tl (.tl .id)) (.quote .nil) (.quote one))
def eqF (a b : Fm) : Fm := app eqB.code (.cons (.quote eqB.code) (.cons a b))
theorem eqB_gives (a b : Tree) : Gives θ eqB (.cons eqB.code (.cons a b)) (bit (decide (a = b))) (60 * a.size) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      refine ((Gives.id _).tl.hd.ite_false ((Gives.id _).tl.tl.ite_false (Gives.quote one _))).mono ?_
      simp [size]
    | cons b1 b2 =>
      refine ((Gives.id _).tl.hd.ite_false ((Gives.id _).tl.tl.ite_true (by simp) (Gives.quote .nil _))).mono ?_
      simp [size]
  | cons a1 a2 ih1 ih2 =>
    cases b with
    | nil =>
      refine ((Gives.id _).tl.hd.ite_true (by simp) ((Gives.id _).tl.tl.ite_false (Gives.quote .nil _))).mono ?_
      simp only [size]
      omega
    | cons b1 b2 =>
      have h1 : Gives θ (Fm.ofTree eqB.code) (.cons eqB.code (.cons a1 b1)) (bit (decide (a1 = b1))) (60 * a1.size) := by
        rw [Fm.ofTree_code]; exact ih1 b1
      have h2 : Gives θ (Fm.ofTree eqB.code) (.cons eqB.code (.cons a2 b2)) (bit (decide (a2 = b2))) (60 * a2.size) := by
        rw [Fm.ofTree_code]; exact ih2 b2
      have r1 := Gives.run (Gives.id (θ := θ) (.cons eqB.code (.cons (.cons a1 a2) (.cons b1 b2)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.hd (Gives.id _).tl.tl.hd)) h1
      have r2 := Gives.run (Gives.id (θ := θ) (.cons eqB.code (.cons (.cons a1 a2) (.cons b1 b2)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl.tl)) h2
      by_cases hab : a1 = b1
      · have hb : bit (decide (a1 = b1)) ≠ .nil := by simp [hab, bit, one]
        have e : decide (Tree.cons a1 a2 = Tree.cons b1 b2) = decide (a2 = b2) := by simp [hab]
        rw [e]
        refine ((Gives.id _).tl.hd.ite_true (by simp) ((Gives.id _).tl.tl.ite_true (by simp)
          (Gives.ite_true r1 hb r2))).mono ?_
        simp only [size]
        omega
      · have hb : bit (decide (a1 = b1)) = .nil := by simp [hab, bit]
        rw [hb] at r1
        have e : bit (decide (Tree.cons a1 a2 = Tree.cons b1 b2)) = .nil := by simp [hab, bit]
        rw [e]
        refine ((Gives.id _).tl.hd.ite_true (by simp) ((Gives.id _).tl.tl.ite_true (by simp)
          (Gives.ite_false r1 (Gives.quote .nil _)))).mono ?_
        simp only [size]
        omega
theorem eqF_gives {a b : Fm} {x u v : Tree} {ca cb : ℕ} (ha : Gives θ a x u ca) (hb : Gives θ b x v cb) :
    Gives θ (eqF a b) x (bit (decide (u = v))) (ca + cb + 60 * u.size + 10) := by
  refine (Gives.app (p := eqB.code) (Gives.cons (Gives.quote _ _) (Gives.cons ha hb)) (by
    rw [Fm.ofTree_code]
    exact eqB_gives u v)).mono (by omega)
end Eq
section Choice
def pickB : Fm := .ite (.tl .id)
  (.ite .guess (.hd (.tl .id)) (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id))))) .fail
def pickF (l : Fm) : Fm := app pickB.code (.cons (.quote pickB.code) l)
theorem pickB_does (xs : List Tree) :
    Does θ pickB (.cons pickB.code (listT xs)) (xs.map fun x => (1, x)) (20 * xs.length + 10) := by
  induction xs with
  | nil => exact (Does.ite_false (Gives.id _).tl (Does.fail _)).mono (by simp)
  | cons x xs ih =>
    have ih' : Does θ (Fm.ofTree pickB.code) (.cons pickB.code (listT xs)) (xs.map fun x => (1, x)) (20 * xs.length + 10) := by
      rw [Fm.ofTree_code]; exact ih
    have r := Does.run (Gives.id (θ := θ) (.cons pickB.code (listT (x :: xs)))).hd
      (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl) ih'
    refine (Does.ite_true (Gives.id _).tl (by simp [listT]) (Does.either (Gives.id _).tl.hd r)).mono ?_
    simp only [List.length_cons]
    omega
theorem pickF_does {l : Fm} {x : Tree} {cl : ℕ} {xs : List Tree} (hl : Gives θ l x (listT xs) cl) :
    Does θ (pickF l) x (xs.map fun x => (1, x)) (cl + 20 * xs.length + 20) := by
  have h1 := Gives.cons (Gives.quote (θ := θ) pickB.code x) hl
  have h2 := Does.app (p := pickB.code) (R := fun _ => xs.map fun x => ((1 : A), x)) h1 (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [Fm.ofTree_code]
    exact pickB_does xs)
  refine (h2.congr ?_ fun φ => ?_).mono (by omega)
  · intro p hp
    obtain ⟨q, hq, r, hr, h3, h4⟩ := mem_bindW hp
    exact ⟨r, hr, h3.symm⟩
  · rw [wsum_bindW]
    simp [wsum]
end Choice
section Tries
def tget : List Bool → Tree → Tree
  | [], t => t.hd
  | true :: p, t => tget p t.tl.tl
  | false :: p, t => tget p t.tl.hd
def tset : List Bool → Tree → Tree → Tree
  | [], v, t => .cons v t.tl
  | true :: p, v, t => .cons t.hd (.cons t.tl.hd (tset p v t.tl.tl))
  | false :: p, v, t => .cons t.hd (.cons (tset p v t.tl.hd) t.tl.tl)
theorem tget_nil (p : List Bool) : tget p .nil = .nil := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih
theorem tget_tset (p p' : List Bool) (v t : Tree) : tget p (tset p' v t) = if p = p' then v else tget p t := by
  induction p' generalizing p t with
  | nil =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> simp [tset, tget]
  | cons b' p' ih =>
    cases p with
    | nil => cases b' <;> simp [tset, tget]
    | cons b p =>
      cases b <;> cases b' <;> simp [tset, tget, ih]
def getB : Fm := .ite (.hd (.tl .id))
  (.ite (.hd (.hd (.tl .id)))
    (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.tl (.tl (.tl (.tl .id)))))))
    (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.hd (.tl (.tl (.tl .id))))))))
  (.hd (.tl (.tl .id)))
def getF (p t : Fm) : Fm := app getB.code (.cons (.quote getB.code) (.cons p t))
theorem getB_gives (p : Tree) (t : Tree) :
    Gives θ getB (.cons getB.code (.cons p t)) (tget p.path t) (30 * p.len + 10) := by
  induction p generalizing t with
  | nil => exact ((Gives.id _).tl.hd.ite_false (Gives.id _).tl.tl.hd).mono (by simp [len])
  | cons a p _ ih =>
    by_cases ha : a = .nil
    · subst ha
      have h1 : Gives θ (Fm.ofTree getB.code) (.cons getB.code (.cons p t.tl.hd)) (tget p.path t.tl.hd)
          (30 * p.len + 10) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons getB.code (.cons (.cons .nil p) t))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl.tl.hd)) h1
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_false (Gives.id _).tl.hd.hd r)).mono ?_
      simp only [len]
      omega
    · have h1 : Gives θ (Fm.ofTree getB.code) (.cons getB.code (.cons p t.tl.tl)) (tget p.path t.tl.tl)
          (30 * p.len + 10) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons getB.code (.cons (.cons a p) t))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl.tl.tl)) h1
      have e : tget (Tree.cons a p).path t = tget p.path t.tl.tl := by simp [path, ha, tget]
      rw [e]
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_true (Gives.id _).tl.hd.hd (by simpa using ha) r)).mono ?_
      simp only [len]
      omega
theorem getF_gives {pf tf : Fm} {x p t : Tree} {cp ct : ℕ} (hp : Gives θ pf x p cp) (ht : Gives θ tf x t ct) :
    Gives θ (getF pf tf) x (tget p.path t) (cp + ct + 30 * p.len + 20) := by
  refine (Gives.app (p := getB.code) (Gives.cons (Gives.quote _ _) (Gives.cons hp ht)) (by
    rw [Fm.ofTree_code]
    exact getB_gives p t)).mono (by omega)
def setB : Fm := .ite (.hd (.tl .id))
  (.ite (.hd (.hd (.tl .id)))
    (.cons (.hd (.tl (.tl (.tl .id)))) (.cons (.hd (.tl (.tl (.tl (.tl .id)))))
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.cons (.hd (.tl (.tl .id)))
        (.tl (.tl (.tl (.tl (.tl .id)))))))))))
    (.cons (.hd (.tl (.tl (.tl .id)))) (.cons
      (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.cons (.hd (.tl (.tl .id)))
        (.hd (.tl (.tl (.tl (.tl .id)))))))))
      (.tl (.tl (.tl (.tl (.tl .id))))))))
  (.cons (.hd (.tl (.tl .id))) (.tl (.tl (.tl (.tl .id)))))
def setF (p v t : Fm) : Fm := app setB.code (.cons (.quote setB.code) (.cons p (.cons v t)))
theorem setB_gives (p v t : Tree) :
    Gives θ setB (.cons setB.code (.cons p (.cons v t))) (tset p.path v t) (60 * p.len + 20) := by
  induction p generalizing t with
  | nil =>
    exact ((Gives.id _).tl.hd.ite_false (Gives.cons (Gives.id _).tl.tl.hd (Gives.id _).tl.tl.tl.tl)).mono (by simp [len])
  | cons a p _ ih =>
    by_cases ha : a = .nil
    · subst ha
      have h1 : Gives θ (Fm.ofTree setB.code) (.cons setB.code (.cons p (.cons v t.tl.hd))) (tset p.path v t.tl.hd)
          (60 * p.len + 20) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons setB.code (.cons (.cons .nil p) (.cons v t)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.cons (Gives.id _).tl.tl.hd
          (Gives.id _).tl.tl.tl.tl.hd))) h1
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_false (Gives.id _).tl.hd.hd
        (Gives.cons (Gives.id _).tl.tl.tl.hd (Gives.cons r (Gives.id _).tl.tl.tl.tl.tl)))).mono ?_
      simp only [len]
      omega
    · have h1 : Gives θ (Fm.ofTree setB.code) (.cons setB.code (.cons p (.cons v t.tl.tl))) (tset p.path v t.tl.tl)
          (60 * p.len + 20) := by rw [Fm.ofTree_code]; exact ih _
      have r := Gives.run (Gives.id (θ := θ) (.cons setB.code (.cons (.cons a p) (.cons v t)))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.cons (Gives.id _).tl.tl.hd
          (Gives.id _).tl.tl.tl.tl.tl))) h1
      have e : tset (Tree.cons a p).path v t = .cons t.hd (.cons t.tl.hd (tset p.path v t.tl.tl)) := by
        simp [path, ha, tset]
      rw [e]
      refine (Gives.ite_true (Gives.id _).tl.hd (by simp) (Gives.ite_true (Gives.id _).tl.hd.hd (by simpa using ha)
        (Gives.cons (Gives.id _).tl.tl.tl.hd (Gives.cons (Gives.id _).tl.tl.tl.tl.hd r)))).mono ?_
      simp only [len]
      omega
theorem setF_gives {pf vf tf : Fm} {x p v t : Tree} {cp cv ct : ℕ} (hp : Gives θ pf x p cp) (hv : Gives θ vf x v cv)
    (ht : Gives θ tf x t ct) : Gives θ (setF pf vf tf) x (tset p.path v t) (cp + cv + ct + 60 * p.len + 30) := by
  refine (Gives.app (p := setB.code) (Gives.cons (Gives.quote _ _) (Gives.cons hp (Gives.cons hv ht))) (by
    rw [Fm.ofTree_code]
    exact setB_gives p v t)).mono (by omega)
end Tries
section Weights
inductive WE where
  | zero
  | one
  | nm (p : List Bool)
  | add (a b : WE)
  | mul (a b : WE)
def WE.val (θ : List Bool → A) : WE → A
  | zero => 0
  | one => 1
  | nm p => θ p
  | add a b => a.val θ + b.val θ
  | mul a b => a.val θ * b.val θ
def WE.fm : WE → Fm
  | zero => .fail
  | one => .quote .nil
  | nm p => .theta (.quote (ofBits p))
  | add a b => .ite .guess a.fm b.fm
  | mul a b => lett a.fm (lett b.fm (.quote .nil))
def WE.cost : WE → ℕ
  | zero => 1
  | one => 1
  | nm _ => 2
  | add a b => max a.cost b.cost + 2
  | mul a b => a.cost + b.cost + 10
theorem WE.does (e : WE) (x : Tree) : Does θ e.fm x [(e.val θ, .nil)] e.cost := by
  induction e generalizing x with
  | zero =>
    refine ((Does.fail x).congr (by simp) fun φ => ?_).mono (Nat.zero_le _)
    simp [WE.val]
  | one => exact Gives.quote .nil x
  | nm p =>
    have := Does.theta (Gives.quote (θ := θ) (ofBits p) x)
    rwa [path_ofBits] at this
  | add a b iha ihb =>
    refine (Does.either (iha x) (ihb x)).congr ?_ fun φ => ?_
    · intro q hq
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl
    · simp [WE.val, add_mul]
  | mul a b iha ihb =>
    have h1 := Does.lett (R := fun _ => [(b.val θ, .nil)]) (G := lett b.fm (.quote .nil)) (iha x)
      (d := b.cost + 1 + 2) (by
        intro q hq
        have := Does.lett (R := fun _ => [((1 : A), Tree.nil)]) (G := .quote .nil) (ihb q.2) (d := 1)
          fun p _ => Gives.quote .nil p.2
        simpa [bindW] using this)
    refine (h1.congr ?_ fun φ => ?_).mono ?_
    · intro q hq
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [bindW, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        List.mem_singleton] at hq
      subst hq
      rfl
    · simp [bindW, WE.val]
    · simp only [WE.cost]
      omega
theorem WE.exists_of_adjoin {p₀ : List Bool} (h : θ p₀ = -1) {a : A} (ha : a ∈ Subring.closure (Set.range θ)) :
    ∃ e : WE, e.val θ = a := by
  induction ha using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨.nm p, rfl⟩
  | zero => exact ⟨.zero, rfl⟩
  | one => exact ⟨.one, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨f, rfl⟩ := hy
    exact ⟨.add e f, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨f, rfl⟩ := hy
    exact ⟨.mul e f, rfl⟩
  | neg x _ hx =>
    obtain ⟨e, rfl⟩ := hx
    exact ⟨.mul (.nm p₀) e, by simp [WE.val, h]⟩
end Weights
end NS1
end

-- NS1.Util
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
section Word
def wordT (t0 t1 : Tree) : Tree → List Tree
  | .nil => [t0]
  | .cons a b => t1 :: (wordT t0 t1 a ++ wordT t0 t1 b)
theorem length_wordT (t0 t1 z : Tree) : (wordT t0 t1 z).length = z.size := by
  induction z with
  | nil => rfl
  | cons a b iha ihb =>
    simp only [wordT, List.length_cons, List.length_append, iha, ihb, Tree.size]
def wordB (t0 t1 : Tree) : Fm := .ite (.hd (.tl .id))
  (.cons (.quote t1) (.run (.hd .id) (.cons (.hd .id) (.cons (.hd (.hd (.tl .id)))
    (.run (.hd .id) (.cons (.hd .id) (.cons (.tl (.hd (.tl .id))) (.tl (.tl .id)))))))))
  (.cons (.quote t0) (.tl (.tl .id)))
def wordF (t0 t1 : Tree) (z : Fm) : Fm :=
  app (wordB t0 t1).code (.cons (.quote (wordB t0 t1).code) (.cons z (.quote .nil)))
theorem wordB_gives (t0 t1 z : Tree) (acc : List Tree) :
    Gives θ (wordB t0 t1) (.cons (wordB t0 t1).code (.cons z (listT acc))) (listT (wordT t0 t1 z ++ acc))
      (60 * z.size) := by
  induction z generalizing acc with
  | nil =>
    refine ((Gives.id _).tl.hd.ite_false (Gives.cons (Gives.quote t0 _) (Gives.id _).tl.tl)).mono ?_
    simp [Tree.size]
  | cons a b iha ihb =>
    have hb : Gives θ (Fm.ofTree (wordB t0 t1).code) (.cons (wordB t0 t1).code (.cons b (listT acc)))
        (listT (wordT t0 t1 b ++ acc)) (60 * b.size) := by rw [Fm.ofTree_code]; exact ihb acc
    have ha : Gives θ (Fm.ofTree (wordB t0 t1).code) (.cons (wordB t0 t1).code (.cons a (listT (wordT t0 t1 b ++ acc))))
        (listT (wordT t0 t1 a ++ (wordT t0 t1 b ++ acc))) (60 * a.size) := by rw [Fm.ofTree_code]; exact iha _
    have r1 := Gives.run (Gives.id (θ := θ) (.cons (wordB t0 t1).code (.cons (.cons a b) (listT acc)))).hd
      (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.tl (Gives.id _).tl.tl)) hb
    have r2 := Gives.run (Gives.id (θ := θ) (.cons (wordB t0 t1).code (.cons (.cons a b) (listT acc)))).hd
      (Gives.cons (Gives.id _).hd (Gives.cons (Gives.id _).tl.hd.hd r1)) ha
    have h := Gives.ite_true (H := .cons (.quote t0) (.tl (.tl .id)))
      (Gives.id (θ := θ) (.cons (wordB t0 t1).code (.cons (.cons a b) (listT acc)))).tl.hd (by simp)
      (Gives.cons (Gives.quote t1 _) r2)
    rw [wordT, List.cons_append, List.append_assoc]
    refine Gives.mono h ?_
    simp only [Tree.size]
    omega
theorem wordF_gives {t0 t1 : Tree} {zf : Fm} {x z : Tree} {cz : ℕ} (hz : Gives θ zf x z cz) :
    Gives θ (wordF t0 t1 zf) x (listT (wordT t0 t1 z)) (cz + 60 * z.size + 10) := by
  have h := wordB_gives (θ := θ) t0 t1 z []
  rw [List.append_nil] at h
  refine (Gives.app (p := (wordB t0 t1).code) (Gives.cons (Gives.quote _ _) (Gives.cons hz (Gives.quote (listT []) _)))
    (by rw [Fm.ofTree_code]; exact h)).mono (by omega)
end Word
section Take
def nzB : Fm := .ite (.tl .id) (.ite (.hd (.tl .id)) (.quote one) (.run (.hd .id) (.cons (.hd .id) (.tl (.tl .id)))))
  (.quote .nil)
theorem nzB_gives (w : List Bool) :
    Gives θ nzB (.cons nzB.code (ofBits w)) (bit (decide (KT.val w ≠ 0))) (20 * w.length + 10) := by
  induction w with
  | nil => exact ((Gives.id _).tl.ite_false (Gives.quote .nil _)).mono (by simp)
  | cons b w ih =>
    cases b with
    | true =>
      have e : bit (decide (KT.val (true :: w) ≠ 0)) = one := by
        have : KT.val (true :: w) ≠ 0 := by simp [KT.val]
        simp [this, bit]
      rw [e]
      refine ((Gives.id _).tl.ite_true (by simp [ofBits]) ((Gives.id _).tl.hd.ite_true (by simp [ofBits, bit, one])
        (Gives.quote one _))).mono ?_
      simp only [List.length_cons]
      omega
    | false =>
      have ih' : Gives θ (Fm.ofTree nzB.code) (.cons nzB.code (ofBits w)) (bit (decide (KT.val w ≠ 0)))
          (20 * w.length + 10) := by rw [Fm.ofTree_code]; exact ih
      have r := Gives.run (Gives.id (θ := θ) (.cons nzB.code (ofBits (false :: w)))).hd
        (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl) ih'
      have e : decide (KT.val (false :: w) ≠ 0) = decide (KT.val w ≠ 0) := by
        simp [KT.val]
      rw [e]
      refine ((Gives.id _).tl.ite_true (by simp [ofBits]) ((Gives.id _).tl.hd.ite_false r)).mono ?_
      simp only [List.length_cons]
      omega
def takeB : Fm := .ite (.tl (.tl (.tl .id)))
  (.ite (app nzB.code (.cons (.quote nzB.code) (.hd (.tl .id))))
    (.run (.hd .id) (.cons (.hd .id) (.cons (app DW.code (.cons (.quote DW.code) (.hd (.tl .id))))
      (.cons (.cons (.hd (.tl (.tl (.tl .id)))) (.hd (.tl (.tl .id)))) (.tl (.tl (.tl (.tl .id))))))))
    (.tl (.tl .id)))
  (.tl (.tl .id))
theorem takeB_gives (w : List Bool) (acc l : List Tree) :
    Gives θ takeB (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT l))))
      (.cons (listT ((l.take (KT.val w)).reverse ++ acc)) (listT (l.drop (KT.val w))))
      (((l.take (KT.val w)).length + 1) * (60 * w.length + 100)) := by
  induction l generalizing w acc with
  | nil =>
    have h : Gives θ takeB (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT []))))
        (.cons (listT acc) (listT [])) 20 := (Gives.ite_false (Gives.id _).tl.tl.tl (Gives.id _).tl.tl).mono (by norm_num)
    rw [List.take_nil, List.drop_nil, List.reverse_nil, List.nil_append]
    refine h.mono ?_
    simp only [List.length_nil, zero_add, one_mul]
    omega
  | cons a l ih =>
    have hnz := Gives.app (p := nzB.code) (Gives.cons (Gives.quote (θ := θ) nzB.code
      (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT (a :: l)))))) (Gives.id _).tl.hd)
      (o' := bit (decide (KT.val w ≠ 0))) (d := 20 * w.length + 10) (by rw [Fm.ofTree_code]; exact nzB_gives w)
    rcases decw_val w with ⟨h1, h2⟩ | ⟨w', h1, h2⟩
    · have e : bit (decide (KT.val w ≠ 0)) = .nil := by simp [h2, bit]
      rw [e] at hnz
      have h : Gives θ takeB (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT (a :: l)))))
          (.cons (listT acc) (listT (a :: l))) _ :=
        Gives.ite_true (Gives.id _).tl.tl.tl (by simp [listT]) (Gives.ite_false hnz (Gives.id _).tl.tl)
      rw [h2, List.take_zero, List.drop_zero, List.reverse_nil, List.nil_append]
      refine h.mono ?_
      simp only [List.length_nil, zero_add, one_mul]
      omega
    · have e : bit (decide (KT.val w ≠ 0)) ≠ .nil := by
        have : KT.val w ≠ 0 := by omega
        simp [this, bit, one]
      obtain ⟨k, hk, hdw⟩ := DW_some (θ := θ) h1
      have hd : Gives θ (app DW.code (.cons (.quote DW.code) (.hd (.tl .id))))
          (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT (a :: l))))) (ofBits w') (1 + 3 + 1 + 20 * w.length + 2) :=
        Gives.app (p := DW.code) (Gives.cons (Gives.quote DW.code _) (Gives.id _).tl.hd) (by
          rw [Fm.ofTree_code]
          exact (Does.of_dt hdw).mono hk)
      have hl : w'.length = w.length := length_decw h1
      have ih' : Gives θ (Fm.ofTree takeB.code) (.cons takeB.code (.cons (ofBits w') (.cons (listT (a :: acc)) (listT l))))
          (.cons (listT ((l.take (KT.val w')).reverse ++ (a :: acc))) (listT (l.drop (KT.val w'))))
          (((l.take (KT.val w')).length + 1) * (60 * w.length + 100)) := by
        rw [Fm.ofTree_code, ← hl]
        exact ih w' (a :: acc)
      have r := Gives.run (Gives.id (θ := θ) (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT (a :: l)))))).hd
        (Gives.cons (Gives.id _).hd (Gives.cons hd (Gives.cons (Gives.cons (Gives.id _).tl.tl.tl.hd (Gives.id _).tl.tl.hd)
          (Gives.id _).tl.tl.tl.tl))) ih'
      have := ((Gives.id (θ := θ) (.cons takeB.code (.cons (ofBits w) (.cons (listT acc) (listT (a :: l)))))).tl.tl.tl.ite_true
        (H := .tl (.tl .id)) (by simp [listT]) (hnz.ite_true (H := .tl (.tl .id)) e r))
      rw [h2, List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      refine this.mono ?_
      simp only [List.length_cons]
      nlinarith
end Take
section Picks
end Picks
end NS1
end

-- Nc.Acc.CompK
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
def KV (θ : List Bool → A) (κ : List Bool → R) (S : Set (List Bool)) (F : Fm) (x : Tree) (w : R) (c : ℕ) : Prop :=
  ∃ l, Ev θ F x l ∧ (∀ r ∈ l, r.cost ≤ c ∧ ∀ p ∈ r.bill, p ∈ S) ∧ val κ l = w
theorem wt_mul (κ : List Bool → R) {r s u : Run A} (h1 : u.th = r.th * s.th) (h2 : u.bill = r.bill ++ s.bill) :
    wt κ u = wt κ r * wt κ s := by
  rw [wt, wt, wt, h1, h2, map_mul, List.map_append, List.prod_append]
  ring
namespace KV
variable {κ : List Bool → R} {S : Set (List Bool)} {F G H : Fm} {x : Tree} {w w' : R} {c d : ℕ}
theorem mono (h : KV θ κ S F x w c) (hc : c ≤ d) : KV θ κ S F x w d := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, fun r hr => ⟨(h2 r hr).1.trans hc, (h2 r hr).2⟩, h3⟩
theorem congr (h : KV θ κ S F x w c) (hw : w = w') : KV θ κ S F x w' c := hw ▸ h
theorem hl (h : KV θ κ S F x w c) : Hl θ F x := by
  obtain ⟨l, h1, -⟩ := h
  exact h1.hl
theorem evl (h : KV θ κ S F x w c) : (∀ r ∈ NS1.evl θ F x, r.cost ≤ c ∧ ∀ p ∈ r.bill, p ∈ S) ∧
    val κ (NS1.evl θ F x) = w := by
  obtain ⟨l, h1, h2, h3⟩ := h
  rw [h1.evl]
  exact ⟨h2, h3⟩
theorem of_does {Q : List (A × Tree)} (h : Does θ F x Q c) :
    KV θ κ S F x (algebraMap A R (Q.map Prod.fst).sum) c := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l, h1, fun r hr => ⟨(h2 r hr).2.1, ?_⟩, ?_⟩
  · rw [(h2 r hr).1]
    simp
  · rw [val_plain fun r hr => (h2 r hr).1, pval]
    have := h3 fun _ => 1
    simp only [mul_one, wsum] at this
    rw [this]
theorem of_gives {o : Tree} (h : Gives θ F x o c) : KV θ κ S F x 1 c := (of_does h).congr (by simp)
theorem fail (x : Tree) : KV θ κ S .fail x 0 0 := ⟨[], .fail x, by simp, by simp [val]⟩
theorem mul {o : Tree} (h : Gives θ F x o c) (ho : o.path ∈ S) : KV θ κ S (.mul F) x (κ o.path) (c + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := h
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.mul e1, ?_, ?_⟩
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨r, hr, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    refine ⟨by simpa using a2, fun p hp => ?_⟩
    rw [a1, List.nil_append, List.mem_singleton] at hp
    rw [hp, hout r hr]
    exact ho
  · have h1 : (l.map fun r : Run A => (⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩ : Run A)).map (wt κ) =
        l.map fun r => algebraMap A R r.th * κ o.path := by
      rw [List.map_map]
      refine List.map_congr_left fun r hr => ?_
      simp [wt, (e2 r hr).1, hout r hr]
    rw [val, h1, List.sum_map_mul_right]
    have h2 := e3 fun _ => 1
    simp only [mul_one, wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    have h3 : (l.map fun r => algebraMap A R r.th).sum = 1 := by
      have h4 := congrArg (algebraMap A R) h2
      rw [map_list_sum, List.map_map, map_one] at h4
      exact h4
    rw [h3, one_mul]
theorem cons (hF : KV θ κ S F x w c) (hG : KV θ κ S G x w' d) : KV θ κ S (.cons F G) x (w * w') (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  refine ⟨_, Ev.cons e1 f1, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    refine ⟨?_, fun p hp => ?_⟩
    · have h1 := (e2 r hr).1
      have h2 := (f2 s hs).1
      simp only [Run.tick, Run.seq]
      omega
    · simp only [Run.tick, Run.seq, List.mem_append] at hp
      exact hp.elim ((e2 r hr).2 p) ((f2 s hs).2 p)
  · rw [val, sum_flatMap_map]
    have h1 : ∀ r : Run A, ((l'.map fun s => (r.seq s).tick (.cons r.out s.out)).map (wt κ)).sum = wt κ r * w' := by
      intro r
      rw [← f3, val, List.map_map, ← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun s _ => wt_mul κ rfl rfl
    simp only [h1]
    rw [List.sum_map_mul_right, ← e3]
    rfl
theorem ite_true {o : Tree} (hF : Gives θ F x o c) (ho : o ≠ .nil) (hG : KV θ κ S G x w d) :
    KV θ κ S (.ite F G H) x w (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have hout : ∀ r ∈ l, r.out = o := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r _ _ => f1) (fun r hr h => absurd ((hout r hr).symm.trans h) ho), ?_, ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2⟩ := f2 s hs
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Run.seq, Run.tick]
      omega
    · simp only [Run.tick, Run.seq, a1, List.nil_append] at hp
      exact b2 p hp
  · rw [val, sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map (wt κ)).sum = algebraMap A R r.th * w := by
      intro r hr
      rw [← f3, val, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rw [Function.comp_apply, wt_mul κ (r := r) (s := s) rfl rfl, wt, (e2 r hr).1]
      simp
    rw [List.map_congr_left h1, List.sum_map_mul_right]
    have h2 := e3 fun _ => 1
    simp only [mul_one, wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    have h4 := congrArg (algebraMap A R) h2
    rw [map_list_sum, List.map_map, map_one] at h4
    have h3 : (l.map fun r => algebraMap A R r.th).sum = 1 := h4
    rw [h3, one_mul]
theorem ite_false (hF : Gives θ F x .nil c) (hH : KV θ κ S H x w d) : KV θ κ S (.ite F G H) x w (c + d + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hH
  have hout : ∀ r ∈ l, r.out = .nil := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  refine ⟨_, Ev.ite (L := fun _ => l') e1 (fun r hr h => absurd (hout r hr) h) (fun r _ _ => f1), ?_, ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, rfl⟩ := hu
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2⟩ := f2 s hs
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Run.seq, Run.tick]
      omega
    · simp only [Run.tick, Run.seq, a1, List.nil_append] at hp
      exact b2 p hp
  · rw [val, sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.map fun s => (r.seq s).tick s.out).map (wt κ)).sum = algebraMap A R r.th * w := by
      intro r hr
      rw [← f3, val, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rw [Function.comp_apply, wt_mul κ (r := r) (s := s) rfl rfl, wt, (e2 r hr).1]
      simp
    rw [List.map_congr_left h1, List.sum_map_mul_right]
    have h2 := e3 fun _ => 1
    simp only [mul_one, wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    have h4 := congrArg (algebraMap A R) h2
    rw [map_list_sum, List.map_map, map_one] at h4
    have h3 : (l.map fun r => algebraMap A R r.th).sum = 1 := h4
    rw [h3, one_mul]
theorem either (hG : KV θ κ S G x w c) (hH : KV θ κ S H x w' d) :
    KV θ κ S (.ite .guess G H) x (w + w') (max c d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hG
  obtain ⟨l', f1, f2, f3⟩ := hH
  refine ⟨_, Ev.ite (L := fun r => if r.out = .nil then l' else l) (Ev.guess x) (fun r _ h => by rw [if_neg h]; exact e1)
    (fun r _ h => by rw [if_pos h]; exact f1), ?_, ?_⟩
  · intro u hu
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, Run.det, Tree.one,
      if_true, reduceCtorEq, if_false] at hu
    rcases hu with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨a1, a2⟩ := f2 s hs
      refine ⟨?_, fun p hp => ?_⟩
      · simp only [Run.seq, Run.tick]
        omega
      · simp only [Run.seq, Run.tick, List.nil_append] at hp
        exact a2 p hp
    · obtain ⟨a1, a2⟩ := e2 s hs
      refine ⟨?_, fun p hp => ?_⟩
      · simp only [Run.seq, Run.tick]
        omega
      · simp only [Run.seq, Run.tick, List.nil_append] at hp
        exact a2 p hp
  · rw [← e3, ← f3, val, val, val, add_comm]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
      Run.det, Tree.one, if_true, reduceCtorEq, if_false]
    congr 1
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [wt, Run.seq, Run.tick]
    · congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [wt, Run.seq, Run.tick]
theorem app {p : Tree} {Q : List (A × Tree)} {ω : Tree → R} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, KV θ κ S (Fm.ofTree p) q.2 (ω q.2) d) :
    KV θ κ S (NS1.app p F) x (Q.map fun q => algebraMap A R q.1 * ω q.2).sum (c + d + 2) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  have hG' : ∀ s ∈ l, KV θ κ S (Fm.ofTree p) s.out (ω s.out) d := by
    intro s hs
    obtain ⟨-, -, q, hq, h⟩ := e2 s hs
    rw [← h]
    exact hG q hq
  refine ⟨_, Ev.app e1 fun s hs => (hG' s hs).hl, ?_, ?_⟩
  · intro u hu
    obtain ⟨s, hs, t, ht, h1, h2, h3, -⟩ := mem_app hu
    obtain ⟨a1, a2, -⟩ := e2 s hs
    obtain ⟨b1, b2⟩ := (hG' s hs).evl.1 t ht
    refine ⟨by omega, fun p hp => ?_⟩
    rw [h2, a1, List.nil_append] at hp
    exact b2 p hp
  · rw [val, sum_flatMap_map]
    have h1 : ∀ s ∈ l, (((NS1.evl θ (Fm.ofTree p) s.out).map fun t => ((Run.det 1 p).seq s).seq t |>.tick t.out).map
        (wt κ)).sum = algebraMap A R s.th * ω s.out := by
      intro s hs
      rw [← (hG' s hs).evl.2, val, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp [wt, Run.seq, Run.tick, Run.det, (e2 s hs).1, mul_assoc]
    rw [List.map_congr_left h1]
    have h2 : ∀ (L : List (Run A)) (P : List (A × Tree)),
        (∀ φ : Tree → A, (L.map fun r => r.th * φ r.out).sum = wsum P φ) →
        (L.map fun s => algebraMap A R s.th * ω s.out).sum = (P.map fun q => algebraMap A R q.1 * ω q.2).sum := by
      intro L P hLP
      classical
      let D : Finset Tree := (L.map Run.out).toFinset ∪ (P.map Prod.snd).toFinset
      have k1 : (L.map fun s => algebraMap A R s.th * ω s.out).sum =
          ∑ o ∈ D, algebraMap A R (L.map fun r => r.th * if r.out = o then 1 else 0).sum * ω o := by
        have : ∀ s ∈ L, algebraMap A R s.th * ω s.out =
            ∑ o ∈ D, algebraMap A R (s.th * if s.out = o then 1 else 0) * ω o := by
          intro s hs
          rw [Finset.sum_eq_single s.out]
          · simp
          · intro o _ ho
            rw [if_neg (Ne.symm ho), mul_zero, map_zero, zero_mul]
          · intro h
            exact absurd (Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem hs))) h
        rw [List.map_congr_left this]
        clear this
        have : ∀ L : List (Run A), (L.map fun s => ∑ o ∈ D, algebraMap A R (s.th * if s.out = o then 1 else 0) * ω o).sum =
            ∑ o ∈ D, algebraMap A R (L.map fun r => r.th * if r.out = o then 1 else 0).sum * ω o := by
          intro L
          induction L with
          | nil => simp
          | cons s L ih =>
            rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [List.map_cons, List.sum_cons, map_add, add_mul]
        exact this L
      have k2 : (P.map fun q => algebraMap A R q.1 * ω q.2).sum =
          ∑ o ∈ D, algebraMap A R (P.map fun q => q.1 * if q.2 = o then 1 else 0).sum * ω o := by
        have : ∀ q ∈ P, algebraMap A R q.1 * ω q.2 =
            ∑ o ∈ D, algebraMap A R (q.1 * if q.2 = o then 1 else 0) * ω o := by
          intro q hq
          rw [Finset.sum_eq_single q.2]
          · simp
          · intro o _ ho
            rw [if_neg (Ne.symm ho), mul_zero, map_zero, zero_mul]
          · intro h
            exact absurd (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hq))) h
        rw [List.map_congr_left this]
        clear this
        have : ∀ P : List (A × Tree), (P.map fun q => ∑ o ∈ D, algebraMap A R (q.1 * if q.2 = o then 1 else 0) * ω o).sum =
            ∑ o ∈ D, algebraMap A R (P.map fun q => q.1 * if q.2 = o then 1 else 0).sum * ω o := by
          intro P
          induction P with
          | nil => simp
          | cons s P ih =>
            rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [List.map_cons, List.sum_cons, map_add, add_mul]
        exact this P
      rw [k1, k2]
      refine Finset.sum_congr rfl fun o _ => ?_
      have := hLP fun t => if t = o then 1 else 0
      rw [this]
      rfl
    exact h2 l Q e3
theorem lett {Q : List (A × Tree)} {ω : Tree → R} (hF : Does θ F x Q c)
    (hG : ∀ q ∈ Q, KV θ κ S G q.2 (ω q.2) d) :
    KV θ κ S (NS1.lett F G) x (Q.map fun q => algebraMap A R q.1 * ω q.2).sum (c + d + 2) :=
  app (p := G.code) hF (by rw [Fm.ofTree_code]; exact hG)
theorem app_gives {p o : Tree} (hF : Gives θ F x o c) (hG : KV θ κ S (Fm.ofTree p) o w d) :
    KV θ κ S (NS1.app p F) x w (c + d + 2) :=
  (app (Q := [(1, o)]) (ω := fun _ => w) hF (by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact hG)).congr (by simp)
theorem run {p y : Tree} {e : ℕ} (hF : Gives θ F x p c) (hG : Gives θ G x y d)
    (h : KV θ κ S (Fm.ofTree p) y w e) : KV θ κ S (.run F G) x w (c + d + e + 1) := by
  obtain ⟨l, e1, e2, e3⟩ := hF
  obtain ⟨l', f1, f2, f3⟩ := hG
  have ho : ∀ r ∈ l, r.out = p := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := e2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  have ho' : ∀ r ∈ l', r.out = y := by
    intro r hr
    obtain ⟨-, -, q, hq, h⟩ := f2 r hr
    rw [List.mem_singleton] at hq
    subst hq
    exact h.symm
  have one : ∀ {L : List (Run A)} {o : Tree}, (∀ φ : Tree → A, (L.map fun r => r.th * φ r.out).sum = wsum [(1, o)] φ) →
      (L.map fun r => algebraMap A R r.th).sum = 1 := by
    intro L o hL
    have h2 := hL fun _ => 1
    simp only [mul_one, wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
    have h4 := congrArg (algebraMap A R) h2
    rw [map_list_sum, List.map_map, map_one] at h4
    exact h4
  refine ⟨_, Ev.run' e1 f1 fun r hr s hs => by rw [ho r hr, ho' s hs]; exact h.hl, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_flatMap, List.mem_map] at hu
    obtain ⟨r, hr, s, hs, t, ht, rfl⟩ := hu
    rw [ho r hr, ho' s hs] at ht
    obtain ⟨a1, a2, -⟩ := e2 r hr
    obtain ⟨b1, b2, -⟩ := f2 s hs
    obtain ⟨c1, c2⟩ := h.evl.1 t ht
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Run.seq, Run.tick]
      omega
    · simp only [Run.seq, Run.tick, a1, b1, List.nil_append] at hp
      exact c2 p hp
  · rw [val, sum_flatMap_map]
    have h1 : ∀ r ∈ l, ((l'.flatMap fun s => (NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
        ((r.seq s).seq t).tick t.out).map (wt κ)).sum = algebraMap A R r.th * w := by
      intro r hr
      rw [sum_flatMap_map]
      have h2 : ∀ s ∈ l', (((NS1.evl θ (Fm.ofTree r.out) s.out).map fun t =>
          ((r.seq s).seq t).tick t.out).map (wt κ)).sum = algebraMap A R s.th * (algebraMap A R r.th * w) := by
        intro s hs
        rw [ho r hr, ho' s hs, List.map_map, ← h.evl.2, val, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        simp only [Function.comp_apply, wt, Run.seq, Run.tick, (e2 r hr).1, (f2 s hs).1, List.nil_append, map_mul]
        ring
      rw [List.map_congr_left h2, List.sum_map_mul_right, one f3, one_mul]
    rw [List.map_congr_left h1, List.sum_map_mul_right, one e3, one_mul]
end KV
end NS1
end

-- Nc.Acc.Trie
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R]
namespace KT
def full : ℕ → (List Bool → R) → KT R
  | 0, f => leaf (f [])
  | n + 1, f => node (full n fun w => f (false :: w)) (full n fun w => f (true :: w))
theorem lk_full {n : ℕ} (f : List Bool → R) {w : List Bool} (h : w.length = n) : (full n f).lk (w ++ [false]) = f w := by
  induction n generalizing f w with
  | zero =>
    rw [List.length_eq_zero_iff] at h
    subst h
    rfl
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons, Nat.add_right_cancel_iff] at h
      cases b with
      | true => exact ih (fun w => f (true :: w)) h
      | false => exact ih (fun w => f (false :: w)) h
theorem inB_full {n : ℕ} (f : List Bool → R) {w : List Bool} (h : w.length = n) : (full n f).InB 1 (w ++ [false]) := by
  induction n generalizing f w with
  | zero =>
    rw [List.length_eq_zero_iff] at h
    subst h
    exact ⟨0, zero_lt_one, rfl⟩
  | succ n ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons, Nat.add_right_cancel_iff] at h
      cases b with
      | true => exact ih (fun w => f (true :: w)) h
      | false => exact ih (fun w => f (false :: w)) h
theorem nds_full (n : ℕ) (f : List Bool → R) : (full n f).nds + 1 = 2 ^ (n + 1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h1 := ih fun w => f (false :: w)
    have h2 := ih fun w => f (true :: w)
    rw [full, nds, pow_succ]
    omega
theorem ht_full (n : ℕ) (f : List Bool → R) : (full n f).ht = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [full, ht, ih, ih, max_self]
end KT
def wd : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (wd m).map (true :: ·) ++ (wd m).map (false :: ·)
theorem length_of_mem_wd {m : ℕ} {w : List Bool} (h : w ∈ wd m) : w.length = m := by
  induction m generalizing w with
  | zero =>
    simp only [wd, List.mem_singleton] at h
    subst h
    rfl
  | succ m ih =>
    simp only [wd, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ih hv]
theorem val_lt_of_length {m : ℕ} {w : List Bool} (h : w.length = m) : KT.val w < 2 ^ m := by
  induction w generalizing m with
  | nil =>
    subst h
    simp [KT.val]
  | cons b w ih =>
    subst h
    have := ih rfl
    rw [KT.val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega
theorem exists_word {m k : ℕ} (h : k < 2 ^ m) : ∃ w : List Bool, w.length = m ∧ KT.val w = k := by
  induction m generalizing k with
  | zero => exact ⟨[], rfl, by simp [KT.val]; omega⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨w, h1, h2⟩ := ih (k := k / 2) (by omega)
    refine ⟨decide (k % 2 = 1) :: w, by simp [h1], ?_⟩
    rw [KT.val, h2]
    by_cases h3 : k % 2 = 1
    · simp [h3]
      omega
    · simp [h3]
      omega
theorem sum_wd (m : ℕ) (f : ℕ → R) : ((wd m).map fun w => f (KT.val w)).sum = ∑ k ∈ Finset.range (2 ^ m), f k := by
  induction m generalizing f with
  | zero => simp [wd, KT.val]
  | succ m ih =>
    have h1 := ih fun k => f (1 + 2 * k)
    have h2 := ih fun k => f (2 * k)
    have e1 : ((wd (m + 1)).map fun w => f (KT.val w)).sum =
        ((wd m).map fun w => f (1 + 2 * KT.val w)).sum + ((wd m).map fun w => f (2 * KT.val w)).sum := by
      simp [wd, KT.val, Function.comp_def]
    rw [e1, h1, h2, pow_succ, mul_comm]
    clear e1 h1 h2 ih
    induction 2 ^ m with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ← ih]
      have e : 1 + 2 * n = 2 * n + 1 := by ring
      rw [e]
      ring
theorem sum_wd_reverse (m : ℕ) (f : List Bool → R) :
    ((wd m).map fun w => f w.reverse).sum = ((wd m).map f).sum := by
  have h : ∀ (n : ℕ) (f : List Bool → R), ((wd (n + 1)).map f).sum =
      ((wd n).map fun w => f (w ++ [true])).sum + ((wd n).map fun w => f (w ++ [false])).sum := by
    intro n
    induction n with
    | zero => intro f; simp [wd]
    | succ n ih =>
      intro f
      have e : ((wd (n + 1 + 1)).map f).sum = ((wd (n + 1)).map fun w => f (true :: w)).sum +
          ((wd (n + 1)).map fun w => f (false :: w)).sum := by
        rw [wd]
        simp [Function.comp_def]
      rw [e, ih, ih]
      have e2 : ∀ b : Bool, ((wd (n + 1)).map fun w => f (w ++ [b])).sum =
          ((wd n).map fun w => f (true :: (w ++ [b]))).sum + ((wd n).map fun w => f (false :: (w ++ [b]))).sum := by
        intro b
        simp [wd, Function.comp_def]
      rw [e2, e2]
      ring
  induction m generalizing f with
  | zero => simp [wd]
  | succ m ih =>
    rw [h m f]
    have e : ((wd (m + 1)).map fun w => f w.reverse).sum = ((wd m).map fun w => f (w.reverse ++ [true])).sum +
        ((wd m).map fun w => f (w.reverse ++ [false])).sum := by
      simp [wd, Function.comp_def]
    rw [e, ih fun w => f (w ++ [true]), ih fun w => f (w ++ [false])]
def look : List Bool → Tree → Tree
  | [], t => t
  | true :: p, t => look p t.tl
  | false :: p, t => look p t.hd
theorem look_append (p q : List Bool) (t : Tree) : look (p ++ q) t = look q (look p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih _
def pairL : List Tree → List Tree
  | [] => []
  | [a] => [.cons a .nil]
  | a :: b :: l => .cons a b :: pairL l
theorem length_pairL (l : List Tree) : (pairL l).length = (l.length + 1) / 2 := by
  induction l using pairL.induct with
  | case1 => rfl
  | case2 a => simp [pairL]
  | case3 a b l ih =>
    simp only [pairL, List.length_cons, ih]
    omega
theorem getD_pairL (l : List Tree) (k : ℕ) : ((pairL l).getD k .nil).hd = l.getD (2 * k) .nil ∧
    ((pairL l).getD k .nil).tl = l.getD (1 + 2 * k) .nil := by
  induction l using pairL.induct generalizing k with
  | case1 => simp [pairL]
  | case2 a =>
    cases k with
    | zero => simp [pairL]
    | succ k => simp [pairL]
  | case3 a b l ih =>
    cases k with
    | zero => simp [pairL]
    | succ k =>
      have h := ih k
      have e1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      have e2 : 1 + 2 * (k + 1) = 1 + 2 * k + 1 + 1 := by ring
      rw [e2, e1]
      simpa only [pairL, List.getD_cons_succ] using h
theorem look_pairs (m : ℕ) (xs : List Tree) (hx : xs.length ≤ 2 ^ m) (p : List Bool) (hp : p.length = m) :
    look p (listT (pairL^[m] xs)).hd = xs.getD (KT.val p.reverse) .nil := by
  induction m generalizing xs p with
  | zero =>
    rw [List.length_eq_zero_iff] at hp
    subst hp
    cases xs <;> rfl
  | succ m ih =>
    obtain ⟨p, b, rfl⟩ : ∃ q b, p = q ++ [b] := by
      rcases List.eq_nil_or_concat p with rfl | ⟨q, b, h⟩
      · simp at hp
      · exact ⟨q, b, by simpa using h⟩
    rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hp
    rw [Function.iterate_succ_apply, look_append, ih (pairL xs) (by rw [length_pairL]; rw [pow_succ] at hx; omega) p hp,
      List.reverse_append, List.reverse_singleton, List.singleton_append, KT.val]
    have h := getD_pairL xs (KT.val p.reverse)
    cases b with
    | true => exact h.2
    | false =>
      have e : (if false = true then 1 else 0) + 2 * KT.val p.reverse = 2 * KT.val p.reverse := by simp
      rw [e]
      exact h.1
end NS1
end

-- Nc.Acc.Line
section
namespace Nc.Acc
open Finset
variable {F : Type*} [CommRing F] {σ : Type*} {s : ℕ}
noncomputable def line (u : σ → F) : MvPolynomial σ F →ₐ[F] Polynomial F :=
  MvPolynomial.aeval fun l => Polynomial.C (u l) * Polynomial.X
theorem line_coeff_zero (u : σ → F) (p : MvPolynomial σ F) :
    (line u p).coeff 0 = MvPolynomial.constantCoeff p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have : ((Polynomial.evalRingHom (0 : F)).comp (line u).toRingHom) =
      (MvPolynomial.constantCoeff : MvPolynomial σ F →+* F) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [line]
    · intro i; simp [line]
  exact DFunLike.congr_fun this p
theorem eval_one_line (u : σ → F) (p : MvPolynomial σ F) :
    (line u p).eval 1 = MvPolynomial.eval u p := by
  have : ((Polynomial.evalRingHom (1 : F)).comp (line u).toRingHom) =
      (MvPolynomial.eval u : MvPolynomial σ F →+* F) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [line]
    · intro i; simp [line]
  exact DFunLike.congr_fun this p
theorem coeff_mul_succ (a b : Polynomial F) (m : ℕ) :
    (a * b).coeff (m + 1) = a.coeff 0 * b.coeff (m + 1) + b.coeff 0 * a.coeff (m + 1) +
      ∑ j ∈ range m, a.coeff (j + 1) * b.coeff (m - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
  ring
end Nc.Acc
end

-- Paper.LowDegChains
section
namespace Paper
open Finset Nc.Acc
open Nc (IsStep)
variable {F : Type*} [CommRing F] {σ : Type*} {s : ℕ}
theorem lem_lowdeg_chains [Fintype σ] (l : ℕ → MvPolynomial σ F) (hl : ∀ k < s, IsStep l k) :
    ∃ (κ : Fin s → Fin s → F) (lam : Fin s → σ → F) (left right : Fin s → Fin s),
      ∀ (k : Fin s) (u : σ → F) (m : ℕ),
        (line u (l k)).coeff (m + 1) = (if m = 0 then ∑ i, lam k i * u i else 0) +
          ∑ h, κ k h * ∑ j ∈ range m, (line u (l (left h))).coeff (j + 1) *
            (line u (l (right h))).coeff (m - j) := by
  classical
  have hch : ∀ k : Fin s, ∃ a b : Fin s, (∃ i < k.1, ∃ j < k.1, l k = l i * l j) →
      (a.1 < k.1 ∧ b.1 < k.1 ∧ l k = l a * l b) := by
    intro k
    by_cases h : ∃ i < k.1, ∃ j < k.1, l k = l i * l j
    · obtain ⟨i, hi, j, hj, e⟩ := h
      exact ⟨⟨i, hi.trans k.2⟩, ⟨j, hj.trans k.2⟩, fun _ => ⟨hi, hj, e⟩⟩
    · exact ⟨k, k, fun h' => absurd h' h⟩
  choose left right hlr using hch
  have key : ∀ n (hn : n < s), ∃ (κ : Fin s → F) (lam : σ → F), ∀ (u : σ → F) (m : ℕ),
        (line u (l n)).coeff (m + 1) = (if m = 0 then ∑ i, lam i * u i else 0) +
          ∑ h, κ h * ∑ j ∈ range m, (line u (l (left h))).coeff (j + 1) *
            (line u (l (right h))).coeff (m - j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hmul : ∃ i < n, ∃ j < n, l n = l i * l j
      · obtain ⟨ha, hb, e⟩ := hlr ⟨n, hn⟩ hmul
        obtain ⟨κa, la, Ha⟩ := ih _ ha (left ⟨n, hn⟩).2
        obtain ⟨κb, lb, Hb⟩ := ih _ hb (right ⟨n, hn⟩).2
        set a := left ⟨n, hn⟩ with hadef
        set b := right ⟨n, hn⟩ with hbdef
        refine ⟨fun h => MvPolynomial.constantCoeff (l a) * κb h +
          MvPolynomial.constantCoeff (l b) * κa h + (if h = ⟨n, hn⟩ then 1 else 0),
          fun i => MvPolynomial.constantCoeff (l a) * lb i +
          MvPolynomial.constantCoeff (l b) * la i, fun u m => ?_⟩
        have e' : l n = l a * l b := e
        rw [e', map_mul, coeff_mul_succ, line_coeff_zero, line_coeff_zero, Ha, Hb]
        have h1 : ∀ X : Fin s → F, ∑ h, (MvPolynomial.constantCoeff (l a) * κb h +
          MvPolynomial.constantCoeff (l b) * κa h + (if h = ⟨n, hn⟩ then 1 else 0)) * X h =
          MvPolynomial.constantCoeff (l a) * ∑ h, κb h * X h +
          MvPolynomial.constantCoeff (l b) * ∑ h, κa h * X h + X ⟨n, hn⟩ := by
          intro X
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [h1]
        by_cases hm : m = 0
        · subst hm
          simp only [if_true, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          simp [Finset.mul_sum]
        · simp only [hm, if_false]
          ring
      · have hs := hl n hn
        rcases hs with ⟨i, e⟩ | ⟨c, e⟩ | ⟨i, hi, j, hj, e⟩ | h
        · refine ⟨0, fun i' => if i' = i then 1 else 0, fun u m => ?_⟩
          rw [e]
          simp only [line, MvPolynomial.aeval_X, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          by_cases hm : m = 0
          · subst hm; simp
          · simp [hm]
        · refine ⟨0, 0, fun u m => ?_⟩
          rw [e]
          simp [line]
        · obtain ⟨κa, la, Ha⟩ := ih i hi (hi.trans hn)
          obtain ⟨κb, lb, Hb⟩ := ih j hj (hj.trans hn)
          refine ⟨κa + κb, la + lb, fun u m => ?_⟩
          rw [e, map_add, Polynomial.coeff_add, Ha, Hb]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          by_cases hm : m = 0
          · simp only [hm, if_true]; ring
          · simp only [hm, if_false]; ring
        · exact absurd h hmul
  choose κ lam H using key
  exact ⟨fun k => κ k k.2, fun k => lam k k.2, left, right, fun k u m => H k k.2 u m⟩
end Paper
end

-- Nc.Acc.LowDeg
section
namespace Nc.Acc
open Finset
variable {F : Type*} [CommRing F] {σ : Type*} {s : ℕ}
open PowerSeries in
noncomputable def ser (u : σ → F) (q : MvPolynomial σ F) : PowerSeries F := PowerSeries.mk fun m => (line u q).coeff (m + 1)
theorem ser_zero (u : σ → F) : ser u (0 : MvPolynomial σ F) = 0 := by
  ext m
  simp [ser]
theorem exists_series [Fintype σ] {p : MvPolynomial σ F} {M : ℕ} (hp : Computes p s) (hs : s ≤ 2 ^ M) :
    ∃ (κ : ℕ → ℕ → ℕ → F) (lam : ℕ → σ → F) (P : ℕ → MvPolynomial σ F) (out : ℕ), out < 2 ^ M ∧ P out = p ∧
      ∀ (u : σ → F) (g : ℕ), ser u (P g) = PowerSeries.C (∑ i, lam g i * u i) + PowerSeries.X *
        ∑ l ∈ range (2 ^ M), ∑ r ∈ range (2 ^ M), PowerSeries.C (κ g l r) * (ser u (P l) * ser u (P r)) := by
  classical
  obtain ⟨l, hl, k, hk, rfl⟩ := hp
  obtain ⟨κ, lam, left, right, H⟩ := Paper.lem_lowdeg_chains l hl
  refine ⟨fun g a b => if h : g < s then ∑ j, if (left j).1 = a ∧ (right j).1 = b then κ ⟨g, h⟩ j else 0 else 0,
    fun g => if h : g < s then lam ⟨g, h⟩ else 0, fun g => if g < s then l g else 0, k, hk.trans_le hs,
    if_pos hk, fun u g => ?_⟩
  by_cases hg : g < s
  · simp only [dif_pos hg, if_pos hg]
    have h1 : ∑ a ∈ range (2 ^ M), ∑ b ∈ range (2 ^ M),
        PowerSeries.C (∑ j, if (left j).1 = a ∧ (right j).1 = b then κ ⟨g, hg⟩ j else 0) *
          (ser u (if a < s then l a else 0) * ser u (if b < s then l b else 0)) =
        ∑ j, PowerSeries.C (κ ⟨g, hg⟩ j) * (ser u (l (left j)) * ser u (l (right j))) := by
      simp only [map_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (left j).1, Finset.sum_eq_single (right j).1]
      · simp
      · intro b _ hb
        rw [if_neg fun h => hb h.2.symm, map_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.2 ((right j).2.trans_le hs)) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg fun h => ha h.1.symm, map_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.2 ((left j).2.trans_le hs)) h
    rw [h1]
    ext m
    have h2 := H ⟨g, hg⟩ u m
    cases m with
    | zero =>
      simp only [ser, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_zero_X_mul, add_zero]
      simpa using h2
    | succ m =>
      simp only [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        if_false, map_sum, PowerSeries.coeff_C_mul, Finset.sum_const_zero, zero_add]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_add] at h2
      rw [ser, PowerSeries.coeff_mk, h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [ser, PowerSeries.coeff_mk]
      congr 2
      omega
  · simp only [dif_neg hg, if_neg hg, ser_zero]
    simp
noncomputable def W (E : ℕ → PowerSeries F) (b : ℕ) (gs : List ℕ) : F :=
  ∑ n ∈ range (b + 1), PowerSeries.coeff n (gs.map E).prod
theorem W_nil (E : ℕ → PowerSeries F) (b : ℕ) : W E b [] = 1 := by
  simp [W, PowerSeries.coeff_one]
noncomputable def Wi (E : ℕ → PowerSeries F) (n : ℕ) (κ : ℕ → ℕ → F) (gs : List ℕ) : ℕ → F
  | 0 => 0
  | b + 1 => ∑ l ∈ range n, ∑ r ∈ range n, κ l r * W E b (l :: r :: gs)
theorem W_cons {E : ℕ → PowerSeries F} {g : ℕ} {a : F} {n : ℕ} {κ : ℕ → ℕ → F}
    (h : E g = PowerSeries.C a + PowerSeries.X * ∑ l ∈ range n, ∑ r ∈ range n, PowerSeries.C (κ l r) * (E l * E r))
    (b : ℕ) (gs : List ℕ) : W E b (g :: gs) = a * W E b gs + Wi E n κ gs b := by
  have h1 : (List.map E (g :: gs)).prod = PowerSeries.C a * (gs.map E).prod + PowerSeries.X *
      ∑ l ∈ range n, ∑ r ∈ range n, PowerSeries.C (κ l r) * (List.map E (l :: r :: gs)).prod := by
    rw [List.map_cons, List.prod_cons, h, add_mul, mul_assoc, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [List.map_cons, List.prod_cons]
    ring
  unfold W
  simp only [h1, map_add, PowerSeries.coeff_C_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, add_zero]
  cases b with
  | zero => simp [Wi]
  | succ b =>
    simp only [map_sum, PowerSeries.coeff_C_mul, Wi, W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
theorem sum_coeff_line (u : σ → F) (P : ℕ → MvPolynomial σ F) (out N : ℕ) (hN : 0 < N) :
    ∑ i ∈ range (N + 1), (line u (P out)).coeff i =
      MvPolynomial.constantCoeff (P out) + W (fun g => ser u (P g)) (N - 1) [out] := by
  rw [Finset.sum_range_succ', line_coeff_zero, add_comm, W, Nat.sub_add_cancel hN]
  simp [ser]
theorem sum_coeff_eq_eval (u : σ → F) (p : MvPolynomial σ F) {d n : ℕ} (hd : p.totalDegree ≤ d) (hn : d < n) :
    ∑ i ∈ range n, (line u p).coeff i = MvPolynomial.eval u p := by
  have hdeg : (line u p).natDegree ≤ d := by
    have := MvPolynomial.aeval_natDegree_le p hd
      (fun i => Polynomial.C (u i) * Polynomial.X) (n := 1)
      (fun i => (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    simpa [line] using this
  rw [← eval_one_line, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg hn)]
  simp
end Nc.Acc
end

-- Nc.Acc.Loop
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
theorem appBits_gives {a b : Fm} {x : Tree} {ca cb : ℕ} {v w : List Bool} (ha : Gives θ a x (ofBits v) ca)
    (hb : Gives θ b x (ofBits w) cb) : Gives θ (appF a b) x (ofBits (v ++ w)) (ca + cb + v.length * 62 + 41) := by
  rw [← listT_ofBits] at ha hb ⊢
  have := appF_gives ha hb
  rw [← List.map_append, List.length_map] at this
  exact this
def gwd : ℕ → Fm
  | 0 => .quote .nil
  | M + 1 => .cons (.ite .guess (.quote one) (.quote .nil)) (gwd M)
theorem gwd_does (M : ℕ) (x : Tree) : Does θ (gwd M) x ((wd M).map fun w => (1, ofBits w)) (6 * M + 1) := by
  induction M with
  | zero => exact (Gives.quote .nil x).mono (by norm_num)
  | succ M ih =>
    have h := ((Gives.quote (θ := θ) one x).either (Gives.quote .nil x)).cons ih
    have e : (([(1, one)] ++ [(1, Tree.nil)] : List (A × Tree)).flatMap fun q =>
        ((wd M).map fun w => ((1 : A), ofBits w)).map fun r => (q.1 * r.1, Tree.cons q.2 r.2)) =
        (wd (M + 1)).map fun w => (1, ofBits w) := by
      simp [wd, Function.comp_def, ofBits, bit]
    rw [e] at h
    exact h.mono (by omega)
def stepW : Fm := .ite .guess (.cons (.tl (.hd .id)) (.cons (.quote one) (.tl .id)))
  (.cons (.hd (.hd .id)) (.cons (.quote .nil) (.tl .id)))
def walkF : ℕ → Fm
  | 0 => .id
  | m + 1 => lett stepW (walkF m)
theorem walkF_does (m : ℕ) (T : Tree) (acc : List Bool) : Does θ (walkF m) (.cons T (ofBits acc))
    ((wd m).map fun p => (1, .cons (look p T) (ofBits (p.reverse ++ acc)))) (12 * m + 1) := by
  induction m generalizing T acc with
  | zero => exact (Gives.id _).mono (by norm_num)
  | succ m ih =>
    have h0 := (Gives.cons (Gives.id (θ := θ) (.cons T (ofBits acc))).hd.tl
      (Gives.cons (Gives.quote one _) (Gives.id _).tl)).either
      (Gives.cons (Gives.id (θ := θ) (.cons T (ofBits acc))).hd.hd (Gives.cons (Gives.quote .nil _) (Gives.id _).tl))
    have h := h0.lett (G := walkF m) (R := fun o => (wd m).map fun p => (1, .cons (look p o.hd)
      (ofBits (p.reverse ++ o.tl.path)))) (d := 12 * m + 1) (by
        intro q hq
        simp only [hd_cons, tl_cons, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have := ih T.tl (true :: acc)
          have e : (Tree.cons one (ofBits acc)).path = true :: acc := by
            have : ofBits (true :: acc) = Tree.cons one (ofBits acc) := rfl
            rw [← this, path_ofBits]
          simp only [hd_cons, tl_cons, e]
          exact this
        · have := ih T.hd (false :: acc)
          have e : (Tree.cons Tree.nil (ofBits acc)).path = false :: acc := by
            have : ofBits (false :: acc) = Tree.cons .nil (ofBits acc) := rfl
            rw [← this, path_ofBits]
          simp only [hd_cons, tl_cons, e]
          exact this)
    have e1 : (Tree.cons one (ofBits acc)).path = true :: acc := by
      have : ofBits (true :: acc) = Tree.cons one (ofBits acc) := rfl
      rw [← this, path_ofBits]
    have e2 : (Tree.cons Tree.nil (ofBits acc)).path = false :: acc := by
      have : ofBits (false :: acc) = Tree.cons .nil (ofBits acc) := rfl
      rw [← this, path_ofBits]
    simp only [bindW, hd_cons, tl_cons, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_map, Function.comp_def, one_mul, e1, e2] at h
    have e : ((wd (m + 1)).map fun p => ((1 : A), Tree.cons (look p T) (ofBits (p.reverse ++ acc)))) =
        ((wd m).map fun p => ((1 : A), Tree.cons (look p T.tl) (ofBits (p.reverse ++ true :: acc)))) ++
        (wd m).map fun p => ((1 : A), Tree.cons (look p T.hd) (ofBits (p.reverse ++ false :: acc))) := by
      simp [wd, Function.comp_def, look]
    rw [e]
    exact h.mono (by omega)
def lc (t : Tree) : List Bool := if t = .nil then [false, false] else t.path
def topF : Fm := .hd (.hd (.tl (.tl (.hd .id))))
def nameL : Fm := .cons (.quote .nil) (.cons (.quote one) (appF topF (appF (.tl (.tl .id))
  (appF (.ite (.hd (.tl .id)) (.hd (.tl .id)) (.quote (ofBits [false, false]))) (.quote (ofBits [false]))))))
def nameK : Fm := .cons (.quote .nil) (.cons (.quote .nil) (appF topF (appF (.hd (.tl .id))
  (appF (.tl (.tl .id)) (.quote (ofBits [false]))))))
def leafB : Fm := .cons (.mul nameL) (.run (.hd (.hd .id)) (.cons (.hd (.hd .id)) (.cons (.hd (.tl (.hd .id)))
  (.cons (.tl (.hd (.tl (.tl (.hd .id))))) (.tl (.tl (.tl (.hd .id))))))))
def intB : Fm := .cons (.mul nameK) (.run (.hd (.hd .id)) (.cons (.hd (.hd .id)) (.cons (.tl (.hd (.tl (.hd .id))))
  (.cons (.cons (.hd (.tl .id)) (.cons (.tl (.tl .id)) (.tl (.hd (.tl (.tl (.hd .id)))))))
    (.tl (.tl (.tl (.hd .id))))))))
def leafF (m : ℕ) : Fm := lett (.cons .id (lett (.cons (.tl (.tl (.tl .id))) (.quote .nil)) (walkF m))) leafB
def intF (M : ℕ) : Fm := .ite (.hd (.tl .id)) (lett (.cons .id (.cons (gwd M) (gwd M))) intB) .fail
def loopF (M m : ℕ) : Fm := .ite (.hd (.tl (.tl .id))) (.ite .guess (leafF m) (intF M)) (.quote .nil)
theorem nameL_gives {self T t : Tree} {b : Tree} {g acc : List Bool} {ws : List (List Bool)}
    (ht : t = .nil ∨ ∃ c : List Bool, c.length = 2 ∧ t = ofBits c) :
    Gives θ nameL (.cons (.cons self (.cons b (.cons (listT ((g :: ws).map ofBits)) T))) (.cons t (ofBits acc)))
      (ofBits ([false, true] ++ g ++ acc ++ lc t ++ [false])) (62 * (g.length + acc.length) + 500) := by
  set y := Tree.cons (.cons self (.cons b (.cons (listT ((g :: ws).map ofBits)) T))) (.cons t (ofBits acc)) with hy
  have hg : Gives θ topF y (ofBits g) 6 := (Gives.id y).hd.tl.tl.hd.hd
  have hacc : Gives θ (.tl (.tl .id)) y (ofBits acc) 3 := (Gives.id y).tl.tl
  have hc : Gives θ (.ite (.hd (.tl .id)) (.hd (.tl .id)) (.quote (ofBits [false, false]))) y (ofBits (lc t)) 8 := by
    have h1 : Gives θ (.hd (.tl .id)) y t 3 := (Gives.id y).tl.hd
    rcases ht with rfl | ⟨c, hc2, rfl⟩
    · exact (h1.ite_false (Gives.quote _ _)).mono (by norm_num)
    · have hne : ofBits c ≠ .nil := by
        cases c with
        | nil => simp at hc2
        | cons a c => simp [ofBits]
      have e : lc (ofBits c) = c := by rw [lc, if_neg hne, path_ofBits]
      rw [e]
      exact (h1.ite_true hne h1).mono (by norm_num)
  have hlc : (lc t).length ≤ 2 := by
    rcases ht with rfl | ⟨c, hc2, rfl⟩
    · simp [lc]
    · unfold lc
      split_ifs
      · simp
      · rw [path_ofBits, hc2]
  have h := Gives.cons (Gives.quote (θ := θ) .nil y) (Gives.cons (Gives.quote one y) (appBits_gives hg (appBits_gives hacc
    (appBits_gives hc (Gives.quote (ofBits [false]) y)))))
  have e : ofBits ([false, true] ++ g ++ acc ++ lc t ++ [false]) =
      Tree.cons .nil (.cons one (ofBits (g ++ (acc ++ (lc t ++ [false]))))) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [e]
  exact h.mono (by omega)
theorem nameK_gives {self T : Tree} {b : Tree} {g l r : List Bool} {ws : List (List Bool)} :
    Gives θ nameK (.cons (.cons self (.cons b (.cons (listT ((g :: ws).map ofBits)) T))) (.cons (ofBits l) (ofBits r)))
      (ofBits ([false, false] ++ g ++ l ++ r ++ [false])) (62 * (g.length + l.length + r.length) + 500) := by
  set y := Tree.cons (.cons self (.cons b (.cons (listT ((g :: ws).map ofBits)) T))) (.cons (ofBits l) (ofBits r)) with hy
  have hg : Gives θ topF y (ofBits g) 6 := (Gives.id y).hd.tl.tl.hd.hd
  have hl : Gives θ (.hd (.tl .id)) y (ofBits l) 3 := (Gives.id y).tl.hd
  have hr : Gives θ (.tl (.tl .id)) y (ofBits r) 3 := (Gives.id y).tl.tl
  have h := Gives.cons (Gives.quote (θ := θ) .nil y) (Gives.cons (Gives.quote .nil y) (appBits_gives hg (appBits_gives hl
    (appBits_gives hr (Gives.quote (ofBits [false]) y)))))
  have e : ofBits ([false, false] ++ g ++ l ++ r ++ [false]) =
      Tree.cons .nil (.cons .nil (ofBits (g ++ (l ++ (r ++ [false]))))) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [e]
  exact h.mono (by omega)
open Nc.Acc in
theorem loopF_kv {M m : ℕ} {T : Tree} {κ : List Bool → R} {S : Set (List Bool)} {E : ℕ → PowerSeries R} {a : ℕ → R}
    {k : ℕ → ℕ → ℕ → R}
    (hE : ∀ g, E g = PowerSeries.C (a g) + PowerSeries.X * ∑ l ∈ Finset.range (2 ^ M), ∑ r ∈ Finset.range (2 ^ M),
      PowerSeries.C (k g l r) * (E l * E r))
    (hk : ∀ g l r : List Bool, g.length = M → l.length = M → r.length = M →
      κ ([false, false] ++ g ++ l ++ r ++ [false]) = k (KT.val g) (KT.val l) (KT.val r) ∧
      [false, false] ++ g ++ l ++ r ++ [false] ∈ S)
    (ha : ∀ g : List Bool, g.length = M →
      ((wd m).map fun p => κ ([false, true] ++ g ++ p.reverse ++ lc (look p T) ++ [false])).sum = a (KT.val g))
    (hS : ∀ g p c : List Bool, g.length = M → p.length = m → c.length = 2 → [false, true] ++ g ++ p ++ c ++ [false] ∈ S)
    (hT : ∀ p : List Bool, p.length = m → look p T = .nil ∨ ∃ c : List Bool, c.length = 2 ∧ look p T = ofBits c)
    (n b : ℕ) (ws : List (List Bool)) (hn : 2 * b + ws.length ≤ n) (hws : ∀ w ∈ ws, w.length = M) :
    KV θ κ S (loopF M m) (.cons (loopF M m).code (.cons (num b) (.cons (listT (ws.map ofBits)) T)))
      (W E b (ws.map KT.val)) ((n + 1) * (400 * (M + m) + 2000)) := by
  induction n generalizing b ws with
  | zero =>
    have hws0 : ws = [] := List.length_eq_zero_iff.1 (by omega)
    subst hws0
    refine (KV.ite_false (Gives.id _).tl.tl.hd (KV.of_gives (Gives.quote .nil _))).mono ?_ |>.congr (W_nil E b).symm
    omega
  | succ n ih =>
    cases ws with
    | nil =>
      refine (KV.ite_false (Gives.id _).tl.tl.hd (KV.of_gives (Gives.quote .nil _))).mono ?_ |>.congr (W_nil E b).symm
      nlinarith
    | cons g ws =>
      have hg : g.length = M := hws g List.mem_cons_self
      have hws' : ∀ w ∈ ws, w.length = M := fun w hw => hws w (List.mem_cons_of_mem _ hw)
      set x := Tree.cons (loopF M m).code (.cons (num b) (.cons (listT ((g :: ws).map ofBits)) T)) with hx
      rw [List.length_cons] at hn
      have hlc : ∀ p : List Bool, p.length = m → (lc (look p T)).length = 2 := by
        intro p hp
        rcases hT p hp with h | ⟨c, hc, h⟩
        · rw [h]
          rfl
        · rw [h, lc]
          split_ifs with h2
          · rfl
          · rw [path_ofBits, hc]
      have h1 : KV θ κ S (leafF m) x (a (KT.val g) * W E b (ws.map KT.val))
          ((n + 1) * (400 * (M + m) + 2000) + 100 * (M + m) + 800) := by
        have hq := Does.cons (Gives.id (θ := θ) x) (Does.of_gives (Gives.cons (Gives.id (θ := θ) x).tl.tl.tl
          (Gives.quote (ofBits []) x)) (walkF_does m T []))
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def, one_mul] at hq
        have h := KV.lett (κ := κ) (S := S) (G := leafB) (ω := fun o => κ ([false, true] ++ g ++ o.tl.tl.path ++ lc o.tl.hd
          ++ [false]) * W E b (ws.map KT.val)) hq (d := (n + 1) * (400 * (M + m) + 2000) + 62 * (M + m) + 600) (by
            intro q hq
            rw [List.mem_map] at hq
            obtain ⟨p, hp, rfl⟩ := hq
            have hpm := length_of_mem_wd hp
            simp only [tl_cons, hd_cons, path_ofBits]
            have m1 := KV.mul (κ := κ) (S := S) (nameL_gives (θ := θ) (self := (loopF M m).code) (b := num b) (T := T)
              (g := g) (ws := ws) (acc := p.reverse) (hT p hpm)) (by
                rw [path_ofBits]
                exact hS g p.reverse _ hg (by simpa using hpm) (hlc p hpm))
            rw [path_ofBits] at m1
            have r1 := KV.run (κ := κ) (S := S) (p := (loopF M m).code)
              (Gives.id (θ := θ) (.cons x (.cons (look p T) (ofBits p.reverse)))).hd.hd
              (Gives.cons (Gives.id _).hd.hd (Gives.cons (Gives.id _).hd.tl.hd (Gives.cons (Gives.id _).hd.tl.tl.hd.tl
                (Gives.id _).hd.tl.tl.tl))) (by
                rw [Fm.ofTree_code]
                exact ih b ws (by omega) hws')
            refine (KV.cons m1 r1).mono ?_
            simp only [List.length_reverse]
            omega)
        refine (h.mono (by omega)).congr ?_
        rw [List.map_map]
        simp only [Function.comp_def, map_one, one_mul, tl_cons, hd_cons, path_ofBits]
        rw [List.sum_map_mul_right, ha g hg]
      have h2 : KV θ κ S (intF M) x (Wi E (2 ^ M) (k (KT.val g)) (ws.map KT.val) b) ((n + 1) * (400 * (M + m) + 2000) + 300 * (M + m) + 900) := by
        cases b with
        | zero =>
          refine (KV.ite_false (Gives.id _).tl.hd (KV.fail x)).mono ?_
          omega
        | succ b =>
          have hq := Does.cons (Gives.id (θ := θ) x) (Does.cons (gwd_does (θ := θ) M x) (gwd_does M x))
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def, one_mul,
            List.flatMap_map, List.map_flatMap] at hq
          have h := KV.lett (κ := κ) (S := S) (G := intB) (ω := fun o => κ ([false, false] ++ g ++ o.tl.hd.path ++ o.tl.tl.path
            ++ [false]) * W E b (KT.val o.tl.hd.path :: KT.val o.tl.tl.path :: ws.map KT.val)) hq
            (d := (n + 1) * (400 * (M + m) + 2000) + 62 * (3 * M) + 600) (by
              intro q hq
              rw [List.mem_flatMap] at hq
              obtain ⟨l, hl, hq⟩ := hq
              rw [List.mem_map] at hq
              obtain ⟨r, hr, rfl⟩ := hq
              have hlm := length_of_mem_wd hl
              have hrm := length_of_mem_wd hr
              simp only [tl_cons, hd_cons, path_ofBits]
              have m1 := KV.mul (κ := κ) (S := S) (nameK_gives (θ := θ) (self := (loopF M m).code) (b := num (b + 1)) (T := T)
                (g := g) (ws := ws) (l := l) (r := r)) (by
                  rw [path_ofBits]
                  exact (hk g l r hg hlm hrm).2)
              rw [path_ofBits] at m1
              have r1 := KV.run (κ := κ) (S := S) (p := (loopF M m).code)
                (Gives.id (θ := θ) (.cons x (.cons (ofBits l) (ofBits r)))).hd.hd
                (Gives.cons (Gives.id _).hd.hd (Gives.cons (Gives.id _).hd.tl.hd.tl (Gives.cons
                  (Gives.cons (Gives.id _).tl.hd (Gives.cons (Gives.id _).tl.tl (Gives.id _).hd.tl.tl.hd.tl))
                  (Gives.id _).hd.tl.tl.tl))) (by
                  rw [Fm.ofTree_code]
                  exact ih b (l :: r :: ws) (by simp only [List.length_cons]; omega) (by
                    intro w hw
                    simp only [List.mem_cons] at hw
                    rcases hw with rfl | rfl | hw
                    · exact hlm
                    · exact hrm
                    · exact hws' w hw))
              refine (KV.cons m1 r1).mono ?_
              omega)
          refine ((KV.ite_true (H := .fail) (Gives.id _).tl.hd (by rw [hx]; simp [num]) h).mono ?_).congr ?_
          · omega
          · rw [sum_flatMap_map, Wi]
            simp only [List.map_map, Function.comp_def, map_one, one_mul, tl_cons, hd_cons, path_ofBits]
            rw [← sum_wd M fun l => ∑ r ∈ Finset.range (2 ^ M), k (KT.val g) l r * W E b (l :: r :: ws.map KT.val)]
            congr 1
            refine List.map_congr_left fun l hl => ?_
            rw [← sum_wd M fun r => k (KT.val g) (KT.val l) r * W E b (KT.val l :: r :: ws.map KT.val)]
            congr 1
            refine List.map_congr_left fun r hr => ?_
            rw [(hk g l r hg (length_of_mem_wd hl) (length_of_mem_wd hr)).1]
      have h3 := KV.ite_true (H := .quote .nil) (Gives.id (θ := θ) x).tl.tl.hd (by rw [hx]; simp [listT]) (KV.either h1 h2)
      refine (h3.mono ?_).congr ?_
      · have e : (n + 1 + 1) * (400 * (M + m) + 2000) = (n + 1) * (400 * (M + m) + 2000) + (400 * (M + m) + 2000) := by ring
        rw [e]
        omega
      · rw [List.map_cons, W_cons (hE (KT.val g))]
end NS1
end

-- Nc.Acc.Prog
section
namespace NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A} {R : Type} [CommRing R] [Algebra A R]
def pairB : Fm := .ite (.tl .id) (.cons (.cons (.hd (.tl .id)) (.hd (.tl (.tl .id))))
  (.run (.hd .id) (.cons (.hd .id) (.tl (.tl (.tl .id)))))) (.quote .nil)
theorem pairB_gives (l : List Tree) :
    Gives θ pairB (.cons pairB.code (listT l)) (listT (pairL l)) (40 * (l.length + 1)) := by
  induction l using pairL.induct with
  | case1 => exact ((Gives.id _).tl.ite_false (Gives.quote .nil _)).mono (by norm_num)
  | case2 a =>
    have h0 : Gives θ (Fm.ofTree pairB.code) (.cons pairB.code (listT [])) (listT (pairL [])) 40 := by
      rw [Fm.ofTree_code]
      exact ((Gives.id _).tl.ite_false (Gives.quote .nil _)).mono (by norm_num)
    have h := (Gives.id (θ := θ) (.cons pairB.code (listT [a]))).tl.ite_true (H := .quote .nil) (by simp [listT])
      (Gives.cons (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.hd)
        (Gives.run (Gives.id _).hd (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl.tl) h0))
    exact h.mono (by simp)
  | case3 a b l ih =>
    have h0 : Gives θ (Fm.ofTree pairB.code) (.cons pairB.code (listT l)) (listT (pairL l)) (40 * (l.length + 1)) := by
      rw [Fm.ofTree_code]
      exact ih
    have h := (Gives.id (θ := θ) (.cons pairB.code (listT (a :: b :: l)))).tl.ite_true (H := .quote .nil)
      (by simp [listT]) (Gives.cons (Gives.cons (Gives.id _).tl.hd (Gives.id _).tl.tl.hd)
        (Gives.run (Gives.id _).hd (Gives.cons (Gives.id _).hd (Gives.id _).tl.tl.tl) h0))
    refine h.mono ?_
    simp only [List.length_cons]
    omega
def pairsF : ℕ → Fm → Fm
  | 0, l => l
  | m + 1, l => pairsF m (app pairB.code (.cons (.quote pairB.code) l))
theorem length_pairL_le (l : List Tree) : (pairL l).length ≤ l.length := by
  rw [length_pairL]
  omega
theorem pairsF_gives (m : ℕ) {l : Fm} {x : Tree} {xs : List Tree} {c : ℕ} (hl : Gives θ l x (listT xs) c) :
    Gives θ (pairsF m l) x (listT (pairL^[m] xs)) (c + m * (40 * (xs.length + 1) + 10)) := by
  induction m generalizing l xs c with
  | zero => simpa [pairsF] using hl
  | succ m ih =>
    have h := Gives.app (p := pairB.code) (Gives.cons (Gives.quote pairB.code x) hl) (by
      rw [Fm.ofTree_code]
      exact pairB_gives xs)
    have h2 := ih h
    rw [Function.iterate_succ_apply]
    refine h2.mono ?_
    have h3 : m * (40 * ((pairL xs).length + 1) + 10) ≤ m * (40 * (xs.length + 1) + 10) := by
      apply Nat.mul_le_mul_left
      have := length_pairL_le xs
      omega
    have h4 : (m + 1) * (40 * (xs.length + 1) + 10) = m * (40 * (xs.length + 1) + 10) + (40 * (xs.length + 1) + 10) := by
      ring
    omega
def lt0 : Tree := ofBits [true, false]
def lt1 : Tree := ofBits [true, true]
def lt2 : Tree := ofBits [false, true]
def treeF (m : ℕ) : Fm := .hd (pairsF m (app (wordB lt0 lt1).code
  (.cons (.quote (wordB lt0 lt1).code) (.cons .id (.quote (listT [lt2]))))))
def accF (M m d : ℕ) (out : List Bool) : Fm := .ite .guess (.mul (.quote (ofBits [true, false])))
  (app (loopF M m).code (.cons (.quote (loopF M m).code) (.cons (.quote (num (d - 1)))
    (.cons (.quote (listT ([out].map ofBits))) (treeF m)))))
def pairTree (m : ℕ) (z : Tree) : Tree := (listT (pairL^[m] (wordT lt0 lt1 z ++ [lt2]))).hd
theorem treeF_gives (m : ℕ) (z : Tree) :
    Gives θ (treeF m) z (pairTree m z) (60 * z.size + m * (40 * (z.size + 2) + 10) + 12) := by
  have h0 := Gives.app (p := (wordB lt0 lt1).code) (Gives.cons (Gives.quote (θ := θ) (wordB lt0 lt1).code z)
    (Gives.cons (Gives.id z) (Gives.quote (listT [lt2]) z))) (by
      rw [Fm.ofTree_code]
      exact wordB_gives lt0 lt1 z [lt2])
  have h := (pairsF_gives m h0).hd
  rw [List.length_append, length_wordT, List.length_singleton] at h
  have e : m * (40 * (z.size + 1 + 1) + 10) = m * (40 * (z.size + 2) + 10) := rfl
  refine h.mono ?_
  rw [e]
  omega
def tbits : Tree → List Bool
  | .nil => [false]
  | .cons a b => true :: (tbits a ++ tbits b)
theorem length_tbits (z : Tree) : (tbits z).length = z.size := by
  induction z with
  | nil => rfl
  | cons a b iha ihb =>
    simp only [tbits, List.length_cons, List.length_append, iha, ihb, Tree.size]
def ltr : Option Bool → Tree
  | some false => lt0
  | some true => lt1
  | none => lt2
theorem wordT_eq (z : Tree) : wordT lt0 lt1 z ++ [lt2] = ((tbits z).map some ++ [none]).map ltr := by
  have h : wordT lt0 lt1 z = ((tbits z).map some).map ltr := by
    induction z with
    | nil => rfl
    | cons a b iha ihb => simp only [wordT, tbits, List.map_cons, List.map_append, iha, ihb]; rfl
  rw [h, List.map_append]
  rfl
theorem look_pairTree {m : ℕ} {z : Tree} (hz : z.size < 2 ^ m) {p : List Bool} (hp : p.length = m) :
    look p (pairTree m z) = ((((tbits z).map some ++ [none])[KT.val p.reverse]?).map ltr).getD .nil := by
  rw [pairTree, look_pairs m _ (by rw [List.length_append, length_wordT]; exact hz) p hp, wordT_eq,
    List.getD_eq_getElem?_getD, List.getElem?_map]
def decL (c : List Bool) : Option (Option Bool) :=
  if c = [true, false] then some (some false) else if c = [true, true] then some (some true)
  else if c = [false, true] then some none else none
theorem decL_lc (o : Option (Option Bool)) : decL (lc ((o.map ltr).getD .nil)) = o := by
  rcases o with _ | _ | _ | _ <;> rfl
theorem length_lc (o : Option (Option Bool)) : (lc ((o.map ltr).getD .nil)).length = 2 := by
  rcases o with _ | _ | _ | _ <;> rfl
theorem ltr_cases (o : Option (Option Bool)) :
    (o.map ltr).getD .nil = .nil ∨ ∃ w : List Bool, w.length = 2 ∧ (o.map ltr).getD .nil = ofBits w := by
  rcases o with _ | _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr ⟨[false, true], rfl, rfl⟩
  · exact Or.inr ⟨[true, false], rfl, rfl⟩
  · exact Or.inr ⟨[true, true], rfl, rfl⟩
def codeB (R : Type) [CommRing R] (N : ℕ) (w : List Bool) : Fin N × Option Bool → R :=
  fun q => if (w.map some ++ [none])[(q.1 : ℕ)]? = some q.2 then 1 else 0
def lamK {N : ℕ} (lam : Fin N × Option Bool → R) (i : ℕ) (o : Option (Option Bool)) : R :=
  match o with
  | none => 0
  | some γ => if h : i < N then lam (⟨i, h⟩, γ) else 0
theorem lamK_ge {N : ℕ} (lam : Fin N × Option Bool → R) {i : ℕ} (h : ¬ i < N) (o : Option (Option Bool)) :
    lamK lam i o = 0 := by
  cases o with
  | none => rfl
  | some γ => exact dif_neg h
def accK (M m N : ℕ) (γ : R) (k : ℕ → ℕ → ℕ → R) (lam : ℕ → Fin N × Option Bool → R) : KT R :=
  .node (.node (KT.full (M + M + M) fun w => k (KT.val (w.take M)) (KT.val ((w.drop M).take M)) (KT.val (w.drop (M + M))))
    (KT.full (M + m + 2) fun w => lamK (lam (KT.val (w.take M))) (KT.val ((w.drop M).take m)) (decL (w.drop (M + m)))))
    (.leaf γ)
section names
variable {M m N : ℕ} {γ : R} {k : ℕ → ℕ → ℕ → R} {lam : ℕ → Fin N × Option Bool → R}
theorem accK_k {g l r : List Bool} (hg : g.length = M) (hl : l.length = M) (hr : r.length = M) :
    (accK M m N γ k lam).lk ([false, false] ++ g ++ l ++ r ++ [false]) = k (KT.val g) (KT.val l) (KT.val r) ∧
    (accK M m N γ k lam).InB 1 ([false, false] ++ g ++ l ++ r ++ [false]) := by
  have e : [false, false] ++ g ++ l ++ r ++ [false] = false :: false :: ((g ++ l ++ r) ++ [false]) := by simp
  have h : (g ++ l ++ r).length = M + M + M := by
    simp only [List.length_append, hg, hl, hr]
  rw [e]
  refine ⟨?_, KT.inB_full _ h⟩
  have h1 := KT.lk_full (fun w => k (KT.val (w.take M)) (KT.val ((w.drop M).take M)) (KT.val (w.drop (M + M)))) h
  refine h1.trans ?_
  have e1 : (g ++ l ++ r).take M = g := by rw [List.append_assoc, List.take_left' hg]
  have e2 : ((g ++ l ++ r).drop M).take M = l := by
    rw [List.append_assoc, List.drop_left' hg, List.take_left' hl]
  have e3 : (g ++ l ++ r).drop (M + M) = r := List.drop_left' (by simp [hg, hl])
  simp only [e1, e2, e3]
theorem accK_l {g p c : List Bool} (hg : g.length = M) (hp : p.length = m) (hc : c.length = 2) :
    (accK M m N γ k lam).lk ([false, true] ++ g ++ p ++ c ++ [false]) =
      lamK (lam (KT.val g)) (KT.val p) (decL c) ∧
    (accK M m N γ k lam).InB 1 ([false, true] ++ g ++ p ++ c ++ [false]) := by
  have e : [false, true] ++ g ++ p ++ c ++ [false] = false :: true :: ((g ++ p ++ c) ++ [false]) := by simp
  have h : (g ++ p ++ c).length = M + m + 2 := by
    simp only [List.length_append, hg, hp, hc]
  rw [e]
  refine ⟨?_, KT.inB_full _ h⟩
  have h1 := KT.lk_full (fun w => lamK (lam (KT.val (w.take M))) (KT.val ((w.drop M).take m)) (decL (w.drop (M + m)))) h
  refine h1.trans ?_
  have e1 : (g ++ p ++ c).take M = g := by rw [List.append_assoc, List.take_left' hg]
  have e2 : ((g ++ p ++ c).drop M).take m = p := by
    rw [List.append_assoc, List.drop_left' hg, List.take_left' hp]
  have e3 : (g ++ p ++ c).drop (M + m) = c := List.drop_left' (by simp [hg, hp])
  simp only [e1, e2, e3]
theorem accK_c : (accK M m N γ k lam).lk [true, false] = γ ∧ (accK M m N γ k lam).InB 1 [true, false] :=
  ⟨rfl, ⟨0, zero_lt_one, rfl⟩⟩
theorem nds_accK : (accK M m N γ k lam).nds ≤ 2 ^ (3 * M + 1) + 2 ^ (M + m + 3) + 3 := by
  have h1 := KT.nds_full (M + M + M) fun w => k (KT.val (w.take M)) (KT.val ((w.drop M).take M)) (KT.val (w.drop (M + M)))
  have h2 := KT.nds_full (M + m + 2) fun w =>
    lamK (lam (KT.val (w.take M))) (KT.val ((w.drop M).take m)) (decL (w.drop (M + m)))
  have e : M + M + M + 1 = 3 * M + 1 := by ring
  have e2 : M + m + 2 + 1 = M + m + 3 := by ring
  rw [e] at h1
  rw [e2] at h2
  rw [accK, KT.nds, KT.nds, KT.nds]
  omega
theorem ht_accK : (accK M m N γ k lam).ht ≤ 3 * M + m + 4 := by
  rw [accK, KT.ht, KT.ht, KT.ht, KT.ht_full, KT.ht_full]
  omega
end names
open Nc.Acc in
theorem accF_kv {M m N d s : ℕ} {p : MvPolynomial (Fin N × Option Bool) R} (hp : Nc.Computes p s) (hs : s ≤ 2 ^ M)
    (hd : 0 < d) (hNm : N ≤ 2 ^ m) : ∃ (K : KT R) (out : List Bool), out.length = M ∧
      K.nds ≤ 2 ^ (3 * M + 1) + 2 ^ (M + m + 3) + 3 ∧ K.ht ≤ 3 * M + m + 4 ∧
      ∀ (A : Type) [CommRing A] [Algebra A R] (θ : List Bool → A) (z : Tree), z.size < N →
        KV θ K.lk {q | K.InB 1 q} (accF M m d out) z
          (∑ i ∈ Finset.range (d + 1), (line (codeB R N (tbits z)) p).coeff i)
          (d * (800 * (M + m) + 4000) + (z.size + 2) * (40 * m + 60) + 10 * m + 100) := by
  obtain ⟨k, lam, P, o, ho, rfl, hE⟩ := exists_series hp hs
  obtain ⟨out, hout, hval⟩ := exists_word ho
  set K := accK M m N (MvPolynomial.constantCoeff (P o)) k lam with hK
  refine ⟨K, out, hout, nds_accK, ht_accK, fun A _ _ θ z hz => ?_⟩
  have hzm : z.size < 2 ^ m := hz.trans_le hNm
  have hT : ∀ p : List Bool, p.length = m → look p (pairTree m z) = .nil ∨
      ∃ c : List Bool, c.length = 2 ∧ look p (pairTree m z) = ofBits c := by
    intro p hp
    rw [look_pairTree hzm hp]
    exact ltr_cases _
  have ha : ∀ g : List Bool, g.length = M →
      ((wd m).map fun p => K.lk ([false, true] ++ g ++ p.reverse ++ lc (look p (pairTree m z)) ++ [false])).sum =
        ∑ i, lam (KT.val g) i * codeB R N (tbits z) i := by
    intro g hg
    have h1 : ∀ p ∈ wd m, K.lk ([false, true] ++ g ++ p.reverse ++ lc (look p (pairTree m z)) ++ [false]) =
        (fun w => lamK (lam (KT.val g)) (KT.val w) (((tbits z).map some ++ [none])[KT.val w]?)) p.reverse := by
      intro p hp
      have hpm := length_of_mem_wd hp
      rw [look_pairTree hzm hpm, hK, (accK_l hg (by simpa using hpm) (length_lc _)).1, decL_lc]
    rw [List.map_congr_left h1]
    refine (sum_wd_reverse m fun w => lamK (lam (KT.val g)) (KT.val w)
      (((tbits z).map some ++ [none])[KT.val w]?)).trans ?_
    refine (sum_wd m fun i => lamK (lam (KT.val g)) i (((tbits z).map some ++ [none])[i]?)).trans ?_
    rw [← Finset.sum_subset (Finset.range_mono hNm), Finset.sum_range, Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rcases Option.eq_none_or_eq_some (((tbits z).map some ++ [none])[(i : ℕ)]?) with hc | ⟨γ, hc⟩
      · simp [codeB, hc, lamK]
      · rw [Finset.sum_eq_single γ]
        · simp [codeB, hc, lamK, i.2]
        · intro c _ hne
          simp only [codeB, hc, Option.some.injEq]
          rw [if_neg hne.symm, mul_zero]
        · simp
    · intro i _ hi
      exact lamK_ge _ (by simpa using hi) _
  have hloop := loopF_kv (θ := θ) (M := M) (m := m) (T := pairTree m z) (κ := K.lk) (S := {q | K.InB 1 q})
    (E := fun g => ser (codeB R N (tbits z)) (P g)) (a := fun g => ∑ i, lam g i * codeB R N (tbits z) i) (k := k)
    (hE (codeB R N (tbits z)))
    (fun g l r hg hl hr => accK_k hg hl hr) ha
    (fun g p c hg hp hc => (accK_l (γ := MvPolynomial.constantCoeff (P o)) (k := k) (lam := lam) hg hp hc).2) hT
    (2 * (d - 1) + 1) (d - 1) [out] (by simp) (by simpa using hout)
  have h1 := KV.mul (κ := K.lk) (S := {q | K.InB 1 q}) (Gives.quote (θ := θ) (ofBits [true, false]) z) (by
    rw [path_ofBits]
    exact (accK_c (M := M) (m := m) (γ := MvPolynomial.constantCoeff (P o)) (k := k) (lam := lam)).2)
  rw [path_ofBits, hK, accK_c.1, ← hK] at h1
  have h2 := KV.app_gives (κ := K.lk) (S := {q | K.InB 1 q}) (p := (loopF M m).code)
    (Gives.cons (Gives.quote (θ := θ) (loopF M m).code z) (Gives.cons (Gives.quote (num (d - 1)) z)
      (Gives.cons (Gives.quote (listT ([out].map ofBits)) z) (treeF_gives m z)))) (by
        rw [Fm.ofTree_code]
        exact hloop)
  refine ((KV.either h1 h2).mono ?_).congr ?_
  · have e : 2 * (d - 1) + 1 + 1 = 2 * d := by omega
    rw [e]
    have h4 : d * (800 * (M + m) + 4000) = 2 * d * (400 * (M + m) + 2000) := by ring
    have h5 : m * (40 * (z.size + 2) + 10) = 40 * ((z.size + 2) * m) + 10 * m := by ring
    have h6 : (z.size + 2) * (40 * m + 60) = 40 * ((z.size + 2) * m) + 60 * (z.size + 2) := by ring
    omega
  · rw [sum_coeff_line _ _ _ _ hd, List.map_singleton, hval]
end NS1
end

-- Nc.Acc.Main
section
namespace NS1
open _root_.NS1.Tree
section Size
theorem size_quote (c : Tree) : (Fm.quote c).code.size = c.size + 2 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_id : Fm.id.code.size = 5 := by
  simp only [Fm.code, Tree.size, size_num]
theorem size_hd (a : Fm) : (Fm.hd a).code.size = a.code.size + 6 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_tl (a : Fm) : (Fm.tl a).code.size = a.code.size + 8 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_cons (a b : Fm) : (Fm.cons a b).code.size = a.code.size + b.code.size + 11 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_ite (a b c : Fm) : (Fm.ite a b c).code.size = a.code.size + b.code.size + c.code.size + 14 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_run (a b : Fm) : (Fm.run a b).code.size = a.code.size + b.code.size + 15 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_guess : Fm.guess.code.size = 17 := by
  simp only [Fm.code, Tree.size, size_num]
theorem size_mul (a : Fm) : (Fm.mul a).code.size = a.code.size + 22 := by
  simp only [Fm.code, Tree.size, size_num]; ring
theorem size_app (p : Tree) (e : Fm) : (app p e).code.size = p.size + e.code.size + 17 := by
  rw [app, size_run, size_quote]; ring
theorem size_lett (e b : Fm) : (lett e b).code.size = b.code.size + e.code.size + 17 := by
  rw [lett, size_run, size_quote]; ring
theorem size_gwd (M : ℕ) : (gwd M).code.size = 50 * M + 3 := by
  induction M with
  | zero => simp [gwd, size_quote, Tree.size]
  | succ M ih =>
    rw [gwd, size_cons, size_ite, size_guess, size_quote, size_quote, ih]
    simp only [one, Tree.size]
    ring
theorem size_walkF (m : ℕ) : (walkF m).code.size = (stepW.code.size + 17) * m + 5 := by
  induction m with
  | zero => simp [walkF, size_id]
  | succ m ih =>
    rw [walkF, size_lett, ih]
    ring
theorem size_pairsF (m : ℕ) (l : Fm) : (pairsF m l).code.size = l.code.size + (2 * pairB.code.size + 30) * m := by
  induction m generalizing l with
  | zero => simp [pairsF]
  | succ m ih =>
    rw [pairsF, ih, size_app, size_cons, size_quote]
    ring
theorem size_accF : ∃ c : ℕ, ∀ (M m d : ℕ) (out : List Bool), out.length = M →
    (accF M m d out).code.size ≤ c * (M + m + 1) + 2 * d := by
  obtain ⟨c1, hc1⟩ : ∃ n, n = stepW.code.size := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ n, n = leafB.code.size := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ n, n = intB.code.size := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ n, n = pairB.code.size := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ n, n = (wordB lt0 lt1).code.size := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ n, n = lt2.size := ⟨_, rfl⟩
  obtain ⟨c7, hc7⟩ : ∃ n, n = (ofBits [true, false]).size := ⟨_, rfl⟩
  obtain ⟨c8, hc8⟩ : ∃ n, n = Fm.fail.code.size := ⟨_, rfl⟩
  have hloop : ∀ M m, (loopF M m).code.size ≤ 200 * M + (c1 + 17) * m + (c2 + c3 + c8 + 500) := by
    intro M m
    rw [loopF, size_ite, size_ite, leafF, intF, size_lett, size_ite, size_lett, size_cons, size_cons, size_cons, size_lett,
      size_cons, size_gwd, size_walkF]
    simp only [size_hd, size_tl, size_id, size_guess, size_quote, Tree.size, ← hc1, ← hc2, ← hc3, ← hc8]
    omega
  refine ⟨2 * (200 + c1 + 17 + c2 + c3 + c8 + 500) + (2 * c4 + 30) + 2 * c5 + c6 + c7 + 500, fun M m d out ho => ?_⟩
  have h1 := hloop M m
  have h2 := size_ofBits out
  rw [ho] at h2
  rw [accF, size_ite, size_mul, size_app, size_cons, size_cons, size_cons, treeF, size_hd, size_pairsF, size_app, size_cons,
    size_cons]
  simp only [size_guess, size_quote, size_id, size_num, ← hc4, ← hc5, ← hc6, ← hc7, List.map_cons, List.map_nil, listT,
    Tree.size]
  have h3 : (c1 + 17) * m ≤ (c1 + 17) * (M + m + 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : (2 * c4 + 30) * m ≤ (2 * c4 + 30) * (M + m + 1) := Nat.mul_le_mul_left _ (by omega)
  have h5 : c2 + c3 + c8 + 500 ≤ (c2 + c3 + c8 + 500) * (M + m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h6 : 2 * c5 + c6 + c7 + 400 ≤ (2 * c5 + c6 + c7 + 400) * (M + m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h7 : (2 * (200 + c1 + 17 + c2 + c3 + c8 + 500) + (2 * c4 + 30) + 2 * c5 + c6 + c7 + 500) * (M + m + 1) =
      400 * (M + m + 1) + 2 * ((c1 + 17) * (M + m + 1)) + 2 * ((c2 + c3 + c8 + 500) * (M + m + 1)) +
      (2 * c4 + 30) * (M + m + 1) + (2 * c5 + c6 + c7 + 400) * (M + m + 1) + 100 * (M + m + 1) := by ring
  omega
end Size
end NS1
end
-- Nc.RunWord
section
namespace Nc
section Emit
variable {Γ S J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
theorem emit_appendR (o o' : List (Letter S J Γ)) (z : Ch S J) : emit (o ++ o') z = emit o z ++ emit o' z := by
  unfold emit
  rw [List.reduceOption_append, proj_append]
@[simp] theorem emit_nil (z : Ch S J) : emit ([] : List (Letter S J Γ)) z = [] := rfl
@[simp] theorem emit_none (z : Ch S J) : emit ([none] : List (Letter S J Γ)) z = [] := rfl
theorem emit_some (z z' : Ch S J) (γ : Γ) :
    emit ([some (z', γ)] : List (Letter S J Γ)) z = if z' = z then [γ] else [] := by
  unfold emit
  rw [List.reduceOption_cons_of_some, List.reduceOption_nil, proj_cons, proj_nil]
theorem emit_length_le (o : List (Letter S J Γ)) (z : Ch S J) : (emit o z).length ≤ o.length := by
  induction o with
  | nil => simp
  | cons a o ih =>
    rw [← List.singleton_append, emit_appendR, List.length_append, List.length_append]
    have : (emit [a] z).length ≤ 1 := by
      rcases a with _ | ⟨z', γ⟩
      · simp
      · rw [emit_some]
        split_ifs <;> simp
    simpa using Nat.add_le_add this ih
theorem emit_getElem (o : List (Letter S J Γ)) (z : Ch S J) (τ : ℕ) (γ : Γ) (h : o[τ]? = some (some (z, γ))) :
    (emit o z)[(emit (o.take τ) z).length]? = some γ := by
  have hτ : τ < o.length := (List.getElem?_eq_some_iff.1 h).1
  have ho : o = o.take τ ++ ([some (z, γ)] ++ o.drop (τ + 1)) := by
    conv_lhs => rw [← List.take_append_drop τ o, List.drop_eq_getElem_cons hτ]
    rw [(List.getElem?_eq_some_iff.1 h).2]
    rfl
  conv_lhs => rw [ho]
  rw [emit_appendR, emit_appendR, emit_some, if_pos rfl, List.take_append_of_le_length (by simp; omega),
    List.take_take, min_self, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl
theorem exists_emit (o : List (Letter S J Γ)) (z : Ch S J) (p : ℕ) (hp : p < (emit o z).length) :
    ∃ τ γ, τ < o.length ∧ o[τ]? = some (some (z, γ)) ∧ (emit (o.take τ) z).length = p := by
  induction o using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton o a ih =>
    by_cases h : p < (emit o z).length
    · obtain ⟨τ, γ, h1, h2, h3⟩ := ih h
      refine ⟨τ, γ, by simp; omega, ?_, ?_⟩
      · rw [List.getElem?_append_left h1, h2]
      · rw [List.take_append_of_le_length h1.le, h3]
    · rw [emit_appendR, List.length_append] at hp
      rcases a with _ | ⟨z', γ⟩
      · simp at hp
        omega
      · rw [emit_some] at hp
        split_ifs at hp with hz
        · subst hz
          refine ⟨o.length, γ, by simp, by simp, ?_⟩
          rw [List.take_append_of_le_length le_rfl, List.take_length]
          simp at hp
          omega
        · simp at hp
          omega
end Emit
section Code
variable {Γ : Type*}
def wordOf (v : List (List Γ)) : List (Option Γ) := v.flatMap fun l => l.map some ++ [none]
theorem wordOf_cons (l : List Γ) (v : List (List Γ)) : wordOf (l :: v) = l.map some ++ none :: wordOf v := by
  simp [wordOf]
theorem wordOf_append (v v' : List (List Γ)) : wordOf (v ++ v') = wordOf v ++ wordOf v' := by
  simp [wordOf]
theorem length_wordOf (v : List (List Γ)) : (wordOf v).length = (v.map List.length).sum + v.length := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    rw [wordOf_cons]
    simp [ih]
    omega
variable {n : ℕ}
def base (u : Fin n → List Γ) (k : ℕ) : ℕ := (wordOf ((List.ofFn u).take k)).length
@[simp] theorem base_zero (u : Fin n → List Γ) : base u 0 = 0 := by simp [base, wordOf]
theorem base_succ (u : Fin n → List Γ) (k : Fin n) : base u (k + 1) = base u k + (u k).length + 1 := by
  unfold base
  rw [List.take_add_one, wordOf_append, List.length_append]
  simp [wordOf]
  omega
theorem ofFn_split (u : Fin n → List Γ) (k : Fin n) :
    List.ofFn u = (List.ofFn u).take k ++ u k :: (List.ofFn u).drop (k + 1) := by
  have hk : (k : ℕ) < (List.ofFn u).length := by simp
  conv_lhs => rw [← List.take_append_drop k (List.ofFn u), List.drop_eq_getElem_cons hk]
  simp
theorem wordOf_getElem (u : Fin n → List Γ) (k : Fin n) (p : ℕ) :
    (wordOf (List.ofFn u))[base u k + p]? =
      ((u k).map some ++ none :: wordOf ((List.ofFn u).drop (k + 1)))[p]? := by
  conv_lhs => rw [ofFn_split u k]
  rw [wordOf_append, wordOf_cons, List.getElem?_append_right (by simp [base])]
  simp [base]
theorem base_add_lt (u : Fin n → List Γ) (k : Fin n) :
    base u k + (u k).length < (wordOf (List.ofFn u)).length := by
  conv_rhs => rw [ofFn_split u k]
  rw [wordOf_append, wordOf_cons, List.length_append, List.length_append, List.length_cons, List.length_map]
  unfold base
  omega
theorem eq_of_prefix (l m : List Γ) (r : List (Option Γ))
    (h : ∀ p ≤ m.length, (l.map some ++ none :: r)[p]? = (m.map some ++ [none])[p]?) : l = m := by
  induction m generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons a l =>
      have := h 0 (by simp)
      simp at this
  | cons b m ih =>
    have h0 := h 0 (by simp)
    cases l with
    | nil => simp at h0
    | cons a l =>
      simp at h0
      subst h0
      rw [ih l fun p hp => ?_]
      have := h (p + 1) (by simpa using hp)
      simpa using this
theorem eq_of_read (u v : Fin n → List Γ)
    (h : ∀ k : Fin n, ∀ p ≤ (v k).length,
      (wordOf (List.ofFn u))[base v k + p]? = ((v k).map some ++ [none])[p]?) : u = v := by
  have key : ∀ m : ℕ, ∀ k : Fin n, k.1 = m → u k = v k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rintro k rfl
      have hb : base u k = base v k := by
        unfold base
        congr 2
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_take, List.getElem_ofFn]
          simp only [List.length_take, List.length_ofFn] at h1
          exact ih i (by omega) _ rfl
      refine eq_of_prefix (u k) (v k) (wordOf ((List.ofFn u).drop (k + 1))) fun p hp => ?_
      rw [← wordOf_getElem, hb, h k p hp]
  exact funext fun k => key k k rfl
def code [DecidableEq Γ] (N : ℕ) (u : Fin n → List Γ) (b : Fin N × Option Γ) : Bool :=
  decide ((wordOf (List.ofFn u))[b.1.1]? = some b.2)
end Code
end Nc
end

-- Nc.RunGood
section
namespace Nc
open Finset
section Path
variable {F : Type*} [CommRing F] {Q A : Type*} [Fintype Q] [DecidableEq Q]
theorem prod_ofFn_apply (mu : A → Matrix Q Q F) (t : ℕ) (o : Fin t → A) (i e : Q) :
    ((List.ofFn o).map mu).prod i e = ∑ q : Fin (t + 1) → Q,
      if q 0 = i ∧ q (Fin.last t) = e then ∏ τ : Fin t, mu (o τ) (q τ.castSucc) (q τ.succ) else 0 := by
  induction t generalizing i with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) Q).symm.sum_comp]
    simp only [List.ofFn_zero, List.map_nil, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, Equiv.funUnique_symm_apply, uniqueElim_const]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | succ t ih =>
    have hR : (∑ q : Fin (t + 1 + 1) → Q, if q 0 = i ∧ q (Fin.last (t + 1)) = e then
        ∏ τ : Fin (t + 1), mu (o τ) (q τ.castSucc) (q τ.succ) else 0) =
        ∑ q : Fin (t + 1) → Q, if q (Fin.last t) = e then
          mu (o 0) i (q 0) * ∏ τ : Fin t, mu (o τ.succ) (q τ.castSucc) (q τ.succ) else 0 := by
      rw [← (Fin.consEquiv (fun _ => Q)).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Fin.consEquiv_apply, Fin.cons_zero, true_and, Fin.prod_univ_succ, Fin.castSucc_zero,
          Fin.cons_succ, ← Fin.succ_last, ← Fin.succ_castSucc]
      · intro b _ hb
        refine Finset.sum_eq_zero fun q _ => if_neg ?_
        rintro ⟨h, -⟩
        exact hb (by simpa using h)
      · intro h
        exact absurd (mem_univ _) h
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, Matrix.mul_apply, hR]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (q 0)]
    · simp only [true_and, mul_ite, mul_zero]
    · intro b _ hb
      rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
end Path
variable {Γ S Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
variable {n t M N : ℕ}
def Ch.start : Ch S (Fin n) → Bool
  | .tp _ _ => true
  | .inp j => j.1 = 0
structure Good (i e : Q) (x : Fin N × Option Γ → Bool) (o : Fin t → Letter S (Fin n) Γ) (q : Fin (t + 1) → Q)
    (P : Ch S (Fin n) → Fin (t + 1) → Fin M) (c : S → Fin M → Option Γ) : Prop where
  first : q 0 = i
  last : q (Fin.last t) = e
  zero : ∀ z, z.start = true → (P z 0).1 = 0
  step : ∀ z τ, (P z (Fin.succ τ)).1 = (P z (Fin.castSucc τ)).1 + (emit [o τ] z).length
  link : ∀ j j' : Fin n, j'.1 = j.1 + 1 → (P (.inp j') 0).1 = (P (.inp j) (Fin.last t)).1 + 1
  write : ∀ s b τ γ, o τ = some (.tp s b, γ) → c s (P (.tp s b) (Fin.castSucc τ)) = some γ
  blank : ∀ s b p, P (.tp s b) (Fin.last t) ≤ p → c s p = none
  read : ∀ j τ γ, o τ = some (.inp j, γ) → ∃ h : (P (.inp j) (Fin.castSucc τ)).1 < N, x (⟨_, h⟩, some γ) = true
  sep : ∀ j, ∃ h : (P (.inp j) (Fin.last t)).1 < N, x (⟨_, h⟩, none) = true
section Forward
variable {i e : Q} {u : Fin n → List Γ} {o : Fin t → Letter S (Fin n) Γ} {q : Fin (t + 1) → Q}
  {P : Ch S (Fin n) → Fin (t + 1) → Fin M} {c : S → Fin M → Option Γ}
theorem emit_take_succ (o : Fin t → Letter S (Fin n) Γ) (z : Ch S (Fin n)) (τ : Fin t) :
    (emit ((List.ofFn o).take (τ + 1)) z).length =
      (emit ((List.ofFn o).take τ) z).length + (emit [o τ] z).length := by
  rw [List.take_add_one, emit_appendR, List.length_append]
  simp
def place0 (o : Fin t → Letter S (Fin n) Γ) : Ch S (Fin n) → ℕ
  | .tp _ _ => 0
  | .inp j => base (fun j => emit (List.ofFn o) (.inp j)) j
theorem Good.place {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (z : Ch S (Fin n)) (τ : Fin (t + 1)) :
    (P z τ).1 = (P z 0).1 + (emit ((List.ofFn o).take τ) z).length := by
  induction τ using Fin.induction with
  | zero => simp
  | succ τ ih =>
    rw [h.step, ih, Fin.val_succ, emit_take_succ, Fin.val_castSucc]
    omega
theorem Good.place_last {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (z : Ch S (Fin n)) :
    (P z (Fin.last t)).1 = (P z 0).1 + (emit (List.ofFn o) z).length := by
  rw [h.place, Fin.val_last, List.take_of_length_le (by simp)]
theorem Good.place_zero {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (z : Ch S (Fin n)) :
    (P z 0).1 = place0 o z := by
  rcases z with ⟨s, b⟩ | j
  · exact h.zero _ rfl
  · have key : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → (P (.inp j) 0).1 = place0 o (.inp j) := by
      intro m
      induction m with
      | zero =>
        intro j hj
        rw [h.zero _ (by simp [Ch.start, hj]), place0, hj, base_zero]
      | succ m ih =>
        intro j hj
        have hm : m < n := by have := j.2; omega
        have hb := base_succ (fun j => emit (List.ofFn o) (.inp j)) ⟨m, hm⟩
        rw [h.link ⟨m, hm⟩ j hj, h.place_last, ih ⟨m, hm⟩ rfl, place0, place0, hj, hb]
    exact key j j rfl
theorem Good.contents {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c) (s : S) (b : Bool) (p : Fin M) :
    c s p = (emit (List.ofFn o) (.tp s b))[p.1]? := by
  by_cases hp : p.1 < (emit (List.ofFn o) (.tp s b)).length
  · obtain ⟨τ, γ, h1, h2, h3⟩ := exists_emit _ _ _ hp
    rw [List.length_ofFn] at h1
    have ho : o ⟨τ, h1⟩ = some (.tp s b, γ) := by
      simpa [List.getElem?_ofFn, h1] using h2
    have hw := h.write s b ⟨τ, h1⟩ γ ho
    have hP : P (.tp s b) (Fin.castSucc ⟨τ, h1⟩) = p := by
      apply Fin.ext
      rw [h.place, h.zero _ rfl, Fin.val_castSucc, zero_add, h3]
    rw [hP] at hw
    have := emit_getElem _ _ _ _ h2
    rw [h3] at this
    rw [hw, this]
  · rw [List.getElem?_eq_none (by omega), h.blank s b p]
    rw [Fin.le_def, h.place_last, h.zero _ rfl]
    omega
theorem Good.matched (hM : t < M) (h : Good i e (code N u) o q P c) : Matched (List.ofFn o) u := by
  constructor
  · intro s
    apply List.ext_getElem?
    intro p
    by_cases hp : p < M
    · rw [← h.contents s false ⟨p, hp⟩, ← h.contents s true ⟨p, hp⟩]
    · have h1 := emit_length_le (List.ofFn o) (.tp s false)
      have h2 := emit_length_le (List.ofFn o) (.tp s true)
      rw [List.length_ofFn] at h1 h2
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · have : u = fun j => emit (List.ofFn o) (.inp j) := by
      refine eq_of_read u _ fun k p hp => ?_
      rcases hp.lt_or_eq with hp | hp
      · obtain ⟨τ, γ, h1, h2, h3⟩ := exists_emit _ _ _ hp
        rw [List.length_ofFn] at h1
        have ho : o ⟨τ, h1⟩ = some (.inp k, γ) := by
          simpa [List.getElem?_ofFn, h1] using h2
        obtain ⟨hN, hx⟩ := h.read k ⟨τ, h1⟩ γ ho
        have hP : (P (.inp k) (Fin.castSucc ⟨τ, h1⟩)).1 = base (fun j => emit (List.ofFn o) (.inp j)) k + p := by
          rw [h.place, h.place_zero, Fin.val_castSucc, h3]
          rfl
        have hx' := of_decide_eq_true hx
        simp only [hP] at hx'
        have hg := emit_getElem _ _ _ _ h2
        rw [h3] at hg
        rw [hx', List.getElem?_append_left (by simpa using hp), List.getElem?_map, hg]
        rfl
      · obtain ⟨hN, hx⟩ := h.sep k
        have hP : (P (.inp k) (Fin.last t)).1 = base (fun j => emit (List.ofFn o) (.inp j)) k + p := by
          rw [h.place_last, h.place_zero, hp]
          rfl
        have hx' := of_decide_eq_true hx
        simp only [hP] at hx'
        rw [hx', hp, List.getElem?_append_right (by simp)]
        simp
    intro j
    rw [this]
end Forward
section Backward
variable {i e : Q} {u : Fin n → List Γ} {o : Fin t → Letter S (Fin n) Γ} {q : Fin (t + 1) → Q}
theorem emit_take_le (o : Fin t → Letter S (Fin n) Γ) (z : Ch S (Fin n)) (τ : ℕ) :
    (emit ((List.ofFn o).take τ) z).length ≤ (emit (List.ofFn o) z).length := by
  conv_rhs => rw [← List.take_append_drop τ (List.ofFn o), emit_appendR, List.length_append]
  omega
theorem place_lt (hM : N + t < M) (hN : (wordOf (List.ofFn u)).length ≤ N)
    (hu : ∀ j, emit (List.ofFn o) (.inp j) = u j) (z : Ch S (Fin n)) (τ : ℕ) :
    place0 o z + (emit ((List.ofFn o).take τ) z).length < M := by
  have h1 := emit_take_le o z τ
  rcases z with ⟨s, b⟩ | j
  · have h2 := emit_length_le (List.ofFn o) (.tp s b)
    rw [List.length_ofFn] at h2
    simp only [place0]
    omega
  · have h2 := base_add_lt u j
    have h3 : (fun j => emit (List.ofFn o) (.inp j)) = u := funext hu
    simp only [place0, h3]
    rw [hu] at h1
    omega
theorem exists_good (hM : N + t < M) (hN : (wordOf (List.ofFn u)).length ≤ N) (h : Matched (List.ofFn o) u)
    (hi : q 0 = i) (he : q (Fin.last t) = e) :
    ∃ (P : Ch S (Fin n) → Fin (t + 1) → Fin M) (c : S → Fin M → Option Γ), Good i e (code N u) o q P c := by
  have h3 : (fun j => emit (List.ofFn o) (.inp j)) = u := funext h.2
  refine ⟨fun z τ => ⟨_, place_lt hM hN h.2 z τ⟩, fun s p => (emit (List.ofFn o) (.tp s false))[p.1]?,
    hi, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases z with ⟨s, b⟩ | j
    · simp [place0]
    · have : j.1 = 0 := by simpa [Ch.start] using hz
      simp [place0, this]
  · intro z τ
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [emit_take_succ]
    omega
  · intro j j' hj
    simp only [Fin.val_zero, List.take_zero, emit_nil, List.length_nil, add_zero, Fin.val_last, place0, h3]
    rw [List.take_of_length_le (by simp), h.2, hj, base_succ]
  · intro s b τ γ ho
    have hL : (List.ofFn o)[τ.1]? = some (some (.tp s b, γ)) := by simp [ho]
    have := emit_getElem _ _ _ _ hL
    simp only [place0, Fin.val_castSucc, zero_add]
    cases b
    · exact this
    · rw [h.1 s]
      exact this
  · intro s b p hp
    rw [Fin.le_def] at hp
    simp only [place0, Fin.val_last, zero_add] at hp
    rw [List.take_of_length_le (by simp)] at hp
    apply List.getElem?_eq_none
    cases b
    · exact hp
    · rw [h.1 s]
      exact hp
  · intro j τ γ ho
    have hL : (List.ofFn o)[τ.1]? = some (some (.inp j, γ)) := by simp [ho]
    have hg := emit_getElem _ _ _ _ hL
    rw [h.2] at hg
    have hlt := (List.getElem?_eq_some_iff.1 hg).1
    have hb := base_add_lt u j
    simp only [place0, h3, Fin.val_castSucc]
    refine ⟨by omega, ?_⟩
    unfold code
    rw [decide_eq_true_eq, wordOf_getElem, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hg]
    rfl
  · intro j
    have hb := base_add_lt u j
    have hP : place0 o (.inp j) + (emit ((List.ofFn o).take (Fin.last t).1) (.inp j)).length =
        base u j + (u j).length := by
      simp only [place0, h3, Fin.val_last]
      rw [List.take_of_length_le (by simp), h.2]
    refine ⟨lt_of_eq_of_lt hP (by omega), ?_⟩
    unfold code
    rw [decide_eq_true_eq]
    simp only [hP]
    rw [wordOf_getElem, List.getElem?_append_right (by simp)]
    simp
end Backward
end Nc
end

-- Nc.FinDom
section
namespace Nc
open Finset MvPolynomial
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D : Type*} [Fintype D] [DecidableEq D] {E : D → Type*} [∀ d, Fintype (E d)] [∀ d, DecidableEq (E d)]
variable {θ : Type*} [Fintype θ] [DecidableEq θ]
def hot (g : ∀ d, E d) (p : Σ d, E d) : Bool := decide (g p.1 = p.2)
omit [Fintype D] [DecidableEq D] [∀ d, Fintype (E d)] in
theorem hot_injective : Function.Injective (hot (E := E)) := by
  intro g g' e
  funext d
  have := congrFun e ⟨d, g d⟩
  simp only [hot, decide_true] at this
  exact (of_decide_eq_true this.symm).symm
def fdSum (lits : θ → List ((ι ⊕ Σ d, E d) × Bool)) (w : θ → F) (x : ι → Bool) : F :=
  ∑ g : ∀ d, E d, ∏ i, if ∀ l ∈ lits i, Sum.elim x (hot g) l.1 = l.2 then w i else 1
noncomputable def fdLits (lits : θ → List ((ι ⊕ Σ d, E d) × Bool)) :
    θ ⊕ D ⊕ ((Σ d, E d) × (Σ d, E d)) → List ((ι ⊕ Σ d, E d) × Bool)
  | Sum.inl i => lits i
  | Sum.inr (Sum.inl d) => (univ : Finset (E d)).toList.map fun e => (Sum.inr ⟨d, e⟩, false)
  | Sum.inr (Sum.inr (p, q)) => [(Sum.inr p, true), (Sum.inr q, true)]
def fdWt (w : θ → F) : θ ⊕ D ⊕ ((Σ d, E d) × (Σ d, E d)) → F
  | Sum.inl i => w i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (p, q)) => if p.1 = q.1 ∧ p ≠ q then 0 else 1
omit [Fintype ι] [DecidableEq ι] [DecidableEq θ] in
theorem fdSum_eq (lits : θ → List ((ι ⊕ Σ d, E d) × Bool)) (w : θ → F) (x : ι → Bool) :
    fdSum lits w x = wideSum (fdLits lits) (fdWt w) x := by
  unfold fdSum wideSum
  refine Finset.sum_of_injOn hot hot_injective.injOn (fun _ _ => mem_univ _) ?_ ?_
  · intro a _ ha
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    by_cases hex : ∀ d, ∃ e, a ⟨d, e⟩ = true
    · choose g hg using hex
      have hne : a ≠ hot g := fun h => ha ⟨g, mem_univ _, h.symm⟩
      obtain ⟨⟨d, e⟩, he⟩ := Function.ne_iff.1 hne
      have hde : g d ≠ e := by
        rintro rfl
        exact he (by simp [hot, hg])
      have hat : a ⟨d, e⟩ = true := by
        simpa [hot, hde] using he
      have : (∏ q : (Σ d, E d) × (Σ d, E d),
          if ∀ l ∈ fdLits lits (Sum.inr (Sum.inr q)), Sum.elim x a l.1 = l.2 then
            fdWt (E := E) w (Sum.inr (Sum.inr q)) else 1) = 0 := by
        refine Finset.prod_eq_zero (mem_univ (⟨d, e⟩, ⟨d, g d⟩)) ?_
        have hpq : (⟨d, e⟩ : Σ d, E d) ≠ ⟨d, g d⟩ := by
          intro h
          exact hde (eq_of_heq (Sigma.mk.inj h).2).symm
        simp [fdLits, fdWt, hat, hg, hpq]
      rw [this, mul_zero, mul_zero]
    · push Not at hex
      obtain ⟨d, hd⟩ := hex
      have : (∏ d : D, if ∀ l ∈ fdLits lits (Sum.inr (Sum.inl d)), Sum.elim x a l.1 = l.2 then
            fdWt (E := E) w (Sum.inr (Sum.inl d)) else 1) = 0 := by
        refine Finset.prod_eq_zero (mem_univ d) ?_
        rw [if_pos]
        · rfl
        · intro l hl
          simp only [fdLits, List.mem_map, Finset.mem_toList, mem_univ, true_and] at hl
          obtain ⟨e, rfl⟩ := hl
          simpa using hd e
      rw [this, zero_mul, mul_zero]
  · intro g _
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    have h1 : (∏ d : D, if ∀ l ∈ fdLits lits (Sum.inr (Sum.inl d)), Sum.elim x (hot g) l.1 = l.2 then
            fdWt (E := E) w (Sum.inr (Sum.inl d)) else 1) = 1 := by
      refine Finset.prod_eq_one fun d _ => if_neg fun h => ?_
      have := h (Sum.inr ⟨d, g d⟩, false) (by simp [fdLits])
      simp [hot] at this
    have h2 : (∏ q : (Σ d, E d) × (Σ d, E d),
          if ∀ l ∈ fdLits lits (Sum.inr (Sum.inr q)), Sum.elim x (hot g) l.1 = l.2 then
            fdWt (E := E) w (Sum.inr (Sum.inr q)) else 1) = 1 := by
      refine Finset.prod_eq_one ?_
      rintro ⟨⟨d, e⟩, ⟨d', e'⟩⟩ _
      split_ifs with h
      · simp only [fdLits, List.forall_mem_cons, Sum.elim_inr, hot, decide_eq_true_eq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp only [fdWt]
        refine if_neg ?_
        rintro ⟨hd, hne⟩
        subst hd
        exact hne rfl
      · rfl
    rw [h1, h2, mul_one, mul_one]
    rfl
omit [Fintype ι] [DecidableEq ι] [DecidableEq θ] in
theorem fdSum_elim {θ' : Type*} [Fintype θ'] (lits : θ → List ((ι ⊕ Σ d, E d) × Bool)) (w : θ → F)
    (lits' : θ' → List ((ι ⊕ Σ d, E d) × Bool)) (w' : θ' → F) (x : ι → Bool) (c : F)
    (h : ∀ g : ∀ d, E d, (∏ i, if ∀ l ∈ lits' i, Sum.elim x (hot g) l.1 = l.2 then w' i else 1) = c) :
    fdSum (Sum.elim lits lits') (Sum.elim w w') x = fdSum lits w x * c := by
  unfold fdSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.prod_sum_type, ← h g]
  rfl
section Proj
variable {F ι D θ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {E : D → Type}
  [∀ d, Fintype (E d)] [∀ d, DecidableEq (E d)] [Fintype θ] {G : ∀ S, MvPolynomial (Fin S × Fin S) F} {κ : ℕ}
end Proj
end Nc
end

-- Nc.RunSum
section
namespace Nc
open Finset
variable {F : Type*} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
variable {n t M N : ℕ}
abbrev RD (S : Type) (n t M : ℕ) : Type := Fin t ⊕ Fin (t + 1) ⊕ (Ch S (Fin n) × Fin (t + 1)) ⊕ (S × Fin M)
instance : DecidableEq (RD S n t M) :=
  haveI : DecidableEq ((Ch S (Fin n) × Fin (t + 1)) ⊕ (S × Fin M)) := inferInstance
  haveI : DecidableEq (Fin (t + 1) ⊕ (Ch S (Fin n) × Fin (t + 1)) ⊕ (S × Fin M)) := instDecidableEqSum
  instDecidableEqSum
abbrev RE (Γ S Q : Type) (n t M : ℕ) : RD S n t M → Type
  | .inl _ => Letter S (Fin n) Γ
  | .inr (.inl _) => Q
  | .inr (.inr (.inl _)) => Fin M
  | .inr (.inr (.inr _)) => Option Γ
instance : ∀ d : RD S n t M, Fintype (RE Γ S Q n t M d)
  | .inl _ => inferInstanceAs (Fintype (Letter S (Fin n) Γ))
  | .inr (.inl _) => inferInstanceAs (Fintype Q)
  | .inr (.inr (.inl _)) => inferInstanceAs (Fintype (Fin M))
  | .inr (.inr (.inr _)) => inferInstanceAs (Fintype (Option Γ))
instance : ∀ d : RD S n t M, DecidableEq (RE Γ S Q n t M d)
  | .inl _ => inferInstanceAs (DecidableEq (Letter S (Fin n) Γ))
  | .inr (.inl _) => inferInstanceAs (DecidableEq Q)
  | .inr (.inr (.inl _)) => inferInstanceAs (DecidableEq (Fin M))
  | .inr (.inr (.inr _)) => inferInstanceAs (DecidableEq (Option Γ))
abbrev RV (Γ S Q : Type) (n t M N : ℕ) : Type := (Fin N × Option Γ) ⊕ Σ d, RE Γ S Q n t M d
def vEm (τ : Fin t) (a : Letter S (Fin n) Γ) : RV Γ S Q n t M N := .inr ⟨.inl τ, a⟩
def vSt (τ : Fin (t + 1)) (q : Q) : RV Γ S Q n t M N := .inr ⟨.inr (.inl τ), q⟩
def vPl (z : Ch S (Fin n)) (τ : Fin (t + 1)) (m : Fin M) : RV Γ S Q n t M N := .inr ⟨.inr (.inr (.inl (z, τ))), m⟩
def vCt (s : S) (p : Fin M) (x : Option Γ) : RV Γ S Q n t M N := .inr ⟨.inr (.inr (.inr (s, p))), x⟩
abbrev RS (Γ S Q : Type) (n t : ℕ) : Type := Fin t × Letter S (Fin n) Γ × Q × Q
abbrev RH (Γ S : Type) (n t M : ℕ) : Type :=
  Bool ⊕ Ch S (Fin n) ⊕ (Ch S (Fin n) × Fin t × Fin M × Letter S (Fin n) Γ) ⊕ (Fin n × Fin n × Fin M) ⊕
    (S × Bool × Fin t × Γ × Fin M) ⊕ (S × Bool × Fin M × Fin M) ⊕ (Fin n × Fin t × Γ × Fin M) ⊕ (Fin n × Fin M)
def sLits : RS Γ S Q n t → List (RV Γ S Q n t M N × Bool)
  | (τ, a, q, q') => [(vEm τ a, true), (vSt τ.castSucc q, true), (vSt τ.succ q', true)]
def hLits (i e : Q) : RH Γ S n t M → List (RV Γ S Q n t M N × Bool)
  | .inl false => [(vSt 0 i, false)]
  | .inl true => [(vSt (Fin.last t) e, false)]
  | .inr (.inl z) => if h : 0 < M then [(vPl z 0 ⟨0, h⟩, false)] else []
  | .inr (.inr (.inl (z, τ, m, a))) => (vPl z τ.castSucc m, true) :: (vEm τ a, true) ::
      if h : m.1 + (emit [a] z).length < M then [(vPl z τ.succ ⟨_, h⟩, false)] else []
  | .inr (.inr (.inr (.inl (j, j', m)))) => (vPl (.inp j) (Fin.last t) m, true) ::
      if h : m.1 + 1 < M then [(vPl (.inp j') 0 ⟨_, h⟩, false)] else []
  | .inr (.inr (.inr (.inr (.inl (s, b, τ, γ, m))))) =>
      [(vEm τ (some (.tp s b, γ)), true), (vPl (.tp s b) τ.castSucc m, true), (vCt s m (some γ), false)]
  | .inr (.inr (.inr (.inr (.inr (.inl (s, b, m, p)))))) =>
      [(vPl (.tp s b) (Fin.last t) m, true), (vCt s p none, false)]
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, τ, γ, m))))))) =>
      (vEm τ (some (.inp j, γ)), true) :: (vPl (.inp j) τ.castSucc m, true) ::
        if h : m.1 < N then [(.inl (⟨_, h⟩, some γ), false)] else []
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (j, m))))))) => (vPl (.inp j) (Fin.last t) m, true) ::
      if h : m.1 < N then [(.inl (⟨_, h⟩, none), false)] else []
def active : RH Γ S n t M → Bool
  | .inr (.inl z) => z.start
  | .inr (.inr (.inr (.inl (j, j', _)))) => j'.1 = j.1 + 1
  | .inr (.inr (.inr (.inr (.inr (.inl (_, _, m, p)))))) => m ≤ p
  | _ => true
section Hard
variable (i e : Q) (x : Fin N × Option Γ → Bool) (g : ∀ d, RE Γ S Q n t M d)
def gEm (τ : Fin t) : Letter S (Fin n) Γ := g (.inl τ)
def gSt (τ : Fin (t + 1)) : Q := g (.inr (.inl τ))
def gPl (z : Ch S (Fin n)) (τ : Fin (t + 1)) : Fin M := g (.inr (.inr (.inl (z, τ))))
def gCt (s : S) (p : Fin M) : Option Γ := g (.inr (.inr (.inr (s, p))))
@[simp] theorem elim_vEm (τ : Fin t) (a : Letter S (Fin n) Γ) :
    Sum.elim x (hot g) (vEm τ a) = decide (gEm g τ = a) := rfl
@[simp] theorem elim_vSt (τ : Fin (t + 1)) (q : Q) :
    Sum.elim x (hot g) (vSt τ q) = decide (gSt g τ = q) := rfl
@[simp] theorem elim_vPl (z : Ch S (Fin n)) (τ : Fin (t + 1)) (m : Fin M) :
    Sum.elim x (hot g) (vPl z τ m) = decide (gPl g z τ = m) := rfl
@[simp] theorem elim_vCt (s : S) (p : Fin M) (y : Option Γ) :
    Sum.elim x (hot g) (vCt s p y) = decide (gCt g s p = y) := rfl
def Hard : Prop := ∀ r : RH Γ S n t M, active r = true → ¬ ∀ l ∈ hLits i e r, Sum.elim x (hot g) l.1 = l.2
theorem good_of_hard (h : Hard i e x g) : Good i e x (gEm g) (gSt g) (gPl g) (gCt g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hLits, active] using h (.inl false)
  · simpa [hLits, active] using h (.inl true)
  · intro z hz
    have hM : 0 < M := (Nat.zero_le _).trans_lt (gPl g z 0).2
    have := h (.inr (.inl z)) hz
    simp [hLits, hM] at this
    rw [this]
  · intro z τ
    have := h (.inr (.inr (.inl (z, τ, gPl g z τ.castSucc, gEm g τ)))) rfl
    by_cases hM : (gPl g z τ.castSucc).1 + (emit [gEm g τ] z).length < M
    · simp [hLits, hM] at this
      rw [this]
    · simp [hLits, hM] at this
  · intro j j' hj
    have := h (.inr (.inr (.inr (.inl (j, j', gPl g (.inp j) (Fin.last t)))))) (by simp [active, hj])
    by_cases hM : (gPl g (.inp j) (Fin.last t)).1 + 1 < M
    · simp [hLits, hM] at this
      rw [this]
    · simp [hLits, hM] at this
  · intro s b τ γ ho
    have := h (.inr (.inr (.inr (.inr (.inl (s, b, τ, γ, gPl g (.tp s b) τ.castSucc)))))) rfl
    simpa [hLits, ho] using this
  · intro s b p hp
    have := h (.inr (.inr (.inr (.inr (.inr (.inl (s, b, gPl g (.tp s b) (Fin.last t), p)))))))
      (by simpa [active] using hp)
    simpa [hLits] using this
  · intro j τ γ ho
    have := h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, τ, γ, gPl g (.inp j) τ.castSucc)))))))) rfl
    by_cases hN : (gPl g (.inp j) τ.castSucc).1 < N
    · refine ⟨hN, ?_⟩
      simpa [hLits, ho, hN] using this
    · simp [hLits, ho, hN] at this
  · intro j
    have := h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (j, gPl g (.inp j) (Fin.last t))))))))) rfl
    by_cases hN : (gPl g (.inp j) (Fin.last t)).1 < N
    · refine ⟨hN, ?_⟩
      simpa [hLits, hN] using this
    · simp [hLits, hN] at this
theorem hard_of_good (h : Good i e x (gEm g) (gSt g) (gPl g) (gCt g)) : Hard i e x g := by
  rintro ((_ | _) | z | ⟨z, τ, m, a⟩ | ⟨j, j', m⟩ | ⟨s, b, τ, γ, m⟩ | ⟨s, b, m, p⟩ | ⟨j, τ, γ, m⟩ | ⟨j, m⟩) hr hl
  · simp [hLits, h.first] at hl
  · simp [hLits, h.last] at hl
  · have hM : 0 < M := (Nat.zero_le _).trans_lt (gPl g z 0).2
    simp [hLits, hM] at hl
    exact hl (Fin.ext (h.zero z hr))
  · simp only [hLits, List.forall_mem_cons, elim_vPl, elim_vEm, decide_eq_true_eq] at hl
    obtain ⟨rfl, rfl, hl⟩ := hl
    have hs := h.step z τ
    have hM := (gPl g z τ.succ).2
    rw [hs] at hM
    rw [dif_pos hM] at hl
    simp at hl
    exact hl (Fin.ext hs)
  · simp only [hLits, List.forall_mem_cons, elim_vPl, decide_eq_true_eq] at hl
    obtain ⟨rfl, hl⟩ := hl
    have hs := h.link j j' (by simpa [active] using hr)
    have hM := (gPl g (.inp j') 0).2
    rw [hs] at hM
    rw [dif_pos hM] at hl
    simp at hl
    exact hl (Fin.ext hs)
  · simp only [hLits, List.forall_mem_cons, elim_vPl, elim_vEm, elim_vCt, decide_eq_true_eq,
      decide_eq_false_iff_not] at hl
    obtain ⟨ho, rfl, hl, -⟩ := hl
    exact hl (h.write s b τ γ ho)
  · simp only [hLits, List.forall_mem_cons, elim_vPl, elim_vCt, decide_eq_true_eq,
      decide_eq_false_iff_not] at hl
    obtain ⟨rfl, hl, -⟩ := hl
    exact hl (h.blank s b p (by simpa [active] using hr))
  · simp only [hLits, List.forall_mem_cons, elim_vPl, elim_vEm, decide_eq_true_eq] at hl
    obtain ⟨ho, rfl, hl⟩ := hl
    obtain ⟨hN, hx⟩ := h.read j τ γ ho
    rw [dif_pos hN] at hl
    simp [hx] at hl
  · simp only [hLits, List.forall_mem_cons, elim_vPl, decide_eq_true_eq] at hl
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨hN, hx⟩ := h.sep j
    rw [dif_pos hN] at hl
    simp [hx] at hl
end Hard
def rLits (i e : Q) : RS Γ S Q n t ⊕ RH Γ S n t M → List (RV Γ S Q n t M N × Bool) := Sum.elim sLits (hLits i e)
def rWt (mu : Letter S (Fin n) Γ → Matrix Q Q F) : RS Γ S Q n t ⊕ RH Γ S n t M → F :=
  Sum.elim (fun r => mu r.2.1 r.2.2.1 r.2.2.2) fun r => if active r then 0 else 1
theorem prod_soft (mu : Letter S (Fin n) Γ → Matrix Q Q F) (x : Fin N × Option Γ → Bool)
    (g : ∀ d, RE Γ S Q n t M d) :
    (∏ r : RS Γ S Q n t, if ∀ l ∈ sLits (M := M) (N := N) r, Sum.elim x (hot g) l.1 = l.2 then
      mu r.2.1 r.2.2.1 r.2.2.2 else 1) = ∏ τ, mu (gEm g τ) (gSt g (Fin.castSucc τ)) (gSt g (Fin.succ τ)) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Finset.prod_eq_single (gEm g τ, gSt g (Fin.castSucc τ), gSt g (Fin.succ τ))]
  · rw [if_pos]
    simp [sLits]
  · rintro ⟨a, q, q'⟩ _ hne
    refine if_neg fun h => hne ?_
    simp only [sLits, List.forall_mem_cons, elim_vEm, elim_vSt, decide_eq_true_eq] at h
    rw [h.1, h.2.1, h.2.2.1]
  · intro h
    exact absurd (mem_univ _) h
open scoped Classical in
theorem prod_hard (i e : Q) (x : Fin N × Option Γ → Bool) (g : ∀ d, RE Γ S Q n t M d) :
    (∏ r : RH Γ S n t M, if ∀ l ∈ hLits i e r, Sum.elim x (hot g) l.1 = l.2 then
      (if active r then (0 : F) else 1) else 1) =
        if Good i e x (gEm g) (gSt g) (gPl g) (gCt g) then 1 else 0 := by
  split_ifs with hg
  · have hh := hard_of_good i e x g hg
    refine Finset.prod_eq_one fun r _ => ?_
    by_cases hr : active r = true
    · rw [if_neg (hh r hr)]
    · simp [hr]
  · have hh : ¬ Hard i e x g := fun h => hg (good_of_hard i e x g h)
    unfold Hard at hh
    push Not at hh
    obtain ⟨r, hr, hl⟩ := hh
    refine Finset.prod_eq_zero (mem_univ r) ?_
    rw [if_pos hl, if_pos hr]
end Nc
end

-- Nc.RunPerm
section
namespace Nc
open Finset MvPolynomial
section Degree
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
end Degree
section Count
theorem card_ChN (S : Type) [Fintype S] (n : ℕ) : Fintype.card (Ch S (Fin n)) = 2 * Fintype.card S + n := by
  have e : Ch S (Fin n) ≃ (S × Bool) ⊕ Fin n :=
    { toFun := fun z => match z with
        | .tp s b => .inl (s, b)
        | .inp j => .inr j
      invFun := fun y => match y with
        | .inl (s, b) => .tp s b
        | .inr j => .inp j
      left_inv := fun z => by cases z <;> rfl
      right_inv := fun y => by rcases y with ⟨s, b⟩ | j <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega
variable {Γ S Q : Type} [Fintype Γ] [Fintype S] [Fintype Q] {n t M N B : ℕ}
theorem card_letter_le (hΓ : Fintype.card Γ ≤ B) (hS : Fintype.card S ≤ B) (hn : n ≤ B) (hB : 1 ≤ B) :
    Fintype.card (Letter S (Fin n) Γ) ≤ 4 * B ^ 2 := by
  rw [Fintype.card_option, Fintype.card_prod, card_ChN]
  calc (2 * Fintype.card S + n) * Fintype.card Γ + 1 ≤ (2 * B + B) * B + 1 * 1 := by gcongr
    _ ≤ (2 * B + B) * B + B * B := by gcongr
    _ = 4 * B ^ 2 := by ring
theorem card_RD_le (hS : Fintype.card S ≤ B) (hn : n ≤ B) (ht : t + 1 ≤ B) (hM : M ≤ B) (hB : 1 ≤ B) :
    Fintype.card (RD S n t M) ≤ 6 * B ^ 2 := by
  have ht' : t ≤ B := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_ChN]
  calc t + (t + 1 + ((2 * Fintype.card S + n) * (t + 1) + Fintype.card S * M))
      ≤ B * 1 + (B * 1 + ((2 * B + B) * B + B * B)) := by
        rw [mul_one]; gcongr
    _ ≤ B * B + (B * B + ((2 * B + B) * B + B * B)) := by gcongr
    _ = 6 * B ^ 2 := by ring
theorem card_RE_le [DecidableEq Γ] [DecidableEq S] [DecidableEq Q] (hΓ : Fintype.card Γ + 1 ≤ B)
    (hS : Fintype.card S ≤ B) (hQ : Fintype.card Q ≤ B) (hn : n ≤ B) (ht : t + 1 ≤ B) (hM : M ≤ B) (hB : 1 ≤ B) :
    Fintype.card (Σ d, RE Γ S Q n t M d) ≤ 9 * B ^ 3 := by
  have ht' : t ≤ B := by omega
  have hL := card_letter_le (Γ := Γ) (S := S) (n := n) (by omega) hS hn hB
  have h : Fintype.card (Σ d, RE Γ S Q n t M d) = t * Fintype.card (Letter S (Fin n) Γ) +
      ((t + 1) * Fintype.card Q + (((2 * Fintype.card S + n) * (t + 1)) * M +
        (Fintype.card S * M) * (Fintype.card Γ + 1))) := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e1 : ∀ τ : Fin t, Fintype.card (RE Γ S Q n t M (.inl τ)) = Fintype.card (Letter S (Fin n) Γ) :=
      fun _ => rfl
    have e2 : ∀ τ : Fin (t + 1), Fintype.card (RE Γ S Q n t M (.inr (.inl τ))) = Fintype.card Q := fun _ => rfl
    have e3 : ∀ z, Fintype.card (RE Γ S Q n t M (.inr (.inr (.inl z)))) = M := fun _ => Fintype.card_fin M
    have e4 : ∀ z, Fintype.card (RE Γ S Q n t M (.inr (.inr (.inr z)))) = Fintype.card Γ + 1 :=
      fun _ => Fintype.card_option
    simp only [e1, e2, e3, e4, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin,
      Fintype.card_prod, card_ChN]
  rw [h]
  calc _ ≤ B * (4 * B ^ 2) + (B * B * 1 + (((2 * B + B) * B) * B + (B * B) * B)) := by
        rw [mul_one]; gcongr
    _ ≤ B * (4 * B ^ 2) + (B * B * B + (((2 * B + B) * B) * B + (B * B) * B)) := by gcongr
    _ = 9 * B ^ 3 := by ring
theorem card_RS_le (hΓ : Fintype.card Γ + 1 ≤ B) (hS : Fintype.card S ≤ B) (hQ : Fintype.card Q ≤ B)
    (hn : n ≤ B) (ht : t ≤ B) (hB : 1 ≤ B) : Fintype.card (RS Γ S Q n t) ≤ 4 * B ^ 5 := by
  have hL := card_letter_le (Γ := Γ) (S := S) (n := n) (by omega) hS hn hB
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc _ ≤ B * (4 * B ^ 2 * (B * B)) := by gcongr
    _ = 4 * B ^ 5 := by ring
theorem card_RH_le (hΓ : Fintype.card Γ + 1 ≤ B) (hS : Fintype.card S ≤ B)
    (hn : n ≤ B) (ht : t ≤ B) (hM : M ≤ B) (hB : 1 ≤ B) : Fintype.card (RH Γ S n t M) ≤ 25 * B ^ 5 := by
  have hL := card_letter_le (Γ := Γ) (S := S) (n := n) (by omega) hS hn hB
  have hΓ' : Fintype.card Γ ≤ B := by omega
  have h (k : ℕ) (hk : k ≤ 5) : B ^ k ≤ B ^ 5 := Nat.pow_le_pow_right hB hk
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [card_ChN]
  calc _ ≤ 2 + ((2 * B + B) + ((2 * B + B) * (B * (B * (4 * B ^ 2))) + (B * (B * B) +
        (B * (2 * (B * (B * B))) + (B * (2 * (B * B)) + (B * (B * (B * B)) + B * B)))))) := by gcongr
    _ = 2 * B ^ 0 + 3 * B ^ 1 + 12 * B ^ 5 + 3 * B ^ 3 + 3 * B ^ 4 + B ^ 2 := by ring
    _ ≤ 25 * B ^ 5 := by omega
end Count
section Main
variable {F : Type*} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
theorem length_wordOf_ofFn {n : ℕ} (u : Fin n → List Γ) :
    (wordOf (List.ofFn u)).length = (∑ j, (u j).length) + n := by
  rw [length_wordOf, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  rfl
end Main
end Nc
end

-- Nc.RunOne
section
namespace Nc
open Finset MvPolynomial
section Rename
variable {S J J' Γ : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
def chEquiv (S : Type) (φ : J ≃ J') : Ch S J ≃ Ch S J' where
  toFun z := match z with
    | .tp s b => .tp s b
    | .inp j => .inp (φ j)
  invFun z := match z with
    | .tp s b => .tp s b
    | .inp j => .inp (φ.symm j)
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp
def letterEquiv (S Γ : Type) (φ : J ≃ J') : Letter S J Γ ≃ Letter S J' Γ :=
  Equiv.optionCongr (Equiv.prodCongr (chEquiv S φ) (Equiv.refl Γ))
theorem emit_rename (φ : J ≃ J') (o : List (Letter S J Γ)) (z : Ch S J) :
    emit (o.map (letterEquiv S Γ φ)) (chEquiv S φ z) = emit o z := by
  induction o with
  | nil => rfl
  | cons a o ih =>
    rw [List.map_cons, ← List.singleton_append, emit_appendR, ih, ← List.singleton_append (l := o), emit_appendR]
    congr 1
    rcases a with _ | ⟨z', γ⟩
    · rfl
    · have : letterEquiv S Γ φ (some (z', γ)) = some (chEquiv S φ z', γ) := rfl
      rw [this, emit_some, emit_some]
      simp
variable {F : Type*} [CommRing F] {Q : Type} [Fintype Q] [DecidableEq Q]
theorem runVal_rename (φ : J ≃ J') (mu : Letter S J' Γ → Matrix Q Q F) (i e : Q) (t : ℕ) (u : J' → List Γ) :
    runVal (fun a => mu (letterEquiv S Γ φ a)) i e t (fun j => u (φ j)) = runVal mu i e t u := by
  unfold runVal
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (letterEquiv S Γ φ)) _ _ fun o => ?_
  have hl : List.ofFn (Equiv.arrowCongr (Equiv.refl (Fin t)) (letterEquiv S Γ φ) o) =
      (List.ofFn o).map (letterEquiv S Γ φ) := by
    rw [List.map_ofFn]
    rfl
  have hm : Matched (List.ofFn o) (fun j => u (φ j)) ↔ Matched ((List.ofFn o).map (letterEquiv S Γ φ)) u := by
    unfold Matched
    refine and_congr (forall_congr' fun s => ?_) ?_
    · have h1 := emit_rename φ (List.ofFn o) (.tp s false)
      have h2 := emit_rename φ (List.ofFn o) (.tp s true)
      rw [← h1, ← h2]
      rfl
    · constructor
      · intro h j
        have h1 := emit_rename φ (List.ofFn o) (.inp (φ.symm j))
        have h2 : chEquiv S φ (.inp (φ.symm j)) = .inp j := by simp [chEquiv]
        have h3 := h (φ.symm j)
        rw [h2] at h1
        rw [h1, h3]
        exact congrArg u (φ.apply_symm_apply j)
      · intro h j
        exact (emit_rename φ (List.ofFn o) (.inp j)).symm.trans (h (φ j))
  rw [hl]
  by_cases h : Matched (List.ofFn o) (fun j => u (φ j))
  · rw [if_pos h, if_pos (hm.1 h), List.map_map]
    rfl
  · rw [if_neg h, if_neg fun h' => h (hm.2 h')]
end Rename
variable {F : Type*} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
def code1 (N : ℕ) (u : List Γ) (p : Fin N × Option Γ) : Bool := (u.map some ++ [none])[p.1.1]? = some p.2
end Nc
end

-- Nc.RunMn
section
namespace Nc
open Finset MvPolynomial
section Valid
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {N : ℕ}
structure VOk (x : Fin N × Option Γ → Bool) : Prop where
  one : ∀ p y y', x (p, y) = true → x (p, y') = true → y = y'
  some : ∀ p, (∃ y, x (p, y) = true) ∨ ∃ p' < p, x (p', none) = true
theorem code1_le {u : List Γ} {p : Fin N} {y : Option Γ} (h : code1 N u (p, y) = true) :
    (u.map some ++ [none])[p.1]? = some y := by simpa [code1] using h
theorem code1_lt {u : List Γ} {p : Fin N} {y : Option Γ} (h : code1 N u (p, y) = true) : p.1 ≤ u.length := by
  have := (List.getElem?_eq_some_iff.1 (code1_le h)).1
  simp at this
  omega
theorem code1_none {u : List Γ} {p : Fin N} (h : code1 N u (p, none) = true) : p.1 = u.length := by
  have h1 := code1_le h
  have h2 := code1_lt h
  rcases h2.lt_or_eq with h3 | h3
  · rw [List.getElem?_append_left (by simpa using h3)] at h1
    simp at h1
  · exact h3
theorem code1_exists (u : List Γ) {p : Fin N} (h : p.1 ≤ u.length) : ∃ y, code1 N u (p, y) = true := by
  have hlt : p.1 < (u.map some ++ [none]).length := by simp; omega
  refine ⟨(u.map some ++ [none])[p.1], ?_⟩
  simp [code1, List.getElem?_eq_getElem hlt]
theorem code1_unique {u : List Γ} {p : Fin N} {y y' : Option Γ} (h : code1 N u (p, y) = true)
    (h' : code1 N u (p, y') = true) : y = y' := by
  have h1 := code1_le h
  rw [code1_le h'] at h1
  exact (Option.some.inj h1).symm
theorem vOk_code1 (u : List Γ) (hu : u.length + 1 ≤ N) : VOk (code1 N u) := by
  refine ⟨fun p y y' h h' => code1_unique h h', fun p => ?_⟩
  by_cases hp : p.1 ≤ u.length
  · exact Or.inl (code1_exists u hp)
  · refine Or.inr ⟨⟨u.length, by omega⟩, ?_, ?_⟩
    · rw [Fin.lt_def]
      simp only
      omega
    · simp [code1]
theorem eq_code1 {x : Fin N × Option Γ → Bool} (hx : VOk x) {u : List Γ}
    (hle : ∀ b, x b = true → code1 N u b = true) : x = code1 N u := by
  funext b
  obtain ⟨p, y⟩ := b
  rcases hc : code1 N u (p, y) with _ | _
  · by_contra h
    rw [Bool.not_eq_false] at h
    rw [hle _ h] at hc
    cases hc
  · rcases hx.some p with ⟨y', hy'⟩ | ⟨p', hp', h'⟩
    · rw [code1_unique hc (hle _ hy')]
      exact hy'
    · have h1 := code1_none (hle _ h')
      have h2 := code1_lt hc
      rw [Fin.lt_def] at hp'
      omega
theorem card_ones_le {x : Fin N × Option Γ → Bool} (hx : VOk x) : #{b | x b = true} ≤ N := by
  have : #{b | x b = true} ≤ #(univ : Finset (Fin N)) := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    rintro ⟨p, y⟩ h ⟨p', y'⟩ h' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h' e
    subst e
    rw [hx.one p y y' h h']
  simpa using this
theorem card_ones_code1 (u : List Γ) (hu : u.length + 1 ≤ N) : #{b | code1 N u b = true} = u.length + 1 := by
  have : #(univ : Finset (Fin (u.length + 1))) = #{b | code1 N u b = true} := by
    refine Finset.card_bij (fun k _ => (⟨k.1, by omega⟩, (u.map some ++ [none])[k.1]'(by
      have := k.2; simp; omega))) ?_ ?_ ?_
    · intro k _
      have hlt : k.1 < (u.map some ++ [none]).length := by
        have := k.2
        simp
        omega
      simp [code1, List.getElem?_eq_getElem hlt]
    · intro k _ k' _ e
      have := congrArg (fun b => b.1.1) e
      exact Fin.ext this
    · rintro ⟨p, y⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      have h2 := code1_lt h
      have h1 := code1_le h
      refine ⟨⟨p.1, by omega⟩, mem_univ _, ?_⟩
      have hlt : p.1 < (u.map some ++ [none]).length := by simp; omega
      rw [List.getElem?_eq_getElem hlt] at h1
      simp [Option.some.inj h1]
  simpa using this.symm
end Valid
section Rules
variable {F : Type*} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q] {n t M N : ℕ}
abbrev RC (Γ : Type) (N : ℕ) : Type := (Fin N × Option Γ × Option Γ) ⊕ Fin N
noncomputable def cLits : RC Γ N → List (RV Γ S Q n t M N × Bool)
  | .inl (p, y, y') => [(.inl (p, y), true), (.inl (p, y'), true)]
  | .inr p => ((univ : Finset (Option Γ)).toList.map fun y => (.inl (p, y), false)) ++
      ((univ : Finset (Fin N)).filter (· < p)).toList.map fun p' => (.inl (p', none), false)
def cRWt : RC Γ N → F
  | .inl (_, y, y') => if y = y' then 1 else 0
  | .inr _ => 0
open scoped Classical in
theorem prod_valid (x : Fin N × Option Γ → Bool) (g : ∀ d, RE Γ S Q n t M d) :
    (∏ r : RC Γ N, if ∀ l ∈ cLits r, Sum.elim x (hot g) l.1 = l.2 then (cRWt r : F) else 1) =
      if VOk x then 1 else 0 := by
  rw [Fintype.prod_sum_type]
  split_ifs with hx
  · rw [Finset.prod_eq_one, Finset.prod_eq_one, one_mul]
    · intro p _
      refine if_neg fun h => ?_
      rcases hx.some p with ⟨y, hy⟩ | ⟨p', hp', h'⟩
      · have := h (.inl (p, y), false) (by simp [cLits])
        simp [hy] at this
      · have := h (.inl (p', none), false) (by simp [cLits, hp'])
        simp [h'] at this
    · rintro ⟨p, y, y'⟩ _
      split_ifs with h
      · simp only [cLits, List.forall_mem_cons, Sum.elim_inl] at h
        exact if_pos (hx.one p y y' h.1 h.2.1)
      · rfl
  · have hx' : ¬ ((∀ p y y', x (p, y) = true → x (p, y') = true → y = y') ∧
        ∀ p, (∃ y, x (p, y) = true) ∨ ∃ p' < p, x (p', none) = true) := fun h => hx ⟨h.1, h.2⟩
    by_cases h1 : ∀ p y y', x (p, y) = true → x (p, y') = true → y = y'
    · have h2 : ¬ ∀ p, (∃ y, x (p, y) = true) ∨ ∃ p' < p, x (p', none) = true := fun h => hx' ⟨h1, h⟩
      push Not at h2
      obtain ⟨p, h3, h4⟩ := h2
      have : (∏ p : Fin N, if ∀ l ∈ cLits (S := S) (Q := Q) (n := n) (t := t) (M := M) (.inr p : RC Γ N),
          Sum.elim x (hot g) l.1 = l.2 then (cRWt (.inr p : RC Γ N) : F) else 1) = 0 := by
        refine Finset.prod_eq_zero (mem_univ p) ?_
        rw [if_pos]
        · rfl
        · intro l hl
          simp only [cLits, List.mem_append, List.mem_map, mem_toList, mem_univ, true_and, mem_filter] at hl
          rcases hl with ⟨y, rfl⟩ | ⟨p', hp', rfl⟩
          · simpa using h3 y
          · simpa using h4 p' hp'
      rw [this, mul_zero]
    · push Not at h1
      obtain ⟨p, y, y', h3, h4, hne⟩ := h1
      have : (∏ q : Fin N × Option Γ × Option Γ,
          if ∀ l ∈ cLits (S := S) (Q := Q) (n := n) (t := t) (M := M) (.inl q : RC Γ N),
          Sum.elim x (hot g) l.1 = l.2 then (cRWt (.inl q : RC Γ N) : F) else 1) = 0 := by
        refine Finset.prod_eq_zero (mem_univ (p, y, y')) ?_
        rw [if_pos]
        · exact if_neg hne
        · intro l hl
          simp only [cLits, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · simpa using h3
          · simpa using h4
      rw [this, zero_mul]
open scoped Classical in
theorem fdSum_valid (lits : RS Γ S Q n t ⊕ RH Γ S n t M → List (RV Γ S Q n t M N × Bool))
    (w : RS Γ S Q n t ⊕ RH Γ S n t M → F) (x : Fin N × Option Γ → Bool) :
    fdSum (Sum.elim lits cLits) (Sum.elim w (cRWt : RC Γ N → F)) x = if VOk x then fdSum lits w x else 0 := by
  rw [fdSum_elim lits w cLits cRWt x (if VOk x then 1 else 0)]
  · split_ifs <;> simp
  · intro g
    rw [← prod_valid (F := F) x g]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : ∀ l ∈ cLits r, Sum.elim x (hot g) l.1 = l.2
    · rw [if_pos hr]
      exact (if_pos hr).symm
    · rw [if_neg hr]
      exact (if_neg hr).symm
end Rules
section Monomial
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem line_mnExt (f : (ι → Bool) → F) (u : ι → Bool) :
    line (fun j => if u j then (1 : F) else 0) (mlExtC 0 f) = ∑ b : ι → Bool,
      if ∀ j, b j = true → u j = true then Polynomial.C (f b) * Polynomial.X ^ #{j | b j = true} else 0 := by
  unfold mlExtC
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∀ j, line (fun j => if u j then (1 : F) else 0) (if b j then X j else 1 - C 0 * X j) =
      if b j then (if u j then Polynomial.X else 0) else 1 := by
    intro j
    split_ifs <;> simp_all [line]
  have hC : line (fun j => if u j then (1 : F) else 0) (C (f b)) = Polynomial.C (f b) := by
    simp [line]
  rw [map_mul, map_prod, hC, Finset.prod_congr rfl fun j _ => h1 j]
  split_ifs with h
  · congr 1
    have h2 : ∀ j, (if b j then (if u j then (Polynomial.X : Polynomial F) else 0) else 1) =
        if b j = true then Polynomial.X else 1 := by
      intro j
      by_cases hb : b j = true
      · simp [hb, h j hb]
      · simp [hb]
    rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · push Not at h
    obtain ⟨j, hb, hu⟩ := h
    rw [Finset.prod_eq_zero (mem_univ j), mul_zero]
    rw [if_pos hb, if_neg hu]
theorem totalDegree_mnExt (f : (ι → Bool) → F) {d : ℕ} (hd : ∀ b, f b ≠ 0 → #{j | b j = true} ≤ d) :
    (mlExtC 0 f).totalDegree ≤ d := by
  unfold mlExtC
  refine MvPolynomial.totalDegree_finsetSum_le fun b _ => ?_
  by_cases hb : f b = 0
  · rw [hb, map_zero, zero_mul, totalDegree_zero]
    exact Nat.zero_le _
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_trans ?_ (hd b hb))
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact (totalDegree_X j).le
    · simp
end Monomial
section Main
variable {F : Type} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
end Main
end Nc
end

-- Paper.CircuitPhi
section
namespace Paper
open Finset MvPolynomial Nc
section Assignments
variable {F : Type*} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
variable {n t M N : ℕ}
theorem lem_circuit_assignment (i e : Q) (u : Fin n → List Γ) (hM : N + t < M)
    (hN : (wordOf (List.ofFn u)).length ≤ N) (o : Fin t → Letter S (Fin n) Γ) (q : Fin (t + 1) → Q) :
    ((Matched (List.ofFn o) u ∧ q 0 = i ∧ q (Fin.last t) = e) →
      ∃! g : ∀ d, RE Γ S Q n t M d, (gEm g = o ∧ gSt g = q) ∧ Good i e (code N u) (gEm g) (gSt g) (gPl g) (gCt g)) ∧
    ∀ g : ∀ d, RE Γ S Q n t M d, gEm g = o → gSt g = q → Good i e (code N u) (gEm g) (gSt g) (gPl g) (gCt g) →
      Matched (List.ofFn o) u ∧ q 0 = i ∧ q (Fin.last t) = e := by
  refine ⟨fun ⟨h, hi, he⟩ => ?_, fun g h1 h2 hg => h1 ▸ h2 ▸ ⟨hg.matched (by omega), hg.first, hg.last⟩⟩
  obtain ⟨P, c, hg⟩ := exists_good hM hN h hi he
  refine existsUnique_of_exists_of_unique ⟨fun d => match d with
    | .inl τ => o τ
    | .inr (.inl τ) => q τ
    | .inr (.inr (.inl (z, τ))) => P z τ
    | .inr (.inr (.inr (s, p))) => c s p, ⟨rfl, rfl⟩, hg⟩ ?_
  rintro g g' ⟨⟨a1, a2⟩, hg⟩ ⟨⟨a1', a2'⟩, hg'⟩
  have h1 := a1.trans a1'.symm
  have h2 := a2.trans a2'.symm
  funext d
  rcases d with τ | τ | ⟨z, τ⟩ | ⟨s, p⟩
  · exact congrFun h1 τ
  · exact congrFun h2 τ
  · refine Fin.ext ?_
    have e1 := hg.place z τ
    have e2 := hg'.place z τ
    rw [hg.place_zero] at e1
    rw [hg'.place_zero, ← h1] at e2
    exact e1.trans e2.symm
  · have e1 := hg.contents s false p
    have e2 := hg'.contents s false p
    rw [← h1] at e2
    exact e1.trans e2.symm
theorem lem_circuit_value (mu : Letter S (Fin n) Γ → Matrix Q Q F) (i e : Q) (u : Fin n → List Γ) (hM : N + t < M)
    (hN : (wordOf (List.ofFn u)).length ≤ N) :
    fdSum (rLits (Γ := Γ) (S := S) (n := n) (t := t) (M := M) (N := N) i e) (rWt mu) (code N u) = runVal mu i e t u := by
  classical
  have hl : fdSum (rLits (Γ := Γ) (S := S) (n := n) (t := t) (M := M) (N := N) i e) (rWt mu) (code N u) = ∑ g : ∀ d, RE Γ S Q n t M d,
      if Good i e (code N u) (gEm g) (gSt g) (gPl g) (gCt g) then
        ∏ τ, mu (gEm g τ) (gSt g (Fin.castSucc τ)) (gSt g (Fin.succ τ)) else 0 := by
    unfold fdSum
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.prod_sum_type]
    have h1 := prod_soft mu (code N u) g
    have h2 := prod_hard (F := F) i e (code N u) g
    refine Eq.trans (b := (∏ τ, mu (gEm g τ) (gSt g (Fin.castSucc τ)) (gSt g (Fin.succ τ))) *
      if Good i e (code N u) (gEm g) (gSt g) (gPl g) (gCt g) then 1 else 0) ?_ (by simp)
    refine congrArg₂ (· * ·) ?_ ?_
    · exact h1
    · refine Eq.trans ?_ h2
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : ∀ l ∈ hLits i e r, Sum.elim (code N u) (hot g) l.1 = l.2
      · rw [if_pos hr]
        exact if_pos hr
      · rw [if_neg hr]
        exact if_neg hr
  have hr : runVal mu i e t u = ∑ y : (Fin t → Letter S (Fin n) Γ) × (Fin (t + 1) → Q),
      if Matched (List.ofFn y.1) u ∧ y.2 0 = i ∧ y.2 (Fin.last t) = e then
        ∏ τ, mu (y.1 τ) (y.2 (Fin.castSucc τ)) (y.2 (Fin.succ τ)) else 0 := by
    unfold runVal
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases ho : Matched (List.ofFn o) u
    · rw [if_pos ho, prod_ofFn_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [ho]
    · simp [ho]
  rw [hl, hr, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun g _ => (gEm g, gSt g)) ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_filter] at hg ⊢
    exact ⟨mem_univ _, (lem_circuit_assignment i e u hM hN _ _).2 g rfl rfl hg.2⟩
  · intro g hg g' hg' heq
    rw [mem_filter] at hg hg'
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact ((lem_circuit_assignment i e u hM hN _ _).1 ((lem_circuit_assignment i e u hM hN _ _).2 g' rfl rfl hg'.2)).unique
      ⟨⟨h1, h2⟩, hg.2⟩ ⟨⟨rfl, rfl⟩, hg'.2⟩
  · rintro ⟨o, q⟩ hy
    rw [mem_filter] at hy
    obtain ⟨g, ⟨⟨h1, h2⟩, hg⟩, -⟩ := (lem_circuit_assignment i e u hM hN o q).1 hy.2
    exact ⟨g, by rw [mem_filter]; exact ⟨mem_univ _, hg⟩, by rw [h1, h2]⟩
  · intros
    rfl
end Assignments
section Inputs
variable {R : Type} [CommRing R] {ι α κ : Type}
def withInputs (lits : κ → List ((ι ⊕ α) × Bool)) : κ ⊕ ι → List ((ι ⊕ α) × Bool) :=
  Sum.elim lits fun b => [(Sum.inl b, true)]
noncomputable def inputWeights (w : κ → R) : κ ⊕ ι → MvPolynomial ι R := Sum.elim (fun k => C (w k)) X
theorem clauseSum_inputs {F : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype κ]
    (lits : κ → List ((ι ⊕ α) × Bool)) (w : κ → F) :
    clauseSum (withInputs lits) (inputWeights w) = mlExtC 0 (wideSum lits w) := by
  classical
  unfold clauseSum mlExtC wideSum
  rw [← (Equiv.sumArrowEquivProdArrow ι α Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum_type, map_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (Finset.prod_congr rfl fun b _ => ?_)
  · have e : (Equiv.sumArrowEquivProdArrow ι α Bool).symm (x, a) = Sum.elim x a := rfl
    simp only [withInputs, inputWeights, Sum.elim_inl, e]
    rw [apply_ite (C : F → MvPolynomial ι F), map_one]
    split_ifs <;> rfl
  · cases hx : x b <;> simp [withInputs, inputWeights, hx]
end Inputs
theorem card_clauses {a b c d p i : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype p] [Fintype i] :
    Fintype.card ((((a ⊕ b) ⊕ c) ⊕ d ⊕ p × p) ⊕ i) = Fintype.card a + Fintype.card b + Fintype.card c +
      (Fintype.card d + Fintype.card p * Fintype.card p) + Fintype.card i := by
  simp only [Fintype.card_sum, Fintype.card_prod]
theorem literal_bound {B N I E R₁ R₂ R₃ D IE : ℕ} (hB : 1 ≤ B) (hN : N ≤ B) (hE : E ≤ 9 * B ^ 3) (h1 : R₁ ≤ 4 * B ^ 5)
    (h2 : R₂ ≤ 25 * B ^ 5) (hD : D ≤ 6 * B ^ 2) (h3 : R₃ ≤ 2 * B ^ 3) (hI : I ≤ B * B) (hIE : IE = I + E + 3) :
    (R₁ + R₂ + R₃ + (D + E * E) + I) * IE ≤ 1600 * B ^ 9 := by
  have p := fun k (hk : k ≤ 6) => Nat.pow_le_pow_right (show 0 < B from hB) hk
  have h5 := p 5 (by norm_num)
  have h33 := p 3 (by norm_num)
  have h22 := p 2 (by norm_num)
  have hBB : B * B = B ^ 2 := (pow_two B).symm
  have hE2 : E * E ≤ 81 * B ^ 6 := by
    calc E * E ≤ (9 * B ^ 3) * (9 * B ^ 3) := Nat.mul_le_mul hE hE
      _ = 81 * B ^ 6 := by ring
  have h23 : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB (by norm_num)
  have h03 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ hB
  calc (R₁ + R₂ + R₃ + (D + E * E) + I) * IE ≤ 120 * B ^ 6 * (13 * B ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ 1600 * B ^ 9 := by ring_nf; omega
variable {F : Type} [Field F] {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 1000000 in
theorem lem_circuit_phi (mu : Letter S Unit Γ → Matrix Q Q F) (i e : Q) (t N : ℕ) :
    ∃ (V K : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype K) (_ : DecidableEq K)
      (lits : K → List (V × Bool)) (wt : K → MvPolynomial (Fin N × Option Γ) F),
      (∀ κ, lits κ ≠ []) ∧ (∀ b, ∃ κ, ∃ l ∈ lits κ, l.1 = b) ∧ (∀ κ, (∃ i, wt κ = X i) ∨ ∃ a, wt κ = C a) ∧
      ∑ κ, (lits κ).length ≤ 1600 * (t + N + Fintype.card Q + Fintype.card S + Fintype.card Γ + 2) ^ 9 ∧
      (clauseSum lits wt).totalDegree ≤ N ∧
      ∀ u : List Γ, u.length + 1 ≤ N →
        eval (fun b => if code1 N u b then (1 : F) else 0) (clauseSum lits wt) = runVal mu i e t fun _ => u := by
  classical
  obtain ⟨B, hBdef⟩ : ∃ B, B = t + N + Fintype.card Q + Fintype.card S + Fintype.card Γ + 2 := ⟨_, rfl⟩
  rw [← hBdef]
  have hB : 1 ≤ B := by omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = N + t + 1 := ⟨_, rfl⟩
  let φ : Fin 1 ≃ Unit := Equiv.ofUnique (Fin 1) Unit
  let mu' : Letter S (Fin 1) Γ → Matrix Q Q F := fun a => mu (letterEquiv S Γ φ a)
  have cE := card_RE_le (Γ := Γ) (S := S) (Q := Q) (n := 1) (t := t) (M := M) (B := B) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hB
  have cD := card_RD_le (S := S) (n := 1) (t := t) (M := M) (B := B) (by omega) (by omega)
    (by omega) (by omega) hB
  have cS := card_RS_le (Γ := Γ) (S := S) (Q := Q) (n := 1) (t := t) (B := B) (by omega) (by omega)
    (by omega) (by omega) (by omega) hB
  have cH := card_RH_le (Γ := Γ) (S := S) (n := 1) (t := t) (M := M) (B := B) (by omega) (by omega)
    (by omega) (by omega) (by omega) hB
  have cI : Fintype.card (Fin N × Option Γ) ≤ B * B := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have cV : Fintype.card (RC Γ N) ≤ 2 * B ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have h1 : N ≤ B := by omega
    have h2 : Fintype.card Γ + 1 ≤ B := by omega
    have h3 : B ≤ B ^ 3 := Nat.le_self_pow (by omega) B
    calc _ ≤ B * (B * B) + B := by gcongr
      _ = B ^ 3 + B := by ring
      _ ≤ 2 * B ^ 3 := by omega
  let L := Sum.elim (rLits (Γ := Γ) (S := S) (n := 1) (t := t) (M := M) (N := N) i e) cLits
  let W : (RS Γ S Q 1 t ⊕ RH Γ S 1 t M) ⊕ RC Γ N → F := Sum.elim (rWt mu') cRWt
  have hM0 : 0 < M := by omega
  have hE0 : ∀ d : RD S 1 t M, Nonempty (RE Γ S Q 1 t M d)
    | .inl _ => ⟨(none : Letter S (Fin 1) Γ)⟩
    | .inr (.inl _) => ⟨i⟩
    | .inr (.inr (.inl _)) => ⟨⟨0, hM0⟩⟩
    | .inr (.inr (.inr _)) => ⟨(none : Option Γ)⟩
  have hle : ∀ d, Fintype.card (RE Γ S Q 1 t M d) ≤ Fintype.card (Σ d, RE Γ S Q 1 t M d) := fun d =>
    Fintype.card_le_of_injective (Sigma.mk d) sigma_mk_injective
  obtain ⟨f, hf⟩ : ∃ f, f = fdSum L W := ⟨_, rfl⟩
  have hphi : clauseSum (withInputs (fdLits L)) (inputWeights (fdWt W)) = mlExtC 0 f := by
    rw [clauseSum_inputs, hf, show fdSum L W = wideSum (fdLits L) (fdWt W) from funext fun x => fdSum_eq L W x]
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, withInputs (fdLits L), inputWeights (fdWt W),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ((((r | r) | r) | d | ⟨p, q⟩) | b)
    · simp [withInputs, fdLits, L, rLits, sLits]
    · rcases r with ((_ | _) | z | ⟨z, τ, m, a⟩ | ⟨j, j', m⟩ | ⟨s, b, τ, γ, m⟩ | ⟨s, b, m, p⟩ | ⟨j, τ, γ, m⟩ | ⟨j, m⟩) <;>
        simp [withInputs, fdLits, L, rLits, hLits, hM0]
    · rcases r with ⟨p, y, y'⟩ | p <;> simp [withInputs, fdLits, L, cLits, Finset.univ_eq_empty_iff]
    · have := hE0 d
      simp [withInputs, fdLits, Finset.univ_eq_empty_iff, not_isEmpty_iff, this]
    · simp [withInputs, fdLits]
    · simp [withInputs]
  · rintro (b | ⟨d, x⟩)
    · exact ⟨.inr b, (Sum.inl b, true), by simp [withInputs], rfl⟩
    · exact ⟨.inl (.inr (.inl d)), (Sum.inr ⟨d, x⟩, false), by simp [withInputs, fdLits], rfl⟩
  · rintro (k | b)
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
  · obtain ⟨IE, hIE⟩ : ∃ x, x = Fintype.card (Fin N × Option Γ) + Fintype.card (Σ d, RE Γ S Q 1 t M d) + 3 := ⟨_, rfl⟩
    have hlen : ∀ κ, (withInputs (fdLits L) κ).length ≤ IE := by
      rintro ((((r | r) | r) | d | ⟨p, q⟩) | b)
      · simp [withInputs, fdLits, L, rLits, sLits]
        omega
      · rcases r with ((_ | _) | z | ⟨z, τ, m, a⟩ | ⟨j, j', m⟩ | ⟨s, b, τ, γ, m⟩ | ⟨s, b, m, p⟩ | ⟨j, τ, γ, m⟩ | ⟨j, m⟩) <;>
          simp [withInputs, fdLits, L, rLits, hLits] <;> (try split_ifs) <;> (try simp) <;> omega
      · rcases r with ⟨p, y, y'⟩ | p
        · simp [withInputs, fdLits, L, cLits]
          omega
        · have h1 : ((univ : Finset (Fin N)).filter (· < p)).card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
          have h2 : N + (Fintype.card Γ + 1) ≤ Fintype.card (Fin N × Option Γ) + 1 := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
            have hN1 : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2
            obtain ⟨N', hN'⟩ := Nat.exists_eq_add_of_le hN1
            subst hN'
            have h9 := Nat.le_mul_of_pos_right N' (Nat.succ_pos (Fintype.card Γ))
            rw [Nat.succ_eq_add_one] at h9
            rw [add_mul, one_mul]
            omega
          simp [withInputs, fdLits, L, cLits]
          omega
      · have := hle d
        simp [withInputs, fdLits]
        omega
      · simp [withInputs, fdLits]
        omega
      · simp [withInputs]
        omega
    refine (Finset.sum_le_card_nsmul _ _ IE fun κ _ => hlen κ).trans ?_
    rw [smul_eq_mul, Finset.card_univ]
    rw [card_clauses]
    exact literal_bound hB (by omega) cE cS cH cD cV cI hIE
  · rw [hphi]
    refine totalDegree_mnExt f fun b hb => ?_
    rw [hf, fdSum_valid] at hb
    by_cases hx : VOk b
    · exact card_ones_le hx
    · rw [if_neg hx] at hb
      exact absurd rfl hb
  · intro u hu
    have hv : ∀ b, f b = if VOk b then fdSum (rLits (Γ := Γ) (S := S) (n := 1) (t := t) (M := M) (N := N) i e)
        (rWt mu') b else 0 := by
      intro b
      rw [hf, fdSum_valid]
    rw [hphi]
    have hcode : code N (fun _ : Fin 1 => u) = code1 N u := by
      funext b
      simp [code, code1, wordOf]
    have hval : f (code1 N u) = runVal mu i e t fun _ => u := by
      rw [hv, if_pos (vOk_code1 u hu), ← hcode, lem_circuit_value mu' i e (fun _ => u) (by omega)
        (by rw [length_wordOf_ofFn]; simpa using hu)]
      exact runVal_rename φ mu i e t fun _ => u
    have hline : line (fun b => if code1 N u b then (1 : F) else 0) (mlExtC 0 f) =
        Polynomial.C (runVal mu i e t fun _ => u) * Polynomial.X ^ (u.length + 1) := by
      rw [line_mnExt, Finset.sum_eq_single (code1 N u)]
      · rw [if_pos fun _ h => h, hval, card_ones_code1 u hu]
      · intro b _ hne
        split_ifs with h
        · have h0 : f b = 0 := by
            rw [hv]
            exact if_neg fun hx => hne (eq_code1 hx h)
          rw [h0, map_zero, zero_mul]
        · rfl
      · intro h
        exact absurd (mem_univ _) h
    rw [← eval_one_line, hline]
    simp
end Paper
end

-- Paper.LowDeg
section
namespace Paper
open Finset NS1
open _root_.NS1.Tree
open Nc.Acc in
theorem line_coeff_eq {R σ : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ R) (i : ℕ) :
    (line u p).coeff i = MvPolynomial.eval u (MvPolynomial.homogeneousComponent i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2
      (MvPolynomial.isHomogeneous_monomial a rfl : (MvPolynomial.monomial d a).IsHomogeneous d.degree))]
    have e : line u (MvPolynomial.monomial d a) =
        Polynomial.C (MvPolynomial.eval u (MvPolynomial.monomial d a)) * Polynomial.X ^ d.degree := by
      simp only [line, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
      simp [Finsupp.degree, mul_assoc]
      rfl
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
  | add p q hp hq => simp [map_add, hp, hq]
open Nc.Acc in
theorem lem_lowdeg : ∃ c : ℕ, ∀ (R : Type) [CommRing R] (M m N d S : ℕ) (p : MvPolynomial (Fin N × Option Bool) R),
    Nc.Computes p S → S ≤ 2 ^ M → N ≤ 2 ^ m →
    ∃ (K : KT R) (D : Tree),
      K.nds ≤ 2 ^ (3 * M + 1) + 2 ^ (M + m + 3) + 3 ∧ K.ht ≤ 3 * M + m + 4 ∧ D.size ≤ c * (M + m + 1) + 2 * (d + 1) ∧
      ∀ (A : Type) [CommRing A] [Algebra A R] (θ : List Bool → A) (z : Tree), z.size < N →
        Hl θ (Fm.ofTree D) z ∧
        (∀ r ∈ evl θ (Fm.ofTree D) z,
          r.cost ≤ (d + 1) * (800 * (M + m) + 4000) + (z.size + 2) * (40 * m + 60) + 10 * m + 100 ∧
          ∀ q ∈ r.bill, K.InB 1 q) ∧
        val K.lk (evl θ (Fm.ofTree D) z) =
          ∑ i ∈ Finset.range (d + 1), MvPolynomial.eval (codeB R N (tbits z)) (MvPolynomial.homogeneousComponent i p) := by
  obtain ⟨c, hc⟩ := size_accF
  refine ⟨c, fun R _ M m N d S p hp hS hN => ?_⟩
  obtain ⟨d', q, hd', hd'1, hq, hqv⟩ : ∃ (d' : ℕ) (q : MvPolynomial (Fin N × Option Bool) R), 0 < d' ∧ d' ≤ d + 1 ∧
      Nc.Computes q S ∧ ∀ u : Fin N × Option Bool → R, ∑ i ∈ Finset.range (d' + 1), (line u q).coeff i =
        ∑ i ∈ Finset.range (d + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent i p) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨1, MvPolynomial.C (MvPolynomial.constantCoeff p), one_pos, le_rfl, ?_, fun u => ?_⟩
      · have hS1 : 1 ≤ S := by
          obtain ⟨l, -, a, ha, -⟩ := hp
          omega
        exact (Nc.CSize.const _).1.mono hS1
      · simp [Finset.sum_range_succ, line, MvPolynomial.homogeneousComponent_zero, MvPolynomial.constantCoeff_eq]
    · exact ⟨d, p, hd, Nat.le_succ d, hp, fun u => Finset.sum_congr rfl fun i _ => line_coeff_eq u p i⟩
  obtain ⟨K, out, hout, hnds, hht, hkv⟩ := accF_kv hq hS hd' hN
  refine ⟨K, (accF M m d' out).code, hnds, hht, (hc M m d' out hout).trans (by omega), fun A _ _ θ z hz => ?_⟩
  have h := hkv A θ z hz
  rw [Fm.ofTree_code]
  refine ⟨h.hl, fun r hr => ⟨(h.evl.1 r hr).1.trans ?_, (h.evl.1 r hr).2⟩, by rw [h.evl.2, hqv]⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd'1) _) _) _
end Paper
end

-- Nc.End.Run
section
namespace Nc
open Finset
variable {A : Type*} [CommRing A] {Γ S Q : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype Q] [DecidableEq Q]
theorem runVal_map {J : Type*} [DecidableEq J] [Fintype J] {K : Type*} [CommRing K] (φ : A →+* K)
    (mu : Letter S J Γ → Matrix Q Q A) (i e : Q) (t : ℕ) (u : J → List Γ) :
    runVal (fun a => (mu a).map φ) i e t u = φ (runVal mu i e t u) := by
  unfold runVal
  rw [map_sum]
  refine sum_congr rfl fun o _ => ?_
  have h : ∀ L : List (Letter S J Γ), (L.map fun a => (mu a).map φ).prod = ((L.map mu).prod).map φ := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, Matrix.map_mul]
  split_ifs
  · rw [h, Matrix.map_apply]
  · rw [map_zero]
end Nc
end

-- Nc.End.Thm
section
namespace NS1
open Finset MvPolynomial
variable {A : Type} [CommRing A]
noncomputable def letS (K : Type*) [Field K] {Γ : Type*} [DecidableEq Γ] (bt : Bool → Γ) (N : ℕ) :
    Fin N × Option Γ → MvPolynomial (Fin N × Option Bool) K := fun q =>
  match q.2 with
  | none => X (q.1, none)
  | some γ => if γ = bt true then X (q.1, some true) else if γ = bt false then X (q.1, some false) else 0
theorem eval_letS {K : Type} [Field K] {Γ : Type} [DecidableEq Γ] {bt : Bool → Γ} (hb : Function.Injective bt)
    (N : ℕ) (w : List Bool) (q : Fin N × Option Γ) :
    eval (codeB K N w) (letS K bt N q) =
      if Nc.code N (fun _ : Fin 1 => w.map bt) q then (1 : K) else 0 := by
  obtain ⟨p, o⟩ := q
  have hw : Nc.wordOf (List.ofFn fun _ : Fin 1 => w.map bt) = w.map (some ∘ bt) ++ [none] := by
    simp [Nc.wordOf]
  have hcode : Nc.code N (fun _ : Fin 1 => w.map bt) (p, o) =
      decide ((w.map (some ∘ bt) ++ [none])[(p : ℕ)]? = some o) := by
    unfold Nc.code
    rw [hw]
  have hmap : w.map (some ∘ bt) ++ [none] = (w.map some ++ [none]).map (Option.map bt) := by
    simp
  have hget : ∀ o' : Option Γ, ((w.map (some ∘ bt) ++ [none])[(p : ℕ)]? = some o') ↔
      ∃ x, (w.map some ++ [none])[(p : ℕ)]? = some x ∧ Option.map bt x = o' := by
    intro o'
    rw [hmap, List.getElem?_map, Option.map_eq_some_iff]
  rw [hcode]
  simp only [decide_eq_true_eq, hget]
  rcases o with _ | γ
  · simp only [letS, eval_X, codeB]
    refine if_congr ⟨fun h => ⟨_, h, rfl⟩, ?_⟩ rfl rfl
    rintro ⟨x, h1, h2⟩
    rw [Option.map_eq_none_iff] at h2
    rw [h1, h2]
  · have hx : ∀ b : Bool, γ = bt b → ((∃ x, (w.map some ++ [none])[(p : ℕ)]? = some x ∧
        Option.map bt x = some γ) ↔ (w.map some ++ [none])[(p : ℕ)]? = some (some b)) := by
      intro b hγ
      constructor
      · rintro ⟨x, h1, h2⟩
        rw [Option.map_eq_some_iff] at h2
        obtain ⟨y, rfl, h3⟩ := h2
        rw [h1, hb (h3.trans hγ)]
      · intro h
        exact ⟨_, h, by rw [hγ]; rfl⟩
    by_cases h1 : γ = bt true
    · simp only [letS, if_pos h1, eval_X, codeB]
      exact if_congr (hx true h1).symm rfl rfl
    · by_cases h2 : γ = bt false
      · simp only [letS, if_neg h1, if_pos h2, eval_X, codeB]
        exact if_congr (hx false h2).symm rfl rfl
      · simp only [letS, if_neg h1, if_neg h2, map_zero]
        rw [if_neg]
        rintro ⟨x, -, h3⟩
        rw [Option.map_eq_some_iff] at h3
        obtain ⟨y, -, h4⟩ := h3
        cases y
        · exact h2 h4.symm
        · exact h1 h4.symm
theorem isAffine_letS {K : Type} [Field K] {Γ : Type} [DecidableEq Γ] (bt : Bool → Γ) (N : ℕ)
    (q : Fin N × Option Γ) : Nc.IsAffine (letS K bt N q) := by
  have hX : ∀ j : Fin N × Option Bool, Nc.IsAffine (X j : MvPolynomial (Fin N × Option Bool) K) := fun j =>
    Or.inr ⟨j, 1, 0, by simp⟩
  obtain ⟨p, o⟩ := q
  rcases o with _ | γ
  · exact hX _
  · simp only [letS]
    split_ifs
    · exact hX _
    · exact hX _
    · exact Or.inl ⟨0, by simp⟩
theorem totalDegree_letS {K : Type} [Field K] {Γ : Type} [DecidableEq Γ] (bt : Bool → Γ) (N : ℕ)
    (q : Fin N × Option Γ) : (letS K bt N q).totalDegree ≤ 1 := by
  obtain ⟨p, o⟩ := q
  rcases o with _ | γ
  · simp only [letS]
    exact (totalDegree_X _).le
  · simp only [letS]
    split_ifs
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · simp
theorem totalDegree_aeval_le {K : Type*} [Field K] {σ τ : Type*} (p : MvPolynomial σ K)
    (f : σ → MvPolynomial τ K) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => ?_
  refine (totalDegree_mul _ _).trans ?_
  have h0 : (algebraMap K (MvPolynomial τ K) (coeff d p)).totalDegree = 0 := totalDegree_C _
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ i ∈ d.support, (f i ^ d i).totalDegree ≤ d i := fun i _ => by
    refine (totalDegree_pow _ _).trans ?_
    calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
      _ = d i := mul_one _
  refine (sum_le_sum h1).trans ?_
  exact le_totalDegree hd
theorem eval_aeval' {K : Type*} [Field K] {σ τ : Type*} (x : τ → K) (f : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) : eval x (aeval f p) = eval (fun i => eval x (f i)) p := by
  have h : ((eval x).comp (aeval f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom) =
      eval fun i => eval x (f i) := by
    apply ringHom_ext
    · intro r; simp
    · intro i; simp
  exact DFunLike.congr_fun h p
theorem eval_sub {K : Type} [Field K] {Γ : Type} [DecidableEq Γ] {bt : Bool → Γ}
    (hb : Function.Injective bt) (N : ℕ) (w : List Bool) (p : MvPolynomial (Fin N × Option Γ) K) :
    eval (codeB K N w) (aeval (letS K bt N) p) =
      eval (fun q => if Nc.code N (fun _ : Fin 1 => w.map bt) q then (1 : K) else 0) p := by
  have e1 : (fun q => eval (codeB K N w) (letS K bt N q)) =
      fun q => if Nc.code N (fun _ : Fin 1 => w.map bt) q then (1 : K) else 0 := by
    funext q
    exact eval_letS hb N w q
  exact (eval_aeval' (codeB K N w) (letS K bt N) p).trans (congrArg (fun g => eval g p) e1)
end NS1
end

-- Nc.End.PermThm
section
namespace NS1
open Finset MvPolynomial
variable {A : Type} [CommRing A]
theorem exists_root (B Z₀ M : ℕ) (hB : 0 < B) (hM : Z₀ ^ B ≤ M) : ∃ Z, Z₀ ≤ Z ∧ Z ^ B ≤ M ∧ M < (Z + 1) ^ B := by
  have hex : ∃ n, M < n ^ B := ⟨M + 1, lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.le_self_pow (by omega) _)⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, M < n ^ B ∧ ∀ k < n, ¬ M < k ^ B := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hn
    omega
  obtain ⟨Z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨Z, ?_, not_lt.1 (hmin Z (Nat.lt_succ_self Z)), hn⟩
  by_contra hlt
  have h1 : (Z + 1) ^ B ≤ Z₀ ^ B := Nat.pow_le_pow_left (by omega) B
  have h2 : M < (Z + 1) ^ B := hn
  omega
theorem aux3 {v : ℕ} (hv : 2 ≤ v) : v + 1 ≤ v ^ 2 := by nlinarith
theorem eval_code1 {K : Type} [Field K] {Γ : Type} [DecidableEq Γ] {bt : Bool → Γ}
    (hb : Function.Injective bt) (N : ℕ) (w : List Bool) (p : MvPolynomial (Fin N × Option Γ) K) :
    eval (codeB K N w) (aeval (letS K bt N) p) =
      eval (fun q => if Nc.code1 N (w.map bt) q then (1 : K) else 0) p := by
  rw [eval_sub hb]
  congr 2
  funext q
  simp [Nc.code, Nc.code1, Nc.wordOf]
theorem isAffine_aeval_letS {K : Type} [Field K] {Γ : Type} [DecidableEq Γ] (bt : Bool → Γ) (N : ℕ)
    {p : MvPolynomial (Fin N × Option Γ) K} (hp : Nc.IsAffine p) : Nc.IsAffine (aeval (letS K bt N) p) := by
  rcases hp with ⟨b, rfl⟩ | ⟨i, a, b, rfl⟩
  · exact Or.inl ⟨b, by simp [algebraMap_eq]⟩
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    rcases isAffine_letS (K := K) bt N i with ⟨b', hb'⟩ | ⟨j, a', b', hb'⟩
    · exact Or.inl ⟨a * b' + b, by simp [hb']⟩
    · exact Or.inr ⟨j, a * a', a * b' + b, by simp [hb']; ring⟩
theorem lg_pow_transport {v M b E a : ℕ} (hb : b ≠ 0) (hvM : v ≤ M) (hMv : M ≤ v ^ b)
    (ha : lg M ^ (2 * b * E * a) ≤ M) (hv : lg v ^ (2 * E) ≤ v) : lg v ^ (E * (a + 1)) ≤ v := by
  have h1 : lg v ^ (2 * E * a) ≤ v := by
    refine (Nat.pow_le_pow_iff_left hb).1 ?_
    calc (lg v ^ (2 * E * a)) ^ b ≤ (lg M ^ (2 * E * a)) ^ b :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (lg_mono hvM) _) _
      _ = lg M ^ (2 * b * E * a) := by rw [← pow_mul]; congr 1; ring
      _ ≤ v ^ b := ha.trans hMv
  refine (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by norm_num)).1 ?_
  calc (lg v ^ (E * (a + 1))) ^ 2 = lg v ^ (2 * E * a) * lg v ^ (2 * E) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ v * v := Nat.mul_le_mul h1 hv
    _ = v ^ 2 := (pow_two v).symm
end NS1
end

namespace Nc.Dl
open NS1 NS1.Tree Finset
def wordG {Γ : Type} (b0 b1 : Γ) : Tree → List Γ
  | .nil => [b0]
  | .cons a b => b1 :: (wordG b0 b1 a ++ wordG b0 b1 b)
theorem length_wordG {Γ : Type} (b0 b1 : Γ) (z : Tree) : (wordG b0 b1 z).length = z.size := by
  induction z with
  | nil => rfl
  | cons a b iha ihb => simp only [wordG, List.length_cons, List.length_append, iha, ihb, Tree.size]
end Nc.Dl
namespace Paper
open NS1
universe v
def recode {T : Type} (z : T) (p : T → T → T) : Tree → T
  | .nil => z
  | .cons x y => p (recode z p x) (recode z p y)
def transFm {T D : Type} (f : Tree → T) (q : T → D) (id : D) (hd tl : D → D)
    (pair : D → D → D) (cond : D → D → D → D) (app : D → D → D) (coin fail : D) (wt bill : D → D) : Fm → D
  | .quote t => q (f t)
  | .id => id
  | .hd a => hd (transFm f q id hd tl pair cond app coin fail wt bill a)
  | .tl a => tl (transFm f q id hd tl pair cond app coin fail wt bill a)
  | .cons a b => pair (transFm f q id hd tl pair cond app coin fail wt bill a)
      (transFm f q id hd tl pair cond app coin fail wt bill b)
  | .ite a b c => cond (transFm f q id hd tl pair cond app coin fail wt bill a)
      (transFm f q id hd tl pair cond app coin fail wt bill b) (transFm f q id hd tl pair cond app coin fail wt bill c)
  | .run a b => app (transFm f q id hd tl pair cond app coin fail wt bill a)
      (transFm f q id hd tl pair cond app coin fail wt bill b)
  | .guess => coin
  | .fail => fail
  | .theta a => wt (transFm f q id hd tl pair cond app coin fail wt bill a)
  | .mul a => bill (transFm f q id hd tl pair cond app coin fail wt bill a)

lemma emit_image {S Γ Z : Type} [DecidableEq S] [DecidableEq Z]
    (e : Nc.Ch S Unit ≃ Z) (j : Nc.Ch S Unit) (l : List (Nc.Letter S Unit Γ)) :
    (((l.map (Equiv.optionCongr (e.prodCongr (Equiv.refl Γ)))).reduceOption.filter
      fun a => a.1 = e j).map Prod.snd) = Nc.emit l j := by
  unfold Nc.emit Nc.proj
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with _ | ⟨i,b⟩
    · exact ih
    · by_cases hij : i = j
      · subst i
        simp [List.reduceOption, Equiv.optionCongr] at ih ⊢; exact ih
      · have hne := e.injective.ne hij
        simp [List.reduceOption, Equiv.optionCongr, hij, hne] at ih ⊢; exact ih
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma prop_universal (hs : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.simulation.choose)
    {A : Type} [CommRing A] (θ : List Bool → A) (hθ : (Function.support θ).Finite) :
    ∃ (S Γ Q : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Fintype Q)
      (_ : DecidableEq Q) (mu : Nc.Letter S Unit Γ → Matrix Q Q A) (i e : Q) (b0 b1 : Γ) (C : ℕ),
      ∀ (τ : ℕ) (z : Tree) (t : ℕ), Plain θ τ z → C * (z.size + τ) * lg (z.size + τ) ^ 2 ≤ t →
        Nc.runVal mu i e t (fun _ => Nc.Dl.wordG b0 b1 z) = pv θ z := by
  classical
  obtain ⟨T, F, R, z, p, hd, tl, sz, len, path, q, ident, fst, snd, pair, cond, app, coin, fail, wt, bill,
    read, mk, c, v, b, out, ev, hne, hhd, htl, hh0, ht0, hs0, hsz, hl0, hlen, hp0, hp,
    hm, hr0, hr, hq, hid, hf, hg, hc, hi, ha, hcoin, hfail, hw, hb,
    S, Γ, Q, Z, _, _, _, _, _, _, _, _, f, u, mu, i, e, b0, b1, word, C, bij, hw0, hwp, hval⟩ :=
      OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.simulation.choose_spec.mp hs A θ hθ
  let t := recode z p
  have t0 : t .nil = z := rfl
  have tp : ∀ a b, t (.cons a b) = p (t a) (t b) := fun _ _ => rfl
  have hn : ∀ a, t a = z ↔ a = .nil := by
    intro a
    cases a <;> simp [t0,tp,hne]
  have tinj : Function.Injective t := by
    intro a
    induction a with
    | nil => intro x h; exact ((hn x).mp h.symm).symm
    | cons a y ih iy =>
      rintro (_ | ⟨a',y'⟩) h
      · exact absurd h (hne _ _)
      · rw [tp,tp] at h
        have e1 := congrArg hd h
        have e2 := congrArg tl h
        rw [hhd,hhd] at e1
        rw [htl,htl] at e2
        rw [ih e1, iy e2]
  have th : ∀ x, hd (t x) = t x.hd := by intro x; cases x <;> simp [t0,tp,hhd,hh0]
  have tt : ∀ x, tl (t x) = t x.tl := by intro x; cases x <;> simp [t0,tp,htl,ht0]
  have ts : ∀ x, sz (t x) = x.size := by
    intro x; induction x with
    | nil => exact hs0
    | cons a b ia ib => rw [tp,hsz,ia,ib,Tree.size]
  have tlg : ∀ x, len (t x) = x.len := by
    intro x; induction x with
    | nil => exact hl0
    | cons a b ia ib => rw [tp,hlen,ib,Tree.len]
  have tw : ∀ x, word (t x) = Nc.Dl.wordG b0 b1 x := by
    intro x
    induction x with
    | nil => exact hw0
    | cons a b ia ib => rw [tp,hwp,ia,ib,Nc.Dl.wordG]
  have tpath : ∀ x, path (t x) = x.path := by
    intro x
    induction x with
    | nil => exact hp0
    | cons a y _ ih => rw [tp,hp,ih,Tree.path]; simp [hn]
  let d := transFm t q ident fst snd pair cond app coin fail wt bill
  have tr : ∀ x, read (t x) = d (Fm.ofTree x) := by
    intro x
    induction x using (measure Tree.size).wf.induction with
    | h x ih =>
      cases x with
      | nil => rw [t0,hr0,Fm.ofTree]; rfl
      | cons o a =>
        have h1 := a.size_hd_le
        have h2 := a.size_tl_le
        have h3 := a.tl.size_hd_le
        have h4 := a.tl.size_tl_le
        have step : ∀ y : Tree, y.size ≤ a.size → read (t y) = d (Fm.ofTree y) :=
          fun y hy => ih y (by change y.size < o.size + a.size + 1; omega)
        rw [tp,hr,tlg,Fm.ofTree]
        simp only [th,tt,step a le_rfl,step a.hd h1,step a.tl h2,
          step a.tl.hd (h3.trans h2),step a.tl.tl (h4.trans h2)]
        generalize o.len = m
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ m =>
              cases m with
              | zero => rfl
              | succ m =>
                cases m with
                | zero => rfl
                | succ m =>
                  cases m with
                  | zero => rfl
                  | succ m =>
                    cases m with
                    | zero => rfl
                    | succ m =>
                      cases m with
                      | zero => rfl
                      | succ m =>
                        cases m with
                        | zero => rfl
                        | succ m =>
                          cases m with
                          | zero => rfl
                          | succ m =>
                            cases m with
                            | zero => rfl
                            | succ m => rfl
  let g := fun r : Run A => mk r.cost r.th r.bill (t r.out)
  have gc : ∀ r, c (g r) = r.cost := fun r => (hm _ _ _ _).1
  have gv : ∀ r, v (g r) = r.th := fun r => (hm _ _ _ _).2.1
  have gb : ∀ r, b (g r) = r.bill := fun r => (hm _ _ _ _).2.2.1
  have go : ∀ r, out (g r) = t r.out := fun r => (hm _ _ _ _).2.2.2
  have gin : Function.Injective g := by
    intro r s he
    have c1 := congrArg c he
    have c2 := congrArg v he
    have c3 := congrArg b he
    have c4 := congrArg out he
    rw [gc,gc] at c1
    rw [gv,gv] at c2
    rw [gb,gb] at c3
    rw [go,go,tinj.eq_iff] at c4
    cases r; cases s; congr
  have : Nonempty (Run A) := ⟨.det 0 .nil⟩
  have inv := Function.leftInverse_invFun gin
  have ge : ∀ {a x l}, Ev θ a x l → ev (d a) (t x) (l.map g) := by
    intro a x l h
    induction h with
    | quote a x => exact hq _ _
    | id x => exact hid _
    | hd _ ih =>
      have hevv := hf _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,th,gc,gb,gv] at hevv ⊢
      exact hevv
    | tl _ ih =>
      have hevv := hg _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tt,gc,gb,gv] at hevv ⊢
      exact hevv
    | cons _ _ ia ib =>
      have hevv := hc _ _ _ _ _ ia ib
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | @ite a a' a'' x la L ha' _ _ ia ib ic =>
      have hh := hi (d a) (d a') (d a'') _ _ (fun r => (L (Function.invFun g r)).map g) ia
      have hh' := hh (by
        simp only [List.forall_mem_map,go,hn,ne_eq,inv _]; exact ib) (by
        simp only [List.forall_mem_map,go,hn,inv _]; exact ic)
      have hevv := hh'
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,inv _,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | @run a a' x la lb L _ _ _ ia ib ic =>
      have hh := ha _ _ _ _ _ (fun r s => (L (Function.invFun g r) (Function.invFun g s)).map g) ia ib (by
        simp only [List.forall_mem_map,go,tr,inv _]; exact ic)
      have hevv := hh
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,inv _,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | guess x => exact hcoin _
    | fail x => exact hfail _
    | theta _ ih =>
      have hevv := hw _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tpath,gc,gv,gb] at hevv ⊢
      exact hevv
    | mul _ ih =>
      have hevv := hb _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tpath,gc,gv,gb] at hevv ⊢
      exact hevv
  let channel : Nc.Ch S Unit ≃ (S × Bool) ⊕ Unit :=
    { toFun := fun j => match j with
        | .tp s d => Sum.inl (s,d)
        | .inp a => Sum.inr a
      invFun := Sum.elim (Function.uncurry Nc.Ch.tp) Nc.Ch.inp
      left_inv := by intro j; cases j <;> rfl
      right_inv := by rintro (⟨s,d⟩ | a) <;> rfl }
  let j := channel.trans (Equiv.ofBijective _ bij)
  let l := Equiv.optionCongr (j.prodCongr (Equiv.refl Γ))
  refine ⟨S,Γ,Q,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    mu ∘ l,i,e,b0,b1,C,fun τ x n hx hsize => ?_⟩
  have h := hval (t x) ((evl θ (Fm.ofTree x.hd) x.tl).map g) τ n
    (by rw [th,tt,tr]; exact ge hx.1.ev)
    (by simp only [List.forall_mem_map,gb,gc]; exact hx.2) (by rw [ts]; exact hsize)
  simp only [tw,List.map_map,Function.comp_def,gv] at h
  refine Eq.trans ?_ h
  unfold Nc.runVal
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) l) _ _ fun o => ?_
  have wo : List.ofFn ((Equiv.arrowCongr (Equiv.refl (Fin n)) l) o) = (List.ofFn o).map l :=
    by rw [List.map_ofFn]; rfl
  rw [wo,List.map_map]
  refine if_congr ?_ rfl rfl
  unfold Nc.Matched
  exact and_congr (forall_congr' fun s => (congrArg₂ Eq (emit_image j (.tp s false) (List.ofFn o))
    (emit_image j (.tp s true) (List.ofFn o))).symm.to_iff)
    (forall_congr' fun a => (congrArg (· = Nc.Dl.wordG b0 b1 x) (emit_image j (.inp a) (List.ofFn o))).symm.to_iff)
end Paper

namespace Paper
open NS1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
variable {A : Type} [CommRing A] (θ : List Bool → A)
set_option maxHeartbeats 1800000 in
lemma closedSelf : (closed θ Tree Fm (Run A) .nil Tree.cons Tree.hd Tree.tl Tree.size Tree.len Tree.path
      Fm.quote Fm.id Fm.hd Fm.tl Fm.cons Fm.ite Fm.run Fm.guess Fm.fail Fm.theta Fm.mul
      Fm.ofTree Run.mk Run.cost Run.th Run.bill Run.out (Ev θ)).choose := by
  classical
  apply (closed θ Tree Fm (Run A) .nil Tree.cons Tree.hd Tree.tl Tree.size Tree.len Tree.path
      Fm.quote Fm.id Fm.hd Fm.tl Fm.cons Fm.ite Fm.run Fm.guess Fm.fail Fm.theta Fm.mul
      Fm.ofTree Run.mk Run.cost Run.th Run.bill Run.out (Ev θ)).choose_spec.mpr
  dsimp only
  refine ⟨(fun _ _ h => nomatch h),
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl,
    fun x _ => ?_, fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩, ?_, ?_,
    Ev.quote, Ev.id, fun _ _ _ h => Ev.hd h, fun _ _ _ h => Ev.tl h,
    fun _ _ _ _ _ h => Ev.cons h, fun _ _ _ _ _ _ h => Ev.ite h, fun _ _ _ _ _ _ h => Ev.run h,
    Ev.guess, Ev.fail, fun _ _ _ h => Ev.theta h, fun _ _ _ h => Ev.mul h⟩
  · by_cases hx : x = .nil <;> simp [Tree.path,hx]
  · rw [Fm.ofTree]
  · intro o a
    rw [Fm.ofTree]
    generalize o.len = m
    cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ m =>
              cases m with
              | zero => rfl
              | succ m =>
                cases m with
                | zero => rfl
                | succ m =>
                  cases m with
                  | zero => rfl
                  | succ m =>
                    cases m with
                    | zero => rfl
                    | succ m =>
                      cases m with
                      | zero => rfl
                      | succ m =>
                        cases m with
                        | zero => rfl
                        | succ m => rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma portableSelf : (portable θ Tree (Run A) NS1.Tree.nil NS1.Tree.cons
    (fun p => Ev θ (Fm.ofTree p)) Run.cost Run.th Run.bill Run.out).choose := by
  classical
  apply (portable θ Tree (Run A) NS1.Tree.nil NS1.Tree.cons
    (fun p => Ev θ (Fm.ofTree p)) Run.cost Run.th Run.bill Run.out).choose_spec.mpr
  intro T F R z p hd tl sz len path q ident fst snd pair cond app coin fail wt bill read mk c v b out ev hclosed
  obtain ⟨hne, hhd, htl, hh0, ht0, hs0, hsz, hl0, hlen, hp0, hp,
    hm, hr0, hr, hq, hid, hf, hg, hc, hi, ha, hcoin, hfail, hw, hb⟩ := (closed θ T F R z p hd tl sz len path q ident fst snd pair cond app coin fail wt bill read mk c v b out ev).choose_spec.mp hclosed
  let t := recode z p
  have t0 : t .nil = z := rfl
  have tp : ∀ a b, t (.cons a b) = p (t a) (t b) := fun _ _ => rfl
  have hn : ∀ a, t a = z ↔ a = .nil := by
    intro a
    cases a <;> simp [t0,tp,hne]
  have tinj : Function.Injective t := by
    intro a
    induction a with
    | nil => intro x h; exact ((hn x).mp h.symm).symm
    | cons a y ih iy =>
      rintro (_ | ⟨a',y'⟩) h
      · exact absurd h (hne _ _)
      · rw [tp,tp] at h
        have e1 := congrArg hd h
        have e2 := congrArg tl h
        rw [hhd,hhd] at e1
        rw [htl,htl] at e2
        rw [ih e1, iy e2]
  have th : ∀ x, hd (t x) = t x.hd := by intro x; cases x <;> simp [t0,tp,hhd,hh0]
  have tt : ∀ x, tl (t x) = t x.tl := by intro x; cases x <;> simp [t0,tp,htl,ht0]
  have ts : ∀ x, sz (t x) = x.size := by
    intro x; induction x with
    | nil => exact hs0
    | cons a b ia ib => rw [tp,hsz,ia,ib,Tree.size]
  have tlg : ∀ x, len (t x) = x.len := by
    intro x; induction x with
    | nil => exact hl0
    | cons a b ia ib => rw [tp,hlen,ib,Tree.len]
  have tpath : ∀ x, path (t x) = x.path := by
    intro x
    induction x with
    | nil => exact hp0
    | cons a y _ ih => rw [tp,hp,ih,Tree.path]; simp [hn]
  let d := transFm t q ident fst snd pair cond app coin fail wt bill
  have tr : ∀ x, read (t x) = d (Fm.ofTree x) := by
    intro x
    induction x using (measure Tree.size).wf.induction with
    | h x ih =>
      cases x with
      | nil => rw [t0,hr0,Fm.ofTree]; rfl
      | cons o a =>
        have h1 := a.size_hd_le
        have h2 := a.size_tl_le
        have h3 := a.tl.size_hd_le
        have h4 := a.tl.size_tl_le
        have step : ∀ y : Tree, y.size ≤ a.size → read (t y) = d (Fm.ofTree y) :=
          fun y hy => ih y (by change y.size < o.size + a.size + 1; omega)
        rw [tp,hr,tlg,Fm.ofTree]
        simp only [th,tt,step a le_rfl,step a.hd h1,step a.tl h2,
          step a.tl.hd (h3.trans h2),step a.tl.tl (h4.trans h2)]
        generalize o.len = m
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ m =>
              cases m with
              | zero => rfl
              | succ m =>
                cases m with
                | zero => rfl
                | succ m =>
                  cases m with
                  | zero => rfl
                  | succ m =>
                    cases m with
                    | zero => rfl
                    | succ m =>
                      cases m with
                      | zero => rfl
                      | succ m =>
                        cases m with
                        | zero => rfl
                        | succ m =>
                          cases m with
                          | zero => rfl
                          | succ m =>
                            cases m with
                            | zero => rfl
                            | succ m => rfl
  let g := fun r : Run A => mk r.cost r.th r.bill (t r.out)
  have gc : ∀ r, c (g r) = r.cost := fun r => (hm _ _ _ _).1
  have gv : ∀ r, v (g r) = r.th := fun r => (hm _ _ _ _).2.1
  have gb : ∀ r, b (g r) = r.bill := fun r => (hm _ _ _ _).2.2.1
  have go : ∀ r, out (g r) = t r.out := fun r => (hm _ _ _ _).2.2.2
  have gin : Function.Injective g := by
    intro r s he
    have c1 := congrArg c he
    have c2 := congrArg v he
    have c3 := congrArg b he
    have c4 := congrArg out he
    rw [gc,gc] at c1
    rw [gv,gv] at c2
    rw [gb,gb] at c3
    rw [go,go,tinj.eq_iff] at c4
    cases r; cases s; congr
  have : Nonempty (Run A) := ⟨.det 0 .nil⟩
  have inv := Function.leftInverse_invFun gin
  have ge : ∀ {a x l}, Ev θ a x l → ev (d a) (t x) (l.map g) := by
    intro a x l h
    induction h with
    | quote a x => exact hq _ _
    | id x => exact hid _
    | hd _ ih =>
      have hevv := hf _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,th,gc,gb,gv] at hevv ⊢
      exact hevv
    | tl _ ih =>
      have hevv := hg _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tt,gc,gb,gv] at hevv ⊢
      exact hevv
    | cons _ _ ia ib =>
      have hevv := hc _ _ _ _ _ ia ib
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | @ite a a' a'' x la L ha' _ _ ia ib ic =>
      have hh := hi (d a) (d a') (d a'') _ _ (fun r => (L (Function.invFun g r)).map g) ia
      have hh' := hh (by
        simp only [List.forall_mem_map,go,hn,ne_eq,inv _]; exact ib) (by
        simp only [List.forall_mem_map,go,hn,inv _]; exact ic)
      have hevv := hh'
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,inv _,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | @run a a' x la lb L _ _ _ ia ib ic =>
      have hh := ha _ _ _ _ _ (fun r s => (L (Function.invFun g r) (Function.invFun g s)).map g) ia ib (by
        simp only [List.forall_mem_map,go,tr,inv _]; exact ic)
      have hevv := hh
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,go,gc,gb,gv,inv _,
        show ∀ n a l x, c (mk n a l x) = n from fun _ _ _ _ => (hm _ _ _ _).1,
        show ∀ n a l x, v (mk n a l x) = a from fun _ _ _ _ => (hm _ _ _ _).2.1,
        show ∀ n a l x, b (mk n a l x) = l from fun _ _ _ _ => (hm _ _ _ _).2.2.1] at hevv ⊢
      exact hevv
    | guess x => exact hcoin _
    | fail x => exact hfail _
    | theta _ ih =>
      have hevv := hw _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tpath,gc,gv,gb] at hevv ⊢
      exact hevv
    | mul _ ih =>
      have hevv := hb _ _ _ ih
      simp only [List.map_map,Function.comp_def,go,tpath,gc,gv,gb] at hevv ⊢
      exact hevv
  refine ⟨t, g, t0, tp, gc, gv, gb, go, fun a x l hl => ?_⟩
  rw [tr]
  exact ge hl

end Paper
namespace Paper
open NS1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
variable {A : Type} [CommRing A] (θ : List Bool → A)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma takeCuts {H C v₀ : ℕ} (hc : (cuts θ H C v₀).choose) : CutHyp θ H C v₀ := by
  classical
  obtain ⟨T, F, R, z, p, hd, tl, sz, len, path, q, ident, fst, snd, pair, cond, app, coin, fail, wt,
    bill, read, mk, c, v, b, out, ev, ok, port, ind, items, runs, it0, itp, uniq, law⟩ :=
    (cuts θ H C v₀).choose_spec.mp hc
  obtain ⟨hne, hhd, htl, hh0, ht0, hs0, hsz, _⟩ := (closed θ T F R z p hd tl sz len path q ident fst snd pair cond app coin fail wt bill read mk c v b out ev).choose_spec.mp ok
  obtain ⟨f, g, f0, fp, gc, gv, gb, go, ge⟩ := (portable θ Tree (Run A) NS1.Tree.nil NS1.Tree.cons
    (fun p => Ev θ (Fm.ofTree p)) Run.cost Run.th Run.bill Run.out).choose_spec.mp
      (portableSelf θ) T F R z p hd tl sz len path q ident fst snd pair cond app coin fail wt bill read mk c v b out ev ok
  obtain ⟨e, w, e0, ep, wc, wv, wb, wo, we⟩ :=
    (portable θ T R z p (fun a => ev (read a)) c v b out).choose_spec.mp port
      Tree Fm (Run A) .nil Tree.cons Tree.hd Tree.tl Tree.size Tree.len Tree.path
      Fm.quote Fm.id Fm.hd Fm.tl Fm.cons Fm.ite Fm.run Fm.guess Fm.fail Fm.theta Fm.mul
      Fm.ofTree Run.mk Run.cost Run.th Run.bill Run.out (Ev θ) (closedSelf θ)
  have ef : ∀ a, e (f a) = a := by
    intro a
    induction a with
    | nil => rw [f0,e0]
    | cons a b ha hb => rw [fp,ep,ha,hb]
  have fe : ∀ a, f (e a) = a := by
    refine ind _ ?_ ?_
    · rw [e0,f0]
    · intro a b ha hb
      rw [ep,fp,ha,hb]
  have fs : ∀ x, sz (f x) = Tree.size x := by
    intro x
    induction x with
    | nil => rw [f0,hs0]; rfl
    | cons a b ha hb => rw [fp,hsz,ha,hb]; rfl
  have es : ∀ a, (e a).size = sz a := fun a => by rw [← fs, fe]
  have fh : ∀ x, hd (f x) = f x.hd := by intro x; cases x <;> simp [fp,f0,hhd,hh0,Tree.hd]
  have ft : ∀ x, tl (f x) = f x.tl := by intro x; cases x <;> simp [fp,f0,htl,ht0,Tree.tl]
  have eh : ∀ a, (e a).hd = e (hd a) := fun a => by rw [← fe a, fh, ef, ef]
  have et : ∀ a, (e a).tl = e (tl a) := fun a => by rw [← fe a, ft, ef, ef]
  have ei : ∀ a, (e a).toList = (items a).map e := by
    refine ind _ ?_ ?_
    · rw [e0,it0]; rfl
    · intro a d _ ih
      rw [ep, itp, Tree.toList, ih, List.map_cons]
  let good := fun k a => ev (read (hd a)) (tl a) (runs (hd a) (tl a)) ∧
      ∀ r ∈ runs (hd a) (tl a), b r = [] ∧ c r ≤ k
  let value := fun a => ((runs (hd a) (tl a)).map v).sum
  have fg : ∀ {τ x}, Plain θ τ x → good τ (f x) := by
    intro τ x hp
    have h := ge x.hd x.tl _ hp.1.ev
    unfold good
    rw [fh,ft,uniq _ _ _ h]
    refine ⟨h, ?_⟩
    simp only [List.forall_mem_map,gb,gc]
    exact hp.2
  have eg : ∀ {τ a}, good τ a → Plain θ τ (e a) ∧ pv θ (e a) = value a := by
    intro τ a hp
    have h := we (hd a) (tl a) _ hp.1
    unfold Plain pv pval value
    rw [eh, et, h.evl]
    refine ⟨⟨h.hl, ?_⟩, ?_⟩
    · simp only [List.forall_mem_map,wb,wc]
      exact hp.2
    · simp only [List.map_map,Function.comp_def,wv]
  intro n hn α τ s h₁ h₂ h₃ h₄
  obtain ⟨G, hG, ls, vl⟩ := law n hn α τ s h₁ h₂ h₃ h₄
  refine ⟨e G, (es _).le.trans hG, fun x hx => ?_, fun x hx hp => ?_⟩
  · have ⟨hr, hbnd⟩ := ls (f x) ((fs _).le.trans hx)
    have h := we G (f x) _ hr
    rw [ef] at h
    refine ⟨h.hl, ?_⟩
    rw [h.evl]
    simp only [List.forall_mem_map,wb,wc,wo,ei,List.length_map,es]
    exact hbnd
  · have hx' := (fs x).le.trans (show x.size ≤ s from hx)
    have h := we G (f x) _ (ls _ hx').1
    rw [ef] at h
    have hf := fg hp
    have hv := (eg hf).2
    rw [ef] at hv
    obtain ⟨hs, heq⟩ := vl (f x) hx' hf
    rw [h.evl]
    constructor
    · simp only [List.forall_mem_map,wo,ei]
      exact fun r hr a ha => (eg (hs r hr a ha)).1
    · refine hv.trans (heq.trans ?_)
      simp only [List.map_map,Function.comp_def,wv,wo,ei]
      congr 1
      refine List.map_congr_left fun r hr => ?_
      congr 2
      exact List.map_congr_left fun a ha => (eg (hs r hr a ha)).2.symm
end Paper
-- Paper.Circuit
section
namespace Paper
open Finset NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A] {θ : List Bool → A}
theorem wordG_self {Γ : Type} (b : Γ) (z : Tree) : Nc.Dl.wordG b b z = List.replicate z.size b := by
  induction z with
  | nil => rfl
  | cons x y ihx ihy =>
    rw [Nc.Dl.wordG, ihx, ihy, List.replicate_append_replicate, Tree.size]
    rw [show x.size + y.size + 1 = (x.size + y.size) + 1 from rfl, List.replicate_succ]
theorem wordG_bits {Γ : Type} (f : Bool → Γ) (z : Tree) :
    Nc.Dl.wordG (f false) (f true) z = (tbits z).map f := by
  induction z with
  | nil => rfl
  | cons x y ihx ihy => simp only [tbits, Nc.Dl.wordG, List.map_cons, List.map_append, ihx, ihy]
theorem universal_symbols_ne [Nontrivial A] {S Γ Q : Type} [Fintype S] [DecidableEq S] [Fintype Γ] [DecidableEq Γ]
    [Fintype Q] [DecidableEq Q] {mu : Nc.Letter S Unit Γ → Matrix Q Q A} {i e : Q} {b0 b1 : Γ} {C : ℕ}
    (h : ∀ (τ : ℕ) (z : Tree) (t : ℕ), Plain θ τ z → C * (z.size + τ) * lg (z.size + τ) ^ 2 ≤ t →
      Nc.runVal mu i e t (fun _ => Nc.Dl.wordG b0 b1 z) = pv θ z) : b0 ≠ b1 := by
  intro hb
  subst hb
  obtain ⟨c1, hc1⟩ : ∃ c, c = (Fm.quote .nil).code := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = Fm.fail.code := ⟨_, rfl⟩
  have e1 : Ev θ (Fm.ofTree (Tree.cons c1 c2).hd) (Tree.cons c1 c2).tl [Run.det 1 .nil] := by
    show Ev θ (Fm.ofTree c1) c2 _
    rw [hc1, Fm.ofTree_code]
    exact .quote _ _
  have e2 : Ev θ (Fm.ofTree (Tree.cons c2 c1).hd) (Tree.cons c2 c1).tl [] := by
    show Ev θ (Fm.ofTree c2) c1 _
    rw [hc2, Fm.ofTree_code]
    exact .fail _
  have hs : (Tree.cons c2 c1).size = (Tree.cons c1 c2).size := by simp only [Tree.size]; omega
  obtain ⟨t, ht⟩ : ∃ t, t = C * ((Tree.cons c1 c2).size + 1) * lg ((Tree.cons c1 c2).size + 1) ^ 2 := ⟨_, rfl⟩
  have h1 := h 1 (.cons c1 c2) t ⟨e1.hl, by rw [e1.evl]; simp [Run.det]⟩ ht.ge
  have h2 := h 1 (.cons c2 c1) t ⟨e2.hl, by rw [e2.evl]; simp⟩ (by rw [hs]; exact ht.ge)
  simp only [wordG_self, hs] at h1 h2
  rw [h1, pv, pv, e1.evl, e2.evl] at h2
  simp [pval, Run.det] at h2
open MvPolynomial in
set_option maxHeartbeats 2000000 in
theorem lem_circuit_universal (usim : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.simulation.choose) (hθ : (Function.support θ).Finite) {H : ℕ} (hH : 32 ≤ H) (κ : ℕ) :
    ∃ B₀ v₀ : ℕ, 0 < B₀ ∧ ∀ (F : Type) [Field F] [Algebra A F] (G : ∀ S, MvPolynomial (Fin S × Fin S) F),
      Nc.GridComplete F G κ → ∀ v m, v₀ ≤ v → v ^ B₀ ≤ m →
      ∃ Mat : Fin m × Fin m → MvPolynomial (Fin (v ^ (H - 32) + 1) × Option Bool) F,
        (∀ q, Nc.IsAffine (Mat q)) ∧ (aeval Mat (G m)).totalDegree ≤ v ^ (H - 32) + 1 ∧
        ∀ z : Tree, z.size ≤ v ^ (H - 32) → Plain θ (v ^ H) z →
          eval (codeB F (v ^ (H - 32) + 1) (tbits z)) (aeval Mat (G m)) = algebraMap A F (pv θ z) := by
  obtain ⟨S, Γ, Q, _, _, _, _, _, _, mu, i, e, b0, b1, C, huni⟩ := prop_universal usim θ hθ
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = Fintype.card Q + Fintype.card S + Fintype.card Γ + 2 := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ := poly_lg (2 * C * (H + 1) ^ 2) 2
  refine ⟨9 * (H + 2) + 1, 1600 * κ + cs + n₀ + 4, Nat.succ_pos _, fun F _ _ G hG v m hv hm => ?_⟩
  have : Nontrivial A := (algebraMap A F).domain_nontrivial
  have hb : Function.Injective fun b => if b = true then b1 else b0 := by
    have hne := universal_symbols_ne huni
    intro x y hxy
    cases x <;> cases y <;> simp [hne, Ne.symm hne] at hxy ⊢
  obtain ⟨bt, hbt⟩ : ∃ bt : Bool → Γ, bt = fun b => if b = true then b1 else b0 := ⟨_, rfl⟩
  rw [← hbt] at hb
  obtain ⟨n, hn⟩ : ∃ n, n = v ^ (H - 32) + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = v ^ (H + 1) := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨V, K, _, _, _, _, lits, wt, hne, hocc, hwt, hlit, hdeg, hev⟩ :=
    lem_circuit_phi (fun a => (mu a).map (algebraMap A F)) i e t n
  have hv1 : 1 ≤ v := by omega
  have hsize : κ * ∑ k, (lits k).length ≤ m := by
    have e1 : t + n + Fintype.card Q + Fintype.card S + Fintype.card Γ + 2 ≤ v ^ (H + 2) := by
      have a1 : v ^ (H - 32) ≤ v ^ (H + 1) := pow_le_pow hv1 (by omega)
      have a2 : v ≤ v ^ (H + 1) := Nat.le_self_pow (by omega) v
      have a3 : v ^ (H + 2) = v ^ (H + 1) * v := pow_succ _ _
      have a4 : v ^ (H + 1) * 4 ≤ v ^ (H + 1) * v := Nat.mul_le_mul_left _ (by omega)
      omega
    calc κ * ∑ k, (lits k).length ≤ κ * (1600 * (v ^ (H + 2)) ^ 9) :=
          Nat.mul_le_mul_left _ (hlit.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e1 9)))
      _ = 1600 * κ * v ^ (9 * (H + 2)) := by rw [← pow_mul, Nat.mul_comm (H + 2) 9]; ring
      _ ≤ v * v ^ (9 * (H + 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = v ^ (9 * (H + 2) + 1) := (pow_succ' _ _).symm
      _ ≤ m := hm
  obtain ⟨Mat, hMat, he⟩ := clauses_of_complete hG lits hne hocc wt hwt hsize
  have e0 : aeval (fun q => aeval (letS F bt n) (Mat q)) (G m) = aeval (letS F bt n) (aeval Mat (G m)) :=
    (comp_aeval_apply Mat (aeval (letS F bt n)) (G m)).symm
  refine ⟨fun q => aeval (letS F bt n) (Mat q), fun q => isAffine_aeval_letS bt n (hMat q), ?_, fun z hz hpl => ?_⟩
  · rw [e0, he]
    exact (totalDegree_aeval_le _ _ (totalDegree_letS bt n)).trans hdeg
  · rw [e0, he, eval_code1 hb, hev _ (by rw [List.length_map, length_tbits]; omega),
      Nc.runVal_map (algebraMap A F) mu i e _ _]
    refine congrArg _ ?_
    have hw : (tbits z).map bt = Nc.Dl.wordG b0 b1 z := by
      rw [← wordG_bits bt z, hbt]
      rfl
    rw [hw]
    refine huni (v ^ H) z t hpl ?_
    have h1 : z.size + v ^ H ≤ 2 * v ^ H := by
      have := hz.trans (pow_le_pow hv1 (show H - 32 ≤ H by omega))
      omega
    have h2 : lg (z.size + v ^ H) ≤ (H + 1) * lg v := by
      refine (lg_mono (h1.trans ?_)).trans (lg_pow_le (by omega))
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    calc C * (z.size + v ^ H) * lg (z.size + v ^ H) ^ 2 ≤ C * (2 * v ^ H) * ((H + 1) * lg v) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.pow_le_pow_left h2 2)
      _ = v ^ H * (2 * C * (H + 1) ^ 2 * lg v ^ 2) := by ring
      _ ≤ v ^ H * v := Nat.mul_le_mul_left _ (hn₀ v (by omega))
      _ = t := by rw [ht, pow_succ]
open Nc.Acc in
theorem lem_circuit_program (H : ℕ) (hH : 32 ≤ H) : ∃ c : ℕ, ∀ v a, 100 ≤ v → c * (a + H + 2) * lg v ≤ v →
    ∀ (A : Type) [CommRing A] (R : Type) [CommRing R] [Algebra A R] (θ : List Bool → A) (s : ℕ)
      (p : MvPolynomial (Fin (v ^ (H - 32) + 1) × Option Bool) R), s ≤ v ^ a → Nc.Computes p s →
    ∃ (K : KT R) (D : Tree), (∀ z : Tree, z.size ≤ v ^ (H - 32) → Hl θ (Fm.ofTree D) z ∧
        (∀ r ∈ evl θ (Fm.ofTree D) z, r.cost ≤ v ^ (H - 16) ∧ ∀ q ∈ r.bill, K.InB 1 q) ∧
        val K.lk (evl θ (Fm.ofTree D) z) = ∑ i ∈ Finset.range (v ^ (H - 32) + 1 + 1),
          MvPolynomial.eval (codeB R (v ^ (H - 32) + 1) (tbits z)) (MvPolynomial.homogeneousComponent i p)) ∧
      K.nds ≤ v ^ (3 * a + H + 20) ∧ D.size ≤ v ^ (3 * a + H + 20) ∧ K.ht ≤ (3 * a + H + 20) * lg v := by
  obtain ⟨c, hc⟩ := lem_lowdeg
  refine ⟨c + 10000, fun v a hv hlv A _ R _ _ θ s p hs hp => ?_⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = v ^ (H - 32) + 1 := ⟨_, rfl⟩
  have hN1 : v ^ (H - 32) < v ^ (H - 32) + 1 := Nat.lt_succ_self _
  have hd : d ≤ v ^ (H - 24) := by
    rw [hdd]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hN2 : v ^ (H - 32) + 1 ≤ v ^ H := Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
  have hv1 : 1 ≤ v := by omega
  have hv100 : 100 ≤ v := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = lg v := ⟨_, rfl⟩
  have hl2 : 2 ≤ l := hl ▸ lg_ge_two (by omega)
  rw [← hl] at hlv
  obtain ⟨M, hM⟩ : ∃ M, M = lg (v ^ (a + 1)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = lg (v ^ H) := ⟨_, rfl⟩
  have hMl : M ≤ (a + 1) * l := by rw [hM, hl]; exact lg_pow_le (by omega)
  have hml : m ≤ H * l := by rw [hm, hl]; exact lg_pow_le (by omega)
  have hMm : M + m + 1 ≤ (a + H + 2) * l := by
    have : (a + H + 2) * l = (a + 1) * l + H * l + l := by ring
    omega
  have hsM : s ≤ 2 ^ M := by
    have h1 := lt_two_pow_lg (v ^ (a + 1))
    rw [← hM] at h1
    exact (hs.trans (Nat.pow_le_pow_right hv1 (Nat.le_succ a))).trans h1.le
  have hNm : v ^ (H - 32) + 1 ≤ 2 ^ m := by
    have h1 := lt_two_pow_lg (v ^ H)
    rw [← hm] at h1
    exact hN2.trans h1.le
  obtain ⟨K, D, hnds, hht, hDsize, hkv⟩ := hc R M m (v ^ (H - 32) + 1) d s p hp hsM hNm
  have hcost : ∀ z : Tree, z.size ≤ v ^ (H - 32) →
      (d + 1) * (800 * (M + m) + 4000) + (z.size + 2) * (40 * m + 60) + 10 * m + 100 ≤ v ^ (H - 16) := by
    intro z hz
    have e1 : 10000 * ((a + H + 2) * l) ≤ v := by
      refine le_trans ?_ hlv
      have : (c + 10000) * (a + H + 2) * l = c * ((a + H + 2) * l) + 10000 * ((a + H + 2) * l) := by ring
      rw [this]
      exact Nat.le_add_left _ _
    have e2 : 800 * (M + m) + 4000 ≤ v := by omega
    have e3 : 40 * m + 60 ≤ v := by omega
    have e4 : v ^ (H - 24) * v ^ 8 = v ^ (H - 16) := by rw [← pow_add]; congr 1; omega
    have e5 : v ^ (H - 32) ≤ v ^ (H - 24) := Nat.pow_le_pow_right hv1 (by omega)
    have e6 : 1 ≤ v ^ (H - 24) := Nat.one_le_pow _ _ hv1
    have e7 : (d + 1) * (800 * (M + m) + 4000) ≤ 2 * v ^ (H - 24) * v := Nat.mul_le_mul (by omega) e2
    have e8 : (z.size + 2) * (40 * m + 60) ≤ 3 * v ^ (H - 24) * v := Nat.mul_le_mul (by omega) e3
    have e9 : 10 * m + 100 ≤ 2 * v ^ (H - 24) * v := by
      have : v ≤ v ^ (H - 24) * v := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 2 * v ^ (H - 24) * v = 2 * (v ^ (H - 24) * v) := by ring
      omega
    have e10 : 7 * v ≤ v ^ 8 := by
      calc 7 * v ≤ v * v := Nat.mul_le_mul_right _ (by omega)
        _ = v ^ 2 := (pow_two v).symm
        _ ≤ v ^ 8 := Nat.pow_le_pow_right hv1 (by norm_num)
    calc (d + 1) * (800 * (M + m) + 4000) + (z.size + 2) * (40 * m + 60) + 10 * m + 100
        ≤ 2 * v ^ (H - 24) * v + 3 * v ^ (H - 24) * v + 2 * v ^ (H - 24) * v := by omega
      _ = v ^ (H - 24) * (7 * v) := by ring
      _ ≤ v ^ (H - 24) * v ^ 8 := Nat.mul_le_mul_left _ e10
      _ = v ^ (H - 16) := e4
  refine ⟨K, D, fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := hkv A θ z (lt_of_le_of_lt hz hN1)
    rw [hdd] at a3
    exact ⟨a1, fun r hr => ⟨(a2 r hr).1.trans (hcost z hz), (a2 r hr).2⟩, a3⟩
  · 
    have h1 : 2 ^ M ≤ 2 * v ^ (a + 1) := by
      have h2 := two_pow_lg_le (n := v ^ (a + 1)) (by positivity)
      have h3 : M = M - 1 + 1 := by
        have : 1 ≤ lg (v ^ (a + 1)) := by unfold lg; omega
        omega
      rw [← hM] at h2
      rw [h3, pow_succ]
      omega
    have h2 : 2 ^ m ≤ 2 * v ^ H := by
      have h2 := two_pow_lg_le (n := v ^ H) (by positivity)
      have h3 : m = m - 1 + 1 := by
        have : 1 ≤ lg (v ^ H) := by unfold lg; omega
        omega
      rw [← hm] at h2
      rw [h3, pow_succ]
      omega
    have h3 : 2 ^ (3 * M + 1) ≤ 16 * v ^ (3 * a + H + 3) := by
      calc 2 ^ (3 * M + 1) = 2 * (2 ^ M) ^ 3 := by rw [pow_succ, mul_comm 3 M, pow_mul]; ring
        _ ≤ 2 * (2 * v ^ (a + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
        _ = 16 * v ^ (3 * a + 3) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ 16 * v ^ (3 * a + H + 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 (by omega))
    have h4 : 2 ^ (M + m + 3) ≤ 32 * v ^ (3 * a + H + 3) := by
      calc 2 ^ (M + m + 3) = 8 * (2 ^ M * 2 ^ m) := by rw [pow_add, pow_add]; ring
        _ ≤ 8 * (2 * v ^ (a + 1) * (2 * v ^ H)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = 32 * v ^ (a + 1 + H) := by rw [pow_add v (a + 1) H]; ring
        _ ≤ 32 * v ^ (3 * a + H + 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv1 (by omega))
    have h5 : 1 ≤ v ^ (3 * a + H + 3) := Nat.one_le_pow _ _ hv1
    calc K.nds ≤ 2 ^ (3 * M + 1) + 2 ^ (M + m + 3) + 3 := hnds
      _ ≤ 100 * v ^ (3 * a + H + 3) := by omega
      _ ≤ v * v ^ (3 * a + H + 3) := Nat.mul_le_mul_right _ hv100
      _ = v ^ (3 * a + H + 4) := by ring
      _ ≤ v ^ (3 * a + H + 20) := Nat.pow_le_pow_right hv1 (by omega)
  · 
    have h2 : c * (M + m + 1) ≤ v := by
      refine le_trans (Nat.mul_le_mul_left c hMm) (le_trans ?_ hlv)
      have : (c + 10000) * (a + H + 2) * l = c * ((a + H + 2) * l) + 10000 * ((a + H + 2) * l) := by ring
      rw [this]
      exact Nat.le_add_right _ _
    have h3 : d ≤ v ^ H := hd.trans (Nat.pow_le_pow_right hv1 (by omega))
    have h4 : v ≤ v ^ H := Nat.le_self_pow (by omega) v
    calc D.size ≤ 100 * v ^ H := by omega
      _ ≤ v * v ^ H := Nat.mul_le_mul_right _ hv100
      _ = v ^ (H + 1) := by ring
      _ ≤ v ^ (3 * a + H + 20) := Nat.pow_le_pow_right hv1 (by omega)
  · 
    refine hht.trans ?_
    rw [← hl]
    have : (3 * a + H + 20) * l = 3 * ((a + 1) * l) + H * l + 17 * l := by ring
    omega
theorem lem_circuit_names {H v a k : ℕ} (hv : 4 ≤ v) (hk : k ≤ (3 * a + H + 20) * lg v) :
    k ≤ lg (max (v ^ H) (v ^ (3 * a + H + 20))) ^ 2 := by
  have hl := lg_ge_two hv
  obtain ⟨l, hl'⟩ : ∃ l, lg v = l + 1 := ⟨Nat.log 2 v, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = lg (max (v ^ H) (v ^ (3 * a + H + 20))) := ⟨_, rfl⟩
  have h1 : (3 * a + H + 20) * l + 1 ≤ X := by
    rw [hX]
    refine le_trans ?_ (lg_mono (le_max_right _ _))
    have := le_lg_pow (n := v) (k := 3 * a + H + 20) (by omega)
    rw [hl', Nat.add_sub_cancel] at this
    exact this
  have h2 : (3 * a + H + 20) * 1 ≤ (3 * a + H + 20) * l := Nat.mul_le_mul_left _ (by omega)
  have h3 : (3 * a + H + 20) * (l + 1) ≤ 2 * X := by rw [mul_add]; omega
  rw [← hX, pow_two]
  rw [hl'] at hk
  exact hk.trans (h3.trans (Nat.mul_le_mul_right _ (by omega)))
theorem lem_circuit_bound {c H v a : ℕ} (hc : c + H + 8 + 1 ≤ lg v) (h0 : c * (H + 7) * lg v ≤ v)
    (hl : lg v ^ ((H + 35) * a) ≤ v) : c * (a + 5 + H + 2) * lg v ≤ v := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine le_trans (le_of_eq ?_) h0
    ring
  · have h6 : a + 5 + H + 2 ≤ lg v * lg v ^ a := by
      calc a + 5 + H + 2 ≤ lg v * 2 ^ a := by
            have : a < 2 ^ a := Nat.lt_two_pow_self
            nlinarith
        _ ≤ lg v * lg v ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show c ≤ lg v by omega) h6)) (le_trans ?_ hl)
    calc lg v * (lg v * lg v ^ a) * lg v = lg v ^ (a + 3) := by ring
      _ ≤ lg v ^ ((H + 35) * a) := Nat.pow_le_pow_right (by omega) (by nlinarith)
theorem lem_circuit (usim : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.simulation.choose) (hθ : (Function.support θ).Finite) {H : ℕ} (hH : 32 ≤ H) (κ : ℕ) :
    ∃ B₀ C v₀ : ℕ, 0 < B₀ ∧ ∀ (F : Type) [Field F] [Algebra A F] (G : ∀ S, MvPolynomial (Fin S × Fin S) F),
      Nc.GridComplete F G κ → ∀ v, v₀ ≤ v → ∀ a, lg v ^ (C * a) ≤ v → ∀ m, v ^ B₀ ≤ m → Nc.Computes (G m) (v ^ a) →
        HasAcc θ F H v (v ^ (C * (a + 1))) := by
  obtain ⟨B₀, Z, hB₀, hproj⟩ := lem_circuit_universal usim hθ hH κ
  obtain ⟨c, hc⟩ := lem_circuit_program H hH
  obtain ⟨n₀, hn₀⟩ := poly_lg (c * (H + 7)) 1
  refine ⟨B₀, H + 35, Z + n₀ + 2 ^ (c + H + 8) + 100, hB₀, fun F _ _ G hG v hv a hl m hm hs => ?_⟩
  have hp := Nat.one_le_two_pow (n := c + H + 8)
  have hlv : c + H + 8 + 1 ≤ lg v := le_lg_of_two_pow_le (by omega)
  have hcv := lem_circuit_bound hlv (by simpa using hn₀ v (by omega)) hl
  obtain ⟨Mat, hMat, hdeg, hev⟩ := hproj F G hG v m (by omega) hm
  have hgates : 5 * v ^ a ≤ v ^ (a + 5) := by
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (le_trans (by omega : 5 ≤ v) (Nat.le_self_pow (by norm_num) v))
  obtain ⟨K, D, hD, hn, hsz, hht⟩ := hc v (a + 5) (by omega) hcv A F θ (5 * v ^ a) (MvPolynomial.aeval Mat (G m)) hgates
    (hs.aeval _ hMat)
  have hle : v ^ (3 * (a + 5) + H + 20) ≤ v ^ ((H + 35) * (a + 1)) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hlg := lg_mono (max_le_max (le_refl (v ^ H)) hle)
  refine ⟨K, 1, D, ⟨fun z hz => ⟨(hD z hz).1, (hD z hz).2.1⟩, fun z hz hpl => ?_⟩, hn.trans hle, hsz.trans hle,
    (lem_circuit_names (by omega) hht).trans (Nat.pow_le_pow_left hlg 2), Nat.one_le_pow _ _ (Nat.succ_pos _)⟩
  rw [(hD z hz).2.2, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)), ← map_sum,
    MvPolynomial.sum_homogeneousComponent, hev z hz hpl]
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega), map_zero]
end Paper
end

-- Paper.Scales
section
namespace Paper
open Finset NS1
open _root_.NS1.Tree
theorem exists_scale (B₀ E n : ℕ) (hB : 0 < B₀) : ∃ C M₁ : ℕ, ∀ M, M₁ ≤ M → ∀ a, lg M ^ (C * a) ≤ M →
    ∃ v, n ≤ v ∧ v ^ B₀ ≤ M ∧ M ^ a ≤ v ^ (2 * B₀ * a) ∧ lg v ^ (E * (2 * B₀ * a + 1)) ≤ v := by
  obtain ⟨n1, hn1⟩ := poly_lg 1 (2 * (E * (2 * B₀ + 1)))
  refine ⟨2 * (2 * B₀) * (E * (2 * B₀ + 1)), (n + n1 + 4) ^ B₀, fun M hM a ha => ?_⟩
  obtain ⟨v, hv, hvM, hMv⟩ := exists_root B₀ (n + n1 + 4) M hB hM
  have hM2 : M ≤ v ^ (2 * B₀) := by
    refine hMv.le.trans ((Nat.pow_le_pow_left (aux3 (show 2 ≤ v by omega)) B₀).trans (le_of_eq ?_))
    rw [← pow_mul]
  refine ⟨v, by omega, hvM, (Nat.pow_le_pow_left hM2 a).trans (le_of_eq (pow_mul _ _ _).symm), ?_⟩
  refine le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) (lg_pow_transport (b := 2 * B₀) (by omega)
    ((Nat.le_self_pow (by omega) v).trans hvM) hM2 ha (by simpa using hn1 v (by omega)))
  rw [mul_assoc E (2 * B₀ + 1)]
  refine Nat.mul_le_mul_left E ?_
  calc 2 * B₀ * a + 1 ≤ (2 * B₀ + 1) * a + (2 * B₀ + 1) := by rw [add_mul]; omega
    _ = (2 * B₀ + 1) * (a + 1) := by ring
end Paper
end
namespace Paper
open NS1 MvPolynomial Finset OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1 OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
theorem bound_of_data (hcut : ∀ (K : Type) [Field K], (finite_laws K).choose →
    ∃ (A : Subring K) (_ : Algebra.FiniteType ℤ A) (θ : List Bool → A) (h C₀ v₀ : ℕ),
      (Function.support θ).Finite ∧ 17 ≤ h ∧ (cuts θ (16 * h) C₀ v₀).choose) (usim : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.simulation.choose) {K : Type} [Field K] (hK : (finite_laws K).choose)
    {G : ∀ S, MvPolynomial (Fin S × Fin S) K} {κ : ℕ} (hG : Nc.GridComplete K G κ) :
    ∃ C M₁ : ℕ, ∀ M ≥ M₁, ∀ a : ℕ, lg M ^ (C * a) ≤ M → ¬ Nc.Computes (G M) (M ^ a) := by
  obtain ⟨A, hA, θ, h, C₀, v₀, hθ, hh, he⟩ := hcut K hK
  obtain ⟨C₂, v₂, hno⟩ := thm_noacc hh (takeCuts θ he)
  obtain ⟨B₀, C₁, v₁, hB₀, hacc⟩ := lem_circuit usim hθ (H := 16 * h) (by omega) κ
  obtain ⟨C, M₁, hscale⟩ := exists_scale B₀ ((C₂ + 1) * C₁) (v₁ + v₂ + 4) hB₀
  refine ⟨C, M₁, fun M hM a ha hcomp => ?_⟩
  obtain ⟨v, hv, hvM, hsize, hlog⟩ := hscale M hM a ha
  have hl1 : 1 ≤ lg v := Nat.succ_pos _
  refine hno v (by omega) (C₁ * (2 * B₀ * a + 1)) (le_trans (Nat.pow_le_pow_right hl1 ?_) hlog) K
    (hacc K G hG v (by omega) (2 * B₀ * a) (le_trans (Nat.pow_le_pow_right hl1 ?_) hlog) M hvM (hcomp.mono hsize))
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_succ _)

end Paper

theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcut usim F _ hf G hg d
  obtain ⟨C, M₁, h⟩ := Paper.bound_of_data hcut usim hf (κ:=40) (G:=G) hg
  obtain ⟨m, hm⟩ := NS1.poly_lg 1 (C * d)
  refine ⟨M₁ + m, fun n hn t ht hc => h n (by omega) d ?_ (Nc.Computes.mono hc ht)⟩
  simpa only [one_mul] using hm n (by omega)
