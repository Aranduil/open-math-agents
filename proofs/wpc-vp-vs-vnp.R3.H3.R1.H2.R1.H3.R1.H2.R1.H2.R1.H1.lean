import OMAReductions.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
/- 基于 anthropics/formal-math 的 vp-vnp/NS1/Machine.lean 和 Paper/Universal.lean。
Copyright 2026 Anthropic, PBC. Apache-2.0.
将通用自动机定理表述为保持树编码及每条接受运行的模拟。 -/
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

namespace NS1
variable {A : Type} [CommRing A]
def pval (l : List (Run A)) : A := (l.map Run.th).sum
def lg (n : ℕ) : ℕ := Nat.log 2 n + 1
def Plain (θ : List Bool → A) (T : ℕ) (z : Tree) : Prop :=
  Hl θ (Fm.ofTree z.hd) z.tl ∧ ∀ r ∈ evl θ (Fm.ofTree z.hd) z.tl, r.bill = [] ∧ r.cost ≤ T
noncomputable def pv (θ : List Bool → A) (z : Tree) : A := pval (evl θ (Fm.ofTree z.hd) z.tl)

lemma lg_mono {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b := Nat.succ_le_succ (Nat.log_mono_right h)
end NS1
namespace Nc.Dl
open NS1
def wordG {Γ : Type} (b0 b1 : Γ) : Tree → List Γ
  | .nil => [b0]
  | .cons a b => b1 :: (wordG b0 b1 a ++ wordG b0 b1 b)
end Nc.Dl

namespace NS1
theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n := Nat.lt_pow_succ_log_self (by norm_num) n
end NS1
namespace Nc.Dl
open NS1
theorem length_wordG {Γ : Type} (b0 b1 : Γ) (z : Tree) : (wordG b0 b1 z).length = z.size := by
  induction z with
  | nil => rfl
  | cons a b iha ihb => simp only [wordG, List.length_cons, List.length_append, iha, ihb, Tree.size]
end Nc.Dl
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def IsRuns (P : Series F (Z × Γ)) {X : Type*} (em : X → Z → List Γ) (wt : X → F) : Prop :=
  ∀ v, ∃ R : Finset X, (∀ x, x ∈ R ↔ em x = v) ∧ hat P v = ∑ x ∈ R, wt x
def Runs (n : ℕ) {X : Type*} (em : X → Z → List Γ) (wt : X → F) : Prop :=
  ∃ P : Series F (Z × Γ), RatLe n P ∧ IsRuns P em wt
theorem IsRuns.exists_run {P : Series F (Z × Γ)} {X : Type*} {em : X → Z → List Γ} {wt : X → F}
    (h : IsRuns P em wt) {v : Z → List Γ} (hv : hat P v ≠ 0) : ∃ x, em x = v ∧ wt x ≠ 0 := by
  obtain ⟨R, h1, h2⟩ := h v
  rw [h2] at hv
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact ⟨x, (h1 x).1 hx, hne⟩
theorem IsRuns.of_fib {P : Series F (Z × Γ)} {X : Type*} {em : X → Z → List Γ} {wt : X → F}
    (h : IsRuns P em wt) {v : Z → List Γ} (R : Finset X) (hR : ∀ x, x ∈ R ↔ em x = v) :
    hat P v = ∑ x ∈ R, wt x := by
  obtain ⟨R', h1, h2⟩ := h v
  have : R' = R := by ext x; rw [h1, hR]
  rw [h2, this]
theorem IsRuns.mul {f g : Series F (Z × Γ)} {X Y : Type*} {em : X → Z → List Γ} {wt : X → F}
    {em' : Y → Z → List Γ} {wt' : Y → F} (hf : IsRuns f em wt) (hg : IsRuns g em' wt') :
    IsRuns (Series.mul f g) (fun (x : X × Y) z => em x.1 z ++ em' x.2 z) (fun x => wt x.1 * wt' x.2) := by
  classical
  intro v
  choose Rf hf1 hf2 using hf
  choose Rg hg1 hg2 using hg
  refine ⟨(anti v).biUnion fun p => Rf p.1 ×ˢ Rg p.2, ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, hf1, hg1, mem_anti]
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      funext z
      rw [h1, h2, hp z]
    · intro h
      exact ⟨(em x, em' y), fun z => congrFun h z, rfl, rfl⟩
  · rw [hat_mul, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hf2, hg2, Finset.sum_mul_sum, Finset.sum_product]
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨x, y⟩ h h'
      rw [Finset.mem_product, hf1, hg1] at h h'
      exact hpq (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
theorem IsRuns.sum {ι : Type*} [Fintype ι] {X : ι → Type*} {P : ι → Series F (Z × Γ)}
    {em : ∀ i, X i → Z → List Γ} {wt : ∀ i, X i → F} (h : ∀ i, IsRuns (P i) (em i) (wt i)) :
    IsRuns (∑ i, P i) (fun (x : Σ i, X i) => em x.1 x.2) (fun x => wt x.1 x.2) := by
  intro v
  choose R h1 h2 using h
  refine ⟨univ.sigma fun i => R i v, ?_, ?_⟩
  · rintro ⟨i, x⟩
    simp [h1]
  · rw [hat_sum, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => h2 i v
theorem IsRuns.congr {P : Series F (Z × Γ)} {X Y : Type*} {em : X → Z → List Γ} {wt : X → F}
    {em' : Y → Z → List Γ} {wt' : Y → F} (h : IsRuns P em wt) (e : Y ≃ X)
    (h1 : ∀ y z, em (e y) z = em' y z) (h2 : ∀ y, wt (e y) = wt' y) : IsRuns P em' wt' := by
  intro v
  obtain ⟨R, g1, g2⟩ := h v
  refine ⟨R.map e.symm.toEmbedding, fun y => ?_, ?_⟩
  · simp only [Finset.mem_map_equiv, Equiv.symm_symm, g1]
    have : em (e y) = em' y := funext fun z => h1 y z
    rw [this]
  · rw [g2, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h2]
    simp
theorem IsRuns.one : IsRuns (Series.one : Series F (Z × Γ)) (fun (_ : Unit) _ => []) (fun _ => 1) := by
  classical
  intro v
  refine ⟨if v = fun _ => [] then {()} else ∅, ?_, ?_⟩
  · intro x
    by_cases h : v = fun _ => []
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [hat_one]
    split_ifs <;> simp
theorem IsRuns.kstar {f : Series F (Z × Γ)} {X : Type*} {em : X → Z → List Γ} {wt : X → F}
    (hf : IsRuns f em wt) (hne : ∀ x, em x ≠ fun _ => []) :
    IsRuns (Series.kstar f) (fun (l : List X) z => l.flatMap fun x => em x z)
      (fun l => (l.map wt).prod) := by
  classical
  intro v
  induction hn : ∑ z, (v z).length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    choose Rf hf1 hf2 using hf
    have hlt : ∀ p ∈ (anti v).filter (fun p => p.1 ≠ fun _ => []), ∑ z, (p.2 z).length < n := by
      intro p hp
      rw [Finset.mem_filter, mem_anti] at hp
      have e : n = ∑ z, (p.1 z).length + ∑ z, (p.2 z).length := by
        rw [← hn, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by rw [← hp.1 z, List.length_append]
      have : 0 < ∑ z, (p.1 z).length := by
        rw [Nat.pos_iff_ne_zero]
        intro h0
        apply hp.2
        funext z
        exact List.length_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h0 z (Finset.mem_univ z))
      omega
    have ih' : ∀ p, ∃ R : Finset (List X), p ∈ (anti v).filter (fun p => p.1 ≠ fun _ => []) →
        (∀ l, l ∈ R ↔ (fun z => l.flatMap fun x => em x z) = p.2) ∧
        hat (Series.kstar f) p.2 = ∑ l ∈ R, (l.map wt).prod := by
      intro p
      by_cases hp : p ∈ (anti v).filter (fun p => p.1 ≠ fun _ => [])
      · obtain ⟨R, h1, h2⟩ := ih _ (hlt p hp) p.2 rfl
        exact ⟨R, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h hp⟩
    choose Rs hRs using ih'
    let A := (anti v).filter (fun p => p.1 ≠ fun _ => [])
    let B : Finset (X × List X) := A.biUnion fun p => Rf p.1 ×ˢ Rs p
    have hB : ∀ x l, (x, l) ∈ B ↔ (fun z => em x z ++ l.flatMap fun x => em x z) = v := by
      intro x l
      simp only [B, Finset.mem_biUnion, Finset.mem_product]
      constructor
      · rintro ⟨p, hp, h1, h2⟩
        rw [hf1] at h1
        rw [(hRs p hp).1] at h2
        have := (mem_anti.1 (Finset.mem_filter.1 hp).1)
        funext z
        rw [← this z, h1]
        exact congrArg _ (congrFun h2 z)
      · intro h
        have hp : (em x, fun z => l.flatMap fun x => em x z) ∈ A := by
          rw [Finset.mem_filter, mem_anti]
          exact ⟨fun z => congrFun h z, hne x⟩
        exact ⟨_, hp, (hf1 _ _).2 rfl, ((hRs _ hp).1 _).2 rfl⟩
    let C : Finset (List X) := B.map ⟨fun p => p.1 :: p.2, by rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h⟩
    have hC : ∀ l, l ∈ C ↔ l ≠ [] ∧ (fun z => l.flatMap fun x => em x z) = v := by
      intro l
      simp only [C, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists]
      constructor
      · rintro ⟨x, l', h, rfl⟩
        exact ⟨by simp, by rw [hB] at h; exact h⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil h1
        exact ⟨x, l', (hB _ _).2 (by simpa using h2), rfl⟩
    refine ⟨(if v = fun _ => [] then {[]} else ∅) ∪ C, ?_, ?_⟩
    · intro l
      rw [Finset.mem_union, hC]
      by_cases hl : l = []
      · subst hl
        by_cases h : v = fun _ => []
        · simp [h]
        · simp [h, Ne.symm h]
      · by_cases h : v = fun _ => []
        · simp [h, hl]
        · simp [h, hl]
    · rw [Finset.sum_union]
      · rw [hat_kstar]
        congr 1
        · split_ifs <;> simp
        · simp only [C, Finset.sum_map, Function.Embedding.coeFn_mk, List.map_cons, List.prod_cons]
          simp only [B]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun p hp => ?_
            rw [hf2, (hRs p hp).2, Finset.sum_mul_sum, Finset.sum_product]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              (List.prod_cons (l := j.map wt) (a := wt i)).symm
          · intro p hp q hq hpq
            rw [Function.onFun, Finset.disjoint_left]
            rintro ⟨x, y⟩ h h'
            rw [Finset.mem_product, hf1] at h h'
            rw [(hRs p hp).1] at h
            rw [(hRs q hq).1] at h'
            exact hpq (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
      · rw [Finset.disjoint_left]
        intro l hl hl'
        rw [hC] at hl'
        split_ifs at hl <;> simp at hl
        exact hl'.1 hl
noncomputable def chanWord (w : Z → List Γ) : List (Z × Γ) :=
  (univ : Finset Z).toList.flatMap fun z => (w z).map fun a => (z, a)
theorem proj_flatMap {ι : Type*} (l : List ι) (g : ι → List (Z × Γ)) (z : Z) :
    proj (l.flatMap g) z = l.flatMap fun i => proj (g i) z := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, proj_append, ih]
theorem proj_map_mk (z z' : Z) (w : List Γ) :
    proj (w.map fun a => (z, a)) z' = if z = z' then w else [] := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, proj_cons, ih]
    split_ifs <;> rfl
theorem flatMap_ite_eq {ι β : Type*} [DecidableEq ι] (l : List ι) (hl : l.Nodup) (i : ι) (hi : i ∈ l)
    (g : ι → List β) : (l.flatMap fun j => if j = i then g j else []) = g i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    rw [List.nodup_cons] at hl
    by_cases h : a = i
    · subst h
      have : (l.flatMap fun j => if j = a then g j else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj
        rw [if_neg]
        rintro rfl
        exact hl.1 hj
      simp [this]
    · rw [if_neg h, List.nil_append]
      exact ih hl.2 (by simpa [Ne.symm h] using hi)
theorem proj_chanWord (w : Z → List Γ) : proj (chanWord w) = w := by
  funext z
  rw [chanWord, proj_flatMap]
  have : (fun i => proj ((w i).map fun a => (i, a)) z) = fun i => if i = z then w i else [] := by
    funext i; rw [proj_map_mk]
  rw [this]
  exact flatMap_ite_eq _ (Finset.nodup_toList _) z (by simp) w
theorem length_chanWord (w : Z → List Γ) : (chanWord w).length = ∑ z, (w z).length := by
  rw [← sum_length_proj, proj_chanWord]
namespace Runs
theorem mono {n m : ℕ} {X : Type*} {em : X → Z → List Γ} {wt : X → F} (h : Runs n em wt) (hm : n ≤ m) :
    Runs m em wt := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨P, h1.mono hm, h2⟩
theorem congr {n : ℕ} {X Y : Type*} {em : X → Z → List Γ} {wt : X → F}
    {em' : Y → Z → List Γ} {wt' : Y → F} (h : Runs n em wt) (e : Y ≃ X)
    (h1 : ∀ y z, em (e y) z = em' y z) (h2 : ∀ y, wt (e y) = wt' y) : Runs n em' wt' := by
  obtain ⟨P, g1, g2⟩ := h
  exact ⟨P, g1, g2.congr e h1 h2⟩
theorem mul {n m : ℕ} {X Y : Type*} {em : X → Z → List Γ} {wt : X → F}
    {em' : Y → Z → List Γ} {wt' : Y → F} (hf : Runs n em wt) (hg : Runs m em' wt') :
    Runs (n + m) (fun (x : X × Y) z => em x.1 z ++ em' x.2 z) (fun x => wt x.1 * wt' x.2) := by
  obtain ⟨P, g1, g2⟩ := hf
  obtain ⟨Q, g3, g4⟩ := hg
  exact ⟨_, g1.mul g3, g2.mul g4⟩
theorem sum {ι : Type*} [Fintype ι] {n : ι → ℕ} {X : ι → Type*} {em : ∀ i, X i → Z → List Γ}
    {wt : ∀ i, X i → F} (h : ∀ i, Runs (n i) (em i) (wt i)) :
    Runs (∑ i, n i) (fun (x : Σ i, X i) => em x.1 x.2) (fun x => wt x.1 x.2) := by
  choose P h1 h2 using h
  exact ⟨∑ i, P i, RatLe.sum _ _ _ fun i _ => h1 i, IsRuns.sum h2⟩
theorem add {n m : ℕ} {X Y : Type*} {em : X → Z → List Γ} {wt : X → F}
    {em' : Y → Z → List Γ} {wt' : Y → F} (hf : Runs n em wt) (hg : Runs m em' wt') :
    Runs (n + m) (Sum.elim em em') (Sum.elim wt wt') := by
  classical
  obtain ⟨P, g1, g2⟩ := hf
  obtain ⟨Q, g3, g4⟩ := hg
  refine ⟨P + Q, g1.add g3, fun v => ?_⟩
  obtain ⟨R, h1, h2⟩ := g2 v
  obtain ⟨R', h3, h4⟩ := g4 v
  refine ⟨R.disjSum R', ?_, ?_⟩
  · rintro (x | x)
    · simp [h1]
    · simp [h3]
  · rw [hat_add, h2, h4, Finset.sum_disjSum]
    simp
theorem kstar {n : ℕ} {X : Type*} {em : X → Z → List Γ} {wt : X → F} (hf : Runs n em wt)
    (hne : ∀ x, ∃ z, em x z ≠ []) :
    Runs (n + 1) (fun (l : List X) z => l.flatMap fun x => em x z) (fun l => (l.map wt).prod) := by
  obtain ⟨P, g1, g2⟩ := hf
  refine ⟨_, g1.kstar, g2.kstar fun x h => ?_⟩
  obtain ⟨z, hz⟩ := hne x
  exact hz (congrFun h z)
theorem one : Runs 1 (fun (_ : Unit) (_ : Z) => ([] : List Γ)) (fun _ => (1 : F)) :=
  ⟨_, RatLe.one, IsRuns.one⟩
theorem pick {κ : Type*} [Fintype κ] (w : κ → Z → List Γ) (c : κ → F) :
    Runs (∑ k, (2 * ∑ z, (w k z).length + 1)) w c := by
  classical
  refine ⟨Series.body (fun k => chanWord (w k)) c, ?_, fun v => ?_⟩
  · have := RatLe.body (F := F) (fun k => chanWord (w k)) c
    simpa only [length_chanWord] using this
  · refine ⟨univ.filter fun k => w k = v, by simp, ?_⟩
    rw [hat_body, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [proj_chanWord]
    by_cases h : w k = v
    · simp [h]
    · simp [h, Ne.symm h]
theorem const (w : Z → List Γ) :
    Runs (2 * ∑ z, (w z).length + 1) (fun (_ : Unit) => w) (fun _ => (1 : F)) := by
  have := pick (F := F) (fun _ : Unit => w) (fun _ => 1)
  simpa using this
theorem pi {k : ℕ} {n : Fin k → ℕ} {X : Fin k → Type*} {em : ∀ i, X i → Z → List Γ}
    {wt : ∀ i, X i → F} (h : ∀ i, Runs (n i) (em i) (wt i)) :
    Runs (∑ i, n i + 1) (fun (x : ∀ i, X i) z => (List.ofFn fun i => em i (x i) z).flatten)
      (fun x => ∏ i, wt i (x i)) := by
  induction k with
  | zero =>
    refine Runs.mono (n := 1) ((one (F := F) (Z := Z) (Γ := Γ)).congr
      ⟨fun _ => (), fun _ i => i.elim0, fun x => ?_, fun _ => rfl⟩ ?_ ?_) (by omega)
    · funext i; exact i.elim0
    · intro y z; simp
    · intro y; simp
  | succ k ih =>
    have h1 := (h 0).mul (ih (n := fun i => n i.succ) (X := fun i => X i.succ) (em := fun i => em i.succ)
      (wt := fun i => wt i.succ) fun i => h i.succ)
    refine (h1.congr (Fin.consEquiv X).symm ?_ ?_).mono ?_
    · intro y z
      simp [Fin.consEquiv, List.ofFn_succ, Fin.tail]
    · intro y
      simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.tail]
    · rw [Fin.sum_univ_succ]; omega
end Runs
end Nc
end
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F] {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {X : Type*}
def Mt (em : X → Ch S J → List Γ) (u : J → List Γ) (x : X) : Prop :=
  (∀ s, em x (.tp s false) = em x (.tp s true)) ∧ ∀ j, em x (.inp j) = u j
theorem Mt.eq_tup {em : X → Ch S J → List Γ} {u : J → List Γ} {x : X} (h : Mt em u x) :
    em x = tup (fun s => em x (.tp s true)) u := by
  funext z
  match z with
  | .tp s false => exact h.1 s
  | .tp s true => rfl
  | .inp j => exact h.2 j
theorem Mt.of_tup {em : X → Ch S J → List Γ} {u : J → List Γ} {x : X} {W : S → List Γ}
    (h : em x = tup W u) : Mt em u x ∧ (fun s => em x (.tp s true)) = W := by
  refine ⟨⟨fun s => ?_, fun j => ?_⟩, ?_⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · funext s; rw [h]; rfl
theorem IsRuns.val_eq {P : Series F (Ch S J × Γ)} {em : X → Ch S J → List Γ} {wt : X → F}
    (h : IsRuns P em wt) (t : ℕ) (u : J → List Γ) (R : Finset X)
    (hR : ∀ x, x ∈ R ↔ Mt em u x ∧ ∑ s, (em x (.tp s true)).length ≤ t) :
    val t P u = ∑ x ∈ R, wt x := by
  classical
  rw [val, ← Finset.sum_fiberwise_of_maps_to (s := R) (t := contents S Γ t)
    (g := fun x s => em x (.tp s true))]
  · refine Finset.sum_congr rfl fun W hW => ?_
    refine h.of_fib _ fun x => ?_
    rw [Finset.mem_filter, hR]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h1.eq_tup, h3]
    · intro h1
      obtain ⟨h2, h3⟩ := Mt.of_tup h1
      refine ⟨⟨h2, ?_⟩, h3⟩
      rw [mem_contents, ← h3] at hW
      exact hW
  · intro x hx
    rw [mem_contents]
    exact ((hR x).1 hx).2
theorem IsRuns.exists_mt {P : Series F (Ch S J × Γ)} {em : X → Ch S J → List Γ} {wt : X → F}
    (h : IsRuns P em wt) {u : J → List Γ} {W : S → List Γ} (hW : hat P (tup W u) ≠ 0) :
    ∃ x, Mt em u x ∧ (fun s => em x (.tp s true)) = W := by
  obtain ⟨x, hx, -⟩ := h.exists_run hW
  exact ⟨x, Mt.of_tup hx⟩
theorem IsRuns.bdd {P : Series F (Ch S J × Γ)} {em : X → Ch S J → List Γ} {wt : X → F}
    (h : IsRuns P em wt) {u : J → List Γ} {t : ℕ}
    (ht : ∀ x, Mt em u x → ∑ s, (em x (.tp s true)).length ≤ t) : Bdd t P u := by
  intro W hW
  obtain ⟨x, hx, rfl⟩ := h.exists_mt hW
  exact ht x hx
end Nc
end
section
namespace Nc
open Finset
section Codes
variable {κ Γ : Type*}
theorem flatMap_inj {f : κ → List Γ} (hne : ∀ a, f a ≠ [])
    (hf : ∀ a b u v, f a ++ u = f b ++ v → a = b) :
    Function.Injective fun l : List κ => l.flatMap f := by
  intro l
  induction l with
  | nil =>
    rintro (_ | ⟨b, l'⟩) h
    · rfl
    · simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.1 h.symm).1 (hne b)
  | cons a l ih =>
    rintro (_ | ⟨b, l'⟩) h
    · simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.1 h).1 (hne a)
    · simp only [List.flatMap_cons] at h
      obtain rfl := hf a b _ _ h
      rw [ih (List.append_cancel_left h)]
theorem flatten_ofFn_single {k : ℕ} (i : Fin k) (w : Fin k → List Γ) (h : ∀ j, j ≠ i → w j = []) :
    (List.ofFn w).flatten = w i := by
  have h1 : (List.ofFn w).flatten = (List.finRange k).flatMap fun j => if j = i then w j else [] := by
    rw [List.ofFn_eq_map, ← List.flatMap_def]
    refine List.flatMap_congr fun j _ => ?_
    by_cases e : j = i
    · simp [e]
    · simp [e, h j e]
  rw [h1]
  exact flatMap_ite_eq _ (List.nodup_finRange k) i (List.mem_finRange i) w
theorem flatten_ofFn_nil {k : ℕ} (w : Fin k → List Γ) (h : ∀ j, w j = []) : (List.ofFn w).flatten = [] := by
  rw [List.flatten_eq_nil_iff]
  intro l hl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
  exact h j
end Codes
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
def on (zs : Finset Z) (w : List Γ) : Z → List Γ := fun z => if z ∈ zs then w else []
theorem on_append (zs : Finset Z) (w w' : List Γ) (z : Z) : on zs w z ++ on zs w' z = on zs (w ++ w') z := by
  unfold on; split_ifs <;> simp
theorem flatMap_on {κ : Type*} (zs : Finset Z) (f : κ → List Γ) (l : List κ) (z : Z) :
    (l.flatMap fun k => on zs (f k) z) = on zs (l.flatMap f) z := by
  unfold on
  split_ifs
  · rfl
  · simp
theorem sum_on (zs : Finset Z) (w : List Γ) : ∑ z, (on zs w z).length = zs.card * w.length := by
  unfold on
  simp only [apply_ite List.length, List.length_nil]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
namespace Runs
theorem letter {κ : Type*} [Fintype κ] (zs : Finset Z) (f : κ → Γ) (c : κ → F) :
    Runs (Fintype.card κ * (2 * zs.card + 1)) (fun k => on zs [f k]) c := by
  refine (pick (fun k => on zs [f k]) c).mono ?_
  simp [sum_on]
theorem word (zs : Finset Z) (w : List Γ) :
    Runs (2 * (zs.card * w.length) + 1) (fun _ : Unit => on zs w) (fun _ => (1 : F)) := by
  refine (const (on zs w)).mono ?_
  rw [sum_on]
end Runs
end Nc
end
section
namespace Nc
open Finset
section Star
variable {F : Type*} [CommRing F] {Z Γ : Type*} [Fintype Z] [DecidableEq Z] [Fintype Γ] [DecidableEq Γ]
theorem Runs.wordstar {κ : Type*} [Fintype κ] (zs : Finset Z) (hz : zs.Nonempty) (f : κ → Γ) :
    Runs (Fintype.card κ * (2 * zs.card + 1) + 1) (fun l : List κ => on zs (l.map f)) (fun _ => (1 : F)) := by
  obtain ⟨z₀, hz₀⟩ := hz
  have h := (Runs.letter (F := F) zs f fun _ => 1).kstar fun k => ⟨z₀, by simp [on, hz₀]⟩
  refine h.congr (Equiv.refl _) (fun l z => ?_) fun l => by simp
  rw [Equiv.refl_apply, flatMap_on]
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.map_cons]; rfl
end Star
end Nc
namespace Nc.Uni
inductive Sy (M K : Type) where
  | bit (x : Bool)
  | semi
  | md (m : M)
  | kd (k : K)
  | col (c : Fin 4 → Bool)
  | mark
  | dot
  | flag (f : Bool)
  | bar
  deriving DecidableEq, Fintype
abbrev Bl (K : Type) := K ⊕ (Fin 4 → Bool)
variable {M K : Type}
def be : Bl K → Sy M K
  | .inl k => .kd k
  | .inr c => .col c
def ol : Option (Bl K) → Sy M K
  | none => .mark
  | some b => be b
theorem ol_inj : Function.Injective (ol : Option (Bl K) → Sy M K) := by
  rintro (_ | (a | a)) (_ | (b | b)) h <;> simp [ol, be] at h <;> simp [h]
theorem ol_ne_dot (o : Option (Bl K)) : (ol o : Sy M K) ≠ .dot := by
  rcases o with _ | (a | a) <;> simp [ol, be]
theorem ol_ne_bar (o : Option (Bl K)) : (ol o : Sy M K) ≠ .bar := by
  rcases o with _ | (a | a) <;> simp [ol, be]
inductive Tp (K : Type) where
  | rg (i : Fin 5)
  | md
  | cp
  | fr
  | lk
  | ls
  | bk (b : Bl K)
  | cm (k : Bool)
  deriving DecidableEq, Fintype
abbrev Zc (K : Type) := Ch (Tp K) Unit
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
variable {A : Type*} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]
abbrev lsT : Zc K := .tp .ls true
abbrev lsF : Zc K := .tp .ls false
def rw' (f : Bool) (w : List (Option (Bl K))) : List (Sy M K) := .flag f :: (w.map ol ++ [.dot])
abbrev NB (M K : Type) := {γ : Sy M K // γ ≠ .bar}
abbrev Dr (K : Type) := Bool × Bl K × List (Option (Bl K))
def emDr (d : Dr K) : Zc K → List (Sy M K) := fun z =>
  on {lsT} (rw' d.1 (some d.2.1 :: d.2.2)) z ++ on {.tp (.bk d.2.1) false} (rw' d.1 (d.2.2 ++ [some d.2.1])) z
theorem runs_dr : Runs (Fintype.card (Bl K) * (10 + 3 + (Fintype.card (Option (Bl K)) * 5 + 1) + 7))
    (emDr : Dr K → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h := Runs.sum (F := A) fun b : Bl K =>
    (((Runs.letter (F := A) (Z := Zc K) {lsT, .tp (.bk b) false} (fun f : Bool => (Sy.flag f : Sy M K)) (fun _ => 1)).mul
    (Runs.word (F := A) {lsT} [(be b : Sy M K)])).mul
    (Runs.wordstar (F := A) {lsT, .tp (.bk b) false} ⟨lsT, by simp⟩ (ol : Option (Bl K) → Sy M K))).mul
    (Runs.const (F := A) fun z : Zc K => on {lsT} [(Sy.dot : Sy M K)] z ++ on {.tp (.bk b) false} [be b, Sy.dot] z)
  refine (h.congr ⟨fun d => ⟨d.2.1, (((d.1, ()), d.2.2), ())⟩, fun y => (y.2.1.1.1, y.1, y.2.1.2), fun d => rfl,
    fun y => rfl⟩ (fun d z => ?_) fun d => by simp).mono ?_
  · obtain ⟨f, b, w⟩ := d
    simp only [Equiv.coe_fn_mk, emDr, rw']
    by_cases h1 : z = lsT
    · subst h1
      simp [on, ol]
    · by_cases h2 : z = .tp (.bk b) false
      · subst h2
        simp [on, ol]
      · simp [on, h1, h2]
  · have hc : ∀ b : Bl K, ({lsT, .tp (.bk b) false} : Finset (Zc K)).card = 2 := fun b => Finset.card_pair (by simp)
    simp only [hc, List.length_append, Finset.sum_add_distrib, sum_on]
    simp
    ring_nf
    omega
def barSet : Finset (Zc K) := insert lsT (univ.image fun b : Bl K => (.tp (.bk b) false : Zc K))
abbrev Ps (M K : Type) := List (Dr K) × (Bl K → List (NB M K))
noncomputable def bsl (K : Type) [Fintype K] [DecidableEq K] : List (Bl K) := List.ofFn (Fintype.equivFin (Bl K)).symm
theorem mem_bsl (b : Bl K) : b ∈ bsl K := by
  rw [bsl, List.mem_ofFn]
  exact ⟨Fintype.equivFin (Bl K) b, by simp⟩
theorem bsl_nodup : (bsl K).Nodup := by
  rw [bsl, List.nodup_ofFn]
  exact Equiv.injective _
noncomputable def emCo (m : Bl K → List (NB M K)) : Zc K → List (Sy M K) := fun z =>
  (List.ofFn fun i => on {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true, lsF}
      ((m ((Fintype.equivFin (Bl K)).symm i)).map Subtype.val) z ++
    on {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true} [Sy.bar] z).flatten ++ on {lsF} [Sy.bar] z
theorem runs_co : Runs (Fintype.card (Bl K) * (Fintype.card (Sy M K) * 5 + 1 + 3) + 1 + 3)
    (emCo : (Bl K → List (NB M K)) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h0 : ∀ i : Fin (Fintype.card (Bl K)), Runs (Fintype.card (Sy M K) * 5 + 1 + 3)
      (fun (w : List (NB M K)) (z : Zc K) => on {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true, lsF}
        (w.map Subtype.val) z ++ on {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true} [Sy.bar] z)
      (fun _ => (1 : A)) := by
    intro i
    have h1 := (Runs.wordstar (F := A) (Z := Zc K) {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true, lsF}
      ⟨lsF, by simp⟩ (Subtype.val : NB M K → Sy M K)).mul
      (Runs.word (F := A) (Z := Zc K) {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true} [(Sy.bar : Sy M K)])
    refine (h1.congr ⟨fun w => (w, ()), Prod.fst, fun w => rfl, fun y => rfl⟩ (fun w z => rfl) fun w => by simp).mono ?_
    have hc : ({.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true, lsF} : Finset (Zc K)).card = 2 :=
      Finset.card_pair (by simp)
    have hs : Fintype.card (NB M K) ≤ Fintype.card (Sy M K) := Fintype.card_subtype_le _
    rw [hc, Finset.card_singleton, List.length_singleton]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right 5 hs) 1) (by norm_num)
  have h := (Runs.pi h0).mul (Runs.word (F := A) (Z := Zc K) {lsF} [(Sy.bar : Sy M K)])
  refine (h.congr ⟨fun m => ((fun i => m ((Fintype.equivFin (Bl K)).symm i)), ()),
    fun y b => y.1 (Fintype.equivFin (Bl K) b), fun m => by simp, fun y => by simp⟩ (fun m z => rfl) fun m => ?_).mono ?_
  · simp
  · simp
noncomputable def emPs (p : Ps M K) : Zc K → List (Sy M K) := fun z =>
  (p.1.flatMap fun d => emDr d z) ++ (on barSet [Sy.bar] z ++ emCo p.2 z)
def dimPs (m k : ℕ) : ℕ := (k * (10 + 3 + ((k + 1) * 5 + 1) + 7) + 1) + ((2 * (k + 1) + 1) + (k * (m * 5 + 1 + 3) + 1 + 3))
theorem emDr_ne (d : Dr K) : ∃ z, (emDr d : Zc K → List (Sy M K)) z ≠ [] := ⟨lsT, by simp [emDr, on, rw']⟩
theorem card_barSet : (barSet : Finset (Zc K)).card ≤ Fintype.card (Bl K) + 1 := by
  unfold barSet
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le
theorem runs_ps : Runs (dimPs (Fintype.card (Sy M K)) (Fintype.card (Bl K)))
    (emPs : Ps M K → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h := ((runs_dr (A := A) (M := M) (K := K)).kstar fun d => emDr_ne d).mul
    ((Runs.word (F := A) (Z := Zc K) barSet [(Sy.bar : Sy M K)]).mul (runs_co (A := A) (M := M) (K := K)))
  refine (h.congr ⟨fun p => (p.1, (), p.2), fun y => (y.1, y.2.2), fun p => rfl, fun y => rfl⟩ (fun p z => rfl)
    fun p => ?_).mono ?_
  · simp
  · have := card_barSet (K := K)
    unfold dimPs
    rw [Fintype.card_option]
    simp only [List.length_singleton, mul_one]
    omega
def emFi (l : List (Bool × List (Bl K))) : Zc K → List (Sy M K) := fun z =>
  (l.flatMap fun d => on {lsT} (rw' d.1 (none :: d.2.map some)) z ++
    on {.tp (.cm false) false, .tp (.cm true) false} (rw' d.1 (d.2.map some)) z) ++ on {lsT} [Sy.bar] z
theorem runs_fi : Runs (14 + 3 + (Fintype.card (Bl K) * 7 + 1) + 7 + 1 + 3)
    (emFi : List (Bool × List (Bl K)) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have hc : ({lsT, .tp (.cm false) false, .tp (.cm true) false} : Finset (Zc K)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have h1 := (((Runs.letter (F := A) (Z := Zc K) {lsT, .tp (.cm false) false, .tp (.cm true) false}
      (fun f : Bool => (Sy.flag f : Sy M K)) (fun _ => 1)).mul
    (Runs.word (F := A) {lsT} [(Sy.mark : Sy M K)])).mul
    (Runs.wordstar (F := A) {lsT, .tp (.cm false) false, .tp (.cm true) false} ⟨lsT, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.word (F := A) {lsT, .tp (.cm false) false, .tp (.cm true) false} [(Sy.dot : Sy M K)])
  have h2 := h1.congr (em' := fun (d : Bool × List (Bl K)) z => on {lsT} (rw' d.1 (none :: d.2.map some)) z ++
    on {.tp (.cm false) false, .tp (.cm true) false} (rw' d.1 (d.2.map some)) z) (wt' := fun _ => 1)
    ⟨fun d => (((d.1, ()), d.2), ()), fun y => (y.1.1.1, y.1.2), fun d => rfl, fun y => rfl⟩ (fun d z => by
      obtain ⟨f, w⟩ := d
      have hw : (w.map some).map (ol : Option (Bl K) → Sy M K) = w.map be := by
        rw [List.map_map]; rfl
      simp only [Equiv.coe_fn_mk, rw', List.map_cons, hw]
      by_cases h1 : z = lsT
      · subst h1
        simp [on, ol]
      · by_cases h2 : z = .tp (.cm false) false
        · subst h2
          simp [on]
        · by_cases h3 : z = .tp (.cm true) false
          · subst h3
            simp [on]
          · simp [on, h1, h2, h3]) (fun d => by simp)
  have h3 := (h2.kstar fun d => ⟨lsT, by simp [on, rw']⟩).mul (Runs.word (F := A) (Z := Zc K) {lsT} [(Sy.bar : Sy M K)])
  refine (h3.congr ⟨fun l => (l, ()), Prod.fst, fun l => rfl, fun y => rfl⟩ (fun l z => rfl) fun l => by simp).mono ?_
  rw [hc]
  simp
end Nc.Uni
end
section
namespace Nc.Sort
variable {n : ℕ} {B : Type*} [DecidableEq B]
abbrev Rc (n : ℕ) (B : Type*) := Bool × (Fin n → B)
def pass (bs : List B) (j : Fin n) (l : List (Rc n B)) : List (Rc n B) :=
  bs.flatMap fun b => l.filter fun r => r.2 j = b
def srt (bs : List B) (l : List (Rc n B)) : ℕ → List (Rc n B)
  | 0 => l
  | j + 1 => if h : j < n then pass bs ⟨j, h⟩ (srt bs l j) else srt bs l j
def keys (bs : List B) : ℕ → List (List B)
  | 0 => [[]]
  | j + 1 => bs.flatMap fun b => (keys bs j).map fun k => k ++ [b]
theorem mem_keys {bs : List B} (hbs : ∀ b, b ∈ bs) (j : ℕ) (k : List B) : k ∈ keys bs j ↔ k.length = j := by
  induction j generalizing k with
  | zero => simp [keys]
  | succ j ih =>
    simp only [keys, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨b, -, k, rfl, rfl⟩
      simp
    · intro h
      rcases List.eq_nil_or_concat k with rfl | ⟨k', b, rfl⟩
      · simp at h
      · exact ⟨b, hbs b, k', by simpa using h, by simp⟩
theorem keys_nodup {bs : List B} (hn : bs.Nodup) (j : ℕ) : (keys bs j).Nodup := by
  induction j with
  | zero => simp [keys]
  | succ j ih =>
    rw [keys, List.nodup_flatMap]
    refine ⟨fun b _ => ih.map fun a b h => by simpa using h, ?_⟩
    refine List.Pairwise.imp ?_ hn
    intro b b' hne
    rw [Function.onFun, List.disjoint_left]
    intro k hk hk'
    simp only [List.mem_map] at hk hk'
    obtain ⟨a, -, rfl⟩ := hk
    obtain ⟨a', -, h⟩ := hk'
    have := List.append_inj' h rfl
    simp at this
    exact hne this.2.symm
theorem srt_eq (bs : List B) (l : List (Rc n B)) (j : ℕ) (hj : j ≤ n) :
    srt bs l j = (keys bs j).flatMap fun k => l.filter fun r => (List.ofFn r.2).take j = k := by
  induction j with
  | zero => simp [srt, keys]
  | succ j ih =>
    have hlt : j < n := hj
    rw [srt, dif_pos hlt, ih hlt.le, pass, keys, List.flatMap_assoc]
    refine List.flatMap_congr fun b _ => ?_
    rw [List.filter_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun k hk => ?_
    rw [List.filter_filter]
    refine List.filter_congr fun r _ => ?_
    have h1 : (List.ofFn r.2).take (j + 1) = (List.ofFn r.2).take j ++ [r.2 ⟨j, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
      simp
    rw [h1]
    by_cases e1 : (List.ofFn r.2).take j = k
    · subst e1; simp
    · have : ¬ ((List.ofFn r.2).take j ++ [r.2 ⟨j, hlt⟩] = k ++ [b]) := by
        intro h
        exact e1 (List.append_inj' h rfl).1
      simp [e1, this]
def chk : Option (Fin n → B) → List (Rc n B) → Prop
  | _, [] => True
  | p, r :: l => (r.1 = false ∨ p = some r.2) ∧ chk (some r.2) l
def headOk : List (Rc n B) → Prop
  | [] => True
  | r :: _ => r.1 = false
theorem chk_same (k : Fin n → B) (g l : List (Rc n B)) (hg : ∀ r ∈ g, r.2 = k) :
    chk (some k) (g ++ l) ↔ chk (some k) l := by
  induction g with
  | nil => rfl
  | cons r g ih =>
    have : r.2 = k := hg r (by simp)
    rw [List.cons_append, chk, this]
    simp [ih fun r hr => hg r (by simp [hr])]
theorem chk_groups (K : List (Fin n → B)) (hK : K.Nodup) (g : (Fin n → B) → List (Rc n B))
    (hg : ∀ k, ∀ r ∈ g k, r.2 = k) (p : Option (Fin n → B)) (hp : ∀ k ∈ K, p ≠ some k) :
    chk p (K.flatMap g) ↔ ∀ k ∈ K, headOk (g k) := by
  induction K generalizing p with
  | nil => simp [chk]
  | cons k K ih =>
    rw [List.nodup_cons] at hK
    rw [List.flatMap_cons, List.forall_mem_cons]
    rcases hgk : g k with _ | ⟨r, g'⟩
    · rw [List.nil_append, ih hK.2 p fun k' hk' => hp k' (by simp [hk'])]
      simp [headOk]
    · have hr : r.2 = k := hg k r (by simp [hgk])
      have hpk := hp k (by simp)
      rw [List.cons_append, chk, hr, chk_same k _ _ fun r' hr' => hg k r' (by simp [hgk, hr']),
        ih hK.2 (some k) fun k' hk' h => hK.1 (by
          have := Option.some_injective _ h
          rwa [this])]
      simp [headOk, hpk]
theorem flatMap_pmap_eq {α β γ : Type*} {P : α → Prop} (f : ∀ a, P a → β) (g : β → List γ)
    (g' : α → List γ) (l : List α) (H : ∀ a ∈ l, P a) (h : ∀ a (ha : P a), g (f a ha) = g' a) :
    (l.pmap f H).flatMap g = l.flatMap g' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.pmap_cons, List.flatMap_cons, List.flatMap_cons, h, ih]
theorem chk_srt {bs : List B} (hbs : ∀ b, b ∈ bs) (hn : bs.Nodup) (l : List (Rc n B)) :
    chk none (srt bs l n) ↔ ∀ k, headOk (l.filter fun r => r.2 = k) := by
  have e : srt bs l n = ((keys bs n).pmap (fun k (hk : k.length = n) => fun i : Fin n => k.get (i.cast hk.symm))
      fun k hk => (mem_keys hbs n k).1 hk).flatMap fun k => l.filter fun r => r.2 = k := by
    rw [srt_eq bs l n le_rfl]
    symm
    refine flatMap_pmap_eq _ _ _ _ _ fun k hk => List.filter_congr fun r _ => ?_
    have : r.2 = (fun i : Fin n => k.get (i.cast hk.symm)) ↔ (List.ofFn r.2).take n = k := by
      rw [List.take_of_length_le (by simp)]
      subst hk
      constructor
      · intro h
        rw [h]
        exact List.ofFn_get k
      · intro h
        funext i
        have h2 : (List.ofFn r.2).get (i.cast (by simp)) = r.2 i := by simp
        rw [← h2, List.get_of_eq h]
        rfl
    simp only [this]
  rw [e, chk_groups]
  · constructor
    · intro h k
      refine h k ?_
      rw [List.mem_pmap]
      refine ⟨List.ofFn k, (mem_keys hbs _ _).2 (by simp), ?_⟩
      funext i
      simp
    · intro h k _
      exact h k
  · refine List.Nodup.pmap ?_ (keys_nodup hn n)
    intro a ha b hb h
    refine List.ext_get (by rw [ha, hb]) fun i h1 h2 => ?_
    have := congrFun h ⟨i, ha ▸ h1⟩
    simpa using this
  · intro k r hr
    simpa using (List.mem_filter.1 hr).2
  · intro k _
    simp
theorem chk_table {bs : List B} (hbs : ∀ b, b ∈ bs) (hn : bs.Nodup) (T L : List (Fin n → B)) :
    chk none (srt bs (T.map (fun x => (false, x)) ++ L.map fun x => (true, x)) n) ↔ ∀ x ∈ L, x ∈ T := by
  rw [chk_srt hbs hn]
  have h1 : ∀ k, (T.map (fun x => ((false, x) : Rc n B)) ++ L.map fun x => (true, x)).filter
      (fun r => r.2 = k) = (T.filter (· = k)).map (fun x => (false, x)) ++
        (L.filter (· = k)).map fun x => (true, x) := by
    intro k
    rw [List.filter_append, List.filter_map, List.filter_map]
    rfl
  simp only [h1]
  constructor
  · intro h x hx
    have := h x
    by_contra hT
    have e : T.filter (· = x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [decide_eq_true_eq]
      rintro rfl
      exact hT ha
    have hx' : x ∈ L.filter (· = x) := by simp [hx]
    rw [e] at this
    rcases hL : L.filter (· = x) with _ | ⟨a, l⟩
    · rw [hL] at hx'; simp at hx'
    · rw [hL] at this
      simp [headOk] at this
  · intro h k
    rcases hT : T.filter (· = k) with _ | ⟨a, l⟩
    · have : L.filter (· = k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp only [decide_eq_true_eq]
        rintro rfl
        have := h a ha
        have h2 : a ∈ T.filter (· = a) := by simp [this]
        rw [hT] at h2
        simp at h2
      simp [this, headOk]
    · simp [headOk]
theorem sum_filter [Fintype B] (j : Fin n) (l : List (Rc n B)) :
    ∑ b, (l.filter fun r => r.2 j = b).length = l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have : ∀ b, ((r :: l).filter fun r => r.2 j = b).length =
        (if r.2 j = b then 1 else 0) + (l.filter fun r => r.2 j = b).length := by
      intro b
      rw [List.filter_cons]
      by_cases h : r.2 j = b
      · simp [h, add_comm]
      · simp [h]
    simp only [this, Finset.sum_add_distrib, ih]
    simp [add_comm]
theorem length_pass [Fintype B] {bs : List B} (hbs : ∀ b, b ∈ bs) (hn : bs.Nodup) (j : Fin n)
    (l : List (Rc n B)) : (pass bs j l).length = l.length := by
  rw [pass, List.length_flatMap, ← List.sum_toFinset _ hn]
  have : bs.toFinset = Finset.univ := by ext b; simp [hbs]
  rw [this, sum_filter]
theorem length_srt [Fintype B] {bs : List B} (hbs : ∀ b, b ∈ bs) (hn : bs.Nodup)
    (l : List (Rc n B)) (j : ℕ) : (srt bs l j).length = l.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [srt]
    split_ifs with h
    · rw [length_pass hbs hn, ih]
    · exact ih
end Nc.Sort
end
section
namespace Nc.Uni
open Finset
section Pure
variable {κ : Type*}
def chkG : Option κ → List (Bool × κ) → Prop
  | _, [] => True
  | p, r :: l => (r.1 = false ∨ p = some r.2) ∧ chkG (some r.2) l
theorem chkG_map {n : ℕ} {B κ : Type*} (φ : (Fin n → B) → κ) (hφ : Function.Injective φ)
    (p : Option (Fin n → B)) (l : List (Sort.Rc n B)) :
    chkG (p.map φ) (l.map fun r => (r.1, φ r.2)) ↔ Sort.chk p l := by
  induction l generalizing p with
  | nil => simp [chkG, Sort.chk]
  | cons r l ih =>
    rw [List.map_cons, chkG, Sort.chk]
    have h1 := ih (some r.2)
    rw [Option.map_some] at h1
    rw [h1]
    refine and_congr (or_congr Iff.rfl ?_) Iff.rfl
    rcases p with _ | q
    · simp
    · simp [hφ.eq_iff]
abbrev RdG (κ : Type*) := ((Bool × κ) × κ) ⊕ (Bool × κ)
def RdG.fst : RdG κ → Bool × κ
  | .inl (r, _) => r
  | .inr r => r
def RdG.snd : RdG κ → Bool × κ
  | .inl (_, x) => (false, x)
  | .inr r => (true, r.2)
theorem RdG.ext {d d' : RdG κ} (h1 : d.fst = d'.fst) (h2 : d.snd = d'.snd) : d = d' := by
  rcases d with ⟨r, x⟩ | r <;> rcases d' with ⟨r', x'⟩ | r' <;> simp_all [RdG.fst, RdG.snd]
theorem RdG.exists_iff (r r' : Bool × κ) :
    (∃ d : RdG κ, d.fst = r ∧ d.snd = r') ↔ (r'.1 = false ∨ some r.2 = some r'.2) := by
  constructor
  · rintro ⟨⟨r, x⟩ | r, rfl, rfl⟩ <;> simp [RdG.fst, RdG.snd]
  · rcases r' with ⟨f, x⟩
    rintro (h | h)
    · simp only at h
      subst h
      exact ⟨.inl (r, x), rfl, rfl⟩
    · simp only [Option.some.injEq] at h
      subst h
      cases f
      · exact ⟨.inl (r, r.2), rfl, rfl⟩
      · exact ⟨.inr r, rfl, rfl⟩
theorem cmpG_iff (r : Bool × κ) (l : List (Bool × κ)) :
    (∃ (ds : List (RdG κ)) (r' : Bool × κ), ds.map RdG.snd = l ∧ ds.map RdG.fst ++ [r'] = r :: l) ↔
      chkG (some r.2) l := by
  induction l generalizing r with
  | nil =>
    simp only [chkG, iff_true]
    exact ⟨[], r, rfl, rfl⟩
  | cons a l ih =>
    rw [chkG, ← ih, ← RdG.exists_iff]
    constructor
    · rintro ⟨_ | ⟨d, ds⟩, r', h1, h2⟩
      · simp at h1
      · simp only [List.map_cons, List.cons.injEq, List.cons_append] at h1 h2
        exact ⟨⟨d, h2.1, h1.1⟩, ds, r', h1.2, h2.2⟩
    · rintro ⟨⟨d, h1, h2⟩, ds, r', h3, h4⟩
      exact ⟨d :: ds, r', by simp [h2, h3], by simp [h1, h4]⟩
abbrev XG (κ : Type*) := κ × List (RdG κ) × (Bool × κ)
def PlG (y : XG κ) : List (Bool × κ) := (false, y.1) :: y.2.1.map RdG.snd
def QlG (y : XG κ) : List (Bool × κ) := y.2.1.map RdG.fst ++ [y.2.2]
theorem exists_cmpG {l : List (Bool × κ)} (hl : l ≠ []) : (∃ y : XG κ, PlG y = l ∧ QlG y = l) ↔ chkG none l := by
  obtain ⟨r, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [chkG, ← cmpG_iff]
  constructor
  · rintro ⟨⟨x, ds, r'⟩, h1, h2⟩
    simp only [PlG, List.cons.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    exact ⟨Or.inl rfl, ds, r', h1, h2⟩
  · rintro ⟨h, ds, r', h1, h2⟩
    have h : r.1 = false := by simpa using h
    obtain ⟨f, x⟩ := r
    simp only at h
    subst h
    exact ⟨(x, ds, r'), by simp [PlG, h1], h2⟩
theorem cmpG_unique {y y' : XG κ} (h1 : PlG y = PlG y') (h2 : QlG y = QlG y') : y = y' := by
  obtain ⟨x, ds, r⟩ := y
  obtain ⟨x', ds', r'⟩ := y'
  simp only [PlG, List.cons.injEq, Prod.mk.injEq, true_and] at h1
  simp only [QlG] at h2
  obtain ⟨rfl, h1⟩ := h1
  have hl : ds.length = ds'.length := by simpa using congrArg List.length h1
  obtain ⟨h4, h3⟩ := List.append_inj h2 (by simpa using hl)
  obtain rfl : r = r' := by simpa using h3
  obtain rfl : ds = ds' := by
    clear h3 h2
    induction ds generalizing ds' with
    | nil => simpa using hl.symm
    | cons d ds ih =>
      rcases ds' with _ | ⟨d', ds'⟩
      · simp at hl
      · simp only [List.map_cons, List.cons.injEq] at h1 h4
        rw [RdG.ext h4.1 h1.1, ih ds' h1.2 (by simpa using hl) h4.2]
  rfl
end Pure
variable {A : Type*} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]
abbrev Rk (K : Type) := Bool × List (Bl K)
def rk (r : Rk K) : List (Sy M K) := rw' r.1 (r.2.map some)
theorem rk_eq (r : Rk K) : (rk r : List (Sy M K)) = .flag r.1 :: (r.2.map be ++ [.dot]) := by
  rw [rk, rw', List.map_map]; rfl
abbrev cP : Zc K := .tp (.cm false) true
abbrev cQ : Zc K := .tp (.cm true) true
theorem runs_rk (zs : Finset (Zc K)) (hz : zs.Nonempty) :
    Runs (2 * (2 * zs.card + 1) + (Fintype.card (Bl K) * (2 * zs.card + 1) + 1) + (2 * zs.card + 1))
      (fun r : Rk K => on zs (rk r : List (Sy M K))) (fun _ => (1 : A)) := by
  have h := ((Runs.letter (F := A) zs (fun f : Bool => (Sy.flag f : Sy M K)) (fun _ => 1)).mul
    (Runs.wordstar (F := A) zs hz (be : Bl K → Sy M K))).mul (Runs.word (F := A) zs [(Sy.dot : Sy M K)])
  refine (h.congr ⟨fun r => ((r.1, r.2), ()), fun y => (y.1.1, y.1.2), fun r => rfl, fun y => rfl⟩ (fun r z => ?_)
    fun r => ?_).mono ?_
  · simp only [Equiv.coe_fn_mk, on_append, rk_eq]
    rfl
  · simp
  · simp
def emRd (d : RdG (List (Bl K))) : Zc K → List (Sy M K) := fun z => on {cP} (rk d.snd) z ++ on {cQ} (rk d.fst) z
theorem runs_rdG : Runs ((9 + (Fintype.card (Bl K) * 3 + 1) + (3 + (Fintype.card (Bl K) * 3 + 1) + 3)) +
    (6 + 3 + (Fintype.card (Bl K) * 5 + 1) + 5)) (emRd : RdG (List (Bl K)) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have hpq : (cP : Zc K) ≠ cQ := by simp
  have h1 := (runs_rk (A := A) (M := M) (K := K) {cQ} ⟨cQ, by simp⟩).mul
    (((Runs.word (F := A) (Z := Zc K) {cP} [(Sy.flag false : Sy M K)]).mul
    (Runs.wordstar (F := A) {cP} ⟨cP, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.word (F := A) {cP} [(Sy.dot : Sy M K)]))
  have h2 := (((Runs.letter (F := A) (Z := Zc K) {cQ} (fun f : Bool => (Sy.flag f : Sy M K)) (fun _ => 1)).mul
    (Runs.word (F := A) {cP} [(Sy.flag true : Sy M K)])).mul
    (Runs.wordstar (F := A) {cP, cQ} ⟨cP, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.word (F := A) {cP, cQ} [(Sy.dot : Sy M K)])
  refine ((h1.add h2).congr ⟨Sum.map (fun y => (y.1, (((), y.2), ()))) (fun y => (((y.1, ()), y.2), ())),
    Sum.map (fun y => (y.1, y.2.1.2)) (fun y => (y.1.1.1, y.1.2)), fun y => ?_, fun y => ?_⟩
    (fun y z => ?_) fun y => ?_).mono ?_
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.elim_inl, emRd, RdG.fst, RdG.snd, rk_eq]
      by_cases hz : z = cP
      · subst hz; simp [on]
      · simp [on, hz]
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, Sum.elim_inr, emRd, RdG.fst, RdG.snd, rk_eq]
      by_cases hz : z = cP
      · subst hz; simp [on]
      · by_cases hz' : z = cQ
        · subst hz'; simp [on]
        · simp [on, hz, hz']
  · rcases y with ⟨a, b⟩ | ⟨a, b⟩ <;> simp
  · rw [Finset.card_pair hpq]
    simp
    omega
def emCm (y : XG (List (Bl K))) : Zc K → List (Sy M K) := fun z =>
  on {cP} ((PlG y).flatMap rk) z ++ on {cQ} ((QlG y).flatMap rk) z
def dimCm (k : ℕ) : ℕ := (3 + (k * 3 + 1) + 3) +
  ((((9 + (k * 3 + 1) + (3 + (k * 3 + 1) + 3)) + (6 + 3 + (k * 5 + 1) + 5)) + 1) + (6 + (k * 3 + 1) + 3))
theorem runs_cm : Runs (dimCm (Fintype.card (Bl K)))
    (emCm : XG (List (Bl K)) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have hk := (runs_rdG (A := A) (M := M) (K := K)).kstar fun d => ⟨cP, by simp [emRd, on, rk_eq]⟩
  have h := (((Runs.word (F := A) (Z := Zc K) {cP} [(Sy.flag false : Sy M K)]).mul
    (Runs.wordstar (F := A) {cP} ⟨cP, by simp⟩ (be : Bl K → Sy M K))).mul
    (Runs.word (F := A) {cP} [(Sy.dot : Sy M K)])).mul
    (hk.mul (runs_rk (A := A) (M := M) (K := K) {cQ} ⟨cQ, by simp⟩))
  refine (h.congr ⟨fun y => ((((), y.1), ()), y.2), fun y => (y.1.1.2, y.2), fun y => rfl, fun y => rfl⟩
    (fun y z => ?_) fun y => ?_).mono ?_
  · obtain ⟨w, ds, r⟩ := y
    simp only [Equiv.coe_fn_mk, emCm, PlG, QlG]
    by_cases hz : z = cP
    · subst hz
      simp [on, emRd, rk_eq, List.flatMap_map]
    · by_cases hz' : z = cQ
      · subst hz'
        simp [on, emRd, rk_eq, List.flatMap_map]
      · simp [on, emRd, hz, hz']
  · simp
  · unfold dimCm
    simp
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
section Blocks
variable {Γ : Type*}
theorem cut_inj {a : Γ} {w w' x x' : List Γ} (hw : a ∉ w) (hw' : a ∉ w') (h : w ++ a :: x = w' ++ a :: x') :
    w = w' ∧ x = x' := by
  induction w generalizing w' with
  | nil =>
    rcases w' with _ | ⟨b, w'⟩
    · simpa using h
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) hw'
  | cons b w ih =>
    rcases w' with _ | ⟨b', w'⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) hw
    · simp only [List.cons_append, List.cons.injEq, List.mem_cons, not_or] at h hw hw'
      obtain ⟨h1, h2⟩ := ih hw.2 hw'.2 h.2
      exact ⟨by rw [h.1, h1], h2⟩
def blocks (a : Γ) (ws : List (List Γ)) : List Γ := ws.flatMap fun w => w ++ [a]
theorem blocks_cons (a : Γ) (w : List Γ) (ws : List (List Γ)) : blocks a (w :: ws) = w ++ a :: blocks a ws := by
  simp [blocks]
theorem blocks_append (a : Γ) (ws ws' : List (List Γ)) : blocks a (ws ++ ws') = blocks a ws ++ blocks a ws' := by
  simp [blocks]
theorem blocks_inj {a : Γ} {ws ws' : List (List Γ)} (h : ∀ w ∈ ws, a ∉ w) (h' : ∀ w ∈ ws', a ∉ w)
    (e : blocks a ws = blocks a ws') : ws = ws' := by
  induction ws generalizing ws' with
  | nil =>
    rcases ws' with _ | ⟨w', ws'⟩
    · rfl
    · rw [blocks_cons] at e
      simp [blocks] at e
  | cons w ws ih =>
    rcases ws' with _ | ⟨w', ws'⟩
    · rw [blocks_cons] at e
      simp [blocks] at e
    · rw [blocks_cons, blocks_cons] at e
      obtain ⟨h1, h2⟩ := cut_inj (h w (by simp)) (h' w' (by simp)) e
      rw [h1, ih (fun w hw => h w (by simp [hw])) (fun w hw => h' w (by simp [hw])) h2]
theorem length_blocks (a : Γ) (ws : List (List Γ)) : (blocks a ws).length = (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [blocks_cons, List.length_append, List.length_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega
end Blocks
variable {A : Type*} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]
theorem rw'_inj {f f' : Bool} {w w' : List (Option (Bl K))} {u v : List (Sy M K)}
    (h : rw' f w ++ u = rw' f' w' ++ v) : f = f' ∧ w = w' ∧ u = v := by
  simp only [rw', List.cons_append, List.cons.injEq, Sy.flag.injEq, List.append_assoc, List.singleton_append] at h
  obtain ⟨rfl, h⟩ := h
  have hd : ∀ w : List (Option (Bl K)), (Sy.dot : Sy M K) ∉ w.map ol := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨o, -, ho⟩ := hw
    exact ol_ne_dot o ho
  obtain ⟨h1, h2⟩ := cut_inj (hd w) (hd w') h
  exact ⟨rfl, List.map_injective_iff.2 ol_inj h1, h2⟩
def encW (l : List (Bool × List (Option (Bl K)))) : List (Sy M K) := l.flatMap fun r => rw' r.1 r.2
theorem encW_inj : Function.Injective (encW : List (Bool × List (Option (Bl K))) → List (Sy M K)) := by
  refine flatMap_inj (fun r => by simp [rw']) ?_
  rintro ⟨f, w⟩ ⟨f', w'⟩ u v h
  obtain ⟨rfl, rfl, -⟩ := rw'_inj h
  rfl
theorem bar_rw' (f : Bool) (w : List (Option (Bl K))) : (Sy.bar : Sy M K) ∉ rw' f w := by
  simp only [rw', List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false, not_or]
  refine ⟨by simp, ?_, by simp⟩
  rintro ⟨o, -, ho⟩
  exact ol_ne_bar o ho
theorem bar_encW (l : List (Bool × List (Option (Bl K)))) : (Sy.bar : Sy M K) ∉ encW l := by
  rw [encW, List.mem_flatMap]
  rintro ⟨r, -, h⟩
  exact bar_rw' _ _ h
def dIn (d : List (Dr K)) : List (Bool × List (Option (Bl K))) := d.map fun d => (d.1, some d.2.1 :: d.2.2)
def dOut (b : Bl K) (d : List (Dr K)) : List (Bool × List (Option (Bl K))) :=
  (d.filter fun d => d.2.1 = b).map fun d => (d.1, d.2.2 ++ [some d.2.1])
def fIn (l : List (Rk K)) : List (Bool × List (Option (Bl K))) := l.map fun r => (r.1, none :: r.2.map some)
def fOut (l : List (Rk K)) : List (Bool × List (Option (Bl K))) := l.map fun r => (r.1, r.2.map some)
noncomputable def cOut (m : Bl K → List (NB M K)) : List (Sy M K) := ((bsl K).flatMap m).map Subtype.val
abbrev XU (M K : Type) := List (Ps M K) × List (Rk K) × XG (List (Bl K))
noncomputable def emU (x : XU M K) : Zc K → List (Sy M K) := fun z =>
  (x.1.flatMap fun p => emPs p z) ++ (emFi x.2.1 z ++ emCm x.2.2 z)
def dimU (m k : ℕ) : ℕ := (dimPs m k + 1) + ((14 + 3 + (k * 7 + 1) + 7 + 1 + 3) + dimCm k)
theorem runs_U : Runs (dimU (Fintype.card (Sy M K)) (Fintype.card (Bl K)))
    (emU : XU M K → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h := ((runs_ps (A := A) (M := M) (K := K)).kstar fun p => ⟨lsT, by
    intro h
    have := congrArg List.length h
    simp [emPs, on, barSet] at this⟩).mul ((runs_fi (A := A) (M := M) (K := K)).mul (runs_cm (A := A) (M := M) (K := K)))
  refine h.congr (Equiv.refl _) (fun y z => rfl) fun y => ?_
  simp
section Values
theorem mem_barSet_lsT : (lsT : Zc K) ∈ barSet := by simp [barSet]
theorem mem_barSet_bk (b : Bl K) : (.tp (.bk b) false : Zc K) ∈ barSet := by simp [barSet]
theorem not_barSet {z : Zc K} (h1 : z ≠ lsT) (h2 : ∀ b, z ≠ .tp (.bk b) false) : z ∉ barSet := by
  simp only [barSet, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
  exact ⟨h1, fun b e => h2 b e.symm⟩
theorem emCo_lsF (m : Bl K → List (NB M K)) : emCo m lsF = cOut m ++ [Sy.bar] := by
  unfold emCo cOut
  have h1 : ∀ i : Fin (Fintype.card (Bl K)), on {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true, lsF}
      ((m ((Fintype.equivFin (Bl K)).symm i)).map Subtype.val) (lsF : Zc K) ++
      on {.tp (.bk ((Fintype.equivFin (Bl K)).symm i)) true} [(Sy.bar : Sy M K)] lsF =
      (m ((Fintype.equivFin (Bl K)).symm i)).map Subtype.val := by
    intro i
    simp [on]
  simp only [h1]
  rw [bsl, List.map_flatMap, List.flatMap_def, List.map_ofFn]
  simp only [on, mem_singleton, if_true]
  rfl
theorem emCo_bk_true (m : Bl K → List (NB M K)) (b : Bl K) :
    emCo m (.tp (.bk b) true) = (m b).map Subtype.val ++ [Sy.bar] := by
  unfold emCo
  rw [flatten_ofFn_single (Fintype.equivFin (Bl K) b)]
  · simp [on]
  · intro k hk
    have : b ≠ (Fintype.equivFin (Bl K)).symm k := by
      rintro rfl
      simp at hk
    simp [on, this]
theorem emCo_other (m : Bl K → List (NB M K)) {z : Zc K} (h1 : z ≠ lsF) (h2 : ∀ b, z ≠ .tp (.bk b) true) :
    emCo m z = [] := by
  unfold emCo
  rw [flatten_ofFn_nil]
  · simp [on, h1]
  · intro i
    simp [on, h1, h2]
theorem emPs_lsT (p : Ps M K) : emPs p lsT = encW (dIn p.1) ++ [Sy.bar] := by
  have h1 : emCo p.2 (lsT : Zc K) = [] := emCo_other _ (by simp) (by simp)
  have h2 : ∀ d : Dr K, (emDr d lsT : List (Sy M K)) = rw' d.1 (some d.2.1 :: d.2.2) := by
    intro d; simp [emDr, on]
  unfold emPs
  rw [h1]
  simp only [h2, on, mem_barSet_lsT, if_true, List.append_nil]
  rw [encW, dIn, List.flatMap_map]
theorem emPs_lsF (p : Ps M K) : emPs p lsF = cOut p.2 ++ [Sy.bar] := by
  have h1 : (lsF : Zc K) ∉ barSet := not_barSet (by simp) (by simp)
  have h2 : ∀ d : Dr K, (emDr d lsF : List (Sy M K)) = [] := by
    intro d; simp [emDr, on]
  unfold emPs
  rw [emCo_lsF]
  simp [h2, on, h1]
theorem emPs_bk_false (p : Ps M K) (b : Bl K) : emPs p (.tp (.bk b) false) = encW (dOut b p.1) ++ [Sy.bar] := by
  have h1 : emCo p.2 (.tp (.bk b) false : Zc K) = [] := emCo_other _ (by simp) (by simp)
  have h2 : ∀ d : Dr K, (emDr d (.tp (.bk b) false) : List (Sy M K)) =
      if d.2.1 = b then rw' d.1 (d.2.2 ++ [some d.2.1]) else [] := by
    intro d
    by_cases h : d.2.1 = b
    · subst h; simp [emDr, on]
    · simp [emDr, on, h, Ne.symm h]
  have h3 : ∀ l : List (Dr K), (l.flatMap fun d => (if d.2.1 = b then rw' d.1 (d.2.2 ++ [some d.2.1]) else [] : List (Sy M K))) =
      (l.filter fun d => d.2.1 = b).flatMap fun d => rw' d.1 (d.2.2 ++ [some d.2.1]) := by
    intro l
    induction l with
    | nil => rfl
    | cons d l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      by_cases h : d.2.1 = b <;> simp [h]
  unfold emPs
  rw [h1]
  simp only [h2, on, mem_barSet_bk, if_true, List.append_nil]
  rw [h3, encW, dOut, List.flatMap_map]
theorem emPs_bk_true (p : Ps M K) (b : Bl K) : emPs p (.tp (.bk b) true) = (p.2 b).map Subtype.val ++ [Sy.bar] := by
  have h1 : (.tp (.bk b) true : Zc K) ∉ barSet := not_barSet (by simp) (by simp)
  have h2 : ∀ d : Dr K, (emDr d (.tp (.bk b) true) : List (Sy M K)) = [] := by
    intro d; simp [emDr, on]
  unfold emPs
  rw [emCo_bk_true]
  simp [h2, on, h1]
theorem emPs_other (p : Ps M K) {z : Zc K} (h1 : z ≠ lsT) (h2 : z ≠ lsF) (h3 : ∀ b s, z ≠ .tp (.bk b) s) : emPs p z = [] := by
  have e1 : emCo p.2 z = [] := emCo_other _ h2 fun b => h3 b true
  have e2 : ∀ d : Dr K, (emDr d z : List (Sy M K)) = [] := by
    intro d; simp [emDr, on, h1, h3]
  have e3 : z ∉ (barSet : Finset (Zc K)) := not_barSet h1 fun b => h3 b false
  unfold emPs
  rw [e1]
  simp [e2, on, e3]
theorem emFi_lsT (l : List (Rk K)) : (emFi l lsT : List (Sy M K)) = encW (fIn l) ++ [Sy.bar] := by
  simp [emFi, on, encW, fIn, List.flatMap_map]
theorem emFi_cm (l : List (Rk K)) (k : Bool) : (emFi l (.tp (.cm k) false) : List (Sy M K)) = encW (fOut l) := by
  cases k <;> simp [emFi, on, encW, fOut, List.flatMap_map]
theorem emFi_other (l : List (Rk K)) {z : Zc K} (h1 : z ≠ lsT) (h2 : ∀ k, z ≠ .tp (.cm k) false) :
    (emFi l z : List (Sy M K)) = [] := by
  simp [emFi, on, h1, h2]
theorem rk_flatMap (l : List (Rk K)) : (l.flatMap rk : List (Sy M K)) = encW (fOut l) := by
  rw [encW, fOut, List.flatMap_map]; rfl
theorem emCm_true (y : XG (List (Bl K))) (k : Bool) :
    (emCm y (.tp (.cm k) true) : List (Sy M K)) = encW (fOut (if k then QlG y else PlG y)) := by
  cases k <;> simp [emCm, on, ← rk_flatMap]
theorem emCm_other (y : XG (List (Bl K))) {z : Zc K} (h : ∀ k, z ≠ .tp (.cm k) true) :
    (emCm y z : List (Sy M K)) = [] := by
  simp [emCm, on, h]
theorem emU_lsT (x : XU M K) : emU x lsT = blocks Sy.bar (x.1.map (fun p => encW (dIn p.1)) ++ [encW (fIn x.2.1)]) := by
  unfold emU
  rw [emFi_lsT, emCm_other _ (by simp), blocks_append]
  simp only [emPs_lsT]
  simp [blocks, List.flatMap_map]
theorem emU_lsF (x : XU M K) : emU x lsF = blocks Sy.bar (x.1.map fun p => cOut p.2) := by
  unfold emU
  rw [emFi_other _ (by simp) (by simp), emCm_other _ (by simp)]
  simp only [emPs_lsF]
  simp [blocks, List.flatMap_map]
theorem emU_bk_false (x : XU M K) (b : Bl K) :
    emU x (.tp (.bk b) false) = blocks Sy.bar (x.1.map fun p => encW (dOut b p.1)) := by
  unfold emU
  rw [emFi_other _ (by simp) (by simp), emCm_other _ (by simp)]
  simp only [emPs_bk_false]
  simp [blocks, List.flatMap_map]
theorem emU_bk_true (x : XU M K) (b : Bl K) :
    emU x (.tp (.bk b) true) = blocks Sy.bar (x.1.map fun p => (p.2 b).map Subtype.val) := by
  unfold emU
  rw [emFi_other _ (by simp) (by simp), emCm_other _ (by simp)]
  simp only [emPs_bk_true]
  simp [blocks, List.flatMap_map]
theorem emU_cm_false (x : XU M K) (k : Bool) : emU x (.tp (.cm k) false) = encW (fOut x.2.1) := by
  have h : ∀ p : Ps M K, emPs p (.tp (.cm k) false) = [] := fun p => emPs_other p (by simp) (by simp) (by simp)
  unfold emU
  rw [emFi_cm, emCm_other _ (by simp)]
  simp [h]
theorem emU_cm_true (x : XU M K) (k : Bool) :
    emU x (.tp (.cm k) true) = encW (fOut (if k then QlG x.2.2 else PlG x.2.2)) := by
  have h : ∀ p : Ps M K, emPs p (.tp (.cm k) true) = [] := fun p => emPs_other p (by simp) (by simp) (by simp)
  unfold emU
  rw [emFi_other _ (by simp) (by simp), emCm_true]
  simp [h]
theorem emU_other (x : XU M K) {z : Zc K} (h1 : z ≠ lsT) (h2 : z ≠ lsF) (h3 : ∀ b s, z ≠ .tp (.bk b) s)
    (h4 : ∀ k s, z ≠ .tp (.cm k) s) : emU x z = [] := by
  have h : ∀ p : Ps M K, emPs p z = [] := fun p => emPs_other p h1 h2 h3
  unfold emU
  rw [emFi_other _ h1 (fun k => h4 k false), emCm_other _ (fun k => h4 k true)]
  simp [h]
end Values
end Nc.Uni
end
section
namespace Nc.Uni
open Finset Nc.Sort
variable {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {n : ℕ}
def rst (j : ℕ) (x : Fin n → Bl K) : List (Option (Bl K)) :=
  ((List.ofFn x).drop (j + 1)).map some ++ none :: ((List.ofFn x).take j).map some
def rot (j : ℕ) (x : Fin n → Bl K) : List (Option (Bl K)) :=
  ((List.ofFn x).drop j).map some ++ none :: ((List.ofFn x).take j).map some
theorem rot_cons {j : ℕ} (hj : j < n) (x : Fin n → Bl K) : rot j x = some (x ⟨j, hj⟩) :: rst j x := by
  rw [rot, rst, List.drop_eq_getElem_cons (by simpa using hj)]
  simp
theorem rot_succ {j : ℕ} (hj : j < n) (x : Fin n → Bl K) : rot (j + 1) x = rst j x ++ [some (x ⟨j, hj⟩)] := by
  rw [rot, rst, List.take_succ_eq_append_getElem (by simpa using hj)]
  simp
theorem rot_zero (x : Fin n → Bl K) : rot 0 x = (List.ofFn x).map some ++ [none] := by simp [rot]
theorem rot_last (x : Fin n → Bl K) : rot n x = none :: (List.ofFn x).map some := by
  rw [rot, List.drop_of_length_le (by simp), List.take_of_length_le (by simp)]
  rfl
def recs (j : ℕ) (l : List (Rc n (Bl K))) : List (Bool × List (Option (Bl K))) := l.map fun r => (r.1, rot j r.2)
def dl (j : ℕ) (hj : j < n) (l : List (Rc n (Bl K))) : List (Dr K) := l.map fun r => (r.1, r.2 ⟨j, hj⟩, rst j r.2)
theorem dIn_dl (j : ℕ) (hj : j < n) (l : List (Rc n (Bl K))) : dIn (dl j hj l) = recs j l := by
  rw [dIn, dl, recs, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, rot_cons hj]
theorem dOut_dl (j : ℕ) (hj : j < n) (l : List (Rc n (Bl K))) (b : Bl K) :
    dOut b (dl j hj l) = recs (j + 1) (l.filter fun r => r.2 ⟨j, hj⟩ = b) := by
  rw [dOut, dl, recs, List.filter_map, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, rot_succ hj]
theorem dIn_inj : Function.Injective (dIn : List (Dr K) → _) := by
  refine List.map_injective_iff.2 ?_
  rintro ⟨f, b, w⟩ ⟨f', b', w'⟩ h
  simp only [Prod.mk.injEq, List.cons.injEq, Option.some.injEq] at h
  rw [h.1, h.2.1, h.2.2]
theorem fIn_inj : Function.Injective (fIn : List (Rk K) → _) := by
  refine List.map_injective_iff.2 ?_
  rintro ⟨f, w⟩ ⟨f', w'⟩ h
  simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
  rw [h.1, List.map_injective_iff.2 (Option.some_injective _) h.2]
theorem fOut_inj : Function.Injective (fOut : List (Rk K) → _) := by
  refine List.map_injective_iff.2 ?_
  rintro ⟨f, w⟩ ⟨f', w'⟩ h
  simp only [Prod.mk.injEq] at h
  rw [h.1, List.map_injective_iff.2 (Option.some_injective _) h.2]
def toNB (w : List (Sy M K)) (h : Sy.bar ∉ w) : List (NB M K) := w.attachWith _ fun _ hγ e => h (e ▸ hγ)
theorem toNB_val (w : List (Sy M K)) (h : Sy.bar ∉ w) : (toNB w h).map Subtype.val = w := by
  rw [toNB, List.attachWith_map_subtype_val]
theorem nb_inj : Function.Injective (List.map (Subtype.val : NB M K → Sy M K)) :=
  List.map_injective_iff.2 Subtype.val_injective
def cps (j : ℕ) (hj : j < n) (l : List (Rc n (Bl K))) : Ps M K :=
  (dl j hj l, fun b => toNB (encW (dOut b (dl j hj l))) (bar_encW _))
theorem cOut_cps (j : ℕ) (hj : j < n) (l : List (Rc n (Bl K))) :
    cOut (cps (M := M) j hj l).2 = encW (recs (j + 1) (Sort.pass (bsl K) ⟨j, hj⟩ l)) := by
  rw [cOut, List.map_flatMap]
  simp only [cps, toNB_val, dOut_dl]
  rw [Sort.pass, recs, List.map_flatMap, encW, List.flatMap_assoc]
  rfl
noncomputable def canon (l : List (Rc n (Bl K))) : ℕ → ℕ → List (Ps M K)
  | 0, _ => []
  | k + 1, j => if hj : j < n then cps j hj (srt (bsl K) l j) :: canon l k (j + 1) else []
noncomputable def finL (l : List (Rc n (Bl K))) : List (Rk K) := (srt (bsl K) l n).map fun r => (r.1, List.ofFn r.2)
theorem recs_last (l : List (Rc n (Bl K))) : recs n (srt (bsl K) l n) = fIn (finL l) := by
  rw [recs, fIn, finL, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp, rot_last]
theorem srt_ne_nil {l : List (Rc n (Bl K))} (hl : l ≠ []) (j : ℕ) : srt (bsl K) l j ≠ [] := by
  intro h
  have h1 := length_srt (B := Bl K) mem_bsl bsl_nodup l j
  rw [h] at h1
  exact hl (List.length_eq_zero_iff.1 h1.symm)
theorem bar_cOut (m : Bl K → List (NB M K)) : (Sy.bar : Sy M K) ∉ cOut m := by
  rw [cOut, List.mem_map]
  rintro ⟨γ, -, h⟩
  exact γ.2 h
theorem passes_iff {l : List (Rc n (Bl K))} (hl : l ≠ []) (k j : ℕ) (hjk : j + k = n) (ps : List (Ps M K))
    (fin : List (Rk K)) :
    ((encW (recs j (srt (bsl K) l j)) :: ps.map fun p => cOut p.2) =
        (ps.map fun p => encW (dIn p.1)) ++ [encW (fIn fin)] ∧
      ∀ p ∈ ps, ∀ b, encW (dOut b p.1) = (p.2 b).map Subtype.val) ↔ ps = canon l k j ∧ fin = finL l := by
  induction k generalizing j ps with
  | zero =>
    obtain rfl : j = n := by omega
    rw [recs_last]
    rcases ps with _ | ⟨p, ps⟩
    · simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true, canon, true_and]
      constructor
      · rintro ⟨h, -⟩
        exact (fIn_inj (encW_inj h)).symm
      · rintro rfl
        exact ⟨rfl, by simp⟩
    · simp only [canon, reduceCtorEq, false_and, iff_false]
      rintro ⟨h, -⟩
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      have h1 := encW_inj h.1
      have hne : srt (bsl K) l j ≠ [] := srt_ne_nil hl j
      rw [finL] at h1
      obtain ⟨r, l', hr⟩ := List.exists_cons_of_ne_nil hne
      rw [hr] at h1
      rcases hp : p.1 with _ | ⟨d, d'⟩
      · rw [hp] at h1
        simp [fIn, dIn] at h1
      · rw [hp] at h1
        simp [fIn, dIn] at h1
  | succ k ih =>
    have hj : j < n := by omega
    have hne : srt (bsl K) l j ≠ [] := srt_ne_nil hl j
    rw [canon, dif_pos hj]
    rcases ps with _ | ⟨p, ps⟩
    · simp only [reduceCtorEq, false_and, iff_false]
      rintro ⟨h, -⟩
      simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at h
      have h1 := encW_inj h
      obtain ⟨r, l', hr⟩ := List.exists_cons_of_ne_nil hne
      rw [hr, recs, List.map_cons, rot_cons hj] at h1
      rcases fin with _ | ⟨d, d'⟩
      · simp [fIn] at h1
      · simp [fIn] at h1
    · have hs : srt (bsl K) l (j + 1) = Sort.pass (bsl K) ⟨j, hj⟩ (srt (bsl K) l j) := by rw [srt, dif_pos hj]
      have key : (encW (recs j (srt (bsl K) l j)) : List (Sy M K)) = encW (dIn p.1) → (∀ b, encW (dOut b p.1) = (p.2 b).map Subtype.val) →
          p = cps j hj (srt (bsl K) l j) := by
        intro h1 h2
        have h3 : p.1 = dl j hj (srt (bsl K) l j) := by
          have := encW_inj h1
          rw [← dIn_dl j hj] at this
          exact (dIn_inj this).symm
        refine Prod.ext h3 ?_
        funext b
        apply nb_inj
        rw [← h2 b, h3]
        exact (toNB_val _ (bar_encW _)).symm
      constructor
      · rintro ⟨h, h2⟩
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
        have hp := key h.1 fun b => h2 p (by simp) b
        subst hp
        rw [cOut_cps, ← hs] at h
        obtain ⟨h3, h4⟩ := (ih (j + 1) (by omega) ps).1 ⟨h.2, fun q hq => h2 q (by simp [hq])⟩
        exact ⟨by rw [h3], h4⟩
      · rintro ⟨h, h2⟩
        rw [List.cons.injEq] at h
        obtain ⟨rfl, h3⟩ := h
        obtain ⟨h4, h5⟩ := (ih (j + 1) (by omega) ps).2 ⟨h3, h2⟩
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.cons_append, List.cons.injEq]
          refine ⟨?_, ?_⟩
          · rw [cps, dIn_dl]
          · rw [cOut_cps, ← hs]
            exact h4
        · intro q hq b
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact (toNB_val _ (bar_encW _)).symm
          · exact h5 q hq b
structure IMU (x : XU M K) (w : List (Sy M K)) : Prop where
  ls : w ++ Sy.bar :: emU x lsF = emU x lsT
  bk : ∀ b, emU x (.tp (.bk b) false) = emU x (.tp (.bk b) true)
  cm : ∀ k, emU x (.tp (.cm k) false) = emU x (.tp (.cm k) true)
theorem imu_iff {l : List (Rc n (Bl K))} (hl : l ≠ []) (x : XU M K) :
    IMU x (encW (recs 0 l)) ↔ x.1 = canon l n 0 ∧ x.2.1 = finL l ∧ PlG x.2.2 = finL l ∧ QlG x.2.2 = finL l := by
  have h0 := passes_iff hl n 0 (by omega) x.1 x.2.1
  rw [show srt (bsl K) l 0 = l from rfl] at h0
  have e1 : (encW (recs 0 l) ++ Sy.bar :: emU x lsF = emU x lsT) ↔
      (encW (recs 0 l) :: x.1.map fun p => cOut p.2) = (x.1.map fun p => encW (dIn p.1)) ++ [encW (fIn x.2.1)] := by
    rw [emU_lsF, emU_lsT, ← blocks_cons]
    constructor
    · intro h
      refine blocks_inj ?_ ?_ h
      · intro w hw
        rw [List.mem_cons, List.mem_map] at hw
        rcases hw with rfl | ⟨p, -, rfl⟩
        · exact bar_encW _
        · exact bar_cOut _
      · intro w hw
        rw [List.mem_append, List.mem_map, List.mem_singleton] at hw
        rcases hw with ⟨p, -, rfl⟩ | rfl <;> exact bar_encW _
    · intro h
      rw [h]
  have e2 : (∀ b, emU x (.tp (.bk b) false) = emU x (.tp (.bk b) true)) ↔
      ∀ p ∈ x.1, ∀ b, encW (dOut b p.1) = (p.2 b).map Subtype.val := by
    have e3 : ∀ b, emU x (.tp (.bk b) false) = emU x (.tp (.bk b) true) ↔
        ∀ p ∈ x.1, encW (dOut b p.1) = (p.2 b).map Subtype.val := by
      intro b
      rw [emU_bk_false, emU_bk_true]
      constructor
      · intro h p hp
        have h2 := blocks_inj (by
          intro w hw
          rw [List.mem_map] at hw
          obtain ⟨p, -, rfl⟩ := hw
          exact bar_encW _) (by
          intro w hw
          rw [List.mem_map] at hw
          obtain ⟨p, -, rfl⟩ := hw
          rw [List.mem_map]
          rintro ⟨γ, -, h⟩
          exact γ.2 h) h
        exact List.map_inj_left.1 h2 p hp
      · intro h
        rw [List.map_congr_left h]
    exact ⟨fun h p hp b => (e3 b).1 (h b) p hp, fun h b => (e3 b).2 fun p hp => h p hp b⟩
  have e4 : (∀ k, emU x (.tp (.cm k) false) = emU x (.tp (.cm k) true)) ↔ x.2.1 = PlG x.2.2 ∧ x.2.1 = QlG x.2.2 := by
    simp only [emU_cm_false, emU_cm_true]
    constructor
    · intro h
      exact ⟨fOut_inj (encW_inj (h false)), fOut_inj (encW_inj (h true))⟩
    · rintro ⟨h1, h2⟩ k
      cases k
      · simp only [Bool.false_eq_true, if_false]; rw [h1]
      · simp only [if_true]; rw [h2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a1, a2⟩ := h0.1 ⟨e1.1 h1, e2.1 h2⟩
    obtain ⟨a3, a4⟩ := e4.1 h3
    exact ⟨a1, a2, by rw [← a3, a2], by rw [← a4, a2]⟩
  · rintro ⟨a1, a2, a3, a4⟩
    obtain ⟨b1, b2⟩ := h0.2 ⟨a1, a2⟩
    exact ⟨e1.2 b1, e2.2 b2, e4.2 ⟨by rw [a2, a3], by rw [a2, a4]⟩⟩
theorem imu_unique {l : List (Rc n (Bl K))} (hl : l ≠ []) {x x' : XU M K} (h : IMU x (encW (recs 0 l)))
    (h' : IMU x' (encW (recs 0 l))) : x = x' := by
  rw [imu_iff hl] at h h'
  refine Prod.ext (h.1.trans h'.1.symm) (Prod.ext (h.2.1.trans h'.2.1.symm) ?_)
  exact cmpG_unique (h.2.2.1.trans h'.2.2.1.symm) (h.2.2.2.trans h'.2.2.2.symm)
theorem imu_exists {l : List (Rc n (Bl K))} (hl : l ≠ []) :
    (∃ x : XU M K, IMU x (encW (recs 0 l))) ↔ chk none (srt (bsl K) l n) := by
  have hne : finL l ≠ [] := by
    rw [finL, Ne, List.map_eq_nil_iff]
    exact srt_ne_nil hl n
  have h1 : chkG none (finL l) ↔ chk none (srt (bsl K) l n) := by
    have := chkG_map (List.ofFn : (Fin n → Bl K) → List (Bl K)) List.ofFn_injective none (srt (bsl K) l n)
    rwa [Option.map_none] at this
  rw [← h1, ← exists_cmpG hne]
  constructor
  · rintro ⟨x, h⟩
    rw [imu_iff hl] at h
    exact ⟨x.2.2, h.2.2.1, h.2.2.2⟩
  · rintro ⟨y, h2, h3⟩
    refine ⟨(canon l n 0, finL l, y), ?_⟩
    rw [imu_iff hl]
    exact ⟨rfl, rfl, h2, h3⟩
theorem imu_table (T L : List (Fin n → Bl K)) (hT : T ≠ []) :
    (∃ x : XU M K, IMU x (encW (recs 0 (T.map (fun x => (false, x)) ++ L.map fun x => (true, x))))) ↔
      ∀ x ∈ L, x ∈ T := by
  rw [imu_exists (by simp [hT])]
  exact chk_table mem_bsl bsl_nodup T L
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
structure Mach (A M K : Type*) where
  Rl : Type
  [fR : Fintype Rl]
  [dR : DecidableEq Rl]
  src : Rl → M
  dst : Rl → M
  rd : Rl → Option Bool
  lk : Rl → K
  la : Rl → Fin 5
  ak : Rl → K
  af : Rl → Fin 3 → Fin 9
  dr : Rl → Fin 5 → Fin 9
  wt : Rl → A
  m0 : M
  mh : M
  kN : K
instance Mach.inst_fR {A M K : Type*} (t : Mach A M K) : Fintype t.Rl := t.fR
instance Mach.inst_dR {A M K : Type*} (t : Mach A M K) : DecidableEq t.Rl := t.dR
variable {A M K : Type*} (P : Mach A M K)
def rv (i : Fin 5) : Fin 9 := ⟨i.1, by omega⟩
abbrev Rec (K : Type*) := K × (Fin 4 → ℕ)
namespace Mach
abbrev Step := P.Rl × (Fin 9 → ℕ)
variable {P}
def ld (st : P.Step) : Rec K := (P.lk st.1, ![st.2 (rv (P.la st.1)), st.2 5, st.2 6, st.2 7])
def al (st : P.Step) : Rec K :=
  (P.ak st.1, ![st.2 8, st.2 (P.af st.1 0), st.2 (P.af st.1 1), st.2 (P.af st.1 2)])
def wts [CommMonoid A] (tr : List P.Step) : A := (tr.map fun st => P.wt st.1).prod
variable (P)
structure State where
  mode : M
  regs : Fin 5 → ℕ
  heap : List (Rec K)
  n : ℕ
  inp : List Bool
variable {P}
structure Fire (σ : State (M := M) (K := K)) (st : P.Step) : Prop where
  src : P.src st.1 = σ.mode
  regs : ∀ i, st.2 (rv i) = σ.regs i
  fresh : st.2 8 = σ.n + 1
  load : ld st ∈ σ.heap
  read : (P.rd st.1).toList <+: σ.inp
def nxt (σ : State (M := M) (K := K)) (st : P.Step) : State (M := M) (K := K) where
  mode := P.dst st.1
  regs i := st.2 (P.dr st.1 i)
  heap := σ.heap ++ [al st]
  n := σ.n + 1
  inp := σ.inp.drop (P.rd st.1).toList.length
variable (P) in
def Seq : State (M := M) (K := K) → List P.Step → Prop
  | σ, [] => σ.mode = P.mh ∧ σ.inp = []
  | σ, st :: tr => Fire σ st ∧ Seq (nxt σ st) tr
structure GV (σ : State (M := M) (K := K)) (tr : List P.Step) : Prop where
  modes : σ.mode :: tr.map (fun st => P.dst st.1) = tr.map (fun st => P.src st.1) ++ [P.mh]
  regs : ∀ i, ∃ fin, σ.regs i :: tr.map (fun st => st.2 (P.dr st.1 i)) = tr.map (fun st => st.2 (rv i)) ++ [fin]
  fresh : tr.map (fun st => st.2 8) = (List.range tr.length).map fun j => σ.n + 1 + j
  read : (tr.flatMap fun st => (P.rd st.1).toList) = σ.inp
  load : ∀ st ∈ tr, ld st ∈ σ.heap ++ tr.map al
structure Closed (σ : State (M := M) (K := K)) : Prop where
  le : ∀ c ∈ σ.heap, ∀ i, c.2 i ≤ σ.n
  ex : ∀ j ≤ σ.n, ∃ c ∈ σ.heap, c.2 0 = j
  reg : ∀ i, σ.regs i ≤ σ.n
theorem env_cases (p : Fin 9 → Prop) (h : ∀ i : Fin 5, p (rv i)) (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) :
    ∀ i, p i := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
theorem Closed.env {σ : State (M := M) (K := K)} (hσ : Closed σ) {st : P.Step} (hf : Fire σ st) :
    ∀ i, st.2 i ≤ σ.n + 1 := by
  have hl := hσ.le _ hf.load
  refine env_cases _ (fun i => ?_) ?_ ?_ ?_ ?_
  · rw [hf.regs]
    exact (hσ.reg i).trans (Nat.le_succ _)
  · exact (hl 1).trans (Nat.le_succ _)
  · exact (hl 2).trans (Nat.le_succ _)
  · exact (hl 3).trans (Nat.le_succ _)
  · exact hf.fresh.le
theorem Closed.nxt {σ : State (M := M) (K := K)} (hσ : Closed σ) {st : P.Step} (hf : Fire σ st) :
    Closed (Mach.nxt σ st) := by
  have he := hσ.env hf
  constructor
  · intro c hc i
    simp only [Mach.nxt, List.mem_append, List.mem_singleton] at hc ⊢
    rcases hc with hc | rfl
    · exact (hσ.le c hc i).trans (Nat.le_succ _)
    · have h4 : ∀ i : Fin 4, (al st).2 i ≤ σ.n + 1 := by
        intro i
        fin_cases i
        · exact he _
        · exact he _
        · exact he _
        · exact he _
      exact h4 i
  · intro j hj
    simp only [Mach.nxt] at hj ⊢
    rcases Nat.lt_or_ge σ.n j with h | h
    · refine ⟨al st, by simp, ?_⟩
      have : (al st).2 0 = st.2 8 := rfl
      rw [this, hf.fresh]
      omega
    · obtain ⟨c, hc, h0⟩ := hσ.ex j h
      exact ⟨c, by simp [hc], h0⟩
  · intro i
    exact he _
theorem gv_iff {σ : State (M := M) (K := K)} (hσ : Closed σ) (tr : List P.Step) : GV σ tr ↔ Seq P σ tr := by
  induction tr generalizing σ with
  | nil =>
    constructor
    · rintro ⟨h1, -, -, h4, -⟩
      exact ⟨by simpa using h1, by simpa using h4.symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by simp [h1], fun i => ⟨σ.regs i, rfl⟩, rfl, by simp [h2], by simp⟩
  | cons st tr ih =>
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h1
      have hr : ∀ i, σ.regs i = st.2 (rv i) ∧ ∃ fin, st.2 (P.dr st.1 i) :: tr.map (fun st => st.2 (P.dr st.1 i)) =
          tr.map (fun st => st.2 (rv i)) ++ [fin] := by
        intro i
        obtain ⟨fin, hfin⟩ := h2 i
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at hfin
        exact ⟨hfin.1, fin, hfin.2⟩
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.cons.injEq, List.map_map] at h3
      have hfr : ∀ st' ∈ tr, σ.n + 1 < st'.2 8 := by
        intro st' hst
        have hm : st'.2 8 ∈ tr.map fun st => st.2 8 := List.mem_map.2 ⟨st', hst, rfl⟩
        rw [h3.2, List.mem_map] at hm
        obtain ⟨j, -, hj⟩ := hm
        simp only [Function.comp] at hj
        omega
      have hload : ld st ∈ σ.heap := by
        have hm := h5 st (by simp)
        rw [List.mem_append] at hm
        rcases hm with hm | hm
        · exact hm
        · exfalso
          have ha : (ld st).2 0 ≤ σ.n := by
            have : (ld st).2 0 = st.2 (rv (P.la st.1)) := rfl
            rw [this, ← (hr _).1]
            exact hσ.reg _
          rw [List.map_cons, List.mem_cons, List.mem_map] at hm
          rcases hm with e | ⟨st', hst, e⟩
          · have h0 : (ld st).2 0 = (al st).2 0 := by rw [e]
            have h8 : (al st).2 0 = st.2 8 := rfl
            have := h3.1
            omega
          · have h0 : (ld st).2 0 = (al st').2 0 := by rw [e]
            have h8 : (al st').2 0 = st'.2 8 := rfl
            have := hfr st' hst
            omega
      have hf : Fire σ st := by
        refine ⟨h1.1.symm, fun i => (hr i).1.symm, by simpa using h3.1, hload, ?_⟩
        rw [← h4, List.flatMap_cons]
        exact List.prefix_append _ _
      refine ⟨hf, (ih (hσ.nxt hf)).1 ⟨h1.2, fun i => (hr i).2, ?_, ?_, ?_⟩⟩
      · rw [h3.2]
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp, Mach.nxt]
        omega
      · simp only [Mach.nxt]
        rw [← h4, List.flatMap_cons, List.drop_left]
      · intro st' hst
        have hm := h5 st' (by simp [hst])
        simp only [Mach.nxt]
        rw [List.map_cons] at hm
        simpa using hm
    · rintro ⟨hf, h⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := (ih (hσ.nxt hf)).2 h
      refine ⟨?_, fun i => ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.cons_append, List.cons.injEq]
        exact ⟨hf.src.symm, h1⟩
      · obtain ⟨fin, hfin⟩ := h2 i
        refine ⟨fin, ?_⟩
        simp only [List.map_cons, List.cons_append, List.cons.injEq]
        exact ⟨(hf.regs i).symm, hfin⟩
      · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.cons.injEq, List.map_map]
        refine ⟨hf.fresh, ?_⟩
        rw [h3]
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp, Mach.nxt]
        omega
      · rw [List.flatMap_cons, h4]
        simp only [Mach.nxt]
        obtain ⟨rest, hrest⟩ := hf.read
        rw [← hrest, List.drop_left]
      · intro st' hst
        rw [List.mem_cons] at hst
        rw [List.map_cons]
        rcases hst with rfl | hst
        · exact List.mem_append_left _ hf.load
        · have := h5 st' hst
          simp only [Mach.nxt] at this
          simpa using this
theorem Seq.le {σ : State (M := M) (K := K)} (hσ : Closed σ) {tr : List P.Step} (h : Seq P σ tr) :
    ∀ st ∈ tr, ∀ i, st.2 i ≤ σ.n + tr.length := by
  induction tr generalizing σ with
  | nil => simp
  | cons st tr ih =>
    obtain ⟨hf, h⟩ := h
    intro st' hst i
    rw [List.mem_cons] at hst
    rw [List.length_cons]
    rcases hst with rfl | hst
    · have := hσ.env hf i
      omega
    · have := ih (hσ.nxt hf) h st' hst i
      simp only [Mach.nxt] at this
      omega
variable [CommRing A]
variable (P) in
def SumTo {A M K : Type*} [CommRing A] (P : Mach A M K) (σ : State (M := M) (K := K)) (S : A) (B : ℤ) : Prop :=
  ∃ R : Finset (List P.Step), (∀ tr, tr ∈ R ↔ Seq P σ tr) ∧ ∑ tr ∈ R, wts tr = S ∧ ∀ tr ∈ R, (tr.length : ℤ) ≤ B
theorem SumTo.mono {σ : State (M := M) (K := K)} {S : A} {B B' : ℤ} (h : SumTo P σ S B) (hB : B ≤ B') : SumTo P σ S B' := by
  obtain ⟨R, h1, h2, h3⟩ := h
  exact ⟨R, h1, h2, fun tr htr => (h3 tr htr).trans hB⟩
theorem SumTo.halt {σ : State (M := M) (K := K)} (hm : σ.mode = P.mh) (hi : σ.inp = []) (hP : ∀ r, P.src r ≠ P.mh) :
    SumTo P σ 1 0 := by
  classical
  refine ⟨{[]}, fun tr => ?_, by simp [wts], by simp⟩
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨hm, hi⟩
  · intro h
    rcases tr with _ | ⟨st, tr⟩
    · rfl
    · exact absurd (h.1.src.trans hm) (hP _)
theorem SumTo.fin {σ : State (M := M) (K := K)} (hm : σ.mode ≠ P.mh) (F : Finset P.Step) (hF : ∀ st, st ∈ F ↔ Fire σ st)
    (S : P.Step → A) (B : ℤ) (h : ∀ st ∈ F, SumTo P (nxt σ st) (S st) B) :
    SumTo P σ (∑ st ∈ F, P.wt st.1 * S st) (B + 1) := by
  classical
  have h' : ∀ st, ∃ R : Finset (List P.Step), st ∈ F → (∀ tr, tr ∈ R ↔ Seq P (nxt σ st) tr) ∧
      ∑ tr ∈ R, wts tr = S st ∧ ∀ tr ∈ R, (tr.length : ℤ) ≤ B := by
    intro st
    by_cases hst : st ∈ F
    · obtain ⟨R, hR⟩ := h st hst
      exact ⟨R, fun _ => hR⟩
    · exact ⟨∅, fun h => absurd h hst⟩
  choose R hR using h'
  refine ⟨F.biUnion fun st => (R st).image fun tr => st :: tr, fun tr => ?_, ?_, ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨st, hst, tr, htr, rfl⟩
      exact ⟨(hF st).1 hst, ((hR st hst).1 tr).1 htr⟩
    · intro htr
      rcases tr with _ | ⟨st, tr⟩
      · exact absurd htr.1 hm
      · have hst := (hF st).2 htr.1
        exact ⟨st, hst, tr, ((hR st hst).1 tr).2 htr.2, rfl⟩
  · rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun st hst => ?_
      rw [Finset.sum_image (by intro x _ y _ e; simpa using e), ← (hR st hst).2.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun tr _ => by simp [wts]
    · intro st _ st' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro tr h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨t1, -, rfl⟩ := h1
      obtain ⟨t2, -, e⟩ := h2
      exact hne (List.cons.inj e).1.symm
  · intro tr htr
    simp only [Finset.mem_biUnion, Finset.mem_image] at htr
    obtain ⟨st, hst, tr, htr, rfl⟩ := htr
    have := (hR st hst).2.2 tr htr
    rw [List.length_cons]
    push_cast
    omega
theorem SumTo.none {σ : State (M := M) (K := K)} (hm : σ.mode ≠ P.mh) (h : ∀ st : P.Step, ¬ Fire σ st) (B : ℤ) :
    SumTo P σ 0 B := by
  have h1 := SumTo.fin hm (∅ : Finset P.Step) (by simpa using h) (fun _ => 0) 0 (by simp)
  refine ⟨∅, ?_, by simp, by simp⟩
  obtain ⟨R, hR, -, -⟩ := h1
  intro tr
  simp only [Finset.notMem_empty, false_iff]
  intro htr
  rcases tr with _ | ⟨st, tr⟩
  · exact hm htr.1
  · exact h st htr.1
theorem SumTo.one {σ : State (M := M) (K := K)} (hm : σ.mode ≠ P.mh) (st : P.Step) (hst : ∀ st', Fire σ st' ↔ st' = st)
    {S : A} {B : ℤ} (h : SumTo P (nxt σ st) S B) : SumTo P σ (P.wt st.1 * S) (B + 1) := by
  have h1 := SumTo.fin hm {st} (fun st' => by rw [Finset.mem_singleton, hst]) (fun _ => S) B (by
    intro st' hst'
    rw [Finset.mem_singleton] at hst'
    subst hst'
    exact h)
  simpa using h1
theorem SumTo.two {σ : State (M := M) (K := K)} (hm : σ.mode ≠ P.mh) (st st₁ : P.Step) (hne : st ≠ st₁)
    (hst : ∀ st', Fire σ st' ↔ st' = st ∨ st' = st₁) {S S₁ : A} {B : ℤ} (h : SumTo P (nxt σ st) S B)
    (h₁ : SumTo P (nxt σ st₁) S₁ B) : SumTo P σ (P.wt st.1 * S + P.wt st₁.1 * S₁) (B + 1) := by
  classical
  have h1 := SumTo.fin hm {st, st₁} (fun st' => by rw [Finset.mem_insert, Finset.mem_singleton, hst])
    (fun st' => if st' = st then S else S₁) B (by
    intro st' hst'
    rw [Finset.mem_insert, Finset.mem_singleton] at hst'
    rcases hst' with rfl | rfl
    · rw [if_pos rfl]; exact h
    · rw [if_neg hne.symm]; exact h₁)
  rw [Finset.sum_pair hne, if_pos rfl, if_neg hne.symm] at h1
  exact h1
end Mach
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]
def bw (w : List Bool) : List (Sy M K) := w.map .bit ++ [.semi]
def cont (κ : K) (cs : List (Fin 4 → Bool)) : List (Bl K) := .inl κ :: cs.map .inr
def rec' (f : Bool) (κ : K) (cs : List (Fin 4 → Bool)) : List (Sy M K) := rw' f ((cont κ cs).map some ++ [none])
theorem rec'_eq (f : Bool) (κ : K) (cs : List (Fin 4 → Bool)) :
    (rec' f κ cs : List (Sy M K)) = .flag f :: .kd κ :: (cs.map .col ++ [.mark, .dot]) := by
  simp [rec', rw', cont, ol, be, List.map_map, Function.comp_def]
abbrev tp (s : Tp K) (b : Bool) : Zc K := .tp s b
def rgs (b : Bool) : Finset (Zc K) := univ.image fun i => tp (.rg i) b
theorem mem_rgs (b : Bool) (z : Zc K) : z ∈ rgs b ↔ ∃ i, z = tp (.rg i) b := by
  simp [rgs, eq_comm]
theorem card_rgs (b : Bool) : (rgs b : Finset (Zc K)).card = 5 := by
  rw [rgs, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  simpa using h
theorem runs_rep (w : Zc K → List (Sy M K)) (hw : ∃ z, w z ≠ []) :
    Runs (2 * ∑ z, (w z).length + 1 + 1) (fun (l : List Unit) z => l.flatMap fun _ => w z) (fun _ => (1 : A)) := by
  have h := (Runs.const (F := A) w).kstar fun _ => hw
  exact h.congr (Equiv.refl _) (fun l z => rfl) fun l => by simp
def cn (r : List Bool × List Unit) : List Bool := r.1 ++ false :: List.replicate r.2.length true
def cn1 (r : List Bool × List Unit) : List Bool := r.1 ++ true :: List.replicate r.2.length false
def emCt (r : List Bool × List Unit) : Zc K → List (Sy M K) := fun z =>
  on {tp .cp true, tp .fr false} (bw (cn r)) z ++ on {tp .cp false} (bw (cn1 r)) z
theorem flatMap_unit {γ : Type*} (l : List Unit) (a : γ) : (l.flatMap fun _ => [a]) = List.replicate l.length a := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, ih]; rfl
theorem runs_ct : Runs 60 (emCt : List Bool × List Unit → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have hc : ({tp .cp true, tp .fr false, tp .cp false} : Finset (Zc K)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  have hc2 : ({tp .cp true, tp .fr false} : Finset (Zc K)).card = 2 := Finset.card_pair (by simp)
  have h1 := Runs.wordstar (F := A) (Z := Zc K) {tp .cp true, tp .fr false, tp .cp false} ⟨tp .cp true, by simp⟩
    (fun b : Bool => (Sy.bit b : Sy M K))
  have h2 := Runs.const (F := A) fun z : Zc K => on {tp .cp true, tp .fr false} [(Sy.bit false : Sy M K)] z ++
    on {tp .cp false} [Sy.bit true] z
  have h3 := runs_rep (A := A) (fun z : Zc K => on {tp .cp true, tp .fr false} [(Sy.bit true : Sy M K)] z ++
    on {tp .cp false} [Sy.bit false] z) ⟨tp .cp false, by simp [on]⟩
  have h4 := Runs.word (F := A) (Z := Zc K) {tp .cp true, tp .fr false, tp .cp false} [(Sy.semi : Sy M K)]
  refine ((((h1.mul h2).mul h3).mul h4).congr ⟨fun r => (((r.1, ()), r.2), ()), fun y => (y.1.1.1, y.1.2), fun r => rfl,
    fun y => rfl⟩ (fun r z => ?_) fun r => ?_).mono ?_
  · obtain ⟨w, l⟩ := r
    simp only [Equiv.coe_fn_mk, emCt, cn, cn1, bw]
    by_cases hz1 : z = tp .cp true
    · subst hz1
      simp [on, flatMap_unit]
    · by_cases hz2 : z = tp .fr false
      · subst hz2
        simp [on, flatMap_unit]
      · by_cases hz3 : z = tp .cp false
        · subst hz3
          simp [on, flatMap_unit]
        · simp [on, hz1, hz2, hz3]
  · simp
  · simp only [List.length_append, Finset.sum_add_distrib, sum_on, hc, hc2]
    simp
def i0 (l : List Unit) : List Bool := List.replicate (l.length + 1) false
def i1 (l : List Unit) : List Bool := List.replicate l.length false ++ [true]
def emIn (m0 : M) (kN : K) (l : List Unit) : Zc K → List (Sy M K) := fun z =>
  on (rgs false) (bw (i0 l)) z ++ on {tp .cp false} (bw (i1 l)) z ++
    on {lsF} (rec' false kN (List.replicate (l.length + 1) fun _ => false)) z ++ on {tp .md false} [.md m0] z
theorem runs_in (m0 : M) (kN : K) : Runs 80 (emIn m0 kN : List Unit → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h1 := Runs.const (F := A) fun z : Zc K => on {lsF} [(Sy.flag false : Sy M K), .kd kN] z ++ on {tp .md false} [.md m0] z
  have h2 := runs_rep (A := A) (fun z : Zc K => on (insert (tp .cp false) (rgs false)) [(Sy.bit false : Sy M K)] z ++
    on {lsF} [.col fun _ => false] z) ⟨lsF, by simp [on, mem_rgs]⟩
  have h3 := Runs.const (F := A) fun z : Zc K => on (rgs false) [(Sy.bit false : Sy M K), .semi] z ++
    on {tp .cp false} [.bit true, .semi] z ++ on {lsF} [.col fun _ => false, .mark, .dot] z
  refine (((h1.mul h2).mul h3).congr ⟨fun l => (((), l), ()), fun y => y.1.2, fun l => rfl, fun y => rfl⟩
    (fun l z => ?_) fun l => ?_).mono ?_
  · simp only [Equiv.coe_fn_mk, emIn, i0, i1, bw, rec'_eq]
    by_cases hz1 : z ∈ rgs false
    · obtain ⟨i, rfl⟩ := (mem_rgs _ _).1 hz1
      simp [on, mem_rgs, flatMap_unit, List.replicate_succ']
    · by_cases hz2 : z = tp .cp false
      · subst hz2
        simp [on, mem_rgs, flatMap_unit]
      · by_cases hz3 : z = lsF
        · subst hz3
          simp [on, mem_rgs, flatMap_unit, List.replicate_succ']
        · simp [on, hz1, hz2, hz3]
  · simp
  · have hc : (insert (tp .cp false) (rgs false) : Finset (Zc K)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [mem_rgs]), card_rgs]
    simp only [List.length_append, Finset.sum_add_distrib, sum_on, hc, card_rgs]
    simp
section Steps
variable (P : Mach A M K)
def cw (w : List (Fin 9 → Bool)) (i : Fin 9) : List Bool := w.map fun v => v i
def ldc (r : P.Rl) (w : List (Fin 9 → Bool)) : List (Fin 4 → Bool) := w.map fun v => ![v (rv (P.la r)), v 5, v 6, v 7]
def alc (r : P.Rl) (w : List (Fin 9 → Bool)) : List (Fin 4 → Bool) :=
  w.map fun v => ![v 8, v (P.af r 0), v (P.af r 1), v (P.af r 2)]
def rgw (s : Bool) (r : P.Rl) (w : List (Fin 9 → Bool)) (i : Fin 5) : List Bool :=
  if s then cw w (rv i) else cw w (P.dr r i)
def emSt (x : P.Rl × List (Fin 9 → Bool)) : Zc K → List (Sy M K)
  | .tp (.rg i) s => bw (rgw P s x.1 x.2 i)
  | .tp .md s => [.md (if s then P.src x.1 else P.dst x.1)]
  | .tp .cp _ => []
  | .tp .fr s => if s then bw (cw x.2 8) else []
  | .tp .lk s => if s then [] else rec' true (P.lk x.1) (ldc P x.1 x.2)
  | .tp .ls s => if s then [] else rec' false (P.ak x.1) (alc P x.1 x.2)
  | .tp (.bk _) _ => []
  | .tp (.cm _) _ => []
  | .inp _ => (P.rd x.1).toList.map .bit
def st0 (r : P.Rl) : Zc K → List (Sy M K)
  | .tp .md s => [.md (if s then P.src r else P.dst r)]
  | .tp .lk s => if s then [] else [.flag true, .kd (P.lk r)]
  | .tp .ls s => if s then [] else [.flag false, .kd (P.ak r)]
  | .inp _ => (P.rd r).toList.map .bit
  | _ => []
def st1 (r : P.Rl) (v : Fin 9 → Bool) : Zc K → List (Sy M K)
  | .tp (.rg i) s => [.bit (if s then v (rv i) else v (P.dr r i))]
  | .tp .fr s => if s then [.bit (v 8)] else []
  | .tp .lk s => if s then [] else [.col ![v (rv (P.la r)), v 5, v 6, v 7]]
  | .tp .ls s => if s then [] else [.col ![v 8, v (P.af r 0), v (P.af r 1), v (P.af r 2)]]
  | _ => []
def st2 : Zc K → List (Sy M K)
  | .tp (.rg _) _ => [.semi]
  | .tp .fr s => if s then [.semi] else []
  | .tp .lk s => if s then [] else [.mark, .dot]
  | .tp .ls s => if s then [] else [.mark, .dot]
  | _ => []
theorem flatMap_single' {α β : Type*} (l : List α) (f : α → β) : (l.flatMap fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl
theorem flatMap_nil' {α β : Type*} (l : List α) : (l.flatMap fun _ => ([] : List β)) = [] := by simp
theorem emSt_eq (x : P.Rl × List (Fin 9 → Bool)) (z : Zc K) :
    st0 P x.1 z ++ (x.2.flatMap (fun v => st1 P x.1 v z) ++ st2 z) = emSt P x z := by
  obtain ⟨r, w⟩ := x
  match z with
  | .tp (.rg i) s =>
    simp only [st0, st1, st2, emSt, flatMap_single', rgw, bw, List.nil_append, cw]
    cases s <;> simp [List.map_map, Function.comp_def]
  | .tp .md s => simp [st0, st1, st2, emSt]
  | .tp .cp s => simp [st0, st1, st2, emSt]
  | .tp .fr s =>
    cases s
    · simp [st0, st1, st2, emSt]
    · simp [st0, st1, st2, emSt, flatMap_single', bw, cw, List.map_map, Function.comp_def]
  | .tp .lk s =>
    cases s
    · simp [st0, st1, st2, emSt, flatMap_single', rec'_eq, ldc, List.map_map, Function.comp_def]
    · simp [st0, st1, st2, emSt]
  | .tp .ls s =>
    cases s
    · simp [st0, st1, st2, emSt, flatMap_single', rec'_eq, alc, List.map_map, Function.comp_def]
    · simp [st0, st1, st2, emSt]
  | .tp (.bk b) s => simp [st0, st1, st2, emSt]
  | .tp (.cm k) s => simp [st0, st1, st2, emSt]
  | .inp j => simp [st0, st1, st2, emSt]
theorem st1_ne (r : P.Rl) (v : Fin 9 → Bool) : ∃ z, st1 P r v z ≠ [] := ⟨tp .fr true, by simp [st1]⟩
def dimSt : ℕ := ∑ r : P.Rl, (2 * ∑ z, (st0 P r z).length + 1 +
  ((∑ v : Fin 9 → Bool, (2 * ∑ z, (st1 P r v z).length + 1)) + 1 + (2 * ∑ z, ((st2 z : List (Sy M K))).length + 1)))
theorem runs_st : Runs (dimSt P) (emSt P : P.Rl × List (Fin 9 → Bool) → Zc K → List (Sy M K)) (fun x => P.wt x.1) := by
  have h := Runs.sum (F := A) fun r : P.Rl =>
    (Runs.pick (F := A) (fun _ : Unit => st0 P r) fun _ => P.wt r).mul
    (((Runs.pick (F := A) (fun v : Fin 9 → Bool => st1 P r v) fun _ => 1).kstar fun v => st1_ne P r v).mul
    (Runs.const (F := A) (st2 : Zc K → List (Sy M K))))
  refine (h.congr ⟨fun x => ⟨x.1, ((), x.2, ())⟩, fun y => (y.1, y.2.2.1), fun x => rfl, fun y => rfl⟩ (fun x z => ?_)
    fun x => ?_).mono ?_
  · simp only [Equiv.coe_fn_mk]
    exact emSt_eq P x z
  · simp
  · unfold dimSt
    refine Finset.sum_le_sum fun r _ => ?_
    simp
end Steps
def emEd (mh : M) (x : List (Fin 5 → Bool) × List Bool) : Zc K → List (Sy M K)
  | .tp (.rg i) s => if s then bw (x.1.map fun v => v i) else []
  | .tp .md s => if s then [.md mh] else []
  | .tp .cp s => if s then bw (true :: x.2) else []
  | _ => []
def ed1 (v : Fin 5 → Bool) : Zc K → List (Sy M K)
  | .tp (.rg i) s => if s then [.bit (v i)] else []
  | _ => []
theorem runs_ed (mh : M) : Runs ((∑ v : Fin 5 → Bool, (2 * ∑ z, (ed1 v z : List (Sy M K)).length + 1)) + 1 + 30)
    (emEd mh : List (Fin 5 → Bool) × List Bool → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have h1 := (Runs.pick (F := A) (fun v : Fin 5 → Bool => (ed1 v : Zc K → List (Sy M K))) fun _ => 1).kstar
    fun v => ⟨tp (.rg 0) true, by simp [ed1]⟩
  have h2 := Runs.const (F := A) fun z : Zc K => on (rgs true) [(Sy.semi : Sy M K)] z ++
    on {tp .md true} [.md mh] z ++ on {tp .cp true} [.bit true] z
  have h3 := Runs.wordstar (F := A) (Z := Zc K) {tp .cp true} ⟨tp .cp true, by simp⟩ (fun b : Bool => (Sy.bit b : Sy M K))
  have h4 := Runs.word (F := A) (Z := Zc K) {tp .cp true} [(Sy.semi : Sy M K)]
  refine ((((h1.mul h2).mul h3).mul h4).congr ⟨fun x => (((x.1, ()), x.2), ()), fun y => (y.1.1.1, y.1.2), fun r => rfl,
    fun y => rfl⟩ (fun x z => ?_) fun x => ?_).mono ?_
  · obtain ⟨w, u⟩ := x
    simp only [Equiv.coe_fn_mk]
    match z with
    | .tp (.rg i) s =>
      cases s
      · simp [ed1, emEd, on, mem_rgs]
      · simp [ed1, emEd, on, mem_rgs, flatMap_single', bw, List.map_map, Function.comp_def]
    | .tp .md s => cases s <;> simp [ed1, emEd, on, mem_rgs]
    | .tp .cp s => cases s <;> simp [ed1, emEd, on, mem_rgs, bw]
    | .tp .fr s => simp [ed1, emEd, on, mem_rgs]
    | .tp .lk s => simp [ed1, emEd, on, mem_rgs]
    | .tp .ls s => simp [ed1, emEd, on, mem_rgs]
    | .tp (.bk b) s => simp [ed1, emEd, on, mem_rgs]
    | .tp (.cm k) s => simp [ed1, emEd, on, mem_rgs]
    | .inp j => simp [ed1, emEd, on, mem_rgs]
  · simp
  · simp only [List.length_append, Finset.sum_add_distrib, sum_on, card_rgs]
    simp
def emAp (w : List (Sy M K)) : Zc K → List (Sy M K) := fun z => on {tp .lk true, lsF} w z ++ on {lsF} [.bar] z
theorem runs_ap : Runs (Fintype.card (Sy M K) * 5 + 1 + 3)
    (emAp : List (Sy M K) → Zc K → List (Sy M K)) (fun _ => (1 : A)) := by
  have hc : ({tp .lk true, lsF} : Finset (Zc K)).card = 2 := Finset.card_pair (by simp)
  have h := (Runs.wordstar (F := A) (Z := Zc K) {tp .lk true, lsF} ⟨lsF, by simp⟩ (fun γ : Sy M K => γ)).mul
    (Runs.word (F := A) (Z := Zc K) {lsF} [(Sy.bar : Sy M K)])
  refine (h.congr ⟨fun w => (w, ()), Prod.fst, fun w => rfl, fun y => rfl⟩ (fun w z => ?_) fun w => ?_).mono ?_
  · simp [emAp]
  · simp
  · rw [hc]
    simp
abbrev XP (P : Mach A M K) := List Unit × List (List Bool × List Unit) × List (P.Rl × List (Fin 9 → Bool)) ×
  (List (Fin 5 → Bool) × List Bool) × List (Sy M K) × XU M K
variable (P : Mach A M K)
noncomputable def emX (x : XP P) : Zc K → List (Sy M K) := fun z =>
  emIn P.m0 P.kN x.1 z ++ ((x.2.1.flatMap fun r => emCt r z) ++ ((x.2.2.1.flatMap fun s => emSt P s z) ++
    (emEd P.mh x.2.2.2.1 z ++ (emAp x.2.2.2.2.1 z ++ emU x.2.2.2.2.2 z))))
noncomputable def dimX : ℕ := 80 + ((60 + 1) + ((dimSt P + 1) +
  (((∑ v : Fin 5 → Bool, (2 * ∑ z, (ed1 v z : List (Sy M K)).length + 1)) + 1 + 30) +
    ((Fintype.card (Sy M K) * 5 + 1 + 3) + dimU (Fintype.card (Sy M K)) (Fintype.card (Bl K))))))
theorem emSt_ne (x : P.Rl × List (Fin 9 → Bool)) : ∃ z, emSt P x z ≠ [] := ⟨tp .md true, by simp [emSt]⟩
theorem runs_X : Runs (dimX P) (emX P : XP P → Zc K → List (Sy M K)) (fun x => (x.2.2.1.map fun s => P.wt s.1).prod) := by
  have h := (runs_in (A := A) (M := M) (K := K) P.m0 P.kN).mul
    (((runs_ct (A := A) (M := M) (K := K)).kstar fun r => ⟨tp .cp true, by simp [emCt, on, bw]⟩).mul
    (((runs_st P).kstar fun s => emSt_ne P s).mul ((runs_ed (A := A) (M := M) (K := K) P.mh).mul
    ((runs_ap (A := A) (M := M) (K := K)).mul (runs_U (A := A) (M := M) (K := K))))))
  refine h.congr (Equiv.refl _) (fun x z => rfl) fun x => ?_
  simp
end Nc.Uni
end
section
namespace Nc.Uni
def bv : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 2 ^ w.length else 0) + bv w
theorem bv_lt (w : List Bool) : bv w < 2 ^ w.length := by
  induction w with
  | nil => simp [bv]
  | cons b w ih =>
    simp only [bv, List.length_cons, pow_succ]
    split_ifs <;> omega
theorem bv_inj {w w' : List Bool} (h : w.length = w'.length) (e : bv w = bv w') : w = w' := by
  induction w generalizing w' with
  | nil => exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons b w ih =>
    rcases w' with _ | ⟨b', w'⟩
    · simp at h
    · have hl : w.length = w'.length := by simpa using h
      have h1 := bv_lt w
      have h2 := bv_lt w'
      simp only [bv, hl] at e
      rw [hl] at h1
      have hb : b = b' := by
        cases b <;> cases b' <;> simp at e ⊢ <;> omega
      subst hb
      have : bv w = bv w' := by omega
      rw [ih hl this]
def bin : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, n => decide (2 ^ L ≤ n) :: bin L (if 2 ^ L ≤ n then n - 2 ^ L else n)
theorem length_bin (L n : ℕ) : (bin L n).length = L := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih => rw [bin, List.length_cons, ih]
theorem bv_bin {L n : ℕ} (h : n < 2 ^ L) : bv (bin L n) = n := by
  induction L generalizing n with
  | zero =>
    simp at h
    simp [bin, bv, h]
  | succ L ih =>
    rw [bin, bv, length_bin]
    rw [pow_succ] at h
    by_cases hn : 2 ^ L ≤ n
    · simp only [hn, decide_true, if_true]
      rw [ih (by omega)]
      omega
    · simp only [hn, decide_false, Bool.false_eq_true, if_false]
      rw [ih (by omega)]
      omega
theorem bin_bv (w : List Bool) : bin w.length (bv w) = w :=
  bv_inj (length_bin _ _) (bv_bin (bv_lt w))
theorem bv_append (u v : List Bool) : bv (u ++ v) = bv u * 2 ^ v.length + bv v := by
  induction u with
  | nil => simp [bv]
  | cons b u ih =>
    rw [List.cons_append, bv, bv, ih, List.length_append, pow_add]
    split_ifs <;> ring
theorem bv_false (k : ℕ) : bv (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bv, ih]
theorem bv_true (k : ℕ) : bv (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bv, List.length_replicate, if_pos rfl, pow_succ]
    omega
theorem bv_succ (u : List Bool) (k : ℕ) :
    bv (u ++ true :: List.replicate k false) = bv (u ++ false :: List.replicate k true) + 1 := by
  have h := bv_true k
  rw [bv_append, bv_append, bv, bv, bv_false]
  simp only [if_true, Bool.false_eq_true, if_false, List.length_cons, List.length_replicate]
  omega
theorem exists_cut {w : List Bool} (h : bv w + 1 < 2 ^ w.length) :
    ∃ u k, w = u ++ false :: List.replicate k true := by
  induction w using List.reverseRecOn with
  | nil => simp [bv] at h
  | append_singleton w b ih =>
    cases b
    · exact ⟨w, 0, rfl⟩
    · rw [bv_append, List.length_append, pow_add] at h
      simp only [bv, List.length_nil, List.length_singleton, pow_zero, pow_one, if_true] at h
      obtain ⟨u, k, rfl⟩ := ih (by omega)
      refine ⟨u, k + 1, ?_⟩
      rw [List.replicate_succ', List.append_assoc]
      rfl
theorem cut_unique {u u' : List Bool} {k k' : ℕ}
    (h : u ++ false :: List.replicate k true = u' ++ false :: List.replicate k' true) : u = u' ∧ k = k' := by
  have h1 := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc,
    List.singleton_append] at h1
  have key : ∀ (k k' : ℕ) (a b : List Bool), List.replicate k true ++ false :: a = List.replicate k' true ++ false :: b →
      k = k' ∧ a = b := by
    intro k
    induction k with
    | zero =>
      intro k' a b e
      cases k' with
      | zero => simpa using e
      | succ k' => simp [List.replicate_succ] at e
    | succ k ih =>
      intro k' a b e
      cases k' with
      | zero => simp [List.replicate_succ] at e
      | succ k' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at e
        obtain ⟨h2, h3⟩ := ih k' a b e
        exact ⟨by rw [h2], h3⟩
  obtain ⟨h2, h3⟩ := key k k' _ _ h1
  exact ⟨List.reverse_injective h3, h2⟩
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] (P : Mach A M K)
def bws (ws : List (List Bool)) : List (Sy M K) := ws.flatMap bw
theorem bws_cons (w : List Bool) (ws : List (List Bool)) : (bws (w :: ws) : List (Sy M K)) = bw w ++ bws ws := rfl
theorem bw_inj {w w' : List Bool} {u v : List (Sy M K)} (h : bw w ++ u = bw w' ++ v) : w = w' ∧ u = v := by
  simp only [bw, List.append_assoc, List.singleton_append] at h
  have hs : ∀ w : List Bool, (Sy.semi : Sy M K) ∉ w.map .bit := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨b, -, hb⟩ := hw
    exact absurd hb (by simp)
  obtain ⟨h1, h2⟩ := cut_inj (hs w) (hs w') h
  exact ⟨List.map_injective_iff.2 (fun a b e => by simpa using e) h1, h2⟩
theorem bws_inj : Function.Injective (bws : List (List Bool) → List (Sy M K)) := by
  refine flatMap_inj (fun w => by simp [bw]) ?_
  intro w w' u v h
  exact (bw_inj h).1
def oc (c : List (Bl K)) : List (Option (Bl K)) := c.map some ++ [none]
theorem encW_append (l l' : List (Bool × List (Option (Bl K)))) : (encW (l ++ l') : List (Sy M K)) = encW l ++ encW l' := by
  simp [encW]
theorem encW_cons (r : Bool × List (Option (Bl K))) (l : List (Bool × List (Option (Bl K)))) :
    (encW (r :: l) : List (Sy M K)) = rw' r.1 r.2 ++ encW l := rfl
variable {P}
def dfs (x : XP P) : List (List (Bl K)) :=
  cont P.kN (List.replicate (x.1.length + 1) fun _ => false) :: x.2.2.1.map fun s => cont (P.ak s.1) (alc P s.1 s.2)
def lks (x : XP P) : List (List (Bl K)) := x.2.2.1.map fun s => cont (P.lk s.1) (ldc P s.1 s.2)
theorem emX_rg_true (x : XP P) (i : Fin 5) :
    emX P x (tp (.rg i) true) = bws (x.2.2.1.map (fun s => cw s.2 (rv i)) ++ [x.2.2.2.1.1.map fun v => v i]) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp (.rg i) true) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp (.rg i) true) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp (.rg i) true) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, rgw, emEd, emAp, on, bws, List.flatMap_map]
theorem emX_rg_false (x : XP P) (i : Fin 5) :
    emX P x (tp (.rg i) false) = bws (i0 x.1 :: x.2.2.1.map fun s => cw s.2 (P.dr s.1 i)) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp (.rg i) false) : List (Sy M K)) = bw (i0 l) := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp (.rg i) false) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp (.rg i) false) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, rgw, emEd, emAp, on, bws, List.flatMap_map]
theorem emX_md_true (x : XP P) : emX P x (tp .md true) = (x.2.2.1.map (fun s => P.src s.1) ++ [P.mh]).map .md := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .md true) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .md true) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .md true) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, flatMap_single', List.map_map, Function.comp_def]
theorem emX_md_false (x : XP P) : emX P x (tp .md false) = (P.m0 :: x.2.2.1.map fun s => P.dst s.1).map .md := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .md false) : List (Sy M K)) = [.md P.m0] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .md false) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .md false) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, flatMap_single', List.map_map, Function.comp_def]
theorem emX_cp_true (x : XP P) : emX P x (tp .cp true) = bws (x.2.1.map cn ++ [true :: x.2.2.2.1.2]) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .cp true) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .cp true) : List (Sy M K)) = bw (cn r) := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .cp true) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, bws, List.flatMap_map]
theorem emX_cp_false (x : XP P) : emX P x (tp .cp false) = bws (i1 x.1 :: x.2.1.map cn1) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .cp false) : List (Sy M K)) = bw (i1 l) := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .cp false) : List (Sy M K)) = bw (cn1 r) := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .cp false) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, bws, List.flatMap_map]
theorem emX_fr_true (x : XP P) : emX P x (tp .fr true) = bws (x.2.2.1.map fun s => cw s.2 8) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .fr true) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .fr true) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .fr true) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, bws, List.flatMap_map]
theorem emX_fr_false (x : XP P) : emX P x (tp .fr false) = bws (x.2.1.map cn) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .fr false) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .fr false) : List (Sy M K)) = bw (cn r) := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .fr false) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, bws, List.flatMap_map]
theorem emX_lk_true (x : XP P) : emX P x (tp .lk true) = x.2.2.2.2.1 := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .lk true) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .lk true) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .lk true) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, flatMap_nil']
theorem emX_lk_false (x : XP P) : emX P x (tp .lk false) = encW ((lks x).map fun c => (true, oc c)) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp .lk false) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp .lk false) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (tp .lk false) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, encW, lks, List.flatMap_map, oc, rec']
theorem emX_ls_true (x : XP P) : emX P x lsT = emU x.2.2.2.2.2 lsT := by
  have h1 : ∀ l, (emIn P.m0 P.kN l lsT : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r lsT : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  unfold emX
  rw [h1]
  simp [h2, emSt, emEd, emAp, on, flatMap_nil']
theorem emX_ls_false (x : XP P) :
    emX P x lsF = encW ((dfs x).map fun c => (false, oc c)) ++ (x.2.2.2.2.1 ++ .bar :: emU x.2.2.2.2.2 lsF) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l lsF : List (Sy M K)) =
      rec' false P.kN (List.replicate (l.length + 1) fun _ => false) := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r lsF : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  unfold emX
  rw [h1]
  simp [h2, emSt, emEd, emAp, on, encW, dfs, List.flatMap_map, oc, rec']
theorem emX_bk (x : XP P) (b : Bl K) (s : Bool) : emX P x (tp (.bk b) s) = emU x.2.2.2.2.2 (tp (.bk b) s) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp (.bk b) s) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp (.bk b) s) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  unfold emX
  rw [h1]
  simp [h2, emSt, emEd, emAp, on, flatMap_nil']
theorem emX_cm (x : XP P) (k s : Bool) : emX P x (tp (.cm k) s) = emU x.2.2.2.2.2 (tp (.cm k) s) := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (tp (.cm k) s) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (tp (.cm k) s) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  unfold emX
  rw [h1]
  simp [h2, emSt, emEd, emAp, on, flatMap_nil']
theorem emX_inp (x : XP P) : emX P x (.inp ()) = (x.2.2.1.flatMap fun s => (P.rd s.1).toList).map .bit := by
  have h1 : ∀ l, (emIn P.m0 P.kN l (.inp ()) : List (Sy M K)) = [] := by
    intro l; simp [emIn, on, mem_rgs]
  have h2 : ∀ r, (emCt r (.inp ()) : List (Sy M K)) = [] := by
    intro r; simp [emCt, on]
  have h3 : emU x.2.2.2.2.2 (.inp ()) = [] := emU_other _ (by simp) (by simp) (by simp) (by simp)
  unfold emX
  rw [h1, h3]
  simp [h2, emSt, emEd, emAp, on, List.map_flatMap]
structure MX (x : XP P) (bits : List Bool) : Prop where
  rg : ∀ i, i0 x.1 :: x.2.2.1.map (fun s => cw s.2 (P.dr s.1 i)) =
    x.2.2.1.map (fun s => cw s.2 (rv i)) ++ [x.2.2.2.1.1.map fun v => v i]
  md : P.m0 :: x.2.2.1.map (fun s => P.dst s.1) = x.2.2.1.map (fun s => P.src s.1) ++ [P.mh]
  cp : i1 x.1 :: x.2.1.map cn1 = x.2.1.map cn ++ [true :: x.2.2.2.1.2]
  fr : x.2.1.map cn = x.2.2.1.map fun s => cw s.2 8
  lk : x.2.2.2.2.1 = encW ((lks x).map fun c => (true, oc c))
  ls : IMU x.2.2.2.2.2 (encW ((dfs x).map (fun c => (false, oc c)) ++ (lks x).map fun c => (true, oc c)))
  inp : (x.2.2.1.flatMap fun s => (P.rd s.1).toList) = bits
theorem mt_X (x : XP P) (bits : List Bool) :
    Mt (emX P) (fun _ => bits.map .bit) x ↔ MX x bits := by
  have hmd : Function.Injective (Sy.md : M → Sy M K) := fun a b e => by simpa using e
  have hbit : Function.Injective (Sy.bit : Bool → Sy M K) := fun a b e => by simpa using e
  constructor
  · rintro ⟨h1, h2⟩
    have hlk : x.2.2.2.2.1 = encW ((lks x).map fun c => (true, oc c)) := by
      have := h1 .lk
      rw [emX_lk_false, emX_lk_true] at this
      exact this.symm
    refine ⟨fun i => ?_, ?_, ?_, ?_, hlk, ⟨?_, fun b => ?_, fun k => ?_⟩, ?_⟩
    · have := h1 (.rg i)
      rw [emX_rg_false, emX_rg_true] at this
      exact bws_inj this
    · have := h1 .md
      rw [emX_md_false, emX_md_true] at this
      exact List.map_injective_iff.2 hmd this
    · have := h1 .cp
      rw [emX_cp_false, emX_cp_true] at this
      exact bws_inj this
    · have := h1 .fr
      rw [emX_fr_false, emX_fr_true] at this
      exact bws_inj this
    · have := h1 .ls
      rw [emX_ls_false, emX_ls_true, hlk, ← List.append_assoc, ← encW_append] at this
      exact this
    · have := h1 (.bk b)
      rw [emX_bk, emX_bk] at this
      exact this
    · have := h1 (.cm k)
      rw [emX_cm, emX_cm] at this
      exact this
    · have := h2 ()
      rw [emX_inp] at this
      exact List.map_injective_iff.2 hbit this
  · rintro ⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8⟩, h9⟩
    refine ⟨?_, ?_⟩
    · intro s
      cases s with
      | rg i => rw [emX_rg_false, emX_rg_true, h1]
      | md => rw [emX_md_false, emX_md_true, h2]
      | cp => rw [emX_cp_false, emX_cp_true, h3]
      | fr => rw [emX_fr_false, emX_fr_true, h4]
      | lk => rw [emX_lk_false, emX_lk_true, h5]
      | ls => rw [emX_ls_false, emX_ls_true, h5, ← List.append_assoc, ← encW_append, h6]
      | bk b => rw [emX_bk, emX_bk, h7]
      | cm k => rw [emX_cm, emX_cm, h8]
    · rintro ⟨⟩
      rw [emX_inp, h9]
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
section Columns
theorem cols_ext {q : ℕ} {c c' : List (Fin (q + 1) → Bool)} (h : ∀ j, c.map (fun v => v j) = c'.map fun v => v j) : c = c' := by
  have hl : c.length = c'.length := by simpa using congrArg List.length (h 0)
  refine List.ext_getElem hl fun i h1 h2 => ?_
  funext j
  have := h j
  have h3 : (c.map fun v => v j)[i]'(by simpa using h1) = (c'.map fun v => v j)[i]'(by simpa using h2) := by
    simp only [this]
  simpa using h3
def unb (L : ℕ) {q : ℕ} (a : Fin q → ℕ) : List (Fin q → Bool) :=
  List.ofFn fun t : Fin L => fun j => (bin L (a j)).get (t.cast (length_bin L (a j)).symm)
theorem length_unb (L : ℕ) {q : ℕ} (a : Fin q → ℕ) : (unb L a).length = L := by simp [unb]
theorem unb_proj (L : ℕ) {q : ℕ} (a : Fin q → ℕ) (j : Fin q) : (unb L a).map (fun v => v j) = bin L (a j) := by
  refine List.ext_getElem (by simp [length_unb, length_bin]) fun i h1 h2 => ?_
  simp [unb]
theorem unb_bv {q : ℕ} (w : List (Fin (q + 1) → Bool)) : unb w.length (fun j => bv (w.map fun v => v j)) = w := by
  refine cols_ext fun j => ?_
  rw [unb_proj]
  have := bin_bv (w.map fun v => v j)
  rwa [List.length_map] at this
theorem bin_zero (L : ℕ) : bin L 0 = List.replicate L false := by
  have := bin_bv (List.replicate L false)
  rwa [List.length_replicate, bv_false] at this
end Columns
section Chains
theorem chain_len {ι : Type*} (l : List ι) (f g : ι → List Bool) (a b : List Bool) (h : a :: l.map f = l.map g ++ [b])
    (hfg : ∀ r ∈ l, (f r).length = (g r).length) : (∀ r ∈ l, (g r).length = a.length) ∧ b.length = a.length := by
  induction l generalizing a with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at h
    exact ⟨by simp, by rw [h]⟩
  | cons r l ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := ih (f r) h.2 fun r hr => hfg r (by simp [hr])
    have h3 : (f r).length = a.length := by rw [hfg r (by simp), h.1]
    refine ⟨fun r' hr' => ?_, by rw [h2, h3]⟩
    rw [List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · rw [h.1]
    · rw [h1 r' hr', h3]
theorem chain_val {ι : Type*} (l : List ι) (f g : ι → List Bool) (a b : List Bool) (h : a :: l.map f = l.map g ++ [b])
    (hfg : ∀ r ∈ l, bv (f r) = bv (g r) + 1) :
    l.map (fun r => bv (g r)) = (List.range l.length).map (fun j => bv a + j) ∧ bv b = bv a + l.length := by
  induction l generalizing a with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at h
    exact ⟨rfl, by rw [h]; rfl⟩
  | cons r l ih =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := ih (f r) h.2 fun r hr => hfg r (by simp [hr])
    have h3 : bv (f r) = bv a + 1 := by rw [hfg r (by simp), h.1]
    rw [List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h1, h2, h3, h.1]
    refine ⟨?_, by omega⟩
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp]
    omega
end Chains
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {P : Mach A M K}
def nst (s : P.Rl × List (Fin 9 → Bool)) : P.Step := (s.1, fun i => bv (cw s.2 i))
variable (P) in
def σi (bits : List Bool) : Mach.State (M := M) (K := K) := ⟨P.m0, fun _ => 0, [(P.kN, ![0, 0, 0, 0])], 0, bits⟩
def cN (L : ℕ) (ρ : Rec K) : List (Bl K) := cont ρ.1 (unb L ρ.2)
theorem length_cN (L : ℕ) (ρ : Rec K) : (cN L ρ).length = L + 1 := by simp [cN, cont, length_unb]
def kyN (L : ℕ) (ρ : Rec K) : Fin (L + 1) → Bl K := fun i => (cN L ρ).get (i.cast (length_cN L ρ).symm)
theorem ofFn_kyN (L : ℕ) (ρ : Rec K) : List.ofFn (kyN L ρ) = cN L ρ := by
  refine List.ext_getElem (by rw [List.length_ofFn, length_cN]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn]
  rfl
theorem kyN_inj {L : ℕ} {ρ ρ' : Rec K} (h : ∀ j, ρ.2 j < 2 ^ L) (h' : ∀ j, ρ'.2 j < 2 ^ L) (e : kyN L ρ = kyN L ρ') :
    ρ = ρ' := by
  have h1 : cN L ρ = cN L ρ' := by rw [← ofFn_kyN, ← ofFn_kyN, e]
  simp only [cN, cont, List.cons.injEq, Sum.inl.injEq] at h1
  have h2 := List.map_injective_iff.2 Sum.inr_injective h1.2
  refine Prod.ext h1.1 ?_
  funext j
  have h3 := congrArg (List.map fun v : Fin 4 → Bool => v j) h2
  rw [unb_proj, unb_proj] at h3
  rw [← bv_bin (h j), ← bv_bin (h' j), h3]
theorem length_cn (r : List Bool × List Unit) : (cn1 r).length = (cn r).length := by simp [cn, cn1]
theorem bv_cn (r : List Bool × List Unit) : bv (cn1 r) = bv (cn r) + 1 := bv_succ _ _
theorem bv_i1 (l : List Unit) : bv (i1 l) = 1 := by
  rw [i1, bv_append, bv_false]
  simp [bv]
theorem length_i1 (l : List Unit) : (i1 l).length = l.length + 1 := by simp [i1]
theorem length_i0 (l : List Unit) : (i0 l).length = l.length + 1 := by simp [i0]
theorem bv_i0 (l : List Unit) : bv (i0 l) = 0 := bv_false _
theorem alc_eq {L : ℕ} {s : P.Rl × List (Fin 9 → Bool)} (hl : s.2.length = L) :
    alc P s.1 s.2 = unb L (Mach.al (nst s)).2 := by
  have key : ∀ i, cw s.2 i = bin L (bv (cw s.2 i)) := by
    intro i
    have := bin_bv (cw s.2 i)
    rw [cw, List.length_map, hl] at this
    exact this.symm
  refine cols_ext fun j => ?_
  rw [unb_proj, alc, List.map_map]
  fin_cases j
  · exact key 8
  · exact key _
  · exact key _
  · exact key _
theorem ldc_eq {L : ℕ} {s : P.Rl × List (Fin 9 → Bool)} (hl : s.2.length = L) :
    ldc P s.1 s.2 = unb L (Mach.ld (nst s)).2 := by
  have key : ∀ i, cw s.2 i = bin L (bv (cw s.2 i)) := by
    intro i
    have := bin_bv (cw s.2 i)
    rw [cw, List.length_map, hl] at this
    exact this.symm
  refine cols_ext fun j => ?_
  rw [unb_proj, ldc, List.map_map]
  fin_cases j
  · exact key _
  · exact key 5
  · exact key 6
  · exact key 7
section Facts
variable {x : XP P} {bits : List Bool} (hx : MX x bits)
include hx
theorem MX.len_cn : (∀ r ∈ x.2.1, (cn r).length = x.1.length + 1) ∧ x.2.2.2.1.2.length + 1 = x.1.length + 1 := by
  have := chain_len x.2.1 cn1 cn _ _ hx.cp fun r _ => length_cn r
  rw [length_i1] at this
  exact ⟨this.1, by simpa using this.2⟩
theorem MX.len : ∀ s ∈ x.2.2.1, s.2.length = x.1.length + 1 := by
  intro s hs
  have h1 : cw s.2 8 ∈ x.2.1.map cn := by
    rw [hx.fr]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  obtain ⟨r, hr, e⟩ := List.mem_map.1 h1
  have h2 := hx.len_cn.1 r hr
  rw [e] at h2
  simpa [cw] using h2
theorem MX.length_eq : x.2.1.length = x.2.2.1.length := by
  have := congrArg List.length hx.fr
  simpa using this
theorem MX.vals : x.2.2.1.map (fun s => bv (cw s.2 8)) = (List.range x.2.2.1.length).map (fun j => 1 + j) ∧
    bv (true :: x.2.2.2.1.2) = 1 + x.2.2.1.length := by
  have h1 := chain_val x.2.1 cn1 cn _ _ hx.cp fun r _ => bv_cn r
  rw [bv_i1, hx.length_eq] at h1
  refine ⟨?_, h1.2⟩
  rw [← h1.1]
  have h2 := congrArg (List.map bv) hx.fr
  rw [List.map_map, List.map_map] at h2
  exact h2.symm
theorem MX.size_eq : Nat.size (x.2.2.1.length + 1) = x.1.length + 1 := by
  have h1 := hx.vals.2
  have h2 := hx.len_cn.2
  have h3 := bv_lt x.2.2.2.1.2
  simp only [bv, if_true] at h1
  have e : x.2.2.2.1.2.length = x.1.length := by omega
  rw [e] at h1 h3
  refine le_antisymm ?_ ?_
  · rw [Nat.size_le, pow_succ]
    omega
  · rw [Nat.succ_le_iff, Nat.lt_size]
    omega
end Facts
def dfN (tr : List P.Step) : List (Rec K) := (P.kN, ![0, 0, 0, 0]) :: tr.map Mach.al
def lsN (L : ℕ) (tr : List P.Step) : List (Sort.Rc (L + 1) (Bl K)) :=
  ((dfN tr).map (kyN L)).map (fun k => (false, k)) ++ ((tr.map Mach.ld).map (kyN L)).map fun k => (true, k)
theorem recs_lsN (L : ℕ) (tr : List P.Step) : recs 0 (lsN L tr) =
    ((dfN tr).map (cN L)).map (fun c => (false, oc c)) ++ ((tr.map Mach.ld).map (cN L)).map fun c => (true, oc c) := by
  simp only [recs, lsN, List.map_append, List.map_map, Function.comp_def, rot_zero, ofFn_kyN, oc]
theorem lsN_ne (L : ℕ) (tr : List P.Step) : lsN L tr ≠ [] := by simp [lsN, dfN]
theorem unb_zero (L : ℕ) : unb L ![0, 0, 0, 0] = List.replicate L fun _ : Fin 4 => false := by
  refine cols_ext fun j => ?_
  rw [unb_proj, List.map_replicate]
  have : (![0, 0, 0, 0] : Fin 4 → ℕ) j = 0 := by fin_cases j <;> rfl
  rw [this, bin_zero]
theorem block_of {x : XP P} (hx : ∀ s ∈ x.2.2.1, s.2.length = x.1.length + 1) :
    (dfs x).map (fun c => (false, oc c)) ++ (lks x).map (fun c => (true, oc c)) =
      recs 0 (lsN (x.1.length + 1) (x.2.2.1.map nst)) := by
  rw [recs_lsN]
  congr 1
  · congr 1
    rw [dfs, dfN, List.map_cons, List.map_map, List.map_map]
    congr 1
    · rw [cN, unb_zero]
    · refine List.map_congr_left fun s hs => ?_
      simp only [Function.comp, cN]
      rw [← alc_eq (hx s hs)]
      rfl
  · congr 1
    rw [lks, List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp only [Function.comp, cN]
    rw [← ldc_eq (hx s hs)]
    rfl
theorem MX.block {x : XP P} {bits : List Bool} (hx : MX x bits) :
    (dfs x).map (fun c => (false, oc c)) ++ (lks x).map (fun c => (true, oc c)) =
      recs 0 (lsN (x.1.length + 1) (x.2.2.1.map nst)) := block_of hx.len
theorem nst_lt {x : XP P} {bits : List Bool} (hx : MX x bits) {s : P.Rl × List (Fin 9 → Bool)} (hs : s ∈ x.2.2.1) (i : Fin 9) :
    (nst s).2 i < 2 ^ (x.1.length + 1) := by
  have := bv_lt (cw s.2 i)
  rw [cw, List.length_map, hx.len s hs] at this
  exact this
theorem four_lt {a b c d n : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) (j : Fin 4) : (![a, b, c, d] : Fin 4 → ℕ) j < n := by
  fin_cases j <;> assumption
theorem MX.gv {x : XP P} {bits : List Bool} (hx : MX x bits) : Mach.GV (σi P bits) (x.2.2.1.map nst) := by
  refine ⟨?_, fun i => ⟨bv (x.2.2.2.1.1.map fun v => v i), ?_⟩, ?_, ?_, ?_⟩
  · rw [List.map_map, List.map_map]
    exact hx.md
  · have := congrArg (List.map bv) (hx.rg i)
    rw [List.map_cons, List.map_append, List.map_map, List.map_map, bv_i0] at this
    rw [List.map_map, List.map_map]
    exact this
  · rw [List.map_map, List.length_map]
    refine hx.vals.1.trans ?_
    exact List.map_congr_left fun j _ => by simp [σi]
  · rw [List.flatMap_map]
    exact hx.inp
  · have h1 := hx.ls
    rw [hx.block] at h1
    have h2 := (imu_table (M := M) ((dfN (x.2.2.1.map nst)).map (kyN (x.1.length + 1)))
      (((x.2.2.1.map nst).map Mach.ld).map (kyN (x.1.length + 1))) (by simp [dfN])).1 ⟨_, h1⟩
    intro st hst
    have h3 := h2 (kyN (x.1.length + 1) (Mach.ld st)) (List.mem_map.2 ⟨_, List.mem_map.2 ⟨st, hst, rfl⟩, rfl⟩)
    obtain ⟨ρ, hρ, e⟩ := List.mem_map.1 h3
    have hst' := hst
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hst'
    have hb1 : ∀ j, (Mach.ld (nst s)).2 j < 2 ^ (x.1.length + 1) :=
      four_lt (nst_lt hx hs _) (nst_lt hx hs _) (nst_lt hx hs _) (nst_lt hx hs _)
    have hb2 : ∀ j, ρ.2 j < 2 ^ (x.1.length + 1) := by
      rw [dfN, List.mem_cons, List.mem_map] at hρ
      rcases hρ with rfl | ⟨st', hst', rfl⟩
      · exact four_lt (by positivity) (by positivity) (by positivity) (by positivity)
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hst'
        exact four_lt (nst_lt hx hs' _) (nst_lt hx hs' _) (nst_lt hx hs' _) (nst_lt hx hs' _)
    rw [← kyN_inj hb2 hb1 e]
    exact hρ
theorem unit_list {l l' : List Unit} (h : l.length = l'.length) : l = l' :=
  List.ext_getElem h fun _ _ _ => rfl
theorem MX.unique {x x' : XP P} {bits : List Bool} (hx : MX x bits) (hx' : MX x' bits)
    (e : x.2.2.1.map nst = x'.2.2.1.map nst) : x = x' := by
  have hT : x.2.2.1.length = x'.2.2.1.length := by simpa using congrArg List.length e
  have hL : x.1.length = x'.1.length := by
    have h1 := hx.size_eq
    have h2 := hx'.size_eq
    rw [hT] at h1
    omega
  have e1 : x.1 = x'.1 := unit_list hL
  have e3 : x.2.2.1 = x'.2.2.1 := by
    refine List.ext_getElem hT fun i h1 h2 => ?_
    have h3 : (x.2.2.1.map nst)[i]'(by simpa using h1) = (x'.2.2.1.map nst)[i]'(by simpa using h2) := by
      simp only [e]
    simp only [List.getElem_map] at h3
    have l1 := hx.len _ (List.getElem_mem h1)
    have l2 := hx'.len _ (List.getElem_mem h2)
    have h4 := congrArg Prod.fst h3
    have h5 := congrArg Prod.snd h3
    refine Prod.ext h4 ?_
    have h6 := unb_bv (x.2.2.1[i]).2
    have h7 := unb_bv (x'.2.2.1[i]).2
    rw [← h6, ← h7, l1, l2, hL]
    congr 1
  have e2 : x.2.1 = x'.2.1 := by
    have h1 : x.2.1.map cn = x'.2.1.map cn := by rw [hx.fr, hx'.fr, e3]
    refine List.map_injective_iff.2 ?_ h1
    rintro ⟨u, k⟩ ⟨u', k'⟩ h
    obtain ⟨a1, a2⟩ := cut_unique h
    exact Prod.ext a1 (unit_list a2)
  have e4 : x.2.2.2.1 = x'.2.2.2.1 := by
    refine Prod.ext (cols_ext fun i => ?_) ?_
    · have h1 := hx.rg i
      have h2 := hx'.rg i
      rw [e1, e3] at h1
      have h3 := h1.symm.trans h2
      simpa using List.append_cancel_left h3
    · have h1 := hx.cp
      have h2 := hx'.cp
      rw [e1, e2] at h1
      have h3 := h1.symm.trans h2
      simpa using List.append_cancel_left h3
  have e5 : x.2.2.2.2.1 = x'.2.2.2.2.1 := by
    rw [hx.lk, hx'.lk, lks, lks, e3]
  have e6 : x.2.2.2.2.2 = x'.2.2.2.2.2 := by
    have h1 := hx.ls
    have h2 := hx'.ls
    rw [hx.block] at h1
    rw [hx'.block] at h2
    rw [e1, e3] at h1
    exact imu_unique (lsN_ne _ _) h1 h2
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (Prod.ext e4 (Prod.ext e5 e6))))
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {P : Mach A M K}
theorem bin_of {L : ℕ} {w : List Bool} (hl : w.length = L) : w = bin L (bv w) := by
  have := bin_bv w
  rw [hl] at this
  exact this.symm
theorem exists_MX {tr : List P.Step} {bits : List Bool} (hgv : Mach.GV (σi P bits) tr)
    (hle : ∀ st ∈ tr, ∀ i, st.2 i ≤ tr.length) : ∃ x : XP P, MX x bits ∧ x.2.2.1.map nst = tr := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgv
  obtain ⟨k, hk⟩ : ∃ k, Nat.size (tr.length + 1) = k + 1 := by
    have : 0 < Nat.size (tr.length + 1) := Nat.size_pos.2 (by omega)
    exact ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
  set L := k + 1 with hL
  have hT1 : tr.length + 1 < 2 ^ L := by
    rw [← hk]
    exact Nat.lt_size_self _
  have hT2 : 2 ^ k ≤ tr.length + 1 := by
    rw [← Nat.lt_size, hk]
    omega
  have hlt : ∀ st ∈ tr, ∀ i, st.2 i < 2 ^ L := fun st hst i => lt_of_le_of_lt (hle st hst i) (by omega)
  have hct : ∀ j, ∃ r : List Bool × List Unit, j < tr.length → cn r = bin L (j + 1) := by
    intro j
    by_cases hj : j < tr.length
    · obtain ⟨u, m, e⟩ := exists_cut (w := bin L (j + 1)) (by
        rw [bv_bin (by omega), length_bin]
        omega)
      refine ⟨(u, List.replicate m ()), fun _ => ?_⟩
      rw [e, cn, List.length_replicate]
    · exact ⟨([], []), fun h => absurd h hj⟩
  choose ct hct using hct
  choose fin hfin using h2
  let l0 : List Unit := List.replicate k ()
  let cts : List (List Bool × List Unit) := (List.range tr.length).map ct
  let sts : List (P.Rl × List (Fin 9 → Bool)) := tr.map fun st => (st.1, unb L st.2)
  let ed : List (Fin 5 → Bool) × List Bool := (unb L fin, (bin L (tr.length + 1)).tail)
  have hnst : ∀ st ∈ tr, nst (P := P) (st.1, unb L st.2) = st := by
    intro st hst
    refine Prod.ext rfl ?_
    funext i
    simp only [nst, cw]
    rw [unb_proj, bv_bin (hlt st hst i)]
  have hmap : sts.map nst = tr := by
    simp only [sts, List.map_map]
    conv_rhs => rw [← List.map_id tr]
    exact List.map_congr_left fun st hst => hnst st hst
  have hlen : ∀ s ∈ sts, s.2.length = l0.length + 1 := by
    intro s hs
    obtain ⟨st, -, rfl⟩ := List.mem_map.1 hs
    simp [l0, length_unb, hL]
  let lkw : List (Sy M K) := encW ((sts.map fun s => cont (P.lk s.1) (ldc P s.1 s.2)).map fun c => (true, oc c))
  have hxu : ∃ xu : XU M K, IMU xu (encW (recs 0 (lsN L tr))) := by
    refine (imu_table (M := M) ((dfN tr).map (kyN L)) ((tr.map Mach.ld).map (kyN L)) (by simp [dfN])).2 ?_
    intro y hy
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hy
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hρ
    have h6 := h5 st hst
    refine List.mem_map.2 ⟨Mach.ld st, ?_, rfl⟩
    rw [dfN]
    simpa [σi] using h6
  obtain ⟨xu, hxu⟩ := hxu
  let x : XP P := (l0, cts, sts, ed, lkw, xu)
  have hl0 : l0.length + 1 = L := by simp [l0, hL]
  have hcts : cts.map cn = (List.range tr.length).map fun j => bin L (j + 1) := by
    simp only [cts, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    exact hct j (List.mem_range.1 hj)
  have hcts1 : cts.map cn1 = (List.range tr.length).map fun j => bin L (j + 2) := by
    simp only [cts, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have e := hct j (List.mem_range.1 hj)
    have hj' := List.mem_range.1 hj
    simp only [Function.comp]
    rw [bin_of (L := L) (w := cn1 (ct j)) (by rw [length_cn, e, length_bin]), bv_cn, e, bv_bin (by omega)]
  refine ⟨x, ⟨fun i => ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩, hmap⟩
  · have h6 := congrArg (List.map (bin L)) (hfin i)
    rw [List.map_cons, List.map_append, List.map_map, List.map_map] at h6
    have e0 : i0 l0 = bin L 0 := by rw [bin_zero, i0, hl0]
    change i0 l0 :: sts.map (fun s => cw s.2 (P.dr s.1 i)) = sts.map (fun s => cw s.2 (rv i)) ++ [(unb L fin).map fun v => v i]
    rw [e0, unb_proj]
    simp only [sts, List.map_map]
    have a1 : ((fun s : P.Rl × List (Fin 9 → Bool) => cw s.2 (P.dr s.1 i)) ∘ fun st : P.Step => (st.1, unb L st.2)) =
        bin L ∘ fun st => st.2 (P.dr st.1 i) := by
      funext st
      simp only [Function.comp, cw]
      exact unb_proj L st.2 _
    have a2 : ((fun s : P.Rl × List (Fin 9 → Bool) => cw s.2 (rv i)) ∘ fun st : P.Step => (st.1, unb L st.2)) =
        bin L ∘ fun st => st.2 (rv i) := by
      funext st
      simp only [Function.comp, cw]
      exact unb_proj L st.2 _
    rw [a1, a2]
    exact h6
  · change P.m0 :: sts.map (fun s => P.dst s.1) = sts.map (fun s => P.src s.1) ++ [P.mh]
    simp only [sts, List.map_map]
    exact h1
  · change i1 l0 :: cts.map cn1 = cts.map cn ++ [true :: (bin L (tr.length + 1)).tail]
    have e1 : i1 l0 = bin L 1 := by
      rw [bin_of (L := L) (w := i1 l0) (by rw [length_i1, hl0]), bv_i1]
    have e2 : true :: (bin L (tr.length + 1)).tail = bin L (tr.length + 1) := by
      rw [hL, bin, List.tail_cons]
      simp [hT2]
    rw [e1, e2, hcts, hcts1]
    have e3 : ((List.range tr.length).map fun j => bin L (j + 1)) ++ [bin L (tr.length + 1)] =
        (List.range (tr.length + 1)).map fun j => bin L (j + 1) := by
      rw [List.range_succ, List.map_append]
      rfl
    rw [e3, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  · change cts.map cn = sts.map fun s => cw s.2 8
    rw [hcts]
    have h6 := congrArg (List.map (bin L)) h3
    rw [List.map_map, List.map_map] at h6
    simp only [sts, List.map_map]
    have a1 : ((fun s : P.Rl × List (Fin 9 → Bool) => cw s.2 8) ∘ fun st : P.Step => (st.1, unb L st.2)) =
        bin L ∘ fun st => st.2 8 := by
      funext st
      simp only [Function.comp, cw]
      exact unb_proj L st.2 _
    rw [a1, h6]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, σi]
    congr 1
    omega
  · have hb := block_of (x := x) hlen
    change IMU xu (encW ((dfs x).map (fun c => (false, oc c)) ++ (lks x).map fun c => (true, oc c)))
    rw [hb]
    change IMU xu (encW (recs 0 (lsN (l0.length + 1) (sts.map nst))))
    rw [hl0, hmap]
    exact hxu
  · change (sts.flatMap fun s => (P.rd s.1).toList) = bits
    simp only [sts, List.flatMap_map]
    exact h4
end Nc.Uni
end
section
namespace Nc.Uni
open Finset Nc.Sort
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]
theorem sum_Tp (f : Tp K → ℕ) : ∑ s, f s = (∑ i, f (.rg i)) + f .md + f .cp + f .fr + f .lk + f .ls + (∑ b, f (.bk b)) +
    ∑ k, f (.cm k) := by
  let e : Tp K ≃ (Fin 5 ⊕ (Bl K ⊕ Bool)) ⊕ Fin 5 :=
    { toFun := fun s => match s with
        | .rg i => .inl (.inl i)
        | .bk b => .inl (.inr (.inl b))
        | .cm k => .inl (.inr (.inr k))
        | .md => .inr 0
        | .cp => .inr 1
        | .fr => .inr 2
        | .lk => .inr 3
        | .ls => .inr 4
      invFun := fun y => match y with
        | .inl (.inl i) => .rg i
        | .inl (.inr (.inl b)) => .bk b
        | .inl (.inr (.inr k)) => .cm k
        | .inr 0 => .md
        | .inr 1 => .cp
        | .inr 2 => .fr
        | .inr 3 => .lk
        | .inr 4 => .ls
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun y => by
        rcases y with (i | b | k) | j
        · rfl
        · rfl
        · rfl
        · fin_cases j <;> rfl }
  rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_five (fun j => f (e.symm (.inr j)))]
  change (∑ i, f (.rg i)) + ((∑ b, f (.bk b)) + ∑ k, f (.cm k)) + (f .md + f .cp + f .fr + f .lk + f .ls) = _
  ring
theorem length_rw' (f : Bool) (w : List (Option (Bl K))) : (rw' f w : List (Sy M K)).length = w.length + 2 := by
  simp [rw']
theorem length_encW {l : List (Bool × List (Option (Bl K)))} {n : ℕ} (h : ∀ r ∈ l, r.2.length = n) :
    (encW l : List (Sy M K)).length = l.length * (n + 2) := by
  induction l with
  | nil => simp [encW]
  | cons r l ih =>
    rw [encW_cons, List.length_append, length_rw', h r (by simp), ih fun r hr => h r (by simp [hr]), List.length_cons]
    ring
theorem length_rot {n : ℕ} {j : ℕ} (hj : j ≤ n) (x : Fin n → Bl K) : (rot j x).length = n + 1 := by
  simp [rot]
  omega
theorem length_encW_recs {n : ℕ} {j : ℕ} (hj : j ≤ n) (l : List (Rc n (Bl K))) :
    (encW (recs j l) : List (Sy M K)).length = l.length * (n + 3) := by
  rw [length_encW (n := n + 1)]
  · simp [recs]
  · intro r hr
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    exact length_rot hj _
theorem canon_length {n : ℕ} (l : List (Rc n (Bl K))) (k j : ℕ) (hjk : j + k = n) :
    (canon l k j : List (Ps M K)).length = k ∧ ∀ p ∈ (canon l k j : List (Ps M K)),
      (encW (dIn p.1) : List (Sy M K)).length = l.length * (n + 3) ∧
        ∑ b, ((p.2 b).map (Subtype.val : NB M K → Sy M K)).length = l.length * (n + 3) := by
  induction k generalizing j with
  | zero => simp [canon]
  | succ k ih =>
    have hj : j < n := by omega
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
    have hl : (srt (bsl K) l j).length = l.length := length_srt mem_bsl bsl_nodup l j
    rw [canon, dif_pos hj]
    refine ⟨by rw [List.length_cons, h1], ?_⟩
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · constructor
      · rw [cps, dIn_dl, length_encW_recs hj.le, hl]
      · have h3 : ∀ b, (((cps j hj (srt (bsl K) l j) : Ps M K).2 b).map (Subtype.val : NB M K → Sy M K)).length =
            ((srt (bsl K) l j).filter fun r => r.2 ⟨j, hj⟩ = b).length * (n + 3) := by
          intro b
          have e : ((cps j hj (srt (bsl K) l j) : Ps M K).2 b).map (Subtype.val : NB M K → Sy M K) =
              encW (dOut b (dl j hj (srt (bsl K) l j))) := toNB_val _ (bar_encW _)
          rw [e, dOut_dl, length_encW_recs (by omega)]
        rw [Finset.sum_congr rfl fun b _ => h3 b, ← Finset.sum_mul, Sort.sum_filter, hl]
    · exact h2 p hp
theorem sum_const_map {ι : Type*} (l : List ι) (f : ι → ℕ) (c : ℕ) (h : ∀ i ∈ l, f i = c) : (l.map f).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, h i (by simp), ih fun i hi => h i (by simp [hi]), List.length_cons]
    ring
theorem imu_length {n : ℕ} {l : List (Rc n (Bl K))} (hl : l ≠ []) {x : XU M K} (h : IMU x (encW (recs 0 l))) :
    (emU x lsT).length + ∑ b, (emU x (.tp (.bk b) true)).length + ∑ k, (emU x (.tp (.cm k) true)).length =
      (n + 1) * (l.length * (n + 3) + 1) + (n * (l.length * (n + 3)) + Fintype.card (Bl K) * n) + 2 * (l.length * (n + 2)) := by
  rw [imu_iff hl] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨c1, c2⟩ := canon_length (M := M) l n 0 (by omega)
  have hfin : (finL l).length = l.length := by
    rw [finL, List.length_map]
    exact length_srt mem_bsl bsl_nodup l n
  have hfin2 : ∀ r ∈ finL l, r.2.length = n := by
    intro r hr
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    simp
  have hsum := sum_const_map (canon l n 0 : List (Ps M K))
    (List.length ∘ fun p : Ps M K => (encW (dIn p.1) : List (Sy M K))) (l.length * (n + 3)) (fun p hp => (c2 p hp).1)
  have e1 : (emU x lsT).length = (n + 1) * (l.length * (n + 3) + 1) := by
    rw [emU_lsT, length_blocks, h1, h2, ← recs_last, List.map_append, List.sum_append, List.map_map,
      hsum, c1, List.length_append, List.length_map, c1]
    simp only [List.map_cons, List.map_nil, List.sum_singleton, List.length_singleton]
    rw [length_encW_recs le_rfl]
    have : (srt (bsl K) l n).length = l.length := length_srt mem_bsl bsl_nodup l n
    rw [this]
    ring
  have e2 : ∑ b, (emU x (.tp (.bk b) true)).length = n * (l.length * (n + 3)) + Fintype.card (Bl K) * n := by
    have h5 : ∀ b, (emU x (.tp (.bk b) true)).length =
        (x.1.map fun p => ((p.2 b).map (Subtype.val : NB M K → Sy M K)).length).sum + n := by
      intro b
      rw [emU_bk_true, length_blocks, List.map_map, List.length_map, h1, c1]
      rfl
    rw [Finset.sum_congr rfl fun b _ => h5 b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    have h6 : ∀ ps : List (Ps M K), ∑ b, (ps.map fun p => ((p.2 b).map (Subtype.val : NB M K → Sy M K)).length).sum =
        (ps.map fun p => ∑ b, ((p.2 b).map (Subtype.val : NB M K → Sy M K)).length).sum := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [Finset.sum_add_distrib, ih]
    rw [h6, h1, sum_const_map _ _ (l.length * (n + 3)) (fun p hp => (c2 p hp).2), c1]
  have e3 : ∀ k, (emU x (.tp (.cm k) true)).length = l.length * (n + 2) := by
    intro k
    rw [emU_cm_true]
    have h7 : (if k then QlG x.2.2 else PlG x.2.2) = finL l := by
      cases k
      · simpa using h3
      · simpa using h4
    rw [h7, length_encW (n := n)]
    · rw [fOut, List.length_map, hfin]
    · intro r hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
      simpa using hfin2 r' hr'
  rw [e1, e2, Finset.sum_congr rfl fun k _ => e3 k]
  simp
variable {P : Mach A M K}
theorem length_bws {ws : List (List Bool)} {n : ℕ} (h : ∀ w ∈ ws, w.length = n) :
    (bws ws : List (Sy M K)).length = ws.length * (n + 1) := by
  induction ws with
  | nil => simp [bws]
  | cons w ws ih =>
    rw [bws_cons, List.length_append, ih fun w hw => h w (by simp [hw]), List.length_cons]
    simp only [bw, List.length_append, List.length_map, List.length_singleton, h w (by simp)]
    ring
def tU (b T L : ℕ) : ℕ := 5 * ((T + 1) * (L + 1)) + (T + 1) + (T + 1) * (L + 1) + T * (L + 1) + T * (L + 4) +
  ((L + 2) * ((2 * T + 1) * (L + 4) + 1) + ((L + 1) * ((2 * T + 1) * (L + 4)) + b * (L + 1)) + 2 * ((2 * T + 1) * (L + 3)))
theorem MX.total {x : XP P} {bits : List Bool} (hx : MX x bits) :
    ∑ s, (emX P x (.tp s true)).length = tU (Fintype.card (Bl K)) x.2.2.1.length (x.1.length + 1) := by
  have hcw : ∀ s ∈ x.2.2.1, ∀ i, (cw s.2 i).length = x.1.length + 1 := by
    intro s hs i
    rw [cw, List.length_map, hx.len s hs]
  have hend : ∀ i : Fin 5, (x.2.2.2.1.1.map fun v => v i).length = x.1.length + 1 := by
    intro i
    have h1 := hx.rg i
    have h2 : ∀ w ∈ x.2.2.1.map (fun s => cw s.2 (rv i)) ++ [x.2.2.2.1.1.map fun v => v i], w.length = x.1.length + 1 := by
      rw [← h1]
      intro w hw
      rw [List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨s, hs, rfl⟩
      · exact length_i0 _
      · exact hcw s hs _
    exact h2 _ (by simp)
  have e1 : ∀ i, (emX P x (.tp (.rg i) true)).length = (x.2.2.1.length + 1) * (x.1.length + 2) := by
    intro i
    rw [emX_rg_true, length_bws (n := x.1.length + 1)]
    · simp
    · intro w hw
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨s, hs, rfl⟩ | rfl
      · exact hcw s hs _
      · exact hend i
  have e2 : (emX P x (.tp .md true)).length = x.2.2.1.length + 1 := by
    rw [emX_md_true]
    simp
  have e3 : (emX P x (.tp .cp true)).length = (x.2.2.1.length + 1) * (x.1.length + 2) := by
    rw [emX_cp_true, length_bws (n := x.1.length + 1)]
    · simp [hx.length_eq]
    · intro w hw
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨r, hr, rfl⟩ | rfl
      · exact hx.len_cn.1 r hr
      · simpa using hx.len_cn.2
  have e4 : (emX P x (.tp .fr true)).length = x.2.2.1.length * (x.1.length + 2) := by
    rw [emX_fr_true, length_bws (n := x.1.length + 1)]
    · simp
    · intro w hw
      rw [List.mem_map] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      exact hcw s hs _
  have e5 : (emX P x (.tp .lk true)).length = x.2.2.1.length * (x.1.length + 5) := by
    rw [emX_lk_true, hx.lk, length_encW (n := x.1.length + 3)]
    · simp [lks]
    · intro r hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
      simp [oc, cont, ldc, hx.len s hs]
  have hls := hx.ls
  rw [hx.block] at hls
  have e6 := imu_length (lsN_ne _ _) hls
  have hN : (lsN (x.1.length + 1) (x.2.2.1.map nst)).length = 2 * x.2.2.1.length + 1 := by
    simp [lsN, dfN]
    ring
  rw [hN] at e6
  have e7 : (emX P x (.tp .ls true)).length = (emU x.2.2.2.2.2 lsT).length := by rw [← emX_ls_true]
  have e8 : ∀ b, (emX P x (.tp (.bk b) true)).length = (emU x.2.2.2.2.2 (.tp (.bk b) true)).length := by
    intro b; rw [← emX_bk]
  have e9 : ∀ k, (emX P x (.tp (.cm k) true)).length = (emU x.2.2.2.2.2 (.tp (.cm k) true)).length := by
    intro k; rw [← emX_cm]
  rw [sum_Tp (fun s => (emX P x (.tp s true)).length), Finset.sum_congr rfl fun i _ => e1 i, e2, e3, e4, e5, e7,
    Finset.sum_congr rfl fun b _ => e8 b, Finset.sum_congr rfl fun k _ => e9 k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold tU
  have e10 : ∀ a b c d e f g h' : ℕ, a + b + c + d + e + f + g + h' = a + b + c + d + e + (f + g + h') := by
    intros; omega
  rw [e10, e6]
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
inductive Kd where
  | N | C | G | HT | PE | PA | PB | HD | TL | CO1 | CO2 | IT | RU1 | RU2 | TH
  deriving DecidableEq
instance : Fintype Kd := ⟨{.N, .C, .G, .HT, .PE, .PA, .PB, .HD, .TL, .CO1, .CO2, .IT, .RU1, .RU2, .TH}, by
  intro x; cases x <;> simp⟩
def pre (supp : Finset (List Bool)) : Finset (List Bool) := supp.biUnion fun q => q.inits.toFinset
theorem mem_pre {supp : Finset (List Bool)} {p : List Bool} : p ∈ pre supp ↔ ∃ q ∈ supp, p <+: q := by
  simp [pre]
abbrev Nm (supp : Finset (List Bool)) := {p : List Bool // p ∈ pre supp}
inductive Md (N : Type) where
  | S0 | S1 | S2 | P | PR | E | D (j : Fin 11) | K4 | K5 | K6 | R | H | T | I | I1 | I2 | TH (p : N) | TB (p : N) | Z
  deriving DecidableEq, Fintype
inductive Ra where
  | s0 | s1 | pr0 | pr1 | pa | pb | pe | s2 (b : Bool) | en | ec | dc (j : Fin 10) | d0 | d1 | d2 | d3 | d4 | d5 | d6
  | d7 (b : Bool) | d9 | k4 (b : Bool) | k5 (b : Bool) | k6 (b : Bool) | rhd | rtl | h (b : Bool) | t (b : Bool)
  | rco1 | rco2 | rit | ic | inn | i1 (b : Bool) | i2 (b : Bool) | rru1 | rru2 | rht
  deriving DecidableEq, Fintype
abbrev Ru (supp : Finset (List Bool)) := Ra ⊕ ({_u : Unit // [] ∈ pre supp} ⊕ (Nm supp ⊕ (Nm supp ⊕
  {x : Nm supp × Nm supp × Bool // x.2.1.1 = x.1.1 ++ [x.2.2]})))
def kb (b : Bool) : Kd := if b then .C else .N
structure RD (A N : Type) where
  src : Md N
  dst : Md N
  rd : Option Bool
  lk : Kd
  la : Fin 5
  ak : Kd
  af : Fin 3 → Fin 9
  dr : Fin 5 → Fin 9
  wt : A
variable {A : Type} [CommRing A] (θ : List Bool → A) (supp : Finset (List Bool))
def rl {N : Type} (src dst : Md N) (lk : Kd) (la : Fin 5) (ak : Kd) (f0 f1 f2 : Fin 9) (d1 d2 d3 d4 : Fin 9) : RD A N :=
  ⟨src, dst, none, lk, la, ak, ![f0, f1, f2], ![0, d1, d2, d3, d4], 1⟩
def ruleA {N : Type} : Ra → RD A N
  | .s0 => rl .S0 .S1 .N 0 .HT 0 0 0 8 0 0 0
  | .s1 => rl .S1 .P .N 0 .PE 1 0 0 8 0 0 0
  | .pr0 => { (rl .P .PR .N 0 .G 0 0 0 0 1 0 0 : RD A N) with rd := some false }
  | .pr1 => { (rl .P .P .N 0 .PA 1 0 0 8 0 0 0 : RD A N) with rd := some true }
  | .pa => rl .PR .P .PA 2 .PB 1 5 0 8 0 0 0
  | .pb => rl .PR .PR .PB 2 .C 5 1 0 8 6 0 0
  | .pe => rl .PR .S2 .PE 2 .G 0 0 0 1 5 0 0
  | .s2 b => rl .S2 .E (kb b) 1 .G 0 0 0 5 6 2 0
  | .en => rl .E .R .N 1 .G 0 0 0 1 3 0 0
  | .ec => rl .E (.D 0) .C 1 .G 0 0 0 5 6 2 3
  | .dc j => rl (.D j.castSucc) (.D j.succ) .C 1 .G 0 0 0 6 2 3 4
  | .d0 => rl (.D 0) .R .N 1 .G 0 0 0 2 4 0 0
  | .d1 => rl (.D 1) .R .N 1 .G 0 0 0 3 4 0 0
  | .d2 => rl (.D 2) .E .N 1 .HD 4 0 0 2 3 8 0
  | .d3 => rl (.D 3) .E .N 1 .TL 4 0 0 2 3 8 0
  | .d4 => rl (.D 4) .K4 .N 1 .G 0 0 0 2 3 4 0
  | .d5 => rl (.D 5) .K5 .N 1 .G 0 0 0 2 3 4 0
  | .d6 => rl (.D 6) .K6 .N 1 .G 0 0 0 2 3 4 0
  | .d7 b => if b then rl (.D 7) .R .N 1 .C 0 0 0 8 4 0 0 else rl (.D 7) .R .N 1 .G 0 0 0 0 4 0 0
  | .d9 => rl (.D 9) .E .N 1 .TH 4 0 0 2 3 8 0
  | .k4 b => rl .K4 .E (kb b) 1 .CO1 6 2 3 5 2 8 0
  | .k5 b => rl .K5 .E (kb b) 1 .IT 6 2 3 5 2 8 0
  | .k6 b => rl .K6 .E (kb b) 1 .RU1 6 2 3 5 2 8 0
  | .rhd => rl .R .H .HD 2 .G 0 0 0 1 5 0 0
  | .rtl => rl .R .T .TL 2 .G 0 0 0 1 5 0 0
  | .h b => rl .H .R (kb b) 1 .G 0 0 0 5 2 0 0
  | .t b => rl .T .R (kb b) 1 .G 0 0 0 6 2 0 0
  | .rco1 => rl .R .E .CO1 2 .CO2 1 7 0 5 6 8 0
  | .rco2 => rl .R .R .CO2 2 .C 5 1 0 8 6 0 0
  | .rit => rl .R .I .IT 2 .G 0 0 0 1 5 6 7
  | .ic => rl .I .I1 .C 1 .G 0 0 0 2 3 4 0
  | .inn => rl .I .I2 .N 1 .G 0 0 0 2 3 4 0
  | .i1 b => rl .I1 .E (kb b) 1 .G 0 0 0 5 2 3 0
  | .i2 b => rl .I2 .E (kb b) 1 .G 0 0 0 6 2 3 0
  | .rru1 => rl .R .E .RU1 2 .RU2 1 7 0 5 6 8 0
  | .rru2 => rl .R .E .RU2 2 .G 0 0 0 5 1 6 0
  | .rht => rl .R .Z .HT 2 .G 0 0 0 0 0 0 0
def rule : Ru supp → RD A (Nm supp)
  | .inl r => ruleA r
  | .inr (.inl u) => rl .R (.TH ⟨[], u.2⟩) .TH 2 .G 0 0 0 1 5 0 0
  | .inr (.inr (.inl p)) => { (rl (.TH p) .R .N 1 .G 0 0 0 0 2 0 0 : RD A (Nm supp)) with wt := θ p.1 }
  | .inr (.inr (.inr (.inl p))) => rl (.TH p) (.TB p) .C 1 .G 0 0 0 5 6 2 0
  | .inr (.inr (.inr (.inr x))) => rl (.TB x.1.1) (.TH x.1.2.1) (kb x.1.2.2) 1 .G 0 0 0 2 3 0 0
noncomputable def UM : Mach A (Md (Nm supp)) Kd where
  Rl := Ru supp
  fR := Fintype.ofFinite _
  dR := Classical.decEq _
  src r := (rule θ supp r).src
  dst r := (rule θ supp r).dst
  rd r := (rule θ supp r).rd
  lk r := (rule θ supp r).lk
  la r := (rule θ supp r).la
  ak r := (rule θ supp r).ak
  af r := (rule θ supp r).af
  dr r := (rule θ supp r).dr
  wt r := (rule θ supp r).wt
  m0 := .S0
  mh := .Z
  kN := .N
def laM {N : Type} : Md N → Fin 5
  | .S0 => 0
  | .S1 => 0
  | .P => 0
  | .PR => 2
  | .R => 2
  | _ => 1
theorem la_eq (r : Ru supp) : (rule θ supp r).la = laM (rule θ supp r).src := by
  rcases r with r | u | p | p | x
  · cases r <;> first | rfl | (rename_i b; cases b <;> rfl)
  all_goals rfl
end Nc.Uni
end
section
namespace Nc.Uni
open Finset
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
def nextR (supp : Finset (List Bool)) : Md (Nm supp) → Kd → Option (Ru supp)
  | .S0, .N => some (.inl .s0)
  | .S1, .N => some (.inl .s1)
  | .PR, .PA => some (.inl .pa)
  | .PR, .PB => some (.inl .pb)
  | .PR, .PE => some (.inl .pe)
  | .S2, .C => some (.inl (.s2 true))
  | .S2, .N => some (.inl (.s2 false))
  | .E, .N => some (.inl .en)
  | .E, .C => some (.inl .ec)
  | .D j, .C => if h : j.1 < 10 then some (.inl (.dc ⟨j.1, h⟩)) else none
  | .D 0, .N => some (.inl .d0)
  | .D 1, .N => some (.inl .d1)
  | .D 2, .N => some (.inl .d2)
  | .D 3, .N => some (.inl .d3)
  | .D 4, .N => some (.inl .d4)
  | .D 5, .N => some (.inl .d5)
  | .D 6, .N => some (.inl .d6)
  | .D 9, .N => some (.inl .d9)
  | .K4, .C => some (.inl (.k4 true))
  | .K4, .N => some (.inl (.k4 false))
  | .K5, .C => some (.inl (.k5 true))
  | .K5, .N => some (.inl (.k5 false))
  | .K6, .C => some (.inl (.k6 true))
  | .K6, .N => some (.inl (.k6 false))
  | .R, .HD => some (.inl .rhd)
  | .R, .TL => some (.inl .rtl)
  | .R, .CO1 => some (.inl .rco1)
  | .R, .CO2 => some (.inl .rco2)
  | .R, .IT => some (.inl .rit)
  | .R, .RU1 => some (.inl .rru1)
  | .R, .RU2 => some (.inl .rru2)
  | .R, .HT => some (.inl .rht)
  | .R, .TH => if h : [] ∈ pre supp then some (.inr (.inl ⟨(), h⟩)) else none
  | .H, .C => some (.inl (.h true))
  | .H, .N => some (.inl (.h false))
  | .T, .C => some (.inl (.t true))
  | .T, .N => some (.inl (.t false))
  | .I, .C => some (.inl .ic)
  | .I, .N => some (.inl .inn)
  | .I1, .C => some (.inl (.i1 true))
  | .I1, .N => some (.inl (.i1 false))
  | .I2, .C => some (.inl (.i2 true))
  | .I2, .N => some (.inl (.i2 false))
  | .TH p, .N => some (.inr (.inr (.inl p)))
  | .TH p, .C => some (.inr (.inr (.inr (.inl p))))
  | .TB p, .C => if h : p.1 ++ [true] ∈ pre supp then some (.inr (.inr (.inr (.inr ⟨(p, ⟨_, h⟩, true), rfl⟩)))) else none
  | .TB p, .N => if h : p.1 ++ [false] ∈ pre supp then some (.inr (.inr (.inr (.inr ⟨(p, ⟨_, h⟩, false), rfl⟩)))) else none
  | _, _ => none
def Sp (r : Ru supp) : Prop := r = .inl .pr0 ∨ r = .inl .pr1 ∨ ∃ b, r = .inl (.d7 b)
theorem nextR_of (r : Ru supp) (hr : ¬ Sp r) : nextR supp (rule θ supp r).src (rule θ supp r).lk = some r := by
  rcases r with r | u | p | p | x
  · cases r with
    | pr0 => exact absurd (Or.inl rfl) hr
    | pr1 => exact absurd (Or.inr (Or.inl rfl)) hr
    | d7 b => exact absurd (Or.inr (Or.inr ⟨b, rfl⟩)) hr
    | s2 b => cases b <;> rfl
    | k4 b => cases b <;> rfl
    | k5 b => cases b <;> rfl
    | k6 b => cases b <;> rfl
    | h b => cases b <;> rfl
    | t b => cases b <;> rfl
    | i1 b => cases b <;> rfl
    | i2 b => cases b <;> rfl
    | dc j =>
      have : (j.castSucc : Fin 11).1 < 10 := j.2
      exact dif_pos this
    | _ => rfl
  · exact dif_pos u.2
  · rfl
  · rfl
  · obtain ⟨⟨p, p', b⟩, hx⟩ := x
    obtain ⟨p', hp'⟩ := p'
    simp only at hx
    subst hx
    cases b
    · exact dif_pos hp'
    · exact dif_pos hp'
theorem rd_of (r : Ru supp) (hr : ¬ Sp r) : (rule θ supp r).rd = none := by
  rcases r with r | u | p | p | x
  · cases r with
    | pr0 => exact absurd (Or.inl rfl) hr
    | pr1 => exact absurd (Or.inr (Or.inl rfl)) hr
    | d7 b => exact absurd (Or.inr (Or.inr ⟨b, rfl⟩)) hr
    | _ => rfl
  all_goals rfl
theorem src_ne (r : Ru supp) : (rule θ supp r).src ≠ .Z := by
  rcases r with r | u | p | p | x
  · cases r with
    | d7 b => cases b <;> simp [rule, ruleA, rl]
    | _ => simp [rule, ruleA, rl]
  all_goals simp [rule, rl]
abbrev St (supp : Finset (List Bool)) := Mach.State (M := Md (Nm supp)) (K := Kd)
structure OKs (σ : St supp) : Prop where
  nil : ((.N, ![0, 0, 0, 0]) : Rec Kd) ∈ σ.heap
  le : ∀ c ∈ σ.heap, c.2 0 ≤ σ.n
  fn : ∀ c ∈ σ.heap, ∀ c' ∈ σ.heap, c.2 0 = c'.2 0 → c = c'
  r0 : σ.regs 0 = 0
def envOf (σ : St supp) (p q s : ℕ) : Fin 9 → ℕ :=
  ![σ.regs 0, σ.regs 1, σ.regs 2, σ.regs 3, σ.regs 4, p, q, s, σ.n + 1]
noncomputable def nx (θ : List Bool → A) (σ : St supp) (r : Ru supp) (p q s : ℕ) : St supp :=
  Mach.nxt (P := UM θ supp) σ (r, envOf σ p q s)
theorem dr_zero (r : Ru supp) : (rule θ supp r).dr 0 = 0 := by
  rcases r with r | u | p | p | x
  · cases r with
    | d7 b => cases b <;> rfl
    | _ => rfl
  all_goals rfl
theorem OKs.nx {σ : St supp} (hσ : OKs σ) (r : Ru supp) (p q s : ℕ) : OKs (nx θ σ r p q s) := by
  have ha : (Mach.al (P := UM θ supp) (r, envOf σ p q s)).2 0 = σ.n + 1 := rfl
  constructor
  · exact List.mem_append_left _ hσ.nil
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact (hσ.le c hc).trans (Nat.le_succ _)
    · rw [List.mem_singleton] at hc
      subst hc
      exact ha.le
  · intro c hc c' hc' e
    rcases List.mem_append.1 hc with hc | hc <;> rcases List.mem_append.1 hc' with hc' | hc'
    · exact hσ.fn c hc c' hc' e
    · rw [List.mem_singleton] at hc'
      subst hc'
      have := hσ.le c hc
      omega
    · rw [List.mem_singleton] at hc
      subst hc
      have := hσ.le c' hc'
      omega
    · rw [List.mem_singleton] at hc hc'
      rw [hc, hc']
  · change envOf σ p q s ((rule θ supp r).dr 0) = 0
    rw [dr_zero]
    exact hσ.r0
theorem heap_nx (σ : St supp) (r : Ru supp) (p q s : ℕ) : σ.heap ⊆ (nx θ σ r p q s).heap :=
  fun _ hc => List.mem_append_left _ hc
theorem new_nx (σ : St supp) (r : Ru supp) (p q s : ℕ) :
    ((rule θ supp r).ak, ![σ.n + 1, envOf σ p q s ((rule θ supp r).af 0), envOf σ p q s ((rule θ supp r).af 1),
      envOf σ p q s ((rule θ supp r).af 2)]) ∈ (nx θ σ r p q s).heap :=
  List.mem_append_right _ (List.mem_singleton_self _)
theorem inp_nx (σ : St supp) (r : Ru supp) (p q s : ℕ) :
    (nx θ σ r p q s).inp = σ.inp.drop (rule θ supp r).rd.toList.length := rfl
theorem fire_iff {σ : St supp} (hσ : OKs σ) {κ : Kd} {p q s : ℕ}
    (hrec : (κ, ![σ.regs (laM σ.mode), p, q, s]) ∈ σ.heap) (st : (UM θ supp).Step) :
    Mach.Fire σ st ↔ (rule θ supp st.1).src = σ.mode ∧ (rule θ supp st.1).lk = κ ∧
      (rule θ supp st.1).rd.toList <+: σ.inp ∧ st.2 = envOf σ p q s := by
  have hla : ∀ r, (UM θ supp).la r = laM (rule θ supp r).src := fun r => la_eq θ supp r
  constructor
  · intro hf
    have hs : (rule θ supp st.1).src = σ.mode := hf.src
    have h0 : (Mach.ld st).2 0 = σ.regs (laM σ.mode) := by
      have : (Mach.ld st).2 0 = st.2 (rv ((UM θ supp).la st.1)) := rfl
      rw [this, hf.regs, hla, hs]
    have h1 := hσ.fn _ hf.load _ hrec h0
    have h2 := congrArg Prod.fst h1
    have h3 := fun i => congrFun (congrArg Prod.snd h1) i
    refine ⟨hs, h2, hf.read, ?_⟩
    funext i
    refine Mach.env_cases (fun i => st.2 i = envOf σ p q s i) (fun j => ?_) (h3 1) (h3 2) (h3 3) hf.fresh i
    rw [hf.regs]
    fin_cases j <;> rfl
  · rintro ⟨hs, hk, hr, he⟩
    have hregs : ∀ j, st.2 (rv j) = σ.regs j := by
      intro j
      rw [he]
      fin_cases j <;> rfl
    refine ⟨hs, hregs, by rw [he]; rfl, ?_, hr⟩
    have : Mach.ld st = (κ, ![σ.regs (laM σ.mode), p, q, s]) := by
      refine Prod.ext hk ?_
      have h0 : st.2 (rv ((UM θ supp).la st.1)) = σ.regs (laM σ.mode) := by rw [hregs, hla, hs]
      change ![st.2 (rv ((UM θ supp).la st.1)), st.2 5, st.2 6, st.2 7] = _
      rw [h0, he]
      rfl
    rw [this]
    exact hrec
theorem sumTo_rule {σ : St supp} (hσ : OKs σ) {κ : Kd} {p q s : ℕ}
    (hrec : (κ, ![σ.regs (laM σ.mode), p, q, s]) ∈ σ.heap) (r : Ru supp) (hr : nextR supp σ.mode κ = some r)
    (hm : σ.mode ≠ .P) (hd : ¬ (σ.mode = .D 7 ∧ κ = .N)) (hs : (rule θ supp r).src = σ.mode) (hk : (rule θ supp r).lk = κ)
    {S : A} {B : ℤ} (h : Mach.SumTo (UM θ supp) (nx θ σ r p q s) S B) :
    Mach.SumTo (UM θ supp) σ ((rule θ supp r).wt * S) (B + 1) := by
  have hz : σ.mode ≠ (UM θ supp).mh := by
    rw [← hs]
    exact src_ne r
  have hsp : ∀ r' : Ru supp, (rule θ supp r').src = σ.mode → (rule θ supp r').lk = κ → ¬ Sp r' := by
    rintro r' h1 h2 (rfl | rfl | ⟨b, rfl⟩)
    · exact hm h1.symm
    · exact hm h1.symm
    · cases b
      · exact hd ⟨h1.symm, h2.symm⟩
      · exact hd ⟨h1.symm, h2.symm⟩
  refine Mach.SumTo.one hz (r, envOf σ p q s) (fun st' => ?_) h
  rw [fire_iff hσ hrec]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    have h5 := nextR_of (θ := θ) st'.1 (hsp _ h1 h2)
    rw [h1, h2, hr] at h5
    exact Prod.ext (Option.some_injective _ h5).symm h4
  · rintro rfl
    refine ⟨hs, hk, ?_, rfl⟩
    rw [rd_of r (hsp r hs hk)]
    exact List.nil_prefix
theorem sumTo_stuck {σ : St supp} (hσ : OKs σ) {κ : Kd} {p q s : ℕ}
    (hrec : (κ, ![σ.regs (laM σ.mode), p, q, s]) ∈ σ.heap) (hr : nextR supp σ.mode κ = none)
    (hm : σ.mode ≠ .P) (hd : ¬ (σ.mode = .D 7 ∧ κ = .N)) (hz : σ.mode ≠ .Z) (B : ℤ) :
    Mach.SumTo (UM θ supp) σ 0 B := by
  refine Mach.SumTo.none hz (fun st hf => ?_) B
  rw [fire_iff hσ hrec] at hf
  obtain ⟨h1, h2, -, -⟩ := hf
  have hsp : ¬ Sp st.1 := by
    rintro (h | h | ⟨b, h⟩)
    · rw [h] at h1; exact hm h1.symm
    · rw [h] at h1; exact hm h1.symm
    · rw [h] at h1 h2
      cases b
      · exact hd ⟨h1.symm, h2.symm⟩
      · exact hd ⟨h1.symm, h2.symm⟩
  have h5 := nextR_of (θ := θ) st.1 hsp
  rw [h1, h2, hr] at h5
  exact absurd h5 (by simp)
end Nc.Uni
end
section
namespace Nc.Uni
open Finset NS1
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
def Rep (H : List (Rec Kd)) : ℕ → Tree → Prop
  | a, .nil => a = 0
  | a, .cons t1 t2 => ∃ p q s, ((.C, ![a, p, q, s]) : Rec Kd) ∈ H ∧ Rep H p t1 ∧ Rep H q t2
theorem Rep.mono {H H' : List (Rec Kd)} (hH : H ⊆ H') {a : ℕ} {t : Tree} (h : Rep H a t) : Rep H' a t := by
  induction t generalizing a with
  | nil => exact h
  | cons t1 t2 ih1 ih2 =>
    obtain ⟨p, q, s, h1, h2, h3⟩ := h
    exact ⟨p, q, s, hH h1, ih1 h2, ih2 h3⟩
theorem Rep.load {σ : St supp} (hσ : OKs σ) {a : ℕ} {t : Tree} (h : Rep σ.heap a t) :
    ∃ p q s, ((kb (decide (t ≠ .nil)), ![a, p, q, s]) : Rec Kd) ∈ σ.heap ∧ Rep σ.heap p t.hd ∧ Rep σ.heap q t.tl := by
  cases t with
  | nil =>
    have h0 : a = 0 := h
    subst h0
    exact ⟨0, 0, 0, hσ.nil, rfl, rfl⟩
  | cons t1 t2 =>
    obtain ⟨p, q, s, h1, h2, h3⟩ := h
    exact ⟨p, q, s, h1, h2, h3⟩
def KS (θ : List Bool → A) (supp : Finset (List Bool)) (H : List (Rec Kd)) (k : ℕ) (inp : List Bool) (o : Tree) (S : A)
    (B : ℤ) : Prop :=
  ∀ (σ : St supp) (v : ℕ), OKs σ → σ.mode = .R → σ.regs 1 = v → σ.regs 2 = k → H ⊆ σ.heap → σ.inp = inp →
    Rep σ.heap v o → Mach.SumTo (UM θ supp) σ S B
theorem KS.heap {H H' : List (Rec Kd)} (hH : H ⊆ H') {k : ℕ} {inp : List Bool} {o : Tree} {S : A} {B : ℤ}
    (h : KS θ supp H k inp o S B) : KS θ supp H' k inp o S B :=
  fun σ v h1 h2 h3 h4 h5 h6 h7 => h σ v h1 h2 h3 h4 (fun _ hc => h5 (hH hc)) h6 h7
theorem wtA (r : Ra) : (ruleA r : RD A (Nm supp)).wt = 1 := by
  cases r with
  | d7 b => cases b <;> rfl
  | _ => rfl
theorem sumTo_ruleA {σ : St supp} (hσ : OKs σ) {κ : Kd} {p q s : ℕ}
    (hrec : (κ, ![σ.regs (laM σ.mode), p, q, s]) ∈ σ.heap) (r : Ra) (hr : nextR supp σ.mode κ = some (.inl r))
    (hm : σ.mode ≠ .P) (hd : ¬ (σ.mode = .D 7 ∧ κ = .N)) (hs : (ruleA r : RD A (Nm supp)).src = σ.mode)
    (hk : (ruleA r : RD A (Nm supp)).lk = κ)
    {S : A} {B : ℤ} (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl r) p q s) S B) :
    Mach.SumTo (UM θ supp) σ S (B + 1) := by
  have h1 := sumTo_rule hσ hrec (.inl r) hr hm hd hs hk h
  have h2 : (rule θ supp (.inl r)).wt = 1 := wtA r
  rw [h2, one_mul] at h1
  exact h1
theorem rdA (r : Ra) (h : r ≠ .pr0) (h' : r ≠ .pr1) : (rule θ supp (.inl r)).rd = none := by
  cases r with
  | pr0 => exact absurd rfl h
  | pr1 => exact absurd rfl h'
  | d7 b => cases b <;> rfl
  | _ => rfl
theorem inpA (σ : St supp) (r : Ra) (h : r ≠ .pr0) (h' : r ≠ .pr1) (p q s : ℕ) : (nx θ σ (.inl r) p q s).inp = σ.inp := by
  rw [inp_nx, rdA r h h']
  rfl
theorem dchain {S : A} {B : ℤ} (o : Tree) : ∀ (j : ℕ) (hj : j < 11) (σ : St supp) (po : ℕ), OKs σ → σ.mode = .D ⟨j, hj⟩ →
    σ.regs 1 = po → Rep σ.heap po o → ∀ (hl : j + o.len < 11),
    (∀ σ' : St supp, OKs σ' → σ'.mode = .D ⟨j + o.len, hl⟩ → σ'.regs 1 = 0 → σ'.regs 2 = σ.regs 2 →
      σ'.regs 3 = σ.regs 3 → σ'.regs 4 = σ.regs 4 → σ.heap ⊆ σ'.heap → σ'.inp = σ.inp → Mach.SumTo (UM θ supp) σ' S B) →
    Mach.SumTo (UM θ supp) σ S (B + o.len) := by
  induction o with
  | nil =>
    intro j hj σ po hσ hm h1 hr hl h
    have h0 : po = 0 := hr
    subst h0
    have := h σ hσ hm h1 rfl rfl rfl (fun _ hc => hc) rfl
    simpa [Tree.len] using this
  | cons a b _ ih =>
    intro j hj σ po hσ hm h1 hr hl h
    obtain ⟨p, q, s, hrec, -, hq⟩ := hr
    have hl' : j + 1 + b.len < 11 := by
      simp only [Tree.len] at hl
      omega
    have hj' : j < 10 := by omega
    have hrec' : ((.C, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
      rw [hm]
      change ((.C, ![σ.regs 1, p, q, s]) : Rec Kd) ∈ σ.heap
      rw [h1]
      exact hrec
    have h2 := ih (j + 1) (by omega) (nx θ σ (.inl (.dc ⟨j, hj'⟩)) p q s) q (hσ.nx _ _ _ _) rfl rfl
      (hq.mono (heap_nx σ _ _ _ _)) hl' (fun σ' a1 a2 a3 a4 a5 a6 a7 a8 => h σ' a1 (by
        rw [a2]
        congr 2
        simp only [Tree.len]
        omega) a3 (a4.trans rfl) (a5.trans rfl) (a6.trans rfl) (fun _ hc => a7 (heap_nx σ _ _ _ _ hc))
        (a8.trans (inpA σ _ (by simp) (by simp) _ _ _)))
    have h3 := sumTo_ruleA hσ hrec' (.dc ⟨j, hj'⟩) (by rw [hm]; exact dif_pos hj') (by rw [hm]; simp) (by simp)
      (by rw [hm]; rfl) rfl h2
    refine h3.mono ?_
    simp only [Tree.len]
    push_cast
    omega
theorem dstuck {B : ℤ} (o : Tree) : ∀ (j : ℕ) (hj : j < 11) (σ : St supp) (po : ℕ), OKs σ → σ.mode = .D ⟨j, hj⟩ →
    σ.regs 1 = po → Rep σ.heap po o → 11 ≤ j + o.len → Mach.SumTo (UM θ supp) σ 0 B := by
  induction o generalizing B with
  | nil =>
    intro j hj σ po hσ hm h1 hr hl
    simp only [Tree.len] at hl
    omega
  | cons a b _ ih =>
    intro j hj σ po hσ hm h1 hr hl
    obtain ⟨p, q, s, hrec, -, hq⟩ := hr
    simp only [Tree.len] at hl
    have hrec' : ((.C, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
      rw [hm]
      change ((.C, ![σ.regs 1, p, q, s]) : Rec Kd) ∈ σ.heap
      rw [h1]
      exact hrec
    by_cases hj' : j < 10
    · have h2 := ih (B := B - 1) (j + 1) (by omega) (nx θ σ (.inl (.dc ⟨j, hj'⟩)) p q s) q (hσ.nx _ _ _ _) rfl rfl
        (hq.mono (heap_nx σ _ _ _ _)) (by omega)
      have h3 := sumTo_ruleA hσ hrec' (.dc ⟨j, hj'⟩) (by rw [hm]; exact dif_pos hj') (by rw [hm]; simp) (by simp)
        (by rw [hm]; rfl) rfl h2
      exact h3.mono (by omega)
    · refine sumTo_stuck hσ hrec' ?_ (by rw [hm]; simp) (by simp) (by rw [hm]; simp) B
      rw [hm]
      exact dif_neg hj'
theorem toOp {S : A} {B : ℤ} {σ : St supp} (hσ : OKs σ) (hm : σ.mode = .E) {o a : Tree}
    (hr : Rep σ.heap (σ.regs 1) (.cons o a)) (hl : o.len < 11)
    (h : ∀ σ' : St supp, OKs σ' → σ'.mode = .D ⟨o.len, hl⟩ → σ'.regs 1 = 0 → Rep σ'.heap (σ'.regs 2) a →
      σ'.regs 3 = σ.regs 2 → σ'.regs 4 = σ.regs 3 → σ.heap ⊆ σ'.heap → σ'.inp = σ.inp →
      Mach.SumTo (UM θ supp) σ' S B) : Mach.SumTo (UM θ supp) σ S (B + 11) := by
  obtain ⟨p, q, s, hrec, hp, hq⟩ := hr
  have hrec' : ((.C, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
    rw [hm]
    exact hrec
  have h2 := dchain (θ := θ) (S := S) (B := B) o 0 (by omega) (nx θ σ (.inl .ec) p q s) p (hσ.nx _ _ _ _) rfl rfl
    (hp.mono (heap_nx σ _ _ _ _)) (by omega) (fun σ' a1 a2 a3 a4 a5 a6 a7 a8 => by
      refine h σ' a1 (by rw [a2]; congr 2; omega) a3 ?_ (a5.trans rfl) (a6.trans rfl)
        (fun _ hc => a7 (heap_nx σ _ _ _ _ hc)) (a8.trans (inpA σ _ (by simp) (by simp) _ _ _))
      rw [a4]
      exact (hq.mono (heap_nx σ _ _ _ _)).mono a7)
  have h3 := sumTo_ruleA hσ hrec' .ec (by rw [hm]; rfl) (by rw [hm]; simp) (by simp) (by rw [hm]; rfl) rfl h2
  refine h3.mono ?_
  have : (o.len : ℤ) ≤ 10 := by exact_mod_cast Nat.le_of_lt_succ hl
  linarith
theorem noOp {B : ℤ} {σ : St supp} (hσ : OKs σ) (hm : σ.mode = .E) {o a : Tree}
    (hr : Rep σ.heap (σ.regs 1) (.cons o a)) (hl : 11 ≤ o.len) : Mach.SumTo (UM θ supp) σ 0 B := by
  obtain ⟨p, q, s, hrec, hp, hq⟩ := hr
  have hrec' : ((.C, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
    rw [hm]
    exact hrec
  have h2 := dstuck (θ := θ) (B := B - 1) o 0 (by omega) (nx θ σ (.inl .ec) p q s) p (hσ.nx _ _ _ _) rfl rfl
    (hp.mono (heap_nx σ _ _ _ _)) (by omega)
  have h3 := sumTo_ruleA hσ hrec' .ec (by rw [hm]; rfl) (by rw [hm]; simp) (by simp) (by rw [hm]; rfl) rfl h2
  exact h3.mono (by omega)
def Lm (supp : Finset (List Bool)) : ℕ := supp.sup List.length
theorem length_pre {p : List Bool} (hp : p ∈ pre supp) : p.length ≤ Lm supp := by
  obtain ⟨q, hq, h⟩ := mem_pre.1 hp
  exact h.length_le.trans (Finset.le_sup (f := List.length) hq)
theorem not_pre {p : List Bool} (hp : p ∉ pre supp) (hθ : ∀ q, q ∉ supp → θ q = 0) (w : List Bool) : θ (p ++ w) = 0 := by
  refine hθ _ fun h => hp (mem_pre.2 ⟨_, h, List.prefix_append _ _⟩)
theorem readName (hθ : ∀ q, q ∉ supp → θ q = 0) {S : A} {B : ℤ} (w : Tree) : ∀ (p : Nm supp) (σ : St supp), OKs σ →
    σ.mode = .TH p → Rep σ.heap (σ.regs 1) w → KS θ supp σ.heap (σ.regs 2) σ.inp .nil S B →
    Mach.SumTo (UM θ supp) σ (θ (p.1 ++ w.path) * S) (B + 1 + 2 * (Lm supp - p.1.length : ℕ)) := by
  induction w with
  | nil =>
    intro p σ hσ hm hr hk
    have h0 : σ.regs 1 = 0 := hr
    have hrec' : ((.N, ![σ.regs (laM σ.mode), 0, 0, 0]) : Rec Kd) ∈ σ.heap := by
      rw [hm]
      change ((.N, ![σ.regs 1, 0, 0, 0]) : Rec Kd) ∈ σ.heap
      rw [h0]
      exact hσ.nil
    have h2 := hk (nx θ σ (.inr (.inr (.inl p))) 0 0 0) 0 (hσ.nx _ _ _ _) rfl hσ.r0 rfl (heap_nx σ _ _ _ _) rfl rfl
    have h3 := sumTo_rule hσ hrec' (.inr (.inr (.inl p))) (by rw [hm]; rfl) (by rw [hm]; simp) (by rw [hm]; simp)
      (by rw [hm]; rfl) rfl h2
    have hw : (rule θ supp (.inr (.inr (.inl p)))).wt = θ p.1 := rfl
    rw [hw] at h3
    simp only [Tree.path, List.append_nil]
    refine h3.mono ?_
    have : (0 : ℤ) ≤ ((Lm supp - p.1.length : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith
  | cons a b _ ih =>
    intro p σ hσ hm hr hk
    obtain ⟨pa, pb, s, hrec, ha, hb⟩ := hr
    have hrec' : ((.C, ![σ.regs (laM σ.mode), pa, pb, s]) : Rec Kd) ∈ σ.heap := by
      rw [hm]
      exact hrec
    let σ1 := nx θ σ (.inr (.inr (.inr (.inl p)))) pa pb s
    have hσ1 : OKs σ1 := hσ.nx _ _ _ _
    have ha1 : Rep σ1.heap pa a := ha.mono (heap_nx σ _ _ _ _)
    have hb1 : Rep σ1.heap pb b := hb.mono (heap_nx σ _ _ _ _)
    obtain ⟨x1, x2, x3, hx, -, -⟩ := ha1.load hσ1
    have hrec1 : ((kb (decide (a ≠ .nil)), ![σ1.regs (laM σ1.mode), x1, x2, x3]) : Rec Kd) ∈ σ1.heap := hx
    have hpath : (Tree.cons a b).path = decide (a ≠ .nil) :: b.path := rfl
    rw [hpath]
    have key : Mach.SumTo (UM θ supp) σ1 (θ (p.1 ++ decide (a ≠ .nil) :: b.path) * S)
        (B + 2 * (Lm supp - p.1.length : ℕ)) := by
      generalize decide (a ≠ .nil) = bt at hrec1 ⊢
      have hsplit : p.1 ++ bt :: b.path = (p.1 ++ [bt]) ++ b.path := by simp
      by_cases hp : p.1 ++ [bt] ∈ pre supp
      · have hnext : nextR supp σ1.mode (kb bt) = some (.inr (.inr (.inr (.inr ⟨(p, ⟨_, hp⟩, bt), rfl⟩)))) := by
          change nextR supp (.TB p) (kb bt) = _
          cases bt
          · exact dif_pos hp
          · exact dif_pos hp
        have h2 := ih ⟨_, hp⟩ (nx θ σ1 (.inr (.inr (.inr (.inr ⟨(p, ⟨_, hp⟩, bt), rfl⟩)))) x1 x2 x3) (hσ1.nx _ _ _ _) rfl
          (hb1.mono (heap_nx σ1 _ _ _ _)) (KS.heap (fun _ hc => heap_nx σ1 _ _ _ _ (heap_nx σ _ _ _ _ hc)) hk)
        have h3 := sumTo_rule hσ1 hrec1 _ hnext (by change Md.TB p ≠ .P; simp)
          (by rintro ⟨h, -⟩; exact absurd h (by change Md.TB p ≠ .D 7; simp)) rfl rfl h2
        have hw : (rule θ supp (.inr (.inr (.inr (.inr ⟨(p, ⟨_, hp⟩, bt), rfl⟩))))).wt = 1 := rfl
        rw [hw, one_mul] at h3
        rw [hsplit]
        refine h3.mono ?_
        have h5 := length_pre hp
        simp only [List.length_append, List.length_singleton] at h5 ⊢
        have h6 : ((Lm supp - p.1.length : ℕ) : ℤ) = ((Lm supp - (p.1.length + 1) : ℕ) : ℤ) + 1 := by
          have : Lm supp - p.1.length = Lm supp - (p.1.length + 1) + 1 := by omega
          rw [this]
          push_cast
          ring
        rw [h6]
        linarith
      · have hz : θ (p.1 ++ bt :: b.path) = 0 := by rw [hsplit]; exact not_pre hp hθ _
        rw [hz, zero_mul]
        refine sumTo_stuck hσ1 hrec1 ?_ (by change Md.TB p ≠ .P; simp)
          (by rintro ⟨h, -⟩; exact absurd h (by change Md.TB p ≠ .D 7; simp)) (by change Md.TB p ≠ .Z; simp) _
        change nextR supp (.TB p) (kb bt) = none
        cases bt
        · exact dif_neg hp
        · exact dif_neg hp
    have h3 := sumTo_rule hσ hrec' (.inr (.inr (.inr (.inl p)))) (by rw [hm]; rfl) (by rw [hm]; simp) (by simp)
      (by rw [hm]; rfl) rfl key
    have hw : (rule θ supp (.inr (.inr (.inr (.inl p))))).wt = 1 := rfl
    rw [hw, one_mul] at h3
    exact h3.mono (by linarith)
end Nc.Uni
end
section
namespace Nc.Uni
open Finset NS1
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
section Inv
theorem inv_quote {c c0 : Tree} (h : Fm.ofTree c = .quote c0) :
    (c = .nil ∧ c0 = .nil) ∨ ∃ o, c = .cons o c0 ∧ o.len = 0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; injection h with h; exact Or.inl ⟨rfl, h.symm⟩
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h
    subst h
    exact Or.inr ⟨o, rfl, by assumption⟩
theorem inv_id {c : Tree} (h : Fm.ofTree c = .id) : ∃ o a, c = .cons o a ∧ o.len = 1 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    exact ⟨o, a, rfl, by assumption⟩
theorem inv_hd {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .hd a0) :
    ∃ o a, c = .cons o a ∧ o.len = 2 ∧ Fm.ofTree a = a0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h
    exact ⟨o, a, rfl, by assumption, h⟩
theorem inv_tl {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .tl a0) :
    ∃ o a, c = .cons o a ∧ o.len = 3 ∧ Fm.ofTree a = a0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h
    exact ⟨o, a, rfl, by assumption, h⟩
theorem inv_cons {c : Tree} {a0 b0 : Fm} (h : Fm.ofTree c = .cons a0 b0) :
    ∃ o a, c = .cons o a ∧ o.len = 4 ∧ Fm.ofTree a.hd = a0 ∧ Fm.ofTree a.tl = b0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h h'
    exact ⟨o, a, rfl, by assumption, h, h'⟩
theorem inv_ite {c : Tree} {a0 b0 c0 : Fm} (h : Fm.ofTree c = .ite a0 b0 c0) :
    ∃ o a, c = .cons o a ∧ o.len = 5 ∧ Fm.ofTree a.hd = a0 ∧ Fm.ofTree a.tl.hd = b0 ∧ Fm.ofTree a.tl.tl = c0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h h' h''
    exact ⟨o, a, rfl, by assumption, h, h', h''⟩
theorem inv_run {c : Tree} {a0 b0 : Fm} (h : Fm.ofTree c = .run a0 b0) :
    ∃ o a, c = .cons o a ∧ o.len = 6 ∧ Fm.ofTree a.hd = a0 ∧ Fm.ofTree a.tl = b0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h h'
    exact ⟨o, a, rfl, by assumption, h, h'⟩
theorem inv_guess {c : Tree} (h : Fm.ofTree c = .guess) : ∃ o a, c = .cons o a ∧ o.len = 7 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    exact ⟨o, a, rfl, by assumption⟩
theorem inv_fail {c : Tree} (h : Fm.ofTree c = .fail) : ∃ o a, c = .cons o a ∧ (o.len = 8 ∨ 11 ≤ o.len) := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    refine ⟨o, a, rfl, ?_⟩
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    · left; assumption
    · right
      by_contra hc
      push Not at hc
      generalize o.len = k at *
      interval_cases k <;> simp_all
theorem inv_theta {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .theta a0) :
    ∃ o a, c = .cons o a ∧ o.len = 9 ∧ Fm.ofTree a = a0 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    injection h with h
    exact ⟨o, a, rfl, by assumption, h⟩
theorem inv_mul {c : Tree} {a0 : Fm} (h : Fm.ofTree c = .mul a0) : ∃ o a, c = .cons o a ∧ o.len = 10 := by
  cases c with
  | nil => rw [Fm.ofTree] at h; cases h
  | cons o a =>
    rw [Fm.ofTree] at h
    split at h <;> first | (exfalso; simp only [reduceCtorEq] at h; done) | skip
    exact ⟨o, a, rfl, by assumption⟩
end Inv
def tot (m : Run A → A) (l : List (Run A)) : A := (l.map fun r => if r.bill = [] then r.th * m r else 0).sum
theorem tot_nil (m : Run A → A) : tot m [] = 0 := rfl
theorem tot_append (m : Run A → A) (l l' : List (Run A)) : tot m (l ++ l') = tot m l + tot m l' := by simp [tot]
theorem tot_flatMap (m : Run A → A) {ι : Type*} (l : List ι) (f : ι → List (Run A)) :
    tot m (l.flatMap f) = (l.map fun i => tot m (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, tot_append, ih, List.map_cons, List.sum_cons]
theorem tot_seq (m : Run A → A) (la : List (Run A)) (L : Run A → List (Run A)) (o : Run A → Run A → Tree) :
    tot m (la.flatMap fun r => (L r).map fun s => (r.seq s).tick (o r s)) =
      tot (fun r => tot (fun s => m ((r.seq s).tick (o r s))) (L r)) la := by
  rw [tot_flatMap]
  unfold tot
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [List.map_map]
  by_cases hr : r.bill = []
  · rw [if_pos hr, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp, Run.tick, Run.seq, hr, List.nil_append]
    split_ifs
    · ring
    · ring
  · rw [if_neg hr]
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.mem_map] at hy
    obtain ⟨s, -, rfl⟩ := hy
    exact if_neg fun h => hr (List.append_eq_nil_iff.1 h).1
variable (supp) in
def Cc : ℤ := 40 + 2 * (Lm supp : ℤ)
theorem Cc_ge : 40 ≤ Cc supp := by
  unfold Cc
  have : (0 : ℤ) ≤ (Lm supp : ℤ) := Int.natCast_nonneg _
  linarith
structure ES (σ : St supp) (F : Fm) (x : Tree) : Prop where
  ok : OKs σ
  mode : σ.mode = .E
  fm : ∃ c, Rep σ.heap (σ.regs 1) c ∧ Fm.ofTree c = F
  arg : Rep σ.heap (σ.regs 2) x
variable (θ supp) in
def EvOK (F : Fm) (x : Tree) (l : List (Run A)) : Prop :=
  ∀ σ : St supp, ES σ F x → ∀ (m : Run A → A) (Bd : Run A → ℤ) (B : ℤ),
    (∀ r ∈ l, r.bill = [] → KS θ supp σ.heap (σ.regs 3) σ.inp r.out (m r) (Bd r) ∧ Cc supp * r.cost + Bd r ≤ B) →
    Mach.SumTo (UM θ supp) σ (tot m l) B
theorem dstep {σ : St supp} (hσ : OKs σ) {c : Fin 11} (hm : σ.mode = .D c) (h1 : σ.regs 1 = 0) (r : Ra)
    (hr : nextR supp (.D c) .N = some (.inl r)) (hc : c ≠ 7) (hs : (ruleA r : RD A (Nm supp)).src = .D c)
    (hk : (ruleA r : RD A (Nm supp)).lk = .N) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl r) 0 0 0) S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  have hrec : ((.N, ![σ.regs (laM σ.mode), 0, 0, 0]) : Rec Kd) ∈ σ.heap := by
    rw [hm]
    change ((.N, ![σ.regs 1, 0, 0, 0]) : Rec Kd) ∈ σ.heap
    rw [h1]
    exact hσ.nil
  have h2 := sumTo_ruleA hσ hrec r (by rw [hm]; exact hr) (by rw [hm]; simp) (by rw [hm]; simp [hc]) (by rw [hm]; exact hs)
    hk h
  exact h2.mono (by omega)
theorem EvOK.quote (c0 x : Tree) : EvOK θ supp (.quote c0) x [.det 1 c0] := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨hk, hB⟩ := h (.det 1 c0) (by simp) rfl
  have ht : tot m [.det 1 c0] = m (.det 1 c0) := by simp [tot, Run.det]
  rw [ht]
  have hC := Cc_ge (supp := supp)
  have hB' : Cc supp + Bd (.det 1 c0) ≤ B := by
    have : ((Run.det 1 c0 : Run A).cost : ℤ) = 1 := rfl
    rw [this] at hB
    linarith
  rcases inv_quote hF with ⟨rfl, rfl⟩ | ⟨o, rfl, hl⟩
  · have h0 : σ.regs 1 = 0 := hc
    have hrec : ((.N, ![σ.regs (laM σ.mode), 0, 0, 0]) : Rec Kd) ∈ σ.heap := by
      rw [hm]
      change ((.N, ![σ.regs 1, 0, 0, 0]) : Rec Kd) ∈ σ.heap
      rw [h0]
      exact ok.nil
    have h2 := hk (nx θ σ (.inl .en) 0 0 0) 0 (ok.nx _ _ _ _) rfl h0 rfl (heap_nx σ _ _ _ _)
      (inpA σ _ (by simp) (by simp) _ _ _) rfl
    exact (sumTo_ruleA ok hrec .en (by rw [hm]; rfl) (by rw [hm]; simp) (by rw [hm]; simp) (by rw [hm]; rfl) rfl h2).mono
      (by linarith)
  · refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
    have hm1' : σ1.mode = .D 0 := by rw [hm1]; congr 1; exact Fin.ext hl
    refine dstep ok1 hm1' h11 .d0 rfl (by decide) rfl rfl ?_
    refine (hk (nx θ σ1 (.inl .d0) 0 0 0) (σ1.regs 2) (ok1.nx _ _ _ _) rfl rfl h14
      (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) ((inpA σ1 _ (by simp) (by simp) _ _ _).trans hi1)
      (h12.mono (heap_nx σ1 _ _ _ _))).mono (by linarith)
theorem EvOK.id (x : Tree) : EvOK θ supp .id x [.det 1 x] := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨hk, hB⟩ := h (.det 1 x) (by simp) rfl
  have ht : tot m [.det 1 x] = m (.det 1 x) := by simp [tot, Run.det]
  rw [ht]
  have hC := Cc_ge (supp := supp)
  have hB' : Cc supp + Bd (.det 1 x) ≤ B := by
    have : ((Run.det 1 x : Run A).cost : ℤ) = 1 := rfl
    rw [this] at hB
    linarith
  obtain ⟨o, a, rfl, hl⟩ := inv_id hF
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 1 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d1 rfl (by decide) rfl rfl ?_
  refine (hk (nx θ σ1 (.inl .d1) 0 0 0) (σ1.regs 3) (ok1.nx _ _ _ _) rfl rfl h14
    (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) ((inpA σ1 _ (by simp) (by simp) _ _ _).trans hi1) ?_).mono (by linarith)
  rw [h13]
  exact hx.mono fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)
theorem EvOK.fail (x : Tree) : EvOK θ supp .fail x [] := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  rw [tot_nil]
  obtain ⟨o, a, rfl, hl | hl⟩ := inv_fail hF
  · refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
    have hm1' : σ1.mode = .D 8 := by rw [hm1]; congr 1; exact Fin.ext hl
    have hrec : ((.N, ![σ1.regs (laM σ1.mode), 0, 0, 0]) : Rec Kd) ∈ σ1.heap := by
      rw [hm1']
      change ((.N, ![σ1.regs 1, 0, 0, 0]) : Rec Kd) ∈ σ1.heap
      rw [h11]
      exact ok1.nil
    exact sumTo_stuck ok1 hrec (by rw [hm1']; rfl) (by rw [hm1']; simp) (by
      rw [hm1']
      rintro ⟨h, -⟩
      injection h with h
      exact absurd h (by decide)) (by rw [hm1']; simp) _
  · exact noOp ok hm hc hl
end Nc.Uni
end
section
namespace Nc.Uni
open Finset NS1
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
theorem tot_map (m : Run A → A) (l : List (Run A)) (f : Run A → Tree) :
    tot m (l.map fun r => r.tick (f r)) = tot (fun r => m (r.tick (f r))) l := by
  unfold tot
  rw [List.map_map]
  rfl
theorem rstep {σ : St supp} (hσ : OKs σ) (hm : σ.mode = .R) {κ : Kd} {p q s : ℕ}
    (hrec : ((κ, ![σ.regs 2, p, q, s]) : Rec Kd) ∈ σ.heap) (r : Ra) (hr : nextR supp .R κ = some (.inl r))
    (hs : (ruleA r : RD A (Nm supp)).src = .R) (hk : (ruleA r : RD A (Nm supp)).lk = κ) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl r) p q s) S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  have hrec' : ((κ, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
    rw [hm]
    exact hrec
  exact (sumTo_ruleA hσ hrec' r (by rw [hm]; exact hr) (by rw [hm]; simp) (by rw [hm]; simp) (by rw [hm]; exact hs) hk
    h).mono (by omega)
theorem lstep {σ : St supp} (hσ : OKs σ) {md : Md (Nm supp)} (hm : σ.mode = md) (hla : laM md = 1) {κ : Kd} {p q s : ℕ}
    (hrec : ((κ, ![σ.regs 1, p, q, s]) : Rec Kd) ∈ σ.heap) (r : Ra) (hr : nextR supp md κ = some (.inl r))
    (hP : md ≠ .P) (hD : md ≠ .D 7) (hs : (ruleA r : RD A (Nm supp)).src = md)
    (hk : (ruleA r : RD A (Nm supp)).lk = κ) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl r) p q s) S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  have hrec' : ((κ, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
    rw [hm, hla]
    exact hrec
  exact (sumTo_ruleA hσ hrec' r (by rw [hm]; exact hr) (by rw [hm]; exact hP) (by rw [hm]; exact fun e => hD e.1)
    (by rw [hm]; exact hs) hk h).mono (by omega)
theorem cost_tick (r : Run A) (o : Tree) : ((r.tick o).cost : ℤ) = r.cost + 1 := by
  simp [Run.tick]
theorem cost_seq (r s : Run A) : ((r.seq s).cost : ℤ) = r.cost + s.cost := by
  simp [Run.seq]
theorem EvOK.hd {a : Fm} {x : Tree} {l : List (Run A)} (ih : EvOK θ supp a x l) :
    EvOK θ supp (.hd a) x (l.map fun r => r.tick r.out.hd) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨o, a', rfl, hl, rfl⟩ := inv_hd hF
  have hC := Cc_ge (supp := supp)
  rw [tot_map]
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 2 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d2 rfl (by decide) rfl rfl ?_
  have hh2 : σ.heap ⊆ (nx θ σ1 (.inl .d2) 0 0 0).heap := fun _ hc => heap_nx σ1 _ _ _ _ (hh1 hc)
  refine ih (nx θ σ1 (.inl .d2) 0 0 0) ⟨ok1.nx _ _ _ _, rfl, ⟨a', h12.mono (heap_nx σ1 _ _ _ _), rfl⟩, ?_⟩ _
    (fun r => Bd (r.tick r.out.hd) + 2) _ ?_
  · change Rep _ (σ1.regs 3) x
    rw [h13]
    exact hx.mono hh2
  · intro r hr hb
    obtain ⟨k1, k2⟩ := h (r.tick r.out.hd) (List.mem_map.2 ⟨r, hr, rfl⟩) hb
    rw [cost_tick] at k2
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by linarith⟩
    have hfr : ((.HD, ![σ3.regs 2, σ1.regs 4, σ1.regs 0, σ1.regs 0]) : Rec Kd) ∈ σ3.heap := by
      rw [h32]
      exact hh3 (new_nx (θ := θ) σ1 (.inl .d2) 0 0 0)
    refine rstep ok3 hm3 hfr .rhd rfl rfl rfl ?_
    have ok4 := ok3.nx (θ := θ) (.inl .rhd) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)
    subst h31
    obtain ⟨p, q, s, hrec, hp, hq⟩ := (hv.mono (heap_nx (θ := θ) σ3 (.inl .rhd) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0))).load ok4
    generalize decide (r.out ≠ .nil) = b at hrec
    refine lstep ok4 (md := .H) rfl rfl hrec (.h b) (by cases b <;> rfl) (by simp) (by simp) rfl rfl ?_
    refine (k1 (nx θ (nx θ σ3 (.inl .rhd) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)) (.inl (.h b)) p q s) p
      (ok4.nx _ _ _ _) rfl rfl h14 (fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh3 (hh2 hc)))) ?_
      (hp.mono (heap_nx _ _ _ _ _))).mono (by linarith)
    rw [inpA _ _ (by simp) (by simp), inpA _ _ (by simp) (by simp), hi3, inpA _ _ (by simp) (by simp), hi1]
theorem EvOK.tl {a : Fm} {x : Tree} {l : List (Run A)} (ih : EvOK θ supp a x l) :
    EvOK θ supp (.tl a) x (l.map fun r => r.tick r.out.tl) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨o, a', rfl, hl, rfl⟩ := inv_tl hF
  have hC := Cc_ge (supp := supp)
  rw [tot_map]
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 3 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d3 rfl (by decide) rfl rfl ?_
  have hh2 : σ.heap ⊆ (nx θ σ1 (.inl .d3) 0 0 0).heap := fun _ hc => heap_nx σ1 _ _ _ _ (hh1 hc)
  refine ih (nx θ σ1 (.inl .d3) 0 0 0) ⟨ok1.nx _ _ _ _, rfl, ⟨a', h12.mono (heap_nx σ1 _ _ _ _), rfl⟩, ?_⟩ _
    (fun r => Bd (r.tick r.out.tl) + 2) _ ?_
  · change Rep _ (σ1.regs 3) x
    rw [h13]
    exact hx.mono hh2
  · intro r hr hb
    obtain ⟨k1, k2⟩ := h (r.tick r.out.tl) (List.mem_map.2 ⟨r, hr, rfl⟩) hb
    rw [cost_tick] at k2
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by linarith⟩
    have hfr : ((.TL, ![σ3.regs 2, σ1.regs 4, σ1.regs 0, σ1.regs 0]) : Rec Kd) ∈ σ3.heap := by
      rw [h32]
      exact hh3 (new_nx (θ := θ) σ1 (.inl .d3) 0 0 0)
    refine rstep ok3 hm3 hfr .rtl rfl rfl rfl ?_
    have ok4 := ok3.nx (θ := θ) (.inl .rtl) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)
    subst h31
    obtain ⟨p, q, s, hrec, hp, hq⟩ := (hv.mono (heap_nx (θ := θ) σ3 (.inl .rtl) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0))).load ok4
    generalize decide (r.out ≠ .nil) = b at hrec
    refine lstep ok4 (md := .T) rfl rfl hrec (.t b) (by cases b <;> rfl) (by simp) (by simp) rfl rfl ?_
    refine (k1 (nx θ (nx θ σ3 (.inl .rtl) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)) (.inl (.t b)) p q s) q
      (ok4.nx _ _ _ _) rfl rfl h14 (fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh3 (hh2 hc)))) ?_
      (hq.mono (heap_nx _ _ _ _ _))).mono (by linarith)
    rw [inpA _ _ (by simp) (by simp), inpA _ _ (by simp) (by simp), hi3, inpA _ _ (by simp) (by simp), hi1]
theorem EvOK.cons {a b : Fm} {x : Tree} {la lb : List (Run A)} (iha : EvOK θ supp a x la) (ihb : EvOK θ supp b x lb) :
    EvOK θ supp (.cons a b) x (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out)) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨o, a', rfl, hl, rfl, rfl⟩ := inv_cons hF
  have hC := Cc_ge (supp := supp)
  rw [tot_seq m la (fun _ => lb) fun r s => .cons r.out s.out]
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 4 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d4 rfl (by decide) rfl rfl ?_
  have ok2 := ok1.nx (θ := θ) (.inl .d4) 0 0 0
  obtain ⟨p, q, s, hrec, hp, hq⟩ := (h12.mono (heap_nx (θ := θ) σ1 (.inl .d4) 0 0 0)).load ok2
  generalize decide (a' ≠ .nil) = bt at hrec
  refine lstep ok2 (md := .K4) rfl rfl hrec (.k4 bt) (by cases bt <;> rfl) (by simp) (by simp) rfl rfl ?_
  set σ2 := nx θ σ1 (.inl .d4) 0 0 0 with hσ2
  have hh2 : σ.heap ⊆ (nx θ σ2 (.inl (.k4 bt)) p q s).heap := fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh1 hc))
  have hr2 : σ2.regs 2 = σ.regs 2 := h13
  have hr3 : σ2.regs 3 = σ.regs 3 := h14
  refine iha (nx θ σ2 (.inl (.k4 bt)) p q s) ⟨ok2.nx _ _ _ _, rfl, ⟨a'.hd, hp.mono (heap_nx _ _ _ _ _), rfl⟩, ?_⟩ _
    (fun r => B - Cc supp * r.cost - Cc supp + 2) _ ?_
  · change Rep _ (σ2.regs 2) x
    rw [hr2]
    exact hx.mono hh2
  · intro r hr hb
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by linarith⟩
    have hfr : ((.CO1, ![σ3.regs 2, q, σ2.regs 2, σ2.regs 3]) : Rec Kd) ∈ σ3.heap := by
      rw [h32]
      exact hh3 (new_nx (θ := θ) σ2 (.inl (.k4 bt)) p q s)
    refine rstep ok3 hm3 hfr .rco1 rfl rfl rfl ?_
    subst h31
    have ok4 := ok3.nx (θ := θ) (.inl .rco1) q (σ2.regs 2) (σ2.regs 3)
    set σ4 := nx θ σ3 (.inl .rco1) q (σ2.regs 2) (σ2.regs 3) with hσ4
    have hh4 : σ.heap ⊆ σ4.heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 (hh2 hc))
    refine (ihb σ4 ⟨ok4, rfl, ⟨a'.tl, ?_, rfl⟩, ?_⟩ (fun s => m ((r.seq s).tick (.cons r.out s.out)))
      (fun s => Bd ((r.seq s).tick (.cons r.out s.out)) + 1) (B - Cc supp * r.cost - Cc supp + 1) ?_).mono (by linarith)
    · change Rep σ4.heap q a'.tl
      exact ((hq.mono (heap_nx _ _ _ _ _)).mono hh3).mono (heap_nx _ _ _ _ _)
    · change Rep σ4.heap (σ2.regs 2) x
      rw [hr2]
      exact hx.mono hh4
    · intro s' hs' hb'
      obtain ⟨k1, k2⟩ := h ((r.seq s').tick (.cons r.out s'.out))
        (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨s', hs', rfl⟩⟩) (by simp [Run.tick, Run.seq, hb, hb'])
      rw [cost_tick, cost_seq] at k2
      refine ⟨fun σ5 v' ok5 hm5 h51 h52 hh5 hi5 hv' => ?_, by linarith⟩
      have hfr' : ((.CO2, ![σ5.regs 2, σ3.regs 1, σ2.regs 3, σ3.regs 0]) : Rec Kd) ∈ σ5.heap := by
        rw [h52]
        exact hh5 (new_nx (θ := θ) σ3 (.inl .rco1) q (σ2.regs 2) (σ2.regs 3))
      refine rstep ok5 hm5 hfr' .rco2 rfl rfl rfl ?_
      subst h51
      refine (k1 _ (σ5.n + 1) (ok5.nx _ _ _ _) rfl rfl hr3 (fun _ hc => heap_nx _ _ _ _ _ (hh5 (hh4 hc))) ?_ ?_).mono
        (by linarith)
      · rw [inpA _ _ (by simp) (by simp), hi5, inpA _ _ (by simp) (by simp), hi3, inpA _ _ (by simp) (by simp),
          inpA _ _ (by simp) (by simp), hi1]
      · refine ⟨σ3.regs 1, σ5.regs 1, σ5.regs 0, new_nx (θ := θ) σ5 (.inl .rco2) (σ3.regs 1) (σ2.regs 3) (σ3.regs 0), ?_, ?_⟩
        · exact ((hv.mono (heap_nx _ _ _ _ _)).mono hh5).mono (heap_nx _ _ _ _ _)
        · exact hv'.mono (heap_nx _ _ _ _ _)
theorem EvOK.ite {a b c : Fm} {x : Tree} {la : List (Run A)} {L : Run A → List (Run A)} (iha : EvOK θ supp a x la)
    (ihb : ∀ r ∈ la, r.out ≠ .nil → EvOK θ supp b x (L r)) (ihc : ∀ r ∈ la, r.out = .nil → EvOK θ supp c x (L r)) :
    EvOK θ supp (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c', hc, hF⟩, hx⟩ := hσ
  obtain ⟨o, a', rfl, hl, rfl, rfl, rfl⟩ := inv_ite hF
  have hC := Cc_ge (supp := supp)
  rw [tot_seq m la L fun r s => s.out]
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 5 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d5 rfl (by decide) rfl rfl ?_
  have ok2 := ok1.nx (θ := θ) (.inl .d5) 0 0 0
  obtain ⟨p, q, s, hrec, hp, hq⟩ := (h12.mono (heap_nx (θ := θ) σ1 (.inl .d5) 0 0 0)).load ok2
  generalize decide (a' ≠ .nil) = bt at hrec
  refine lstep ok2 (md := .K5) rfl rfl hrec (.k5 bt) (by cases bt <;> rfl) (by simp) (by simp) rfl rfl ?_
  set σ2 := nx θ σ1 (.inl .d5) 0 0 0 with hσ2
  have hh2 : σ.heap ⊆ (nx θ σ2 (.inl (.k5 bt)) p q s).heap := fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh1 hc))
  have hr2 : σ2.regs 2 = σ.regs 2 := h13
  have hr3 : σ2.regs 3 = σ.regs 3 := h14
  refine iha (nx θ σ2 (.inl (.k5 bt)) p q s) ⟨ok2.nx _ _ _ _, rfl, ⟨a'.hd, hp.mono (heap_nx _ _ _ _ _), rfl⟩, ?_⟩ _
    (fun r => B - Cc supp * r.cost - Cc supp + 3) _ ?_
  · change Rep _ (σ2.regs 2) x
    rw [hr2]
    exact hx.mono hh2
  · intro r hr hb
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by linarith⟩
    have hfr : ((.IT, ![σ3.regs 2, q, σ2.regs 2, σ2.regs 3]) : Rec Kd) ∈ σ3.heap := by
      rw [h32]
      exact hh3 (new_nx (θ := θ) σ2 (.inl (.k5 bt)) p q s)
    refine rstep ok3 hm3 hfr .rit rfl rfl rfl ?_
    subst h31
    have ok4 := ok3.nx (θ := θ) (.inl .rit) q (σ2.regs 2) (σ2.regs 3)
    have hv4 := hv.mono (heap_nx (θ := θ) σ3 (.inl .rit) q (σ2.regs 2) (σ2.regs 3))
    set σ4 := nx θ σ3 (.inl .rit) q (σ2.regs 2) (σ2.regs 3) with hσ4
    have hh4 : σ.heap ⊆ σ4.heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 (hh2 hc))
    have hq4 : Rep σ4.heap q a'.tl := ((hq.mono (heap_nx _ _ _ _ _)).mono hh3).mono (heap_nx _ _ _ _ _)
    have hi4 : σ4.inp = σ.inp := by
      rw [inpA _ _ (by simp) (by simp), hi3, inpA _ _ (by simp) (by simp), inpA _ _ (by simp) (by simp), hi1]
    obtain ⟨y1, y2, y3, hrec4, -, -⟩ := hv4.load ok4
    have hrec4' : ((kb (decide (r.out ≠ .nil)), ![σ4.regs 1, y1, y2, y3]) : Rec Kd) ∈ σ4.heap := hrec4
    have hks : ∀ s' ∈ L r, s'.bill = [] → KS θ supp σ.heap (σ.regs 3) σ.inp s'.out (m ((r.seq s').tick s'.out))
        (Bd ((r.seq s').tick s'.out)) ∧ Cc supp * s'.cost + Bd ((r.seq s').tick s'.out) ≤
          B - Cc supp * r.cost - Cc supp := by
      intro s' hs' hb'
      obtain ⟨k1, k2⟩ := h ((r.seq s').tick s'.out)
        (List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨s', hs', rfl⟩⟩) (by simp [Run.tick, Run.seq, hb, hb'])
      rw [cost_tick, cost_seq] at k2
      exact ⟨k1, by linarith⟩
    by_cases ho : r.out = .nil
    · have hkb : kb (decide (r.out ≠ .nil)) = .N := by simp [kb, ho]
      rw [hkb] at hrec4'
      refine lstep ok4 (md := .I) rfl rfl hrec4' .inn rfl (by simp) (by simp) rfl rfl ?_
      have ok5 := ok4.nx (θ := θ) (.inl .inn) y1 y2 y3
      have hq5 := hq4.mono (heap_nx (θ := θ) σ4 (.inl .inn) y1 y2 y3)
      set σ5 := nx θ σ4 (.inl .inn) y1 y2 y3 with hσ5
      obtain ⟨z1, z2, z3, hrec5, hz1, hz2⟩ := hq5.load ok5
      generalize decide (a'.tl ≠ .nil) = bu at hrec5
      have hrec5' : ((kb bu, ![σ5.regs 1, z1, z2, z3]) : Rec Kd) ∈ σ5.heap := hrec5
      refine lstep ok5 (md := .I2) rfl rfl hrec5' (.i2 bu) (by cases bu <;> rfl) (by simp) (by simp) rfl rfl ?_
      have hh6 : σ.heap ⊆ (nx θ σ5 (.inl (.i2 bu)) z1 z2 z3).heap :=
        fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh4 hc))
      refine (ihc r hr ho (nx θ σ5 (.inl (.i2 bu)) z1 z2 z3) ⟨ok5.nx _ _ _ _, rfl,
        ⟨a'.tl.tl, hz2.mono (heap_nx _ _ _ _ _), rfl⟩, ?_⟩ (fun s' => m ((r.seq s').tick s'.out))
        (fun s' => Bd ((r.seq s').tick s'.out)) (B - Cc supp * r.cost - Cc supp) ?_).mono (by linarith)
      · change Rep _ (σ2.regs 2) x
        rw [hr2]
        exact hx.mono hh6
      · intro s' hs' hb'
        obtain ⟨k1, k2⟩ := hks s' hs' hb'
        refine ⟨?_, k2⟩
        have e1 : (nx θ σ5 (.inl (.i2 bu)) z1 z2 z3).regs 3 = σ.regs 3 := hr3
        have e2 : (nx θ σ5 (.inl (.i2 bu)) z1 z2 z3).inp = σ.inp := by
          rw [inpA _ _ (by simp) (by simp), inpA _ _ (by simp) (by simp), hi4]
        rw [e1, e2]
        exact k1.heap hh6
    · have hkb : kb (decide (r.out ≠ .nil)) = .C := by simp [kb, ho]
      rw [hkb] at hrec4'
      refine lstep ok4 (md := .I) rfl rfl hrec4' .ic rfl (by simp) (by simp) rfl rfl ?_
      have ok5 := ok4.nx (θ := θ) (.inl .ic) y1 y2 y3
      have hq5 := hq4.mono (heap_nx (θ := θ) σ4 (.inl .ic) y1 y2 y3)
      set σ5 := nx θ σ4 (.inl .ic) y1 y2 y3 with hσ5
      obtain ⟨z1, z2, z3, hrec5, hz1, hz2⟩ := hq5.load ok5
      generalize decide (a'.tl ≠ .nil) = bu at hrec5
      have hrec5' : ((kb bu, ![σ5.regs 1, z1, z2, z3]) : Rec Kd) ∈ σ5.heap := hrec5
      refine lstep ok5 (md := .I1) rfl rfl hrec5' (.i1 bu) (by cases bu <;> rfl) (by simp) (by simp) rfl rfl ?_
      have hh6 : σ.heap ⊆ (nx θ σ5 (.inl (.i1 bu)) z1 z2 z3).heap :=
        fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh4 hc))
      refine (ihb r hr ho (nx θ σ5 (.inl (.i1 bu)) z1 z2 z3) ⟨ok5.nx _ _ _ _, rfl,
        ⟨a'.tl.hd, hz1.mono (heap_nx _ _ _ _ _), rfl⟩, ?_⟩ (fun s' => m ((r.seq s').tick s'.out))
        (fun s' => Bd ((r.seq s').tick s'.out)) (B - Cc supp * r.cost - Cc supp) ?_).mono (by linarith)
      · change Rep _ (σ2.regs 2) x
        rw [hr2]
        exact hx.mono hh6
      · intro s' hs' hb'
        obtain ⟨k1, k2⟩ := hks s' hs' hb'
        refine ⟨?_, k2⟩
        have e1 : (nx θ σ5 (.inl (.i1 bu)) z1 z2 z3).regs 3 = σ.regs 3 := hr3
        have e2 : (nx θ σ5 (.inl (.i1 bu)) z1 z2 z3).inp = σ.inp := by
          rw [inpA _ _ (by simp) (by simp), inpA _ _ (by simp) (by simp), hi4]
        rw [e1, e2]
        exact k1.heap hh6
end Nc.Uni
end
section
namespace Nc.Uni
open Finset NS1
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
theorem tot_seq3 (m : Run A → A) (la lb : List (Run A)) (L : Run A → Run A → List (Run A)) :
    tot m (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out) =
      tot (fun r => tot (fun s => tot (fun t => m (((r.seq s).seq t).tick t.out)) (L r s)) lb) la := by
  rw [tot_flatMap]
  unfold tot
  congr 1
  refine List.map_congr_left fun r _ => ?_
  have h1 := tot_flatMap m lb fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out
  unfold tot at h1
  rw [h1]
  by_cases hr : r.bill = []
  · rw [if_pos hr, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [List.map_map]
    by_cases hs : s.bill = []
    · rw [if_pos hs, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp, Run.tick, Run.seq, hr, hs, List.nil_append]
      split_ifs
      · ring
      · ring
    · rw [if_neg hs, mul_zero]
      refine List.sum_eq_zero fun y hy => ?_
      rw [List.mem_map] at hy
      obtain ⟨t, -, rfl⟩ := hy
      exact if_neg fun h => hs (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).2
  · rw [if_neg hr]
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.mem_map] at hy
    obtain ⟨s, -, rfl⟩ := hy
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.map_map, List.mem_map] at hy
    obtain ⟨t, -, rfl⟩ := hy
    exact if_neg fun h => hr (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1
theorem EvOK.run {a b : Fm} {x : Tree} {la lb : List (Run A)} {L : Run A → Run A → List (Run A)}
    (iha : EvOK θ supp a x la) (ihb : EvOK θ supp b x lb)
    (ihc : ∀ r ∈ la, ∀ s ∈ lb, EvOK θ supp (Fm.ofTree r.out) s.out (L r s)) :
    EvOK θ supp (.run a b) x (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t =>
      ((r.seq s).seq t).tick t.out) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨o, a', rfl, hl, rfl, rfl⟩ := inv_run hF
  have hC := Cc_ge (supp := supp)
  rw [tot_seq3]
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 6 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d6 rfl (by decide) rfl rfl ?_
  have ok2 := ok1.nx (θ := θ) (.inl .d6) 0 0 0
  obtain ⟨p, q, s, hrec, hp, hq⟩ := (h12.mono (heap_nx (θ := θ) σ1 (.inl .d6) 0 0 0)).load ok2
  generalize decide (a' ≠ .nil) = bt at hrec
  refine lstep ok2 (md := .K6) rfl rfl hrec (.k6 bt) (by cases bt <;> rfl) (by simp) (by simp) rfl rfl ?_
  set σ2 := nx θ σ1 (.inl .d6) 0 0 0 with hσ2
  have hh2 : σ.heap ⊆ (nx θ σ2 (.inl (.k6 bt)) p q s).heap := fun _ hc => heap_nx _ _ _ _ _ (heap_nx _ _ _ _ _ (hh1 hc))
  have hr2 : σ2.regs 2 = σ.regs 2 := h13
  have hr3 : σ2.regs 3 = σ.regs 3 := h14
  refine iha (nx θ σ2 (.inl (.k6 bt)) p q s) ⟨ok2.nx _ _ _ _, rfl, ⟨a'.hd, hp.mono (heap_nx _ _ _ _ _), rfl⟩, ?_⟩ _
    (fun r => B - Cc supp * r.cost - Cc supp + 2) _ ?_
  · change Rep _ (σ2.regs 2) x
    rw [hr2]
    exact hx.mono hh2
  · intro r hr hb
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by linarith⟩
    have hfr : ((.RU1, ![σ3.regs 2, q, σ2.regs 2, σ2.regs 3]) : Rec Kd) ∈ σ3.heap := by
      rw [h32]
      exact hh3 (new_nx (θ := θ) σ2 (.inl (.k6 bt)) p q s)
    refine rstep ok3 hm3 hfr .rru1 rfl rfl rfl ?_
    subst h31
    have ok4 := ok3.nx (θ := θ) (.inl .rru1) q (σ2.regs 2) (σ2.regs 3)
    set σ4 := nx θ σ3 (.inl .rru1) q (σ2.regs 2) (σ2.regs 3) with hσ4
    have hh4 : σ.heap ⊆ σ4.heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 (hh2 hc))
    refine (ihb σ4 ⟨ok4, rfl, ⟨a'.tl, ?_, rfl⟩, ?_⟩ (fun s => tot (fun t => m (((r.seq s).seq t).tick t.out)) (L r s))
      (fun s => B - Cc supp * r.cost - Cc supp * s.cost - Cc supp + 1) (B - Cc supp * r.cost - Cc supp + 1) ?_).mono
      (by linarith)
    · change Rep σ4.heap q a'.tl
      exact ((hq.mono (heap_nx _ _ _ _ _)).mono hh3).mono (heap_nx _ _ _ _ _)
    · change Rep σ4.heap (σ2.regs 2) x
      rw [hr2]
      exact hx.mono hh4
    · intro s' hs' hb'
      refine ⟨fun σ5 v' ok5 hm5 h51 h52 hh5 hi5 hv' => ?_, by linarith⟩
      have hfr' : ((.RU2, ![σ5.regs 2, σ3.regs 1, σ2.regs 3, σ3.regs 0]) : Rec Kd) ∈ σ5.heap := by
        rw [h52]
        exact hh5 (new_nx (θ := θ) σ3 (.inl .rru1) q (σ2.regs 2) (σ2.regs 3))
      refine rstep ok5 hm5 hfr' .rru2 rfl rfl rfl ?_
      subst h51
      have hh6 : σ.heap ⊆ (nx θ σ5 (.inl .rru2) (σ3.regs 1) (σ2.regs 3) (σ3.regs 0)).heap :=
        fun _ hc => heap_nx _ _ _ _ _ (hh5 (hh4 hc))
      refine (ihc r hr s' hs' (nx θ σ5 (.inl .rru2) (σ3.regs 1) (σ2.regs 3) (σ3.regs 0)) ⟨ok5.nx _ _ _ _, rfl,
        ⟨r.out, ?_, rfl⟩, hv'.mono (heap_nx _ _ _ _ _)⟩ (fun t => m (((r.seq s').seq t).tick t.out))
        (fun t => Bd (((r.seq s').seq t).tick t.out)) (B - Cc supp * r.cost - Cc supp * s'.cost - Cc supp) ?_).mono
        (by linarith)
      · exact ((hv.mono (heap_nx _ _ _ _ _)).mono hh5).mono (heap_nx _ _ _ _ _)
      · intro t ht hbt
        obtain ⟨k1, k2⟩ := h (((r.seq s').seq t).tick t.out)
          (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨s', hs', List.mem_map.2 ⟨t, ht, rfl⟩⟩⟩)
          (by simp [Run.tick, Run.seq, hb, hb', hbt])
        rw [cost_tick, cost_seq, cost_seq] at k2
        refine ⟨?_, by linarith⟩
        have e1 : (nx θ σ5 (.inl .rru2) (σ3.regs 1) (σ2.regs 3) (σ3.regs 0)).regs 3 = σ.regs 3 := hr3
        have e2 : (nx θ σ5 (.inl .rru2) (σ3.regs 1) (σ2.regs 3) (σ3.regs 0)).inp = σ.inp := by
          rw [inpA _ _ (by simp) (by simp), hi5, inpA _ _ (by simp) (by simp), hi3, inpA _ _ (by simp) (by simp),
            inpA _ _ (by simp) (by simp), hi1]
        rw [e1, e2]
        exact k1.heap hh6
theorem EvOK.guess (x : Tree) : EvOK θ supp .guess x [.det 1 .nil, .det 1 Tree.one] := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨hk0, hB0⟩ := h (.det 1 .nil) (by simp) rfl
  obtain ⟨hk1, hB1⟩ := h (.det 1 Tree.one) (by simp) rfl
  have ht : tot m [.det 1 .nil, .det 1 Tree.one] = 1 * m (.det 1 .nil) + 1 * m (.det 1 Tree.one) := by
    simp [tot, Run.det]
  rw [ht]
  have hC := Cc_ge (supp := supp)
  have hB0' : Cc supp + Bd (.det 1 .nil) ≤ B := by
    have : ((Run.det 1 .nil : Run A).cost : ℤ) = 1 := rfl
    rw [this] at hB0
    linarith
  have hB1' : Cc supp + Bd (.det 1 Tree.one) ≤ B := by
    have : ((Run.det 1 Tree.one : Run A).cost : ℤ) = 1 := rfl
    rw [this] at hB1
    linarith
  obtain ⟨o, a, rfl, hl⟩ := inv_guess hF
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 7 := by rw [hm1]; congr 1; exact Fin.ext hl
  have hrec : ((.N, ![σ1.regs (laM σ1.mode), 0, 0, 0]) : Rec Kd) ∈ σ1.heap := by
    rw [hm1']
    change ((.N, ![σ1.regs 1, 0, 0, 0]) : Rec Kd) ∈ σ1.heap
    rw [h11]
    exact ok1.nil
  have hz : σ1.mode ≠ (UM θ supp).mh := by
    rw [hm1']
    change Md.D 7 ≠ .Z
    simp
  have g0 := hk0 (nx θ σ1 (.inl (.d7 false)) 0 0 0) 0 (ok1.nx _ _ _ _) rfl ok1.r0 h14
    (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) ((inpA σ1 _ (by simp) (by simp) _ _ _).trans hi1) rfl
  have g1 := hk1 (nx θ σ1 (.inl (.d7 true)) 0 0 0) (σ1.n + 1) (ok1.nx _ _ _ _) rfl rfl h14
    (fun _ h => heap_nx σ1 _ _ _ _ (hh1 h)) ((inpA σ1 _ (by simp) (by simp) _ _ _).trans hi1)
    ⟨σ1.regs 0, σ1.regs 0, σ1.regs 0, new_nx (θ := θ) σ1 (.inl (.d7 true)) 0 0 0, ok1.r0, ok1.r0⟩
  have hfire : ∀ st' : (UM θ supp).Step, Mach.Fire σ1 st' ↔ st' = (.inl (.d7 false), envOf σ1 0 0 0) ∨
      st' = (.inl (.d7 true), envOf σ1 0 0 0) := by
    intro st'
    rw [fire_iff ok1 hrec, hm1']
    constructor
    · rintro ⟨h1, h2, -, h4⟩
      have h5 : ∃ b, st'.1 = .inl (.d7 b) := by
        by_contra hne
        have hsp : ¬ Sp st'.1 := by
          rintro (e | e | e)
          · rw [e] at h1; exact absurd h1 (by simp [rule, ruleA, rl])
          · rw [e] at h1; exact absurd h1 (by simp [rule, ruleA, rl])
          · exact hne e
        have h6 := nextR_of (θ := θ) st'.1 hsp
        rw [h1, h2] at h6
        exact absurd h6 (by simp [nextR])
      obtain ⟨b, hb⟩ := h5
      cases b
      · exact Or.inl (Prod.ext hb h4)
      · exact Or.inr (Prod.ext hb h4)
    · rintro (rfl | rfl)
      · exact ⟨rfl, rfl, List.nil_prefix, rfl⟩
      · exact ⟨rfl, rfl, List.nil_prefix, rfl⟩
  have h9 := Mach.SumTo.two hz _ _ (fun e => by
    have h8 : (Sum.inl (Ra.d7 false) : Ru supp) = Sum.inl (Ra.d7 true) := congrArg Prod.fst e
    exact absurd h8 (by simp)) hfire (g0.mono (B' := B - 12) (by linarith)) (g1.mono (B' := B - 12) (by linarith))
  exact h9.mono (by omega)
theorem EvOK.mul {a : Fm} {x : Tree} {l : List (Run A)} :
    EvOK θ supp (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  have ht : tot m (l.map fun r => (⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩ : Run A)) = 0 := by
    unfold tot
    refine List.sum_eq_zero fun y hy => ?_
    rw [List.map_map, List.mem_map] at hy
    obtain ⟨r, -, rfl⟩ := hy
    simp
  rw [ht]
  obtain ⟨o, a', rfl, hl⟩ := inv_mul hF
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 10 := by rw [hm1]; congr 1; exact Fin.ext hl
  have hrec : ((.N, ![σ1.regs (laM σ1.mode), 0, 0, 0]) : Rec Kd) ∈ σ1.heap := by
    rw [hm1']
    change ((.N, ![σ1.regs 1, 0, 0, 0]) : Rec Kd) ∈ σ1.heap
    rw [h11]
    exact ok1.nil
  exact sumTo_stuck ok1 hrec (by rw [hm1']; rfl) (by rw [hm1']; simp) (by
      rw [hm1']
      rintro ⟨h, -⟩
      injection h with h
      exact absurd h (by decide)) (by rw [hm1']; simp) _
theorem EvOK.theta (hθ : ∀ q, q ∉ supp → θ q = 0) {a : Fm} {x : Tree} {l : List (Run A)} (ih : EvOK θ supp a x l) :
    EvOK θ supp (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩) := by
  intro σ hσ m Bd B h
  obtain ⟨ok, hm, ⟨c, hc, hF⟩, hx⟩ := hσ
  obtain ⟨o, a', rfl, hl, rfl⟩ := inv_theta hF
  have hC := Cc_ge (supp := supp)
  let f : Run A → Run A := fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩
  have ht : tot m (l.map f) = tot (fun r => θ r.out.path * m (f r)) l := by
    unfold tot
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp, f]
    split_ifs
    · ring
    · rfl
  change Mach.SumTo (UM θ supp) σ (tot m (l.map f)) B
  rw [ht]
  refine (toOp (B := B - 11) ok hm hc (by omega) fun σ1 ok1 hm1 h11 h12 h13 h14 hh1 hi1 => ?_).mono (by omega)
  have hm1' : σ1.mode = .D 9 := by rw [hm1]; congr 1; exact Fin.ext hl
  refine dstep ok1 hm1' h11 .d9 rfl (by decide) rfl rfl ?_
  have hh2 : σ.heap ⊆ (nx θ σ1 (.inl .d9) 0 0 0).heap := fun _ hc => heap_nx σ1 _ _ _ _ (hh1 hc)
  refine ih (nx θ σ1 (.inl .d9) 0 0 0) ⟨ok1.nx _ _ _ _, rfl, ⟨a', h12.mono (heap_nx σ1 _ _ _ _), rfl⟩, ?_⟩ _
    (fun r => Bd (f r) + 2 + 2 * (Lm supp : ℤ)) _ ?_
  · change Rep _ (σ1.regs 3) x
    rw [h13]
    exact hx.mono hh2
  · intro r hr hb
    obtain ⟨k1, k2⟩ := h (f r) (List.mem_map.2 ⟨r, hr, rfl⟩) hb
    have hcost : ((f r).cost : ℤ) = r.cost + 1 := by simp [f]
    rw [hcost] at k2
    refine ⟨fun σ3 v ok3 hm3 h31 h32 hh3 hi3 hv => ?_, by unfold Cc at *; linarith⟩
    have hfr : ((.TH, ![σ3.regs (laM σ3.mode), σ1.regs 4, σ1.regs 0, σ1.regs 0]) : Rec Kd) ∈ σ3.heap := by
      rw [hm3]
      change ((.TH, ![σ3.regs 2, σ1.regs 4, σ1.regs 0, σ1.regs 0]) : Rec Kd) ∈ σ3.heap
      rw [h32]
      exact hh3 (new_nx (θ := θ) σ1 (.inl .d9) 0 0 0)
    by_cases hp : ([] : List Bool) ∈ pre supp
    · have ok4 := ok3.nx (θ := θ) (.inr (.inl ⟨(), hp⟩)) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)
      have h4 := readName (θ := θ) hθ (S := m (f r)) (B := Bd (f r)) r.out ⟨[], hp⟩
        (nx θ σ3 (.inr (.inl ⟨(), hp⟩)) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)) ok4 rfl ?_ ?_
      · have h5 := sumTo_rule ok3 hfr (.inr (.inl ⟨(), hp⟩)) (by rw [hm3]; exact dif_pos hp) (by rw [hm3]; simp)
          (by rw [hm3]; simp) (by rw [hm3]; rfl) rfl h4
        have hw : (rule θ supp (.inr (.inl ⟨(), hp⟩))).wt = 1 := rfl
        rw [hw, one_mul] at h5
        refine h5.mono ?_
        simp only [List.length_nil, Nat.sub_zero]
        linarith
      · change Rep _ (σ3.regs 1) r.out
        rw [h31]
        exact hv.mono (heap_nx _ _ _ _ _)
      · have e1 : (nx θ σ3 (.inr (.inl ⟨(), hp⟩)) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)).regs 2 = σ.regs 3 := h14
        have e2 : (nx θ σ3 (.inr (.inl ⟨(), hp⟩)) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)).inp = σ.inp := by
          have e3 : (nx θ σ3 (.inr (.inl ⟨(), hp⟩)) (σ1.regs 4) (σ1.regs 0) (σ1.regs 0)).inp = σ3.inp := rfl
          rw [e3, hi3, inpA _ _ (by simp) (by simp), hi1]
        rw [e1, e2]
        exact k1.heap fun _ hc => heap_nx _ _ _ _ _ (hh3 (hh2 hc))
    · have hz : θ r.out.path = 0 := by
        have := not_pre hp hθ r.out.path
        simpa using this
      rw [hz, zero_mul]
      exact sumTo_stuck ok3 hfr (by rw [hm3]; exact dif_neg hp) (by rw [hm3]; simp) (by rw [hm3]; simp)
        (by rw [hm3]; simp) _
theorem evOK (hθ : ∀ q, q ∉ supp → θ q = 0) {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) : EvOK θ supp F x l := by
  induction h with
  | quote c x => exact EvOK.quote c x
  | id x => exact EvOK.id x
  | hd _ ih => exact EvOK.hd ih
  | tl _ ih => exact EvOK.tl ih
  | cons _ _ iha ihb => exact EvOK.cons iha ihb
  | ite _ _ _ iha ihb ihc => exact EvOK.ite iha ihb ihc
  | run _ _ _ iha ihb ih => exact EvOK.run iha ihb ih
  | guess x => exact EvOK.guess x
  | fail x => exact EvOK.fail x
  | theta _ ih => exact EvOK.theta hθ ih
  | mul _ _ => exact EvOK.mul
end Nc.Uni
end
section
namespace Nc.Uni
open Finset NS1
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
def word : Tree → List Bool
  | .nil => [false]
  | .cons a b => true :: (word a ++ word b)
def PKS (θ : List Bool → A) (supp : Finset (List Bool)) (H : List (Rec Kd)) (k : ℕ) (inp : List Bool) (o : Tree) (S : A)
    (B : ℤ) : Prop :=
  ∀ (σ : St supp) (v : ℕ), OKs σ → σ.mode = .PR → σ.regs 1 = v → σ.regs 2 = k → H ⊆ σ.heap → σ.inp = inp →
    Rep σ.heap v o → Mach.SumTo (UM θ supp) σ S B
theorem pstep {σ : St supp} (hσ : OKs σ) (hm : σ.mode = .PR) {κ : Kd} {p q s : ℕ}
    (hrec : ((κ, ![σ.regs 2, p, q, s]) : Rec Kd) ∈ σ.heap) (r : Ra) (hr : nextR supp .PR κ = some (.inl r))
    (hs : (ruleA r : RD A (Nm supp)).src = .PR) (hk : (ruleA r : RD A (Nm supp)).lk = κ) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl r) p q s) S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  have hrec' : ((κ, ![σ.regs (laM σ.mode), p, q, s]) : Rec Kd) ∈ σ.heap := by
    rw [hm]
    exact hrec
  exact (sumTo_ruleA hσ hrec' r (by rw [hm]; exact hr) (by rw [hm]; simp) (by rw [hm]; simp) (by rw [hm]; exact hs) hk
    h).mono (by omega)
theorem bstep {σ : St supp} (hσ : OKs σ) (hm : σ.mode = .P) (b : Bool) {rest : List Bool} (hi : σ.inp = b :: rest) {S : A}
    {B : ℤ} (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl (if b then .pr1 else .pr0)) 0 0 0) S (B - 1)) :
    Mach.SumTo (UM θ supp) σ S B := by
  have hrec : ((.N, ![σ.regs (laM σ.mode), 0, 0, 0]) : Rec Kd) ∈ σ.heap := by
    rw [hm]
    change ((.N, ![σ.regs 0, 0, 0, 0]) : Rec Kd) ∈ σ.heap
    rw [hσ.r0]
    exact hσ.nil
  have hz : σ.mode ≠ (UM θ supp).mh := by
    rw [hm]
    change Md.P ≠ .Z
    simp
  have hfire : ∀ st' : (UM θ supp).Step, Mach.Fire σ st' ↔ st' = (.inl (if b then .pr1 else .pr0), envOf σ 0 0 0) := by
    intro st'
    rw [fire_iff hσ hrec, hm, hi]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine Prod.ext ?_ h4
      have hsp : Sp st'.1 := by
        by_contra hsp
        have h6 := nextR_of (θ := θ) st'.1 hsp
        rw [h1, h2] at h6
        exact absurd h6 (by simp [nextR])
      rcases hsp with e | e | ⟨c, e⟩
      · rw [e] at h3
        cases b
        · exact e
        · exfalso
          simp [rule, ruleA, rl] at h3
      · rw [e] at h3
        cases b
        · exfalso
          simp [rule, ruleA, rl] at h3
        · exact e
      · exfalso
        rw [e] at h1
        cases c
        · exact absurd h1 (by simp [rule, ruleA, rl])
        · exact absurd h1 (by simp [rule, ruleA, rl])
    · rintro rfl
      cases b
      · refine ⟨rfl, rfl, ?_, rfl⟩
        simp [rule, ruleA, rl]
      · refine ⟨rfl, rfl, ?_, rfl⟩
        simp [rule, ruleA, rl]
  have h9 := Mach.SumTo.one hz _ hfire h
  have hw : (UM θ supp).wt (.inl (if b then .pr1 else .pr0)) = 1 := wtA _
  rw [hw, one_mul] at h9
  exact h9.mono (by omega)
theorem parse {S : A} (a : Tree) : ∀ (B : ℤ) (σ : St supp) (k : ℕ) (rest : List Bool), OKs σ → σ.mode = .P → σ.regs 1 = k →
    σ.inp = word a ++ rest → PKS θ supp σ.heap k rest a S B → Mach.SumTo (UM θ supp) σ S (B + 3 * a.size) := by
  induction a with
  | nil =>
    intro B σ k rest hσ hm h1 hi hk
    refine bstep hσ hm false (rest := rest) hi ?_
    refine (hk (nx θ σ (.inl .pr0) 0 0 0) 0 (hσ.nx _ _ _ _) rfl hσ.r0 h1 (heap_nx _ _ _ _ _) ?_ rfl).mono ?_
    · rw [inp_nx, hi]
      rfl
    · simp only [Tree.size]
      push_cast
      linarith
  | cons a b iha ihb =>
    intro B σ k rest hσ hm h1 hi hk
    have hi' : σ.inp = true :: (word a ++ (word b ++ rest)) := by
      rw [hi]
      simp [word]
    refine bstep hσ hm true hi' ?_
    have ok1 := hσ.nx (θ := θ) (.inl .pr1) 0 0 0
    refine (iha (B + 3 * b.size + 2) (nx θ σ (.inl .pr1) 0 0 0) (σ.n + 1) (word b ++ rest) ok1 rfl rfl ?_ ?_).mono ?_
    · rw [inp_nx, hi']
      rfl
    · intro σ2 v ok2 hm2 h21 h22 hh2 hi2 hv
      have hfr : ((.PA, ![σ2.regs 2, σ.regs 1, σ.regs 0, σ.regs 0]) : Rec Kd) ∈ σ2.heap := by
        rw [h22]
        exact hh2 (new_nx (θ := θ) σ (.inl .pr1) 0 0 0)
      refine pstep ok2 hm2 hfr .pa rfl rfl rfl ?_
      subst h21
      have ok3 := ok2.nx (θ := θ) (.inl .pa) (σ.regs 1) (σ.regs 0) (σ.regs 0)
      refine (ihb (B + 1) (nx θ σ2 (.inl .pa) (σ.regs 1) (σ.regs 0) (σ.regs 0)) (σ2.n + 1) rest ok3 rfl rfl ?_ ?_).mono
        (by linarith)
      · rw [inpA _ _ (by simp) (by simp), hi2]
      · intro σ4 v' ok4 hm4 h41 h42 hh4 hi4 hv'
        have hfr' : ((.PB, ![σ4.regs 2, σ2.regs 1, σ.regs 1, σ2.regs 0]) : Rec Kd) ∈ σ4.heap := by
          rw [h42]
          exact hh4 (new_nx (θ := θ) σ2 (.inl .pa) (σ.regs 1) (σ.regs 0) (σ.regs 0))
        refine pstep ok4 hm4 hfr' .pb rfl rfl rfl ?_
        subst h41
        refine (hk (nx θ σ4 (.inl .pb) (σ2.regs 1) (σ.regs 1) (σ2.regs 0)) (σ4.n + 1) (ok4.nx _ _ _ _) rfl rfl h1
          (fun _ hc => heap_nx _ _ _ _ _ (hh4 (heap_nx _ _ _ _ _ (hh2 (heap_nx _ _ _ _ _ hc))))) ?_ ?_).mono (by linarith)
        · rw [inpA _ _ (by simp) (by simp), hi4]
        · refine ⟨σ2.regs 1, σ4.regs 1, σ4.regs 0, new_nx (θ := θ) σ4 (.inl .pb) (σ2.regs 1) (σ.regs 1) (σ2.regs 0), ?_, ?_⟩
          · exact ((hv.mono (heap_nx _ _ _ _ _)).mono hh4).mono (heap_nx _ _ _ _ _)
          · exact hv'.mono (heap_nx _ _ _ _ _)
    · simp only [Tree.size]
      push_cast
      linarith
variable (supp) in
def σ0 (z : Tree) : St supp := ⟨.S0, fun _ => 0, [(.N, ![0, 0, 0, 0])], 0, word z⟩
theorem ok_σ0 (z : Tree) : OKs (σ0 supp z) := by
  refine ⟨by simp [σ0], ?_, ?_, rfl⟩
  · intro c hc
    simp only [σ0, List.mem_singleton] at hc
    subst hc
    exact le_rfl
  · intro c hc c' hc' _
    simp only [σ0, List.mem_singleton] at hc hc'
    rw [hc, hc']
theorem closed_σ0 (z : Tree) : Mach.Closed (σ0 supp z) := by
  refine ⟨?_, ?_, fun _ => le_rfl⟩
  · intro c hc i
    simp only [σ0, List.mem_singleton] at hc
    subst hc
    fin_cases i <;> exact le_rfl
  · intro j hj
    have : j = 0 := Nat.le_zero.1 hj
    subst this
    exact ⟨(.N, ![0, 0, 0, 0]), by simp [σ0], rfl⟩
theorem zstep {σ : St supp} (hσ : OKs σ) {md : Md (Nm supp)} (hm : σ.mode = md) (hla : laM md = 0) (r : Ra)
    (hr : nextR supp md .N = some (.inl r)) (hP : md ≠ .P) (hD : md ≠ .D 7) (hs : (ruleA r : RD A (Nm supp)).src = md)
    (hk : (ruleA r : RD A (Nm supp)).lk = .N) {S : A} {B : ℤ}
    (h : Mach.SumTo (UM θ supp) (nx θ σ (.inl r) 0 0 0) S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  have hrec' : ((.N, ![σ.regs (laM σ.mode), 0, 0, 0]) : Rec Kd) ∈ σ.heap := by
    rw [hm, hla, hσ.r0]
    exact hσ.nil
  exact (sumTo_ruleA hσ hrec' r (by rw [hm]; exact hr) (by rw [hm]; exact hP) (by rw [hm]; exact fun e => hD e.1)
    (by rw [hm]; exact hs) hk h).mono (by omega)
theorem KS_halt {H : List (Rec Kd)} {k : ℕ} (hk : ((.HT, ![k, 0, 0, 0]) : Rec Kd) ∈ H) (o : Tree) :
    KS θ supp H k [] o 1 1 := by
  intro σ v ok hm h1 h2 hh hi hv
  have hht : ((.HT, ![σ.regs 2, 0, 0, 0]) : Rec Kd) ∈ σ.heap := by
    rw [h2]
    exact hh hk
  refine rstep ok hm hht .rht rfl rfl rfl ?_
  refine (Mach.SumTo.halt (P := UM θ supp) rfl ?_ (fun r => src_ne r)).mono (by norm_num)
  rw [inpA _ _ (by simp) (by simp), hi]
theorem pv_eq {τ : ℕ} {z : Tree} (h : Plain θ τ z) : pv θ z = tot (fun _ => 1) (evl θ (Fm.ofTree z.hd) z.tl) := by
  unfold pv tot pval
  congr 1
  refine List.map_congr_left fun r hr => ?_
  rw [if_pos (h.2 r hr).1, mul_one]
theorem PKS_eval (hθ : ∀ q, q ∉ supp → θ q = 0) {τ : ℕ} {z : Tree} (h : Plain θ τ z) {H : List (Rec Kd)} {k j s0 s1 : ℕ}
    (hj : ((.PE, ![j, k, s0, s1]) : Rec Kd) ∈ H) (hk : ((.HT, ![k, 0, 0, 0]) : Rec Kd) ∈ H) :
    PKS θ supp H j [] z (pv θ z) (Cc supp * τ + 3) := by
  intro σ3 v ok3 hm3 h31 h32 hh3 hi3 hv
  have hev := evOK (supp := supp) hθ h.1.ev
  have hfr : ((.PE, ![σ3.regs 2, k, s0, s1]) : Rec Kd) ∈ σ3.heap := by
    rw [h32]
    exact hh3 hj
  refine pstep ok3 hm3 hfr .pe rfl rfl rfl ?_
  subst h31
  have ok4 := ok3.nx (θ := θ) (.inl .pe) k s0 s1
  obtain ⟨p, q, s, hrec, hp', hq'⟩ := (hv.mono (heap_nx (θ := θ) σ3 (.inl .pe) k s0 s1)).load ok4
  have hi4 : (nx θ σ3 (.inl .pe) k s0 s1).inp = [] := (inpA _ _ (by simp) (by simp) _ _ _).trans hi3
  have hh4 : H ⊆ (nx θ σ3 (.inl .pe) k s0 s1).heap := fun _ hc => heap_nx _ _ _ _ _ (hh3 hc)
  have hr4 : (nx θ σ3 (.inl .pe) k s0 s1).regs 2 = k := rfl
  have hrec4 : ((kb (decide (z ≠ .nil)), ![(nx θ σ3 (.inl .pe) k s0 s1).regs 1, p, q, s]) : Rec Kd) ∈
    (nx θ σ3 (.inl .pe) k s0 s1).heap := hrec
  have hm4 : (nx θ σ3 (.inl .pe) k s0 s1).mode = .S2 := rfl
  generalize nx θ σ3 (.inl .pe) k s0 s1 = σ4 at *
  generalize decide (z ≠ .nil) = b at hrec4
  refine lstep ok4 hm4 rfl hrec4 (.s2 b) (by cases b <;> rfl) (by simp) (by simp) rfl rfl ?_
  rw [pv_eq h]
  refine (hev (nx θ σ4 (.inl (.s2 b)) p q s) ⟨ok4.nx _ _ _ _, rfl, ⟨z.hd, hp'.mono (heap_nx _ _ _ _ _), rfl⟩,
    hq'.mono (heap_nx _ _ _ _ _)⟩ (fun _ => 1) (fun _ => 1) (Cc supp * τ + 1) ?_).mono (by linarith)
  intro r hr hb
  refine ⟨?_, ?_⟩
  · have e1 : (nx θ σ4 (.inl (.s2 b)) p q s).regs 3 = k := hr4
    have e2 : (nx θ σ4 (.inl (.s2 b)) p q s).inp = [] := (inpA _ _ (by simp) (by simp) _ _ _).trans hi4
    rw [e1, e2]
    exact KS_halt (heap_nx _ _ _ _ _ (hh4 hk)) _
  · have hC := Cc_ge (supp := supp)
    have h9 : (r.cost : ℤ) ≤ τ := by exact_mod_cast (h.2 r hr).2
    have h10 : Cc supp * r.cost ≤ Cc supp * τ := mul_le_mul_of_nonneg_left h9 (by linarith)
    linarith
theorem start0 {σ : St supp} (ok : OKs σ) (hm : σ.mode = .S0) {S : A} {B : ℤ}
    (h : ∀ (σ' : St supp) (j : ℕ), OKs σ' → σ'.mode = .S1 → σ'.regs 1 = j → ((.HT, ![j, 0, 0, 0]) : Rec Kd) ∈ σ'.heap →
      σ'.inp = σ.inp → Mach.SumTo (UM θ supp) σ' S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  refine zstep ok hm rfl .s0 rfl (by simp) (by simp) rfl rfl ?_
  refine h (nx θ σ (.inl .s0) 0 0 0) (σ.n + 1) (ok.nx _ _ _ _) rfl rfl ?_ (inpA _ _ (by simp) (by simp) _ _ _)
  have h1 : ((.HT, ![σ.n + 1, σ.regs 0, σ.regs 0, σ.regs 0]) : Rec Kd) ∈ (nx θ σ (.inl .s0) 0 0 0).heap :=
    new_nx (θ := θ) σ (.inl .s0) 0 0 0
  rw [ok.r0] at h1
  exact h1
theorem start1 {σ : St supp} (ok : OKs σ) (hm : σ.mode = .S1) {S : A} {B : ℤ}
    (h : ∀ (σ' : St supp) (j s0 s1 : ℕ), OKs σ' → σ'.mode = .P → σ'.regs 1 = j →
      ((.PE, ![j, σ.regs 1, s0, s1]) : Rec Kd) ∈ σ'.heap → σ.heap ⊆ σ'.heap →
      σ'.inp = σ.inp → Mach.SumTo (UM θ supp) σ' S (B - 1)) : Mach.SumTo (UM θ supp) σ S B := by
  refine zstep ok hm rfl .s1 rfl (by simp) (by simp) rfl rfl ?_
  exact h (nx θ σ (.inl .s1) 0 0 0) (σ.n + 1) (σ.regs 0) (σ.regs 0) (ok.nx _ _ _ _) rfl rfl
    (new_nx (θ := θ) σ (.inl .s1) 0 0 0) (heap_nx _ _ _ _ _) (inpA _ _ (by simp) (by simp) _ _ _)
theorem start (hθ : ∀ q, q ∉ supp → θ q = 0) {τ : ℕ} {z : Tree} (h : Plain θ τ z) {σ : St supp} (ok : OKs σ)
    (hm : σ.mode = .S0) (hi : σ.inp = word z) :
    Mach.SumTo (UM θ supp) σ (pv θ z) (3 * z.size + Cc supp * τ + 10) := by
  refine start0 ok hm fun σ1 j ok1 hm1 hr1 hht hi1 => ?_
  refine start1 ok1 hm1 fun σ2 k s0 s1 ok2 hm2 hr2 hpe hh2 hi2 => ?_
  rw [hr1] at hpe
  refine (parse z (Cc supp * τ + 3) σ2 k [] ok2 hm2 hr2 (by rw [hi2, hi1, hi, List.append_nil])
    (PKS_eval hθ h hpe (hh2 hht))).mono (by linarith)
theorem sum_machine (hθ : ∀ q, q ∉ supp → θ q = 0) {τ : ℕ} {z : Tree} (h : Plain θ τ z) :
    Mach.SumTo (UM θ supp) (σ0 supp z) (pv θ z) (3 * z.size + Cc supp * τ + 10) :=
  start hθ h (ok_σ0 z) rfl rfl
end Nc.Uni
end
section
namespace Nc
open Finset
variable {F : Type*} [CommRing F]
section Idle
variable {Ω : Type*}
def Series.idle (P : Series F Ω) : Series F (Option Ω) := Series.mul
  (fun o => if o.all Option.isSome then P o.reduceOption else 0) (fun o => if o.all Option.isNone then 1 else 0)
theorem RatLe.idle {n : ℕ} {P : Series F Ω} (hP : RatLe n P) : RatLe (n + 1) (Series.idle P) := by
  refine RatLe.mul ?_ ?_
  · obtain ⟨Q, _, r, hn, rfl⟩ := hP
    refine ⟨Q, inferInstance, ⟨r.lam, fun a => a.elim 0 r.mu, r.gam⟩, hn, ?_⟩
    have key : ∀ o : List (Option Ω), (⟨r.lam, fun a => a.elim 0 r.mu, r.gam⟩ : Rep F (Option Ω) Q).tail o =
        if o.all Option.isSome then r.tail o.reduceOption else 0 := by
      intro o
      induction o with
      | nil => rfl
      | cons a o ih =>
        rw [Rep.tail, ih]
        cases a with
        | none => simp
        | some a =>
          by_cases h : o.all Option.isSome
          · simp only [h, if_true, List.all_cons, Option.isSome_some, Bool.true_and,
              List.reduceOption_cons_of_some, Option.elim]
            rfl
          · simp [h]
    funext o
    rw [Rep.series, key]
    by_cases h : o.all Option.isSome
    · simp only [h, if_true]; rfl
    · simp [h]
  · refine ⟨Unit, inferInstance, ⟨1, fun a => a.elim 1 fun _ => 0, 1⟩, by simp, ?_⟩
    have key : ∀ o : List (Option Ω), (⟨1, fun a => a.elim 1 fun _ => 0, 1⟩ : Rep F (Option Ω) Unit).tail o =
        if o.all Option.isNone then 1 else 0 := by
      intro o
      induction o with
      | nil => rfl
      | cons a o ih =>
        rw [Rep.tail, ih]
        cases a with
        | none => simp
        | some a => simp
    funext o
    rw [Rep.series, key]
    by_cases h : o.all Option.isNone <;> simp [h]
theorem idle_apply (P : Series F Ω) (w : List Ω) (j : ℕ) :
    Series.idle P (w.map some ++ List.replicate j none) = P w := by
  rw [Series.idle, Series.mul, Finset.sum_eq_single w.length]
  · rw [List.take_left' (by simp), List.drop_left' (by simp)]
    simp [List.reduceOption]
  · intro k hk hne
    rw [mem_range, List.length_append, List.length_map, List.length_replicate] at hk
    rcases lt_or_gt_of_ne hne with h | h
    · have hmem : some w[k] ∈ (w.map some ++ List.replicate j none).drop k := by
        rw [List.drop_append_of_le_length (by simp; omega), List.mem_append, ← List.map_drop]
        left
        rw [List.mem_map]
        refine ⟨w[k], ?_, rfl⟩
        rw [List.drop_eq_getElem_cons h]
        exact List.mem_cons_self
      have : ¬ ((w.map some ++ List.replicate j none).drop k).all Option.isNone = true := by
        intro hall
        have := List.all_eq_true.1 hall _ hmem
        simp at this
      rw [if_neg this, mul_zero]
    · have hmem : none ∈ (w.map some ++ List.replicate j none).take k := by
        rw [List.take_append, List.mem_append]
        right
        rw [List.length_map, List.take_replicate, List.mem_replicate]
        exact ⟨by omega, rfl⟩
      have : ¬ ((w.map some ++ List.replicate j none).take k).all Option.isSome = true := by
        intro hall
        have := List.all_eq_true.1 hall _ hmem
        simp at this
      rw [if_neg this, zero_mul]
  · intro h
    exfalso
    apply h
    rw [mem_range, List.length_append, List.length_map]
    omega
theorem idle_ne_zero (P : Series F Ω) (o : List (Option Ω)) (h : Series.idle P o ≠ 0) :
    ∃ (w : List Ω) (j : ℕ), o = w.map some ++ List.replicate j none := by
  unfold Series.idle Series.mul at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  beta_reduce at hk
  have h1 : (o.take k).all Option.isSome = true := by
    by_contra hn
    rw [if_neg hn, zero_mul] at hk
    exact hk rfl
  have h2 : (o.drop k).all Option.isNone = true := by
    by_contra hn
    rw [if_neg hn, mul_zero] at hk
    exact hk rfl
  refine ⟨(o.take k).reduceOption, (o.drop k).length, ?_⟩
  have e1 : ∀ l : List (Option Ω), l.all Option.isSome = true → l.reduceOption.map some = l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      cases a with
      | none => simp at hl
      | some a =>
        simp only [List.all_cons, Option.isSome_some, Bool.true_and] at hl
        rw [List.reduceOption_cons_of_some, List.map_cons, ih hl]
  have e2 : ∀ l : List (Option Ω), l.all Option.isNone = true → List.replicate l.length none = l := by
    intro l hl
    symm
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun a ha => ?_⟩
    have := List.all_eq_true.1 hl a ha
    simpa using this
  rw [e1 _ h1, e2 _ h2, List.take_append_drop]
end Idle
variable {Γ S J : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J]
def chSumEquiv (S J : Type*) : Ch S J ≃ (S × Bool) ⊕ J where
  toFun z := match z with
    | .tp s b => Sum.inl (s, b)
    | .inp j => Sum.inr j
  invFun x := match x with
    | Sum.inl (s, b) => .tp s b
    | Sum.inr j => .inp j
  left_inv z := by cases z <;> rfl
  right_inv x := by rcases x with ⟨s, b⟩ | j <;> rfl
theorem sum_length_tup (W : S → List Γ) (u : J → List Γ) :
    ∑ z, (tup W u z).length = 2 * ∑ s, (W s).length + ∑ j, (u j).length := by
  rw [Fintype.sum_equiv (chSumEquiv S J) _ (Sum.elim (fun x : S × Bool => (W x.1).length)
    fun j => (u j).length)]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum]
    simp [two_mul]
  · intro z
    cases z <;> rfl
theorem ofFn_getElem? {Ω : Type*} (w : List Ω) (t : ℕ) (h : w.length ≤ t) :
    List.ofFn (fun k : Fin t => w[(k : ℕ)]?) = w.map some ++ List.replicate (t - w.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    rw [List.getElem_ofFn]
    by_cases hk : k < w.length
    · rw [List.getElem_append_left (by simpa using hk)]
      simp [hk]
    · rw [List.getElem_append_right (by simpa using hk)]
      simp; omega
theorem emit_idle (w : List (Ch S J × Γ)) (j : ℕ) :
    emit (w.map some ++ List.replicate j none) = proj w := by
  have : (w.map some ++ List.replicate j none).reduceOption = w := by
    rw [List.reduceOption_append]
    simp [List.reduceOption]
  rw [emit, this]
theorem exists_run {n : ℕ} {P : Series F (Ch S J × Γ)} (hP : RatLe n P) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Letter S J Γ → Matrix Q Q F) (i e : Q),
      Fintype.card Q ≤ n + 3 ∧ ∀ t, 1 ≤ t → ∀ u : J → List Γ, runVal mu i e t u =
        ∑ W ∈ (contents S Γ t).filter (fun W => 2 * ∑ s, (W s).length + ∑ j, (u j).length ≤ t),
          hat P (tup W u) := by
  obtain ⟨Q, i1, i2, mu, i, e, hcard, hmu⟩ := hP.idle.normal
  refine ⟨Q, i1, i2, mu, i, e, hcard, fun t ht u => ?_⟩
  have hne : ∀ o : Fin t → Letter S J Γ, List.ofFn o ≠ [] := by
    intro o h
    have := congrArg List.length h
    simp at this
    omega
  rw [runVal, Finset.sum_congr rfl fun o _ => by rw [hmu _ (hne o)]]
  simp only [hat]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_of_injOn (fun x k => x.2[(k : ℕ)]?) ?_ (by simp) ?_ ?_
  · rintro ⟨W, w⟩ hx ⟨W', w'⟩ hx' h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_fib] at hx hx'
    have l1 : w.length ≤ t := by
      rw [← sum_length_proj w, hx.2, sum_length_tup]; exact hx.1.2
    have l2 : w'.length ≤ t := by
      rw [← sum_length_proj w', hx'.2, sum_length_tup]; exact hx'.1.2
    have hw : w = w' := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < t
      · exact congrFun h ⟨k, hk⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst hw
    have hW : W = W' := by
      funext s
      have := congrFun (hx.2.symm.trans hx'.2) (.tp s false)
      exact this
    rw [hW]
  · intro o _ ho
    by_contra hcon
    have hm : Matched (List.ofFn o) u := by
      by_contra hm
      exact hcon (if_neg hm)
    rw [if_pos hm] at hcon
    obtain ⟨w, j, hw⟩ := idle_ne_zero P _ hcon
    have hlen : w.length + j = t := by
      have := congrArg List.length hw
      simpa using this.symm
    apply ho
    have hproj : proj w = tup (fun s => proj w (.tp s false)) u := by
      rw [Matched, hw, emit_idle] at hm
      funext z
      cases z with
      | tp s b =>
        cases b with
        | false => rfl
        | true => exact (hm.1 s).symm
      | inp j => exact hm.2 j
    have hlen2 := sum_length_proj w
    rw [hproj, sum_length_tup] at hlen2
    refine ⟨⟨fun s => proj w (.tp s false), w⟩, ?_, ?_⟩
    · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_fib, mem_contents]
      exact ⟨⟨by omega, by omega⟩, hproj⟩
    · apply List.ofFn_injective
      rw [hw, ofFn_getElem? w t (by omega)]
      congr 2
      omega
  · rintro ⟨W, w⟩ hx
    simp only [mem_sigma, mem_filter, mem_fib] at hx
    have l1 : w.length ≤ t := by
      rw [← sum_length_proj w, hx.2, sum_length_tup]; exact hx.1.2
    rw [ofFn_getElem? w t l1, if_pos, idle_apply]
    rw [Matched, emit_idle, hx.2]
    exact ⟨fun s => rfl, fun j => rfl⟩
theorem exists_run_val {n : ℕ} {P : Series F (Ch S J × Γ)} (hP : RatLe n P) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Letter S J Γ → Matrix Q Q F) (i e : Q),
      Fintype.card Q ≤ n + 3 ∧ ∀ (t₀ t : ℕ) (u : J → List Γ), Bdd t₀ P u →
        2 * t₀ + ∑ j, (u j).length + 1 ≤ t → runVal mu i e t u = val t₀ P u := by
  obtain ⟨Q, i1, i2, mu, i, e, hcard, H⟩ := exists_run hP
  refine ⟨Q, i1, i2, mu, i, e, hcard, fun t₀ t u hb ht => ?_⟩
  rw [H t (by omega) u, val]
  symm
  apply Finset.sum_subset
  · intro W hW
    rw [mem_contents] at hW
    rw [mem_filter, mem_contents]
    omega
  · intro W _ hW
    by_contra hne
    exact hW (mem_contents.2 (hb W hne))
end Nc
end
section
namespace Nc.Uni
open Finset NS1
section General
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {P : Mach A M K}
theorem tU_mono {b T T' L L' : ℕ} (hT : T ≤ T') (hL : L ≤ L') : tU b T L ≤ tU b T' L' := by
  unfold tU
  gcongr
end General
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
def stepsU (supp : Finset (List Bool)) (τ s : ℕ) : ℕ := 3 * s + (40 + 2 * Lm supp) * τ + 10
theorem tU_le (b T L : ℕ) : tU b T L ≤ (50 + b) * ((T + 1) * (L + 1) ^ 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t := ⟨T, rfl⟩
  have h1 : T ≤ T + 1 := Nat.le_succ _
  have h2 : L + 4 ≤ 4 * (L + 1) := by omega
  have h3 : L + 2 ≤ 2 * (L + 1) := by omega
  have h4 : L + 3 ≤ 3 * (L + 1) := by omega
  have h5 : 2 * T + 1 ≤ 2 * (T + 1) := by omega
  have hl : 1 ≤ L + 1 := by omega
  have ht : 1 ≤ T + 1 := by omega
  unfold tU
  generalize T + 1 = t at *
  generalize L + 1 = l at *
  calc 5 * (t * l) + t + t * l + T * l + T * (L + 4) +
        ((L + 2) * ((2 * T + 1) * (L + 4) + 1) + (l * ((2 * T + 1) * (L + 4)) + b * l) + 2 * ((2 * T + 1) * (L + 3)))
      ≤ 5 * (t * l) + t + t * l + t * l + t * (4 * l) +
        (2 * l * (2 * t * (4 * l) + 1) + (l * (2 * t * (4 * l)) + b * l) + 2 * (2 * t * (3 * l))) := by gcongr
    _ = 24 * (t * l ^ 2) + 23 * (t * l) + t + 2 * l + b * l := by ring
    _ ≤ 24 * (t * l ^ 2) + 23 * (t * l ^ 2) + t * l ^ 2 + 2 * (t * l ^ 2) + b * (t * l ^ 2) := by
        have a1 : l ≤ l ^ 2 := by nlinarith
        have a2 : t * l ≤ t * l ^ 2 := Nat.mul_le_mul_left _ a1
        have a3 : t ≤ t * l ^ 2 := by nlinarith
        have a4 : l ≤ t * l ^ 2 := by nlinarith
        gcongr
    _ = (50 + b) * (t * l ^ 2) := by ring
theorem size_le_lg (n : ℕ) : Nat.size n ≤ lg n := by
  rw [Nat.size_le, lg]
  exact Nat.lt_pow_succ_log_self (by norm_num) n
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
end Nc.Uni
end
section
namespace Paper
open Finset NS1 Nc Nc.Uni
section General
variable {A : Type} [CommRing A] {M K : Type} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] {P : Mach A M K}
theorem prop_universal_automaton {S₀ : Series A (Zc K × Sy M K)} (h : IsRuns S₀ (emX P) fun x => (x.2.2.1.map fun s => P.wt s.1).prod)
    {bits : List Bool} (hc : Mach.Closed (σi P bits)) (R : Finset (List P.Step))
    (hR : ∀ tr, tr ∈ R ↔ Mach.GV (σi P bits) tr) {Tm : ℕ} (hTm : ∀ tr ∈ R, tr.length ≤ Tm) :
    Bdd (tU (Fintype.card (Bl K)) Tm (Nat.size (Tm + 1))) S₀ (fun _ => bits.map .bit) ∧
      val (tU (Fintype.card (Bl K)) Tm (Nat.size (Tm + 1))) S₀ (fun _ => bits.map .bit) = ∑ tr ∈ R, Mach.wts tr := by
  classical
  have hle : ∀ x : XP P, Mt (emX P) (fun _ => bits.map .bit) x →
      ∑ s, (emX P x (.tp s true)).length ≤ tU (Fintype.card (Bl K)) Tm (Nat.size (Tm + 1)) := by
    intro x hx
    rw [mt_X] at hx
    have h1 : x.2.2.1.length ≤ Tm := by
      have := hTm _ ((hR _).2 hx.gv)
      simpa using this
    rw [hx.total]
    refine tU_mono h1 ?_
    rw [← hx.size_eq]
    exact Nat.size_le_size (by omega)
  refine ⟨h.bdd hle, ?_⟩
  have hex : ∀ tr, ∃ x : XP P, tr ∈ R → MX x bits ∧ x.2.2.1.map nst = tr := by
    intro tr
    by_cases htr : tr ∈ R
    · have hgv := (hR tr).1 htr
      have hseq := (Mach.gv_iff hc tr).1 hgv
      have hb := hseq.le hc
      obtain ⟨x, hx⟩ := exists_MX hgv (by
        intro st hst i
        have := hb st hst i
        simpa [σi] using this)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨([], [], [], ([], []), [], ([], [], ([], [], (false, [])))), fun h => absurd h htr⟩
  choose f hf using hex
  have hinj : ∀ tr ∈ R, ∀ tr' ∈ R, f tr = f tr' → tr = tr' := by
    intro tr htr tr' htr' e
    rw [← (hf tr htr).2, ← (hf tr' htr').2, e]
  rw [h.val_eq _ _ (R.image f), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun tr htr => ?_
    have e := (hf tr htr).2
    rw [Mach.wts]
    conv_rhs => rw [← e]
    rw [List.map_map]
    rfl
  · intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨tr, htr, rfl⟩
      have hx := (mt_X (f tr) bits).2 (hf tr htr).1
      exact ⟨hx, hle _ hx⟩
    · rintro ⟨hx, -⟩
      have hx' := (mt_X x bits).1 hx
      have htr : x.2.2.1.map nst ∈ R := (hR _).2 hx'.gv
      exact ⟨_, htr, MX.unique (hf _ htr).1 hx' (hf _ htr).2⟩
end General
variable {A : Type} [CommRing A] {θ : List Bool → A} {supp : Finset (List Bool)}
theorem prop_universal_machine (hθ : ∀ q, q ∉ supp → θ q = 0) {τ : ℕ} {z : Tree} (h : Plain θ τ z) :
    ∃ R : Finset (List (UM θ supp).Step), (∀ tr, tr ∈ R ↔ Mach.GV (σ0 supp z) tr) ∧
      ∑ tr ∈ R, Mach.wts tr = pv θ z ∧ ∀ tr ∈ R, (tr.length : ℤ) ≤ 3 * z.size + Cc supp * τ + 10 := by
  obtain ⟨R, h1, h2, h3⟩ := sum_machine (supp := supp) hθ h
  refine ⟨R, fun tr => ?_, h2, h3⟩
  rw [h1, Mach.gv_iff (closed_σ0 z)]
variable (θ supp) in
theorem prop_universal_series (hθ : ∀ q, q ∉ supp → θ q = 0) :
    ∃ S₀ : Series A (Ch (Tp Kd) Unit × Sy (Md (Nm supp)) Kd), RatLe (dimX (UM θ supp)) S₀ ∧
      ∃ C : ℕ, ∀ (τ : ℕ) (z : Tree), Plain θ τ z →
        Bdd (C * ((z.size + τ + 2) * lg (z.size + τ + 2) ^ 2)) S₀ (fun _ => (word z).map .bit) ∧
        Nc.val (C * ((z.size + τ + 2) * lg (z.size + τ + 2) ^ 2)) S₀ (fun _ => (word z).map .bit) = pv θ z := by
  obtain ⟨S₀, h1, h2⟩ := runs_X (UM θ supp)
  let c := 41 + 2 * Lm supp
  let d := Nat.size c + 2
  refine ⟨S₀, h1, (50 + Fintype.card (Bl Kd)) * (c * d ^ 2), fun τ z hz => ?_⟩
  obtain ⟨R, r1, r2, r3⟩ := prop_universal_machine (supp := supp) hθ hz
  have hT : ∀ tr ∈ R, tr.length ≤ stepsU supp τ z.size := by
    intro tr htr
    have h3 := r3 tr htr
    have : (3 * z.size + Cc supp * τ + 10 : ℤ) = ((stepsU supp τ z.size : ℕ) : ℤ) := by
      unfold stepsU Cc
      push_cast
      ring
    rw [this] at h3
    exact_mod_cast h3
  obtain ⟨a1, a2⟩ := prop_universal_automaton h2 (closed_σ0 z) R r1 hT
  replace a2 := a2.trans r2
  set N := z.size + τ + 2 with hN
  have hT : stepsU supp τ z.size + 1 ≤ c * N := by
    have hs := Tree.size_pos z
    simp only [stepsU, c, hN]
    nlinarith [Nat.zero_le (Lm supp * z.size), Nat.zero_le (Lm supp)]
  have hlg : 1 ≤ lg N := Nat.le_add_left 1 _
  have hL : Nat.size (stepsU supp τ z.size + 1) + 1 ≤ d * lg N := by
    have h3 : Nat.size (stepsU supp τ z.size + 1) ≤ Nat.size c + lg N :=
      (Nat.size_le_size hT).trans ((size_mul_le c N).trans (Nat.add_le_add_left (size_le_lg N) _))
    have h4 : Nat.size c ≤ Nat.size c * lg N := Nat.le_mul_of_pos_right _ hlg
    simp only [d]
    nlinarith
  have ht : tU (Fintype.card (Bl Kd)) (stepsU supp τ z.size) (Nat.size (stepsU supp τ z.size + 1)) ≤
      (50 + Fintype.card (Bl Kd)) * (c * d ^ 2) * (N * lg N ^ 2) := by
    refine (tU_le _ _ _).trans ?_
    calc (50 + Fintype.card (Bl Kd)) * ((stepsU supp τ z.size + 1) * (Nat.size (stepsU supp τ z.size + 1) + 1) ^ 2)
        ≤ (50 + Fintype.card (Bl Kd)) * (c * N * (d * lg N) ^ 2) := by gcongr
      _ = _ := by ring
  exact ⟨fun W hW => (a1 W hW).trans ht, by rw [val_eq_of_bdd a1 ht, a2]⟩
end Paper
end
section
namespace Paper
open Finset NS1
open _root_.NS1.Tree
variable {A : Type} [CommRing A]
theorem map_word {Γ : Type} (f : Bool → Γ) (z : Tree) :
    (Nc.Uni.word z).map f = Nc.Dl.wordG (f false) (f true) z := by
  induction z with
  | nil => rfl
  | cons a b iha ihb => simp only [Nc.Uni.word, Nc.Dl.wordG, List.map_cons, List.map_append, iha, ihb]
theorem prop_universal (θ : List Bool → A) (hθ : (Function.support θ).Finite) :
    ∃ (S Γ Q : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Fintype Q)
      (_ : DecidableEq Q) (mu : Nc.Letter S Unit Γ → Matrix Q Q A) (i e : Q) (b0 b1 : Γ) (C : ℕ),
      ∀ (τ : ℕ) (z : Tree) (t : ℕ), Plain θ τ z → C * (z.size + τ) * lg (z.size + τ) ^ 2 ≤ t →
        Nc.runVal mu i e t (fun _ => Nc.Dl.wordG b0 b1 z) = pv θ z := by
  classical
  have hs : ∀ q, q ∉ hθ.toFinset → θ q = 0 := by
    intro q hq
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    exact hq
  obtain ⟨S₀, h1, C, h2⟩ := prop_universal_series θ hθ.toFinset hs
  obtain ⟨Q, iQ, dQ, mu, i, e, -, h3⟩ := Nc.exists_run_val h1
  refine ⟨_, _, Q, inferInstance, inferInstance, inferInstance, inferInstance, iQ, dQ, mu, i, e, .bit false, .bit true,
    27 * (2 * C + 2), fun τ z t hp ht => ?_⟩
  obtain ⟨a1, a2⟩ := h2 τ z hp
  rw [← map_word Nc.Uni.Sy.bit z, ← a2]
  refine h3 _ _ _ a1 (le_trans ?_ ht)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, map_word, Nc.Dl.length_wordG]
  have hn : 1 ≤ z.size + τ := by
    have := Tree.size_pos z
    omega
  have hlg : lg (z.size + τ + 2) ≤ 3 * lg (z.size + τ) := by
    have h3 : z.size + τ + 2 < 2 ^ (lg (z.size + τ) + 2) := by
      have := lt_two_pow_lg (z.size + τ)
      rw [pow_add]
      omega
    have h4 : lg (z.size + τ + 2) ≤ lg (z.size + τ) + 2 := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow' (by omega) h3)
    have h5 : 1 ≤ lg (z.size + τ) := Nat.succ_le_succ (Nat.zero_le _)
    omega
  have h6 : 1 ≤ lg (z.size + τ + 2) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h7 : z.size + 1 ≤ 2 * ((z.size + τ + 2) * lg (z.size + τ + 2) ^ 2) := by
    have := Nat.le_mul_of_pos_right (z.size + τ + 2) (show 0 < lg (z.size + τ + 2) ^ 2 by omega)
    omega
  calc 2 * (C * ((z.size + τ + 2) * lg (z.size + τ + 2) ^ 2)) + z.size + 1
      ≤ (2 * C + 2) * ((z.size + τ + 2) * lg (z.size + τ + 2) ^ 2) := by
        rw [add_mul (2 * C) 2, mul_assoc 2 C]; omega
    _ ≤ (2 * C + 2) * ((3 * (z.size + τ)) * (3 * lg (z.size + τ)) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hlg 2))
    _ = _ := by ring
end Paper
end

open NS1
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  apply OMA.R_wpc_vp_vs_vnp_R3_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.simulation.choose_spec.mpr
  intro A _ θ hθ
  obtain ⟨S, Γ, Q, _, _, _, _, _, _, mu, i, e, b0, b1, C, h⟩ := Paper.prop_universal θ hθ
  refine ⟨Tree, Fm, Run A, .nil, Tree.cons, Tree.hd, Tree.tl, Tree.size, Tree.len, Tree.path,
    Fm.quote, Fm.id, Fm.hd, Fm.tl, Fm.cons, Fm.ite, Fm.run, Fm.guess, Fm.fail, Fm.theta, Fm.mul,
    Fm.ofTree, Run.mk, Run.cost, Run.th, Run.bill, Run.out, Ev θ, ?_⟩
  dsimp only
  refine ⟨(fun _ _ h => nomatch h),
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl,
    fun x _ => ?_, fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl⟩, ?_, ?_,
    Ev.quote, Ev.id, fun _ _ _ h => Ev.hd h, fun _ _ _ h => Ev.tl h,
    fun _ _ _ _ _ h => Ev.cons h, fun _ _ _ _ _ _ h => Ev.ite h, fun _ _ _ _ _ _ h => Ev.run h,
    Ev.guess, Ev.fail, fun _ _ _ h => Ev.theta h, fun _ _ _ h => Ev.mul h,
    S, Γ, Q, Nc.Ch S Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Nc.Ch.tp, Nc.Ch.inp, mu, i, e, b0, b1, Nc.Dl.wordG b0 b1, C,
    ?_, rfl, fun _ _ => rfl, ?_⟩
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
  · constructor
    · rintro (⟨s,d⟩ | j) (⟨s',d'⟩ | j') h <;> simp [Function.uncurry] at h ⊢ <;> aesop
    · rintro (⟨s,d⟩ | j)
      · exact ⟨.inl (s,d), rfl⟩
      · exact ⟨.inr j, rfl⟩
  · intro z l τ t hev hbound ht
    have hp : Plain θ τ z := ⟨hev.hl, by rw [hev.evl]; exact hbound⟩
    have he := h τ z t hp ht
    rw [pv, hev.evl] at he
    refine Eq.trans ?_ he
    unfold Nc.runVal
    refine Finset.sum_congr rfl fun o _ => ?_
    try dsimp only
    exact if_congr Iff.rfl rfl rfl
