import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H3_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H4.R1.H3.R1.H2.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence
open Tensor Schanuel TensorPrice
open OAI.LinearAlgebra.SpectralBooks
open scoped Classical
namespace Rates
variable {K S I E : Type} [Field K]
def wid (p : Rates K S) (f : E → S) (s : Finset E) : ℝ :=
  p.width (fun i : s => f i)
lemma wid_eq [Finite I] (p : Rates K S) (f : E → S)
    {s : Finset E} (i : I → E) (h : Set.range i = s) :
    p.wid f s = p.width (f ∘ i) :=
  p.width_congr (show Set.range (f ∘ (Subtype.val : s → E)) = Set.range (f ∘ i) by
    simp [Set.range_comp,h])
lemma wid_image (p : Rates K S) (f : E → S) (r : Finset I) (i : I → E) :
    p.wid f (r.image i) = p.width (f ∘ i ∘ (Subtype.val : r → I)) :=
  p.wid_eq f _ (by simp [Set.range_comp])
lemma wid_mono (p : Rates K S) (f : E → S) :
    Monotone (p.wid f) := fun _ _ h =>
  (rates_rules p).width_mono _ _ (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,h x.property⟩,rfl⟩)
lemma wid_submodular [LabelCopyBound] (p : Rates K S) (f : E → S) :
    IntersectingSubmodular (p.wid f) := by
  intro A B hn
  let i : ↥(A ∩ B : Finset E) → E := Subtype.val
  let a : A → E := Subtype.val
  let b : B → E := Subtype.val
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let L := Layout.shared (f ∘ a) (Fin 2)
  let t (j : Fin 2) (x : A → Fin 2) : K := if x = (fun _ => j) then 1 else 0
  have read (k) : Reads L t ((f ∘ i) k) := by
    intro j ℓ x y hx hy h
    simp [t] at hx hy
    subst x; subst y
    exact h ⟨_,(Finset.mem_inter.mp k.property).1⟩ rfl
  let c := Sum.elim a b
  have stamp' : (stamp L t (f ∘ b)).obj = (Raw.label K (f ∘ c) (Fin 2)).obj := by
    symm
    rw [Raw.obj_eq]
    refine .inl ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ _ h =>
      ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    intro x
    simp only [Raw.label, stamp, Raw.of, shared_expansion, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tmul_apply, t, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [funext_iff]
  have h := p.copy_cost L t (f ∘ i) (f ∘ b) read
  have join : Sum.elim (f ∘ i) (f ∘ b) = f ∘ Sum.elim i b := funext (by rintro (_|_) <;> rfl)
  have range : Set.range (Sum.elim i b) = B := by simp [i,b]; exact fun _ h => h.2
  rw [stamp', show ∑ j, t j = shared A (Fin 2) K from (shared_expansion ..).symm,
    join, ← p.wid_eq f _ range, bits_two, mul_one] at h
  change p.width (f ∘ c) ≤ p.wid f A + (p.wid f B - p.wid f (A ∩ B)) at h
  rw [p.wid_eq f c (by simp [c,a,b])]
  linarith
end Rates
end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute ===
section
section
namespace OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory Real Set
section
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring
end
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}
@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]
@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩
theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i
theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : ∀ i, V i ≤ W) : join V ≤ W :=
  join_le_iff.mpr h
theorem join_mono [Finite I] {V W : I → View S X} (h : ∀ i, V i ≤ W i) :
    join V ≤ join W :=
  join_le fun i => (h i).trans (le_join _ i)
theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  apply ext; intro _ _ _; simp
@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  apply ext; intro _ _ _; simp
theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  apply ext; intro _ _ _
  simp only [rel_join, hr.forall]
theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm
theorem join_sup [Finite I] (V W : I → View S X) :
    (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and
variable {V W : View S X} {s : S} {f : X → A} {g : X → B}
@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩
@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩
@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl
theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs
@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)
@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl
theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h
theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)
theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left
theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right
theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)
theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k
theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k
theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)
theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  apply ext; intro s _ _
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩
@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  apply ext; intro _ _ _; simp
@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  apply ext; intro _ _ _; simp
theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]
theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  apply ext; intro _ _ _; simp [hf.eq_iff]
@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  apply ext; intro _ _ _; simp
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k
@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl
theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl
@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl
theorem comap_sup (V W : View S X) (r : Y → X) :
    (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl
theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl
theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  apply ext; intro _ _ _; simp
theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl
theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl
theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl
theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl
theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)
@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  apply ext; intro _ _ _; simp
theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  apply ext; intro t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩
@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  apply ext; intro _ _ _; simp
theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  apply ext; intro _ _ _; simp [forall_and]
theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩
theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  apply ext; intro _ _ _
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩
theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩
theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]
theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p
theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)
theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _
theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl
section
variable {J : Type} [Finite J] {D : J → Type}
theorem pi_mono {V W : ∀ j, View S (D j)} (h : ∀ j, V j ≤ W j) :
    pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _
theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _
theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl
end
theorem pow_mono (h : V ≤ W) (n : ℕ) : V.pow n ≤ W.pow n :=
  pi_mono fun _ => h
theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _
theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl
section
variable [Zero S]
theorem le_center (V : View S X) : V ≤ V.center := le_sup_left
theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right
@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center
theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center
theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _
@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _
@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center
theorem center_sup (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W.center := by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]
theorem center_sup_left (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W :=
  sup_right_comm ..
theorem center_sup_right (V W : View S X) :
    (V ⊔ W).center = V ⊔ W.center :=
  sup_assoc ..
theorem comap_center_le (V : View S X) (r : Y → X) :
    V.center.comap r ≤ (V.comap r).center :=
  sup_le_sup le_rfl (has_atom 0 r).copy_le
theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl
@[simp]
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))
theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  simp [center, map_sup, map_atom, hp]
theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩
theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩
theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _
end
theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)
@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl
@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center
@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩
theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h
theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)
theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)
theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j
theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y : Type} {A : Type*}
@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩
theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _
@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩
@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩
theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)
theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩
@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩
theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)
theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..
theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)
theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  apply ext; intro t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]
@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate
@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl
theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl
theorem view_subsingle (S X : Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ := rfl
theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl
theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl
theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl
theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl
theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl
theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y K : Type} {V : View S X} {W : View S Y}
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dif_pos hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))
section Monoid
variable [CommMonoid K] {T U : X → K}
theorem Pure.congr (h : V.Pure T) (e : ∀ x, T x = U x) : V.Pure U :=
  funext e ▸ h
theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩
theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl
theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pow (h : V.Pure T) (n : ℕ) : V.Pure (fun x => T x ^ n) := by
  induction n with
  | zero => simpa using V.pure_const (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩
theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩
theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf
theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]
theorem Pure.map (h : V.Pure T) (p : S → S') : (V.map p).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map p).pure)
theorem Pure.tmul (h : V.Pure T) {U : Y → K} (k : W.Pure U) :
    (V.prod W).Pure (tmul T U) :=
  ((h.comap Prod.fst).mono le_sup_left).mul ((k.comap Prod.snd).mono le_sup_right)
theorem pure_tpi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (V i).Pure (T i)) : (pi V).Pure (tpi T) :=
  pure_prod (fun i _ => ((h i).comap (fun x : ∀ i, A i => x i)).mono (le_join _ i))
theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
end Monoid
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
theorem pure_view_iff {S X K : Type} [CommMonoid K] [Finite X] (L : Layout S X) (T : X → K) :
    L.view.Pure T ↔ L.Pure T := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {X Y Z X' Y' K : Type}
section
variable [AddCommMonoid K]
theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm
theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]
@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]
theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]
theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s
theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]
theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim
theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]
theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩
@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)
theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]
theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp
theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp
theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp
theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]
end
section
variable [CommSemiring K]
theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T
theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]
theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [if_neg (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
end
variable {S : Type}
theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)
@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  apply View.ext; intro _ _ _; simp
@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩
section
variable [AddCommMonoid K]
@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _
theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x
theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero
theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h
theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h
variable [Finite X]
theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..
theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..
theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..
end
theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IResAPI ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}
theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]
theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩
theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩
theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩
theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Restrictions ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y Z K : Type} [CommRing K]
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
variable {S X Y Z K : Type} [CommRing K]
section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])
theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])
theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  Layout.IRes.trans h k
theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : V' ≤ V) :
    V.IRes R T V' T :=
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])
theorem ires_refl (R : Subring K) (V : View S X) (T : X → K) : V.IRes R T V T :=
  ires_mono R T le_rfl
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
theorem ires_equiv (R : Subring K) {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : W.comap e ≤ V) (hT : ∀ x, U (e x) = T x) :
    V.IRes R T W U := by
  have hU : U = push e T := by simp [← funext hT, push_equiv, Function.comp_def]
  rw [hU]
  exact ires_push R T e h
theorem ires_mul (T : X → K) {m : X → R} (hm : V.Pure m) :
    V.IRes R T V (fun x => T x * m x) := by
  classical
  let := Fintype.ofFinite X
  apply Layout.ires_push_kernel
    (k := fun p => m p.1 * if V.encode p.1 = p.2 then 1 else 0)
  · rw [comap_encode]
    exact (hm.pull le_sup_left).mul (pure_eq V.layout.separates_view
      (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1) le_sup_right)
  · intro z
    rw [expand, push_apply]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : V.encode x = z <;> simp [hx]
theorem IRes.map {T : X → K} {U : Y → K} {S' : Type}
    (h : V.IRes R T W U) (p : S → S') :
    (V.map p).IRes R T (W.map p) U :=
  Layout.IRes.trans
    (ires_of_expand R T (V.layout.map p) V.encode
      (by rw [Layout.view_map, comap_map, comap_encode]))
    ((Layout.IRes.map h p).trans
      (ires_to_expand R U (W.layout.map p) W.encode
        (by rw [Layout.view_map, comap_map, comap_encode])))
end
theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    apply View.ext; intro _ _ _
    simp [M, g]
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]
theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))
theorem ires_kernel [Finite X] [Fintype Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).IRes R T (V.prod L.view) U := by
  classical
  let := Fintype.ofFinite X
  apply ires_kernel_image (f := Prod.fst) (k := fun p => k (p.1.1, p.1.2, p.2))
    le_sup_left (hk.pull (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩))
  intro x z
  rw [← push_apply_filter Prod.fst _ x, push_fst]
  exact h x z
theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}
theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl
theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl
theorem ires_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.IRes R T M.view U ↔ L.IRes R T M U := by
  unfold View.IRes
  exact ⟨fun h => (ires_expand ..).trans (h.trans (ires_of_expansion ..)),
         fun h => (ires_of_expansion ..).trans (h.trans (ires_expand ..))⟩
theorem res_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.Res T M.view U ↔ L.Res T M U :=
  ires_view_iff.trans ires_top
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTag ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K S B X Y I J : Type} [Field K]
def tag (B : Type) (t : I → X → K) : X × (B → I) → K :=
  fun z => ∑ᶠ i, if z.2 = fun _ => i then t i z.1 else 0
lemma tag_formula (t : I → X → K) (x : X) (r : B → I) (b : B) :
    tag B t (x, r) =
      if ∀ a, r a = r b then t (r b) x else 0 := by
  rw [tag, finsum_eq_single _ (r b)]
  · simp only [funext_iff]
  · intro j hj
    exact if_neg fun h => hj (congrFun h b).symm
lemma tag_at_const [Nonempty B] (t : I → X → K) (x : X) (i : I) :
    tag B t (x, fun _ => i) = t i x := by
  simp [tag_formula _ _ _ (Classical.arbitrary B)]
section
variable [Finite X] [Finite Y] [Finite I] [Finite J] [Finite B]
def tagObj (b : B → S) (L : Layout S X) (t : I → X → K) : Obj K S :=
  (Raw.of (L.prod (Layout.shared b I)) (tag B t)).obj
variable [Nonempty B] (b : B → S) (L : Layout S X) (M : Layout S Y)
lemma tagObj_ne (t : I → X → K) :
    tagObj b L t ≠ 0 ↔ ∃ i, t i ≠ 0 := by
  rw [tagObj, Raw.obj_ne]
  constructor
  · intro h
    by_contra! hn
    apply h
    funext (x, r)
    change tag B t (x, r) = 0
    simp [tag_formula _ _ _ (Classical.arbitrary B), hn]
  · rintro ⟨i, hi⟩ h
    apply hi
    funext x
    simpa [tag_at_const] using show tag B t (x, fun _ => i) = 0 from congrFun h _
section
variable {b L M} {t : I → X → K} {u : I → Y → K}
lemma tagObj_control (e : (B → I) → X ≃ Y)
    (hloc : ∀ s r r' x x', (∀ c, s = b c → r c = r' c) →
      L.rel s x x' → M.rel s (e r x) (e r' x'))
    (hval : ∀ i x, t i x = u i (e (fun _ => i) x)) :
    tagObj b L t = tagObj b M u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  let f : X × (B → I) ≃ Y × (B → I) :=
    { toFun z := (e z.2 z.1, z.2)
      invFun z := ((e z.2).symm z.1, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine Or.inl ⟨f, fun s _ _ h => ⟨hloc s _ _ _ _ h.2 h.1, h.2⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B t (x, r) = tag B u (e r x, r)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c, tag_formula _ _ _ c]
  split
  · next h => rw [hval, show (fun _ => r c) = r from (funext h).symm]
  · rfl
lemma tagObj_congr (e : X ≃ Y) (hloc : L.Local M e)
    (hval : ∀ i x, t i x = u i (e x)) :
    tagObj b L t = tagObj b M u :=
  tagObj_control (fun _ => e) (fun s _ _ _ _ _ h => hloc s h) hval
end
lemma tagObj_reindex (u : J → X → K) (e : I ≃ J) :
    tagObj b L (fun i => u (e i)) = tagObj b L u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨(Equiv.refl X).prodCongr (Equiv.arrowCongr (Equiv.refl B) e),
    fun _ _ _ h => ⟨h.1, fun _ hb => congrArg e (h.2 _ hb)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun i => u (e i)) (x, r) = tag B u (x, fun c => e (r c))
  simp [tag_formula _ _ _ (Classical.arbitrary B)]
lemma tagObj_const (t : X → K) :
    tagObj b L (fun _ : I => t) =
      (Raw.of L t).obj * (Raw.label K b I).obj := by
  rw [tagObj, ← Raw.prod_obj]
  refine congrArg (fun f => (Raw.of (L.prod (Layout.shared b I)) f).obj)
    (show tag B (fun _ : I => t) = tmul t (shared B I K) from ?_)
  funext (x, r)
  let c := Classical.arbitrary B
  have : (∀ i j, r i = r j) ↔ ∀ i, r i = r c :=
    ⟨fun h i => h i c, fun h i j => (h i).trans (h j).symm⟩
  simp [tag_formula _ _ _ c, shared, this]
lemma tagObj_factor (t : I → X → K) (u : Y → K) :
    tagObj b (L.prod M) (fun i => tmul (t i) u) =
      tagObj b L t * (Raw.of M u).obj := by
  rw [tagObj, tagObj, ← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, z.2), z.1.2)
    invFun z := ((z.1.1, z.2), z.1.2)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun i => tmul (t i) u) ((x, y), r) = tag B t (x, r) * u y
  simp [tag_formula _ _ _ (Classical.arbitrary B), ite_mul]
lemma tagObj_prod (t : I → X → K) (u : J → Y → K) :
    tagObj b (L.prod M) (fun ij : I × J => tmul (t ij.1) (u ij.2)) =
      tagObj b L t * tagObj b M u := by
  unfold tagObj
  rw [← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, fun c => (z.2 c).1), (z.1.2, fun c => (z.2 c).2))
    invFun z := ((z.1.1, z.2.1), fun c => (z.1.2 c, z.2.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, fun _ e => congrArg Prod.fst (h.2 _ e)⟩,
      ⟨h.1.2, fun _ e => congrArg Prod.snd (h.2 _ e)⟩⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun ij : I × J => tmul (t ij.1) (u ij.2)) ((x, y), r) =
    tag B t (x, fun c => (r c).1) * tag B u (y, fun c => (r c).2)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and,
    ite_mul, mul_ite, ← ite_and, and_comm]
lemma tagObj_group (t : I → J → X → K) :
    tagObj b L (fun ij : I × J => t ij.1 ij.2) =
      tagObj b (L.prod (Layout.shared b J)) (fun i => tag B (t i)) := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1, fun c => (z.2 c).2), fun c => (z.2 c).1)
    invFun z := (z.1.1, fun c => (z.2 c, z.1.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1, fun _ e => congrArg Prod.snd (h.2 _ e)⟩,
      fun _ e => congrArg Prod.fst (h.2 _ e)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun ij : I × J => t ij.1 ij.2) (x, r) =
    tag B (fun i => tag B (t i)) ((x, fun c => (r c).2), fun c => (r c).1)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and, ← ite_and]
lemma tagObj_pow (t : I → X → K) (N : Type) [Fintype N] :
    tagObj b (Layout.pi (fun _ : N => L)) (fun σ : N → I => tpi (fun n => t (σ n))) =
      (tagObj b L t) ^ Fintype.card N := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  unfold tagObj
  rw [← Raw.pi_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z n := (z.1 n, fun c => z.2 c n)
    invFun z := (fun n => (z n).1, fun c n => (z n).2 c)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h n => ⟨h.1 n, fun _ e => congrFun (h.2 _ e) n⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun σ : N → I => tpi (fun n => t (σ n))) (x, r) =
    ∏ n, tag B t (x n, fun c => r c n)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c]
  split
  · next h =>
      apply Finset.prod_congr rfl
      intro n _
      rw [tag_formula _ _ _ c, if_pos (fun c' => congrFun (h c') n)]
  · next h =>
      simp only [funext_iff, not_forall] at h
      obtain ⟨a, n, h⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ n)
      rw [tag_formula _ _ _ c, if_neg (fun he => h (he a))]
end
variable [Finite Y] [Finite I] [Finite B] [Nonempty B]
variable (b : B → S) (L : Layout S X) (M : Layout S Y)
lemma tagObj_res [Fintype X] {t : I → X → K} {u : I → Y → K}
    {f : X × Y → K} (hf : (L.prod M).Pure f)
    (h : ∀ i y, u i y = ∑ x, t i x * f (x, y)) :
    (tagObj b L t).Res (tagObj b M u) := by
  let E := Layout.shared b I
  change (L.prod E).Res (tag B t) (M.prod E) (tag B u)
  have he : tag B u = fun z => ∑ x, tag B t (x, z.2) * f (x, z.1) := by
    funext ⟨y, r⟩
    simp only [tag_formula _ _ _ (Classical.arbitrary B)]
    split
    · exact h _ _
    · simp
  rw [he]
  let g (p : (Y × (B → I)) × X) := (p.2, p.1.2)
  let i (p : (Y × (B → I)) × X) := (p.2, p.1.1)
  have hg : ((M.prod E).prod L).Local (L.prod E) g :=
    fun _ _ _ e => ⟨e.2, e.1.2⟩
  have hi : ((M.prod E).prod L).Local (L.prod M) i :=
    fun _ _ _ e => ⟨e.2, e.1.1⟩
  exact Layout.res_pull_contract (tag B t) hg (hf.pull hi)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistShuffle ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv
variable {S T N X Y : Type} (L : Layout S X) (M : Layout S Y)
abbrev repeated (L : Layout S X) (N : Type) : Layout S (N → X) :=
  Layout.pi (fun _ => L)
def pullLanes (π : S → Perm N) (x : N → X) : N → X :=
  fun n => (L.glue (x n) (fun s => x (π s n))).choose
lemma pull_rel (π : S → Perm N) (x : N → X) (s : S) (n : N) :
    L.rel s (pullLanes L π x n) (x (π s n)) :=
  (L.glue (x n) (fun s => x (π s n))).choose_spec s
lemma pull_const (σ : Perm N) (x : N → X) :
    pullLanes L (fun _ => σ) x = x ∘ σ :=
  funext fun _ => L.separate fun _ => pull_rel L _ _ _ _
lemma pull_one (x : N → X) : pullLanes L 1 x = x := pull_const L 1 x
lemma pull_pull (π σ : S → Perm N) (x : N → X) :
    pullLanes L π (pullLanes L σ x) = pullLanes L (σ * π) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel L π _ s n)
    (L.trans (pull_rel L σ x _ _) (L.symm (pull_rel L (σ * π) x s n)))
abbrev pullEquiv (π : S → Perm N) : Perm (N → X) where
  toFun := pullLanes L π
  invFun := pullLanes L π⁻¹
  left_inv x := by rw [pull_pull, mul_inv_cancel, pull_one]
  right_inv x := by rw [pull_pull, inv_mul_cancel, pull_one]
lemma pull_related {π σ : S → Perm N} {x y : N → X} {s : S}
    (h : π s = σ s) (hxy : (repeated L N).rel s x y) :
    (repeated L N).rel s (pullLanes L π x) (pullLanes L σ y) := by
  intro n
  refine L.trans (pull_rel L _ _ _ _) ?_
  rw [h]
  exact L.trans (hxy _) (L.symm (pull_rel L _ _ _ _))
lemma pull_local (π : S → Perm N) :
    (repeated L N).Local (repeated L N) (pullLanes L π) :=
  fun _ _ _ => pull_related L rfl
lemma pull_map (f : S → T) (π : T → Perm N) (x : N → X) :
    pullLanes (L.map f) π x = pullLanes L (π ∘ f) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel (L.map f) π x (f s) n s rfl) (L.symm (pull_rel L _ _ _ _))
lemma pull_prod (π : S → Perm N) (z : N → X × Y) :
    pullLanes (L.prod M) π z = fun n =>
      (pullLanes L π (Prod.fst ∘ z) n, pullLanes M π (Prod.snd ∘ z) n) := by
  funext n
  apply (L.prod M).separate
  intro s
  refine (L.prod M).trans (pull_rel _ _ _ s n) ((L.prod M).symm ?_)
  exact ⟨pull_rel L _ _ s n, pull_rel M _ _ s n⟩
lemma pull_atom (s : S) (π : S → Perm N) (x : N → X) :
    pullLanes (Layout.atom s X) π x = x ∘ π s :=
  funext fun n => pull_rel (Layout.atom s X) π x s n rfl
lemma pull_shared {I : Type} (f : I → S) (π : S → Perm N) (x : N → I → X) (n : N) (i : I) :
    pullLanes (Layout.shared f X) π x n i = x (π (f i) n) i :=
  pull_rel (Layout.shared f X) π x (f i) n i rfl
lemma pull_intertwine {N' : Type} (a : N' → N) {π : S → Perm N} {σ : S → Perm N'}
    (h : ∀ s i, π s (a i) = a (σ s i)) (x : N → X) (i : N') :
    pullLanes L π x (a i) = pullLanes L σ (x ∘ a) i := by
  apply L.separate
  intro s
  refine L.trans (pull_rel L _ _ s _) ?_
  rw [h]
  exact L.symm (pull_rel L σ (x ∘ a) s i)
variable {K : Type} [Field K] [Fintype N]
def shuffle (t : X → K) (π : S → Perm N) : (N → X) → K :=
  fun x => ∏ n, t (pullLanes L π x n)
lemma shuffle_ne {t : X → K} (ht : t ≠ 0) (π : S → Perm N) :
    shuffle L t π ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, t v ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨x, hx⟩ : ∃ x, pullLanes L π x = fun _ => v :=
    (pullEquiv L π).surjective _
  intro h
  have hz : ∏ _ : N, t v = 0 := by
    simpa only [shuffle, hx, Pi.zero_apply] using congrFun h x
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hv)) hz
lemma shuffle_pure {t : X → K} (ht : L.Pure t) (π : S → Perm N) (x : N → X) :
    ∏ n, t (pullLanes L π x n) = ∏ n, t (x n) := by
  obtain ⟨b, c, f, hf, e⟩ := ht
  simp only [e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv => rhs; rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro s _
  exact Fintype.prod_equiv (π s) _ _ (fun n => hf s _ _ (pull_rel L _ _ _ n))
lemma shuffle_res {t : X → K} {u : Y → K} [Finite X] [Finite Y]
    {B I : Type} [Finite B] [Nonempty B] [Finite I]
    (h : L.Res t M u) (π : I → S → Perm N)
    (g : S → T) (b : B → T) :
    (tagObj b ((repeated L N).map g) (fun i => shuffle L t (π i))).Res
      (tagObj b ((repeated M N).map g) (fun i => shuffle M u (π i))) := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨f, hf, e⟩ := h
  let d (z : (N → X) × (N → Y)) := ∏ n, f (z.1 n, z.2 n)
  have hd : ((repeated L N).prod (repeated M N)).Pure d := by
    let v n (z : (N → X) × (N → Y)) := (z.1 n, z.2 n)
    have hv (n) : ((repeated L N).prod (repeated M N)).Local (L.prod M) (v n) :=
      fun _ _ _ r => ⟨r.1 n, r.2 n⟩
    exact Layout.pure_prod (fun n _ => hf.pull (hv n))
  have hmap := hd.map g
  rw [Layout.map_prod] at hmap
  apply tagObj_res _ _ _ hmap
  intro i y
  simp only [shuffle, e, Fintype.prod_sum, Finset.prod_mul_distrib]
  symm
  apply Fintype.sum_equiv (pullEquiv L (π i))
  intro x
  have hxy := (shuffle_pure (L.prod M) hf (π i) (fun n => (x n, y n))).symm
  rw [pull_prod] at hxy
  exact congrArg _ hxy
lemma shuffle_shift (t : X → K) (π σ : S → Perm N) (x : N → X) :
    shuffle L t (σ * π) x = shuffle L t π (pullLanes L σ x) := by
  rw [shuffle, shuffle, pull_pull]
lemma shuffle_const (t : X → K) (σ : Perm N) :
    shuffle L t (fun _ => σ) = tpi (fun _ : N => t) := by
  funext x
  rw [shuffle, pull_const]
  exact Equiv.prod_comp σ (fun n => t (x n))
lemma shuffle_map (t : X → K) (f : S → T) (π : T → Perm N) :
    shuffle (L.map f) t π = shuffle L t (π ∘ f) := by
  funext x
  rw [shuffle, shuffle, pull_map]
lemma shuffle_prod {B I : Type} [Finite B] [Nonempty B] [Finite I] [Finite X] [Finite Y]
    (t : X → K) (u : Y → K)
    (π : I → S → Perm N) (g : S → T) (b : B → T) :
    tagObj b ((repeated (L.prod M) N).map g)
        (fun i => shuffle (L.prod M) (tmul t u) (π i)) =
      tagObj b (((repeated L N).map g).prod ((repeated M N).map g))
        (fun i => tmul (shuffle L t (π i)) (shuffle M u (π i))) := by
  refine tagObj_congr (Equiv.arrowProdEquivProdArrow N (fun _ => X) (fun _ => Y))
    (fun _ _ _ h => ⟨fun _ hs n => (h _ hs n).1, fun _ hs n => (h _ hs n).2⟩) ?_
  intro i z
  simp only [shuffle, pull_prod, tmul_apply, Finset.prod_mul_distrib]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property
lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)
lemma angular_univ : angular Set.univ = ENNReal.ofReal Real.pi := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe .univ,
    Set.preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
  simp [Plane, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma angular_real_univ : angular.real Set.univ = Real.pi := by
  rw [Measure.real, angular_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
lemma angular_pos {s : Set Plane} (hs : IsOpen s) {x : Plane} (hx : x ∈ s)
    (hx' : ‖x‖ = 1) : 0 < angular s := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_pos (by simp) ((hs.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, hx⟩).ne'
lemma angular_apply {s : Set Plane} (hs : MeasurableSet s) :
    angular s = volume (Set.Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere 0 1)) := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' volume (measurable_subtype_coe hs), smul_eq_mul,
    Set.image_preimage_eq_inter_range, Subtype.range_val, ← mul_assoc]
  simp [Plane]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma measurePreserving_angular (g : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving g angular angular := by
  have hg := g.measurePreserving.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, angular_apply (hg hs), angular_apply hs,
    ← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (s ∩ _))]
  congr 1
  ext x
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨hy, by simpa using hy'⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨r, hr, y, h, e⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    exact ⟨_, hr, _, by simpa using h, g.injective (by rwa [map_smul])⟩
private lemma angular_real_strip_fst {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |x 0| ≤ a} ≤ 4 * a := by
  rw [Measure.real, angular_apply (measurableSet_le (by fun_prop) measurable_const)]
  let b : Fin 2 → ℝ := ![a, 1]
  have mbox : MeasurableSet (Set.univ.pi fun i => Set.Icc (-b i) (b i)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [show 4 * a = (a - -a) * (1 - -1) by ring]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by norm_num)) ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Icc (-b i) (b i) : Set Plane) := by
      apply measure_mono
      intro x hx
      obtain ⟨r, ⟨hr, hr'⟩, y, ⟨hy, hy'⟩, rfl⟩ := Set.mem_smul.mp hx
      intro i _
      change -(b i) ≤ (r • y) i ∧ _
      rw [← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans ?_
      fin_cases i
      · exact hy
      · exact (y.norm_apply_le _).trans_eq (mem_sphere_zero_iff_norm.mp hy')
    _ = _ := by
      rw [(PiLp.volume_preserving_ofLp _).measure_preimage mbox.nullMeasurableSet, volume_pi_pi,
        Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
      rfl
lemma angular_real_strip_le {v : Plane} (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |⟪v, x⟫| ≤ a} ≤ 4 * a := by
  let w : Plane := EuclideanSpace.single 0 ‖v‖
  let g := (ℝ ∙ (w - v))ᗮ.reflection
  have hg : g w = v := Submodule.reflection_sub (by simp [w])
  rw [← (measurePreserving_angular g).measureReal_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (angular_real_strip_fst ha)
  intro x hx
  change |⟪v, g x⟫| ≤ a at hx
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [← hg, LinearIsometryEquiv.inner_map_map] at hx
  simpa [w, EuclideanSpace.inner_single_left, abs_mul] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Polar ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]
lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp
instance : SigmaFinite radial := by
  rw [radial_eq_density]
  infer_instance
lemma radial_ac : radial ≪ volume := by
  rw [radial_eq_density]
  exact withDensity_absolutelyContinuous _ _
open scoped RealInnerProductSpace in
lemma ae_inner_ne_radial (v : Plane) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ x ∂radial, ⟪v, x⟫ ≠ b := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply radial_ac
  let s : AffineSubspace ℝ Plane := ⟨{x | ⟪v, x⟫ = b}, by
    intro c x y z hx hy hz
    rw [Set.mem_ofPred] at hx hy hz ⊢
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right, real_inner_smul_right, inner_sub_right,
      hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  refine Measure.addHaar_affineSubspace _ s fun h => ?_
  have : (0 : Plane) ∈ s := by simp [h]
  exact hb ((show ⟪v, (0 : Plane)⟫ = b from this).symm.trans (inner_zero_right _))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Gaussian ===
section
section
open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
open Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
private lemma gaussian_density :
    stdGaussian Plane =
      volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π))) := by
  let ν : Measure Plane :=
    volume.withDensity (fun x => ENNReal.ofReal (exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * π)))
  have key (t : Plane) : charFun ν t = Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall (fun x => ENNReal.ofReal_lt_top))]
    calc
      _ = ∫ x : Plane, Complex.exp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) / (2 * π) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, real_inner_comm t,
          Complex.exp_add, mul_comm Complex.I]
        push_cast
        ring
      _ = _ := by
        rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
        norm_num [Plane]
        field_simp
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! h
    have : ν Set.univ = ⊤ := top_unique h
    simpa [charFun_apply, Measure.real, this] using key 0
  exact Measure.ext_of_charFun (ν := ν) (funext fun t => by rw [key, charFun_stdGaussian])
private lemma gamma_integral :
    (∫ x : ℝ in Set.Ioi 0, x ^ 2 * exp (-(1 / 2) * x ^ 2)) = √(2 * π) / 2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_div, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow, sqrt_div (by norm_num), sqrt_one, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  norm_num only [rpow_ofNat] at h
  rw [h, sqrt_mul (by norm_num)]
  field_simp
lemma gaussian_mul_integral_eq_angular {f : Plane → ℝ} (hf : Measurable f)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, f (t • x) = t * f x) :
    √(2 * π) * ∫ x, f x ∂stdGaussian Plane = ∫ x, f x ∂angular := by
  let h (r : ℝ) := r * exp (-(1 / 2) * r ^ 2) / π
  let ν := (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal (h r))
  have hν : ∀ᵐ r ∂ν, 0 < r :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [gaussian_density, polar_density (g := fun r => exp (-(1 / 2) * r ^ 2) / (2 * π))
    (h := h) (by fun_prop) (by unfold h; fun_prop)
    (by intro r _; unfold h; ring),
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  have aep : ∀ᵐ x ∂angular.prod ν, f (x.2 • x.1) = f x.1 * x.2 :=
    (Measure.quasiMeasurePreserving_snd.ae hν).mono fun x hx => (hom _ hx _).trans (mul_comm ..)
  have hrad : ∫ r, r ∂ν = √(2 * π) / 2 / π := by
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold h; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ← gamma_integral, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp [h]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [integral_congr_ae aep, integral_prod_mul f (fun x => x), hrad]
  field_simp
  rw [sq_sqrt (by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}
lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl
lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := if_neg hx
lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp
lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P : FlexPrice S v)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]
lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl
lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]
lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl
lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])
lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)
lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl
lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
section
variable [Finite X]
lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl
lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]
lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)
lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm
lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx
lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]
lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))
end
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)
lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]
end FlexPrice
lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩
lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩
lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)
namespace FlexPrice
variable (P : FlexPrice S v)
lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))
end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Function
@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl
@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero
lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]
lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]
lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]
lemma expBot_injective : Injective expBot := expBot_strictMono.injective
variable {x y : WithBot ℝ}
@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt
@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]
@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]
variable {a b : ℝ}
@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := if_neg ha
@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]
@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp
lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]
lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]
lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab
lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]
lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]
@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl
@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]
@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]
lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]
lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)
lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha
lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}
lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := if_pos rfl
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, if_neg hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)
@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, if_neg h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp
@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))
lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]
lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h
variable {K : I → Type*} [∀ i, Fintype (K i)]
lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _
lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)
private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot
lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous
lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]
lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) :=
      continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [if_neg hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]
lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => if_neg (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl
lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩
lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩
lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
namespace FlexPrice
theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he
theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one
end FlexPrice
namespace Price
open View
variable (p : Price W v)
section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}
theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h
theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h
theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)
theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)
theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)
theorem cost_le_equiv (e : X ≃ Y) (h : V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)
theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])
theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)
theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)
end
section
variable [Finite X] [Finite Y]
theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))
theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]
theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T
theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  rw [cost_map, p.val_eq_bot]
end
theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)
theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)
theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)
theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)
section
variable [Finite X] {V : View S X}
theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot
theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)
@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero
theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  rw [cost, expand_smul, p.val_smul]
  rfl
theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..
theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx
theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _
theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  p.val_nonneg V.layout h
end
theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by apply View.ext; intro _ _ _; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl
theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := by apply View.ext; intro _ _ _; simp
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl
theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]
theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1
theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  ext; simp
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open View
variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}
theorem cost_sum_le_soft (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    p.cost V (∑ i, T i) ≤ soft (W s) (fun i => p.cost V (T i)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le_soft hs (by rwa [supp_layout]) _
theorem cost_sum_le (hs : s.Nonempty) (hV : V.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.cost V (T i) ≤ b) :
    p.cost V (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le hs (by rwa [supp_layout]) h
theorem cost_exists_term [Nonempty I] (hs : s.Nonempty) (hV : V.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, p.cost V (∑ j, T j) ≤ p.cost V (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  simp only [cost, expand_sum]
  exact p.exists_term hs (by rwa [supp_layout]) _
theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  let V := copies s (id : X → X)
  have e : V.expand 1 = ∑ x, fun y => if y = V.encode x then 1 else (0 : K) := by
    funext y
    simp [expand, push_apply, eq_comm]
  change p.cost V 1 = _
  rw [cost, e, p.val_label_soft hs, soft_const, zero_add, Nat.card_eq_fintype_card]
  · rw [supp_layout]
    exact supp_copies ..
  · intro a ha i j h
    exact (V.rel_layout_encode a i j).mp h ha
theorem cost_delta [DecidableEq X] (V : View S X) (x : X) :
    p.cost V (fun y => if y = x then 1 else 0) = 0 := by
  classical
  let := Fintype.ofFinite X
  have e : V.expand (fun y => if y = x then 1 else 0) =
      fun z => if z = V.encode x then 1 else (0 : K) := by
    funext z
    simp [expand, push_apply_filter, eq_comm]
  rw [cost, e, p.val_delta]
theorem cost_le_of_entry_le (hs : s.Nonempty) (hV : V.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    p.cost V T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have e : T = ∑ x, T x • fun y => if y = x then (1 : K) else 0 := by
    funext; simp
  rw [e, Nat.card_eq_fintype_card]
  refine p.cost_sum_le hs hV (fun x => ?_)
  rw [p.cost_smul, p.cost_delta, add_zero]
  exact h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
abbrev μ := stdGaussian Plane
lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))
lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]
lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp
variable {s : Finset Plane}
def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0
lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dif_pos h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]
lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]
lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dif_pos (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dif_pos hs]
lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx
lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih
lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]
lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq
  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]
lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b
lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start
def orth (z : Plane) : Plane := !₂[-(z 1), z 0]
lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring
lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)
namespace Frame
variable (k : Frame s)
def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b
def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]
lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩
lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind
lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dif_pos hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)
  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b
inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)
namespace Frame
variable (k : Frame s)
def stage (t : ℝ) := insert (k.x t) s
lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)
    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)
end Frame
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dif_pos hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm
lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}
def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x
def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩
def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val
variable {S : Finset Plane} {x : Plane}
lemma page_eq (hx : x ∈ S) : page1 S x = page2 S x := by simp [page1, page2, hx]
lemma page2_of_notMem (hx : x ∉ S) : page2 S x = .inr ⟨x, hx⟩ := by simp [page2, hx]
@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl
@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl
def tip : Plane := !₂[0,1]
@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]
@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]
@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]
structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial
lemma Controls.tip_notMem (h : Controls S) : tip ∉ S := by
  intro ht; have := h.lower _ ht; norm_num at this
def wid {K X : Type} [Field K] (p : TensorPrice.Price K X) (A : Finset X) :=
  p.width (fun i : A => i.val)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityCone ===
section
noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence Tensor OAI.LinearAlgebra.SpectralBooks
open scoped Classical RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
lemma width_inc {A : Finset Plane} (hA : A.Nonempty) (v : Plane) :
    Flat.width (insert v A) - Flat.width A =
    Real.sqrt (2 * Real.pi) * ∫ u, max (⟪u, v⟫ - support A hA u) 0 ∂stdGaussian Plane := by
  rw [Flat.width, Flat.width, dif_pos hA, dif_pos (Finset.insert_nonempty ..)]
  change meanWidth _ _ - meanWidth _ _ = _
  have h := meanWidth_insert_smul_sub A hA v zero_le_one
  have dc : (fun a b : Plane => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Plane) :=
    Subsingleton.elim _ _
  rw [dc] at h
  simpa using h
lemma width_inc_eq {A : Finset Plane} (hA : A.Nonempty) (S : Finset Plane) (v : Plane)
    (h : ∀ u : Plane, support A hA u < ⟪u, v⟫ → ∀ x ∈ S, ⟪u, x⟫ ≤ support A hA u) :
    Flat.width (insert v A) - Flat.width A =
      Flat.width (insert v (A ∪ S)) - Flat.width (A ∪ S) := by
  have hB : (A ∪ S).Nonempty := hA.mono Finset.subset_union_left
  rw [width_inc hA, width_inc hB]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro u
  dsimp only
  have hle : support A hA u ≤ support _ hB u := by
    exact Finset.sup'_le hA _ fun x hx =>
      (A ∪ S).le_sup' (fun x => ⟪u, x⟫) (Finset.mem_union_left _ hx)
  rcases lt_or_ge (support A hA u) ⟪u, v⟫ with hlt | hge
  · have eq : support A hA u = support _ hB u := by
      apply hle.antisymm
      apply Finset.sup'_le hB
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact A.le_sup' (fun x => ⟪u, x⟫) hx
      · exact h _ hlt _ hx
    rw [eq]
  · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr (hge.trans hle))]
lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
lemma cone {a u : Plane} {δ ε s : ℝ} (hδ : 0 < δ) (hs : |s| = 1)
    (hl : ⟪u, a⟫ < ⟪u, a + δ • !₂[s, ε]⟫)
    (hr : ⟪u, a + δ • !₂[2 * s, (0 : ℝ)]⟫ < ⟪u, a + δ • !₂[s, ε]⟫) :
    |u 0| < ε * u 1 := by
  rw [inner_add_right, real_inner_smul_right, lt_add_iff_pos_right] at hl
  rw [inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    add_lt_add_iff_left, mul_lt_mul_iff_right₀ hδ] at hr
  replace hl := pos_of_mul_pos_right hl hδ.le
  simp [inner_plane] at hl hr
  rw [← mul_one |u 0|, ← hs, ← abs_mul, abs_lt]
  constructor <;> linarith
lemma dominate {S : Finset Plane} (hS : Controls S) (a : Plane) (ha : 0 < a 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Plane, |u 0| < ε * u 1 → ∀ x ∈ S, ⟪u, x⟫ ≤ ⟪u, a⟫ := by
  obtain ⟨M, hM⟩ := (S.finite_toSet.image (fun x => |x 0 - a 0|)).bddAbove
  have hM' : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨0, hS.origin, rfl⟩)
  refine ⟨a 1 / (M + 1), by positivity, ?_⟩
  intro u hu x hx
  have hy : 0 < u 1 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hu) (by positivity)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hu
  have h : u 0 * (x 0 - a 0) ≤ a 1 * u 1 :=
    calc
      _ ≤ |u 0 * (x 0 - a 0)| := le_abs_self _
      _ ≤ |u 0| * (M + 1) := by
        rw [abs_mul]
        gcongr
        exact (hM ⟨x, hx, rfl⟩).trans (le_add_of_nonneg_right zero_le_one)
      _ ≤ _ := hu.le
  rw [inner_plane, inner_plane]
  linear_combination h + u 1 * hS.lower x hx
lemma cone_increment {S : Finset Plane} (hS : Controls S) (a : Plane) (ha : 0 < a 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, |s| = 1 →
      let b := a + δ • !₂[2 * s, 0]
      let c := a + δ • !₂[s, ε]
      Flat.width {c, a, b} - Flat.width {a, b} =
        Flat.width (insert c ({a, b} ∪ S)) - Flat.width ({a, b} ∪ S) := by
  obtain ⟨ε, hε, h⟩ := dominate hS a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ s hs b c
  apply width_inc_eq (Finset.insert_nonempty ..)
  intro u hu x hx
  have hl (z : Plane) (hz : z ∈ ({a, b} : Finset Plane)) :
      ⟪u, z⟫ ≤ support {a, b} (Finset.insert_nonempty ..) u :=
    Finset.le_sup' (fun x => ⟪u, x⟫) hz
  have ha' := hl a (by simp)
  exact (h u (cone hδ hs (ha'.trans_lt hu) ((hl b (by simp)).trans_lt hu)) x hx).trans ha'
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
variable {K : Type} [Field K]
def controlled (S : Finset Plane) {m d : Type} [Fintype m] [Finite d]
    (v : m → d → K) : Obj K Plane :=
  (Raw.of ((Layout.shared (Subtype.val : S → Plane) m).prod (Layout.atom tip d))
    (fun z => ∑ c, if z.1 = (fun _ => c) then v c z.2 else 0)).obj
def ControlledVectors : Prop :=
  ∀ {K : Type} [Field K], ¬ NumberField K →
  ∀ {S : Finset Plane}, Controls S →
  ∀ p : TensorPrice.Price K Plane, p.d = dist →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
  ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
    (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
    controlled S v ≠ 0 ∧ wid p S * bits m + (1 - ε) * bits d ≤ p (controlled S v)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityContraction ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
variable {K : Type} [Field K]
section Generic
variable {I A X Y : Type} (L : Layout I X) (M : Layout I Y)
lemma splitPure {k : ((A × X) × Y) → K}
    (hk : (((Layout.atom none A).prod (L.map some)).prod (M.map some)).Pure k) :
    ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, k ((a, x), y) = u a * w (x, y) := by
  rcases isEmpty_or_nonempty ((A × X) × Y) with h | ⟨⟨⟨a₀, x₀⟩, y₀⟩⟩
  · exact ⟨0, 0, (L.prod M).pure_const 0, fun a x y => isEmptyElim ((a, x), y)⟩
  obtain ⟨s, c, f, hf, hk⟩ := hk
  have piece (i : Option I) : ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, f i ((a, x), y) = u a * w (x, y) := by
    cases i with
    | none =>
      refine ⟨fun a => f none ((a, x₀), y₀), _, (L.prod M).pure_const 1, fun a x y => ?_⟩
      rw [mul_one]
      exact hf _ _ _ (by simp)
    | some i =>
      refine ⟨fun _ => 1, fun z => f (some i) ((a₀, z.1), z.2), ?_, ?_⟩
      · apply Layout.At.pure (s := i)
        intro z z' h
        apply hf
        simpa using h
      · intro a x y
        rw [one_mul]
        exact hf _ _ _ (by simp)
  choose u w hw eq using piece
  refine ⟨fun a => c * ∏ i ∈ s, u i a, _, Layout.pure_prod (s := s) (fun i _ => hw i), ?_⟩
  intro a x y
  dsimp only
  rw [hk]
  simp_rw [eq, Finset.prod_mul_distrib, ← mul_assoc]
lemma contractRes [Fintype A] [Finite X] {T : A × X → K} {U : Y → K}
    (h : ((Layout.atom none A).prod (L.map some)).Res T (M.map some) U) :
    ∃ u : A → K, L.Res (fun x => ∑ a, T (a, x) * u a) M U := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨u, w, hw, hk⟩ := splitPure L M hk
  refine ⟨u, (Layout.res_iff ..).mpr ⟨w, hw, fun y => ?_⟩⟩
  rw [e, Fintype.sum_prod_type_right]
  simp_rw [hk, Finset.sum_mul, mul_assoc]
end Generic
section Controlled
variable (S : Finset Plane) (m d : Type)
def controlLayout : Layout Plane ((S → m) × d) :=
  (Layout.shared Subtype.val m).prod (Layout.atom tip d)
def exposeEquiv (X : Type) :
    ((X × (Option S → m)) × (d × d)) ≃
    (m × d) × (X × ((S → m) × d)) where
  toFun
  | ((x, f), (k, j)) => ((f none, k), (x, (f ∘ some, j)))
  invFun
  | ((c, k), (x, (g, j))) => ((x, Option.elim' c g), (k, j))
  left_inv := by
    rintro ⟨⟨x, f⟩, k, j⟩
    exact Prod.ext (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))) rfl
  right_inv := fun _ => rfl
abbrev supply [Finite m] [Finite d] (R : Raw K Plane) : Raw K (Option Plane) :=
  Raw.of
    ((Layout.atom none (m × d)).prod ((R.lay.prod (controlLayout S m d)).map some))
    (fun ((c, k), (x, (g, j))) => if g = (fun _ => c) ∧ k = j then R.val x else 0)
lemma supply_eq [Finite m] [Finite d] (R : Raw K Plane) :
    Obj.map some R.obj *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) m).obj *
        (Raw.edge K none (some tip) d).obj =
      (supply S m d R).obj := by
  rw [← Raw.map_obj, ← Raw.prod_obj, ← Raw.prod_obj]
  apply Raw.obj_eq.mpr
  refine .inl ⟨exposeEquiv S m d R.X, ?_, ?_⟩
  · rintro i ⟨⟨x, f⟩, k, j⟩ ⟨⟨x', f'⟩, k', j'⟩ h
    refine ⟨fun e => Prod.ext (h.1.2 none e) (h.2.1 e), fun a ea => ?_⟩
    refine ⟨h.1.1 a ea, fun s es => h.1.2 (some s) ?_, fun e => h.2.2 ?_⟩
    · exact ea.symm.trans (congrArg some es)
    · exact ea.symm.trans (congrArg some e)
  · rintro ⟨⟨x, f⟩, k, j⟩
    change R.val x * shared _ m K f * wire d K (k, j) =
      if f ∘ some = (fun _ => f none) ∧ k = j then R.val x else 0
    have h : (∀ a b, f a = f b) ↔ f ∘ some = (fun _ => f none) := by
      constructor
      · exact fun hf => funext fun s => hf _ _
      · intro hf
        have eq (a) : f a = f none := by
          cases a with
          | none => rfl
          | some s => exact congrFun hf s
        exact fun a b => (eq a).trans (eq b).symm
    simp only [shared, wire, h, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr and_comm rfl rfl
theorem contract [Fintype m] [Fintype d] {r x : Obj K Plane}
    (h : (Obj.map some r *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) m).obj *
        (Raw.edge K none (some tip) d).obj).Res (Obj.map some x)) :
    ∃ v : m → d → K, (r * controlled S v).Res x := by
  obtain ⟨R, rfl⟩ := r.exists_rep
  obtain ⟨X, rfl⟩ := x.exists_rep
  rw [supply_eq, ← Raw.map_obj, Obj.res_obj] at h
  obtain ⟨u, hu⟩ := contractRes (R.lay.prod (controlLayout S m d)) X.lay h
  refine ⟨fun c j => u (c, j), ?_⟩
  change (R.lay.prod (controlLayout S m d)).Res
    (fun (x, (g, j)) => R.val x * ∑ c, if g = (fun _ => c) then u (c, j) else 0) X.lay X.val
  convert hu using 1
  funext ⟨x, g, j⟩
  dsimp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change R.val x * (if g = (fun _ => c) then u (c, j) else 0) =
    ∑ k, (if g = (fun _ => c) ∧ k = j then R.val x else 0) * u (c, k)
  by_cases e : g = (fun _ => c) <;> simp [e, ite_mul]
end Controlled
lemma bits_words (n : ℕ) : bits (Fin n → Fin 2) = n := by
  rw [bits_fun]
  norm_num [bits_eq]
theorem of_inconsistent {S : Finset Plane} {p : TensorPrice.Price K Plane} {M : ℝ}
    {x y : Obj K Plane} {a b : ℕ} (hx : x ≠ 0)
    (h : (Obj.map some y *
        (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
        (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x))
    (hgap : p y + a * wid p S + b * M < p x) (N : ℕ) :
    ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
      (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
      controlled S v ≠ 0 ∧ wid p S * bits m + M * bits d ≤ p (controlled S v) := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (N * M / (p x - (p y + a * wid p S + b * M)))
  rw [div_lt_iff₀ (sub_pos.mpr hgap)] at hn
  have h' := (h.pow n).mul
    (Obj.Res.one (pow_ne_zero N (Raw.edge_ne K none (some tip) (Fin 2))))
  rw [mul_one, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add, Raw.edge_pow, Raw.label_pow] at h'
  obtain ⟨v, hv⟩ := contract S _ _ h'
  refine ⟨Fin (a * n) → Fin 2, Fin (b * n + N) → Fin 2,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, v, ?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le)
  · exact right_ne_zero_of_mul (hv.ne (pow_ne_zero n hx))
  · have le := (p.res hv).trans (p.mul_le ..)
    rw [p.pow, p.pow] at le
    rw [bits_words, bits_words, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    linarith
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityVertical ===
section
noncomputable section
open MeasureTheory Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel
open scoped Topology unitInterval
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
def UpSteps (g : Plane → ℝ) (a : Plane) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    g a + g a ≤ g (a + δ • !₂[1, ε]) + g (a + δ • !₂[-1, ε])
lemma derivative_nonneg {g : Plane → ℝ} {a : Plane} {D : Plane →L[ℝ] ℝ}
    (h : UpSteps g a) (hd : HasFDerivAt g D a) : 0 ≤ D tip := by
  obtain ⟨ε, hε, H⟩ := h
  have sum : 0 ≤ D !₂[1, ε] + D !₂[-1, ε] := by
    have t := fun z => (hd.hasLineDerivAt z).tendsto_slope_zero_right
    apply ge_of_tendsto ((t _).add (t _))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← smul_add]
    exact smul_nonneg (inv_nonneg.mpr (le_of_lt hδ)) (by linarith [H δ hδ])
  have he : !₂[1, ε] + !₂[-1, ε] = (ε + ε) • tip := by
    ext i; fin_cases i <;> simp
  rw [← map_add, he, map_smul, smul_eq_mul] at sum
  exact nonneg_of_mul_nonneg_right sum (by positivity)
variable {X : Type} [MetricSpace X] [CAT.Space X] {f : Plane → X}
lemma sq_shift (hf : Isometry f) (o : X) (a : Plane) (t : I) :
    dist o (f (a + (t : ℝ) • tip)) ^ 2 ≤
      (1 - (t : ℝ)) * dist o (f a) ^ 2 + t * dist o (f (a + tip)) ^ 2 - (1 - (t : ℝ)) * t := by
  have d : dist (f a) (f (a + tip)) = 1 := by
    rw [hf.dist_eq, dist_self_add_right, norm_tip]
  have e : f (a + (t : ℝ) • tip) = CAT.chord (f a) (f (a + tip)) t := by
    apply CAT.eq_chord
    · rw [d, hf.dist_eq, dist_self_add_left, norm_smul, norm_tip, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
    · rw [d, hf.dist_eq, dist_add_left, dist_comm, dist_eq_norm,
        show tip - (t : ℝ) • tip = (1 - (t : ℝ)) • tip by rw [sub_smul, one_smul],
        norm_smul, norm_tip, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  rw [e]
  simpa only [d, one_pow, mul_one] using CAT.cn (f a) (f (a + tip)) t o
lemma shift_ge_one (hf : Isometry f) (o : X) (a : Plane)
    (h : UpSteps (fun z => dist o (f z) ^ 2) a)
    (hd : DifferentiableAt ℝ (fun z => dist o (f z)) a) :
    1 ≤ dist o (f (a + tip)) := by
  let g (z) := dist o (f z) ^ 2
  let D := fderiv ℝ g a
  have hd' : HasFDerivAt g D a := (hd.pow 2).hasFDerivAt
  have hder : D tip + g a + (1 - 0) ≤ g (a + tip) := by
    apply le_of_tendsto ((((hd'.hasLineDerivAt tip).tendsto_slope_zero_right).add_const _).add
      (tendsto_const_nhds.sub nhdsWithin_le_nhds))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [smul_eq_mul, ← le_sub_iff_add_le, ← le_sub_iff_add_le, inv_mul_le_iff₀ ht.1]
    dsimp only [g]
    linear_combination sq_shift hf o a ⟨t, ht.1.le, ht.2⟩
  apply le_of_sq_le_sq _ dist_nonneg
  change 1 ^ 2 ≤ g (a + tip)
  linarith [derivative_nonneg h hd', show 0 ≤ g a from sq_nonneg _]
lemma vertical (hf : Isometry f) (o : X)
    (h : ∀ a : Plane, 0 < a 1 → UpSteps (fun z => dist o (f z) ^ 2) a) :
    1 ≤ dist o (f tip) := by
  let U := {a : Plane | 0 < a 1}
  let E := {a | DifferentiableAt ℝ (fun z => dist o (f z)) a}
  let F := {a | 1 ≤ dist o (f (a + tip))}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hE : Dense E :=
    Measure.dense_of_ae (μ := volume)
      ((LipschitzWith.dist_right o).comp hf.lipschitz).ae_differentiableAt
  have hF : IsClosed F :=
    isClosed_le continuous_const (continuous_const.dist
      (hf.continuous.comp (continuous_id.add continuous_const)))
  have sub : closure (U ∩ E) ⊆ F :=
    closure_minimal (fun a ha => shift_ge_one hf o a (h a ha.1) ha.2) hF
  have h0 : (0 : Plane) ∈ F := by
    rw [← zero_smul ℝ tip]
    refine hF.mem_of_tendsto (show Tendsto (fun t : ℝ => t • tip) (𝓝[>] 0) _
      from Continuous.continuousWithinAt (by fun_prop)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub (hU.inter_closure ⟨by simpa [U] using (show 0 < t from ht), hE _⟩)
  simpa [F] using h0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddPoint ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
def AddPoint : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : TensorPrice.Price K Plane, p.d = dist →
      ∀ M : ℝ,
        (∀ x y : Obj K Plane, x ≠ 0 → y ≠ 0 → ∀ a b : ℕ,
          (Obj.map some y *
            (Raw.label K (Option.map (Subtype.val : S → Plane)) (Fin 2)).obj ^ a *
            (Raw.edge K none (some tip) (Fin 2)).obj ^ b).Res (Obj.map some x) →
          p x ≤ p y + a * wid p S + b * M) →
        ∃ q : TensorPrice.Price K (Option Plane),
          q.pull some = p ∧
          wid q (insert none (S.image some)) ≤ wid p S ∧
          q.d none (some tip) ≤ M
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Strip ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel CAT
open AffineMap Set Filter Topology
open scoped unitInterval
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
section Propagate
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace X] [Space X]
private lemma map_line {f : E → X} (hf : Isometry f) (x y : E) (t : I) :
    f (lineMap x y (t : ℝ)) = chord (f x) (f y) t := by
  apply eq_chord
  · rw [hf.dist_eq, hf.dist_eq, dist_lineMap_left, Real.norm_of_nonneg t.2.1]
  · rw [hf.dist_eq, hf.dist_eq, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
private lemma propagate {f : E → X} (hf : Isometry f)
    {A : Set E} {z : X} {v x₀ : E} (hx₀ : A ∈ 𝓝 x₀)
    (hle : ∀ x ∈ A, dist z (f x) ≤ dist v x) (h₀ : dist z (f x₀) = dist v x₀) :
    ∀ x ∈ A, dist z (f x) = dist v x := by
  intro x hx
  have hex : ∃ y ∈ A, ∃ t ∈ Ioo (0 : ℝ) 1, lineMap y x t = x₀ := by
    have he : ∀ᶠ r in 𝓝 (1 : ℝ), lineMap x x₀ r ∈ A :=
      lineMap_continuous.continuousAt (by simpa)
    obtain ⟨r, hr, hy⟩ := he.exists_gt
    have hp : 0 < r := zero_lt_one.trans hr
    refine ⟨_, hy, 1 - r⁻¹, ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hr), by simp [hp]⟩, ?_⟩
    rw [lineMap_apply_one_sub, lineMap_lineMap_right, inv_mul_cancel₀ hp.ne', lineMap_apply_one]
  obtain ⟨y, hy, t, ht, rfl⟩ := hex
  have h := cn (f y) (f x) ⟨t, ht.1.le, ht.2.le⟩ z
  rw [← map_line hf, h₀, hf.dist_eq] at h
  have iden : dist v (lineMap y x t) ^ 2 =
      (1 - t) * dist v y ^ 2 + t * dist v x ^ 2 - (1 - t) * t * dist y x ^ 2 := by
    rw [lineMap_apply_module]
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  refine le_antisymm (hle _ hx) (le_of_sq_le_sq ?_ dist_nonneg)
  apply le_of_mul_le_mul_left _ ht.1
  linear_combination h - iden + mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (hle _ hy) 2) (sub_nonneg.mpr ht.2.le)
end Propagate
def reflY : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖!₂[x 0, -x 1]‖ = _
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
@[simp] lemma reflY_zero (x : Plane) : reflY x 0 = x 0 := rfl
@[simp] lemma reflY_one (x : Plane) : reflY x 1 = -x 1 := rfl
@[simp] lemma reflY_symm : reflY.symm = reflY := rfl
@[simp] lemma reflY_reflY (x : Plane) : reflY (reflY x) = x := reflY.left_inv _
lemma reflY_eq {x : Plane} (hx : x 1 = 0) : reflY x = x := by ext i; fin_cases i <;> simp [hx]
def vertical (a b : ℝ) : Set Plane := {x | x 0 ∈ Icc a b}
lemma convex_vertical (a b : ℝ) : Convex ℝ (vertical a b) :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
section Strip
variable {X : Type} [MetricSpace X] [Space X] {f g : Plane → X}
  {a b : ℝ}
theorem strip_chart (hf : Isometry f) (hg : Isometry g)
    (ha : a < 0) (hb : 0 < b)
    (e₁ : f !₂[a, 0] = g !₂[a, 0]) (e₂ : f !₂[b, 0] = g !₂[b, 0])
    (htip : dist (f tip) (g tip) = 2) :
    ∃ chart : Plane → X,
      (∀ x ∈ vertical a b, ∀ y ∈ vertical a b, dist (chart x) (chart y) = dist x y) ∧
      (∀ x ∈ vertical a b, 0 ≤ x 1 → chart x = f x) ∧
      (∀ x ∈ vertical a b, x 1 ≤ 0 → chart x = g (reflY x)) := by
  let g' := g ∘ reflY
  have hg' : Isometry g' := hg.comp reflY.isometry
  have agree (x : Plane) (hx : x ∈ vertical a b) (h : x 1 = 0) : f x = g' x := by
    simp only [g', Function.comp, reflY_eq h]
    change x 0 ∈ Icc a b at hx
    rw [← segment_eq_Icc (ha.trans hb).le, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, heq⟩ := hx
    have he : x = lineMap !₂[a, 0] !₂[b, 0] t := by
      rw [lineMap_apply_module] at heq ⊢
      ext i; fin_cases i
      · simpa using heq.symm
      · simp [h]
    rw [he, map_line hf _ _ ⟨t, ht⟩, map_line hg _ _ ⟨t, ht⟩, e₁, e₂]
  let A := vertical a b ∩ {x | 0 ≤ x 1}
  let B := vertical a b ∩ {x | x 1 ≤ 0}
  have short (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ B) :
      dist (f x) (g' y) ≤ dist x y := by
    have hc : ContinuousOn (fun t : ℝ => lineMap x y t 1) (Icc 0 1) := by
      simp only [lineMap_apply_module]
      fun_prop
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hc (a := 0) (b := 1)
      (show 0 ∈ Icc _ _ from ⟨by simpa using hy.2, by simpa using hx.2⟩)
    apply (dist_triangle _ (f (lineMap x y t)) _).trans
    rw [hf.dist_eq, agree _ ((convex_vertical _ _).lineMap_mem hx.1 hy.1 ht) hz, hg'.dist_eq,
      dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact le_of_eq (by ring)
  have coord (i : Fin 2) : Continuous (fun x : Plane => x i) := by fun_prop
  have hA : A ∈ 𝓝 tip := inter_mem
    ((coord 0).continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
    ((coord 1).continuousAt (Ici_mem_nhds (by simp)))
  have hB : B ∈ 𝓝 (reflY tip) := inter_mem
    ((coord 0).continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
    ((coord 1).continuousAt (Iic_mem_nhds (by simp)))
  have cross₁ : ∀ y ∈ B, dist (f tip) (g' y) = dist tip y := by
    refine propagate hg' hB (short _ (mem_of_mem_nhds hA)) ?_
    have neg : reflY tip = -tip := by ext i; fin_cases i <;> simp
    simp only [g', Function.comp, reflY_reflY, htip]
    rw [neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    simp
  have cross (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ B) :
      dist (f x) (g' y) = dist x y := by
    rw [dist_comm, dist_comm x y]
    exact propagate hf hA (fun x hx => by rw [dist_comm, dist_comm y]; exact short x hx y hy)
      (by rw [dist_comm, dist_comm y]; exact cross₁ y hy) x hx
  refine ⟨fun x => if 0 ≤ x 1 then f x else g' x, ?_, fun _ _ h => if_pos h, ?_⟩
  · intro x hx y hy
    dsimp only
    split_ifs with hx' hy' hy'
    · exact hf.dist_eq _ _
    · exact cross x ⟨hx, hx'⟩ y ⟨hy, le_of_not_ge hy'⟩
    · rw [dist_comm, cross y ⟨hy, hy'⟩ x ⟨hx, le_of_not_ge hx'⟩, dist_comm]
    · exact hg'.dist_eq _ _
  · intro x hx h
    dsimp only
    split
    · exact agree x hx (le_antisymm h ‹_›)
    · rfl
end Strip
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
class WidthLaw : Prop where
  eq_width {K X I : Type} [Field K] [Finite I] (p : TensorPrice.Price K X)
      (A : Finset X) (f : I → X) (hf : Set.range f = A) :
      wid p A = p.width f
  pair {K X : Type} [Field K] [DecidableEq X] (p : TensorPrice.Price K X) (x y : X) :
      wid p {x,y} = p.d x y
  triple {K X : Type} [Field K] [DecidableEq X] (p : TensorPrice.Price K X) (x y z : X) :
      wid p {x,y,z} ≤ (p.d x y + p.d y z + p.d z x) / 2
  mono {K X : Type} [Field K] (p : TensorPrice.Price K X) :
      Monotone (wid p)
  submod {K X : Type} [Field K] [DecidableEq X] (p : TensorPrice.Price K X)
      {A B : Finset X} (h : (A ∩ B).Nonempty) :
      wid p (A ∪ B) + wid p (A ∩ B) ≤ wid p A + wid p B
  flat {K X : Type} [Field K] [DecidableEq X] (p : TensorPrice.Price K X)
      (C : Set Plane) (hC : Convex ℝ C) (f : Plane → X)
      (hf : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y)
      (A : Finset Plane) (hA : (A : Set Plane) ⊆ C) :
      wid p (A.image f) = Flat.width A
namespace WidthLaw
variable [WidthLaw] {K X Y : Type} [Field K] [DecidableEq X] (p : TensorPrice.Price K X)
lemma image (A : Finset Y) (f : Y → X) :
    wid p (A.image f) = wid (p.pull f) A := by
  rw [eq_width p _ (f ∘ (Subtype.val : A → Y)) (by simp [Set.range_comp])]
  unfold wid
  rw [TensorPrice.Price.width_pull]
lemma plane_image (f : Plane → X) (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    (A : Finset Plane) :
    wid p (A.image f) = Flat.width A :=
  flat p Set.univ (convex_univ) f (fun x _ y _ => hf x y) A (Set.subset_univ _)
lemma plane (p : TensorPrice.Price K Plane) (hp : p.d = dist) (A : Finset Plane) :
    wid p A = Flat.width A := by
  simpa using plane_image p id (by rw [hp]; simp) A
lemma increment {A B : Finset X} (ha : A.Nonempty) (h : A ⊆ B) (x : X) :
    wid p (insert x B) - wid p B ≤ wid p (insert x A) - wid p A := by
  have hs : A ⊆ insert x A ∩ B := Finset.subset_inter (Finset.subset_insert _ _) h
  have hu : (insert x A ∪ B) = insert x B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr h]
  have hh := submod p (ha.mono hs)
  rw [hu] at hh
  linarith [mono p hs]
end WidthLaw
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityExchange ===
section
noncomputable section
open Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Topology unitInterval
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
variable {K X : Type} [Field K] [DecidableEq X]
def inc (p : TensorPrice.Price K X) (z : X) (A : Finset X) := wid p (insert z A) - wid p A
variable [WidthLaw] {p : TensorPrice.Price K X} {S : Finset X}
lemma diminish {A B : Finset X} {z : X} (ha : A.Nonempty) (h : A ⊆ B) :
    inc p z B ≤ inc p z A :=
  WidthLaw.increment p ha h z
lemma exchange {a b c z : X} (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (hf : inc p z ({a, b} ∪ S) ≤ 0) :
    inc p z {a, b} ≤ inc p z {a, c} := by
  have e : inc p c {a, b} ≤ inc p c {z, a, b} :=
    calc
      _ = _ := h
      _ ≤ inc p c (insert z ({a, b} ∪ S)) := sub_le_sub
        (WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))
        (sub_nonpos.mp hf)
      _ ≤ _ := diminish (Finset.insert_nonempty ..)
        (Finset.insert_subset_insert _ Finset.subset_union_left)
  calc
    _ ≤ inc p z {c, a, b} := by
      unfold inc at *
      rw [Finset.insert_comm c z] at e
      linarith only [e]
    _ ≤ inc p z {a, c} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
variable [MetricSpace X] (hd : p.d = dist)
include hd
lemma inc_le (a c z : X) :
    inc p z {a, c} ≤ (dist z a - dist a c + dist c z) / 2 := by
  have h := WidthLaw.triple p z a c
  rw [hd] at h
  rw [inc, WidthLaw.pair, hd]
  linarith only [h]
lemma opposite {a b b' : X} (hb : dist b b' = dist a b + dist a b') (z : X) :
    dist z a ≤ inc p z {a, b} + inc p z {a, b'} := by
  let A : Finset X := {z, a, b}
  let A' : Finset X := {z, a, b'}
  have hcap : {z, a} ⊆ A ∩ A' := by simp [A, A', Finset.insert_subset_iff]
  have hcup : {b, b'} ⊆ A ∪ A' := by simp [A, A', Finset.insert_subset_iff]
  have h := (add_le_add (WidthLaw.mono p hcup) (WidthLaw.mono p hcap)).trans
    (WidthLaw.submod p ((Finset.insert_nonempty ..).mono hcap))
  rw [WidthLaw.pair, WidthLaw.pair, hd, hb] at h
  rw [inc, inc, WidthLaw.pair, WidthLaw.pair, hd]
  dsimp only [A, A'] at h
  linarith only [h]
variable [CAT.Space X] {o : X} (hS : S.Nonempty) (ho : inc p o S ≤ 0)
include hS ho
lemma free (a b : X) (t : I) :
    inc p (CAT.chord a o t) ({a, b} ∪ S) ≤ 0 := by
  have hop : wid p (insert o ({a, b} ∪ S)) ≤ wid p ({a, b} ∪ S) :=
    sub_nonpos.mp ((diminish hS Finset.subset_union_right).trans ho)
  calc
    _ ≤ inc p (CAT.chord a o t) (insert o ({a, b} ∪ S)) := sub_le_sub
      (WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert ..))) hop
    _ ≤ inc p (CAT.chord a o t) {a, o} :=
      diminish (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
    _ ≤ 0 := (inc_le hd ..).trans (by
      rw [CAT.dist_chord_left, dist_comm o, CAT.dist_chord_right]
      exact le_of_eq (by ring))
lemma two_steps {a b b' c c' : X}
    (hb : dist b b' = dist a b + dist a b')
    (hc : dist a c = dist a c')
    (h : inc p c {a, b} = inc p c ({a, b} ∪ S))
    (h' : inc p c' {a, b'} = inc p c' ({a, b'} ∪ S)) :
    dist o a ^ 2 + dist o a ^ 2 ≤ dist o c ^ 2 + dist o c' ^ 2 := by
  have lower (t : I) :
      dist c a ^ 2 + dist c' a ^ 2 ≤
      dist c (CAT.chord a o t) ^ 2 + dist c' (CAT.chord a o t) ^ 2 := by
    let z := CAT.chord a o t
    have lo : dist a c + dist a c' ≤ dist c z + dist c' z := by
      have i := (exchange h (free hd hS ho _ _ t)).trans (inc_le hd a c z)
      have j := (exchange h' (free hd hS ho _ _ t)).trans (inc_le hd a c' z)
      linear_combination 2 * i + 2 * j + 2 * opposite hd hb z
    rw [hc] at lo
    rw [dist_comm c a, dist_comm c' a, hc]
    linarith only [pow_le_pow_left₀ (by positivity) lo 2,
      sq_nonneg (dist c z - dist c' z)]
  rw [dist_comm o a, dist_comm o c, dist_comm o c']
  suffices 2 * (1 - 0) * dist a o ^ 2 ≤ dist c o ^ 2 + dist c' o ^ 2 by
    linarith only [this]
  apply le_of_tendsto (show Tendsto (fun t => 2 * (1 - t) * dist a o ^ 2) (𝓝[>] 0) _
    from Continuous.continuousWithinAt (by fun_prop))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let u : I := ⟨t, ht.1.le, ht.2⟩
  apply le_of_mul_le_mul_left _ ht.1
  have ht0 : 0 < t := ht.1
  linear_combination lower u + CAT.cn a o u c + CAT.cn a o u c'
    + t * sq_nonneg (dist c a) + t * sq_nonneg (dist c' a)
omit hS ho
theorem separation {A : Finset Plane} (hA : Controls A)
    {f : Plane → X} (hf : Isometry f)
    (free : wid p (insert o (A.image f)) ≤ wid p (A.image f)) :
    1 ≤ dist o (f tip) := by
  apply vertical hf
  intro a ha
  obtain ⟨ε, hε, cone⟩ := cone_increment hA a ha
  refine ⟨ε, hε, ?_⟩
  intro δ hδ
  let b (s : ℝ) := a + δ • !₂[2 * s, 0]
  let c (s : ℝ) := a + δ • !₂[s, ε]
  have eq (s : ℝ) (hs : |s| = 1) :
      inc p (f (c s)) {f a, f (b s)} = inc p (f (c s)) ({f a, f (b s)} ∪ A.image f) := by
    have e := WidthLaw.plane_image p f (by rw [hd]; exact hf.dist_eq)
    unfold inc
    simpa only [← e, Finset.image_insert, Finset.image_union, Finset.image_singleton]
      using cone δ hδ s hs
  refine two_steps hd ((show A.Nonempty from ⟨_, hA.origin⟩).image f) (sub_nonpos.mpr free)
    ?_ ?_ (eq 1 (by simp)) (eq (-1) (by simp))
  · simp only [hf.dist_eq, b, dist_add_left, dist_self_add_right]
    have opp : (!₂[2 * (-1), 0] : Plane) = -!₂[2 * 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [opp, smul_neg, norm_neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num [two_mul]
  · simp only [hf.dist_eq, dist_self_add_right, norm_smul]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K : Type} [Field K]
structure CoreLaws (p : TensorPrice.Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ) : Prop where
  zero : t 0 = 0
  one : t 1 = 0
  res {x y} : Obj.Res x y → t y ≤ t x
  mul_le (x y) : t (x * y) ≤ t x + t y
  mul_page1 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page1 S) y) = t x + p y
  mul_page2 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page2 S) y) = t x + p y
structure Laws (p : TensorPrice.Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ)
    : Prop extends CoreLaws p t where
  wire (D : Type) [Finite D] [Nonempty D] :
    t (Raw.edge K (page1 S tip) (page2 S tip) D).obj = 2 * bits D
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate Filter Topology
variable {A : Type}
def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))
abbrev mirrorRaw (K : Type) [Field K] [Finite A]
    (a : A → Plane) (b : Plane) (S : Finset Plane) (D : Type) [Finite D] (n : ℕ) :
    Raw K Plane :=
  stamp (Layout.shared (Option.elim · b a) (Fin n → D))
    (fun (π : Equiv.Perm (Fin n)) x =>
      if ∀ i, x none ∘ π = x (some i) then (1 : K) else 0)
    (Subtype.val : S → Plane)
def Statement : Prop :=
  ∀ {K : Type} [Field K] [Finite K] {S : Finset Plane}, Controls S →
    ∀ (p : TensorPrice.Price K Plane), p.d = dist →
      ∃ t : Obj K (Pages S) → ℝ, Laws p t ∧
        ∀ {A : Type} [Finite A] [Nonempty A] (a : A → Plane) (b : Plane), b ∉ S →
          ∀ (D : Type) [Finite D] [Nonempty D],
            Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
              wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
              (𝓝 (t (Raw.label K (double a b S) D).obj))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldPages ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
def UnfoldPages : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : TensorPrice.Price K Plane, p.d = dist →
      ∀ {t : Obj K (Pages S) → ℝ}, Twist.Laws p t →
        ∀ u : Obj K (Pages S), u ≠ 0 →
          ∃ q : TensorPrice.Price K (Pages S),
            q.pull (page1 S) = p ∧ q.pull (page2 S) = p ∧
            q.d (page1 S tip) (page2 S tip) = 2 ∧ q u ≤ t u
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Presentation ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
abbrev rawAfter (q : ℕ) [Fact q.Prime] (n : ℕ) (S K₁ : Finset Plane)
    (b : Plane) : Raw (ZMod q) Plane :=
  Twist.mirrorRaw (ZMod q) (Subtype.val : K₁ → Plane) b S (ZMod q) n
variable {q : ℕ} [Fact q.Prime] {n : ℕ} {S K₁ : Finset Plane}
def place (S K₁ : Finset Plane) (p : (Fin n → ZMod q) × (Equiv.Perm (Fin n))) :
    (Option K₁ → (Fin n → ZMod q)) × (S → (Equiv.Perm (Fin n))) :=
  (fun i => i.elim (permuted p) (fun _ => p.1), fun _ => p.2)
omit [Fact q.Prime] in
lemma base_center (hs : 0 ∈ S) (hk : 0 ∈ K₁) :
    (baseView q n S K₁).center = baseView q n S K₁ :=
  sup_eq_left.mpr (by
    rintro s p p' ⟨hw, hp⟩ rfl
    exact Prod.ext (hw hk) (hp hs))
lemma place_view (b : Plane) :
    (rawAfter q n S K₁ b).lay.view.comap (place S K₁) =
    baseView q n S K₁ ⊔ View.copy b permuted := by
  apply View.ext; intro s p p'
  constructor
  · rintro ⟨hw, hp⟩
    exact ⟨⟨fun h => hw (some ⟨s, h⟩) rfl, fun h => hp ⟨s, h⟩ rfl⟩, hw none⟩
  · rintro ⟨⟨hw, hp⟩, hb⟩
    constructor
    · rintro (_ | i) he
      · exact hb he
      · exact hw (he ▸ i.property)
    · intro i he
      exact hp (he ▸ i.property)
omit [Fact q.Prime] in
lemma place_eq (x : Option K₁ → (Fin n → ZMod q)) (y : S → (Equiv.Perm (Fin n))) (Y : (Fin n → ZMod q)) (π : (Equiv.Perm (Fin n))) :
    place S K₁ (Y, π) = (x, y) ↔
      Y = x none ∘ π ∧ (∀ i, x none ∘ π = x (some i)) ∧ y = (fun _ => π) := by
  constructor
  · intro h
    obtain rfl : (place S K₁ (Y, π)).1 = x := congrArg Prod.fst h
    obtain rfl : (place S K₁ (Y, π)).2 = y := congrArg Prod.snd h
    simp [place, permuted, Function.comp_assoc]
  · rintro ⟨rfl, hi, rfl⟩
    refine Prod.ext (funext ?_) rfl
    rintro (_ | i)
    · simp [place, permuted, Function.comp_assoc]
    exact hi i
lemma push_place (b : Plane) :
    View.push (place S K₁) 1 = (rawAfter q n S K₁ b).val := by
  funext ⟨x, y⟩
  rw [View.push_apply, Fintype.sum_prod_type_right]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro π _
  simp only [place_eq, ite_and, Pi.one_apply, tmul_apply]
  rw [Fintype.sum_ite_eq']
  split_ifs <;> simp
theorem center_after (J : PlanePrice (trivAV (ZMod q)))
    (hs : 0 ∈ S) (hk : 0 ∈ K₁) (b : Plane) :
    J.center (baseView q n S K₁ ⊔ View.copy b permuted) =
    J.real (rawAfter q n S K₁ b).lay (rawAfter q n S K₁ b).val := by
  unfold Price.center FlexPrice.real
  rw [View.center_sup_left, base_center hs hk,
    J.cost_realize _ _ (place_view b), push_place b]
theorem center_base (J : PlanePrice (trivAV (ZMod q)))
    (hs : 0 ∈ S) (hk : 0 ∈ K₁) :
    J.center (baseView q n S K₁) =
    Flat.width K₁ * (n * Real.log q) + Flat.width S * Real.log (Nat.card (Equiv.Perm (Fin n))) := by
  let Y := View.copies K₁ (id : (Fin n → ZMod q) → (Fin n → ZMod q))
  let P := View.copies S (id : (Equiv.Perm (Fin n)) → (Equiv.Perm (Fin n)))
  rw [Price.center, base_center hs hk]
  rw [show baseView q n S K₁ = Y.prod P by rfl, J.cost_prod_one Y P]
  rw [J.cost_copies ⟨0, hk⟩, J.cost_copies ⟨0, hs⟩, ← WithBot.coe_add, WithBot.unbotD_coe]
  simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistForm ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv
variable {K N I : Type} [Field K] {S : Finset Plane}
abbrev ctr (S : Finset Plane) : S → Plane := Subtype.val
def action (S : Finset Plane) (σ : Perm N) : Pages S → Perm N :=
  Sum.elim (fun _ => 1) (fun _ => σ)
lemma action_mul (σ τ : Perm N) : action S (σ * τ) = action S σ * action S τ := by
  funext s
  cases s
  · exact (one_mul _).symm
  · rfl
lemma action_page1 (σ : Perm N) (x : Plane) : action S σ (page1 S x) = 1 := rfl
lemma action_page2 (σ : Perm N) (x : Plane) :
    action S σ (page2 S x) = if x ∈ S then 1 else σ := by
  split_ifs with h
  · rw [← page_eq h, action_page1]
  · rw [page2_of_notMem h]; rfl
abbrev placed (U : Raw K (Pages S)) (N : Type) : Layout Plane (N → U.X) :=
  (repeated U.lay N).map foldPages
lemma placed_page (f : Plane → Pages S) (hf : Function.LeftInverse foldPages f)
    (V : Raw K Plane) :
    placed (V.map f) N = repeated V.lay N := by
  change (Layout.pi (fun _ : N => V.lay.map f)).map foldPages = _
  simp only [Layout.map_pi, ← Layout.map_comp, hf.id, Layout.map_id]
variable [Fintype N] [Finite I] (π : I → Perm N)
abbrev packet (U : Raw K (Pages S)) (σ : Perm N) : (N → U.X) → K :=
  shuffle U.lay U.val (action S σ)
def twist (π : I → Perm N) (U : Raw K (Pages S)) : Obj K Plane :=
  tagObj (ctr S) (placed U N) (fun i => packet U (π i))
lemma packet_shift (U : Raw K (Pages S)) (σ τ : Perm N) (x) :
    packet U (σ * τ) x = packet U τ (pullLanes U.lay (action S σ) x) := by
  rw [packet, action_mul, shuffle_shift]
lemma packet_map (f : Plane → Pages S) (V : Raw K Plane) (σ : Perm N) :
    packet (V.map f) σ = shuffle V.lay V.val (action S σ ∘ f) :=
  shuffle_map V.lay _ _ _
variable [Nonempty ↥S]
lemma twist_ne [Nonempty I] {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    twist π U ≠ 0 :=
  (tagObj_ne _ _ _).mpr ⟨Classical.arbitrary I, shuffle_ne _ (Raw.obj_ne.mp h) _⟩
lemma twist_res {U V : Raw K (Pages S)} (h : U.obj.Res V.obj) :
    (twist π U).Res (twist π V) :=
  shuffle_res _ _ (Obj.res_obj.mp h) _ _ _
lemma twist_prod (U V : Raw K (Pages S)) :
    twist π (U.prod V) =
      tagObj (ctr S) ((placed U N).prod (placed V N))
        (fun i => tmul (packet U (π i)) (packet V (π i))) :=
  shuffle_prod U.lay V.lay _ _ _ _ _
lemma twist_one :
    twist π (Raw.one K (Pages S)) = (Raw.label K (ctr S) I).obj := by
  let V := Raw.one K Plane
  rw [← Raw.map_one (page1 S), twist, placed_page _ (fun _ => fold_page1)]
  simp_rw [packet_map, show ∀ σ : Perm N, action S σ ∘ page1 S = fun _ => 1 from fun _ => rfl,
    shuffle_const]
  rw [tagObj_const]
  change (Raw.pi (fun _ : N => V)).obj * _ = _
  simp [V]
lemma twist_factor1 (U : Raw K (Pages S)) (V : Raw K Plane) :
    twist π (U.prod (V.map (page1 S))) = twist π U * V.obj ^ Fintype.card N := by
  rw [twist_prod, placed_page _ (fun _ => fold_page1)]
  simp_rw [packet_map, show ∀ σ : Perm N, action S σ ∘ page1 S = fun _ => 1 from fun _ => rfl,
    shuffle_const]
  rw [tagObj_factor]
  congr 1
  change (Raw.pi (fun _ : N => V)).obj = _
  simp
lemma twist_factor2 (U : Raw K (Pages S)) (V : Raw K Plane) :
    twist π (U.prod (V.map (page2 S))) = twist π U * V.obj ^ Fintype.card N := by
  let τ (r : S → I) (s : Plane) := if h : s ∈ S then π (r ⟨s,h⟩) else 1
  rw [twist_prod, placed_page _ (fun _ => fold_page2)]
  symm
  rw [show V.obj ^ Fintype.card N = (Raw.pi (fun _ : N => V)).obj by simp]
  change tagObj (ctr S) (placed U N) (fun i => packet U (π i)) *
    (Raw.of (repeated V.lay N) (tpi (fun _ : N => V.val))).obj = _
  rw [← tagObj_factor]
  apply tagObj_control (fun r => (Equiv.refl _).prodCongr (pullEquiv V.lay (τ r)))
  · intro s r r' x x' hr h
    have e : τ r s = τ r' s := by
      unfold τ
      split
      · exact congrArg π (hr _ rfl)
      · rfl
    exact ⟨h.1, pull_related _ e h.2⟩
  · intro i z
    refine congrArg (_ * ·) (show tpi _ z.2 =
      packet (V.map (page2 S)) (π i) (pullLanes _ (τ (fun _ => i)) z.2) from ?_)
    rw [packet_map, ← shuffle_shift]
    have e : τ (fun _ => i) * (action S (π i) ∘ page2 S) = fun _ => π i := by
      funext; simp [τ, action_page2]; split <;> simp
    rw [e, shuffle_const]
abbrev full (N : Type) : Perm N → Perm N := id
lemma twist_pair (U V : Raw K (Pages S)) :
    ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (t : Perm N → X → K),
      twist π U * twist (full N) V = tagObj (ctr S) L t ∧
      ∀ σ, (Raw.of L (t σ)).obj = twist π (U.prod V) := by
  let L := (placed U N).prod (placed V N)
  let t (σ : Perm N) (i : I) := tmul (packet U (π i)) (packet V (σ * π i))
  let e : Perm N × I ≃ I × Perm N := {
    toFun z := (z.2, z.1 * π z.2)
    invFun z := (z.2 * (π z.1)⁻¹, z.1)
    left_inv _ := by simp
    right_inv _ := by simp }
  refine ⟨_, inferInstanceAs (Finite (_ × (S → I))), L.prod (Layout.shared (ctr S) I),
    fun σ => tag S (t σ), ?_, ?_⟩
  · rw [← tagObj_group, twist, twist, ← tagObj_prod, ← tagObj_reindex _ _ _ e]; rfl
  · intro σ
    change tagObj (ctr S) L (t σ) = _
    rw [twist_prod]
    refine tagObj_congr
      ((Equiv.refl _).prodCongr (pullEquiv V.lay (action S σ)))
      (fun s _ _ h => ⟨h.1, ((pull_local V.lay _).map foldPages) s h.2⟩)
      (fun i z => congrArg (_ * ·) (packet_shift V σ (π i) z.2))
variable {M : Type} [Fintype M]
lemma twist_congr (U : Raw K (Pages S)) (e : N ≃ M) :
    twist (full N) U = twist (full M) U := by
  symm
  rw [twist, ← tagObj_reindex _ _ _ e.permCongr, twist]
  refine tagObj_congr (Equiv.arrowCongr e.symm (Equiv.refl _))
    (fun _ _ _ h _ hs n => h _ hs (e n)) ?_
  intro σ x
  have h (s n) :
      action S (e.permCongr σ) s (e n) = e (action S σ s n) := by
    cases s
    · rfl
    · simp [action, Equiv.permCongr_apply]
  symm
  exact Fintype.prod_equiv e _ _ (fun n => congrArg U.val (pull_intertwine _ e h x n).symm)
def blocks (N M : Type) : Perm N × Perm M → Perm (N ⊕ M) :=
  fun z => sumCongr z.1 z.2
lemma twist_blocks (U : Raw K (Pages S)) :
    twist (blocks N M) U = twist (full N) U * twist (full M) U := by
  unfold twist
  rw [← tagObj_prod]
  refine tagObj_congr (Equiv.sumArrowEquivProdArrow N M U.X)
    (fun _ _ _ h => ⟨fun _ hs n => h _ hs (.inl n), fun _ hs m => h _ hs (.inr m)⟩) ?_
  intro σ x
  rw [packet, shuffle, Fintype.prod_sum_type, tmul_apply]
  congr 1
  · have h (s n) :
        action S (blocks N M σ) s (.inl n) = .inl (action S σ.1 s n) := by
      cases s <;> rfl
    exact Finset.prod_congr rfl (fun n _ => congrArg U.val (pull_intertwine _ Sum.inl h x n))
  · have h (s m) :
        action S (blocks N M σ) s (.inr m) = .inr (action S σ.2 s m) := by
      cases s <;> rfl
    exact Finset.prod_congr rfl (fun m _ => congrArg U.val (pull_intertwine _ Sum.inr h x m))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityMain ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
variable [WidthLaw] [PriceHull]
lemma bound {K : Type} [Field K] {S : Finset Plane} (hS : Controls S)
    {p : TensorPrice.Price K Plane} (hd : p.d = dist)
    (q : TensorPrice.Price K (Option Plane)) (hq : q.pull some = p)
    (hw : wid q (insert none (S.image some)) ≤ wid p S) :
    1 ≤ q.d none (some tip) := by
  classical
  obtain ⟨X, _, _, _, r, g, hrd, hg⟩ := PriceHull.hull q
  have isom : Isometry (g ∘ some) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    dsimp only [Function.comp_apply]
    rw [← hrd, ← TensorPrice.Price.d_pull, hg, ← TensorPrice.Price.d_pull, hq, hd]
  rw [← hg, TensorPrice.Price.d_pull, hrd]
  apply separation hrd hS isom
  rw [← Finset.image_image, ← Finset.image_insert, WidthLaw.image, WidthLaw.image, hg]
  exact hw.trans (by rw [WidthLaw.image, hq])
theorem controlledVectors (add : AddPoint) : ControlledVectors := by
  intro K _ hn S hS p hd ε hε N
  by_contra contra
  obtain ⟨q, hq, hw, ht⟩ := add hn hS p hd (1 - ε)
    (fun x y hx _ a b res => not_lt.mp fun gap => contra (of_inconsistent hx res gap N))
  exact (sub_lt_self (1 : ℝ) hε).not_ge ((bound hS hd q hq hw).trans ht)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Cross ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open CAT OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
def revealSite : Plane := !₂[-1, 1]
def reflected : Plane := !₂[-1, -1]
lemma reflY_reflected : reflY reflected = revealSite := by
  ext i; fin_cases i <;> simp [reflected, revealSite]
def axisSite (T : ℝ) : Plane := !₂[T - 1, 0]
def mixed (T : ℝ) (K₀ K₁ : Finset Plane) :=
  Flat.width (insert (axisSite T) K₁) - Flat.width K₁ -
    (Flat.width (insert (axisSite T) (insert reflected K₀)) -
      Flat.width (insert reflected K₀))
variable {T : ℝ} {K₀ K₁ S : Finset Plane}
lemma MirrorData.controls (h : MirrorData T K₀ K₁ S) : Controls S := by
  refine ⟨h.shared, h.lower, ?_⟩
  obtain ⟨a, b, ha, hb, ha', hb', -⟩ := h.axis
  refine ⟨_, ha', _, hb', fun he => ?_⟩
  have : a = b := congrArg (fun x : Plane => x 0) he
  linarith [h.one_le]
variable {K : Type} [Field K] [WidthLaw]
private lemma mixed_le_of_isometry {X : Type} [MetricSpace X] [Space X] [DecidableEq X]
    (h : MirrorData T K₀ K₁ S) (p : TensorPrice.Price K X) (hd : p.d = dist)
    {f g : Plane → X} (hf : Isometry f) (hg : Isometry g)
    (hag : ∀ x ∈ S, f x = g x) (htip : dist (f tip) (g tip) = 2) :
    mixed T K₀ K₁ + Flat.width K₁ ≤ wid p (insert (g revealSite) (K₁.image f)) := by
  have hT := h.one_le
  obtain ⟨a, b, ha, hb, ha', hb', hK⟩ := h.axis
  obtain ⟨chart, hd_chart, upper, lower⟩ :=
    strip_chart hf hg (by linarith : a < 0) (by linarith : 0 < b)
      (hag _ ha') (hag _ hb') htip
  have hD : axisSite T ∈ vertical a b := by
    change T - 1 ∈ Set.Icc _ _
    constructor <;> linarith
  have hr : reflected ∈ vertical a b := by
    change -1 ∈ Set.Icc _ _
    constructor <;> linarith
  have hB : ((insert reflected K₀ : Finset Plane) : Set Plane) ⊆ vertical a b := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hr fun _ hx => hK _ hx
  have him : (insert reflected K₀).image chart =
      insert (g revealSite) (K₀.image f) := by
    rw [Finset.image_insert, lower _ hr (by simp [reflected]), reflY_reflected]
    rw [Finset.image_congr (show Set.EqOn chart f K₀ from
      fun _ hx => upper _ (hK _ hx) (h.upper _ hx))]
  have hflat := WidthLaw.flat p _ (convex_vertical a b) chart (by rwa [hd])
  unfold mixed
  rw [← hflat _ hB, ← hflat (insert (axisSite T) (insert reflected K₀))
      (by rw [Finset.coe_insert]; exact Set.insert_subset hD hB),
    Finset.image_insert, him, upper _ hD (by simp [axisSite]),
    ← WidthLaw.plane_image p f (by rw [hd]; exact hf.dist_eq), Finset.image_insert]
  let V := g revealSite
  let D := f (axisSite T)
  have hs : insert V (K₀.image f) ⊆ insert V (K₁.image f) :=
    Finset.insert_subset_insert _ (Finset.image_subset_image h.subset)
  have hm : wid p (insert D (K₁.image f)) ≤ wid p (insert D (insert V (K₁.image f))) :=
    WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  linarith only [WidthLaw.increment p (Finset.insert_nonempty _ _) hs D, hm]
theorem mixed_le [PriceHull] (h : MirrorData T K₀ K₁ S)
    (p : TensorPrice.Price K Plane) (hd : p.d = dist) (q : TensorPrice.Price K (Pages S))
    (h₁ : q.pull (page1 S) = p) (h₂ : q.pull (page2 S) = p)
    (htip : q.d (page1 S tip) (page2 S tip) = 2) :
    mixed T K₀ K₁ + Flat.width K₁ ≤
      wid q (insert (page2 S revealSite) (K₁.image (page1 S))) := by
  classical
  obtain ⟨X, _, _, _, r, i, hd', rfl⟩ := PriceHull.hull q
  have iso (j : Plane → Pages S) (hj : (r.pull i).pull j = p) : Isometry (i ∘ j) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [← hd, ← hj, TensorPrice.Price.d_pull, TensorPrice.Price.d_pull, hd']
    rfl
  rw [TensorPrice.Price.d_pull, hd'] at htip
  rw [← WidthLaw.image, Finset.image_insert, Finset.image_image]
  exact mixed_le_of_isometry (g := i ∘ page2 S)
    h r hd' (iso (page1 S) h₁) (iso (page2 S) h₂)
    (fun x hx => congrArg i (page_eq hx)) htip
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Gain ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Flat.Cap MeasureTheory
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
variable {T : ℝ} {K₀ K₁ S : Finset Plane}
def cone := {P : Plane | 0 < P 0 ∧ P 0 < P 1}
def cut (T : ℝ) := cone ∩ {P | P 1 ≤ T * P 0}
def gain (P : Plane) := P 1 - P 0
lemma meas_cone : MeasurableSet cone := by
  rw [cone, Set.ofPred_and]
  exact MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
    (measurableSet_lt (by fun_prop) (by fun_prop))
lemma meas_cut (T : ℝ) : MeasurableSet (cut T) :=
  meas_cone.inter (measurableSet_le (by fun_prop) (by fun_prop))
lemma int_gain : Integrable gain angular :=
  Continuous.integrable_angular (by unfold gain; fun_prop)
def inc (T : ℝ) (K : Finset Plane) (P : Plane) :=
  support (insert (axisSite T) K) (reflY P) - support K (reflY P)
lemma pointwise {s r a b : ℝ} (ha : 0 ≤ a)
    (hs : 0 < s → r ≤ T * s → b ≤ a)
    (hz : 0 < s → s < r → a ≤ 0) (hT : 1 ≤ T) :
    (if (0 < s ∧ s < r) ∧ r ≤ T * s then r - s else 0) ≤
      max ((T - 1) * s) b - b -
      (max ((T - 1) * s) (max (r - s) a) - max (r - s) a) := by
  rcases le_or_gt s 0 with hs' | hs'
  · have : (T - 1) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) hs'
    grind
  grind
lemma integrand (h : MirrorData T K₀ K₁ S) (P : Plane) :
    (cut T).indicator gain P ≤ inc T K₁ P - inc T (insert reflected K₀) P := by
  have ne₀ : K₀.Nonempty := ⟨0, h.origin⟩
  have ne₁ := ne₀.mono h.subset
  have hax : ⟪axisSite T, reflY P⟫ = (T - 1) * P 0 := by
    simp [axisSite, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have href : ⟪reflected, reflY P⟫ = gain P := by
    simp [reflected, PiLp.inner_apply, Fin.sum_univ_two, gain]; ring
  rw [inc, inc, ins ne₁, ins (Finset.insert_nonempty ..), ins ne₀, hax, href]
  simp only [Set.indicator, cut, Set.mem_inter_iff, cone, Set.mem_ofPred_eq, gain]
  apply pointwise _ _ _ h.one_le
  · simpa using le_support h.origin (reflY P)
  · intro hs hr
    rw [support, dif_pos ne₁]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h.same_support (reflY P) hs (by simpa [neg_mul]) x hx
    rw [real_inner_comm x, real_inner_comm y] at hxy
    exact hxy.trans (le_support hy _)
  · intro hs hr
    rw [support, dif_pos ne₀]
    apply Finset.sup'_le
    intro x hx
    rw [real_inner_comm]
    exact h.zero_cone (reflY P) hs (by simpa using hr.le) x hx
lemma increment (T : ℝ) {K : Finset Plane} (hne : K.Nonempty) :
    Flat.width (insert (axisSite T) K) - Flat.width K = (∫ P, inc T K P ∂angular) ∧
    Integrable (inc T K) angular := by
  have hw {A : Finset Plane} (h : A.Nonempty) :
      Flat.width A = ∫ P, support A (reflY P) ∂angular := by
    rw [width_eq_angular h,
      (measurePreserving_angular reflY).integral_comp
        reflY.toHomeomorph.measurableEmbedding (support A)]
    simp [support, h]
  have hi {A : Finset Plane} (h : A.Nonempty) :
      Integrable (fun P => support A (reflY P)) angular := by
    apply Continuous.integrable_angular
    simp only [support, dif_pos h]
    exact Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  rw [hw (Finset.insert_nonempty ..), hw hne]
  exact ⟨(integral_sub (hi (Finset.insert_nonempty ..)) (hi hne)).symm,
    (hi (Finset.insert_nonempty ..)).sub (hi hne)⟩
theorem truncated_le_mixed (h : MirrorData T K₀ K₁ S) :
    (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
      ≤ mixed T K₀ K₁ := by
  change (∫ P in cut T, gain P ∂angular) ≤ _
  obtain ⟨w, i⟩ := increment T ⟨0, h.subset h.origin⟩
  obtain ⟨w', i'⟩ := increment T (Finset.insert_nonempty reflected K₀)
  rw [mixed, w, w', ← integral_sub i i', ← integral_indicator (meas_cut T)]
  exact integral_mono (int_gain.indicator (meas_cut _)) (i.sub i') (integrand h)
theorem full_le_truncated (hT : 0 < T) :
    (∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 4 / T ≤
      ∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular := by
  let e : Plane := !₂[1, 0]
  let strip := {P | |⟪e, P⟫| ≤ 1 / T}
  have me : MeasurableSet strip :=
    measurableSet_le (by fun_prop) measurable_const
  have mw : MeasurableSet (cone \ cut T) :=
    meas_cone.diff (meas_cut T)
  have hi := int_gain
  change (∫ P in cone, gain P ∂angular) - 4 / T ≤ ∫ P in cut T, gain P ∂angular
  rw [sub_le_comm, ← setIntegral_sdiff (meas_cut _) hi.integrableOn Set.inter_subset_left]
  calc
    _ ≤ ∫ _ in strip, (1 : ℝ) ∂angular := by
      rw [← integral_indicator mw, ← integral_indicator me]
      apply integral_mono_ae (hi.indicator mw) ((integrable_const _).indicator me)
      filter_upwards [ae_norm_angular] with P hnorm
      by_cases hm : P ∈ cone \ cut T
      · have hs : 0 < P 0 := hm.1.1
        have hex : T * P 0 < P 1 := lt_of_not_ge fun h => hm.2 ⟨hm.1, h⟩
        have hy : P 1 ≤ 1 := (le_abs_self _).trans (by
          simpa [hnorm] using PiLp.norm_apply_le P 1)
        have hm' : P ∈ strip := by
          have xe : ⟪e, P⟫ = P 0 := by simp [e, PiLp.inner_apply, Fin.sum_univ_two]
          change |⟪e, P⟫| ≤ 1 / T
          rw [xe, abs_of_pos hs, le_div_iff₀' hT]
          exact hex.le.trans hy
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        exact (sub_le_self _ hs.le).trans hy
      · rw [Set.indicator_of_notMem hm]
        simp only [Set.indicator]
        split <;> norm_num
    _ ≤ 4 / T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, div_eq_mul_one_div]
      exact angular_real_strip_le
        (by simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]) (by positivity)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Routing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K X I J : Type} [Field K]
lemma label_join [Finite I] [Finite J] (f : I → X) (g : J → X)
    (D : Type) [Finite D] {i : I} {j : J} (h : f i = g j) :
    ((Raw.label K f D).obj * (Raw.label K g D).obj).Res
      (Raw.label K (Sum.elim f g) D).obj := by
  let L := Layout.shared (Sum.elim f g) D
  rw [← Raw.prod_obj, Obj.res_obj]
  let u := tmul (shared I D K) (shared J D K)
  let e (x : I ⊕ J → D) := (x ∘ Sum.inl, x ∘ Sum.inr)
  let test (x : I ⊕ J → D) := if x (.inl i) = x (.inr j) then (1 : K) else 0
  have ht : L.At (f i) test := fun _ _ r => by
    unfold test
    rw [r (.inl i) rfl, r (.inr j) h]
  change ((Layout.shared f D).prod (Layout.shared g D)).Res u L (shared (I ⊕ J) D K)
  suffices shared (I ⊕ J) D K = fun x => u (e x) * test x by
    rw [this]
    exact Layout.res_pull_mul _ (fun _ _ _ r =>
      ⟨fun a => r (.inl a), fun b => r (.inr b)⟩) ht.pure
  funext x
  have eq : (∀ a b, x a = x b) ↔
      (∀ a b, x (.inl a) = x (.inl b)) ∧
      (∀ a b, x (.inr a) = x (.inr b)) ∧ x (.inl i) = x (.inr j) := by
    refine ⟨fun g => ⟨fun _ _ => g .., fun _ _ => g .., g ..⟩, ?_⟩
    rintro ⟨g₁, g₂, g₃⟩
    have hh : ∀ a, x a = x (.inl i) :=
      Sum.rec (fun _ => g₁ ..) (fun _ => (g₂ _ j).trans g₃.symm)
    exact fun a b => (hh a).trans (hh b).symm
  simp only [u, e, tmul_apply, shared, eq, test, Function.comp_apply,
    and_assoc, ite_mul, zero_mul, one_mul, ← ite_and]
lemma edge_route (a b c : X) (D : Type) [Finite D] [Nonempty D] :
    ((Raw.edge K a b D).obj * (Raw.edge K c b D).obj).Res (Raw.edge K a c D).obj := by
  simp only [Raw.edge_label]
  refine Obj.Res.trans (label_join _ _ D (i := true) (j := true) ?_) (Raw.label_drop K ?_)
  · rfl
  rintro _ ⟨t, rfl⟩
  cases t
  · exact ⟨.inl false, rfl⟩
  · exact ⟨.inr false, rfl⟩
lemma supply_pages {S : Finset Plane} [Nonempty ↥S] (x : Obj K (Pages S)) :
    ∃ y z, (Obj.map (page1 S) y * Obj.map (page2 S) z).Res x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1, 1, Obj.Res.zero _⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  have : Nonempty r.X := ⟨(r.exists_ne hx).choose⟩
  let a := Classical.arbitrary ↥S
  have : Finite r.lay.supp := r.lay.finite_supp
  let f : Option r.lay.supp → Plane := (Option.elim · a.val (fun s => foldPages s.val))
  let y := (Raw.label K f r.X).obj
  refine ⟨y, y, ?_⟩
  simp only [y, ← Raw.map_obj, Raw.map_label]
  refine Obj.Res.trans (label_join _ _ _ (i := none) (j := none) ?_) (r.format _ ?_)
  · exact page_eq a.property
  · intro s hs
    cases s with
    | inl b => exact ⟨.inl (some ⟨_, hs⟩), rfl⟩
    | inr b => exact ⟨.inr (some ⟨_, hs⟩), page2_of_notMem b.property⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistTagPrice ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K S B X I : Type} [Field K] [Finite B] [Finite X]
lemma tagObj_eq_stamp [Fintype I] (b : B → S) (L : Layout S X) (t : I → X → K) :
    tagObj b L t = (stamp L t b).obj := by
  unfold stamp tagObj
  congr 2
  funext z
  simp [tag, finsum_eq_sum_of_fintype]
variable [Nonempty B] [Finite I]
lemma tag_lower [PriceCorrespondence] (copy : CopyLaw) [Nonempty I]
    (p : TensorPrice.Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (r : ℝ) (hne : ∀ i, (Raw.of L (t i)).obj ≠ 0)
    (he : ∀ i, p (Raw.of L (t i)).obj = r) :
    p.width b * bits I + r ≤ p (tagObj b L t) := by
  let := Fintype.ofFinite I
  let M := Layout.shared b I
  let d i : (B → I) → K := fun z => if z = fun _ => i then 1 else 0
  let u i := tmul (t i) (d i)
  have hd (i) : (Raw.of M (d i)).obj ≠ 0 :=
    Raw.obj_ne.mpr fun h =>
      one_ne_zero ((show d i (fun _ => i) = 1 from if_pos rfl).symm.trans (congrFun h _))
  have hu (i) : u i ≠ 0 :=
    (Raw.obj_ne (r := (Raw.of L (t i)).prod (Raw.of M (d i)))).mp
      (mul_ne_zero (hne i) (hd i))
  have cost (i) : p (Raw.of (L.prod M) (u i)).obj = r := by
    have hd0 : p (Raw.of M (d i)).obj = 0 :=
      p.pure_cost _ (Layout.pure_eq M.local_id (M.local_const _ _))
    change p ((Raw.of L (t i)).obj * (Raw.of M (d i)).obj) = _
    rw [p.mul (hne i) (hd i), hd0, he, add_zero]
  have atTag (i : I) (z) (hz : u i z ≠ 0) : z.2 = fun _ => i := by
    by_contra h
    exact hz (by simp [u, d, h])
  have read (c) : Reads (L.prod M) u (b c) := by
    intro i j x y hx hy h
    have := h.2 c rfl
    rwa [atTag _ _ hx, atTag _ _ hy] at this
  rw [tagObj_eq_stamp]
  let w := (Fintype.card I : ℝ)⁻¹
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have avg (x : ℝ) : ∑ _i : I, w * x = x := by simp [w, hc]
  let q : Rates K S := ⟨_, PriceCorrespondence.rates p⟩
  have h : p.width b * (-(∑ _i : I, w * Real.logb 2 w)) +
      ∑ i, w * p (Raw.of (L.prod M) (u i)).obj ≤ p (stamp L t b).obj :=
    (copy q (L.prod M) u b read).2 (fun _ => w) (fun _ => inv_nonneg.mpr (by positivity))
      (fun i _ => hu i) (by simpa using avg 1)
  simp only [cost, avg] at h
  simpa [w, bits, Nat.card_eq_fintype_card, Real.logb_inv] using h
lemma tag_partition {F D : Type} [Finite F] [Nonempty F] [Finite D] [Nonempty D]
    (p : TensorPrice.Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (f : I → F) (sites : D → S)
    (hs : (L.prod (Layout.shared b I)).supp ⊆ Set.range sites)
    (hne : tagObj b L t ≠ 0) :
    ∃ a : F,
      tagObj b L (fun i : {i // f i = a} => t i) ≠ 0 ∧
      p (tagObj b L t) ≤
        p (tagObj b L (fun i : {i // f i = a} => t i)) + p.width sites * bits F := by
  let := Fintype.ofFinite F
  let u (a : F) := tag B (fun i => if f i = a then t i else 0)
  let c := Classical.arbitrary B
  have h : tag B t = ∑ a, u a := by
    funext (x, r)
    simp only [u, Finset.sum_apply, tag_formula _ _ _ c]
    split
    · simp [ite_apply]
    · simp
  unfold tagObj at hne ⊢
  rw [h] at hne ⊢
  obtain ⟨a, nz, ha⟩ := p.sum_hit _ _ _ hs hne
  let Ia := {i // f i = a}
  let e (z : X × (B → Ia)) : X × (B → I) := (z.1, fun c => z.2 c)
  have he : (L.prod (Layout.shared b Ia)).Local (L.prod (Layout.shared b I)) e :=
    fun _ _ _ h => ⟨h.1, fun _ h' => congrArg Subtype.val (h.2 _ h')⟩
  have inj : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst X (B → I)) h)
      (funext fun c => Subtype.ext (congrFun (congrArg Prod.snd h) c))
  have on (z) : u a (e z) = tag B (fun i : Ia => t i) z := by
    rcases z with ⟨x, r⟩
    simp only [u, e, tag_formula _ _ _ c, Subtype.val_inj, (r c).property, ite_true]
  have off : ∀ z ∉ Set.range e, u a z = 0 := by
    rintro ⟨x, r⟩ hr
    rw [show u a _ = _ from tag_formula _ x r c]
    split
    · next h =>
        split
        · next h' =>
            exact (hr ⟨(x, fun _ => ⟨r c, h'⟩), Prod.ext rfl (funext h).symm⟩).elim
        · rfl
    · rfl
  have res := (tensorClass_eq.mp (tensorClass_embed he inj on off)).1
  exact ⟨a, res.ne nz, ha.trans (by gcongr; exact p.res res)⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistControlled ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
variable {K I X N C : Type} [Field K] (S : Finset Plane)
def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom tip X) v
def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))
variable [Finite X] [Nonempty ↥S] (v : I → X → K)
lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv S (expand v (id : (N → I) → (N → I))) = cv S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2
lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv S (expand v (blocksList A w)) = cv S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl
lemma inhabited_of_cv [Finite I] (h : cv S v ≠ 0) : Nonempty I := by
  obtain ⟨i, _⟩ := (tagObj_ne _ _ _).mp h
  exact ⟨i⟩
variable [Finite I]
abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}
def cvType {n : ℕ} (t : I → Fin (n+1)) :=
  cv S (expand v (Subtype.val : WordsOf t → Fin n → I))
open Filter
lemma cv_select (h : cv S v ≠ 0) (p : TensorPrice.Price K Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (t : I → Fin (n+1)),
      Nonempty (WordsOf t) ∧
      n * (p (cv S v) - ε) ≤ p (cvType S v t) := by
  let sites : Option S → Plane := (Option.elim · tip (ctr S))
  have hw := p.width_nonneg sites
  let δ : ℝ := ε / (1 + p.width sites)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : p.width sites * δ ≤ ε := by
    calc
      _ ≤ (1 + p.width sites) * δ := by linarith
      _ = ε := by unfold δ; field_simp
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop 0).and (eventually_bits_types I hδ)).exists
  let L := Layout.atom tip (Fin n → X)
  let u := expand v (id : (Fin n → I) → _)
  have hu : tagObj (ctr S) L u = cv S v ^ n := by
    simpa only [cv, Fintype.card_fin] using cv_pow S v (Fin n)
  have hs : (L.prod (Layout.shared (ctr S) (Fin n → I))).supp ⊆ Set.range sites := by
    rintro s ⟨_, _, hs⟩
    by_contra h
    exact hs ⟨fun e => (h ⟨none, e.symm⟩).elim, fun i e => (h ⟨some i, e.symm⟩).elim⟩
  obtain ⟨t, hz, ht⟩ := tag_partition p _ _ u wordType _ hs (by rw [hu]; exact pow_ne_zero _ h)
  refine ⟨n, hn, t, inhabited_of_cv S _ hz, ?_⟩
  rw [hu, p.pow] at ht
  have hb' : p.width sites * bits (I → Fin (n+1)) ≤ ε * n := by
    apply (mul_le_mul_of_nonneg_left hb hw).trans
    rw [← mul_assoc]
    gcongr
  change _ ≤ p (cvType S v t) + _ at ht
  linarith only [hb', ht]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistCost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K N I : Type} [Field K] {S : Finset Plane} [Fintype N] [Finite I]
variable (p : TensorPrice.Price K Plane) (π : I → Perm N)
def cost (x : Obj K (Pages S)) : ℝ :=
  if x = 0 then 0 else p (twist π (Quotient.out x)) - wid p S * bits I
lemma cost_zero : cost p π (0 : Obj K (Pages S)) = 0 := if_pos rfl
variable [Nonempty ↥S]
lemma cost_eq {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    cost p π U.obj = p (twist π U) - wid p S * bits I := by
  have hout : (Quotient.out U.obj).obj = U.obj := Quotient.out_eq _
  have he : p (twist π (Quotient.out U.obj)) = p (twist π U) :=
    le_antisymm (p.res (twist_res π (by rw [hout]; exact .refl _)))
      (p.res (twist_res π (by rw [hout]; exact .refl _)))
  rw [cost, if_neg h, he]
variable [Nonempty I]
lemma cost_one : cost p π (1 : Obj K (Pages S)) = 0 := by
  rw [← Raw.one_obj, cost_eq p π one_ne_zero, twist_one, p.label]
  exact sub_self _
omit [Nonempty I] in
private lemma res_ne {x y : Obj K (Pages S)} (h : x.Res y) (hy : y ≠ 0) :
    cost p π y ≤ cost p π x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  rw [cost_eq p π hy, cost_eq p π (h.ne hy)]
  gcongr
  exact p.res (twist_res π h)
lemma cost_nonneg (x : Obj K (Pages S)) : 0 ≤ cost p π x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact (cost_zero p π).ge
  · simpa only [cost_one] using res_ne p π (Obj.Res.one hx) one_ne_zero
lemma cost_res {x y : Obj K (Pages S)} (h : x.Res y) : cost p π y ≤ cost p π x := by
  obtain rfl | hy := eq_or_ne y 0
  · exact (cost_zero p π).le.trans (cost_nonneg p π x)
  · exact res_ne p π h hy
lemma cost_factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    cost p π (x * Obj.map f y) = cost p π x + Fintype.card N * p y := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  have h : (U.prod (V.map f)).obj ≠ 0 := by simpa using And.intro hx hy
  have eq : twist π (U.prod (V.map f)) = twist π U * V.obj ^ Fintype.card N := by
    rcases hf with rfl | rfl
    · exact twist_factor1 π U V
    · exact twist_factor2 π U V
  rw [← Raw.map_obj, ← Raw.prod_obj, cost_eq p π h, eq,
    p.mul (twist_ne π hx) (pow_ne_zero _ hy), p.pow, cost_eq p π hx]
  ring
lemma cost_bound (x : Obj K (Pages S)) :
    ∃ C : ℝ, ∀ (N : Type) [Fintype N], cost p (full N) x ≤ Fintype.card N * C := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp [cost_zero]⟩
  obtain ⟨y, z, h⟩ := supply_pages x
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.mp (h.ne hx)
  refine ⟨p y + p z, ?_⟩
  intro M _
  have a := cost_factor (S := S) (y := y) p (full M) one_ne_zero (by simpa using hy) (.inl rfl)
  rw [one_mul, cost_one, zero_add] at a
  apply (cost_res p _ h).trans
  rw [cost_factor _ _ hy (by simpa using hz) (.inr rfl), a, mul_add]
section LaneChange
variable {M : Type} [Fintype M]
lemma cost_congr (x : Obj K (Pages S)) (e : N ≃ M) :
    cost p (full N) x = cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · rw [hx, cost_zero, cost_zero]
  rw [cost_eq _ _ hx, cost_eq _ _ hx, twist_congr U e,
    bits, bits, Nat.card_congr e.permCongr]
lemma cost_blocks (x : Obj K (Pages S)) :
    cost p (blocks N M) x = cost p (full N) x + cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx, cost_zero]
  simp only [cost_eq _ _ hx, twist_blocks]
  rw [p.mul (twist_ne _ hx) (twist_ne _ hx), bits_prod]
  ring
end LaneChange
variable [PriceCorrespondence] (copy : CopyLaw)
include copy
lemma cost_pair (x y : Obj K (Pages S)) :
    cost p π (x * y) ≤ cost p π x + cost p (full N) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa [cost_zero] using cost_nonneg p (full N) y
  obtain rfl | hy := eq_or_ne y 0
  · simpa [cost_zero] using cost_nonneg p π x
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  obtain ⟨X, _, L, t, htag, ht⟩ := twist_pair π U V
  have hn : (U.prod V).obj ≠ 0 := mul_ne_zero hx hy
  have h : wid p S * bits (Perm N) + p (twist π (U.prod V)) ≤
      p (twist π U) + p (twist (full N) V) := by
    apply le_trans _ (p.mul_le _ _)
    rw [htag]
    exact tag_lower copy p _ _ _ _
      (fun σ => by rw [ht]; exact twist_ne π hn) (fun σ => congrArg _ (ht σ))
  rw [← Raw.prod_obj, cost_eq _ _ hn, cost_eq _ _ hx, cost_eq _ _ hy]
  linarith only [h]
lemma cost_list_le (x : Obj K (Pages S)) :
    cost p π x ≤ cost p (full N) x := by
  simpa only [one_mul, cost_one, zero_add] using cost_pair p π copy 1 x
lemma cost_add (x : Obj K (Pages S)) (m n : ℕ) :
    cost p (full (Fin m)) x + cost p (full (Fin n)) x ≤ cost p (full (Fin (m + n))) x := by
  rw [← cost_blocks, ← cost_congr p x finSumFinEquiv]
  exact cost_list_le p _ copy x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistLimit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K : Type} [Field K] {S : Finset Plane} (p : TensorPrice.Price K Plane)
def twistPrice (x : Obj K (Pages S)) : ℝ :=
  -sInf ((fun n => -cost p (full (Fin n)) x / n) '' Set.Ici 1)
variable [PriceCorrespondence] [Nonempty ↥S] (copy : CopyLaw)
include copy
lemma twistPrice_limit (x : Obj K (Pages S)) :
    Tendsto (fun n => cost p (full (Fin n)) x / n) atTop (𝓝 (twistPrice p x)) ∧
      ∀ n, 0 < n → cost p (full (Fin n)) x / n ≤ twistPrice p x := by
  obtain ⟨C, hC⟩ := cost_bound p x
  have hb : BddBelow (Set.range fun n => -cost p (full (Fin n)) x / n) := by
    refine ⟨min (-C) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine (min_le_left _ _).trans ?_
    dsimp only
    rw [neg_div, neg_le_neg_iff, div_le_iff₀' (by positivity : 0 < (n:ℝ))]
    simpa using hC (Fin n)
  have hs : Subadditive (fun n => -cost p (full (Fin n)) x) := by
    intro m n
    simpa only [← neg_add, neg_le_neg_iff] using cost_add p copy x m n
  rw [show twistPrice p x = -hs.lim by rw [twistPrice, Subadditive.lim]]
  constructor
  · simpa only [neg_div, neg_neg] using (hs.tendsto_lim hb).neg
  · intro n hn
    rw [← neg_le_neg_iff, neg_neg, ← neg_div]
    exact hs.lim_le_div hb hn.ne'
lemma cost_le {N I : Type} [Fintype N] [Nonempty N] [Finite I] [Nonempty I]
    (π : I → Perm N) (x : Obj K (Pages S)) :
    cost p π x ≤ Fintype.card N * twistPrice p x := by
  apply (cost_list_le p π copy x).trans
  rw [cost_congr p x (Fintype.equivFin N)]
  exact (div_le_iff₀' (by positivity)).mp ((twistPrice_limit p copy x).2 _ Fintype.card_pos)
lemma twistPrice_laws : CoreLaws p (twistPrice (S := S) p) := by
  have lim := fun x : Obj K (Pages S) => (twistPrice_limit p copy x).1
  have factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
      {f} (hf : f = page1 S ∨ f = page2 S) :
      twistPrice p (x * Obj.map f y) = twistPrice p x + p y := by
    refine tendsto_nhds_unique (lim _) (((lim x).add_const _).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cost_factor _ _ hx hy hf, Fintype.card_fin, add_div, mul_div_cancel_left₀]
    positivity
  exact {
    zero := tendsto_nhds_unique (lim _) (by simp [cost_zero])
    one := tendsto_nhds_unique (lim _) (by simp [cost_one])
    res := fun h => le_of_tendsto_of_tendsto' (lim _) (lim _) fun n =>
      div_le_div_of_nonneg_right (cost_res p _ h) (Nat.cast_nonneg _)
    mul_le := fun x y => le_of_tendsto_of_tendsto' (lim _) ((lim x).add (lim y)) fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (cost_pair p _ copy _ _) (Nat.cast_nonneg _)
    mul_page1 := fun hx hy => factor hx hy (.inl rfl)
    mul_page2 := fun hx hy => factor hx hy (.inr rfl) }
variable {A : Type} [Finite A]
omit copy [PriceCorrespondence] in
lemma twist_mirror (a : A → Plane) (b : Plane) (hb : b ∉ S) (D : Type) [Finite D] (n : ℕ) :
    twist (full (Fin n)) (Raw.label K (double a b S) D) = (mirrorRaw K a b S D n).obj := by
  rw [twist, mirrorRaw, ← tagObj_eq_stamp]
  apply tagObj_congr (Equiv.piComm (fun (_ : Fin n) (_ : Option A) => D))
  · intro s x y h i hi
    have e : s = foldPages (double a b S i) := by
      rw [hi]; cases i <;> simp [double]
    exact funext fun k => h _ e.symm k i rfl
  · intro σ x
    let y := pullLanes (Layout.shared (double a b S) D) (action S σ) x
    change (∏ k, shared (Option A) D K (y k)) = _
    have cond (z : Option A → D) : (∀ i j, z i = z j) ↔ ∀ i, z none = z (some i) := by
      refine ⟨fun h i => h .., fun h i j => ?_⟩
      have h' (i) : z none = z i := by cases i; rfl; exact h _
      exact (h' i).symm.trans (h' j)
    simp only [shared, cond, y, pull_shared, double, Option.elim_none, Option.elim_some,
      Function.comp_apply, action_page1, Perm.one_apply, action_page2, if_neg hb,
      Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
    exact if_congr forall_comm rfl rfl
lemma mirror_limit (a : A → Plane) (b : Plane) (hb : b ∉ S)
    (D : Type) [Finite D] [Nonempty D] :
    Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
      wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
      (𝓝 (twistPrice p (Raw.label K (double a b S) D).obj)) :=
  (twistPrice_limit p copy _).1.congr (fun n => by
    rw [cost_eq _ _ (Raw.label_ne _ _ _), twist_mirror _ _ hb])
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMatching ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open Equiv
variable {K N D I X : Type} [Field K] {S : Finset Plane}
abbrev spanWire (K : Type) [Field K] (S : Finset Plane) (D : Type) [Finite D] :=
  Raw.edge K (page1 S tip) (page2 S tip) D
section Contract
variable [Fintype N] [Fintype D] (htip : tip ∉ S)
include htip
lemma contract_packet (σ : Perm N) (l r : N → D → K) :
    ∑ z : N → D × D, packet (spanWire K S D) σ z *
      (∏ n, l n (z n).1 * r n (z n).2) =
        ∏ n, ∑ d : D, l n d * r (σ n) d := by
  have h (n) :
      ∑ d : D, l n d * r (σ n) d =
        ∑ z : D × D, wire D K z * (l n z.1 * r (σ n) z.2) := by
    simp [Fintype.sum_prod_type, wire]
  simp_rw [h]
  rw [Fintype.prod_sum]
  let L := Layout.wire (page1 S tip) (page2 S tip) D
  apply Fintype.sum_equiv (pullEquiv L (action S σ))
  intro z
  rw [Finset.prod_mul_distrib (f := fun n => wire D K _)]
  apply congrArg (_ * ·)
  have eq (n) : (pullEquiv L (action S σ)) z n = ((z n).1, (z (σ n)).2) := by
    apply Prod.ext
    · exact (pull_rel L (action S σ) z (page1 S tip) n).1 rfl
    · have := (pull_rel L (action S σ) z (page2 S tip) n).2 rfl
      rw [action_page2, if_neg htip] at this
      exact this
  simp only [eq, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun n => r n (z n).2)]
lemma match_cv {C : Type} [Finite C] [Finite X] [Nonempty ↥S]
    (v : I → X → K) (w : C → N → I) (π : C × C → Perm N)
    (l r : N → X → D → K)
    (h : ∀ c n x y,
      ∑ d : D, l n x d * r (π c n) y d = v (w c.1 n) x * v (w c.2 (π c n)) y) :
    (twist π (spanWire K S D)).Res (cv S (expand v w) ^ 2) := by
  let f (p : (N → D × D) × (N → X) × (N → X)) :=
    ∏ n, l n (p.2.1 n) (p.1 n).1 * r n (p.2.2 n) (p.1 n).2
  let M := Layout.atom tip (N → X)
  have hf : ((placed (spanWire K S D) N).prod (M.prod M)).At tip f := by
    intro p q e
    apply congrArg f
    refine Prod.ext (funext fun n => ?_) (Prod.ext (e.2.1 rfl) (e.2.2 rfl))
    exact Prod.ext ((e.1 _ fold_page1 n).1 rfl) ((e.1 _ fold_page2 n).2 rfl)
  rw [twist, pow_two, cv, ← tagObj_prod]
  refine tagObj_res _ _ _ hf.pure ?_
  rintro c ⟨x, y⟩
  symm
  refine (contract_packet htip (π c) (fun n => l n (x n)) (fun n => r n (y n))).trans ?_
  simp only [h, Finset.prod_mul_distrib, tmul_apply, expand, tpi_apply]
  rw [Equiv.prod_comp (π c) (fun n => v (w c.2 n) (y n))]
end Contract
lemma lane_pairing {A : Type} {n : ℕ} {t : I → Fin (n+1)} [Nonempty (WordsOf t)]
    (τ : I → Perm A) (left right : A → WordsOf t) :
    ∃ σ : Perm (A × Fin n), ∀ z,
      (right (σ z).1).val (σ z).2 = (left z.1).val z.2 ∧
      (σ z).1 = τ ((left z.1).val z.2) z.1 := by
  let base := Classical.arbitrary (WordsOf t)
  choose l hl using fun a => perm_of_wordType_eq ((left a).property.trans base.property.symm)
  choose r hr using fun a => perm_of_wordType_eq (base.property.trans (right a).property.symm)
  let middle : Perm (A × Fin n) :=
    (Equiv.prodComm ..).trans <|
      ((Equiv.refl _).prodShear (τ ∘ base.val)).trans (Equiv.prodComm ..)
  refine ⟨((Equiv.refl _).prodShear l).trans
    (middle.trans ((Equiv.refl _).prodShear r)), ?_⟩
  rintro ⟨a, j⟩
  rw [← hl]
  exact ⟨hr _ _, rfl⟩
lemma systems [Finite K] [Nonempty ↥S] [Finite I] [Finite X] (htip : tip ∉ S)
    (v : I → X → K) {n : ℕ} (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (π : (A → WordsOf t) × (A → WordsOf t) → Perm (A × Fin n)),
      (twist π (spanWire K S (X ⊕ X))).Res ((cvType S v t ^ Fintype.card A) ^ 2) := by
  let := Fintype.ofFinite X
  let A := X → X → K
  let := Fintype.ofFinite A
  let τ (i : I) : Perm A := Equiv.subLeft (fun x y => v i x * v i y)
  choose π hπ using fun c : (A → WordsOf t) × (A → WordsOf t) =>
    lane_pairing τ c.1 c.2
  refine ⟨A, inferInstance, inferInstance, π, ?_⟩
  rw [cvType, ← cv_blocks]
  let δ (x y : X) := if x = y then (1 : K) else 0
  let l (a : A) (x : X) := Sum.elim (δ x) (a x)
  let r (b : A) (y : X) := Sum.elim (fun x => b x y) (δ y)
  have contract (a b : A) (x y : X) :
      ∑ d, l a x d * r b y d = b x y + a x y := by
    simp [Fintype.sum_sum_type, l, r, δ]
  refine match_cv htip _ _ _ (fun z => l z.1) (fun z => r z.1) ?_
  intro c z x y
  simp only [contract, blocksList]
  rw [(hπ c z).1, (hπ c z).2]
  exact sub_add_cancel _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistWire ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
variable {K : Type} [Field K] {S : Finset Plane}
section Comparison
variable {p : TensorPrice.Price K Plane} {t : Obj K (Pages S) → ℝ} (h : CoreLaws p t)
include h
lemma wire_upper (hS : Controls S) (hp : p.d = dist) (D : Type) [Finite D] [Nonempty D] :
    t (spanWire K S D).obj ≤ 2 * bits D := by
  let x := (Raw.edge K tip 0 D).obj
  have hx : x ≠ 0 := Raw.edge_ne _ _ _ _
  have e : t (Obj.map (page1 S) x) = p x := by
    simpa [h.one] using h.mul_page1 one_ne_zero hx
  have r : (Obj.map (page1 S) x * Obj.map (page2 S) x).Res (spanWire K S D).obj := by
    simp only [x, ← Raw.map_obj, Raw.map_edge, ← page_eq hS.origin]
    exact edge_route _ _ _ _
  apply (h.res r).trans
  rw [h.mul_page2 (by simpa using hx) hx, e]
  simp [x, p.edge, hp, two_mul]
private lemma t_nonneg (x) : 0 ≤ t x :=
  h.zero.ge.trans (h.res (.zero x))
lemma wire_compare (D : Type) [Finite D] [Nonempty D] (hD : 0 < bits D)
    (E : Type) [Finite E] [Nonempty E] :
    t (spanWire K S E).obj ≤
      (bits E + bits D) * (t (spanWire K S D).obj / bits D) := by
  have pw (x) (n : ℕ) : t (x^n) ≤ n * t x := by
    induction n with
    | zero => simp [h.one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (h.mul_le _ _).trans (by gcongr)
  let b := ⌈bits E / bits D⌉₊
  have res : ((spanWire K S D).obj ^ b).Res (spanWire K S E).obj := by
    unfold spanWire
    rw [Raw.edge_pow, Raw.edge_label, Raw.edge_label]
    apply Raw.label_le_bits
    rw [bits_fun, Nat.card_fin, ← div_le_iff₀ hD]
    exact Nat.le_ceil _
  have hb : (b : ℝ) ≤ bits E / bits D + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg _) hD.le)).le
  apply ((h.res res).trans (pw _ _)).trans
  rw [mul_div_left_comm, mul_comm _ ((_ + _) / _), add_div, div_self hD.ne']
  exact mul_le_mul_of_nonneg_right hb (t_nonneg h _)
end Comparison
section TypeEstimate
variable [PriceCorrespondence] [Finite K] [Nonempty ↥S]
variable {I X : Type} [Finite I] [Finite X] [Nonempty X]
variable (copy : CopyLaw) (htip : tip ∉ S) (p : TensorPrice.Price K Plane)
include copy htip
lemma wire_type (v : I → X → K) {n : ℕ} (hn : 0 < n)
    (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    2 * (p (cvType S v t) - wid p S * bits (WordsOf t)) ≤
      n * twistPrice p (spanWire K S (X ⊕ X)).obj := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨A, _, _, π, res⟩ := systems htip v t
  have hc := cost_le p copy π (spanWire K S (X ⊕ X)).obj
  have ne : (spanWire K S (X ⊕ X)).obj ≠ 0 := Raw.edge_ne _ _ _ _
  rw [cost_eq _ _ ne, bits_prod, bits_fun, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] at hc
  have h := p.res res
  rw [p.pow, p.pow, Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card A)
  linarith only [hc, h]
lemma wire_cv [Nonempty I] (v : I → X → K) (h : cv S v ≠ 0) :
    2 * (p (cv S v) - wid p S * bits I) ≤ twistPrice p (spanWire K S (X ⊕ X)).obj := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn, t, _, ht⟩ := cv_select S v h p (half_pos hε)
  have hb : bits (WordsOf t) ≤ n * bits I := by
    let := Fintype.ofFinite I
    rw [show (n:ℝ) = Nat.card (Fin n) by simp, ← bits_fun, bits_le_iff, rpow_bits,
      Nat.cast_le]
    exact Fintype.card_subtype_le _
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ wid p S from p.width_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  linarith only [hb', ht, wire_type copy htip p v hn t]
end TypeEstimate
lemma cv_eq_controlled (S : Finset Plane) {I X : Type} [Fintype I] [Finite X]
    (v : I → X → K) : cv S v = Capacity.controlled S v := by
  rw [cv, tagObj, Capacity.controlled, Raw.obj_eq]
  refine Or.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2, h.1⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag S v (x, r) = ∑ i, if r = fun _ => i then v i x else 0
  simp [tag, finsum_eq_sum_of_fintype]
variable [PriceCorrespondence] [Finite K]
lemma wire_price (copy : CopyLaw) (cap : Capacity.ControlledVectors)
    (hS : Controls S) (p : TensorPrice.Price K Plane) (hp : p.d = dist)
    (D : Type) [Finite D] [Nonempty D] :
    twistPrice p (spanWire K S D).obj = 2 * bits D := by
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  have h := twistPrice_laws (S := S) p copy
  refine le_antisymm (wire_upper h hS hp D) ?_
  rcases (bits_nonneg D).eq_or_lt with hz | hD
  · rw [← hz, mul_zero]
    exact t_nonneg h _
  let r := twistPrice p (spanWire K S D).obj / bits D
  rw [← le_div_iff₀ hD]
  by_contra! hr : r < 2
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 2 * (1 - ε) - r :=
    ⟨(2 - r) / 4, by linarith, by linarith⟩
  let bound := (1 + bits D) * r / (2 * (1 - ε) - r)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2:ℝ) ^ bound)
  have hK : ¬ NumberField K := fun _ => not_finite K
  obtain ⟨I, X, _, _, _, _, hcard, v, hv, hc⟩ := cap hK hS p hp ε hε N
  have hX : (1 + bits D) * r < bits X * (2 * (1 - ε) - r) := by
    rw [← div_lt_iff₀ hgap, ← not_le, bits_le_iff, not_le]
    exact hN.trans_le (by exact_mod_cast hcard)
  have be : bits (X ⊕ X) = 1 + bits X := by
    rw [bits_eq, bits_eq, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) (by positivity)]
    norm_num
  rw [← cv_eq_controlled] at hv hc
  have hwire : 2 * (p (cv S v) - wid p S * bits I) ≤ (1 + bits X + bits D) * r := by
    rw [← be]
    exact (wire_cv copy hS.tip_notMem p v hv).trans (wire_compare h D hD _)
  linarith only [hwire, hc, hX]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
theorem statement [PriceCorrespondence] (copy : CopyLaw) (cap : Capacity.ControlledVectors) :
    Statement := by
  intro K _ _ S hS p hp
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  refine ⟨twistPrice p, ⟨twistPrice_laws p copy, ?_⟩, ?_⟩
  · exact wire_price copy cap hS p hp
  · intro A _ _ a b hb D _ _
    exact mirror_limit p copy a b hb D
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitFinite ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate TensorClass
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
variable {K S : Type} [Field K] [Nonempty S]
private lemma finite_pair (x y : Obj K S) :
    ∃ s : Finset S, Nonempty s ∧
      x ∈ Set.range (Obj.map (Subtype.val : s → S)) ∧
      y ∈ Set.range (Obj.map (Subtype.val : s → S)) := by
  classical
  let e : S := Classical.ofNonempty
  let s := insert e (x.finite_supp.toFinset ∪ y.finite_supp.toFinset)
  refine ⟨s, ⟨e, Finset.mem_insert_self ..⟩, (obj_range ..).mpr ?_, (obj_range ..).mpr ?_⟩ <;>
    intro i hi <;> exact ⟨⟨i, by simp [s, hi]⟩, rfl⟩
private lemma compare_finite [Finite S] (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : TensorPrice.Price K S, q x ≤ q y) :
    ∃ n : ℕ, 0 < n ∧ ((coin K S * y) ^ n).Res (x ^ n) := by
  have tx : AsymptoticOrder {x} {y} := AsymptoticOrder.of_prices _ _ (Set.finite_singleton _) (.singleton hx)
    (Set.finite_singleton _) (.singleton hy) (by simpa using h)
  have base (z : Obj K S) : Obj.base (RingHom.id K) z = z := by
    obtain ⟨_, rfl⟩ := z.exists_rep
    rfl
  obtain ⟨n, hn, m, hm, res⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (PowerComparison.powers (x := x) (RingHom.id K) nf hy
        (by simpa only [base] using tx) 1 one_pos)).exists
  have hm' : m ≤ 2 ^ n := by
    rw [Real.rpow_one] at hm
    exact_mod_cast hm
  refine ⟨n, hn, tensorClass_le.mp ?_⟩
  rw [tensorClass_pow, tensorClass_pow, tensorClass_mul, coin, diag_fin, mul_pow,
    ← Nat.cast_pow]
  refine res.trans ?_
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact nsmul_le_nsmul_left (TensorClass.nonneg _) hm'
lemma compare (nf : ¬ NumberField K) {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ q : TensorPrice.Price K S, q x ≤ q y) :
    ∃ s : Finset S, ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧
      (((Raw.label K (Subtype.val : s → S) (Fin 2)).obj * y ^ m) ^ n).Res ((x ^ m) ^ n) := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  refine ⟨s, fun m => ?_⟩
  simp only [ne_eq, Obj.map_eq_zero] at hx hy
  obtain ⟨n, hn, r⟩ :=
    compare_finite nf (pow_ne_zero m hx) (pow_ne_zero m hy) fun q => by
      obtain ⟨g, hg⟩ := Function.Injective.hasLeftInverse
        (Subtype.val_injective (p := (· ∈ s)))
      specialize h (q.pull g)
      rw [TensorPrice.Price.pull_apply, TensorPrice.Price.pull_apply, Obj.leftInverse_map hg x,
        Obj.leftInverse_map hg y] at h
      rw [q.pow, q.pow]
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  refine ⟨n, hn, ?_⟩
  have eq : Obj.map (Subtype.val : s → S) (coin K s) = _ :=
    (Raw.map_obj ..).symm.trans (congrArg Raw.obj (Raw.map_label ..))
  simpa only [map_pow, map_mul, eq, Function.comp_id] using r.map Subtype.val
private lemma max_finite [Finite S] (p : TensorPrice.Price K S) (x y : Obj K S) :
    ∃ z, z.Res x ∧ z.Res y ∧ p z ≤ max (p x) (p y) + p.width id * bits Bool := by
  obtain ⟨_, _, L, t, hr, ht⟩ := (readingRules K S).exists_rep (cond · (tensorClass x) (tensorClass y))
  let z := (Raw.of L (∑ j, t j)).obj
  have hz : tensorClass z = tensorClass x + tensorClass y :=
    (direct L t hr).trans (by simp [ht])
  refine ⟨z, tensorClass_le.mp ?_, tensorClass_le.mp ?_, ?_⟩
  · rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _)
  · rw [hz]; exact le_add_of_nonneg_left (TensorClass.nonneg _)
  · obtain ⟨j, hj⟩ := p.summation L t id (by simp)
    refine hj.trans (add_le_add ?_ le_rfl)
    cases j
    · exact (p.res (tensorClass_le.mp (ht false).le)).trans (le_max_right _ _)
    · exact (p.res (tensorClass_le.mp (ht true).le)).trans (le_max_left _ _)
lemma max_probe (p : TensorPrice.Price K S) (x y : Obj K S) :
    ∃ B, ∀ n : ℕ, ∃ z, z.Res (x ^ n) ∧ z.Res (y ^ n) ∧
      p z ≤ n * max (p x) (p y) + B := by
  obtain ⟨s, hs, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := finite_pair x y
  let i : s → S := Subtype.val
  let q := p.pull i
  refine ⟨q.width id * bits Bool, fun n => ?_⟩
  obtain ⟨z, hx, hy, h⟩ := max_finite q (x ^ n) (y ^ n)
  refine ⟨Obj.map i z, ?_, ?_, ?_⟩
  · rw [← map_pow]; exact hx.map i
  · rw [← map_pow]; exact hy.map i
  · rw [q.pow, q.pow, ← mul_max_of_nonneg _ _ (Nat.cast_nonneg _)] at h
    exact h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitTheorem ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
variable {K S : Type} [Field K]
section
structure Bounds (K S : Type) [Field K] where
  rel : Obj K S → ℝ → Prop
  ne {x r} : rel x r → x ≠ 0
  one : rel 1 0
  mul {x y r u} : rel x r → rel y u → rel (x * y) (r + u)
instance : CoeFun (Bounds K S) (fun _ => Obj K S → ℝ → Prop) := ⟨Bounds.rel⟩
def Consistent (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u → y.Res x → r ≤ u
structure Page (L U : Bounds K S) (A : Obj K S) (R : ℝ) where
  space : Type
  nonempty : Nonempty space
  price : TensorPrice.Price K space
  site : space → S
  lower {x} : x ≠ 0 → L (Obj.map site x) (price x)
  upper {x} : x ≠ 0 → U (Obj.map site x) (price x)
  anchored : ∃ x, Obj.map site x = A ∧ price x = R
end
variable {L U : Bounds K S} {A T : Obj K S} {R M : ℝ}
private lemma Bounds.pow (B : Bounds K S) {x r} (hx : B x r) (n : ℕ) :
    B (x ^ n) (n * r) := by
  induction n with
  | zero => simpa using B.one
  | succ n ih => simpa [pow_succ, add_mul] using B.mul ih hx
private lemma Bounds.prod (B : Bounds K S) {ι : Type} (s : Finset ι)
    (x : ι → Obj K S) (r : ι → ℝ) (h : ∀ i, B (x i) (r i)) :
    B (∏ i ∈ s, x i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.one
  | insert i _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact B.mul (h i) ih
private def Stronger (L U : Bounds K S) : Prop :=
  ∀ ⦃x y : Obj K S⦄ ⦃r u : ℝ⦄, L x r → U y u →
    (∀ q : TensorPrice.Price K S, q x ≤ q y) → r ≤ u
private lemma stronger (nf : ¬ NumberField K) (hc : Consistent L U)
    (o : S) (edges : ∀ s, ∃ r, U (Raw.edge K s o (Fin 2)).obj r) :
    Stronger L U := by
  intro x y r u hx hy cmp
  have : Nonempty S := ⟨o⟩
  obtain ⟨s, hs⟩ := compare nf (L.ne hx) (U.ne hy) cmp
  choose c edge using edges
  let C := ∑ i : s, c i
  let z := ∏ i : s, (Raw.edge K i.val o (Fin 2)).obj
  have hz : U z C := U.prod _ _ _ fun i => edge i
  have rz := OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring (K := K) (S := S) |>.tree (Subtype.val : s → S)
    Subtype.val (fun _ : s => o) (fun _ h i j => (h i).trans (h j).symm) (Fin 2)
  by_contra! he
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (r - u))
  obtain ⟨n, hn, h⟩ := hs m
  have hp := hc (L.pow (L.pow hx m) n) (U.pow (U.mul hz (U.pow hy m)) n)
    (((rz.mul (.refl _)).pow n).trans h)
  rw [mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n)] at hp
  linarith only [hp, (div_lt_iff₀ (sub_pos.mpr he)).mp hm]
private def Penalty (L U : Bounds K S) (f : TensorPrice.Price K S → ℝ) : Prop :=
  (∀ q, 0 ≤ f q) ∧ ∃ B, ∀ n : ℕ,
    ∃ x y r u, L x r ∧ U y u ∧ u - r ≤ B ∧ ∀ q : TensorPrice.Price K S, n * f q ≤ q y - q x
private lemma penalty_zero : Penalty L U 0 :=
  ⟨fun _ => le_rfl, 0, fun _ => ⟨_, _, _, _, L.one, U.one, by simp, by simp⟩⟩
private lemma Penalty.add {f g} (hf : Penalty L U f) (hg : Penalty L U g) :
    Penalty L U (f + g) := by
  obtain ⟨f0, B, hf⟩ := hf
  obtain ⟨g0, C, hg⟩ := hg
  refine ⟨fun q => add_nonneg (f0 q) (g0 q), B + C, fun n => ?_⟩
  obtain ⟨_, _, _, _, x, y, b, ef⟩ := hf n
  obtain ⟨_, _, _, _, x', y', c, eg⟩ := hg n
  refine ⟨_, _, _, _, L.mul x x', U.mul y y', ?_, fun q => ?_⟩
  · rw [add_sub_add_comm]
    exact add_le_add b c
  · rw [q.mul (U.ne y) (U.ne y'), q.mul (L.ne x) (L.ne x'),
      add_sub_add_comm, Pi.add_apply, mul_add]
    exact add_le_add (ef q) (eg q)
private lemma Penalty.nsmul {f} (hf : Penalty L U f) (n : ℕ) :
    Penalty L U (n • f) := by
  induction n with
  | zero => simpa using penalty_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hf
private lemma gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hR : 0 < R) (B : ℝ) :
    ∃ n m : ℕ, 0 < (n : ℝ) ∧ n * a + B < m * R ∧ m * R < n * b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((|B| + R) / (b - a))
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let x := (n * a + |B|) / R
  refine ⟨n, ⌊x⌋₊ + 1, hp, ?_, ?_⟩
  · push_cast
    exact lt_of_le_of_lt (add_le_add le_rfl (le_abs_self _))
      ((div_lt_iff₀ hR).mp (Nat.lt_floor_add_one x))
  · push_cast
    have hx : 0 ≤ x := by unfold x; positivity
    linarith only [(le_div_iff₀ hR).mp (Nat.floor_le hx),
      (div_lt_iff₀ (sub_pos.mpr hab)).mp hn]
private lemma approx (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M)
    {f} (hf : Penalty L U f) {ε} (hε : 0 < ε) :
    ∃ q : TensorPrice.Price K S, q A = R ∧ q T + f q ≤ M + ε := by
  obtain ⟨hf0, B, cert⟩ := hf
  have hM : 0 ≤ M := hc L.one hT (fun q => by simpa using q.nonneg T)
  obtain ⟨n, m, hn, hm, hm'⟩ := gap hM (lt_add_of_pos_right M hε) hR B
  obtain ⟨x, y, r, u, hx, hy, bound, hf⟩ := cert n
  have hb : u + n * M < r + m * R := by linarith only [hm, bound]
  have := mt (hc (L.mul hx (L.pow hA m)) (U.mul hy (U.pow hT n))) hb.not_ge
  push Not at this
  obtain ⟨p, hp⟩ := this
  have split (q : TensorPrice.Price K S)
      (h : q (y * T ^ n) < q (x * A ^ m)) :
      n * (q T + f q) < m * q A := by
    rw [q.mul (U.ne hy) (U.ne (U.pow hT n)),
      q.mul (L.ne hx) (L.ne (L.pow hA m)), q.pow, q.pow] at h
    linarith only [h, hf q]
  have ha : 0 < p A := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hn.le (add_nonneg (p.nonneg T) (hf0 p))) (split p hp))
    (Nat.cast_nonneg _)
  let q := p.scale (R / p A) (div_pos hR ha).le
  have qa : q A = R := div_mul_cancel₀ R ha.ne'
  refine ⟨q, qa, ?_⟩
  have h := split q (mul_lt_mul_of_pos_left hp (div_pos hR ha))
  rw [qa] at h
  exact le_of_lt ((mul_lt_mul_iff_right₀ hn).mp (h.trans hm'))
private lemma selecting (hc : Stronger L U)
    (hA : L A R) (hR : 0 < R) (hT : U T M) :
    ∃ l : Ultrafilter (TensorPrice.Price K S),
      (∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q A = R) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q T ≤ M + ε) ∧
      (∀ f, Penalty L U f → Tendsto f (l : Filter (TensorPrice.Price K S)) (𝓝 0)) := by
  let I := {f // Penalty L U f} × {ε : ℝ // 0 < ε}
  have : Nonempty I := ⟨⟨0, penalty_zero⟩, ⟨1, one_pos⟩⟩
  let F (i : I) := principal {q : TensorPrice.Price K S | q A = R ∧ q T + i.1.val q ≤ M + i.2}
  have hd : Directed (· ≥ ·) F := by
    rintro ⟨⟨f, hf⟩, ε⟩ ⟨⟨g, hg⟩, δ⟩
    refine ⟨(⟨_, hf.add hg⟩, ⟨min ε.val δ.val, lt_min ε.property δ.property⟩),
      principal_mono.mpr ?_, principal_mono.mpr ?_⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_right (hg.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_left _ _)))⟩
    · exact fun ⦃q⦄ h => ⟨h.1, (add_le_add le_rfl (le_add_of_nonneg_left (hf.1 q))).trans
        (h.2.trans (add_le_add le_rfl (min_le_right _ _)))⟩
  have : NeBot (iInf F) := iInf_neBot_of_directed' hd
    fun i => principal_neBot_iff.mpr (approx hc hA hR hT i.1.2 i.2.2)
  obtain ⟨l, hl⟩ := (iInf F).exists_ultrafilter_le
  have ev {f} (hf : Penalty L U f) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q A = R ∧ q T + f q ≤ M + ε :=
    le_principal_iff.mp (hl.trans (iInf_le F (⟨_, hf⟩, ⟨ε, hε⟩)))
  refine ⟨l, ((ev penalty_zero one_pos).mono fun _ h => h.1),
    (fun ε hε => (ev penalty_zero hε).mono fun _ h => by simpa using h.2), fun f hf => ?_⟩
  refine tendsto_order.2 ⟨fun _ hb => Eventually.of_forall fun q => hb.trans_le (hf.1 q),
    fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / b)
  filter_upwards [ev (hf.nsmul n) one_pos] with q hq
  by_contra! h
  have : n * b ≤ M + 1 := calc
    (n : ℝ) * b ≤ (n : ℝ) * f q := by gcongr
    _ = (n • f) q := by simp
    _ ≤ _ := (le_add_of_nonneg_left (q.nonneg T)).trans hq.2
  exact this.not_gt ((div_lt_iff₀ hb).mp hn)
private lemma Page.penalty (p : Page L U A R)
    {x y : Obj K p.space} (hy : y ≠ 0) (h : p.price x ≤ p.price y) :
    Penalty L U (fun q => max ((q.pull p.site) x - (q.pull p.site) y) 0) := by
  let := p.nonempty
  obtain ⟨B, hB⟩ := max_probe p.price x y
  refine ⟨fun _ => le_max_right .., B, fun n => ?_⟩
  obtain ⟨z, hx, hy', hz⟩ := hB n
  have hn := pow_ne_zero n hy
  refine ⟨_, _, _, _, p.lower hn, p.upper (hy'.ne hn), ?_, fun q => ?_⟩
  · rwa [max_eq_right h, ← TensorPrice.Price.pow, ← sub_le_iff_le_add'] at hz
  · let q' := q.pull p.site
    change (n : ℝ) * max (q' x - q' y) 0 ≤ q' z - q' (y ^ n)
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub, ← q'.pow, ← q'.pow]
    exact max_le (sub_le_sub_right (q'.res hx) _) (sub_nonneg.mpr (q'.res hy'))
private lemma Page.tendsto_eval (p : Page L U A R) (hR : 0 < R)
    {l : Filter (TensorPrice.Price K S)} (ha : ∀ᶠ q in l, q A = R)
    (hp : ∀ f, Penalty L U f → Tendsto f l (𝓝 0))
    (x : Obj K p.space) :
    Tendsto (fun q => (q.pull p.site) x) l (𝓝 (p.price x)) := by
  obtain ⟨a, ea, va⟩ := p.anchored
  have na : a ≠ 0 := by
    intro h
    exact hR.ne (by simpa [h] using va)
  have cmp (x y : Obj K p.space) (hy : y ≠ 0) (h : p.price x ≤ p.price y)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ q in l, (q.pull p.site) x - (q.pull p.site) y < ε :=
    ((hp _ (p.penalty hy h)).eventually (gt_mem_nhds hε)).mono
      fun _ h => (le_max_left ..).trans_lt h
  have anchor (q : TensorPrice.Price K S) : (q.pull p.site) a = q A := by
    rw [TensorPrice.Price.pull_apply, ea]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun q => hb0.trans_le ((q.pull _).nonneg _)
    have nx : x ≠ 0 := by
      intro h
      exact (hb0.trans_lt hb).ne (by simp [h])
    obtain ⟨n, m, hn, hm, hm'⟩ := gap hb0 hb hR 0
    rw [add_zero] at hm
    have ev := cmp (a ^ m) (x ^ n) (pow_ne_zero n nx)
      (by simpa [TensorPrice.Price.pow, va] using hm'.le) _ (sub_pos.mpr hm)
    filter_upwards [ha, ev] with q hq he
    rw [TensorPrice.Price.pow, TensorPrice.Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le
  · obtain ⟨n, m, hn, hm, hm'⟩ := gap (p.price.nonneg x) hb hR 0
    rw [add_zero] at hm
    have ev := cmp (x ^ n) (a ^ m) (pow_ne_zero m na)
      (by simpa [TensorPrice.Price.pow, va] using hm.le) _ (sub_pos.mpr hm')
    filter_upwards [ha, ev] with q hq he
    rw [TensorPrice.Price.pow, TensorPrice.Price.pow, anchor, hq] at he
    exact lt_of_mul_lt_mul_left (by linarith only [he]) hn.le
private lemma penalty_tight {x y : Obj K S} {r : ℝ} (hx : L x r) (hy : U y r)
    (h : y.Res x) :
    Penalty L U (fun q => q y - q x) := by
  refine ⟨fun q => sub_nonneg.mpr (q.res h), 0, fun n =>
    ⟨_, _, _, _, L.pow hx n, U.pow hy n, (sub_self _).le, fun q => ?_⟩⟩
  exact le_of_eq (by rw [q.pow, q.pow, mul_sub])
theorem fit_prices (nf : ¬ NumberField K) (L U : Bounds K S)
    (hc : Consistent L U)
    (hA : L A R) (hR : 0 < R)
    (hT : U T M)
    (o : S)
    (star : ∀ s : S, (Raw.edge K s o (Fin 2)).obj = T ∨
        ∃ page : Page L U A R,
          s ∈ Set.range page.site ∧ o ∈ Set.range page.site) :
    ∃ q : TensorPrice.Price K S, q A = R ∧ q T ≤ M ∧
      (∀ page : Page L U A R, q.pull page.site = page.price) ∧
      (∀ {x y r}, L x r → U y r → y.Res x → q y = q x) := by
  have edges (s : S) : ∃ r, U (Raw.edge K s o (Fin 2)).obj r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · rw [h]
      exact ⟨_, hT⟩
    · have := p.upper (Raw.edge_ne K s b (Fin 2))
      rw [← Raw.map_obj, Raw.map_edge, hb] at this
      exact ⟨_, this⟩
  obtain ⟨l, ha, ht, hp⟩ := selecting (stronger nf hc o edges) hA hR hT
  have radial (s : S) : ∃ r, ∀ᶠ q in (l : Filter (TensorPrice.Price K S)), q.d s o ≤ r := by
    rcases star s with h | ⟨p, ⟨s, rfl⟩, ⟨b, hb⟩⟩
    · simp only [TensorPrice.Price.d, h]
      exact ⟨_, ht 1 one_pos⟩
    · obtain ⟨r, hr⟩ := exists_gt (p.price.d s b)
      have conv := p.tendsto_eval hR ha hp (Raw.edge K s b (Fin 2)).obj
      refine ⟨r, (conv.eventually (ge_mem_nhds hr)).mono fun q hq => ?_⟩
      rwa [← hb, ← TensorPrice.Price.d_pull]
  choose d hd using radial
  obtain ⟨q, hq⟩ := TensorPrice.Price.ultralimit (fun x y => d x + d y) id l fun x y => by
    filter_upwards [hd x, hd y] with v hx hy
    have tri : v.d x y ≤ v.d x o + v.d o y :=
      (v.res (OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join x o y (Fin 2))).trans (v.mul_le _ _)
    exact tri.trans (add_le_add hx ((v.d_symm o y).le.trans hy))
  have at_obj (x : Obj K S) : Tendsto (fun p : TensorPrice.Price K S => p x) (l : Filter (TensorPrice.Price K S))
      (𝓝 (q x)) :=
    ((TensorPrice.Price.continuous_eval x).tendsto q).comp hq
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (at_obj A) (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
  · exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto (at_obj T) (ht ε hε)
  · exact fun p => TensorPrice.Price.ext fun x => tendsto_nhds_unique (at_obj _) (p.tendsto_eval hR ha hp x)
  · intro x y r hx hy h
    exact sub_eq_zero.mp (tendsto_nhds_unique ((at_obj y).sub (at_obj x))
      (hp _ (penalty_tight hx hy h)))
namespace Bounds
section
def join (B C : Bounds K S) : Bounds K S where
  rel z s := ∃ x y r u, B x r ∧ C y u ∧ x * y = z ∧ r + u = s
  ne := by
    rintro _ _ ⟨_, _, _, _, hx, hy, rfl, rfl⟩
    exact mul_ne_zero (B.ne hx) (C.ne hy)
  one := ⟨_, _, _, _, B.one, C.one, one_mul _, add_zero _⟩
  mul := by
    rintro _ _ _ _ ⟨_, _, _, _, x, y, rfl, rfl⟩ ⟨_, _, _, _, x', y', rfl, rfl⟩
    exact ⟨_, _, _, _, B.mul x x', C.mul y y', mul_mul_mul_comm .., add_add_add_comm ..⟩
lemma left {B C : Bounds K S} {x r} (hx : B x r) : B.join C x r :=
  ⟨_, _, _, _, hx, C.one, mul_one _, add_zero _⟩
lemma right {B C : Bounds K S} {x r} (hx : C x r) : B.join C x r :=
  ⟨_, _, _, _, B.one, hx, one_mul _, zero_add _⟩
def single {x : Obj K S} (hx : x ≠ 0) (r : ℝ) : Bounds K S where
  rel y u := ∃ n : ℕ, x ^ n = y ∧ n * r = u
  ne := by rintro _ _ ⟨n, rfl, rfl⟩; exact pow_ne_zero n hx
  one := ⟨0, pow_zero _, by simp⟩
  mul := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨a + b, pow_add .., by rw [Nat.cast_add, add_mul]⟩
lemma has_single {x : Obj K S} {hx : x ≠ 0} {r : ℝ} : single hx r x r :=
  ⟨1, pow_one _, by simp⟩
def priced {X : Type} (p : TensorPrice.Price K X) (f : X → S) : Bounds K S where
  rel y r := ∃ x, x ≠ 0 ∧ Obj.map f x = y ∧ p x = r
  ne := by rintro _ _ ⟨x, hx, rfl, rfl⟩; simpa using hx
  one := ⟨1, one_ne_zero, map_one _, p.one⟩
  mul := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨y, hy, rfl, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, map_mul .., p.mul hx hy⟩
lemma has_priced {X : Type} {p : TensorPrice.Price K X} {f : X → S} {x} (hx : x ≠ 0) :
    priced p f (Obj.map f x) (p x) :=
  ⟨x, hx, rfl, rfl⟩
end
end Bounds
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open Fit Bounds
theorem add_point : AddPoint := by
  intro K _ nf S _ p pd M h
  let plus := Option.map (Subtype.val : S → Plane)
  let D := (Raw.label K plus (Fin 2)).obj
  have Dne : D ≠ 0 := Raw.label_ne _ _ _
  let T := (Raw.edge K none (some tip) (Fin 2)).obj
  have Tne : T ≠ 0 := Raw.edge_ne _ _ _ _
  let L := priced p some
  let U := (L.join (single Dne (wid p S))).join (single Tne M)
  have hc : Consistent L U := by
    rintro _ _ _ _ ⟨x, hx, rfl, rfl⟩ ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨y, hy, rfl, rfl⟩, ⟨a, rfl, rfl⟩, rfl, rfl⟩,
      ⟨b, rfl, rfl⟩, rfl, rfl⟩
    exact h x y hx hy a b
  let A := (Raw.edge K 0 tip (Fin 2)).obj
  have a : L (Obj.map some A) (p A) := has_priced (Raw.edge_ne _ _ _ _)
  have pos : 0 < p A := by
    change 0 < p.d _ _
    rw [pd]
    simp
  let page : Page L U (Obj.map some A) (p A) :=
    { space := Plane
      nonempty := inferInstance
      price := p
      site := some
      lower := has_priced
      upper := fun hx => left (left (has_priced hx))
      anchored := ⟨A, rfl, rfl⟩ }
  have tu : U T M := right has_single
  obtain ⟨q, _, ht, pull, tight⟩ := fit_prices nf L U hc a pos tu (some tip) (by
    rintro (_ | x)
    · exact Or.inl rfl
    · exact Or.inr ⟨page, ⟨x, rfl⟩, tip, rfl⟩)
  have eq : q.pull some = p := pull page
  refine ⟨q, eq, ?_, ht⟩
  let old := (Raw.label K (Subtype.val : S → Plane) (Fin 2)).obj
  have lo : L (Obj.map some old) (wid p S) := has_priced (Raw.label_ne _ _ _)
  have up : U D (wid p S) := left (right has_single)
  have res : D.Res (Obj.map some old) := by
    unfold old
    rw [← Raw.map_obj, Raw.map_label]
    exact Raw.label_drop _ (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)
  calc
    _ ≤ q.width plus := q.width_mono (by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ⟨none, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
        exact ⟨some ⟨y, hy⟩, rfl⟩)
    _ = (q.pull some) old := tight lo up res
    _ = _ := by rw [eq]; rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof ===
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
open Fit Bounds
theorem unfold_pages : UnfoldPages := by
  intro K _ nf S hc p pd t ht u hu
  let W := (Raw.edge K (page1 S tip) (page2 S tip) (Fin 2)).obj
  have Wne : W ≠ 0 := Raw.edge_ne _ _ _ _
  let L := ((single Wne 2).join (priced p (page1 S))).join (priced p (page2 S))
  let U : Bounds K (Pages S) :=
    { rel := fun x r => x ≠ 0 ∧ t x ≤ r
      ne := fun h => h.1
      one := ⟨one_ne_zero, ht.one.le⟩
      mul := fun hx hy => ⟨mul_ne_zero hx.1 hy.1, (ht.mul_le ..).trans (add_le_add hx.2 hy.2)⟩ }
  have tightL {z r} : L z r → t z = r := by
    rintro ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨a, rfl, rfl⟩, ⟨x, hx, rfl, rfl⟩, rfl, rfl⟩,
      ⟨y, hy, rfl, rfl⟩, rfl, rfl⟩
    have na := pow_ne_zero a Wne
    rw [ht.mul_page2 (mul_ne_zero na (by simpa using hx)) hy, ht.mul_page1 na hx]
    unfold W
    rw [Raw.edge_pow, ht.wire]
    simp [bits_fun, bits_two, mul_comm (2 : ℝ)]
  have up {z r} (hz : L z r) : U z r := ⟨L.ne hz, (tightL hz).le⟩
  have consistent : Consistent L U :=
    fun _ _ _ _ hx hy h => ((tightL hx).symm.le.trans (ht.res h)).trans hy.2
  have page₁ {x} (hx : x ≠ 0) : L (Obj.map (page1 S) x) (p x) := left (right (has_priced hx))
  have page₂ {x} (hx : x ≠ 0) : L (Obj.map (page2 S) x) (p x) := right (has_priced hx)
  obtain ⟨a, ha, b, hb, hab⟩ := hc.nontrivial
  let C := (Raw.edge K a b (Fin 2)).obj
  let A := Obj.map (page1 S) C
  have anchor : L A (p C) := page₁ (Raw.edge_ne _ _ _ _)
  have pos : 0 < p C := by
    change 0 < p.d _ _
    rw [pd]
    exact dist_pos.mpr hab
  let P : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page1 S, page₁, (fun hx => up (page₁ hx)), C, rfl, rfl⟩
  have eq : Obj.map (page2 S) C = A := by
    unfold A C
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, page_eq ha, page_eq hb]
  let P' : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page2 S, page₂, (fun hx => up (page₂ hx)), C, eq, rfl⟩
  have target : U u (t u) := ⟨hu, le_rfl⟩
  have shared := page_eq hc.origin
  obtain ⟨q, _, qu, pages, tight⟩ := fit_prices nf L U consistent anchor pos target
    (page1 S 0) (by
      rintro (x | ⟨x, hx⟩)
      · exact Or.inr ⟨P, ⟨x, rfl⟩, 0, rfl⟩
      · exact Or.inr ⟨P', ⟨x, page2_of_notMem hx⟩, 0, shared.symm⟩)
  have q₁ : q.pull (page1 S) = p := pages P
  have q₂ : q.pull (page2 S) = p := pages P'
  refine ⟨q, q₁, q₂, ?_, qu⟩
  let E := (Raw.edge K tip 0 (Fin 2)).obj
  let F := (Raw.edge K 0 tip (Fin 2)).obj
  have sum : p E + p F = 2 := by
    change p.d _ _ + p.d _ _ = _
    rw [pd]
    norm_num
  have e : L (Obj.map (page1 S) E) (p E) := page₁ (Raw.edge_ne _ _ _ _)
  have f : L (Obj.map (page2 S) F) (p F) := page₂ (Raw.edge_ne _ _ _ _)
  have route := up (L.mul e f)
  rw [sum] at route
  have lo : L W 2 := left (left has_single)
  have res : ((Obj.map (page1 S) E) * Obj.map (page2 S) F).Res W := by
    unfold E F
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, shared]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join ..
  change q W = 2
  rw [← tight lo route res, q.mul (L.ne e) (L.ne f), ← TensorPrice.Price.pull_apply, ← TensorPrice.Price.pull_apply,
    q₁, q₂, sum]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
open scoped Classical
variable {S K : Type} [Field K] {W : Finset S → ℝ}
variable (p : Price W (trivAV K))
private def quoteVal : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r => p.val r.lay r.val) (by
    intro r s h
    change Raw.Rel r s at h
    exact le_antisymm (p.val_le_of_res h.symm.res)
      (p.val_le_of_res h.res))
private lemma quoteVal_bot {x} : p.quoteVal x = ⊥ ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact p.val_eq_bot.trans Raw.obj_zero.symm
private lemma quoteVal_res {x y : Obj K S} (h : x.Res y) :
    p.quoteVal y ≤ p.quoteVal x := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_le_of_res (Obj.res_obj.mp h)
private lemma quoteVal_mul (x y : Obj K S) :
    p.quoteVal (x * y) = p.quoteVal x + p.quoteVal y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_tmul ..
private lemma quoteVal_one : p.quoteVal 1 = 0 :=
  p.val_one (.subsingle S Unit)
private lemma quoteVal_label {I : Type} [Finite I] [Nonempty I]
    (g : I → S) (X : Type) [Finite X] [Nonempty X] :
    p.quoteVal (Raw.label K g X).obj =
      ↑(W (Set.finite_range g).toFinset * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite I
  rw [show (Set.finite_range g).toFinset = Finset.univ.image g by ext; simp]
  exact p.val_shared g X
private lemma quoteVal_point {s : Finset S} (hs : s.Nonempty) (hW : 0 < W s) :
    IsPoint (fun x => expBot (scaleBot (W s)⁻¹
      (p.quoteVal (Obj.map (Subtype.val : s → S) x)))) where
  nonneg _ := expBot_nonneg _
  zero := by rw [map_zero, p.quoteVal_bot.mpr rfl, scaleBot_bot, expBot_bot]
  one := by rw [map_one, p.quoteVal_one, scaleBot_zero, expBot_zero]
  res h := expBot_le_expBot.mpr <|
    scaleBot_mono (inv_nonneg.mpr hW.le) <| p.quoteVal_res (h.map _)
  mul _ _ := by rw [map_mul, p.quoteVal_mul, scaleBot_add, expBot_add]
  direct L t hr := by
    let M := L.map (Subtype.val : s → S)
    change expBot (scaleBot (W s)⁻¹ (p.val M (∑ j, t j))) =
      ∑ j, expBot (scaleBot (W s)⁻¹ (p.val M (t j)))
    have hm : M.supp ⊆ s := by
      unfold M
      rw [Layout.supp_map]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have ht : IsBlock s M t :=
      fun a ha _ _ _ _ h h₁ h₂ =>
        hr ⟨a, ha⟩ _ _ _ _ h₁ h₂ (h ⟨a, ha⟩ rfl)
    rw [p.direct hs hm ht, expBot_soft hW.ne']
private lemma quoteVal_zero {s : Finset S} (h : s.Nonempty → W s = 0)
    {x : Obj K s} (hx : x ≠ 0) :
    p.quoteVal (Obj.map (Subtype.val : s → S) x) = 0 := by
  let F := Obj.map (K := K) (Subtype.val : s → S)
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · have := hs.to_subtype
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨i, _⟩ := r.exists_ne hx
      have : Nonempty r.X := ⟨i⟩
      have ef := (Raw.format id r (by simp)).map (Subtype.val : s → S)
      refine (p.quoteVal_res ef).trans ?_
      rw [← Raw.map_obj, Raw.map_label, Function.comp_id, p.quoteVal_label]
      simp [h hs]
    · have : Subsingleton (↥s) := ⟨fun a => (hs ⟨a, a.property⟩).elim⟩
      have e : (F 1).Res (F x) := (res_lone one_ne_zero x).map _
      simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
  · have e : (F x).Res (F 1) := (Obj.Res.one hx).map _
    simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
private lemma quoteVal_isRates :
    IsRates (fun x => (p.quoteVal x).unbotD 0 / Real.log 2) := by
  intro s
  by_cases h : s.Nonempty ∧ 0 < W s
  · refine Or.inr ⟨⟨_, p.quoteVal_point h.1 h.2⟩, _, h.2, fun x => ?_⟩
    suffices ∀ y : WithBot ℝ, y.unbotD 0 / Real.log 2 =
        W s * Real.logb 2 (expBot (scaleBot (W s)⁻¹ y)) from this _
    intro y
    cases y with
    | bot =>
      change (0 : ℝ) / Real.log 2 = W s * Real.logb 2 0
      simp
    | coe y =>
      change y / Real.log 2 = W s * Real.logb 2 (Real.exp ((W s)⁻¹ * y))
      rw [Real.logb, Real.log_exp, ← mul_div_assoc, mul_inv_cancel_left₀ h.2.ne']
  · have hz : s.Nonempty → W s = 0 :=
      fun hs => le_antisymm (le_of_not_gt fun hw => h ⟨hs, hw⟩) (p.width_nonneg _ hs)
    refine Or.inl fun x => ?_
    dsimp only
    by_cases hx : x = 0
    · rw [hx, map_zero, p.quoteVal_bot.mpr rfl, WithBot.unbotD_bot, zero_div]
    · rw [p.quoteVal_zero hz hx]
      exact zero_div _
def toRates : Rates K S := ⟨_, p.quoteVal_isRates⟩
theorem toRates_apply {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
    p.toRates (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _
theorem toRates_width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
    p.toRates.width g = W (Set.finite_range g).toFinset := by
  change (p.quoteVal (Raw.label K g (Fin 2)).obj).unbotD 0 / Real.log 2 = _
  rw [p.quoteVal_label, WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
local instance _inst_priceCorr : PriceCorrespondence := priceCorrespondence
def toTensorPrice (hn : ¬ NumberField K) : TensorPrice.Price K S :=
  ⟨_, PriceCorrespondence.price hn p.toRates⟩
theorem toTensorPrice_apply (hn : ¬ NumberField K) {X : Type} [Finite X]
    (L : Layout S X) (t : X → K) :
    p.toTensorPrice hn (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _
theorem toTensorPrice_width (hn : ¬ NumberField K) {I : Type}
    [Finite I] [Nonempty I] (g : I → S) :
    (p.toTensorPrice hn).width g = W (Set.finite_range g).toFinset :=
  p.toRates_width g
theorem toTensorPrice_d (q : PlanePrice (trivAV K)) (hn : ¬ NumberField K) :
    (q.toTensorPrice hn).d = dist := by
  funext a b
  rw [TensorPrice.Price.d, Raw.edge_label]
  let f (i : Bool) := if i = true then b else a
  change (q.toTensorPrice hn).width f = _
  have e : (Set.finite_range f).toFinset = {a, b} := by
    ext
    simp [f, eq_comm]
  rw [q.toTensorPrice_width, e, Flat.Cap.width_pair]
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Bound ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Filter Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
variable [WidthLaw] [PriceHull] (hu : UnfoldPages)
section Double
variable {K : Type} [Field K] [Finite K] {T : ℝ} {K₀ K₁ S : Finset Plane}
def sites (K₁ S : Finset Plane) : Option K₁ → Pages S :=
  Twist.double Subtype.val revealSite S
omit [WidthLaw] [PriceHull] in
lemma not_number_field : ¬ NumberField K := fun _ => not_finite K
include hu in
lemma lower (h : MirrorData T K₀ K₁ S) (p : TensorPrice.Price K Plane) (hd : p.d = dist)
    {t : Obj K (Pages S) → ℝ} (ht : Twist.Laws p t) :
    (mixed T K₀ K₁ + Flat.width K₁) * bits K ≤ t (Raw.label K (sites K₁ S) K).obj := by
  classical
  obtain ⟨r, h₁, h₂, htip, hprice⟩ := hu not_number_field h.controls p hd ht _
    (Raw.label_ne K (sites K₁ S) K)
  apply le_trans _ hprice
  have hr : Set.range (sites K₁ S) =
      (insert (page2 S revealSite) (K₁.image (page1 S)) : Finset (Pages S)) := by
    ext
    simp [Set.mem_range, sites, Twist.double, Option.exists, eq_comm]
  rw [r.label, ← WidthLaw.eq_width r _ _ hr]
  exact mul_le_mul_of_nonneg_right (mixed_le h p hd r h₁ h₂ htip) (bits_nonneg _)
end Double
omit [WidthLaw] [PriceHull] in
lemma pos_log_q {q : ℕ} [Fact q.Prime] : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast (Fact.out : q.Prime).one_lt)
variable (htwist : Twist.Statement)
include hu htwist
lemma mirror_limit {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane} (h : MirrorData T K₀ K₁ S) :
    ∃ z,
      (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
        ≤ z ∧
      Tendsto (fun n =>
        (J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) -
         J.center (baseView q n S K₁)) / (n * Real.log q)) atTop (𝓝 z) := by
  have hk := h.subset h.origin
  have : Nonempty (↥K₁) := ⟨⟨0, hk⟩⟩
  have hb : revealSite ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [revealSite] at this
  let p := J.toTensorPrice not_number_field
  have hd : p.d = dist := J.toTensorPrice_d _
  obtain ⟨t, ht, lim⟩ := htwist h.controls p hd
  have bq : bits (ZMod q) = Real.log q / Real.log 2 := by
    rw [bits, Real.logb, Nat.card_zmod]
  have lq := pos_log_q (q := q)
  have l₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨t (Raw.label (ZMod q) (sites K₁ S) (ZMod q)).obj / bits (ZMod q) - Flat.width K₁,
    (truncated_le_mixed h).trans (le_sub_iff_add_le.mpr ?_), ?_⟩
  · exact (le_div_iff₀ (by rw [bq]; positivity)).mpr (lower hu h p hd ht)
  apply (((lim (Subtype.val : K₁ → Plane) _ hb (ZMod q)).div_const
    (bits (ZMod q))).sub_const (Flat.width K₁)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let y := rawAfter q n S K₁ revealSite
  have pr : p y.obj = J.real y.lay y.val / Real.log 2 :=
    J.toTensorPrice_apply _ y.lay y.val
  change ((p y.obj - _) / _) / _ - _ = _
  rw [pr, center_after J h.shared hk, center_base J h.shared hk,
    WidthLaw.plane p hd, bq, bits, Real.logb]
  field_simp
  ring
theorem mirrorBound_of : MirrorBound := by
  intro q _ J T K₀ K₁ S h
  obtain ⟨z, hz, ht⟩ := mirror_limit hu htwist J h
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one h.one_le
  have slack :=
    lt_of_lt_of_le (sub_lt_sub_left
      (div_lt_div_of_pos_right (by norm_num : (4 : ℝ) < 5) hT) _)
      ((full_le_truncated hT).trans hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (le_mem_nhds slack)] with n hn hle
  rw [← mul_assoc]
  exact (le_div_iff₀' (mul_pos (by positivity) pos_log_q)).mp hle
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MeanWidth ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
private def rates [PriceCorrespondence] {K X : Type} [Field K] (p : TensorPrice.Price K X) : Rates K X :=
  ⟨_, PriceCorrespondence.rates p⟩
private lemma eq_width [PriceCorrespondence] {K X I : Type} [Field K] [Finite I] (p : TensorPrice.Price K X)
    (A : Finset X) (f : I → X) (hf : Set.range f = A) :
    wid p A = p.width f :=
  (rates p).wid_eq id f hf
theorem widLaw_of_rates [PriceCorrespondence] [Placements] [LabelCopyBound]
    (tri : TriangleWidthLaw) (fl : FlatLaw) : WidthLaw where
  eq_width := eq_width
  mono p := (rates p).wid_mono id
  submod := by
    intro K X _ dec
    cases Subsingleton.elim (show DecidableEq X from fun _ _ => Classical.propDecidable _) dec
    intro p A B h
    exact (rates p).wid_submodular id h
  pair p x y := by
    rw [eq_width p _ (cond · x y) (by ext; simp [or_comm, eq_comm])]
    exact (Placements.rules (rates p)).width_pair _ _
  triple p x y z := by
    rw [eq_width p _ ![x,y,z] (by ext; simp [eq_comm]; tauto),
      le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact tri (rates p) ![x,y,z]
  flat p C hC f hf A hA := by
    let g (x : A) : C := ⟨x, hA x.property⟩
    have hw := fl (rates p) C hC (fun x => f x) (fun x y => hf x x.property y y.property) g
    have : Finset.univ.image (fun x => (g x).val) = A := by simp [g]
    rw [this] at hw
    rw [eq_width p _ (f ∘ (Subtype.val : A → Plane)) (by simp [Set.range_comp])]
    exact hw
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end


section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice
theorem OMA.solution : OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H4_R1_H3_R1.H2 := by
  intro hSP
  haveI := hSP
  have := Reflection.Mirror.widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat
  exact @Reflection.Mirror.mirrorBound_of _ _ Reflection.Mirror.unfold_pages
    (Reflection.Mirror.Twist.statement SpectralPrice.copy
      (Reflection.Mirror.Capacity.controlledVectors Reflection.Mirror.add_point))
end
