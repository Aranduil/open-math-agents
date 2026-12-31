import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @prover-3
open OMA.S_wp_stable_field_conjecture
open Module FirstOrder FirstOrder.Language

namespace OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H4_R1

/-- H1: Positive-characteristic Kummer obstruction. No infinite stable field of
prime characteristic q ≠ p (p ≥ 3 prime) containing a nontrivial p-th root of
unity has infinitely many F_p-independent classes in Kˣ / (Kˣ)^p. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (p q : ℕ), Nat.Prime p → 3 ≤ p → Nat.Prime q → q ≠ p →
    ringChar K = q → Infinite K → IsStableField K →
    (∃ ζ : K, ζ ≠ 1 ∧ ζ ^ p = 1) →
    (∀ N : ℕ, ∃ b : Fin N → K, (∀ i, b i ≠ 0) ∧
      ∀ e : Fin N → Fin p, (∃ i, (e i).1 ≠ 0) → ∀ x : K, x ^ p ≠ ∏ i : Fin N, b i ^ (e i).1) →
    False

/-- H2: Characteristic-0 Kummer obstruction. No infinite stable field of
characteristic 0 containing a nontrivial p-th root of unity (p ≥ 3 prime) has
infinitely many F_p-independent classes in Kˣ / (Kˣ)^p. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ), Nat.Prime p → 3 ≤ p →
    ringChar K = 0 → Infinite K → IsStableField K →
    (∃ ζ : K, ζ ≠ 1 ∧ ζ ^ p = 1) →
    (∀ N : ℕ, ∃ b : Fin N → K, (∀ i, b i ≠ 0) ∧
      ∀ e : Fin N → Fin p, (∃ i, (e i).1 ≠ 0) → ∀ x : K, x ^ p ≠ ∏ i : Fin N, b i ^ (e i).1) →
    False

section Helpers

-- First-order formula combinators over Language.ring.

private def substF {α β : Type*} (f : α → β)
    (ψ : Language.ring.Formula α) : Language.ring.Formula β :=
  BoundedFormula.relabel (fun a => (Sum.inl (f a) : β ⊕ Fin 0)) ψ

private theorem realize_substF {F α β : Type*} [Field F] (f : α → β)
    (ψ : Language.ring.Formula α) (v : β → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (substF f ψ).Realize v ↔ ψ.Realize (v ∘ f) := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  simp only [substF, Formula.Realize, BoundedFormula.realize_relabel, Nat.add_zero]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) (funext fun _ => rfl) (Subsingleton.elim _ _))

private def eqF {α : Type*} (t₁ t₂ : Language.ring.Term α) : Language.ring.Formula α :=
  Term.equal t₁ t₂

private theorem realize_eqF {F α : Type*} [Field F]
    (t₁ t₂ : Language.ring.Term α) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (eqF t₁ t₂).Realize v ↔ t₁.realize v = t₂.realize v := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  simp [eqF, Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual]

private def ex1 {α : Type*} (ψ : Language.ring.Formula (α ⊕ Fin 1)) :
    Language.ring.Formula α :=
  BoundedFormula.ex (BoundedFormula.relabel (id : α ⊕ Fin 1 → α ⊕ Fin 1) ψ)

private theorem realize_ex1 {F α : Type*} [Field F]
    (ψ : Language.ring.Formula (α ⊕ Fin 1)) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (ex1 ψ).Realize v ↔ ∃ x : F, ψ.Realize (Sum.elim v (fun _ => x)) := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  rw [Formula.Realize]
  dsimp only [ex1]
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun x => ?_
  rw [BoundedFormula.realize_relabel]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ)
    (funext fun i => by cases i with
      | inl a => simp
      | inr j => fin_cases j; exact Fin.snoc_last (α := fun _ : Fin 1 => F) x (default : Fin 0 → F))
    (Subsingleton.elim _ _))

private def all1 {α : Type*} (ψ : Language.ring.Formula (α ⊕ Fin 1)) :
    Language.ring.Formula α :=
  ∼ (ex1 (∼ ψ))

private theorem realize_all1 {F α : Type*} [Field F]
    (ψ : Language.ring.Formula (α ⊕ Fin 1)) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (all1 ψ).Realize v ↔ ∀ x : F, ψ.Realize (Sum.elim v (fun _ => x)) := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  rw [all1, Formula.Realize, BoundedFormula.realize_not]
  change ¬ (ex1 (∼ ψ)).Realize v ↔ _
  rw [realize_ex1]
  simp [Formula.Realize]

private def allF : ∀ (m : ℕ) {γ : Type*}, Language.ring.Formula (γ ⊕ Fin m) →
    Language.ring.Formula γ
  | 0, _, ψ => substF (Sum.elim id Fin.elim0) ψ
  | m + 1, _, ψ =>
    allF m (all1 (substF (Sum.elim (Sum.inl ∘ Sum.inl)
      (Fin.lastCases (Sum.inr 0) (Sum.inl ∘ Sum.inr))) ψ))

private theorem realize_allF {F : Type*} [Field F] :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    ∀ (m : ℕ) {γ : Type*} (ψ : Language.ring.Formula (γ ⊕ Fin m)) (v : γ → F),
      (allF m ψ).Realize v ↔ ∀ w : Fin m → F, ψ.Realize (Sum.elim v w)
  | 0, _, ψ, v => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    dsimp only [allF]
    rw [realize_substF]
    constructor
    · intro h w
      exact (congrArg (Formula.Realize ψ) (funext fun z => by
        cases z with
        | inl a => rfl
        | inr j => exact Fin.elim0 j)).mp h
    · intro h
      exact (congrArg (Formula.Realize ψ) (funext fun z => by
        cases z with
        | inl a => rfl
        | inr j => exact Fin.elim0 j)).mpr (h Fin.elim0)
  | m + 1, _, ψ, v => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    dsimp only [allF]
    rw [realize_allF m]
    have hstep : ∀ w' : Fin m → F,
        (all1 (substF (Sum.elim (Sum.inl ∘ Sum.inl)
          (Fin.lastCases (Sum.inr 0) (Sum.inl ∘ Sum.inr))) ψ)).Realize (Sum.elim v w') ↔
        ∀ x : F, ψ.Realize (Sum.elim v (Fin.snoc w' x)) := by
      intro w'
      rw [realize_all1]
      refine forall_congr' fun x => ?_
      rw [realize_substF]
      exact iff_of_eq (congrArg (Formula.Realize ψ) (funext fun z => by
        cases z with
        | inl a => simp
        | inr j =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp
          · simp))
    simp_rw [hstep]
    constructor
    · intro h w
      simpa only [Fin.snoc_init_self] using h (Fin.init w) (w (Fin.last m))
    · intro h w' x
      exact h (Fin.snoc w' x)

private def ex2 {α : Type*} (ψ : Language.ring.Formula (Fin 2 ⊕ α)) :
    Language.ring.Formula α :=
  ex1 (ex1 (substF (Sum.elim
    (fun i : Fin 2 => if i.1 = 0 then Sum.inl (Sum.inr 0) else Sum.inr 0)
    (Sum.inl ∘ Sum.inl)) ψ))

private theorem realize_ex2 {F α : Type*} [Field F]
    (ψ : Language.ring.Formula (Fin 2 ⊕ α)) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (ex2 ψ).Realize v ↔ ∃ c t : F, ψ.Realize (Sum.elim ![c, t] v) := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  dsimp only [ex2]
  rw [realize_ex1]
  refine exists_congr fun c => ?_
  rw [realize_ex1]
  refine exists_congr fun t => ?_
  rw [realize_substF]
  exact iff_of_eq (congrArg (Formula.Realize ψ) (funext fun i => by
    cases i with
    | inl j => fin_cases j <;> simp
    | inr a => simp))

private def all2 {α : Type*} (ψ : Language.ring.Formula (Fin 2 ⊕ α)) :
    Language.ring.Formula α :=
  ∼ (ex2 (∼ ψ))

private theorem realize_all2 {F α : Type*} [Field F]
    (ψ : Language.ring.Formula (Fin 2 ⊕ α)) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (all2 ψ).Realize v ↔ ∀ c t : F, ψ.Realize (Sum.elim ![c, t] v) := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  rw [all2, Formula.Realize, BoundedFormula.realize_not]
  change ¬ (ex2 (∼ ψ)).Realize v ↔ _
  rw [realize_ex2]
  simp [Formula.Realize]

private def powTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => powTerm t n * t

private theorem realize_powTerm {F α : Type*} [Field F] (t : Language.ring.Term α)
    (n : ℕ) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (powTerm t n).realize v = (t.realize v) ^ n := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  induction n with
  | zero => simp [powTerm]
  | succ n ih => simp [powTerm, ih, pow_succ]

-- Finite-dimensional stability ascent via basis coordinates and structure constants.

private abbrev StructParam (d : ℕ) : Type := Fin d ⊕ (Fin d × Fin d × Fin d)

private def sumTerms {α : Type} : List (Language.ring.Term α) → Language.ring.Term α
  | [] => 0
  | t :: ts => t + sumTerms ts

private theorem realize_sumTerms {F α : Type} [Field F]
    (L : List (Language.ring.Term α)) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (sumTerms L).realize v = (L.map (fun t => t.realize v)).sum := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  induction L with
  | nil => simp [sumTerms]
  | cons t ts ih => simp [sumTerms, ih]

private def transTerm (d : ℕ) {α : Type} :
    Language.ring.Term α → Fin d → Language.ring.Term (α × Fin d ⊕ StructParam d)
  | Term.var a, k => Term.var (Sum.inl (a, k))
  | Term.func f ts, k =>
    match f with
    | ringFunc.add => transTerm d (ts 0) k + transTerm d (ts 1) k
    | ringFunc.mul =>
      sumTerms ((List.finRange d).flatMap fun i =>
        (List.finRange d).map fun j =>
          Term.var (Sum.inr (Sum.inr (i, j, k))) * transTerm d (ts 0) i * transTerm d (ts 1) j)
    | ringFunc.neg => -(transTerm d (ts 0) k)
    | ringFunc.zero => 0
    | ringFunc.one => Term.var (Sum.inr (Sum.inl k))

private noncomputable def structConsts {F K : Type} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (e : Module.Basis (Fin d) F K) : StructParam d → F :=
  Sum.elim (fun k => e.repr 1 k) (fun p => e.repr (e p.1 * e p.2.1) p.2.2)

private theorem realize_transTerm {F K : Type} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (e : Module.Basis (Fin d) F K) {α : Type}
    (t : Language.ring.Term α) (v : α → K) (k : Fin d) :
    @Term.realize _ F (FirstOrder.Ring.compatibleRingOfRing F).toStructure _
      (Sum.elim (fun p : α × Fin d => e.repr (v p.1) p.2) (structConsts e))
      (transTerm d t k) =
    e.repr (@Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v t) k := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  let := FirstOrder.Ring.compatibleRingOfRing K
  induction t generalizing k with
  | var a => rfl
  | @func l f ts ih =>
    cases f with
    | add =>
      change (transTerm d (ts 0) k + transTerm d (ts 1) k).realize _ =
        e.repr ((ts 0).realize v + (ts 1).realize v) k
      rw [FirstOrder.Ring.realize_add, ih 0 k, ih 1 k, map_add, Finsupp.add_apply]
    | neg =>
      change (-(transTerm d (ts 0) k)).realize _ = e.repr (-((ts 0).realize v)) k
      rw [FirstOrder.Ring.realize_neg, ih 0 k, map_neg, Finsupp.neg_apply]
    | zero =>
      change (0 : Language.ring.Term _).realize _ = e.repr (0 : K) k
      rw [FirstOrder.Ring.realize_zero, map_zero, Finsupp.zero_apply]
    | one =>
      change (Term.var (Sum.inr (Sum.inl k)) : Language.ring.Term _).realize _ = e.repr (1 : K) k
      rfl
    | mul =>
      change (sumTerms _).realize _ = e.repr ((ts 0).realize v * (ts 1).realize v) k
      rw [realize_sumTerms]
      have hflat : ∀ (L : List (Fin d)) (g : Fin d → Fin d → Language.ring.Term _),
          ((L.flatMap fun i => (List.finRange d).map fun j => g i j).map
            (fun u => u.realize (Sum.elim (fun p : α × Fin d => e.repr (v p.1) p.2) (structConsts e)))).sum =
          (L.map fun i => ((List.finRange d).map fun j =>
            (g i j).realize (Sum.elim (fun p : α × Fin d => e.repr (v p.1) p.2) (structConsts e))).sum).sum := by
        intro L g
        induction L with
        | nil => simp
        | cons i L ihL => simp [List.flatMap_cons, List.map_append, List.sum_append, ihL, List.map_map]; rfl
      rw [hflat]
      have hlhs : ((List.finRange d).map fun i => ((List.finRange d).map fun j =>
          (Term.var (Sum.inr (Sum.inr (i, j, k))) * transTerm d (ts 0) i * transTerm d (ts 1) j).realize
            (Sum.elim (fun p : α × Fin d => e.repr (v p.1) p.2) (structConsts e))).sum).sum =
          ∑ i : Fin d, ∑ j : Fin d,
            e.repr (e i * e j) k * e.repr ((ts 0).realize v) i * e.repr ((ts 1).realize v) j := by
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_mul, ih 0 i, ih 1 j]
        rfl
      rw [hlhs]
      conv_rhs => rw [← e.sum_repr ((ts 0).realize v), ← e.sum_repr ((ts 1).realize v)]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring

private def transBF (d : ℕ) {α : Type} :
    ∀ {n : ℕ}, Language.ring.BoundedFormula α n →
      Language.ring.Formula ((α ⊕ Fin n) × Fin d ⊕ StructParam d)
  | _, BoundedFormula.falsum => ⊥
  | _, BoundedFormula.equal t₁ t₂ =>
    (List.finRange d).foldr
      (fun k acc => eqF (transTerm d t₁ k) (transTerm d t₂ k) ⊓ acc) ⊤
  | _, BoundedFormula.rel r _ => Empty.elim r
  | _, BoundedFormula.imp ψ₁ ψ₂ => transBF d ψ₁ ⟹ transBF d ψ₂
  | n, BoundedFormula.all ψ =>
    allF d (substF (Sum.elim
      (fun p : (α ⊕ Fin (n + 1)) × Fin d =>
        match p.1 with
        | Sum.inl a => Sum.inl (Sum.inl (Sum.inl a, p.2))
        | Sum.inr j =>
          Fin.lastCases (Sum.inr p.2) (fun j' => Sum.inl (Sum.inl (Sum.inr j', p.2))) j)
      (fun u => Sum.inl (Sum.inr u))) (transBF d ψ))

private theorem realize_transBF {F K : Type} [Field F] [Field K] [Algebra F K]
    {d : ℕ} (e : Module.Basis (Fin d) F K) {α : Type} :
    ∀ {n : ℕ} (ψ : Language.ring.BoundedFormula α n) (v : α → K) (xs : Fin n → K),
      @Formula.Realize _ F (FirstOrder.Ring.compatibleRingOfRing F).toStructure _
        (transBF d ψ)
        (Sum.elim (fun p : (α ⊕ Fin n) × Fin d => e.repr (Sum.elim v xs p.1) p.2) (structConsts e)) ↔
      @BoundedFormula.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _ ψ v xs
  | _, BoundedFormula.falsum, _, _ => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    let := FirstOrder.Ring.compatibleRingOfRing K
    dsimp only [transBF]
    exact ⟨False.elim, False.elim⟩
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    let := FirstOrder.Ring.compatibleRingOfRing K
    dsimp only [transBF]
    have hfold : ∀ (L : List (Fin d)),
        (L.foldr (fun k acc => eqF (transTerm d t₁ k) (transTerm d t₂ k) ⊓ acc) ⊤).Realize
          (Sum.elim (fun p => e.repr (Sum.elim v xs p.1) p.2) (structConsts e)) ↔
        ∀ k ∈ L, (eqF (transTerm d t₁ k) (transTerm d t₂ k)).Realize
          (Sum.elim (fun p => e.repr (Sum.elim v xs p.1) p.2) (structConsts e)) := by
      intro L
      induction L with
      | nil => simp [Formula.Realize]
      | cons k L ih =>
        simp only [List.foldr_cons, List.mem_cons, Formula.Realize, BoundedFormula.realize_inf]
        exact ⟨fun ⟨h1, h2⟩ j hj => hj.elim (· ▸ h1) (ih.mp h2 j),
          fun h => ⟨h k (Or.inl rfl), ih.mpr fun j hj => h j (Or.inr hj)⟩⟩
    rw [hfold (List.finRange d), show BoundedFormula.equal t₁ t₂ = t₁.bdEqual t₂ from rfl,
      BoundedFormula.realize_bdEqual]
    simp_rw [List.mem_finRange, true_imp_iff, realize_eqF, realize_transTerm e]
    constructor
    · intro hall
      apply e.repr.injective
      ext k
      exact hall k
    · intro heq k
      rw [heq]
  | _, BoundedFormula.rel r _, _, _ => Empty.elim r
  | _, BoundedFormula.imp ψ₁ ψ₂, v, xs => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    let := FirstOrder.Ring.compatibleRingOfRing K
    dsimp only [transBF]
    rw [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (realize_transBF e ψ₁ v xs) (realize_transBF e ψ₂ v xs)
  | n, BoundedFormula.all ψ, v, xs => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    let := FirstOrder.Ring.compatibleRingOfRing K
    dsimp only [transBF]
    rw [realize_allF d, BoundedFormula.realize_all]
    have hstep : ∀ w : Fin d → F,
        (substF (Sum.elim
          (fun p : (α ⊕ Fin (n + 1)) × Fin d =>
            match p.1 with
            | Sum.inl a => Sum.inl (Sum.inl (Sum.inl a, p.2))
            | Sum.inr j =>
              Fin.lastCases (Sum.inr p.2) (fun j' => Sum.inl (Sum.inl (Sum.inr j', p.2))) j)
          (fun u => Sum.inl (Sum.inr u))) (transBF d ψ)).Realize
          (Sum.elim (Sum.elim (fun p => e.repr (Sum.elim v xs p.1) p.2) (structConsts e)) w) ↔
        BoundedFormula.Realize ψ v (Fin.snoc xs (e.equivFun.symm w)) := by
      intro w
      rw [realize_substF]
      have harg : (Sum.elim (Sum.elim (fun p : (α ⊕ Fin n) × Fin d =>
              e.repr (Sum.elim v xs p.1) p.2) (structConsts e)) w ∘
            Sum.elim
              (fun p : (α ⊕ Fin (n + 1)) × Fin d =>
                match p.1 with
                | Sum.inl a => Sum.inl (Sum.inl (Sum.inl a, p.2))
                | Sum.inr j =>
                  Fin.lastCases (Sum.inr p.2) (fun j' => Sum.inl (Sum.inl (Sum.inr j', p.2))) j)
              (fun u => Sum.inl (Sum.inr u))) =
          Sum.elim (fun p : (α ⊕ Fin (n + 1)) × Fin d =>
              e.repr (Sum.elim v (Fin.snoc xs (e.equivFun.symm w)) p.1) p.2)
            (structConsts e) := by
        ext z
        cases z with
        | inl p =>
          rcases p with ⟨s, k⟩
          cases s with
          | inl a => simp
          | inr j =>
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last,
                Fin.snoc_last]
              rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
            · simp
        | inr u => simp
      rw [harg]
      exact realize_transBF e ψ v (Fin.snoc xs (e.equivFun.symm w))
    simp_rw [hstep]
    constructor
    · intro h x
      simpa only [LinearEquiv.symm_apply_apply] using h (e.equivFun x)
    · intro h w
      exact h (e.equivFun.symm w)

private theorem isStableField_of_finiteDimensional
    {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (hstab : IsStableField F) : IsStableField K := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  let := FirstOrder.Ring.compatibleRingOfRing K
  let d : ℕ := finrank F K
  let e : Module.Basis (Fin d) F K := Module.finBasis F K
  let P : ℕ := Fintype.card (StructParam d)
  let eP : StructParam d ≃ Fin P := Fintype.equivFin (StructParam d)
  let uP : Fin P → F := structConsts e ∘ eP.symm
  intro n m φ
  let enc : ((Fin n ⊕ Fin m) ⊕ Fin 0) × Fin d ⊕ StructParam d →
      Fin (n * d) ⊕ Fin (m * d + P) :=
    Sum.elim
      (fun p =>
        match p.1 with
        | Sum.inl (Sum.inl i) => Sum.inl (finProdFinEquiv (i, p.2))
        | Sum.inl (Sum.inr j) => Sum.inr (Fin.castAdd P (finProdFinEquiv (j, p.2)))
        | Sum.inr z => Fin.elim0 z)
      (fun s => Sum.inr (Fin.natAdd (m * d) (eP s)))
  let ψ : Language.ring.Formula (Fin (n * d) ⊕ Fin (m * d + P)) :=
    substF enc (transBF d φ)
  obtain ⟨N, hN⟩ := hstab (n * d) (m * d + P) ψ
  refine ⟨N, ?_⟩
  rintro ⟨a, b, hab⟩
  apply hN
  let aF : Fin N → Fin (n * d) → F := fun i idx =>
    let p := finProdFinEquiv.symm idx
    e.repr (a i p.1) p.2
  let bF : Fin N → Fin (m * d + P) → F := fun j =>
    Fin.addCases
      (fun idx =>
        let p := finProdFinEquiv.symm idx
        e.repr (b j p.1) p.2)
      uP
  refine ⟨aF, bF, fun i j => ?_⟩
  rw [realize_substF]
  have harg : (Sum.elim (aF i) (bF j) ∘ enc) =
      Sum.elim (fun p : ((Fin n ⊕ Fin m) ⊕ Fin 0) × Fin d =>
          e.repr (Sum.elim (Sum.elim (a i) (b j)) (default : Fin 0 → K) p.1) p.2)
        (structConsts e) := by
    ext z
    cases z with
    | inl p =>
      rcases p with ⟨s, k⟩
      cases s with
      | inl s' =>
        cases s' with
        | inl i' =>
          dsimp only [enc, aF, bF]
          simp only [Function.comp_apply, Sum.elim_inl, Equiv.symm_apply_apply]
        | inr j' =>
          dsimp only [enc, aF, bF]
          simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
            Equiv.symm_apply_apply]
      | inr q => exact Fin.elim0 q
    | inr s => simp [enc, bF, uP]
  rw [harg]
  exact (realize_transBF e φ (Sum.elim (a i) (b j)) default).trans (hab i j)

-- Binary tree rank (Shelah local 2-rank) and its finite bound from stability.

private def HasTreeOn {α β : Type*} (R : α → β → Prop) : ℕ → Set α → Set β → Prop
  | 0, A, _ => A.Nonempty
  | h + 1, A, P => ∃ b ∈ P,
      HasTreeOn R h {a ∈ A | R a b} P ∧ HasTreeOn R h {a ∈ A | ¬ R a b} P

private theorem HasTreeOn.mono {α β : Type*} {R : α → β → Prop} {h : ℕ}
    {A A' : Set α} {P P' : Set β} (hA : A ⊆ A') (hP : P ⊆ P') :
    HasTreeOn R h A P → HasTreeOn R h A' P' := by
  induction h generalizing A A' P P' with
  | zero => exact Set.Nonempty.mono hA
  | succ h ih =>
    rintro ⟨b, hb, hL, hR⟩
    exact ⟨b, hP hb,
      ih (fun x hx => ⟨hA hx.1, hx.2⟩) hP hL,
      ih (fun x hx => ⟨hA hx.1, hx.2⟩) hP hR⟩

private theorem HasTreeOn.nonempty {α β : Type*} {R : α → β → Prop} {h : ℕ}
    {A : Set α} {P : Set β} : HasTreeOn R h A P → A.Nonempty := by
  induction h generalizing A with
  | zero => exact id
  | succ h ih =>
    rintro ⟨_, _, hL, _⟩
    exact (ih hL).mono fun _ hx => hx.1

private theorem HasTreeOn.mono_height {α β : Type*} {R : α → β → Prop} {h₁ h₂ : ℕ}
    {A : Set α} {P : Set β} (hh : h₁ ≤ h₂) : HasTreeOn R h₂ A P → HasTreeOn R h₁ A P := by
  induction h₁ generalizing h₂ A with
  | zero => intro h; exact h.nonempty
  | succ h₁ ih =>
    cases h₂ with
    | zero => omega
    | succ h₂ =>
      rintro ⟨b, hb, hL, hR⟩
      exact ⟨b, hb, ih (by omega) hL, ih (by omega) hR⟩

private theorem tree_color_split {α β : Type*} {R : α → β → Prop}
    (a : α) (A : Set α) (P : Set β) :
    ∀ r s : ℕ, HasTreeOn R (r + s) A P →
      HasTreeOn R r A {b ∈ P | R a b} ∨ HasTreeOn R s A {b ∈ P | ¬ R a b}
  | 0, _, h => Or.inl h.nonempty
  | _, 0, h => Or.inr h.nonempty
  | r + 1, s + 1, h => by
    rw [show r + 1 + (s + 1) = (r + s + 1) + 1 by omega] at h
    obtain ⟨b, hb, hL, hR⟩ := h
    by_cases hab : R a b
    · have hL' := tree_color_split a {x ∈ A | R x b} P r (s + 1)
        (by simpa [show r + (s + 1) = r + s + 1 by omega] using hL)
      have hR' := tree_color_split a {x ∈ A | ¬ R x b} P r (s + 1)
        (by simpa [show r + (s + 1) = r + s + 1 by omega] using hR)
      rcases hL' with hLL | hLR
      · rcases hR' with hRL | hRR
        · exact Or.inl ⟨b, ⟨hb, hab⟩, hLL, hRL⟩
        · exact Or.inr (hRR.mono (fun _ hx => hx.1) Set.Subset.rfl)
      · exact Or.inr (hLR.mono (fun _ hx => hx.1) Set.Subset.rfl)
    · have hL' := tree_color_split a {x ∈ A | R x b} P (r + 1) s
        (by simpa [show (r + 1) + s = r + s + 1 by omega] using hL)
      have hR' := tree_color_split a {x ∈ A | ¬ R x b} P (r + 1) s
        (by simpa [show (r + 1) + s = r + s + 1 by omega] using hR)
      rcases hL' with hLL | hLR
      · exact Or.inl (hLL.mono (fun _ hx => hx.1) Set.Subset.rfl)
      · rcases hR' with hRL | hRR
        · exact Or.inl (hRL.mono (fun _ hx => hx.1) Set.Subset.rfl)
        · exact Or.inr ⟨b, ⟨hb, hab⟩, hLR, hRR⟩

private def treeBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | p + 1, q + 1 => treeBound p (q + 1) + treeBound (p + 1) q + 2

private theorem tree_ladder {α β : Type*} (R : α → β → Prop) :
    ∀ (p q : ℕ) (A : Set α) (P : Set β),
      HasTreeOn R (treeBound p q) A P →
        (∃ (a : Fin p → α) (b : Fin p → β),
          (∀ i, a i ∈ A) ∧ (∀ j, b j ∈ P) ∧ ∀ i j, R (a i) (b j) ↔ i ≤ j) ∨
        (∃ (a : Fin q → α) (b : Fin q → β),
          (∀ i, a i ∈ A) ∧ (∀ j, b j ∈ P) ∧ ∀ i j, R (a i) (b j) ↔ j < i)
  | 0, _, _, _, _ => Or.inl ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | _, 0, _, _, _ => Or.inr ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
      fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  | p + 1, q + 1, A, P, h => by
    rw [treeBound, show treeBound p (q + 1) + treeBound (p + 1) q + 2 =
      (treeBound p (q + 1) + (treeBound (p + 1) q + 1)) + 1 by omega] at h
    obtain ⟨b₀, hb₀, hL, hR⟩ := h
    obtain ⟨a₁, ha₁A, ha₁b⟩ := hL.nonempty
    rcases tree_color_split a₁ {x ∈ A | ¬ R x b₀} P (treeBound p (q + 1))
        (treeBound (p + 1) q + 1) hR with hLeft | hRight
    · rcases tree_ladder R p (q + 1) {x ∈ A | ¬ R x b₀} {y ∈ P | R a₁ y} hLeft with
        ⟨a', b', ha', hb', hrel⟩ | ⟨a', b', ha', hb', hrel⟩
      · refine Or.inl ⟨Fin.cons a₁ a', Fin.cons b₀ b', ?_, ?_, ?_⟩
        · exact Fin.cases ha₁A fun i => (ha' i).1
        · exact Fin.cases hb₀ fun j => (hb' j).1
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [ha₁b]
          · simp [(hb' j').2]
          · simp [(ha' i').2]
          · simpa [Fin.succ_le_succ_iff] using hrel i' j'
      · exact Or.inr ⟨a', b', fun i => (ha' i).1, fun j => (hb' j).1, hrel⟩
    · obtain ⟨y₀, ⟨hy₀P, hy₀not⟩, hT, _⟩ := hRight
      rcases tree_ladder R (p + 1) q {x ∈ {x ∈ A | ¬ R x b₀} | R x y₀}
          {y ∈ P | ¬ R a₁ y} hT with
        ⟨a', b', ha', hb', hrel⟩ | ⟨a', b', ha', hb', hrel⟩
      · exact Or.inl ⟨a', b', fun i => (ha' i).1.1, fun j => (hb' j).1, hrel⟩
      · refine Or.inr ⟨Fin.cons a₁ a', Fin.cons y₀ b', ?_, ?_, ?_⟩
        · exact Fin.cases ha₁A fun i => (ha' i).1.1
        · exact Fin.cases hy₀P fun j => (hb' j).1
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp [hy₀not]
          · simp [(hb' j').2]
          · simp [(ha' i').2, Fin.succ_pos]
          · simpa [Fin.succ_lt_succ_iff] using hrel i' j'

private theorem stable_no_tree
    {F : Type} [Field F] (hstab : IsStableField F)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin 2)) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    ∃ K : ℕ, ¬ HasTreeOn
      (fun (x : F) (b : F × F) => φ.Realize (Sum.elim (fun _ => x) ![b.1, b.2]))
      K Set.univ Set.univ := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  obtain ⟨N, hN⟩ := hstab 1 2 φ
  refine ⟨treeBound (N + 1) N, fun h => ?_⟩
  rcases tree_ladder
      (fun (x : F) (b : F × F) => φ.Realize (Sum.elim (fun _ => x) ![b.1, b.2]))
      (N + 1) N Set.univ Set.univ h with
    ⟨a, b, _, _, hrel⟩ | ⟨a, b, _, _, hrel⟩
  · apply hN
    refine ⟨fun i _ => a i.succ, fun j => ![(b j.castSucc).1, (b j.castSucc).2], fun i j => ?_⟩
    have := hrel i.succ j.castSucc
    refine this.trans ?_
    change i.1 + 1 ≤ j.1 ↔ i.1 < j.1
    omega
  · apply hN
    refine ⟨fun i _ => a i.rev, fun j => ![(b j.rev).1, (b j.rev).2], fun i j => ?_⟩
    have := hrel i.rev j.rev
    refine this.trans ?_
    change j.rev.1 < i.rev.1 ↔ i.1 < j.1
    rw [Fin.val_rev, Fin.val_rev]
    have hi := i.2; have hj := j.2
    omega

private def treeFormula (φ : Language.ring.Formula (Fin 1 ⊕ Fin 2)) :
    ℕ → {k : ℕ} → Language.ring.Formula (Fin 1 ⊕ Fin k) →
      Language.ring.Formula (Fin k)
  | 0, _, ψ => ex1 (substF (Sum.elim (fun _ => Sum.inr 0) Sum.inl) ψ)
  | r + 1, k, ψ =>
    let φLift : Language.ring.Formula (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) φ
    let ψLift : Language.ring.Formula (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) ψ
    let toPair : Fin 1 ⊕ (Fin 2 ⊕ Fin k) → Fin 1 ⊕ Fin (2 + k) :=
      Sum.elim Sum.inl (fun j => Sum.inr (finSumFinEquiv j))
    let fromPair : Fin (2 + k) → Fin 2 ⊕ Fin k := fun j => finSumFinEquiv.symm j
    let posF : Language.ring.Formula (Fin (2 + k)) :=
      treeFormula φ r (substF toPair (ψLift ⊓ φLift))
    let negF : Language.ring.Formula (Fin (2 + k)) :=
      treeFormula φ r (substF toPair (ψLift ⊓ ∼ φLift))
    ex2 (substF fromPair (posF ⊓ negF))

private theorem realize_treeFormula {F : Type} [Field F]
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin 2)) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    ∀ (r : ℕ) {k : ℕ} (ψ : Language.ring.Formula (Fin 1 ⊕ Fin k)) (u : Fin k → F),
      (treeFormula φ r ψ).Realize u ↔
        HasTreeOn (fun (x : F) (b : F × F) => φ.Realize (Sum.elim (fun _ => x) ![b.1, b.2]))
          r {x : F | ψ.Realize (Sum.elim (fun _ => x) u)} Set.univ
  | 0, _, ψ, u => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    dsimp only [treeFormula, HasTreeOn, Set.Nonempty, Set.mem_ofPred_eq]
    rw [realize_ex1]
    refine exists_congr fun x => ?_
    rw [realize_substF]
    exact iff_of_eq (congrArg (Formula.Realize ψ) (funext fun i => by
      cases i with
      | inl j => fin_cases j; simp
      | inr j => simp))
  | r + 1, k, ψ, u => by
    let := FirstOrder.Ring.compatibleRingOfRing F
    dsimp only [treeFormula, HasTreeOn]
    rw [realize_ex2]
    let toPair : Fin 1 ⊕ (Fin 2 ⊕ Fin k) → Fin 1 ⊕ Fin (2 + k) :=
      Sum.elim Sum.inl (fun j => Sum.inr (finSumFinEquiv j))
    let φLift : Language.ring.Formula (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) φ
    let ψLift : Language.ring.Formula (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) ψ
    let posψ : Language.ring.Formula (Fin 1 ⊕ Fin (2 + k)) := substF toPair (ψLift ⊓ φLift)
    let negψ : Language.ring.Formula (Fin 1 ⊕ Fin (2 + k)) := substF toPair (ψLift ⊓ ∼ φLift)
    constructor
    · rintro ⟨c, t, hct⟩
      rw [realize_substF, Formula.Realize, BoundedFormula.realize_inf] at hct
      change (treeFormula φ r posψ).Realize _ ∧ (treeFormula φ r negψ).Realize _ at hct
      rw [realize_treeFormula (F := F) φ r posψ, realize_treeFormula (F := F) φ r negψ] at hct
      refine ⟨(c, t), trivial, ?_, ?_⟩
      · refine hct.1.mono (fun x hx => ?_) Set.Subset.rfl
        dsimp only [Set.mem_ofPred_eq, posψ] at hx ⊢
        rw [realize_substF (F := F), Formula.Realize, BoundedFormula.realize_inf] at hx
        exact ⟨by have h1 : ψLift.Realize _ := hx.1
                  dsimp only [ψLift] at h1; rw [realize_substF (F := F)] at h1
                  refine (congrArg (Formula.Realize ψ) (funext fun i => by
                    cases i with
                    | inl j => fin_cases j; simp [toPair]
                    | inr j => simp [toPair])).mp h1,
          by have h2 : φLift.Realize _ := hx.2
             rw [realize_substF (F := F)] at h2
             refine (congrArg (Formula.Realize φ) (funext fun i => by
               cases i with
               | inl j => fin_cases j; simp [toPair]
               | inr j => fin_cases j <;> simp [toPair])).mp h2⟩
      · refine hct.2.mono (fun x hx => ?_) Set.Subset.rfl
        dsimp only [Set.mem_ofPred_eq, negψ] at hx ⊢
        rw [realize_substF (F := F), Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_not] at hx
        refine ⟨by have h1 : ψLift.Realize _ := hx.1
                   dsimp only [ψLift] at h1; rw [realize_substF (F := F)] at h1
                   refine (congrArg (Formula.Realize ψ) (funext fun i => by
                     cases i with
                     | inl j => fin_cases j; simp [toPair]
                     | inr j => simp [toPair])).mp h1,
          fun hφ => hx.2 ?_⟩
        change φLift.Realize _
        rw [realize_substF (F := F)]
        exact (congrArg (Formula.Realize φ) (funext fun i => by
          cases i with
          | inl j => fin_cases j; simp [toPair]
          | inr j => fin_cases j <;> simp [toPair])).mpr hφ
    · rintro ⟨⟨c, t⟩, _, hL, hR⟩
      refine ⟨c, t, ?_⟩
      rw [realize_substF, Formula.Realize, BoundedFormula.realize_inf]
      change (treeFormula φ r posψ).Realize _ ∧ (treeFormula φ r negψ).Realize _
      rw [realize_treeFormula (F := F) φ r posψ, realize_treeFormula (F := F) φ r negψ]
      constructor
      · refine hL.mono (fun x hx => ?_) Set.Subset.rfl
        dsimp only [Set.mem_ofPred_eq, posψ] at hx ⊢
        rw [realize_substF (F := F), Formula.Realize, BoundedFormula.realize_inf]
        exact ⟨by change ψLift.Realize _
                  dsimp only [ψLift]; rw [realize_substF (F := F)]
                  exact (congrArg (Formula.Realize ψ) (funext fun i => by
                    cases i with
                    | inl j => fin_cases j; simp [toPair]
                    | inr j => simp [toPair])).mpr hx.1,
          by change φLift.Realize _
             rw [realize_substF (F := F)]
             exact (congrArg (Formula.Realize φ) (funext fun i => by
               cases i with
               | inl j => fin_cases j; simp [toPair]
               | inr j => fin_cases j <;> simp [toPair])).mpr hx.2⟩
      · refine hR.mono (fun x hx => ?_) Set.Subset.rfl
        dsimp only [Set.mem_ofPred_eq, negψ] at hx ⊢
        rw [realize_substF (F := F), Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_not]
        refine ⟨by change ψLift.Realize _
                   dsimp only [ψLift]; rw [realize_substF (F := F)]
                   exact (congrArg (Formula.Realize ψ) (funext fun i => by
                     cases i with
                     | inl j => fin_cases j; simp [toPair]
                     | inr j => simp [toPair])).mpr hx.1,
          fun hφ => hx.2 ?_⟩
        change φLift.Realize _ at hφ
        rw [realize_substF (F := F)] at hφ
        exact (congrArg (Formula.Realize φ) (funext fun i => by
          cases i with
          | inl j => fin_cases j; simp [toPair]
          | inr j => fin_cases j <;> simp [toPair])).mp hφ

-- Poizat additive connectedness with extra parameters.

private theorem stable_addSubgroup_eq_top_of_finiteIndex_params
    {F : Type} [Field F] [Infinite F] (hstab : IsStableField F)
    {k : ℕ} (u : Fin k → F)
    (G : AddSubgroup F)
    (φ : Language.ring.Formula (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))
    (hφ : letI := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x c : F), φ.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => c) u)) ↔
        ∃ y ∈ G, c * y = x)
    (hfin : G.index ≠ 0) :
    G = ⊤ := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  let φ' : Language.ring.Formula (Fin 1 ⊕ Fin (1 + k)) :=
    substF (Sum.elim Sum.inl (fun j : Fin 1 ⊕ Fin k => Sum.inr (finSumFinEquiv j))) φ
  let H : (Fin (1 + k) → F) → AddSubgroup F := fun b =>
    { carrier := {x : F | ∃ y ∈ G, b (Fin.castAdd k 0) * y = x}
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, G.add_mem hy₁ hy₂, by ring⟩
      zero_mem' := ⟨0, G.zero_mem, by ring⟩
      neg_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, G.neg_mem hy, by ring⟩ }
  let mkParam : F → Fin (1 + k) → F := fun c => Fin.addCases (fun _ => c) u
  have hmk0 : ∀ c : F, mkParam c (Fin.castAdd k 0) = c := fun c => by simp [mkParam]
  obtain ⟨N, hN⟩ := hstab 1 (1 + k) φ'
  have hN_irred : ¬ ∃ (a : Fin N → F) (c : Fin N → F),
      ∀ i j : Fin N, a i ∈ H (mkParam (c j)) ↔ i ≠ j := by
    rintro ⟨a, c, hac⟩
    apply hN
    let s : Fin N → Fin 1 → F := fun i _ =>
      ∑ t ∈ Finset.univ.filter (fun t : Fin N => t ≤ i), a t
    refine ⟨s, fun j => mkParam (c j), fun i j => ?_⟩
    rw [realize_substF]
    have hcomp :
        Sum.elim (s i) (mkParam (c j)) ∘
          Sum.elim Sum.inl (fun j' : Fin 1 ⊕ Fin k => Sum.inr (finSumFinEquiv j')) =
          Sum.elim (fun _ => s i 0) (Sum.elim (fun _ => c j) u) := by
      ext z
      cases z with
      | inl p => fin_cases p; simp
      | inr q =>
        cases q with
        | inl p => fin_cases p; simp [mkParam]
        | inr p => simp [mkParam]
    rw [hcomp, hφ (s i 0) (c j)]
    change s i 0 ∈ H (mkParam (c j)) ↔ i < j
    constructor
    · intro hs
      by_contra hge
      have hji : j ≤ i := le_of_not_gt hge
      have hmem_j : j ∈ Finset.univ.filter (fun t : Fin N => t ≤ i) := by simp [hji]
      have hsplit : s i 0 = a j + ∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a t :=
        (Finset.add_sum_erase _ _ hmem_j).symm
      have hrest : (∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a t) ∈
          H (mkParam (c j)) :=
        AddSubgroup.sum_mem _ fun t ht => (hac t j).mpr (Finset.ne_of_mem_erase ht)
      rw [hsplit] at hs
      have haj : a j ∈ H (mkParam (c j)) := by
        have := (H (mkParam (c j))).sub_mem hs hrest
        simpa using this
      exact (hac j j).mp haj rfl
    · intro hij
      exact AddSubgroup.sum_mem _ fun t ht =>
        (hac t j).mpr (ne_of_lt (lt_of_le_of_lt (Finset.mem_filter.mp ht).2 hij))
  let Hc : F → AddSubgroup F := fun c => H (mkParam c)
  have hHc_mem : ∀ (c x : F), x ∈ Hc c ↔ ∃ y ∈ G, c * y = x := fun c x => by
    change (∃ y ∈ G, mkParam c (Fin.castAdd k 0) * y = x) ↔ ∃ y ∈ G, c * y = x
    rw [hmk0]
  have hidx_scale : ∀ c : F, c ≠ 0 → (Hc c).index = G.index := by
    intro c hc
    have hmap_mem : G ≤ (Hc c).comap (AddMonoidHom.mulLeft c) := fun x hx =>
      (hHc_mem c (c * x)).mpr ⟨x, hx, rfl⟩
    let qmap : (F ⧸ G) → (F ⧸ Hc c) :=
      QuotientAddGroup.map G (Hc c) (AddMonoidHom.mulLeft c) hmap_mem
    have hbij : Function.Bijective qmap := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with
        | H x₁ =>
          induction q₂ using QuotientAddGroup.induction_on with
          | H x₂ =>
            dsimp only [qmap] at hq
            change QuotientAddGroup.mk ((AddMonoidHom.mulLeft c) x₁) =
              QuotientAddGroup.mk ((AddMonoidHom.mulLeft c) x₂) at hq
            rw [QuotientAddGroup.eq] at hq ⊢
            obtain ⟨y, hyG, hy⟩ := (hHc_mem c _).mp hq
            have hxy : y = -x₁ + x₂ := by
              apply mul_left_cancel₀ hc
              simpa [mul_add] using hy
            rwa [← hxy]
      · intro q
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          refine ⟨QuotientAddGroup.mk (c⁻¹ * x), ?_⟩
          dsimp only [qmap]
          change QuotientAddGroup.mk (c * (c⁻¹ * x)) = QuotientAddGroup.mk x
          rw [mul_inv_cancel_left₀ hc]
    exact (Nat.card_congr (Equiv.ofBijective qmap hbij)).symm
  have hirred_sub : ∀ s : Finset F, (∀ c ∈ s, c ≠ 0) →
      ∃ t ⊆ s, (⨅ c ∈ t, Hc c) = (⨅ c ∈ s, Hc c) ∧
        ∀ c ∈ t, ¬ ((⨅ d ∈ t.erase c, Hc d) ≤ Hc c) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      by_cases h : ∀ c ∈ s, ¬ ((⨅ d ∈ s.erase c, Hc d) ≤ Hc c)
      · exact ⟨s, Finset.Subset.refl s, rfl, h⟩
      · push Not at h
        obtain ⟨c, hc, hle⟩ := h
        obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ :=
          ih (s.erase c) (Finset.erase_ssubset hc) (fun d hd => hs d (Finset.mem_of_mem_erase hd))
        refine ⟨t, ht_sub.trans (Finset.erase_subset c s), ht_eq.trans ?_, ht_irred⟩
        apply le_antisymm
        · refine le_iInf fun d => le_iInf fun hd => ?_
          by_cases hdc : d = c
          · subst hdc; exact hle
          · exact iInf₂_le d (Finset.mem_erase.mpr ⟨hdc, hd⟩)
        · exact le_iInf fun d => le_iInf fun hd => iInf₂_le d (Finset.mem_of_mem_erase hd)
  have hcard_lt : ∀ t : Finset F,
      (∀ c ∈ t, ¬ ((⨅ d ∈ t.erase c, Hc d) ≤ Hc c)) → t.card < N := by
    intro t ht
    by_contra hge
    push Not at hge
    let e := t.equivFin
    let g : Fin N → F := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1
    have hg_mem : ∀ i : Fin N, g i ∈ t := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hfin' : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin t.card) =
          ⟨j.1, lt_of_lt_of_le j.2 hge⟩ := e.symm.injective (Subtype.ext hij)
      exact Fin.ext (by simpa using congrArg Fin.val hfin')
    have hpick : ∀ i : Fin N, ∃ a : F, a ∉ Hc (g i) ∧
        ∀ j : Fin N, j ≠ i → a ∈ Hc (g j) := by
      intro i
      obtain ⟨a, ha_in, ha_out⟩ := SetLike.not_le_iff_exists.mp (ht (g i) (hg_mem i))
      refine ⟨a, ha_out, fun j hji => ?_⟩
      have hle : (⨅ d ∈ t.erase (g i), Hc d) ≤ Hc (g j) :=
        iInf₂_le (g j) (Finset.mem_erase.mpr ⟨fun h => hji (hg_inj h), hg_mem j⟩)
      exact hle ha_in
    choose a ha_out ha_in using hpick
    exact hN_irred ⟨a, g, fun i j =>
      ⟨fun hm hij => by subst hij; exact ha_out i hm, fun hij => ha_in i j hij.symm⟩⟩
  have hidx_le : ∀ s : Finset F, (∀ c ∈ s, c ≠ 0) →
      (⨅ c ∈ s, Hc c).index ≤ G.index ^ N := by
    intro s hs
    obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ := hirred_sub s hs
    rw [← ht_eq]
    have hmul_le : ∀ u' : Finset F, (∀ c ∈ u', c ≠ 0) →
        (⨅ c ∈ u', Hc c).index ≤ G.index ^ u'.card := by
      intro u'
      induction u' using Finset.induction with
      | empty => intro _; simp
      | @insert c u' hcu ih =>
        intro hu'
        have hstep : (⨅ d ∈ insert c u', Hc d) = Hc c ⊓ (⨅ d ∈ u', Hc d) := by
          simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
        rw [hstep, Finset.card_insert_of_notMem hcu, pow_succ, mul_comm]
        have h1 : (Hc c ⊓ (⨅ d ∈ u', Hc d)).index ≤ (Hc c).index * (⨅ d ∈ u', Hc d).index :=
          AddSubgroup.index_inf_le
        rw [hidx_scale c (hu' c (Finset.mem_insert_self c u'))] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (ih fun d hd => hu' d (Finset.mem_insert_of_mem hd)))
    exact (hmul_le t fun c hc => hs c (ht_sub hc)).trans
      (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr hfin) (hcard_lt t ht_irred).le)
  let idxSet : Set ℕ := {m : ℕ | ∃ s : Finset F, (∀ c ∈ s, c ≠ 0) ∧
    (⨅ c ∈ s, Hc c).index = m}
  have hne_idx : idxSet.Nonempty := ⟨1, ∅, by simp, by simp⟩
  have hbdd_idx : BddAbove idxSet := ⟨G.index ^ N, by rintro _ ⟨s, hs, rfl⟩; exact hidx_le s hs⟩
  obtain ⟨s₀, hs₀_nz, hs₀_max⟩ := Nat.sSup_mem hne_idx hbdd_idx
  let I : AddSubgroup F := ⨅ c ∈ s₀, Hc c
  have hI_fin : I.index ≠ 0 := by
    have hge : 1 ≤ sSup idxSet := le_csSup hbdd_idx (show 1 ∈ idxSet from ⟨∅, by simp, by simp⟩)
    rw [show I.index = sSup idxSet from hs₀_max]
    omega
  have hI_le : ∀ c : F, c ≠ 0 → I ≤ Hc c := by
    intro c hc
    by_contra hnot
    have hlt_sub : I ⊓ Hc c < I := lt_of_le_of_ne inf_le_left fun heq => hnot (heq ▸ inf_le_right)
    have hstrict : I.index < (I ⊓ Hc c).index := by
      have hrel : (I ⊓ Hc c).index =
          (AddSubgroup.addSubgroupOf (I ⊓ Hc c) I).index * I.index :=
        (AddSubgroup.relIndex_mul_index (inf_le_left : I ⊓ Hc c ≤ I)).symm
      have hrel_gt : 1 < (AddSubgroup.addSubgroupOf (I ⊓ Hc c) I).index := by
        by_contra hle1
        push Not at hle1
        have hpos_rel : (AddSubgroup.addSubgroupOf (I ⊓ Hc c) I).index ≠ 0 := by
          intro hz
          have hfin_inf : (I ⊓ Hc c).index ≠ 0 :=
            AddSubgroup.index_inf_ne_zero hI_fin (by rw [hidx_scale c hc]; exact hfin)
          rw [hrel, hz, zero_mul] at hfin_inf
          exact hfin_inf rfl
        have htop := AddSubgroup.index_eq_one.mp (Nat.le_antisymm hle1 (Nat.pos_of_ne_zero hpos_rel))
        have hle_back : I ≤ I ⊓ Hc c := fun x hx => by
          have : (⟨x, hx⟩ : I) ∈ AddSubgroup.addSubgroupOf (I ⊓ Hc c) I := by rw [htop]; trivial
          exact this
        exact hlt_sub.not_ge hle_back
      rw [hrel]
      nlinarith [Nat.one_le_iff_ne_zero.mpr hI_fin]
    have hmem_new : (I ⊓ Hc c).index ∈ idxSet := by
      refine ⟨insert c s₀, fun d hd => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hd with rfl | hds
        · exact hc
        · exact hs₀_nz d hds
      · change (⨅ d ∈ insert c s₀, Hc d).index = (I ⊓ Hc c).index
        congr 1
        rw [Finset.iInf_insert, inf_comm]
    exact lt_irrefl _ (lt_of_lt_of_le hstrict (hs₀_max ▸ le_csSup hbdd_idx hmem_new))
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, AddSubgroup.index_bot] at hI_fin
    exact hI_fin Nat.card_eq_zero_of_infinite
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI_ne_bot (le_antisymm (fun x hx => by simpa using hall x hx) bot_le)
  have hI_mul : ∀ a x : F, x ∈ I → a * x ∈ I := by
    intro a x hx
    by_cases ha : a = 0
    · simp [ha, I.zero_mem]
    · change a * x ∈ ⨅ c ∈ s₀, Hc c
      rw [AddSubgroup.mem_iInf]; intro c
      rw [AddSubgroup.mem_iInf]; intro hc
      have hx_in := (hHc_mem (a⁻¹ * c) x).mp
        (hI_le (a⁻¹ * c) (mul_ne_zero (inv_ne_zero ha) (hs₀_nz c hc)) hx)
      obtain ⟨y, hyG, hy⟩ := hx_in
      exact (hHc_mem c (a * x)).mpr ⟨y, hyG, by rw [← hy]; field_simp⟩
  have htop_I : I = ⊤ := by
    ext x; simp only [AddSubgroup.mem_top, iff_true]
    have := hI_mul (x * z⁻¹) z hzI
    rwa [mul_assoc, inv_mul_cancel₀ hz0, mul_one] at this
  ext x; simp only [AddSubgroup.mem_top, iff_true]
  obtain ⟨y, hyG, hy⟩ := (hHc_mem 1 x).mp (hI_le 1 one_ne_zero (by rw [htop_I]; trivial))
  rw [one_mul] at hy
  rwa [← hy]

-- Generic (big/syndetic) subsets of (F, +) in a stable field.

private def IsBig {F : Type} [Field F] (X : Set F) : Prop :=
  ∃ T : Finset F, ∀ x : F, ∃ t ∈ T, x - t ∈ X

private theorem isBig_univ {F : Type} [Field F] : IsBig (Set.univ : Set F) :=
  ⟨{0}, fun _ => ⟨0, Finset.mem_singleton_self 0, trivial⟩⟩

private theorem IsBig.nonempty {F : Type} [Field F] {X : Set F} (h : IsBig X) : X.Nonempty := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨t, _, ht⟩ := hT 0
  exact ⟨0 - t, ht⟩

private theorem IsBig.mono {F : Type} [Field F] {X Y : Set F}
    (hXY : X ⊆ Y) (hX : IsBig X) : IsBig Y :=
  let ⟨T, hT⟩ := hX; ⟨T, fun x => let ⟨t, ht, hx⟩ := hT x; ⟨t, ht, hXY hx⟩⟩

private theorem isBig_affine_image {F : Type} [Field F] {X : Set F}
    (a : Fˣ) (s : F) (hX : IsBig X) :
    IsBig ((fun z : F => (a : F) * z + s) '' X) := by
  classical
  obtain ⟨T, hT⟩ := hX
  refine ⟨T.image (fun t => (a : F) * t), fun x => ?_⟩
  obtain ⟨t, ht, hx⟩ := hT (((a⁻¹ : Fˣ) : F) * (x - s))
  refine ⟨(a : F) * t, Finset.mem_image_of_mem _ ht, ((a⁻¹ : Fˣ) : F) * (x - s) - t, hx, ?_⟩
  have ha : (a : F) * ((a⁻¹ : Fˣ) : F) = 1 := Units.mul_inv a
  linear_combination (x - s) * ha

private theorem not_isBig_singleton {F : Type} [Field F] [Infinite F] (x₀ : F) :
    ¬ IsBig ({x₀} : Set F) := by
  classical
  rintro ⟨T, hT⟩
  have hsurj : ∀ x : F, x ∈ T.image (fun t => t + x₀) := fun x => by
    obtain ⟨t, ht, hx⟩ := hT x
    rw [Set.mem_singleton_iff] at hx
    exact Finset.mem_image.mpr ⟨t, ht, by linear_combination -hx⟩
  exact Set.infinite_univ ((T.image (fun t => t + x₀)).finite_toSet.subset fun x _ => hsurj x)

private theorem ladder_of_fip {F : Type} (R : F → F → Prop)
    (hp : ∀ S : Finset F, ∃ x : F, ∀ y ∈ S, R x y)
    (hq : ∀ S : Finset F, ∃ y : F, ∀ x ∈ S, ¬ R x y) :
    ∀ N : ℕ, ∃ (a b : Fin N → F), ∀ i j : Fin N, R (a i) (b j) ↔ j < i
  | 0 => ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  | N + 1 => by
    classical
    obtain ⟨a, b, hab⟩ := ladder_of_fip R hp hq N
    obtain ⟨aN, haN⟩ := hp (Finset.univ.image b)
    let S : Finset F := insert aN (Finset.univ.image a)
    obtain ⟨bN, hbN⟩ := hq S
    refine ⟨Fin.snoc a aN, Fin.snoc b bN, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.snoc_last, lt_self_iff_false, iff_false]
      exact hbN aN (Finset.mem_insert_self aN _)
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_lt_last, iff_true]
      exact haN (b j') (Finset.mem_image_of_mem b (Finset.mem_univ j'))
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · intro h
        exact absurd h (hbN (a i') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i'))))
      · intro hlt
        exact absurd hlt (not_lt.mpr (Fin.le_last i'.castSucc))
    · simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
      exact hab i' j'

private theorem isBig_or_compl {F : Type} [Field F] (hstab : IsStableField F)
    {k : ℕ} (u : Fin k → F) (ψ : Language.ring.Formula (Fin 1 ⊕ Fin k)) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    let X : Set F := {x : F | ψ.Realize (Sum.elim (fun _ => x) u)}
    IsBig X ∨ IsBig Xᶜ := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  intro X
  by_contra hneither
  push Not at hneither
  obtain ⟨hnotX, hnotXc⟩ := hneither
  have hp : ∀ S : Finset F, ∃ x : F, ∀ y ∈ S, x - y ∈ X := fun S => by
    by_contra hall; push Not at hall
    exact hnotXc ⟨S, hall⟩
  have hq : ∀ S : Finset F, ∃ y : F, ∀ x ∈ S, x - y ∉ X := fun S => by
    by_contra hall; push Not at hall
    refine hnotX ⟨S.image (fun x => -x), fun z => ?_⟩
    obtain ⟨x, hx, hxz⟩ := hall (-z)
    exact ⟨-x, Finset.mem_image_of_mem _ hx, by rwa [show z - -x = x - -z by ring]⟩
  let δ : Language.ring.Formula (Fin 1 ⊕ Fin (1 + k)) :=
    let xT : Language.ring.Term (Fin 1 ⊕ Fin (1 + k)) := Term.var (Sum.inl 0)
    let yT : Language.ring.Term (Fin 1 ⊕ Fin (1 + k)) := Term.var (Sum.inr (Fin.castAdd k 0))
    BoundedFormula.subst ψ (Sum.elim (fun _ => xT + -yT) (fun j => Term.var (Sum.inr (Fin.natAdd 1 j))))
  obtain ⟨N, hN⟩ := hstab 1 (1 + k) δ
  obtain ⟨a, b, hab⟩ := ladder_of_fip (fun x y => x - y ∈ X) hp hq N
  apply hN
  refine ⟨fun i _ => a i.rev, fun j => Fin.addCases (fun _ => b j.rev) u, fun i j => ?_⟩
  simp only [δ, Formula.Realize, BoundedFormula.realize_subst]
  have hfun : (fun z : Fin 1 ⊕ Fin k =>
      (Sum.elim (fun _ : Fin 1 => (Term.var (Sum.inl (0 : Fin 1)) : Language.ring.Term (Fin 1 ⊕ Fin (1 + k))) +
          -(Term.var (Sum.inr (Fin.castAdd k (0 : Fin 1)))))
        (fun j' : Fin k => Term.var (Sum.inr (Fin.natAdd 1 j'))) z).realize
          (Sum.elim (fun _ => a i.rev) (Fin.addCases (fun _ => b j.rev) u))) =
      Sum.elim (fun _ => a i.rev - b j.rev) u := by
    ext z
    cases z with
    | inl p => fin_cases p; simp [sub_eq_add_neg]
    | inr p => simp
  have hreal :
      BoundedFormula.Realize ψ
        (fun z => (Sum.elim (fun _ : Fin 1 => (Term.var (Sum.inl (0 : Fin 1)) : Language.ring.Term (Fin 1 ⊕ Fin (1 + k))) +
            -(Term.var (Sum.inr (Fin.castAdd k (0 : Fin 1)))))
          (fun j' : Fin k => Term.var (Sum.inr (Fin.natAdd 1 j'))) z).realize
            (Sum.elim (fun _ => a i.rev) (Fin.addCases (fun _ => b j.rev) u)))
        default ↔ a i.rev - b j.rev ∈ X := by
    rw [hfun]; rfl
  refine hreal.trans ((hab i.rev j.rev).trans ?_)
  change j.rev.1 < i.rev.1 ↔ i.1 < j.1
  rw [Fin.val_rev, Fin.val_rev]
  have hi := i.2; have hj := j.2; omega

private theorem isBig_fin_union_exists {F : Type} [Field F] (hstab : IsStableField F)
    {ι : Type*} [Fintype ι] {k : ℕ}
    (u : Fin k → F) (ψ : ι → Language.ring.Formula (Fin 1 ⊕ Fin k))
    (hcover : letI := FirstOrder.Ring.compatibleRingOfRing F
      IsBig (⋃ i : ι, {x : F | (ψ i).Realize (Sum.elim (fun _ => x) u)})) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    ∃ i : ι, IsBig {x : F | (ψ i).Realize (Sum.elim (fun _ => x) u)} := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  have hbin : ∀ (A B : Language.ring.Formula (Fin 1 ⊕ Fin k)),
      IsBig ({x : F | A.Realize (Sum.elim (fun _ => x) u)} ∪
             {x : F | B.Realize (Sum.elim (fun _ => x) u)}) →
      IsBig {x : F | A.Realize (Sum.elim (fun _ => x) u)} ∨
      IsBig {x : F | B.Realize (Sum.elim (fun _ => x) u)} := by
    intro A B ⟨T, hT⟩
    let Tlist : List F := T.toList
    let tVec : Fin Tlist.length → F := fun i => Tlist.get i
    let shiftF : Fin Tlist.length → Language.ring.Formula (Fin 1 ⊕ Fin (Tlist.length + k)) :=
      fun idx =>
        let xT : Language.ring.Term (Fin 1 ⊕ Fin (Tlist.length + k)) := Term.var (Sum.inl 0)
        let tT : Language.ring.Term (Fin 1 ⊕ Fin (Tlist.length + k)) :=
          Term.var (Sum.inr (Fin.castAdd k idx))
        BoundedFormula.subst A (Sum.elim (fun _ => xT + -tT)
          (fun j => Term.var (Sum.inr (Fin.natAdd Tlist.length j))))
    let unionF : Language.ring.Formula (Fin 1 ⊕ Fin (Tlist.length + k)) :=
      (List.finRange Tlist.length).foldr (fun idx acc => shiftF idx ⊔ acc) ⊥
    have hmem_union : ∀ x : F,
        unionF.Realize (Sum.elim (fun _ => x) (Fin.addCases tVec u)) ↔
        ∃ t ∈ T, A.Realize (Sum.elim (fun _ => x - t) u) := by
      intro x
      have hfold : ∀ (L : List (Fin Tlist.length)),
          (L.foldr (fun idx acc => shiftF idx ⊔ acc) ⊥).Realize
            (Sum.elim (fun _ => x) (Fin.addCases tVec u)) ↔
          ∃ idx ∈ L, (shiftF idx).Realize (Sum.elim (fun _ => x) (Fin.addCases tVec u)) := by
        intro L
        induction L with
        | nil => simp [Formula.Realize]
        | cons idx L ih =>
          simp only [List.foldr_cons, List.mem_cons, Formula.Realize, BoundedFormula.realize_sup]
          change (shiftF idx).Realize (Sum.elim (fun _ => x) (Fin.addCases tVec u)) ∨
              (List.foldr (fun idx acc => shiftF idx ⊔ acc) ⊥ L).Realize
                (Sum.elim (fun _ => x) (Fin.addCases tVec u)) ↔
              ∃ idx_1, (idx_1 = idx ∨ idx_1 ∈ L) ∧
                (shiftF idx_1).Realize (Sum.elim (fun _ => x) (Fin.addCases tVec u))
          rw [ih]
          exact ⟨fun h => h.elim (fun h1 => ⟨idx, Or.inl rfl, h1⟩)
            (fun ⟨j, hj, h2⟩ => ⟨j, Or.inr hj, h2⟩),
            fun ⟨j, hj, h⟩ => hj.elim (fun he => Or.inl (he ▸ h))
              (fun hm => Or.inr ⟨j, hm, h⟩)⟩
      rw [hfold (List.finRange Tlist.length)]
      constructor
      · rintro ⟨idx, _, hidx⟩
        refine ⟨Tlist.get idx, Finset.mem_toList.mp (List.get_mem Tlist idx), ?_⟩
        simp only [shiftF, Formula.Realize, BoundedFormula.realize_subst] at hidx
        exact (congrArg (fun v => BoundedFormula.Realize A v default) (funext fun z => by
          cases z with
          | inl p => fin_cases p; simp [tVec, sub_eq_add_neg]
          | inr p => simp)).mp hidx
      · rintro ⟨t, ht, hAt⟩
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr ht)
        refine ⟨idx, List.mem_finRange idx, ?_⟩
        simp only [shiftF, Formula.Realize, BoundedFormula.realize_subst]
        exact (congrArg (fun v => BoundedFormula.Realize A v default) (funext fun z => by
          cases z with
          | inl p => fin_cases p; simp [tVec, sub_eq_add_neg]; rfl
          | inr p => simp)).mpr hAt
    rcases isBig_or_compl hstab (Fin.addCases tVec u) unionF with hU | hUc
    · left
      obtain ⟨S, hS⟩ := hU
      refine ⟨S.biUnion (fun s => T.image (fun t => s + t)), fun x => ?_⟩
      obtain ⟨s, hs, hxs⟩ := hS x
      obtain ⟨t, ht, hxst⟩ := (hmem_union (x - s)).mp hxs
      refine ⟨s + t, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ ht⟩, ?_⟩
      rwa [show x - (s + t) = (x - s) - t by ring]
    · right
      obtain ⟨S, hS⟩ := hUc
      refine ⟨S.biUnion (fun s => T.image (fun t => s + t)), fun x => ?_⟩
      obtain ⟨s, hs, hxs⟩ := hS x
      have hnotA : ∀ t ∈ T, ¬ A.Realize (Sum.elim (fun _ => (x - s) - t) u) := fun t ht hAt =>
        hxs ((hmem_union (x - s)).mpr ⟨t, ht, hAt⟩)
      obtain ⟨t, ht, hor⟩ := hT (x - s)
      rcases hor with hA | hB
      · exact absurd hA (hnotA t ht)
      · refine ⟨s + t, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ ht⟩, ?_⟩
        rwa [show x - (s + t) = (x - s) - t by ring]
  have hfinset : ∀ (s : Finset ι),
      IsBig (⋃ i ∈ s, {x : F | (ψ i).Realize (Sum.elim (fun _ => x) u)}) →
      ∃ i ∈ s, IsBig {x : F | (ψ i).Realize (Sum.elim (fun _ => x) u)} := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro h
      obtain ⟨_, hx⟩ := h.nonempty
      simp at hx
    | @insert i s his ih =>
      intro h
      let restF : Language.ring.Formula (Fin 1 ⊕ Fin k) :=
        s.toList.foldr (fun j acc => ψ j ⊔ acc) ⊥
      have hrest : ∀ x : F, restF.Realize (Sum.elim (fun _ => x) u) ↔
          ∃ j ∈ s, (ψ j).Realize (Sum.elim (fun _ => x) u) := by
        intro x
        have hfold : ∀ (L : List ι),
            (L.foldr (fun j acc => ψ j ⊔ acc) ⊥).Realize (Sum.elim (fun _ => x) u) ↔
            ∃ j ∈ L, (ψ j).Realize (Sum.elim (fun _ => x) u) := by
          intro L; induction L with
          | nil => simp [Formula.Realize]
          | cons j L ihL =>
            simp only [List.foldr_cons, List.mem_cons, Formula.Realize, BoundedFormula.realize_sup]
            change (ψ j).Realize (Sum.elim (fun _ => x) u) ∨
                (List.foldr (fun j acc => ψ j ⊔ acc) ⊥ L).Realize (Sum.elim (fun _ => x) u) ↔
                ∃ j_1, (j_1 = j ∨ j_1 ∈ L) ∧ (ψ j_1).Realize (Sum.elim (fun _ => x) u)
            rw [ihL]
            exact ⟨fun h => h.elim (fun h1 => ⟨j, Or.inl rfl, h1⟩)
              (fun ⟨j', hj', h2⟩ => ⟨j', Or.inr hj', h2⟩),
              fun ⟨j', hj', h⟩ => hj'.elim (fun he => Or.inl (he ▸ h))
                (fun hm => Or.inr ⟨j', hm, h⟩)⟩
        rw [hfold s.toList]
        simp [Finset.mem_toList]
      have hrew : (⋃ j ∈ insert i s, {x : F | (ψ j).Realize (Sum.elim (fun _ => x) u)}) =
          {x : F | (ψ i).Realize (Sum.elim (fun _ => x) u)} ∪
          {x : F | restF.Realize (Sum.elim (fun _ => x) u)} := by
        ext x; simp [hrest]
      rw [hrew] at h
      rcases hbin (ψ i) restF h with hi | hR
      · exact ⟨i, Finset.mem_insert_self i s, hi⟩
      · have hR' : IsBig (⋃ j ∈ s, {x : F | (ψ j).Realize (Sum.elim (fun _ => x) u)}) :=
          hR.mono fun x hx => by
            obtain ⟨j, hj, hxj⟩ := (hrest x).mp hx
            exact Set.mem_biUnion hj hxj
        obtain ⟨j, hj, hbj⟩ := ih hR'
        exact ⟨j, Finset.mem_insert_of_mem hj, hbj⟩
  obtain ⟨i, _, hi⟩ := hfinset Finset.univ (by simpa using hcover)
  exact ⟨i, hi⟩

-- Poizat's multiplicative connectedness.

private theorem stable_mulSubgroup_eq_top_of_finiteIndex
    {F : Type} [Field F] [Infinite F] (hstab : IsStableField F)
    (G : Subgroup Fˣ)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin 2))
    (hφ : letI := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x c t : F), φ.Realize (Sum.elim (fun _ => x) ![c, t]) ↔
        c ≠ 0 ∧ ∃ y ∈ G, c * (y : F) = x - t)
    (hfin : G.index ≠ 0) :
    G = ⊤ := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  let β := F × F
  let R : F → β → Prop := fun x b => φ.Realize (Sum.elim (fun _ => x) ![b.1, b.2])
  have hR : ∀ x b, R x b ↔ b.1 ≠ 0 ∧ ∃ y ∈ G, b.1 * (y : F) = x - b.2 := fun x b => hφ x b.1 b.2
  let cyl : (β → Bool) → Finset β → Set F :=
    fun f S => {x : F | ∀ b ∈ S, R x b ↔ f b = true}
  let Sbig : Set (β → Bool) := {f | ∀ S : Finset β, IsBig (cyl f S)}
  let mkCylFormula : ∀ (f : β → Bool) (S : Finset β),
      {k : ℕ // ∃ (u : Fin k → F) (ψ : Language.ring.Formula (Fin 1 ⊕ Fin k)),
        ∀ x : F, ψ.Realize (Sum.elim (fun _ => x) u) ↔ x ∈ cyl f S} :=
    fun f S => by
      let L := S.toList
      let u : Fin (2 * L.length) → F := fun j =>
        if j.1 % 2 = 0 then (L.get ⟨j.1 / 2, by omega⟩).1 else (L.get ⟨j.1 / 2, by omega⟩).2
      let lit : Fin L.length → Language.ring.Formula (Fin 1 ⊕ Fin (2 * L.length)) := fun i =>
        let atom := substF (Sum.elim Sum.inl
          (fun j : Fin 2 => Sum.inr ⟨2 * i.1 + j.1, by omega⟩)) φ
        if f (L.get i) = true then atom else ∼ atom
      let ψ : Language.ring.Formula (Fin 1 ⊕ Fin (2 * L.length)) :=
        (List.finRange L.length).foldr (fun i acc => lit i ⊓ acc) ⊤
      refine ⟨2 * L.length, u, ψ, fun x => ?_⟩
      have hfold : ∀ (M : List (Fin L.length)),
          (M.foldr (fun i acc => lit i ⊓ acc) ⊤).Realize (Sum.elim (fun _ => x) u) ↔
          ∀ i ∈ M, (lit i).Realize (Sum.elim (fun _ => x) u) := by
        intro M; induction M with
        | nil => simp [Formula.Realize]
        | cons i M ih =>
          simp only [List.foldr_cons, List.mem_cons, Formula.Realize, BoundedFormula.realize_inf]
          exact ⟨fun ⟨h1, h2⟩ j hj => hj.elim (· ▸ h1) (ih.mp h2 j),
            fun h => ⟨h i (Or.inl rfl), ih.mpr fun j hj => h j (Or.inr hj)⟩⟩
      rw [hfold (List.finRange L.length)]
      have hlit : ∀ i : Fin L.length,
          (lit i).Realize (Sum.elim (fun _ => x) u) ↔ (R x (L.get i) ↔ f (L.get i) = true) := by
        intro i
        have hatom : (substF (Sum.elim Sum.inl
            (fun j : Fin 2 => Sum.inr ⟨2 * i.1 + j.1, by omega⟩)) φ).Realize
            (Sum.elim (fun _ => x) u) ↔ R x (L.get i) := by
          rw [realize_substF]
          have harg : ((Sum.elim (fun _ : Fin 1 => x) u) ∘
              Sum.elim (Sum.inl : Fin 1 → Fin 1 ⊕ Fin (2 * L.length))
                (fun j : Fin 2 => Sum.inr ⟨2 * i.1 + j.1, by omega⟩)) =
              Sum.elim (fun _ : Fin 1 => x) ![(L.get i).1, (L.get i).2] := by
            ext z; cases z with
            | inl p => fin_cases p; simp
            | inr p =>
              fin_cases p
              · simp [u]
              · simp [u, show (2 * i.1 + 1) % 2 = 1 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega]
          rw [harg]
        dsimp only [lit]
        cases hf : f (L.get i) with
        | false =>
          change ¬ (substF _ φ).Realize (Sum.elim (fun _ => x) u) ↔ (R x (L.get i) ↔ false = true)
          rw [hatom]; simp
        | true =>
          change (substF _ φ).Realize (Sum.elim (fun _ => x) u) ↔ (R x (L.get i) ↔ true = true)
          rw [hatom]; simp
      constructor
      · intro hall b hb
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hb)
        exact (hlit i).mp (hall i (List.mem_finRange i))
      · intro hc i _
        exact (hlit i).mpr (hc (L.get i) (Finset.mem_toList.mp (List.get_mem L i)))
  have hclopen_cyl : ∀ (S : Finset β) (P : (β → Bool) → Prop),
      (∀ f g : β → Bool, (∀ b ∈ S, f b = g b) → (P f ↔ P g)) →
      IsClosed {f : β → Bool | P f} := by
    intro S P hdep
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro f hf
    refine ⟨{g : β → Bool | ∀ b ∈ S, g b = f b}, ?_, ?_, fun _ _ => rfl⟩
    · intro g hg hPg
      exact hf ((hdep g f hg).mp hPg)
    · have : {g : β → Bool | ∀ b ∈ S, g b = f b} = ⋂ b ∈ S, (fun g : β → Bool => g b) ⁻¹' {f b} := by
        ext g; simp
      rw [this]
      exact S.finite_toSet.isOpen_biInter fun b _ =>
        isOpen_discrete {f b} |>.preimage (continuous_apply b)
  have hSbig_closed : IsClosed Sbig := by
    have : Sbig = ⋂ S : Finset β, {f : β → Bool | IsBig (cyl f S)} := by ext f; simp [Sbig]
    rw [this]
    refine isClosed_iInter fun S => hclopen_cyl S _ fun f g hfg => ?_
    have heq : cyl f S = cyl g S := by
      ext x; exact forall₂_congr fun b hb => by rw [hfg b hb]
    rw [heq]
  have hCS_ne : ∀ S : Finset β, {f : β → Bool | IsBig (cyl f S)}.Nonempty := by
    intro S
    let L := S.toList
    let u : Fin (2 * L.length) → F := fun j =>
      if j.1 % 2 = 0 then (L.get ⟨j.1 / 2, by omega⟩).1 else (L.get ⟨j.1 / 2, by omega⟩).2
    let atomAt : Fin L.length → Language.ring.Formula (Fin 1 ⊕ Fin (2 * L.length)) :=
      fun i => substF (Sum.elim Sum.inl (fun j : Fin 2 => Sum.inr ⟨2 * i.1 + j.1, by omega⟩)) φ
    let ψ : (Fin L.length → Bool) → Language.ring.Formula (Fin 1 ⊕ Fin (2 * L.length)) :=
      fun g => (List.finRange L.length).foldr
        (fun i acc => (if g i = true then atomAt i else ∼ (atomAt i)) ⊓ acc) ⊤
    have hψ_mem : ∀ (g : Fin L.length → Bool) (x : F),
        (ψ g).Realize (Sum.elim (fun _ => x) u) ↔ ∀ i : Fin L.length, R x (L.get i) ↔ g i = true := by
      intro g x
      have hfold : ∀ (M : List (Fin L.length)),
          (M.foldr (fun i acc => (if g i = true then atomAt i else ∼ (atomAt i)) ⊓ acc) ⊤).Realize
            (Sum.elim (fun _ => x) u) ↔
          ∀ i ∈ M, (R x (L.get i) ↔ g i = true) := by
        intro M; induction M with
        | nil => simp [Formula.Realize]
        | cons i M ih =>
          simp only [List.foldr_cons, List.mem_cons, Formula.Realize, BoundedFormula.realize_inf]
          have hatom : (atomAt i).Realize (Sum.elim (fun _ => x) u) ↔ R x (L.get i) := by
            dsimp only [atomAt]
            rw [realize_substF]
            have harg : (Sum.elim (fun _ : Fin 1 => x) u ∘
                Sum.elim (Sum.inl : Fin 1 → Fin 1 ⊕ Fin (2 * L.length))
                  (fun j : Fin 2 => Sum.inr ⟨2 * i.1 + j.1, by omega⟩)) =
                Sum.elim (fun _ : Fin 1 => x) ![(L.get i).1, (L.get i).2] := by
              ext z; cases z with
              | inl p => fin_cases p; simp
              | inr p =>
                fin_cases p
                · simp [u]
                · simp [u, show (2 * i.1 + 1) % 2 = 1 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega]
            rw [harg]
          have hlit : (if g i = true then atomAt i else ∼ (atomAt i)).Realize
              (Sum.elim (fun _ => x) u) ↔ (R x (L.get i) ↔ g i = true) := by
            cases hg : g i with
            | false =>
              rw [show (if false = true then atomAt i else ∼ (atomAt i)) = ∼ (atomAt i) from rfl,
                Formula.Realize, BoundedFormula.realize_not]
              change ¬ (atomAt i).Realize _ ↔ _
              rw [hatom]; simp
            | true =>
              rw [show (if true = true then atomAt i else ∼ (atomAt i)) = atomAt i from rfl]
              rw [hatom]; simp
          change (if g i = true then atomAt i else ∼ (atomAt i)).Realize (Sum.elim (fun _ => x) u) ∧
              (M.foldr (fun i acc => (if g i = true then atomAt i else ∼ (atomAt i)) ⊓ acc) ⊤).Realize
                (Sum.elim (fun _ => x) u) ↔
              ∀ i_1, (i_1 = i ∨ i_1 ∈ M) → (R x (L.get i_1) ↔ g i_1 = true)
          rw [hlit, ih]
          exact ⟨fun ⟨h1, h2⟩ j hj => hj.elim (· ▸ h1) (h2 j),
            fun h => ⟨h i (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩⟩
      rw [hfold (List.finRange L.length)]
      simp [List.mem_finRange]
    have hcov : IsBig (⋃ g : Fin L.length → Bool, {x : F | (ψ g).Realize (Sum.elim (fun _ => x) u)}) :=
      isBig_univ.mono fun x _ =>
        Set.mem_iUnion.mpr ⟨fun i => decide (R x (L.get i)),
          (hψ_mem _ x).mpr fun i => by simp⟩
    obtain ⟨g, hg⟩ := isBig_fin_union_exists hstab u ψ hcov
    let f : β → Bool := fun b =>
      if hb : ∃ i : Fin L.length, L.get i = b then g hb.choose else false
    refine ⟨f, hg.mono fun x hx b hb => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hb)
    have hfi : f (L.get i) = g i := by
      have hex : ∃ j : Fin L.length, L.get j = L.get i := ⟨i, rfl⟩
      have hj : hex.choose = i := (List.nodup_iff_injective_get.mp S.nodup_toList) hex.choose_spec
      change (if hb' : ∃ j : Fin L.length, L.get j = L.get i then g hb'.choose else false) = g i
      rw [dif_pos hex, hj]
    rw [hfi]
    exact (hψ_mem g x).mp hx i
  have hSbig_ne : Sbig.Nonempty := by
    have hdir : Directed (· ⊇ ·) (fun S : Finset β => {f : β → Bool | IsBig (cyl f S)}) :=
      fun S₁ S₂ => ⟨S₁ ∪ S₂,
        fun f hf => IsBig.mono (fun x (hx : ∀ b ∈ S₁ ∪ S₂, R x b ↔ f b = true) b hb =>
          hx b (Finset.mem_union_left S₂ hb)) hf,
        fun f hf => IsBig.mono (fun x (hx : ∀ b ∈ S₁ ∪ S₂, R x b ↔ f b = true) b hb =>
          hx b (Finset.mem_union_right S₁ hb)) hf⟩
    have hcl : ∀ S : Finset β, IsClosed {f : β → Bool | IsBig (cyl f S)} := fun S =>
      hclopen_cyl S _ fun f g hfg => by
        have : cyl f S = cyl g S := by ext x; exact forall₂_congr fun b hb => by rw [hfg b hb]
        rw [this]
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun S => {f : β → Bool | IsBig (cyl f S)}) hdir hCS_ne
      (fun S => (hcl S).isCompact) hcl
    exact ⟨f, fun S => Set.mem_iInter.mp hf S⟩
  let pull : Fˣ → F → β → β := fun a s b =>
    (((a⁻¹ : Fˣ) : F) * b.1, ((a⁻¹ : Fˣ) : F) * (b.2 - s))
  let act : Fˣ → F → (β → Bool) → (β → Bool) := fun a s f b => f (pull a s b)
  have hR_pull : ∀ (a : Fˣ) (s x : F) (b : β),
      R x b ↔ R (((a⁻¹ : Fˣ) : F) * (x - s)) (pull a s b) := by
    intro a s x b
    rw [hR, hR]
    dsimp only [pull]
    have hinv_ne : ((a⁻¹ : Fˣ) : F) ≠ 0 := (a⁻¹).ne_zero
    constructor
    · rintro ⟨hc, y, hyG, hy⟩
      refine ⟨mul_ne_zero hinv_ne hc, y, hyG, ?_⟩
      linear_combination ((a⁻¹ : Fˣ) : F) * hy
    · rintro ⟨hc, y, hyG, hy⟩
      refine ⟨right_ne_zero_of_mul hc, y, hyG, ?_⟩
      apply mul_left_cancel₀ hinv_ne
      linear_combination hy
  have hact_inv : ∀ (a : Fˣ) (s : F) (f : β → Bool),
      act a⁻¹ (-(((a⁻¹ : Fˣ) : F) * s)) (act a s f) = f := by
    intro a s f; ext b
    dsimp only [act, pull]
    have ha1 : ((a⁻¹ : Fˣ) : F) * (a : F) = 1 := Units.inv_mul a
    congr 1; ext
    · simp only [inv_inv]; linear_combination b.1 * ha1
    · simp only [inv_inv]; linear_combination (b.2 + ((a⁻¹ : Fˣ) : F) * s) * ha1
  have hact_inj : ∀ (a : Fˣ) (s : F), Function.Injective (act a s) := fun a s =>
    Function.LeftInverse.injective (hact_inv a s)
  have hact_Sbig : ∀ (a : Fˣ) (s : F) {f : β → Bool}, f ∈ Sbig → act a s f ∈ Sbig := by
    intro a s f hf S
    have hbig := isBig_affine_image a s (hf (S.image (pull a s)))
    refine hbig.mono ?_
    rintro _ ⟨z, hz, rfl⟩ b hb
    have hz' := hz (pull a s b) (Finset.mem_image_of_mem _ hb)
    have hback : ((a⁻¹ : Fˣ) : F) * ((a : F) * z + s - s) = z := by
      have ha : ((a⁻¹ : Fˣ) : F) * (a : F) = 1 := Units.inv_mul a
      linear_combination z * ha
    rw [hR_pull a s ((a : F) * z + s) b, hback]
    exact hz'
  let CB : ℕ → Set (β → Bool) := Nat.rec Sbig
    (fun _ prev => {f ∈ prev | ∀ S : Finset β, ∃ g ∈ prev, g ≠ f ∧ ∀ b ∈ S, g b = f b})
  have hCB_tree : ∀ (r : ℕ) (f : β → Bool), f ∈ CB r →
      ∀ S : Finset β, HasTreeOn R r (cyl f S) Set.univ := by
    intro r
    induction r with
    | zero => intro f hf S; exact (hf S).nonempty
    | succ r ih =>
      intro f ⟨hf_prev, hf_lim⟩ S
      obtain ⟨g, hg_prev, hgf, hagree⟩ := hf_lim S
      obtain ⟨b₀, hb₀⟩ : ∃ b₀ : β, g b₀ ≠ f b₀ := by
        by_contra hall; push Not at hall; exact hgf (funext hall)
      have hT1 := ih f hf_prev (insert b₀ S)
      have hT2 := ih g hg_prev (insert b₀ S)
      have hcyl_f : cyl f (insert b₀ S) = {x ∈ cyl f S | R x b₀ ↔ f b₀ = true} := by
        ext x; simp [cyl, and_comm]
      have hcyl_g : cyl g (insert b₀ S) = {x ∈ cyl f S | R x b₀ ↔ g b₀ = true} := by
        ext x; simp only [cyl, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
        exact ⟨fun ⟨h1, h2⟩ => ⟨fun b hb => by rw [← hagree b hb]; exact h2 b hb, h1⟩,
          fun ⟨h2, h1⟩ => ⟨h1, fun b hb => by rw [hagree b hb]; exact h2 b hb⟩⟩
      rw [hcyl_f] at hT1; rw [hcyl_g] at hT2
      refine ⟨b₀, trivial, ?_, ?_⟩
      · cases hfb : f b₀
        · have hgb : g b₀ = true := by cases hgb' : g b₀ <;> simp_all
          simpa [hgb] using hT2
        · simpa [hfb] using hT1
      · cases hfb : f b₀
        · simpa [hfb] using hT1
        · have hgb : g b₀ = false := by cases hgb' : g b₀ <;> simp_all
          simpa [hgb] using hT2
  obtain ⟨K, hK⟩ := stable_no_tree hstab φ
  have hCB_K : CB K = ∅ := by
    ext f; simp only [Set.mem_empty_iff_false, iff_false]
    intro hf
    exact hK ((hCB_tree K f hf ∅).mono (fun _ _ => trivial) Set.Subset.rfl)
  have hCB_closed : ∀ r : ℕ, IsClosed (CB r) := by
    intro r; induction r with
    | zero => exact hSbig_closed
    | succ r ih =>
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro f hf
      rcases Classical.em (f ∈ CB r) with hfp | hfp
      · rcases Classical.em (∃ S : Finset β, ∀ g ∈ CB r, (∀ b ∈ S, g b = f b) → g = f) with
          ⟨S, hS⟩ | hnot
        · refine ⟨{g : β → Bool | ∀ b ∈ S, g b = f b}, ?_, ?_, fun _ _ => rfl⟩
          · intro g hg ⟨hgp, hglim⟩
            have heq : g = f := hS g hgp hg
            subst heq
            obtain ⟨g', hg', hne, hagree'⟩ := hglim S
            exact hne (hS g' hg' hagree')
          · have : {g : β → Bool | ∀ b ∈ S, g b = f b} =
                ⋂ b ∈ S, (fun g : β → Bool => g b) ⁻¹' {f b} := by ext g; simp
            rw [this]
            exact S.finite_toSet.isOpen_biInter fun b _ =>
              (isOpen_discrete {f b}).preimage (continuous_apply b)
        · exfalso
          apply hf
          refine ⟨hfp, fun S => ?_⟩
          rcases Classical.em (∃ g ∈ CB r, g ≠ f ∧ ∀ b ∈ S, g b = f b) with hyes | hno
          · exact hyes
          · exfalso
            apply hnot
            refine ⟨S, fun g hg hagree => ?_⟩
            rcases Classical.em (g = f) with rfl | hne
            · rfl
            · exact absurd ⟨g, hg, hne, hagree⟩ hno
      · exact ⟨(CB r)ᶜ, fun g hg ⟨hgp, _⟩ => hg hgp, ih.isOpen_compl, hfp⟩
  have hCB_act : ∀ (r : ℕ) (a : Fˣ) (s : F) {f : β → Bool}, f ∈ CB r → act a s f ∈ CB r := by
    intro r; induction r with
    | zero => intro a s f hf; exact hact_Sbig a s hf
    | succ r ih =>
      intro a s f ⟨hfp, hflim⟩
      refine ⟨ih a s hfp, fun S => ?_⟩
      obtain ⟨g, hg, hne, hagree⟩ := hflim (S.image (pull a s))
      refine ⟨act a s g, ih a s hg, fun heq => hne (hact_inj a s heq),
        fun b hb => hagree (pull a s b) (Finset.mem_image_of_mem _ hb)⟩
  have hex_max : ∃ r₀ : ℕ, (CB r₀).Nonempty ∧ CB (r₀ + 1) = ∅ := by
    let E : Set ℕ := {r : ℕ | CB r = ∅}
    have hE_ne : E.Nonempty := ⟨K, hCB_K⟩
    let m := sInf E
    have hm_mem : CB m = ∅ := Nat.sInf_mem hE_ne
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      rw [this] at hm_mem
      exact hSbig_ne.ne_empty hm_mem
    refine ⟨m - 1, ?_, ?_⟩
    · by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hle : m ≤ m - 1 := Nat.sInf_le hemp
      omega
    · rwa [show m - 1 + 1 = m by omega]
  obtain ⟨r₀, hCB_r0_ne, hCB_r0_max⟩ := hex_max
  have hCB_r0_fin : (CB r₀).Finite := by
    have hiso : ∀ f ∈ CB r₀, ∃ S : Finset β, ∀ g ∈ CB r₀, (∀ b ∈ S, g b = f b) → g = f := by
      intro f hf
      rcases Classical.em (∃ S : Finset β, ∀ g ∈ CB r₀, (∀ b ∈ S, g b = f b) → g = f) with
        hyes | hnot
      · exact hyes
      · exfalso
        have hmem : f ∈ CB (r₀ + 1) := by
          refine ⟨hf, fun S => ?_⟩
          rcases Classical.em (∃ g ∈ CB r₀, g ≠ f ∧ ∀ b ∈ S, g b = f b) with h1 | hno
          · exact h1
          · exfalso; apply hnot
            refine ⟨S, fun g hg hagree => ?_⟩
            rcases Classical.em (g = f) with rfl | hne
            · rfl
            · exact absurd ⟨g, hg, hne, hagree⟩ hno
        rw [hCB_r0_max] at hmem
        exact hmem
    choose S_of hS_of using fun f : CB r₀ => hiso f.1 f.2
    let U : CB r₀ → Set (β → Bool) := fun f => {g | ∀ b ∈ S_of f, g b = f.1 b}
    have hU_open : ∀ f : CB r₀, IsOpen (U f) := fun f => by
      have : U f = ⋂ b ∈ S_of f, (fun g : β → Bool => g b) ⁻¹' {f.1 b} := by ext g; simp [U]
      rw [this]
      exact (S_of f).finite_toSet.isOpen_biInter fun b _ =>
        (isOpen_discrete {f.1 b}).preimage (continuous_apply b)
    have hU_cov : CB r₀ ⊆ ⋃ f : CB r₀, U f := fun f hf =>
      Set.mem_iUnion.mpr ⟨⟨f, hf⟩, fun _ _ => rfl⟩
    obtain ⟨T, hT⟩ := (hCB_closed r₀).isCompact.elim_finite_subcover U hU_open hU_cov
    refine (T.image Subtype.val).finite_toSet.subset fun g hg => ?_
    obtain ⟨f, hfT, hgf⟩ := Set.mem_iUnion₂.mp (hT hg)
    have heq : g = f.1 := hS_of f g hg hgf
    exact Finset.mem_image.mpr ⟨f, hfT, heq.symm⟩
  have hstab_eq_top : ∀ p ∈ CB r₀, ∀ s : F, act 1 s p = p := by
    intro p hp
    let E : Set ℕ := {r : ℕ | ∃ S : Finset β, ¬ HasTreeOn R (r + 1) (cyl p S) Set.univ}
    have hE_ne : E.Nonempty := ⟨K, ∅, fun h =>
      hK ((h.mono_height (Nat.le_succ K)).mono (fun _ _ => trivial) Set.Subset.rfl)⟩
    let r₁ := sInf E
    obtain ⟨S₀, hS₀_not⟩ := Nat.sInf_mem hE_ne
    have hmin : ∀ S : Finset β, HasTreeOn R r₁ (cyl p S) Set.univ := by
      intro S
      cases hr : r₁ with
      | zero =>
        have hCB_sub : ∀ r : ℕ, CB r ⊆ Sbig := by
          intro r; induction r with
          | zero => exact Set.Subset.rfl
          | succ r ih => exact fun f hf => ih hf.1
        exact (hCB_sub r₀ hp S).nonempty
      | succ r' =>
        by_contra hnot
        have : r₁ ≤ r' := Nat.sInf_le ⟨S, by simpa [hr] using hnot⟩
        omega
    have hdef_p : ∀ b : β, p b = true ↔
        HasTreeOn R r₁ (cyl p S₀ ∩ {x : F | R x b}) Set.univ := by
      intro b
      constructor
      · intro hpb
        have hrew : cyl p S₀ ∩ {x : F | R x b} = cyl p (insert b S₀) := by
          ext x; simp [cyl, hpb, and_comm]
        rw [hrew]; exact hmin (insert b S₀)
      · intro hpos
        by_contra hne
        have hpf : p b = false := by cases hb' : p b <;> simp_all
        have hrew : cyl p S₀ ∩ {x : F | ¬ R x b} = cyl p (insert b S₀) := by
          ext x; simp [cyl, hpf, and_comm]
        have hneg : HasTreeOn R r₁ (cyl p S₀ ∩ {x : F | ¬ R x b}) Set.univ := by
          rw [hrew]; exact hmin (insert b S₀)
        exact hS₀_not ⟨b, trivial, hpos, hneg⟩
    obtain ⟨k, u, ψ₀, hψ₀⟩ := mkCylFormula p S₀
    let ψLift : Language.ring.Formula (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) ψ₀
    let φLift : Language.ring.Formula (Fin 1 ⊕ (Fin 2 ⊕ Fin k)) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) φ
    let δ : Language.ring.Formula (Fin 2 ⊕ Fin k) :=
      substF (fun j : Fin (2 + k) => finSumFinEquiv.symm j)
        (treeFormula φ r₁
          (substF (Sum.elim Sum.inl (fun j : Fin 2 ⊕ Fin k => Sum.inr (finSumFinEquiv j))) (ψLift ⊓ φLift)))
    have hδ : ∀ c t : F, δ.Realize (Sum.elim ![c, t] u) ↔ p (c, t) = true := by
      intro c t
      rw [hdef_p (c, t)]
      dsimp only [δ]
      rw [realize_substF, realize_treeFormula (F := F) φ r₁]
      have hset : {x : F | (substF (Sum.elim Sum.inl
          (fun j : Fin 2 ⊕ Fin k => Sum.inr (finSumFinEquiv j)))
          (ψLift ⊓ φLift)).Realize (Sum.elim (fun _ => x)
            ((Sum.elim ![c, t] u ∘ fun j : Fin (2 + k) => finSumFinEquiv.symm j)))} =
          cyl p S₀ ∩ {x : F | R x (c, t)} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        rw [realize_substF (F := F), Formula.Realize, BoundedFormula.realize_inf]
        change ψLift.Realize _ ∧ φLift.Realize _ ↔ _
        dsimp only [ψLift, φLift]
        rw [realize_substF (F := F), realize_substF (F := F)]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(hψ₀ x).mp ?_, ?_⟩
          · convert h1 using 1
            ext z; cases z with
            | inl q => fin_cases q; simp
            | inr q => simp
          · convert h2 using 1
            ext z; cases z with
            | inl q => fin_cases q; simp
            | inr q => fin_cases q <;> simp
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · convert (hψ₀ x).mpr h1 using 1
            ext z; cases z with
            | inl q => fin_cases q; simp
            | inr q => simp
          · convert h2 using 1
            ext z; cases z with
            | inl q => fin_cases q; simp
            | inr q => fin_cases q <;> simp
      rw [hset]
    let Stab : AddSubgroup F :=
      { carrier := {s : F | act 1 s p = p}
        add_mem' := by
          intro s₁ s₂ hs₁ hs₂
          change act 1 (s₁ + s₂) p = p
          have : act 1 (s₁ + s₂) p = act 1 s₁ (act 1 s₂ p) := by
            ext ⟨c, t⟩; dsimp only [act, pull]; congr 1; ext
            · simp
            · simp; ring
          rw [this, hs₂, hs₁]
        zero_mem' := by ext ⟨c, t⟩; simp [act, pull]
        neg_mem' := by
          intro s hs
          change act 1 (-s) p = p
          have h1 : act 1 (-s) (act 1 s p) = p := by
            ext ⟨c, t⟩; dsimp only [act, pull]; congr 1; ext
            · simp
            · simp
          rw [show act 1 s p = p from hs] at h1
          exact h1 }
    have hStab_fin : Stab.index ≠ 0 := by
      let orb : (F ⧸ Stab) → CB r₀ :=
        Quotient.lift (fun s : F => ⟨act 1 s p, hCB_act r₀ 1 s hp⟩) fun s₁ s₂ hrel => by
          apply Subtype.ext
          have hrel' : -s₁ + s₂ ∈ Stab := QuotientAddGroup.leftRel_apply.mp hrel
          have h1 : act 1 s₂ p = act 1 s₁ (act 1 (-s₁ + s₂) p) := by
            ext ⟨c, t⟩; dsimp only [act, pull]; congr 1; ext
            · simp
            · simp; ring
          exact (h1.trans (by rw [hrel'])).symm
      have hinj : Function.Injective orb := by
        intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with
        | H s₁ =>
          induction q₂ using QuotientAddGroup.induction_on with
          | H s₂ =>
            have heq : act 1 s₁ p = act 1 s₂ p := congrArg Subtype.val hq
            rw [QuotientAddGroup.eq]
            change act 1 (-s₁ + s₂) p = p
            have h1 : act 1 (-s₁ + s₂) p = act 1 (-s₁) (act 1 s₂ p) := by
              ext ⟨c, t⟩; dsimp only [act, pull]; congr 1; ext
              · simp
              · simp; ring
            rw [h1, ← heq]
            ext ⟨c, t⟩; dsimp only [act, pull]; congr 1; ext
            · simp
            · simp
      have hfin_cb : Finite ↥(CB r₀) := hCB_r0_fin.to_subtype
      have hfin_q : Finite (F ⧸ Stab) :=
        @Finite.of_injective (F ⧸ Stab) ↥(CB r₀) hfin_cb orb hinj
      exact Nat.card_ne_zero.mpr ⟨⟨0⟩, hfin_q⟩
    let δ1 : Language.ring.Formula (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))) :=
      substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) δ
    let δ2 : Language.ring.Formula (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))) :=
      let cT : Language.ring.Term (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))) :=
        Term.var (Sum.inl 0)
      let tT : Language.ring.Term (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))) :=
        Term.var (Sum.inl 1)
      let yT : Language.ring.Term (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))) :=
        Term.var (Sum.inr (Sum.inl 0))
      BoundedFormula.subst δ (Sum.elim
        (fun i : Fin 2 => if i.1 = 0 then cT else tT + -yT)
        (fun j : Fin k => Term.var (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))))
    let xT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k))) :=
      Term.var (Sum.inr (Sum.inl 0))
    let cT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k))) :=
      Term.var (Sum.inr (Sum.inr (Sum.inl 0)))
    let yT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k))) :=
      Term.var (Sum.inl 0)
    let φStab : Language.ring.Formula (Fin 1 ⊕ (Fin 1 ⊕ Fin k)) :=
      ex1 (substF (Sum.elim Sum.inr Sum.inl)
        (eqF (cT * yT) xT ⊓ all2 (δ2 ⇔ δ1)))
    have hφStab : ∀ (x c : F),
        φStab.Realize (Sum.elim (fun _ => x) (Sum.elim (fun _ => c) u)) ↔
        ∃ y ∈ Stab, c * y = x := by
      intro x c
      dsimp only [φStab]
      rw [realize_ex1]
      constructor
      · rintro ⟨y, hy⟩
        rw [realize_substF, Formula.Realize, BoundedFormula.realize_inf] at hy
        have h1eq : c * y = x := by
          have h1 : (eqF (cT * yT) xT).Realize _ := hy.1
          rw [realize_eqF] at h1; simpa [cT, yT, xT] using h1
        have h2all : (all2 (δ2 ⇔ δ1)).Realize
            (Sum.elim (fun _ : Fin 1 => y) (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u))) := by
          have hrew_v : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u)) (fun _ : Fin 1 => y) ∘
              Sum.elim (Sum.inr : Fin 1 → (Fin 1 ⊕ (Fin 1 ⊕ Fin k)) ⊕ Fin 1) Sum.inl) =
              Sum.elim (fun _ : Fin 1 => y) (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u)) := by
            ext z; cases z <;> simp
          exact (congrArg (Formula.Realize (all2 (δ2 ⇔ δ1))) hrew_v).mp hy.2
        rw [realize_all2] at h2all
        refine ⟨y, ?_, h1eq⟩
        ext ⟨c', t'⟩
        have hiff := h2all c' t'
        simp only [Formula.Realize, BoundedFormula.realize_iff, δ1, δ2,
          BoundedFormula.realize_subst] at hiff
        change _ ↔ (substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) δ).Realize _ at hiff
        rw [realize_substF (F := F)] at hiff
        have hL : BoundedFormula.Realize δ
            (Sum.elim ![c', t' - y] u) default ↔ p (c', t' - y) = true := hδ c' (t' - y)
        have hR : BoundedFormula.Realize δ
            (Sum.elim ![c', t'] u) default ↔ p (c', t') = true := hδ c' t'
        have h1 : (fun z : Fin 2 ⊕ Fin k =>
            (Sum.elim (fun i : Fin 2 => if i.1 = 0 then (Term.var (Sum.inl (0 : Fin 2)) :
                Language.ring.Term (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))))
              else Term.var (Sum.inl (1 : Fin 2)) + -Term.var (Sum.inr (Sum.inl (0 : Fin 1))))
              (fun j : Fin k => Term.var (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) z).realize
              (Sum.elim ![c', t']
                (Sum.elim (fun _ : Fin 1 => y)
                  (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u))))) =
            Sum.elim ![c', t' - y] u := by
          ext z; cases z with
          | inl i => fin_cases i <;> simp [sub_eq_add_neg]
          | inr j => simp
        have h2 : (Sum.elim ![c', t']
            (Sum.elim (fun _ : Fin 1 => y) (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u))) ∘
            Sum.elim (Sum.inl : Fin 2 → Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k))))
              (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) =
            Sum.elim ![c', t'] u := by
          ext z; cases z with
          | inl i => fin_cases i <;> simp
          | inr j => simp
        rw [h1, h2] at hiff
        have hbool : (p (c', t' - y) = true) ↔ (p (c', t') = true) := hL.symm.trans (hiff.trans hR)
        simpa [act, pull] using Bool.eq_iff_iff.mpr hbool
      · rintro ⟨y, hyS, hyx⟩
        refine ⟨y, ?_⟩
        rw [realize_substF, Formula.Realize, BoundedFormula.realize_inf]
        refine ⟨?_, ?_⟩
        · change (eqF (cT * yT) xT).Realize _; rw [realize_eqF]; simpa [cT, yT, xT] using hyx
        · change (all2 (δ2 ⇔ δ1)).Realize _
          have hrew_v : (Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u)) (fun _ : Fin 1 => y) ∘
              Sum.elim (Sum.inr : Fin 1 → (Fin 1 ⊕ (Fin 1 ⊕ Fin k)) ⊕ Fin 1) Sum.inl) =
              Sum.elim (fun _ : Fin 1 => y) (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u)) := by
            ext z; cases z <;> simp
          rw [hrew_v, realize_all2]
          intro c' t'
          simp only [Formula.Realize, BoundedFormula.realize_iff, δ1, δ2,
            BoundedFormula.realize_subst]
          change _ ↔ (substF (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) δ).Realize _
          rw [realize_substF (F := F)]
          have h1 : (fun z : Fin 2 ⊕ Fin k =>
              (Sum.elim (fun i : Fin 2 => if i.1 = 0 then (Term.var (Sum.inl (0 : Fin 2)) :
                  Language.ring.Term (Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k)))))
                else Term.var (Sum.inl (1 : Fin 2)) + -Term.var (Sum.inr (Sum.inl (0 : Fin 1))))
                (fun j : Fin k => Term.var (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) z).realize
                (Sum.elim ![c', t']
                  (Sum.elim (fun _ : Fin 1 => y)
                    (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u))))) =
              Sum.elim ![c', t' - y] u := by
            ext z; cases z with
            | inl i => fin_cases i <;> simp [sub_eq_add_neg]
            | inr j => simp
          have h2 : (Sum.elim ![c', t']
              (Sum.elim (fun _ : Fin 1 => y) (Sum.elim (fun _ : Fin 1 => x) (Sum.elim (fun _ : Fin 1 => c) u))) ∘
              Sum.elim (Sum.inl : Fin 2 → Fin 2 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin k))))
                (Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr)) =
              Sum.elim ![c', t'] u := by
            ext z; cases z with
            | inl i => fin_cases i <;> simp
            | inr j => simp
          rw [h1, h2]
          have heq_p : p (c', t' - y) = p (c', t') := by
            have := congrFun hyS (c', t'); simpa [act, pull] using this
          exact (hδ c' (t' - y)).trans (by rw [heq_p]; exact (hδ c' t').symm)
    have htop := stable_addSubgroup_eq_top_of_finiteIndex_params hstab u Stab φStab hφStab hStab_fin
    intro s
    have : s ∈ Stab := by rw [htop]; trivial
    exact this
  by_contra hne_top
  obtain ⟨g, hg⟩ : ∃ g : Fˣ, g ∉ G := by
    by_contra hall; push Not at hall
    exact hne_top (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨p, hp⟩ := hCB_r0_ne
  have : Finite (Fˣ ⧸ G) := Nat.finite_of_card_ne_zero hfin
  let := Fintype.ofFinite (Fˣ ⧸ G)
  have hrep : ∀ q : Fˣ ⧸ G, ∃ u : Fˣ, QuotientGroup.mk u = q :=
    fun q => Quotient.inductionOn q fun u => ⟨u, rfl⟩
  choose rep hrep_eq using hrep
  have hex_coset : ∃ q : Fˣ ⧸ G, p ((rep q : F), 0) = true := by
    by_contra hall; push Not at hall
    let S : Finset β := Finset.univ.image (fun q : Fˣ ⧸ G => ((rep q : F), (0 : F)))
    have hCB_sub : ∀ r : ℕ, CB r ⊆ Sbig := by
      intro r; induction r with
      | zero => exact Set.Subset.rfl
      | succ r ih => exact fun f hf => ih hf.1
    have hbig : IsBig (cyl p S) := hCB_sub r₀ hp S
    have hsub0 : cyl p S ⊆ ({0} : Set F) := by
      intro x hx
      by_contra hx0
      let xu : Fˣ := Units.mk0 x hx0
      let q : Fˣ ⧸ G := QuotientGroup.mk xu
      have hmem : ((rep q : F), (0 : F)) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ q)
      have hiff := hx _ hmem
      have hpf : p ((rep q : F), 0) = false := by
        cases h : p ((rep q : F), 0) <;> simp_all
      rw [hpf] at hiff
      have hRx : R x ((rep q : F), 0) := by
        rw [hR]
        refine ⟨(rep q).ne_zero, (rep q)⁻¹ * xu, ?_, ?_⟩
        · exact QuotientGroup.eq.mp (hrep_eq q)
        · change (rep q : F) * (((rep q)⁻¹ : Fˣ) * (xu : F)) = x - 0
          rw [← mul_assoc, Units.mul_inv, one_mul, sub_zero]; rfl
      exact absurd (hiff.mp hRx) (by decide)
    exact not_isBig_singleton (0 : F) (hbig.mono hsub0)
  obtain ⟨q_hit, hhit⟩ := hex_coset
  let p₀ : β → Bool := act (rep q_hit)⁻¹ 0 p
  have hp₀_mem : p₀ ∈ CB r₀ := hCB_act r₀ (rep q_hit)⁻¹ 0 hp
  have hp₀_10 : p₀ (1, 0) = true := by dsimp only [p₀, act, pull]; simpa using hhit
  let q₀ : β → Bool := act g 0 p₀
  have hq₀_mem : q₀ ∈ CB r₀ := hCB_act r₀ g 0 hp₀_mem
  have hq₀_g0 : q₀ ((g : F), 0) = true := by
    dsimp only [q₀, act, pull]; simpa [inv_mul_cancel₀ g.ne_zero] using hp₀_10
  have hp₀_all : ∀ y : F, p₀ (1, y) = true := fun y => by
    have := congrFun (hstab_eq_top p₀ hp₀_mem (-y)) (1, 0)
    simpa [act, pull, hp₀_10] using this
  have hq₀_all : ∀ x : F, q₀ ((g : F), -x) = true := fun x => by
    have := congrFun (hstab_eq_top q₀ hq₀_mem x) ((g : F), 0)
    simpa [act, pull, hq₀_g0] using this
  have hCB_sub : ∀ r : ℕ, CB r ⊆ Sbig := by
    intro r; induction r with
    | zero => exact Set.Subset.rfl
    | succ r ih => exact fun f hf => ih hf.1
  have hfp : ∀ S : Finset F, ∃ x : F, ∀ y ∈ S, R x (1, y) := fun S => by
    obtain ⟨x, hx⟩ := (hCB_sub r₀ hp₀_mem (S.image fun y => ((1 : F), y))).nonempty
    exact ⟨x, fun y hy => (hx (1, y) (Finset.mem_image_of_mem _ hy)).mpr (hp₀_all y)⟩
  have hfq : ∀ S : Finset F, ∃ y : F, ∀ x ∈ S, ¬ R x (1, y) := fun S => by
    obtain ⟨z, hz⟩ := (hCB_sub r₀ hq₀_mem (S.image fun x => ((g : F), -x))).nonempty
    refine ⟨-z, fun x hx hRx => ?_⟩
    have hRz : R z ((g : F), -x) := (hz ((g : F), -x) (Finset.mem_image_of_mem _ hx)).mpr (hq₀_all x)
    obtain ⟨_, v, hvG, hv⟩ := (hR x (1, -z)).mp hRx
    obtain ⟨_, w, hwG, hw⟩ := (hR z ((g : F), -x)).mp hRz
    have heq : (g : F) * (w : F) = (v : F) := by linear_combination hw - hv
    have hg_eq : g = v * w⁻¹ := Units.ext (by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      rw [← heq, mul_assoc, mul_inv_cancel₀ w.ne_zero, mul_one])
    exact hg (hg_eq ▸ G.mul_mem hvG (G.inv_mem hwG))
  let φOne : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
    BoundedFormula.subst φ (Sum.elim
      (fun _ => Term.var (Sum.inl 0))
      (fun i : Fin 2 => if i.1 = 0 then 1 else Term.var (Sum.inr 0)))
  obtain ⟨N, hN⟩ := hstab 1 1 φOne
  obtain ⟨a, b, hab⟩ := ladder_of_fip (fun x y => R x (1, y)) hfp hfq N
  apply hN
  refine ⟨fun i _ => a i.rev, fun j _ => b j.rev, fun i j => ?_⟩
  have hreal : φOne.Realize (Sum.elim (fun _ => a i.rev) (fun _ => b j.rev)) ↔
      R (a i.rev) (1, b j.rev) := by
    simp only [φOne, Formula.Realize, BoundedFormula.realize_subst]
    have heq : (fun z : Fin 1 ⊕ Fin 2 =>
        (Sum.elim (fun _ : Fin 1 => Term.var (Sum.inl 0))
          (fun k : Fin 2 => if k.1 = 0 then (1 : Language.ring.Term (Fin 1 ⊕ Fin 1))
            else Term.var (Sum.inr 0)) z).realize
          (Sum.elim (fun _ => a i.rev) (fun _ => b j.rev))) =
        Sum.elim (fun _ => a i.rev) ![1, b j.rev] := by
      ext z; cases z with
      | inl p => fin_cases p; simp
      | inr p => fin_cases p <;> simp
    rw [heq]; rfl
  refine hreal.trans ((hab i.rev j.rev).trans ?_)
  change j.rev.1 < i.rev.1 ↔ i.1 < j.1
  rw [Fin.val_rev, Fin.val_rev]
  have hi := i.2; have hj := j.2; omega

-- Galois/Kummer witness (reused from parent reduction).

private theorem cyclic_gal_generator
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (p : ℕ) (hp : Nat.Prime p) (hdeg : finrank F L = p) :
    ∃ σ : L ≃ₐ[F] L, orderOf σ = p ∧ Subgroup.zpowers σ = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (L ≃ₐ[F] L) = p := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p (by rw [hcard])
  have htop : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hσ, hcard]
  exact ⟨σ, hσ, htop⟩

private theorem mem_base_of_fixed_by_gen
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hgen : Subgroup.zpowers σ = ⊤) {u : L} (hu : σ u = u) :
    ∃ a : F, algebraMap F L a = u := by
  have hall : ∀ τ : L ≃ₐ[F] L, τ u = u := by
    intro τ
    have hmem : τ ∈ Subgroup.zpowers σ := by rw [hgen]; trivial
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hpos : ∀ n : ℕ, (σ ^ n) u = u := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hu]
    have hinv : σ⁻¹ u = u :=
      σ.injective (by change σ (σ.symm u) = σ u; rw [σ.apply_symm_apply, hu])
    have hneg : ∀ n : ℕ, (σ⁻¹ ^ n) u = u := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
    cases k with
    | ofNat n => exact hpos n
    | negSucc n => simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
  have hmem_bot : u ∈ (⊥ : IntermediateField F L) := by
    rw [← IsGalois.fixedField_top (F := F) (E := L)]
    exact fun ⟨τ, _⟩ => hall τ
  exact IntermediateField.mem_bot.mp hmem_bot

private theorem sum_fin_succ_mod {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p) (f : Fin p → M) :
    ∑ j : Fin p, f ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩ = ∑ k : Fin p, f k := by
  refine Finset.sum_bij (fun j _ => ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ hij
    have hv := congrArg Fin.val hij
    dsimp only at hv
    apply Fin.ext
    have hi := i.2; have hj := j.2
    by_cases h1 : i.1 + 1 = p <;> by_cases h2 : j.1 + 1 = p
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · intro k _
    have hk := k.2
    by_cases hk0 : k.1 = 0
    · refine ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [show p - 1 + 1 = p by omega, Nat.mod_self, hk0]
    · refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk]

private theorem kummer_witness
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (p : ℕ) (hp : Nat.Prime p) (hdeg : finrank F L = p)
    {ζ : F} (hζ_ne : ζ ≠ 1) (hζ_pow : ζ ^ p = 1) :
    ∃ a : F, a ≠ 0 ∧ ∀ x : F, x ^ p ≠ a := by
  classical
  obtain ⟨σ, hσ_ord, hσ_gen⟩ := cyclic_gal_generator F L p hp hdeg
  have hσ_pow : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
  have hpow_mod : ∀ n : ℕ, σ ^ n = σ ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hσ_pow, one_pow, one_mul]
  let ζ' : L := algebraMap F L ζ
  have hζ'_ne : ζ' ≠ 1 := fun h => hζ_ne ((algebraMap F L).injective (by simpa [ζ'] using h))
  have hζ'_pow : ζ' ^ p = 1 := by dsimp [ζ']; rw [← map_pow, hζ_pow, map_one]
  have hζ'_ne0 : ζ' ≠ 0 := fun h0 => by
    rw [h0, zero_pow hp.ne_zero] at hζ'_pow; exact zero_ne_one hζ'_pow
  have hζ'_fix : σ ζ' = ζ' := AlgEquiv.commutes σ ζ
  have hdist : Function.Injective (fun j : Fin p => (σ ^ j.1).toAlgHom) := by
    intro i j hij
    have heq : σ ^ i.1 = σ ^ j.1 := AlgEquiv.coe_toAlgHom_injective hij
    apply Fin.ext
    have hmod := pow_eq_pow_iff_modEq.mp heq
    rw [hσ_ord] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2
  have hex : ∃ c : L, ∑ j : Fin p, (ζ'⁻¹) ^ j.1 * (σ ^ j.1) c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hli := (linearIndependent_algHom_toLinearMap F L L).comp
      (fun j : Fin p => (σ ^ j.1).toAlgHom) hdist
    have hsum0 : ∑ j : Fin p, ((ζ'⁻¹) ^ j.1) • ((σ ^ j.1).toAlgHom.toLinearMap) = 0 := by
      ext c; simpa using hall c
    have h0 := Fintype.linearIndependent_iff.mp hli (fun j => (ζ'⁻¹) ^ j.1) hsum0 ⟨0, hp.pos⟩
    simp at h0
  obtain ⟨c, hc⟩ := hex
  let α : L := ∑ j : Fin p, (ζ'⁻¹) ^ j.1 * (σ ^ j.1) c
  have hσ_α : σ α = ζ' * α := by
    have hrew : σ α = ∑ j : Fin p, ζ' * ((ζ'⁻¹) ^ ((j.1 + 1) % p) * (σ ^ ((j.1 + 1) % p)) c) := by
      dsimp [α]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, map_inv₀, hζ'_fix, ← AlgEquiv.mul_apply, ← pow_succ', hpow_mod, ← mul_assoc]
      congr 1
      by_cases hj : j.1 + 1 = p
      · rw [hj, Nat.mod_self, pow_zero, mul_one]
        have : (ζ'⁻¹) ^ j.1 * ζ'⁻¹ = 1 := by rw [← pow_succ, hj, inv_pow, hζ'_pow, inv_one]
        have h := congrArg (· * ζ') this
        simpa [mul_assoc, inv_mul_cancel₀ hζ'_ne0] using h
      · rw [Nat.mod_eq_of_lt (by have := j.2; omega), pow_succ']
        field_simp
    rw [hrew, sum_fin_succ_mod hp.pos (fun k : Fin p => ζ' * ((ζ'⁻¹) ^ k.1 * (σ ^ k.1) c)), ← Finset.mul_sum]
  have hfix_a : σ (α ^ p) = α ^ p := by rw [map_pow, hσ_α, mul_pow, hζ'_pow, one_mul]
  obtain ⟨a, ha_eq⟩ := mem_base_of_fixed_by_gen F L hσ_gen hfix_a
  have ha_ne : a ≠ 0 := fun h0 => hc (by
    have : α ^ p = 0 := by rw [← ha_eq, h0, map_zero]
    exact eq_zero_of_pow_eq_zero this)
  refine ⟨a, ha_ne, fun x hx => ?_⟩
  have hx_ne : algebraMap F L x ≠ 0 := fun h0 => ha_ne (by
    have : x = 0 := (algebraMap F L).injective (by simpa using h0)
    rw [this, zero_pow hp.ne_zero] at hx; exact hx.symm)
  let r : L := α / algebraMap F L x
  have hr_pow : r ^ p = 1 := by
    dsimp [r]; rw [div_pow, ← map_pow, hx, ha_eq, div_self (pow_ne_zero p hc)]
  have hord_ζ' : orderOf ζ' = p := by
    have hdvd : orderOf ζ' ∣ p := orderOf_dvd_of_pow_eq_one hζ'_pow
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hζ'_ne (orderOf_eq_one_iff.mp h1))
  have hr_mem : ∃ j : Fin p, r = ζ' ^ j.1 := by
    by_contra hnot; push Not at hnot
    let f : Polynomial L := Polynomial.X ^ p - 1
    have hf_ne : f ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial L => q.coeff p) h0
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_zero,
        Polynomial.coeff_one, if_neg hp.ne_zero, sub_zero] at this
      exact one_ne_zero this
    let S : Finset L := insert r (Finset.univ.image fun j : Fin p => ζ' ^ j.1)
    have hS_roots : ∀ u ∈ S, f.IsRoot u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · simpa [f, Polynomial.IsRoot] using sub_eq_zero.mpr hr_pow
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← pow_mul, mul_comm, pow_mul, hζ'_pow, one_pow, sub_self]
    have hS_card : S.card = p + 1 := by
      have hnot_mem : r ∉ Finset.univ.image (fun j : Fin p => ζ' ^ j.1) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨j, hj⟩; exact hnot j hj.symm
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        let u : Lˣ := Units.mk0 ζ' hζ'_ne0
        have hu_eq : u ^ i.1 = u ^ j.1 := Units.ext (by simpa [u] using hij)
        have hmod := pow_eq_pow_iff_modEq.mp hu_eq
        have hord_u : orderOf u = p := by rw [← hord_ζ']; exact orderOf_units.symm
        rw [hord_u] at hmod
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2)
    have hdeg_f : f.natDegree ≤ p := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hle := Polynomial.card_le_degree_of_subset_roots (p := f) (Z := S) fun u hu =>
      (Polynomial.mem_roots hf_ne).mpr (hS_roots u hu)
    omega
  obtain ⟨j, hj⟩ := hr_mem
  have hα_fix : σ α = α := by
    have : α = algebraMap F L x * ζ' ^ j.1 := by
      dsimp [r] at hj; rw [mul_comm]; exact (div_eq_iff hx_ne).mp hj
    rw [this, map_mul, AlgEquiv.commutes, map_pow, hζ'_fix]
  rw [hα_fix] at hσ_α
  have h0 : (ζ' - 1) * α = 0 := by linear_combination -hσ_α
  exact (mul_eq_zero.mp h0).elim (fun h => hζ'_ne (sub_eq_zero.mp h)) hc

-- Cyclotomic adjunction lifting a degree-p Galois extension to a Kummer extension.

private theorem cyclotomic_kummer_step
    (F L E : Type) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E]
    [FiniteDimensional F L] [IsGalois F L]
    (hinf : Infinite F) (hstab : IsStableField F)
    (p : ℕ) (hp : Nat.Prime p) (hdeg : finrank F L = p)
    {ζ : E} (hζ_ne : ζ ≠ 1) (hζ_pow : ζ ^ p = 1) :
    ∃ (K : Type) (_ : Field K),
      Infinite K ∧ IsStableField K ∧ ringChar K = ringChar F ∧
      (∃ ζK : K, ζK ≠ 1 ∧ ζK ^ p = 1) ∧
      (∃ a : K, a ≠ 0 ∧ ∀ x : K, x ^ p ≠ a) := by
  classical
  let fF : Polynomial F := Polynomial.X ^ p - 1
  -- Cyclotomic subfield K = F(ζ) ⊆ E.
  let K : IntermediateField F E := IntermediateField.adjoin F ({ζ} : Set E)
  let gF : Polynomial F := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hgF_mul : (Polynomial.X - 1 : Polynomial F) * gF = fF := by
    dsimp [gF, fF]
    rw [mul_comm, geom_sum_mul]
  have hgF_root : Polynomial.aeval ζ gF = 0 := by
    have h0 : Polynomial.aeval ζ ((Polynomial.X - 1 : Polynomial F) * gF) = 0 := by
      rw [hgF_mul]
      simp [fF, hζ_pow]
    rw [map_mul, map_sub, Polynomial.aeval_X, map_one] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hζ_ne)
  have hgF_ne : gF ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial F => q.coeff 0) h0
    simp [gF, Polynomial.coeff_X_pow] at this
    exact hp.ne_zero this
  have hζ_int : IsIntegral F ζ :=
    IsAlgebraic.isIntegral ⟨gF, hgF_ne, hgF_root⟩
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional hζ_int
  have hK_deg_lt : finrank F K < p := by
    have hdeg_eq : finrank F K = (minpoly F ζ).natDegree :=
      IntermediateField.adjoin.finrank hζ_int
    rw [hdeg_eq]
    have hdvd : minpoly F ζ ∣ gF := minpoly.dvd F ζ hgF_root
    have hle1 : (minpoly F ζ).natDegree ≤ gF.natDegree := Polynomial.natDegree_le_of_dvd hdvd hgF_ne
    have hle2 : gF.natDegree ≤ p - 1 := by
      refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi => ?_⟩
      dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_X_pow]
      have := Finset.mem_range.mp hi
      omega
    have := hp.pos
    omega
  have hnot_dvd_K : ¬ p ∣ finrank F K := by
    intro hdvd
    have hpos : 0 < finrank F K := Module.finrank_pos
    have := Nat.eq_zero_of_dvd_of_lt hdvd hK_deg_lt
    omega
  -- Primitive element α of L/F; form canonical M = K(αE) over K and M_L = L(ζ) over L in E.
  obtain ⟨α, hα_gen⟩ := Field.exists_primitive_element F L
  let αE : E := algebraMap L E α
  let M : IntermediateField K E := IntermediateField.adjoin K ({αE} : Set E)
  let M_L : IntermediateField L E := IntermediateField.adjoin L ({ζ} : Set E)
  have hζ_in_K : ζ ∈ K := IntermediateField.subset_adjoin F ({ζ} : Set E) (Set.mem_singleton ζ)
  have hαE_in_M : αE ∈ M := IntermediateField.subset_adjoin K ({αE} : Set E) (Set.mem_singleton αE)
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hαE_root_F : Polynomial.aeval αE (minpoly F α) = 0 := by
    change Polynomial.aeval ((IsScalarTower.toAlgHom F L E) α) (minpoly F α) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hαE_root_K : Polynomial.aeval αE ((minpoly F α).map (algebraMap F K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hαE_root_F
  have hαE_int_K : IsIntegral K αE :=
    IsAlgebraic.isIntegral ⟨(minpoly F α).map (algebraMap F K),
      Polynomial.map_ne_zero (minpoly.ne_zero hα_int), hαE_root_K⟩
  have hζ_int_L : IsIntegral L ζ :=
    IsAlgebraic.isIntegral ⟨gF.map (algebraMap F L),
      Polynomial.map_ne_zero hgF_ne, by rw [Polynomial.aeval_map_algebraMap]; exact hgF_root⟩
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hαE_int_K
  have : FiniteDimensional L M_L := IntermediateField.adjoin.finiteDimensional hζ_int_L
  -- Every element of L embeds into M (since L = F(α) and αE ∈ M).
  have hL_to_M : ∀ y : L, algebraMap L E y ∈ M := by
    intro y
    have hy : y ∈ IntermediateField.adjoin F ({α} : Set L) := by rw [hα_gen]; trivial
    have hmap : algebraMap L E y ∈
        (IntermediateField.adjoin F ({α} : Set L)).map (IsScalarTower.toAlgHom F L E) :=
      ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at hmap
    have hle : IntermediateField.adjoin F ((IsScalarTower.toAlgHom F L E) '' ({α} : Set L)) ≤
        M.restrictScalars F := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [Set.mem_singleton_iff.mp hz]
      exact hαE_in_M
    exact hle hmap
  -- M and M_L have the exact same carrier in E, giving finrank F M = finrank F M_L.
  have hM_alg : M.toSubalgebra = Algebra.adjoin K ({αE} : Set E) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hαE_int_K.isAlgebraic
  have hML_alg : M_L.toSubalgebra = Algebra.adjoin L ({ζ} : Set E) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => by
      rw [Set.mem_singleton_iff.mp hz]; exact hζ_int_L.isAlgebraic
  have hK_to_ML : ∀ x : E, x ∈ K → x ∈ M_L := by
    intro x hx
    have hK_alg : K.toSubalgebra = Algebra.adjoin F ({ζ} : Set E) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]; exact hζ_int.isAlgebraic
    have hx' : x ∈ Algebra.adjoin F ({ζ} : Set E) := hK_alg ▸ hx
    exact Algebra.adjoin_induction
      (fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.subset_adjoin L ({ζ} : Set E) (Set.mem_singleton ζ))
      (fun c => by
        have : algebraMap F E c = algebraMap L E (algebraMap F L c) :=
          IsScalarTower.algebraMap_apply F L E c
        rw [this]
        exact M_L.algebraMap_mem _)
      (fun _ _ _ _ ha hb => M_L.add_mem ha hb)
      (fun _ _ _ _ ha hb => M_L.mul_mem ha hb)
      hx'
  have hM_eq_ML : ∀ x : E, x ∈ M ↔ x ∈ M_L := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ Algebra.adjoin K ({αE} : Set E) := hM_alg ▸ hx
      exact Algebra.adjoin_induction
        (fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]
          exact M_L.algebraMap_mem α)
        (fun k => hK_to_ML k.1 k.2)
        (fun _ _ _ _ ha hb => M_L.add_mem ha hb)
        (fun _ _ _ _ ha hb => M_L.mul_mem ha hb)
        hx'
    · intro hx
      have hx' : x ∈ Algebra.adjoin L ({ζ} : Set E) := hML_alg ▸ hx
      exact Algebra.adjoin_induction
        (fun z hz => by
          rw [Set.mem_singleton_iff.mp hz]
          exact M.algebraMap_mem ⟨ζ, hζ_in_K⟩)
        (fun y => hL_to_M y)
        (fun _ _ _ _ ha hb => M.add_mem ha hb)
        (fun _ _ _ _ ha hb => M.mul_mem ha hb)
        hx'
  have hfin_eq : finrank F M = finrank F M_L := by
    let eEq : M ≃ₗ[F] M_L :=
      { toFun := fun z => ⟨z.1, (hM_eq_ML z.1).mp z.2⟩
        invFun := fun z => ⟨z.1, (hM_eq_ML z.1).mpr z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun c z => Subtype.ext (by
          change c • z.1 = c • z.1; rfl) }
    exact eEq.finrank_eq
  have hp_dvd_KM : p ∣ finrank K M := by
    have : Module.Free F K := Module.Free.of_divisionRing F K
    have : Module.Free K M := Module.Free.of_divisionRing K M
    have : Module.Free F L := Module.Free.of_divisionRing F L
    have : Module.Free L M_L := Module.Free.of_divisionRing L M_L
    have htower1 : finrank F L * finrank L M_L = finrank F M_L := Module.finrank_mul_finrank F L M_L
    have htower2 : finrank F K * finrank K M = finrank F M := Module.finrank_mul_finrank F K M
    have hp_dvd_M : p ∣ finrank F M := ⟨finrank L M_L, by rw [hfin_eq, ← htower1, hdeg]⟩
    rw [← htower2] at hp_dvd_M
    exact (hp.dvd_mul.mp hp_dvd_M).resolve_left hnot_dvd_K
  have hKM_le : finrank K M ≤ p := by
    have hdeg_eq : finrank K M = (minpoly K αE).natDegree :=
      IntermediateField.adjoin.finrank hαE_int_K
    rw [hdeg_eq]
    have hdvd : minpoly K αE ∣ (minpoly F α).map (algebraMap F K) :=
      minpoly.dvd K αE hαE_root_K
    have h1 := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.map_ne_zero (minpoly.ne_zero hα_int))
    have h2 : ((minpoly F α).map (algebraMap F K)).natDegree = (minpoly F α).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective _
    have h3 : (minpoly F α).natDegree = finrank F L := by
      rw [← IntermediateField.adjoin.finrank hα_int, hα_gen]
      exact (IntermediateField.topEquiv (F := F) (E := L)).toLinearEquiv.finrank_eq
    omega
  have hKM_deg : finrank K M = p :=
    Nat.le_antisymm hKM_le (Nat.le_of_dvd Module.finrank_pos hp_dvd_KM)
  -- Show M / K is Galois via separability and normality of minpoly F α.
  have hmin_sep : (minpoly F α).Separable := Algebra.IsSeparable.isSeparable F α
  have hmin_splits_L : ((minpoly F α).map (algebraMap F L)).Splits :=
    Normal.splits (inferInstance : Normal F L) α
  let ι : L →+* M :=
    { toFun := fun y => ⟨algebraMap L E y, hL_to_M y⟩
      map_one' := Subtype.ext (map_one (algebraMap L E))
      map_mul' := fun x y => Subtype.ext (map_mul (algebraMap L E) x y)
      map_zero' := Subtype.ext (map_zero (algebraMap L E))
      map_add' := fun x y => Subtype.ext (map_add (algebraMap L E) x y) }
  have hmin_splits_M : (((minpoly F α).map (algebraMap F K)).map (algebraMap K M)).Splits := by
    rw [Polynomial.map_map]
    have hcomp : (algebraMap K M).comp (algebraMap F K) = ι.comp (algebraMap F L) := by
      ext c
      exact (IsScalarTower.algebraMap_apply F K E c).symm.trans
        (IsScalarTower.algebraMap_apply F L E c)
    rw [hcomp, ← Polynomial.map_map]
    exact hmin_splits_L.map ι
  have hαE_sep : IsSeparable K αE :=
    (hmin_sep.map (f := algebraMap F K)).of_dvd (minpoly.dvd K αE hαE_root_K)
  have : Algebra.IsSeparable K M :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable K E).mpr (by simpa using hαE_sep)
  have : Normal K M := by
    have hsplit : Polynomial.IsSplittingField K M ((minpoly F α).map (algebraMap F K)) := by
      refine ⟨hmin_splits_M, ?_⟩
      rw [eq_top_iff]
      let αM : M := ⟨αE, hαE_in_M⟩
      have hαM_mem : αM ∈ ((minpoly F α).map (algebraMap F K)).rootSet M := by
        have : Module.IsTorsionFree K M := DivisionSemiring.to_moduleIsTorsionFree
        rw [Polynomial.mem_rootSet_of_ne (Polynomial.map_ne_zero (minpoly.ne_zero hα_int))]
        apply Subtype.ext
        have hmap := Polynomial.aeval_algHom_apply M.val αM ((minpoly F α).map (algebraMap F K))
        change M.val (Polynomial.aeval αM ((minpoly F α).map (algebraMap F K))) = 0
        rw [← hmap]
        exact hαE_root_K
      have hmem_alg : ∀ z : M, z ∈ Algebra.adjoin K ({αM} : Set M) := by
        intro z
        have hz' : z.1 ∈ Algebra.adjoin K ({αE} : Set E) := hM_alg ▸ z.2
        have hsub_map : (Algebra.adjoin K ({αM} : Set M)).map M.val =
            Algebra.adjoin K ({αE} : Set E) := by
          rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
        rw [← hsub_map] at hz'
        obtain ⟨w, hw, hwz⟩ := hz'
        have : w = z := Subtype.ext hwz
        exact this ▸ hw
      intro z _
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hαM_mem) (hmem_alg z)
    exact Normal.of_isSplittingField ((minpoly F α).map (algebraMap F K))
  have : IsGalois K M := ⟨⟩
  let ζK : K := ⟨ζ, hζ_in_K⟩
  have hζK_ne : ζK ≠ 1 := fun h => hζ_ne (congrArg Subtype.val h)
  have hζK_pow : ζK ^ p = 1 := Subtype.ext (by simpa [ζK] using hζ_pow)
  have hK_inf : Infinite K :=
    Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hK_stab : IsStableField K := isStableField_of_finiteDimensional hstab
  have hK_char : ringChar K = ringChar F := by
    have := ringChar.charP F
    exact ringChar.eq_iff.mpr (charP_of_injective_algebraMap (algebraMap F K).injective (ringChar F))
  obtain ⟨a, ha_ne, ha_pow⟩ := kummer_witness K M p hp hKM_deg hζK_ne hζK_pow
  exact ⟨K, inferInstance, hK_inf, hK_stab, hK_char, ⟨ζK, hζK_ne, hζK_pow⟩, ⟨a, ha_ne, ha_pow⟩⟩

private theorem cyclotomic_kummer_lift
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (hinf : Infinite F) (hstab : IsStableField F)
    (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hdeg : finrank F L = p) (hchar : ringChar F ≠ p) :
    ∃ (K : Type) (_ : Field K),
      Infinite K ∧ IsStableField K ∧ ringChar K = ringChar F ∧
      (∃ ζ : K, ζ ≠ 1 ∧ ζ ^ p = 1) ∧
      (∃ a : K, a ≠ 0 ∧ ∀ x : K, x ^ p ≠ a) := by
  classical
  let fL : Polynomial L := Polynomial.X ^ p - 1
  have hpF_ne : (p : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ p := (CharP.cast_eq_zero_iff F (ringChar F) p).mp h0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact CharP.ringChar_ne_one h1
    · exact hchar hp_eq
  have hpL_ne : (p : L) ≠ 0 := fun h0 => hpF_ne ((algebraMap F L).injective (by simpa using h0))
  have hfL_sep : fL.Separable := by
    rw [Polynomial.separable_def]
    have hderiv : Polynomial.derivative fL = Polynomial.C (p : L) * Polynomial.X ^ (p - 1) := by
      simp [fL, Polynomial.derivative_pow]
    rw [hderiv]
    refine ⟨-1, Polynomial.C (p : L)⁻¹ * Polynomial.X, ?_⟩
    have hxp : Polynomial.X * Polynomial.X ^ (p - 1) = (Polynomial.X : Polynomial L) ^ p := by
      rw [← pow_succ', show p - 1 + 1 = p by omega]
    calc (-1 : Polynomial L) * (Polynomial.X ^ p - 1) +
          Polynomial.C (p : L)⁻¹ * Polynomial.X * (Polynomial.C (p : L) * Polynomial.X ^ (p - 1))
        = -(Polynomial.X ^ p - 1) +
          (Polynomial.C (p : L)⁻¹ * Polynomial.C (p : L)) * (Polynomial.X * Polynomial.X ^ (p - 1)) := by ring
      _ = -(Polynomial.X ^ p - 1) + 1 * Polynomial.X ^ p := by
          rw [← map_mul, inv_mul_cancel₀ hpL_ne, map_one, hxp]
      _ = 1 := by ring
  let E : Type := fL.SplittingField
  have hfL_map_eq : fL.map (algebraMap L E) = Polynomial.X ^ p - 1 := by simp [fL]
  have hfL_splits : (fL.map (algebraMap L E)).Splits := Polynomial.SplittingField.splits fL
  have hfL_deg : (fL.map (algebraMap L E)).natDegree = p := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective]
    exact Polynomial.natDegree_X_pow_sub_C
  have hroots_card : (fL.map (algebraMap L E)).roots.toFinset.card = p := by
    have hnodup : (fL.map (algebraMap L E)).roots.Nodup :=
      Polynomial.nodup_roots (hfL_sep.map)
    rw [Multiset.toFinset_card_of_nodup hnodup,
      Polynomial.splits_iff_card_roots.mp hfL_splits, hfL_deg]
  have hζ_ex : ∃ ζ : E, ζ ≠ 1 ∧ ζ ^ p = 1 := by
    by_contra hall; push Not at hall
    have hsub : (fL.map (algebraMap L E)).roots.toFinset ⊆ ({1} : Finset E) := by
      intro r hr
      have hr' := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hr)).2
      have hrpow : r ^ p = 1 := by
        rw [hfL_map_eq, Polynomial.IsRoot.def] at hr'
        exact sub_eq_zero.mp (by simpa using hr')
      rw [Finset.mem_singleton]
      by_contra hne
      exact hall r hne hrpow
    have hle := Finset.card_le_card hsub
    simp [hroots_card] at hle
    omega
  obtain ⟨ζ, hζ_ne, hζ_pow⟩ := hζ_ex
  exact cyclotomic_kummer_step F L E hinf hstab p hp hdeg hζ_ne hζ_pow

-- p-th power subgroup has infinite index and has arbitrarily large F_p-independent families.

private def powSubgroup (K : Type) [Field K] (p : ℕ) : Subgroup Kˣ where
  carrier := {u : Kˣ | ∃ z : Kˣ, z ^ p = u}
  mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, by rw [mul_pow]⟩
  one_mem' := ⟨1, one_pow p⟩
  inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, by rw [inv_pow]⟩

private theorem powSubgroup_index_zero
    {K : Type} [Field K] [Infinite K] (hstab : IsStableField K)
    (p : ℕ) {a : K} (ha0 : a ≠ 0) (ha : ∀ x : K, x ^ p ≠ a) :
    (powSubgroup K p).index = 0 := by
  let xT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) := Term.var (Sum.inr (Sum.inl 0))
  let cT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) := Term.var (Sum.inr (Sum.inr 0))
  let tT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) := Term.var (Sum.inr (Sum.inr 1))
  let zT : Language.ring.Term (Fin 1 ⊕ (Fin 1 ⊕ Fin 2)) := Term.var (Sum.inl 0)
  let c0 : Language.ring.Term (Fin 1 ⊕ Fin 2) := Term.var (Sum.inr 0)
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin 2) :=
    (∼ (eqF c0 0)) ⊓ ex1 (substF (Sum.elim Sum.inr Sum.inl)
      ((∼ (eqF zT 0)) ⊓ eqF (cT * powTerm zT p) (xT + -tT)))
  have hφ : letI := FirstOrder.Ring.compatibleRingOfRing K
      ∀ (x c t : K), φ.Realize (Sum.elim (fun _ => x) ![c, t]) ↔
        c ≠ 0 ∧ ∃ y ∈ powSubgroup K p, c * (y : K) = x - t := by
    let := FirstOrder.Ring.compatibleRingOfRing K
    intro x c t
    dsimp only [φ]
    rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not]
    change ¬ (eqF c0 0).Realize _ ∧ (ex1 _).Realize _ ↔ _
    rw [realize_eqF, realize_ex1]
    have hc0 : c0.realize (Sum.elim (fun _ => x) ![c, t]) = c := by simp [c0]
    have hzero : (0 : Language.ring.Term (Fin 1 ⊕ Fin 2)).realize
        (Sum.elim (fun _ => x) ![c, t]) = 0 := by simp
    rw [hc0, hzero]
    constructor
    · rintro ⟨hc, z, hz⟩
      rw [realize_substF, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not] at hz
      have hz0 : z ≠ 0 := by
        have h1 : ¬ (eqF zT 0).Realize _ := hz.1
        rw [realize_eqF] at h1; simpa [zT] using h1
      have hzeq : c * z ^ p = x - t := by
        have h2 : (eqF (cT * powTerm zT p) (xT + -tT)).Realize _ := hz.2
        rw [realize_eqF] at h2
        simpa [realize_powTerm, zT, cT, tT, xT, sub_eq_add_neg] using h2
      exact ⟨hc, Units.mk0 z hz0 ^ p, ⟨Units.mk0 z hz0, rfl⟩,
        by rw [Units.val_pow_eq_pow_val, Units.val_mk0]; exact hzeq⟩
    · rintro ⟨hc, y, ⟨z, rfl⟩, hy⟩
      refine ⟨hc, (z : K), ?_⟩
      rw [realize_substF, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not]
      refine ⟨?_, ?_⟩
      · change ¬ (eqF zT 0).Realize _; rw [realize_eqF]; simp [zT]
      · change (eqF (cT * powTerm zT p) (xT + -tT)).Realize _; rw [realize_eqF]
        simpa [realize_powTerm, zT, cT, tT, xT, sub_eq_add_neg] using hy
  have hne_top : powSubgroup K p ≠ ⊤ := fun htop => by
    have hmem : Units.mk0 a ha0 ∈ powSubgroup K p := by rw [htop]; trivial
    obtain ⟨z, hz⟩ := hmem
    exact ha z (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz)
  by_contra hne0
  exact hne_top (stable_mulSubgroup_eq_top_of_finiteIndex hstab (powSubgroup K p) φ hφ hne0)

private theorem infinite_indep_pow_p
    {K : Type} [Field K] (p : ℕ) (hp : Nat.Prime p)
    (hidx : (powSubgroup K p).index = 0) :
    ∀ N : ℕ, ∃ b : Fin N → K, (∀ i, b i ≠ 0) ∧
      ∀ e : Fin N → Fin p, (∃ i, (e i).1 ≠ 0) → ∀ x : K, x ^ p ≠ ∏ i : Fin N, b i ^ (e i).1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro N
  induction N with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ ⟨i, _⟩ => Fin.elim0 i⟩
  | succ N ih =>
    classical
    obtain ⟨b, hb0, hind⟩ := ih
    let G := powSubgroup K p
    let bu : Fin N → Kˣ := fun i => Units.mk0 (b i) (hb0 i)
    let C : Finset (Kˣ ⧸ G) :=
      Finset.univ.image (fun e : Fin N → Fin p =>
        QuotientGroup.mk (s := G) (∏ i : Fin N, bu i ^ (e i).1))
    have hinf : Infinite (Kˣ ⧸ G) := by
      by_contra hnot
      rw [not_infinite_iff_finite] at hnot
      exact (Nat.card_ne_zero.mpr ⟨⟨1⟩, hnot⟩) hidx
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset C
    obtain ⟨u, rfl⟩ : ∃ u : Kˣ, QuotientGroup.mk u = q :=
      Quotient.inductionOn q fun u => ⟨u, rfl⟩
    refine ⟨Fin.snoc b (u : K), fun i => ?_, fun e he x hx => ?_⟩
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [u.ne_zero]
      · simpa using hb0 i'
    · let eInit : Fin N → Fin p := fun i => e i.castSucc
      let eLast : Fin p := e (Fin.last N)
      rw [Fin.prod_univ_castSucc] at hx
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hx
      by_cases hlast0 : eLast.1 = 0
      · have hexInit : ∃ i : Fin N, (eInit i).1 ≠ 0 := by
          obtain ⟨i, hi⟩ := he
          refine Fin.lastCases ?_ (fun i' => ?_) i hi
          · intro h; exact absurd hlast0 h
          · intro h; exact ⟨i', h⟩
        rw [show (e (Fin.last N)).1 = 0 from hlast0, pow_zero, mul_one] at hx
        exact hind eInit hexInit x hx
      · have hprod_ne : (∏ i : Fin N, b i ^ (eInit i).1) * (u : K) ^ eLast.1 ≠ 0 :=
          mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb0 i))
            (pow_ne_zero _ u.ne_zero)
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, zero_pow hp.ne_zero] at hx; exact hprod_ne hx.symm
        let P₀ : Kˣ := ∏ i : Fin N, bu i ^ (eInit i).1
        have hP₀_val : (P₀ : K) = ∏ i : Fin N, b i ^ (eInit i).1 := by
          change (Units.coeHom K) (∏ i : Fin N, bu i ^ (eInit i).1) = _
          rw [map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          change ((bu i ^ (eInit i).1 : Kˣ) : K) = _
          rw [Units.val_pow_eq_pow_val, Units.val_mk0]
        have hmemG : P₀ * u ^ eLast.1 ∈ G :=
          ⟨Units.mk0 x hx0, Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mul, hP₀_val,
              Units.val_pow_eq_pow_val]
            exact hx)⟩
        have hz_ne : ((eLast.1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ eLast.1 := (ZMod.natCast_eq_zero_iff eLast.1 p).mp h0
          have h0' : eLast.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd eLast.2
          exact hlast0 h0'
        let m : ℕ := (((eLast.1 : ℕ) : ZMod p)⁻¹).val
        have hmod : (eLast.1 * m) % p = 1 := by
          have hz : ((eLast.1 * m : ℕ) : ZMod p) = 1 := by
            push_cast
            have hm_cast : (m : ZMod p) = ((eLast.1 : ℕ) : ZMod p)⁻¹ :=
              ZMod.natCast_zmod_val _
            rw [hm_cast, mul_inv_cancel₀ hz_ne]
          have h1 := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ← Nat.cast_one (R := ZMod p), ZMod.val_natCast,
            Nat.mod_eq_of_lt hp.one_lt] at h1
          exact h1
        let kq : ℕ := (eLast.1 * m) / p
        have heq_mul : eLast.1 * m = p * kq + 1 := by
          have hdm := Nat.div_add_mod (eLast.1 * m) p
          rw [hmod] at hdm
          dsimp [kq]; omega
        have hpow_mem : (P₀ * u ^ eLast.1) ^ m ∈ G := G.pow_mem hmemG m
        have hpow_rew : (P₀ * u ^ eLast.1) ^ m = (P₀ ^ m * u) * (u ^ kq) ^ p := by
          rw [mul_pow, ← pow_mul, heq_mul, pow_add, pow_one, ← pow_mul, mul_comm kq p]
          group
        have huP_mem : P₀ ^ m * u ∈ G := by
          rw [hpow_rew] at hpow_mem
          have h := G.mul_mem hpow_mem (G.inv_mem (show (u ^ kq) ^ p ∈ G from ⟨u ^ kq, rfl⟩))
          simpa [mul_assoc] using h
        let e' : Fin N → Fin p := fun i =>
          ⟨(p - (m * (eInit i).1) % p) % p, Nat.mod_lt _ hp.pos⟩
        let Q : Kˣ := ∏ i : Fin N, bu i ^ (e' i).1
        have hPQ_mem : P₀ ^ m * Q ∈ G := by
          have heq_prod : P₀ ^ m * Q = ∏ i : Fin N, bu i ^ (m * (eInit i).1 + (e' i).1) := by
            dsimp [P₀, Q]
            rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_mul, mul_comm (eInit i).1 m, ← pow_add]
          rw [heq_prod]
          refine Subgroup.prod_mem G fun i _ => ?_
          have hdvd : p ∣ m * (eInit i).1 + (e' i).1 := by
            dsimp [e']
            set r := (m * (eInit i).1) % p
            have hr_lt : r < p := Nat.mod_lt _ hp.pos
            by_cases hr0 : r = 0
            · rw [hr0, Nat.sub_zero, Nat.mod_self, add_zero]
              exact Nat.dvd_of_mod_eq_zero hr0
            · rw [Nat.mod_eq_of_lt (by omega)]
              refine ⟨(m * (eInit i).1) / p + 1, ?_⟩
              have hdm := Nat.div_add_mod (m * (eInit i).1) p
              have hr_def : m * (eInit i).1 % p = r := rfl
              rw [hr_def] at hdm
              rw [mul_add, mul_one]
              omega
          obtain ⟨t, ht⟩ := hdvd
          exact ⟨bu i ^ t, by rw [← pow_mul, mul_comm t p, ← ht]⟩
        have huQ_mem : u⁻¹ * Q ∈ G := by
          have h := G.mul_mem (G.inv_mem huP_mem) hPQ_mem
          have hrew : (P₀ ^ m * u)⁻¹ * (P₀ ^ m * Q) = u⁻¹ * Q := by group
          rwa [hrew] at h
        have hqeq : QuotientGroup.mk (s := G) u = QuotientGroup.mk (s := G) Q :=
          QuotientGroup.eq.mpr huQ_mem
        have hqmem : QuotientGroup.mk (s := G) Q ∈ C :=
          Finset.mem_image_of_mem (fun e'' : Fin N → Fin p =>
            QuotientGroup.mk (s := G) (∏ i : Fin N, bu i ^ (e'' i).1)) (Finset.mem_univ e')
        exact hq (hqeq ▸ hqmem)

end Helpers

theorem main : H1 → H2 →
    OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1.H4 := by
  intro h1 h2 F L _ _ _ _ _ hinf hstab hp hp3 hchar _
  let p : ℕ := finrank F L
  obtain ⟨K, _, hK_inf, hK_stab, hK_char, hζ, a, ha_ne, ha_pow⟩ :=
    cyclotomic_kummer_lift F L hinf hstab p hp hp3 rfl hchar
  have hidx := powSubgroup_index_zero hK_stab p ha_ne ha_pow
  have hind := infinite_indep_pow_p p hp hidx
  have hK_char_ne : ringChar K ≠ p := by rw [hK_char]; exact hchar
  by_cases h0 : ringChar K = 0
  · exact h2 K p hp hp3 h0 hK_inf hK_stab hζ hind
  · have hq : Nat.Prime (ringChar K) :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right h0
    exact h1 K p (ringChar K) hp hp3 hq hK_char_ne rfl hK_inf hK_stab hζ hind

end OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H4_R1
