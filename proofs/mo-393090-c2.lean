import OMAStatements.S_mo_393090_c2
import Mathlib

/-!
# mo-393090-c2: a homotopy that moves a compact set off one of its points

Let `M` be a Hausdorff, second countable manifold without boundary (contractibility is not
used), `K` a compact subset, `x₀ ∈ K`, and `F` a homotopy from the identity of `M` such that
`x₀ ∉ F (1, K)`. Then `x₀ ∈ F (t, frontier K)` for some `t`.

The proof is the degree argument mod 2. Mathlib has no degree theory, no excision and no
Mayer-Vietoris sequence at the pinned commit, so the file builds what it needs from scratch:

* Parts 1 and 2: Alexander-Spanier cochains mod 2 of a metric space, written as functions on
  lists of points; two cochains are identified when they agree on all small lists. Cocycles
  `ZZ q V` and coboundaries `BB q V` with compact support in an open set `V`, homotopy
  invariance (prism operator), and the two Mayer-Vietoris steps that are used.
* Parts 3 and 4: suspension, hence the cohomology with compact support of the open cube
  `Vn n` of dimension `n`: zero above degree `n`, exactly two classes in degree `n`.
* Parts 5 to 7: push-forward along a cell (an injective continuous map of the closed cube that
  sends the open cube onto an open set), sub-boxes, finite unions of boxes; every top class of
  an open subset of the cube is a sum of classes of cells; two cells, one inside the other,
  carry the same class.
* Part 8: in a finite union of cells, a sum of classes of cells that is a coboundary has an
  even number of terms (`Par_Uc`), and the degree argument `core`.
* Part 9: cells from charts, metrizability, and the theorem. If `x₀` is not on the frontier
  it is an interior point of `K`; a small chart cube around `x₀` avoids `F (1, K)` and all of
  `F (t, frontier K)`. The points of `K` that the homotopy ever moves into that cube form a
  compact subset of the interior of `K`, covered by finitely many chart cubes. Pulling the
  class of the cube back along `F (0, ·)` gives the class of one cell, along `F (1, ·)` gives
  zero, and the two differ by a coboundary: one cell would be an even number of cells.
-/

universe u v

/-! # Part 1 -/
namespace OMA.P393090

open Set


/-! ## Cochains on lists of points, with values in `ZMod 2` -/

section Basic

variable {X : Type u} {Y : Type v}

/-- The coboundary of `φ`, evaluated at a list: the sum of `φ` over the lists with one entry
removed. -/
def dl : List X → (List X → ZMod 2) → ZMod 2
  | [], _ => 0
  | x :: l, φ => φ l + dl l (fun w => φ (x :: w))

/-- The coboundary. -/
def d (φ : List X → ZMod 2) : List X → ZMod 2 := fun l => dl l φ

theorem d_nil (φ : List X → ZMod 2) : d φ [] = 0 := rfl

theorem d_cons (φ : List X → ZMod 2) (x : X) (l : List X) :
    d φ (x :: l) = φ l + d (fun w => φ (x :: w)) l := rfl

theorem add_self_fun (φ : List X → ZMod 2) : φ + φ = 0 := by
  funext l
  exact CharTwo.add_self_eq_zero _

theorem d_add (φ ψ : List X → ZMod 2) : d (φ + ψ) = d φ + d ψ := by
  funext l
  induction l generalizing φ ψ with
  | nil => simp [d_nil]
  | cons x l ih =>
    have h := ih (fun w => φ (x :: w)) (fun w => ψ (x :: w))
    simp only [d_cons, Pi.add_apply] at h ⊢
    have e : (fun w => φ (x :: w) + ψ (x :: w)) = (fun w => φ (x :: w)) + (fun w => ψ (x :: w)) :=
      rfl
    rw [e, h]
    ring

theorem d_zero : d (0 : List X → ZMod 2) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [d_cons, Pi.zero_apply, zero_add]
    exact ih

theorem d_sum {ι : Type*} (s : Finset ι) (f : ι → List X → ZMod 2) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, d_add, ih]

/-- Pull-back of a cochain along a map. -/
def pb (f : X → Y) (φ : List Y → ZMod 2) : List X → ZMod 2 := fun l => φ (l.map f)

theorem d_pb (f : X → Y) (φ : List Y → ZMod 2) : d (pb f φ) = pb f (d φ) := by
  funext l
  induction l generalizing φ with
  | nil => rfl
  | cons x l ih =>
    show φ (l.map f) + d (pb f (fun w => φ (f x :: w))) l
      = φ (l.map f) + d (fun w => φ (f x :: w)) (l.map f)
    rw [ih]
    rfl

theorem pb_add (f : X → Y) (φ ψ : List Y → ZMod 2) : pb f (φ + ψ) = pb f φ + pb f ψ := rfl

theorem d_d (φ : List X → ZMod 2) : d (d φ) = 0 := by
  funext l
  induction l generalizing φ with
  | nil => rfl
  | cons x l ih =>
    have h := ih (fun w => φ (x :: w))
    have e : (fun w => d φ (x :: w)) = φ + d (fun w => φ (x :: w)) := by
      funext w
      rfl
    rw [d_cons, e, d_add, Pi.add_apply, h]
    simp only [Pi.zero_apply, add_zero]
    exact CharTwo.add_self_eq_zero _

theorem d_congr {φ ψ : List X → ZMod 2} {l : List X}
    (h : ∀ l' : List X, l'.Sublist l → l'.length + 1 = l.length → φ l' = ψ l') :
    d φ l = d ψ l := by
  induction l generalizing φ ψ with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons, d_cons]
    congr 1
    · exact h l (List.sublist_cons_self x l) (by simp)
    · apply ih
      intro l' hl' hlen
      exact h (x :: l') (hl'.cons_cons x) (by simp [hlen])

/-- The prism operator between two maps `a` and `b`, evaluated at a list. -/
def pr (a b : X → Y) : List X → (List Y → ZMod 2) → ZMod 2
  | [], _ => 0
  | x :: l, σ => σ (a x :: b x :: l.map b) + pr a b l (fun w => σ (a x :: w))

theorem pr_cons (a b : X → Y) (x : X) (l : List X) (σ : List Y → ZMod 2) :
    pr a b (x :: l) σ = σ (a x :: b x :: l.map b) + pr a b l (fun w => σ (a x :: w)) := rfl

theorem pr_add (a b : X → Y) (l : List X) (σ τ : List Y → ZMod 2) :
    pr a b l (σ + τ) = pr a b l σ + pr a b l τ := by
  induction l generalizing σ τ with
  | nil => simp [pr]
  | cons x l ih =>
    have h := ih (fun w => σ (a x :: w)) (fun w => τ (a x :: w))
    have e : (fun w => (σ + τ) (a x :: w)) = (fun w => σ (a x :: w)) + (fun w => τ (a x :: w)) :=
      rfl
    rw [pr_cons, pr_cons, pr_cons, e, h]
    simp only [Pi.add_apply]
    ring

/-- The prism identity. -/
theorem prism (a b : X → Y) (σ : List Y → ZMod 2) (l : List X) :
    d (fun w => pr a b w σ) l + pr a b l (d σ) = σ (l.map b) + σ (l.map a) := by
  induction l generalizing σ with
  | nil =>
    simp only [d_nil, pr, List.map_nil, zero_add]
    exact (CharTwo.add_self_eq_zero _).symm
  | cons x l ih =>
    have h := ih (fun w => σ (a x :: w))
    have e1 : (fun w => pr a b (x :: w) σ)
        = pb b (fun u => σ (a x :: b x :: u)) + (fun w => pr a b w (fun u => σ (a x :: u))) := by
      funext w
      rfl
    have e2 : (fun w => d σ (a x :: w)) = σ + d (fun u => σ (a x :: u)) := by
      funext w
      rfl
    rw [d_cons, e1, d_add, Pi.add_apply, d_pb, pr_cons, e2, pr_add, d_cons, d_cons]
    simp only [pb, List.map_cons]
    have two : (2 : ZMod 2) = 0 := by decide
    linear_combination h + (pr a b l σ + d (fun u => σ (a x :: b x :: u)) (List.map b l)
      + σ (a x :: List.map b l)) * two

theorem pr_eq_zero (a b : X → Y) (σ : List Y → ZMod 2) (l : List X)
    (h : ∀ w : List Y, w.length = l.length + 1 → (∀ z ∈ w, z ∈ l.map a ∨ z ∈ l.map b) → σ w = 0) :
    pr a b l σ = 0 := by
  induction l generalizing σ with
  | nil => rfl
  | cons x l ih =>
    rw [pr_cons]
    have h1 : σ (a x :: b x :: l.map b) = 0 := by
      apply h
      · simp
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · left; simp
        · right; simp
        · right; simp only [List.map_cons, List.mem_cons]; right; exact hz
    have h2 : pr a b l (fun w => σ (a x :: w)) = 0 := by
      apply ih
      intro w hw hz
      apply h
      · simp [hw]
      · intro z hz'
        simp only [List.mem_cons] at hz'
        rcases hz' with rfl | hz'
        · left; simp
        · rcases hz z hz' with h' | h'
          · left; simp only [List.map_cons, List.mem_cons]; right; exact h'
          · right; simp only [List.map_cons, List.mem_cons]; right; exact h'
    rw [h1, h2, add_zero]

end Basic

/-! ## Small lists, supports, cocycles and coboundaries -/

section Metric

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- A list is `ε`-small if any two of its entries are at distance less than `ε`. -/
def Sm (ε : ℝ) (l : List X) : Prop := ∀ x ∈ l, ∀ y ∈ l, dist x y < ε

theorem Sm.sublist {ε : ℝ} {l l' : List X} (h : Sm ε l) (hl : l'.Sublist l) : Sm ε l' :=
  fun x hx y hy => h x (hl.subset hx) y (hl.subset hy)

theorem Sm.mono {ε ε' : ℝ} {l : List X} (h : Sm ε l) (he : ε ≤ ε') : Sm ε' l :=
  fun x hx y hy => lt_of_lt_of_le (h x hx y hy) he

/-- `φ` vanishes on all small lists of length `k`. -/
def SZ (k : ℕ) (φ : List X → ZMod 2) : Prop :=
  ∃ ε > 0, ∀ l : List X, l.length = k → Sm ε l → φ l = 0

/-- `φ` vanishes on all small lists of length `k` that do not meet a compact subset of `V`. -/
def Sup (k : ℕ) (V : Set X) (φ : List X → ZMod 2) : Prop :=
  ∃ S : Set X, IsCompact S ∧ S ⊆ V ∧
    ∃ ε > 0, ∀ l : List X, l.length = k → Sm ε l → (∀ x ∈ l, x ∉ S) → φ l = 0

theorem SZ.zero (k : ℕ) : SZ k (0 : List X → ZMod 2) := ⟨1, one_pos, fun _ _ _ => rfl⟩

theorem SZ.add {k : ℕ} {φ ψ : List X → ZMod 2} (h : SZ k φ) (h' : SZ k ψ) : SZ k (φ + ψ) := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨ε', he', h'⟩ := h'
  refine ⟨min ε ε', lt_min he he', fun l hl hs => ?_⟩
  rw [Pi.add_apply, h l hl (hs.mono (min_le_left _ _)), h' l hl (hs.mono (min_le_right _ _)),
    add_zero]

theorem SZ.sup {k : ℕ} {φ : List X → ZMod 2} (h : SZ k φ) (V : Set X) : Sup k V φ := by
  obtain ⟨ε, he, h⟩ := h
  exact ⟨∅, isCompact_empty, empty_subset _, ε, he, fun l hl hs _ => h l hl hs⟩

theorem Sup.zero (k : ℕ) (V : Set X) : Sup k V (0 : List X → ZMod 2) := (SZ.zero k).sup V

theorem Sup.add {k : ℕ} {V : Set X} {φ ψ : List X → ZMod 2} (h : Sup k V φ) (h' : Sup k V ψ) :
    Sup k V (φ + ψ) := by
  obtain ⟨S, hS, hSV, ε, he, h⟩ := h
  obtain ⟨S', hS', hSV', ε', he', h'⟩ := h'
  refine ⟨S ∪ S', hS.union hS', union_subset hSV hSV', min ε ε', lt_min he he',
    fun l hl hs hd => ?_⟩
  rw [Pi.add_apply, h l hl (hs.mono (min_le_left _ _)) (fun x hx hx' => hd x hx (Or.inl hx')),
    h' l hl (hs.mono (min_le_right _ _)) (fun x hx hx' => hd x hx (Or.inr hx')), add_zero]

theorem Sup.mono {k : ℕ} {V W : Set X} {φ : List X → ZMod 2} (h : Sup k V φ) (hVW : V ⊆ W) :
    Sup k W φ := by
  obtain ⟨S, hS, hSV, r⟩ := h
  exact ⟨S, hS, hSV.trans hVW, r⟩

/-- A cochain that agrees with a supported one on small lists is supported. -/
theorem Sup.congr {k : ℕ} {V : Set X} {φ ψ : List X → ZMod 2} (h : Sup k V φ)
    (h' : SZ k (φ + ψ)) : Sup k V ψ := by
  have e : ψ = φ + (φ + ψ) := by
    rw [← add_assoc, add_self_fun, zero_add]
  rw [e]
  exact h.add (h'.sup V)

theorem SZ.cob {k : ℕ} {φ : List X → ZMod 2} (h : SZ k φ) : SZ (k + 1) (d φ) := by
  obtain ⟨ε, he, h⟩ := h
  refine ⟨ε, he, fun l hl hs => ?_⟩
  have : d φ l = d 0 l := by
    apply d_congr
    intro l' hl' hlen
    exact h l' (by omega) (hs.sublist hl')
  rw [this, d_zero]
  rfl

theorem Sup.cob {k : ℕ} {V : Set X} {φ : List X → ZMod 2} (h : Sup k V φ) :
    Sup (k + 1) V (d φ) := by
  obtain ⟨S, hS, hSV, ε, he, h⟩ := h
  refine ⟨S, hS, hSV, ε, he, fun l hl hs hd => ?_⟩
  have : d φ l = d 0 l := by
    apply d_congr
    intro l' hl' hlen
    exact h l' (by omega) (hs.sublist hl') (fun x hx => hd x (hl'.subset hx))
  rw [this, d_zero]
  rfl

/-- Cocycles of degree `q` with compact support in `V`. -/
def ZZ (q : ℕ) (V : Set X) : AddSubmonoid (List X → ZMod 2) where
  carrier := {φ | Sup (q + 1) V φ ∧ SZ (q + 2) (d φ)}
  zero_mem' := ⟨Sup.zero _ _, by rw [d_zero]; exact SZ.zero _⟩
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨h1.add h1', by rw [d_add]; exact h2.add h2'⟩

/-- Coboundaries of degree `q` with compact support in `V`. -/
def BB (q : ℕ) (V : Set X) : AddSubmonoid (List X → ZMod 2) where
  carrier := {φ | ∃ ψ, Sup q V ψ ∧ SZ (q + 1) (φ + d ψ)}
  zero_mem' := ⟨0, Sup.zero _ _, by rw [d_zero, add_zero]; exact SZ.zero _⟩
  add_mem' := by
    rintro φ φ' ⟨ψ, h1, h2⟩ ⟨ψ', h1', h2'⟩
    refine ⟨ψ + ψ', h1.add h1', ?_⟩
    have e : φ + φ' + d (ψ + ψ') = (φ + d ψ) + (φ' + d ψ') := by
      rw [d_add]; abel
    rw [e]
    exact h2.add h2'

theorem mem_ZZ {q : ℕ} {V : Set X} {φ : List X → ZMod 2} :
    φ ∈ ZZ q V ↔ Sup (q + 1) V φ ∧ SZ (q + 2) (d φ) := Iff.rfl

theorem mem_BB {q : ℕ} {V : Set X} {φ : List X → ZMod 2} :
    φ ∈ BB q V ↔ ∃ ψ, Sup q V ψ ∧ SZ (q + 1) (φ + d ψ) := Iff.rfl

theorem ZZ_mono {q : ℕ} {V W : Set X} (h : V ⊆ W) : ZZ q V ≤ ZZ q W :=
  fun _ hφ => ⟨hφ.1.mono h, hφ.2⟩

theorem BB_mono {q : ℕ} {V W : Set X} (h : V ⊆ W) : BB q V ≤ BB q W := by
  rintro φ ⟨ψ, h1, h2⟩
  exact ⟨ψ, h1.mono h, h2⟩

theorem SZ.mem_BB {q : ℕ} {φ : List X → ZMod 2} (h : SZ (q + 1) φ) (V : Set X) : φ ∈ BB q V :=
  ⟨0, Sup.zero _ _, by rw [d_zero, add_zero]; exact h⟩

theorem d_mem_BB {q : ℕ} {V : Set X} {ψ : List X → ZMod 2} (h : Sup q V ψ) : d ψ ∈ BB q V :=
  ⟨ψ, h, by rw [add_self_fun]; exact SZ.zero _⟩

theorem BB_le_ZZ (q : ℕ) (V : Set X) : BB q V ≤ ZZ q V := by
  rintro φ ⟨ψ, h1, h2⟩
  refine ⟨h1.cob.congr ?_, ?_⟩
  · rw [add_comm (d ψ) φ]; exact h2
  · have := h2.cob
    rw [d_add, d_d, add_zero] at this
    exact this

/-- Adding a cochain that vanishes on small lists does not change membership in `BB`. -/
theorem BB_congr {q : ℕ} {V : Set X} {φ ψ : List X → ZMod 2} (h : φ ∈ BB q V)
    (h' : SZ (q + 1) (φ + ψ)) : ψ ∈ BB q V := by
  have e : ψ = φ + (φ + ψ) := by
    rw [← add_assoc, add_self_fun, zero_add]
  rw [e]
  exact add_mem h (h'.mem_BB V)

/-- In characteristic two, `a + b ∈ B` and `a ∈ B` give `b ∈ B`. -/
theorem BB_cancel {q : ℕ} {V : Set X} {φ ψ : List X → ZMod 2} (h : φ + ψ ∈ BB q V)
    (h' : φ ∈ BB q V) : ψ ∈ BB q V := by
  have e : ψ = φ + (φ + ψ) := by
    rw [← add_assoc, add_self_fun, zero_add]
  rw [e]
  exact add_mem h' h

/-! ### Pull-back -/

theorem Sm.map {f : X → Y} {ε η : ℝ}
    (hf : ∀ x x' : X, dist x x' < η → dist (f x) (f x') < ε) {l : List X} (h : Sm η l) :
    Sm ε (l.map f) := by
  intro y hy y' hy'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy'
  exact hf x x' (h x hx x' hx')

theorem pb_SZ {f : X → Y} (hf : UniformContinuous f) {k : ℕ} {φ : List Y → ZMod 2}
    (h : SZ k φ) : SZ k (pb f φ) := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨η, hη, hf⟩ := Metric.uniformContinuous_iff.1 hf ε he
  exact ⟨η, hη, fun l hl hs => h _ (by simp [hl]) (hs.map fun x x' hxx => hf hxx)⟩

theorem pb_Sup {f : X → Y} (hf : UniformContinuous f) {VX : Set X} {VY : Set Y}
    (hS : ∀ S, IsCompact S → S ⊆ VY → ∃ S', IsCompact S' ∧ S' ⊆ VX ∧ ∀ x, f x ∈ S → x ∈ S')
    {k : ℕ} {φ : List Y → ZMod 2} (h : Sup k VY φ) : Sup k VX (pb f φ) := by
  obtain ⟨S, hSc, hSV, ε, he, h⟩ := h
  obtain ⟨S', hS'c, hS'V, hS'⟩ := hS S hSc hSV
  obtain ⟨η, hη, hf⟩ := Metric.uniformContinuous_iff.1 hf ε he
  refine ⟨S', hS'c, hS'V, η, hη, fun l hl hs hd => ?_⟩
  refine h _ (by simp [hl]) (hs.map fun x x' hxx => hf hxx) ?_
  intro y hy hyS
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hd x hx (hS' x hyS)

theorem pb_ZZ {f : X → Y} (hf : UniformContinuous f) {VX : Set X} {VY : Set Y}
    (hS : ∀ S, IsCompact S → S ⊆ VY → ∃ S', IsCompact S' ∧ S' ⊆ VX ∧ ∀ x, f x ∈ S → x ∈ S')
    {q : ℕ} {φ : List Y → ZMod 2} (h : φ ∈ ZZ q VY) : pb f φ ∈ ZZ q VX :=
  ⟨pb_Sup hf hS h.1, by rw [d_pb]; exact pb_SZ hf h.2⟩

theorem pb_BB {f : X → Y} (hf : UniformContinuous f) {VX : Set X} {VY : Set Y}
    (hS : ∀ S, IsCompact S → S ⊆ VY → ∃ S', IsCompact S' ∧ S' ⊆ VX ∧ ∀ x, f x ∈ S → x ∈ S')
    {q : ℕ} {φ : List Y → ZMod 2} (h : φ ∈ BB q VY) : pb f φ ∈ BB q VX := by
  obtain ⟨ψ, h1, h2⟩ := h
  refine ⟨pb f ψ, pb_Sup hf hS h1, ?_⟩
  rw [d_pb, ← pb_add]
  exact pb_SZ hf h2

/-- The support condition of the pull-back lemmas, for a continuous map on a compact space. -/
theorem supp_cond_of_compact [CompactSpace X] {f : X → Y} (hf : Continuous f) {VX : Set X}
    {VY : Set Y} (hV : f ⁻¹' VY ⊆ VX) :
    ∀ S, IsCompact S → S ⊆ VY → ∃ S', IsCompact S' ∧ S' ⊆ VX ∧ ∀ x, f x ∈ S → x ∈ S' :=
  fun S hS hSV => ⟨f ⁻¹' S, (hS.isClosed.preimage hf).isCompact,
    (preimage_mono hSV).trans hV, fun _ hx => hx⟩

/-! ### Homotopy invariance -/

theorem telescope (g : ℕ → ZMod 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, (g (k + 1) + g k) = g N + g 0 := by
  induction N with
  | zero => simp; exact (CharTwo.add_self_eq_zero _).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have two : (2 : ZMod 2) = 0 := by decide
    linear_combination g N * two

/-- Homotopic maps induce the same map on cohomology with compact supports. -/
theorem homotopy {H : ℝ → X → Y} {VX : Set X} {VY : Set Y}
    (hH : ∀ ε > 0, ∃ η > 0, ∀ s t : ℝ, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → |s - t| < η →
      ∀ x x' : X, dist x x' < η → dist (H s x) (H t x') < ε)
    (hS : ∀ S, IsCompact S → S ⊆ VY → ∃ S', IsCompact S' ∧ S' ⊆ VX ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, H t x ∈ S → x ∈ S')
    {q : ℕ} {φ : List Y → ZMod 2} (h : φ ∈ ZZ q VY) :
    pb (H 1) φ + pb (H 0) φ ∈ BB q VX := by
  obtain ⟨⟨S, hSc, hSV, ε₁, he₁, h1⟩, ⟨ε₂, he₂, h2⟩⟩ := h
  obtain ⟨S', hS'c, hS'V, hS'⟩ := hS S hSc hSV
  obtain ⟨η, hη, hH⟩ := hH (min ε₁ ε₂) (lt_min he₁ he₂)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNη : 1 / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hη] at hN
    linarith
  set t : ℕ → ℝ := fun k => (k : ℝ) / N with ht
  have htmem : ∀ k, k ≤ N → t k ∈ Icc (0:ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    rw [ht]
    simp only
    rw [div_le_one hN0]
    exact_mod_cast hk
  have htt : ∀ k, |t k - t (k + 1)| < η ∧ |t (k + 1) - t k| < η ∧ |t k - t k| < η ∧
      |t (k + 1) - t (k + 1)| < η := by
    intro k
    have e : t (k + 1) - t k = 1 / N := by
      simp only [ht]
      push_cast
      field_simp
      ring
    have e' : t k - t (k + 1) = -(1 / N) := by linarith
    have hpos : (0:ℝ) < 1 / N := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e', abs_neg, abs_of_pos hpos]; exact hNη
    · rw [e, abs_of_pos hpos]; exact hNη
    · simpa using hη
    · simpa using hη
  -- small lists are mapped to small lists by any two neighbouring stages
  have key : ∀ k, k < N → ∀ l : List X, Sm η l → ∀ w : List Y,
      (∀ z ∈ w, z ∈ l.map (H (t k)) ∨ z ∈ l.map (H (t (k + 1)))) →
      Sm (min ε₁ ε₂) w ∧ ((∀ x ∈ l, x ∉ S') → ∀ z ∈ w, z ∉ S) := by
    intro k hk l hl w hw
    have hk1 := htmem k hk.le
    have hk2 := htmem (k + 1) hk
    obtain ⟨a1, a2, a3, a4⟩ := htt k
    constructor
    · intro z hz z' hz'
      rcases hw z hz with h | h <;> rcases hw z' hz' with h' | h' <;>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h <;>
        obtain ⟨x', hx', rfl⟩ := List.mem_map.1 h'
      · exact hH _ _ hk1 hk1 a3 x x' (hl x hx x' hx')
      · exact hH _ _ hk1 hk2 a1 x x' (hl x hx x' hx')
      · exact hH _ _ hk2 hk1 a2 x x' (hl x hx x' hx')
      · exact hH _ _ hk2 hk2 a4 x x' (hl x hx x' hx')
    · intro hd z hz hzS
      rcases hw z hz with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      · exact hd x hx (hS' _ hk1 x hzS)
      · exact hd x hx (hS' _ hk2 x hzS)
  set ψ : List X → ZMod 2 :=
    ∑ k ∈ Finset.range N, fun l => pr (H (t k)) (H (t (k + 1))) l φ with hψ
  refine ⟨ψ, ⟨S', hS'c, hS'V, η, hη, fun l hl hs hd => ?_⟩, η, hη, fun l hl hs => ?_⟩
  · rw [hψ, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    apply pr_eq_zero
    intro w hw hz
    obtain ⟨k1, k2⟩ := key k (Finset.mem_range.1 hk) l hs w hz
    exact h1 w (by omega) (k1.mono (min_le_left _ _)) (k2 hd)
  · rw [Pi.add_apply, hψ, d_sum, Finset.sum_apply]
    have e : ∀ k ∈ Finset.range N, d (fun l => pr (H (t k)) (H (t (k + 1))) l φ) l
        = φ (l.map (H (t (k + 1)))) + φ (l.map (H (t k))) := by
      intro k hk
      have hp := prism (H (t k)) (H (t (k + 1))) φ l
      have hz : pr (H (t k)) (H (t (k + 1))) l (d φ) = 0 := by
        apply pr_eq_zero
        intro w hw hz
        obtain ⟨k1, -⟩ := key k (Finset.mem_range.1 hk) l hs w hz
        exact h2 w (by omega) (k1.mono (min_le_right _ _))
      rw [hz, add_zero] at hp
      exact hp
    rw [Finset.sum_congr rfl e, telescope (fun k => φ (l.map (H (t k)))) N]
    have e0 : t 0 = 0 := by simp [ht]
    have e1 : t N = 1 := by simp only [ht]; exact div_self hN0.ne'
    simp only [pb, Pi.add_apply, e0, e1]
    exact CharTwo.add_self_eq_zero _

end Metric

end OMA.P393090

/-! # Part 2 -/
namespace OMA.P393090

open Set


section MV

variable {X : Type u} [MetricSpace X]

/-- If `φ` is supported in `V`, agrees on small lists with a cochain supported in `W`, then
`φ` is supported in `V ∩ W`. -/
theorem supp_inter {k : ℕ} {V W : Set X} {φ ψ : List X → ZMod 2} (hW : IsOpen W)
    (h : Sup k V φ) (h' : Sup k W ψ) (hz : SZ k (φ + ψ)) : Sup k (V ∩ W) φ := by
  obtain ⟨S, hS, hSV, ε₁, he₁, h⟩ := h
  obtain ⟨S', hS', hSW, ε₂, he₂, h'⟩ := h'
  obtain ⟨ε₃, he₃, hz⟩ := hz
  obtain ⟨ρ, hρ, hρW⟩ := hS'.exists_cthickening_subset_open hW hSW
  refine ⟨S ∩ Metric.cthickening ρ S', hS.inter_right Metric.isClosed_cthickening,
    inter_subset_inter hSV hρW, min (min ε₁ ε₂) (min ε₃ ρ), by positivity, fun l hl hs hd => ?_⟩
  have s1 : Sm ε₁ l := hs.mono ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : Sm ε₂ l := hs.mono ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : Sm ε₃ l := hs.mono ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : Sm ρ l := hs.mono ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hc : ∀ x ∈ l, x ∉ S'
  · have e1 := h' l hl s2 hc
    have e2 := hz l hl s3
    rw [Pi.add_apply, e1, add_zero] at e2
    exact e2
  · push Not at hc
    obtain ⟨y, hy, hyS⟩ := hc
    apply h l hl s1
    intro x hx hxS
    apply hd x hx
    exact ⟨hxS, Metric.mem_cthickening_of_dist_le x y ρ S' hyS (s4 x hx y hy).le⟩

variable [CompactSpace X]

/-- A cochain supported in `V ∪ W` is the sum of one supported in `V` and one supported
in `W`. -/
theorem split {k : ℕ} {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) {ψ : List X → ZMod 2}
    (h : Sup k (V ∪ W) ψ) : ∃ ψV ψW, ψ = ψV + ψW ∧ Sup k V ψV ∧ Sup k W ψW := by
  classical
  obtain ⟨S, hS, hSV, ε, he, h⟩ := h
  have hC : IsCompact (S ∩ Wᶜ) := hS.inter_right hW.isClosed_compl
  have hCV : S ∩ Wᶜ ⊆ V := by
    rintro x ⟨hx, hxW⟩
    rcases hSV hx with h | h
    · exact h
    · exact absurd h hxW
  obtain ⟨ρ, hρ, hρV⟩ := hC.exists_cthickening_subset_open hV hCV
  set T := Metric.cthickening ρ (S ∩ Wᶜ) with hT
  refine ⟨fun l => if ∀ x ∈ l, x ∈ T then ψ l else 0, fun l => if ∀ x ∈ l, x ∈ T then 0 else ψ l,
    ?_, ?_, ?_⟩
  · funext l
    show ψ l = (if ∀ x ∈ l, x ∈ T then ψ l else 0) + (if ∀ x ∈ l, x ∈ T then 0 else ψ l)
    by_cases hc : ∀ x ∈ l, x ∈ T
    · rw [if_pos hc, if_pos hc, add_zero]
    · rw [if_neg hc, if_neg hc, zero_add]
  · refine ⟨T, Metric.isClosed_cthickening.isCompact, hρV, ε, he, fun l hl hs hd => ?_⟩
    show (if ∀ x ∈ l, x ∈ T then ψ l else 0) = 0
    by_cases hc : ∀ x ∈ l, x ∈ T
    · rw [if_pos hc]
      exact h l hl hs (fun x hx => absurd (hc x hx) (hd x hx))
    · rw [if_neg hc]
  · refine ⟨S \ Metric.thickening (ρ / 2) (S ∩ Wᶜ), hS.diff Metric.isOpen_thickening, ?_,
      min ε (ρ / 2), by positivity, fun l hl hs hd => ?_⟩
    · rintro x ⟨hxS, hxT⟩
      by_contra hxW
      exact hxT (Metric.self_subset_thickening (by positivity) _ ⟨hxS, hxW⟩)
    · show (if ∀ x ∈ l, x ∈ T then 0 else ψ l) = 0
      by_cases hc : ∀ x ∈ l, x ∈ T
      · rw [if_pos hc]
      · rw [if_neg hc]
        apply h l hl (hs.mono (min_le_left _ _))
        intro y hy hyS
        apply hc
        have hyT : y ∈ Metric.thickening (ρ / 2) (S ∩ Wᶜ) := by
          by_contra hn
          exact hd y hy ⟨hyS, hn⟩
        obtain ⟨c, hc', hyc⟩ := Metric.mem_thickening_iff.1 hyT
        intro x hx
        apply Metric.mem_cthickening_of_dist_le x c ρ _ hc'
        have := hs x hx y hy
        have h2 : dist x y < ρ / 2 := lt_of_lt_of_le this (min_le_right _ _)
        linarith [dist_triangle x y c]

/-- Mayer-Vietoris, exactness in the middle. -/
theorem mv_mid {q : ℕ} {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) {a b : List X → ZMod 2}
    (ha : a ∈ ZZ q V) (hb : b ∈ ZZ q W) (hab : a + b ∈ BB q (V ∪ W)) :
    ∃ z ∈ ZZ q (V ∩ W), z + a ∈ BB q V ∧ z + b ∈ BB q W := by
  obtain ⟨ψ, hψ, hz⟩ := hab
  obtain ⟨ψV, ψW, rfl, hψV, hψW⟩ := split hV hW hψ
  rw [d_add] at hz
  refine ⟨a + d ψV, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply supp_inter hW (ha.1.add hψV.cob) (hb.1.add hψW.cob)
    have e : a + d ψV + (b + d ψW) = a + b + (d ψV + d ψW) := by abel
    rw [e]
    exact hz
  · rw [d_add, d_d, add_zero]
    exact ha.2
  · have e : a + d ψV + a = d ψV := by
      rw [add_comm a, add_assoc, add_self_fun, add_zero]
    rw [e]
    exact d_mem_BB hψV
  · have e : a + d ψV + b = (a + b + (d ψV + d ψW)) + d ψW := by
      have := add_self_fun (d ψW)
      calc a + d ψV + b = a + b + d ψV + 0 := by abel
        _ = a + b + d ψV + (d ψW + d ψW) := by rw [this]
        _ = _ := by abel
    rw [e]
    exact add_mem (hz.mem_BB W) (d_mem_BB hψW)

/-- Mayer-Vietoris, surjectivity when the next group of the intersection vanishes. -/
theorem mv_right {q : ℕ} {V W : Set X} (hV : IsOpen V) (hW : IsOpen W) {z : List X → ZMod 2}
    (hz : z ∈ ZZ q (V ∪ W)) (htriv : ZZ (q + 1) (V ∩ W) ≤ BB (q + 1) (V ∩ W)) :
    ∃ a ∈ ZZ q V, ∃ b ∈ ZZ q W, z = a + b := by
  obtain ⟨zV, zW, rfl, hzV, hzW⟩ := split hV hW hz.1
  have hd := hz.2
  rw [d_add] at hd
  have h1 : d zV ∈ ZZ (q + 1) (V ∩ W) := by
    refine ⟨supp_inter hW hzV.cob hzW.cob hd, ?_⟩
    rw [d_d]
    exact SZ.zero _
  obtain ⟨ψ, hψ, hψz⟩ := htriv h1
  refine ⟨zV + ψ, ⟨hzV.add (hψ.mono inter_subset_left), ?_⟩, zW + ψ,
    ⟨hzW.add (hψ.mono inter_subset_right), ?_⟩, ?_⟩
  · rw [d_add]
    exact hψz
  · rw [d_add]
    have e : d zW + d ψ = (d zV + d zW) + (d zV + d ψ) := by
      have := add_self_fun (d zV)
      calc d zW + d ψ = 0 + (d zW + d ψ) := by abel
        _ = (d zV + d zV) + (d zW + d ψ) := by rw [this]
        _ = _ := by abel
    rw [e]
    exact hd.add hψz
  · have := add_self_fun ψ
    calc zV + zW = zV + zW + 0 := by abel
      _ = zV + zW + (ψ + ψ) := by rw [this]
      _ = _ := by abel

end MV

/-! ## Trivial groups and groups with two elements -/

section TrivTwo

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- The cohomology group of degree `q` with compact support in `V` is zero. -/
def Triv (q : ℕ) (V : Set X) : Prop := ZZ q V ≤ BB q V

/-- The cohomology group of degree `q` with compact support in `V` has exactly two elements,
and `e` represents the non-zero one. -/
def Two (q : ℕ) (V : Set X) (e : List X → ZMod 2) : Prop :=
  e ∈ ZZ q V ∧ e ∉ BB q V ∧ ∀ z ∈ ZZ q V, z ∈ BB q V ∨ z + e ∈ BB q V

omit [MetricSpace X] [MetricSpace Y] in
theorem pb_pb {Z : Type*} (f : X → Y) (g : Y → Z) (φ : List Z → ZMod 2) :
    pb f (pb g φ) = pb (g ∘ f) φ := by
  funext l
  simp [pb, List.map_map]

omit [MetricSpace X] in
theorem pb_id (φ : List X → ZMod 2) : pb id φ = φ := by
  funext l
  simp [pb]

/-- Two elements of the non-zero class differ by a coboundary. -/
theorem Two.unique {q : ℕ} {V : Set X} {e z : List X → ZMod 2} (h : Two q V e)
    (hz : z ∈ ZZ q V) (hz' : z ∉ BB q V) : z + e ∈ BB q V :=
  (h.2.2 z hz).resolve_left hz'

variable [CompactSpace X] [CompactSpace Y]

theorem Triv.transfer {q : ℕ} {VX : Set X} {VY : Set Y} (h : Triv q VX) {f : X → Y} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ y, f (g y) = y)
    (hfV : f ⁻¹' VY ⊆ VX) (hgV : g ⁻¹' VX ⊆ VY) : Triv q VY := by
  intro z hz
  have h1 := h (pb_ZZ (CompactSpace.uniformContinuous_of_continuous hf)
    (supp_cond_of_compact hf hfV) hz)
  have h2 := pb_BB (CompactSpace.uniformContinuous_of_continuous hg)
    (supp_cond_of_compact hg hgV) h1
  rw [pb_pb] at h2
  have e : f ∘ g = id := funext hfg
  rw [e, pb_id] at h2
  exact h2

theorem Two.transfer {q : ℕ} {VX : Set X} {VY : Set Y} {e : List X → ZMod 2} (h : Two q VX e)
    {f : X → Y} {g : Y → X} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ y, f (g y) = y)
    (hgf : ∀ x, g (f x) = x) (hfV : f ⁻¹' VY ⊆ VX) (hgV : g ⁻¹' VX ⊆ VY) :
    Two q VY (pb g e) := by
  have uf := CompactSpace.uniformContinuous_of_continuous hf
  have ug := CompactSpace.uniformContinuous_of_continuous hg
  have sf := supp_cond_of_compact hf hfV
  have sg := supp_cond_of_compact hg hgV
  have e1 : f ∘ g = id := funext hfg
  have e2 : g ∘ f = id := funext hgf
  refine ⟨pb_ZZ ug sg h.1, ?_, ?_⟩
  · intro hb
    have := pb_BB uf sf hb
    rw [pb_pb, e2, pb_id] at this
    exact h.2.1 this
  · intro z hz
    rcases h.2.2 _ (pb_ZZ uf sf hz) with h1 | h1
    · left
      have := pb_BB ug sg h1
      rw [pb_pb, e1, pb_id] at this
      exact this
    · right
      have := pb_BB ug sg h1
      rw [pb_add, pb_pb, e1, pb_id] at this
      exact this

end TrivTwo

/-! ## Homotopies on compact spaces -/

section Homotopy

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [CompactSpace X]

theorem homotopy' {H : ℝ → X → Y} {VX : Set X} {VY : Set Y}
    (Hc : Continuous fun p : ℝ × X => H p.1 p.2)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, H t x ∈ VY → x ∈ VX)
    {q : ℕ} {φ : List Y → ZMod 2} (h : φ ∈ ZZ q VY) :
    pb (H 1) φ + pb (H 0) φ ∈ BB q VX := by
  apply homotopy _ _ h
  · intro ε he
    have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
    have hu := hK.uniformContinuousOn_of_continuous Hc.continuousOn
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 hu ε he
    refine ⟨η, hη, fun s t hs ht hst x x' hxx => ?_⟩
    apply hu (s, x) ⟨hs, mem_univ _⟩ (t, x') ⟨ht, mem_univ _⟩
    rw [Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; exact hst) hxx
  · intro S hS hSV
    refine ⟨Prod.snd '' ((Icc (0:ℝ) 1 ×ˢ (univ : Set X)) ∩ (fun p : ℝ × X => H p.1 p.2) ⁻¹' S),
      ?_, ?_, ?_⟩
    · apply IsCompact.image _ continuous_snd
      exact (isCompact_Icc.prod isCompact_univ).inter_right (hS.isClosed.preimage Hc)
    · rintro x ⟨⟨t, x'⟩, ⟨⟨ht, -⟩, hx⟩, rfl⟩
      exact hV t ht x' (hSV hx)
    · intro t ht x hx
      exact ⟨(t, x), ⟨⟨ht, mem_univ _⟩, hx⟩, rfl⟩

/-- A cochain supported in `VY`, pulled back along a map that misses `VY`, vanishes on small
lists. -/
theorem pb_SZ_of_disjoint {f : X → Y} (hf : Continuous f) {VY : Set Y} (hd : ∀ x, f x ∉ VY)
    {k : ℕ} {φ : List Y → ZMod 2} (h : Sup k VY φ) : SZ k (pb f φ) := by
  obtain ⟨S, -, hSV, ε, he, h⟩ := h
  obtain ⟨η, hη, hf⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) ε he
  refine ⟨η, hη, fun l hl hs => h _ (by simp [hl]) (hs.map fun x x' hxx => hf hxx) ?_⟩
  intro y hy hyS
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  exact hd x (hSV hyS)

end Homotopy

end OMA.P393090

/-! # Part 3 -/
namespace OMA.P393090

open Set


theorem two_fun {X : Type u} : (2 : List X → ZMod 2) = 0 := by
  funext l
  show (2 : ZMod 2) = 0
  decide

/-! ## Suspension -/

section Susp

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- `V × (0, 1]` -/
def sA (V : Set X) : Set (X × unitInterval) := {p | p.1 ∈ V ∧ 0 < (p.2 : ℝ)}
/-- `V × [0, 1)` -/
def sB (V : Set X) : Set (X × unitInterval) := {p | p.1 ∈ V ∧ (p.2 : ℝ) < 1}
/-- `V × (0, 1)` -/
def sO (V : Set X) : Set (X × unitInterval) := {p | p.1 ∈ V ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
/-- `V × [0, 1]` -/
def sH (V : Set X) : Set (X × unitInterval) := {p | p.1 ∈ V}

omit [CompactSpace X] in
theorem isOpen_sA {V : Set X} (hV : IsOpen V) : IsOpen (sA V) :=
  (hV.preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))

omit [CompactSpace X] in
theorem isOpen_sB {V : Set X} (hV : IsOpen V) : IsOpen (sB V) :=
  (hV.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

omit [MetricSpace X] [CompactSpace X] in
theorem sA_inter_sB (V : Set X) : sA V ∩ sB V = sO V := by
  ext p
  simp only [sA, sB, sO, mem_inter_iff, mem_ofPred_eq]
  tauto

omit [MetricSpace X] [CompactSpace X] in
theorem sA_union_sB (V : Set X) : sA V ∪ sB V = sH V := by
  ext p
  simp only [sA, sB, sH, mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases h0 : 0 < (p.2 : ℝ)
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, lt_of_le_of_lt (not_lt.1 h0) one_pos⟩

omit [MetricSpace X] [CompactSpace X] in
theorem sO_sub_sA (V : Set X) : sO V ⊆ sA V := fun _ h => ⟨h.1, h.2.1⟩
omit [MetricSpace X] [CompactSpace X] in
theorem sO_sub_sB (V : Set X) : sO V ⊆ sB V := fun _ h => ⟨h.1, h.2.2⟩
omit [MetricSpace X] [CompactSpace X] in
theorem sA_sub_sH (V : Set X) : sA V ⊆ sH V := fun _ h => h.1
omit [MetricSpace X] [CompactSpace X] in
theorem sB_sub_sH (V : Set X) : sB V ⊆ sH V := fun _ h => h.1

/-- Clamping a real number to the unit interval. -/
noncomputable def clamp : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

theorem continuous_clamp : Continuous clamp := continuous_projIcc

theorem clamp_coe (r : unitInterval) : clamp (r : ℝ) = r := Set.projIcc_val zero_le_one r

theorem coe_clamp (x : ℝ) : (clamp x : ℝ) = max 0 (min 1 x) := Set.coe_projIcc _ _ _ _

/-- push towards the bottom -/
noncomputable def hA (s : ℝ) (p : X × unitInterval) : X × unitInterval :=
  (p.1, clamp ((1 - s) * p.2))
/-- push towards the top -/
noncomputable def hB (s : ℝ) (p : X × unitInterval) : X × unitInterval :=
  (p.1, clamp (1 - (1 - s) * (1 - p.2)))
/-- from the projection to the bottom to the identity -/
noncomputable def hP (s : ℝ) (p : X × unitInterval) : X × unitInterval :=
  (p.1, clamp (s * p.2))

omit [CompactSpace X] in
theorem cont_hA : Continuous fun q : ℝ × (X × unitInterval) => hA q.1 q.2 :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_clamp.comp (by fun_prop))
omit [CompactSpace X] in
theorem cont_hB : Continuous fun q : ℝ × (X × unitInterval) => hB q.1 q.2 :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_clamp.comp (by fun_prop))
omit [CompactSpace X] in
theorem cont_hP : Continuous fun q : ℝ × (X × unitInterval) => hP q.1 q.2 :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_clamp.comp (by fun_prop))

theorem acyclic_A {q : ℕ} {V : Set X} {z : List (X × unitInterval) → ZMod 2}
    (hz : z ∈ ZZ q (sA V)) : z ∈ BB q (sA V) := by
  have h := homotopy' (H := hA) cont_hA (VX := sA V) (VY := sA V) ?_ hz
  · have e0 : (hA 0 : X × unitInterval → X × unitInterval) = id := by
      funext p
      simp [hA, clamp_coe]
    rw [e0, pb_id] at h
    refine BB_cancel h (SZ.mem_BB ?_ _)
    apply pb_SZ_of_disjoint (cont_hA.comp (Continuous.prodMk_right 1)) _ hz.1
    intro p hp
    have := hp.2
    simp [hA, coe_clamp] at this
  · intro t _ p hp
    refine ⟨hp.1, ?_⟩
    by_contra h0
    have e : (p.2 : ℝ) = 0 := le_antisymm (not_lt.1 h0) p.2.2.1
    have := hp.2
    simp [hA, coe_clamp, e] at this

theorem acyclic_B {q : ℕ} {V : Set X} {z : List (X × unitInterval) → ZMod 2}
    (hz : z ∈ ZZ q (sB V)) : z ∈ BB q (sB V) := by
  have h := homotopy' (H := hB) cont_hB (VX := sB V) (VY := sB V) ?_ hz
  · have e0 : (hB 0 : X × unitInterval → X × unitInterval) = id := by
      funext p
      simp [hB, clamp_coe]
    rw [e0, pb_id] at h
    refine BB_cancel h (SZ.mem_BB ?_ _)
    apply pb_SZ_of_disjoint (cont_hB.comp (Continuous.prodMk_right 1)) _ hz.1
    intro p hp
    have := hp.2
    simp [hB, coe_clamp] at this
  · intro t _ p hp
    refine ⟨hp.1, ?_⟩
    by_contra h0
    have e : (p.2 : ℝ) = 1 := le_antisymm p.2.2.2 (not_lt.1 h0)
    have := hp.2
    simp [hB, coe_clamp, e] at this

/-- the inclusion of the bottom -/
def i0 (x : X) : X × unitInterval := (x, 0)

omit [CompactSpace X] in
theorem cont_i0 : Continuous (i0 : X → X × unitInterval) := by
  unfold i0
  fun_prop

theorem pb_fst_ZZ {q : ℕ} {V : Set X} {e : List X → ZMod 2} (h : e ∈ ZZ q V) :
    pb Prod.fst e ∈ ZZ q (sH V) :=
  pb_ZZ (CompactSpace.uniformContinuous_of_continuous continuous_fst)
    (supp_cond_of_compact continuous_fst (fun _ hp => hp)) h

theorem pb_fst_BB {q : ℕ} {V : Set X} {e : List X → ZMod 2} (h : e ∈ BB q V) :
    pb Prod.fst e ∈ BB q (sH V) :=
  pb_BB (CompactSpace.uniformContinuous_of_continuous continuous_fst)
    (supp_cond_of_compact continuous_fst (fun _ hp => hp)) h

theorem pb_i0_ZZ {q : ℕ} {V : Set X} {ψ : List (X × unitInterval) → ZMod 2}
    (h : ψ ∈ ZZ q (sH V)) : pb i0 ψ ∈ ZZ q V :=
  pb_ZZ (f := i0) (VX := V) (CompactSpace.uniformContinuous_of_continuous cont_i0)
    (supp_cond_of_compact cont_i0 (VX := V) (VY := sH V) (fun _ hp => hp)) h

theorem pb_i0_BB {q : ℕ} {V : Set X} {ψ : List (X × unitInterval) → ZMod 2}
    (h : ψ ∈ BB q (sH V)) : pb i0 ψ ∈ BB q V :=
  pb_BB (f := i0) (VX := V) (CompactSpace.uniformContinuous_of_continuous cont_i0)
    (supp_cond_of_compact cont_i0 (VX := V) (VY := sH V) (fun _ hp => hp)) h

omit [MetricSpace X] [CompactSpace X] in
theorem pb_i0_fst (e : List X → ZMod 2) : pb i0 (pb Prod.fst e) = e := by
  rw [pb_pb]
  exact pb_id e

theorem hP_BB {q : ℕ} {V : Set X} {ψ : List (X × unitInterval) → ZMod 2}
    (hψ : ψ ∈ ZZ q (sH V)) : pb Prod.fst (pb i0 ψ) + ψ ∈ BB q (sH V) := by
  have h := homotopy' (H := hP) cont_hP (VX := sH V) (VY := sH V) (fun _ _ _ hp => hp) hψ
  have e1 : (hP 1 : X × unitInterval → X × unitInterval) = id := by
    funext p
    simp [hP, clamp_coe]
  have e0 : (hP 0 : X × unitInterval → X × unitInterval) = i0 ∘ Prod.fst := by
    funext p
    simp only [hP, i0, Function.comp, zero_mul]
    congr 1
    apply Subtype.ext
    rw [coe_clamp]
    simp
  rw [e1, e0, pb_id, ← pb_pb, add_comm] at h
  exact h

theorem susp_core {q : ℕ} {V : Set X} (hV : IsOpen V) {a b : List (X × unitInterval) → ZMod 2}
    (ha : Sup (q + 1) (sA V) a) (hb : Sup (q + 1) (sB V) b) (hab : a + b ∈ BB q (sH V)) :
    ∃ a', Sup (q + 1) (sO V) a' ∧ d a' = d a := by
  obtain ⟨χ, hχ, hz⟩ := hab
  rw [← sA_union_sB] at hχ
  obtain ⟨χA, χB, rfl, hχA, hχB⟩ := split (isOpen_sA hV) (isOpen_sB hV) hχ
  refine ⟨a + d χA, ?_, ?_⟩
  · rw [← sA_inter_sB]
    apply supp_inter (isOpen_sB hV) (ha.add hχA.cob) (hb.add hχB.cob)
    have e : a + d χA + (b + d χB) = a + b + d (χA + χB) := by
      rw [d_add]; abel
    rw [e]
    exact hz
  · rw [d_add, d_d, add_zero]

/-- A cocycle of `V × (0,1)` is the coboundary of something supported in `V × (0,1]`, and of
something supported in `V × [0,1)`; their sum is a cocycle of `V × [0,1]`. -/
theorem susp_ab {q : ℕ} {V : Set X} {z : List (X × unitInterval) → ZMod 2}
    (hz : z ∈ ZZ (q + 1) (sO V)) :
    ∃ a b, Sup (q + 1) (sA V) a ∧ Sup (q + 1) (sB V) b ∧ SZ (q + 2) (z + d a) ∧
      a + b ∈ ZZ q (sH V) := by
  obtain ⟨a, ha, haz⟩ := acyclic_A (ZZ_mono (sO_sub_sA V) hz)
  obtain ⟨b, hb, hbz⟩ := acyclic_B (ZZ_mono (sO_sub_sB V) hz)
  refine ⟨a, b, ha, hb, haz, (ha.mono (sA_sub_sH V)).add (hb.mono (sB_sub_sH V)), ?_⟩
  have e : d (a + b) = (z + d a) + (z + d b) := by
    rw [d_add]
    linear_combination (-z) * two_fun
  rw [e]
  exact haz.add hbz

theorem susp_triv {q : ℕ} {V : Set X} (hV : IsOpen V) (h : Triv q V) : Triv (q + 1) (sO V) := by
  intro z hz
  obtain ⟨a, b, ha, hb, haz, hψ⟩ := susp_ab hz
  have h3 : a + b ∈ BB q (sH V) := BB_cancel (hP_BB hψ) (pb_fst_BB (h (pb_i0_ZZ hψ)))
  obtain ⟨a', ha', hda⟩ := susp_core hV ha hb h3
  exact ⟨a', ha', by rw [hda]; exact haz⟩

theorem susp_two {q : ℕ} {V : Set X} (hV : IsOpen V) {e : List X → ZMod 2} (h : Two q V e) :
    ∃ e', Two (q + 1) (sO V) e' := by
  have hψ0 := pb_fst_ZZ h.1
  have hs := hψ0.1
  rw [← sA_union_sB] at hs
  obtain ⟨ψA, ψB, hsum, hψA, hψB⟩ := split (isOpen_sA hV) (isOpen_sB hV) hs
  have hd0 : SZ (q + 2) (d ψA + d ψB) := by
    have := hψ0.2
    rw [hsum, d_add] at this
    exact this
  refine ⟨d ψA, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← sA_inter_sB]
    exact supp_inter (isOpen_sB hV) hψA.cob hψB.cob hd0
  · rw [d_d]
    exact SZ.zero _
  · rintro ⟨c, hc, hcz⟩
    have hu : ψA + c ∈ ZZ q (sA V) :=
      ⟨hψA.add (hc.mono (sO_sub_sA V)), by rw [d_add]; exact hcz⟩
    have hv : ψB + c ∈ ZZ q (sB V) := by
      refine ⟨hψB.add (hc.mono (sO_sub_sB V)), ?_⟩
      have e : d (ψB + c) = (d ψA + d ψB) + (d ψA + d c) := by
        rw [d_add]
        linear_combination (-d ψA) * two_fun
      rw [e]
      exact hd0.add hcz
    have h1 := add_mem (BB_mono (sA_sub_sH V) (acyclic_A hu)) (BB_mono (sB_sub_sH V) (acyclic_B hv))
    have e : ψA + c + (ψB + c) = pb Prod.fst e := by
      rw [hsum]
      linear_combination c * two_fun
    rw [e] at h1
    have h2 := pb_i0_BB h1
    rw [pb_i0_fst] at h2
    exact h.2.1 h2
  · intro z hz
    obtain ⟨a, b, ha, hb, haz, hψ⟩ := susp_ab hz
    rcases h.2.2 _ (pb_i0_ZZ hψ) with h1 | h1
    · left
      have h3 : a + b ∈ BB q (sH V) := BB_cancel (hP_BB hψ) (pb_fst_BB h1)
      obtain ⟨a', ha', hda⟩ := susp_core hV ha hb h3
      exact ⟨a', ha', by rw [hda]; exact haz⟩
    · right
      have h2 := pb_fst_BB h1
      rw [pb_add] at h2
      have h3 := add_mem (hP_BB hψ) h2
      have e : pb Prod.fst (pb i0 (a + b)) + (a + b) + (pb Prod.fst (pb i0 (a + b)) + pb Prod.fst e)
          = (a + ψA) + (b + ψB) := by
        rw [hsum]
        linear_combination (pb Prod.fst (pb i0 (a + b))) * two_fun
      rw [e] at h3
      obtain ⟨a', ha', hda⟩ := susp_core hV (ha.add hψA) (hb.add hψB) h3
      refine ⟨a', ha', ?_⟩
      have e' : z + d ψA + d a' = z + d a := by
        rw [hda, d_add]
        linear_combination (d ψA) * two_fun
      rw [e']
      exact haz

end Susp

end OMA.P393090

/-! # Part 4 -/
namespace OMA.P393090

open Set


/-! ## A space with one point -/

section Point

variable {X : Type u}

theorem d_subsingleton [Subsingleton X] (φ : List X → ZMod 2) (l : List X) :
    d φ l = (l.length : ZMod 2) * φ l.tail := by
  induction l generalizing φ with
  | nil => simp [d_nil]
  | cons x l ih =>
    rw [d_cons, ih]
    have e : (l.length : ZMod 2) * φ (x :: l.tail) = (l.length : ZMod 2) * φ l := by
      cases l with
      | nil => simp
      | cons y l' => rw [Subsingleton.elim x y]; rfl
    rw [e]
    simp only [List.length_cons, List.tail_cons]
    push_cast
    ring

theorem list_eq_of_subsingleton [Subsingleton X] {l l' : List X} (h : l.length = l'.length) :
    l = l' :=
  List.ext_get h (fun _ _ _ => Subsingleton.elim _ _)

theorem zmod2_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a
  decide

variable [MetricSpace X] [Subsingleton X] [Nonempty X]

omit [Subsingleton X] [Nonempty X] in
theorem sup_univ_of_pos [CompactSpace X] (k : ℕ) (φ : List X → ZMod 2) :
    Sup (k + 1) (univ : Set X) φ := by
  refine ⟨univ, isCompact_univ, subset_rfl, 1, one_pos, fun l hl _ hd => ?_⟩
  cases l with
  | nil => simp at hl
  | cons x l => exact absurd (mem_univ x) (hd x (by simp))

omit [Nonempty X] in
theorem small_of_subsingleton {ε : ℝ} (he : 0 < ε) (l : List X) : Sm ε l := by
  intro x _ y _
  rw [Subsingleton.elim x y, dist_self]
  exact he

theorem point_two [CompactSpace X] : Two 0 (univ : Set X) (fun _ => 1) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨⟨sup_univ_of_pos _ _, 1, one_pos, fun l hl _ => ?_⟩, ?_, ?_⟩
  · rw [d_subsingleton, hl]
    have : ((0 + 2 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, zero_mul]
  · rintro ⟨ψ, ⟨S, -, -, ε, he, hψ⟩, ε', he', h⟩
    have h0 : ψ [] = 0 := hψ [] rfl (small_of_subsingleton he _) (by simp)
    have h1 := h [x] rfl (small_of_subsingleton he' _)
    rw [Pi.add_apply, d_cons, d_nil, h0] at h1
    simp at h1
  · intro z _
    by_cases hz0 : z [x] = 0
    · left
      refine SZ.mem_BB ⟨1, one_pos, fun l hl _ => ?_⟩ _
      rw [list_eq_of_subsingleton (l := l) (l' := [x]) (by simp [hl])]
      exact hz0
    · right
      refine SZ.mem_BB ⟨1, one_pos, fun l hl _ => ?_⟩ _
      rw [list_eq_of_subsingleton (l := l) (l' := [x]) (by simp [hl]), Pi.add_apply, zmod2_eq_one hz0]
      decide

theorem point_triv [CompactSpace X] (q : ℕ) : Triv (q + 1) (univ : Set X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro z hz
  obtain ⟨ε, he, h2⟩ := hz.2
  have h3 := h2 (List.replicate (q + 3) x) (by simp) (small_of_subsingleton he _)
  rw [d_subsingleton] at h3
  simp only [List.length_replicate, List.tail_replicate] at h3
  have e3 : q + 3 - 1 = q + 2 := rfl
  rw [e3] at h3
  rcases Nat.even_or_odd q with hq | hq
  · -- `q + 3` is odd
    have hodd : ((q + 3 : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]
      exact hq.add_odd (by decide)
    rw [hodd, one_mul] at h3
    refine SZ.mem_BB ⟨1, one_pos, fun l hl _ => ?_⟩ _
    rw [list_eq_of_subsingleton (l := l) (l' := List.replicate (q + 2) x) (by simp [hl])]
    exact h3
  · -- `q + 2` is odd
    have hodd : ((q + 2 : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]
      exact hq.add_even (by decide)
    refine ⟨fun l => z (x :: l), sup_univ_of_pos _ _, 1, one_pos, fun l hl _ => ?_⟩
    rw [Pi.add_apply, d_subsingleton, hl, hodd, one_mul]
    have e : x :: l.tail = l := by
      apply list_eq_of_subsingleton
      cases l with
      | nil => simp at hl
      | cons y l' => simp
    rw [e]
    exact CharTwo.add_self_eq_zero _

end Point

/-! ## The cube -/

section Cube

/-- The `n`-dimensional cube. -/
abbrev Q (n : ℕ) : Type := Fin n → unitInterval

/-- The open cube. -/
def Vn (n : ℕ) : Set (Q n) := {u | ∀ i, 0 < (u i : ℝ) ∧ (u i : ℝ) < 1}

theorem isOpen_Vn (n : ℕ) : IsOpen (Vn n) := by
  have : Vn n = ⋂ i, {u : Q n | 0 < (u i : ℝ) ∧ (u i : ℝ) < 1} := by
    ext u
    simp [Vn]
  rw [this]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous fun u : Q n => (u i : ℝ) := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- adding a last coordinate -/
def snocF (n : ℕ) (p : Q n × unitInterval) : Q (n + 1) :=
  Fin.snoc (α := fun _ => unitInterval) p.1 p.2

/-- splitting off the last coordinate -/
def initF (n : ℕ) (u : Q (n + 1)) : Q n × unitInterval :=
  (Fin.init (α := fun _ => unitInterval) u, u (Fin.last n))

theorem cont_snocF (n : ℕ) : Continuous (snocF n) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last => simpa [snocF] using continuous_snd
  | cast j =>
    have hc : Continuous fun a : Q n × unitInterval => a.1 j := by fun_prop
    simpa [snocF] using hc

theorem cont_initF (n : ℕ) : Continuous (initF n) :=
  (continuous_pi fun i => continuous_apply (Fin.castSucc i)).prodMk (continuous_apply _)

theorem snocF_initF (n : ℕ) (u : Q (n + 1)) : snocF n (initF n u) = u := by
  simp [snocF, initF]

theorem initF_snocF (n : ℕ) (p : Q n × unitInterval) : initF n (snocF n p) = p := by
  simp [snocF, initF]

theorem snocF_pre (n : ℕ) : snocF n ⁻¹' Vn (n + 1) ⊆ sO (Vn n) := by
  intro p hp
  have hp' : ∀ i, 0 < ((snocF n p) i : ℝ) ∧ ((snocF n p) i : ℝ) < 1 := hp
  refine ⟨fun i => ?_, ?_⟩
  · have := hp' (Fin.castSucc i)
    simpa [snocF] using this
  · have := hp' (Fin.last n)
    simpa [snocF] using this

theorem initF_pre (n : ℕ) : initF n ⁻¹' sO (Vn n) ⊆ Vn (n + 1) := by
  intro u hu i
  obtain ⟨h1, h2⟩ := hu
  induction i using Fin.lastCases with
  | last => exact h2
  | cast j => exact h1 j

theorem Vn_zero : Vn 0 = univ := by
  ext u
  simp [Vn]

theorem cube_triv : ∀ n q : ℕ, n < q → Triv q (Vn n) := by
  intro n
  induction n with
  | zero =>
    intro q hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Vn_zero]
    exact point_triv q'
  | succ n ih =>
    intro q hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    exact (susp_triv (isOpen_Vn n) (ih q' (by omega))).transfer (cont_snocF n) (cont_initF n)
      (snocF_initF n) (snocF_pre n) (initF_pre n)

theorem cube_two : ∀ n : ℕ, ∃ e, Two n (Vn n) e := by
  intro n
  induction n with
  | zero =>
    rw [Vn_zero]
    exact ⟨_, point_two⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := susp_two (isOpen_Vn n) he
    exact ⟨_, he'.transfer (cont_snocF n) (cont_initF n) (snocF_initF n) (initF_snocF n)
      (snocF_pre n) (initF_pre n)⟩

end Cube

end OMA.P393090

/-! # Part 5 -/
namespace OMA.P393090

open Set Function


/-! ## Push-forward along an injective map from a compact space -/

section Push

variable {Q0 : Type u} {X : Type v}

open scoped Classical in
/-- Push-forward of a cochain along `g`: lists outside the range of `g` get the value 0. -/
noncomputable def pf [Nonempty Q0] (g : Q0 → X) (φ : List Q0 → ZMod 2) : List X → ZMod 2 :=
  fun l => if ∀ y ∈ l, y ∈ range g then φ (l.map (invFun g)) else 0

variable [Nonempty Q0]

theorem pf_pos {g : Q0 → X} {φ : List Q0 → ZMod 2} {l : List X} (h : ∀ y ∈ l, y ∈ range g) :
    pf g φ l = φ (l.map (invFun g)) := by
  classical
  exact if_pos h

theorem pf_neg {g : Q0 → X} {φ : List Q0 → ZMod 2} {l : List X} (h : ¬ ∀ y ∈ l, y ∈ range g) :
    pf g φ l = 0 := by
  classical
  exact if_neg h

theorem pf_add (g : Q0 → X) (φ ψ : List Q0 → ZMod 2) : pf g (φ + ψ) = pf g φ + pf g ψ := by
  funext l
  by_cases h : ∀ y ∈ l, y ∈ range g
  · rw [Pi.add_apply, pf_pos h, pf_pos h, pf_pos h, Pi.add_apply]
  · rw [Pi.add_apply, pf_neg h, pf_neg h, pf_neg h, add_zero]

theorem pf_zero (g : Q0 → X) : pf g (0 : List Q0 → ZMod 2) = 0 := by
  funext l
  by_cases h : ∀ y ∈ l, y ∈ range g
  · rw [pf_pos h]; rfl
  · rw [pf_neg h]; rfl

theorem pf_list_sum (g : Q0 → X) (L : List (List Q0 → ZMod 2)) :
    pf g L.sum = (L.map (pf g)).sum := by
  induction L with
  | nil => simp [pf_zero]
  | cons a L ih => rw [List.sum_cons, pf_add, ih, List.map_cons, List.sum_cons]

theorem pb_pf {g : Q0 → X} (hi : Injective g) (φ : List Q0 → ZMod 2) : pb g (pf g φ) = φ := by
  funext l
  have h : ∀ y ∈ l.map g, y ∈ range g := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact mem_range_self x
  show pf g φ (l.map g) = φ l
  rw [pf_pos h, List.map_map]
  have e : invFun g ∘ g = id := funext (leftInverse_invFun hi)
  rw [e, List.map_id]

theorem pf_comp {Q1 : Type*} [Nonempty Q1] {g : Q0 → X} {A : Q1 → Q0} (hg : Injective g)
    (hA : Injective A) (φ : List Q1 → ZMod 2) : pf (g ∘ A) φ = pf g (pf A φ) := by
  funext l
  by_cases h : ∀ y ∈ l, y ∈ range (g ∘ A)
  · have h1 : ∀ y ∈ l, y ∈ range g := by
      intro y hy
      obtain ⟨u, rfl⟩ := h y hy
      exact ⟨A u, rfl⟩
    have h2 : ∀ x ∈ l.map (invFun g), x ∈ range A := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨u, rfl⟩ := h y hy
      exact ⟨u, (leftInverse_invFun hg (A u)).symm⟩
    rw [pf_pos h, pf_pos h1, pf_pos h2, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y hy
    obtain ⟨u, rfl⟩ := h y hy
    show invFun (g ∘ A) ((g ∘ A) u) = invFun A (invFun g (g (A u)))
    rw [leftInverse_invFun (hg.comp hA) u, leftInverse_invFun hg (A u), leftInverse_invFun hA u]
  · rw [pf_neg h]
    by_cases h1 : ∀ y ∈ l, y ∈ range g
    · rw [pf_pos h1]
      have h2 : ¬ ∀ x ∈ l.map (invFun g), x ∈ range A := by
        intro h2
        apply h
        intro y hy
        obtain ⟨u, hu⟩ := h2 _ (List.mem_map.2 ⟨y, hy, rfl⟩)
        refine ⟨u, ?_⟩
        show g (A u) = y
        rw [hu]
        exact invFun_eq (h1 y hy)
      rw [pf_neg h2]
    · rw [pf_neg h1]

variable [MetricSpace Q0] [CompactSpace Q0] [MetricSpace X]

omit [Nonempty Q0] in
/-- A continuous injective map on a compact space is uniformly injective. -/
theorem unif_inj {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ p p' : Q0, dist (g p) (g p') < η → dist p p' < ε := by
  set C : Set (Q0 × Q0) := {pp | ε ≤ dist pp.1 pp.2} with hC
  have hCc : IsCompact C :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  have hf : Continuous fun pp : Q0 × Q0 => dist (g pp.1) (g pp.2) :=
    (hc.comp continuous_fst).dist (hc.comp continuous_snd)
  by_cases hne : C.Nonempty
  · obtain ⟨m, hmC, hmin⟩ := hCc.exists_isMinOn hne hf.continuousOn
    refine ⟨dist (g m.1) (g m.2), ?_, fun p p' hpp => ?_⟩
    · apply dist_pos.2
      intro h
      have h1 : m.1 = m.2 := hi h
      have h2 : ε ≤ dist m.1 m.2 := hmC
      rw [h1, dist_self] at h2
      linarith
    · by_contra hcon
      have hmem : (p, p') ∈ C := not_lt.1 hcon
      have := isMinOn_iff.1 hmin (p, p') hmem
      simp only at this
      linarith
  · refine ⟨1, one_pos, fun p p' _ => ?_⟩
    by_contra hcon
    exact hne ⟨(p, p'), not_lt.1 hcon⟩

theorem pf_small {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ l : List X, Sm η l → (∀ y ∈ l, y ∈ range g) → Sm ε (l.map (invFun g)) := by
  obtain ⟨η, hη, h⟩ := unif_inj hc hi he
  refine ⟨η, hη, fun l hl hr => ?_⟩
  intro x hx x' hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hx'
  apply h
  rw [invFun_eq (hr y hy), invFun_eq (hr y' hy')]
  exact hl y hy y' hy'

theorem pf_SZ {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {k : ℕ}
    {φ : List Q0 → ZMod 2} (h : SZ k φ) : SZ k (pf g φ) := by
  obtain ⟨ε, he, h⟩ := h
  obtain ⟨η, hη, hs⟩ := pf_small hc hi he
  refine ⟨η, hη, fun l hl hsm => ?_⟩
  by_cases hr : ∀ y ∈ l, y ∈ range g
  · rw [pf_pos hr]
    exact h _ (by simp [hl]) (hs l hsm hr)
  · exact pf_neg hr

theorem pf_Sup {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {k : ℕ} {VQ : Set Q0}
    {φ : List Q0 → ZMod 2} (h : Sup k VQ φ) : Sup k (g '' VQ) (pf g φ) := by
  obtain ⟨S, hS, hSV, ε, he, h⟩ := h
  obtain ⟨η, hη, hs⟩ := pf_small hc hi he
  refine ⟨g '' S, hS.image hc, image_mono hSV, η, hη, fun l hl hsm hd => ?_⟩
  by_cases hr : ∀ y ∈ l, y ∈ range g
  · rw [pf_pos hr]
    apply h _ (by simp [hl]) (hs l hsm hr)
    intro x hx hxS
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    apply hd y hy
    exact ⟨_, hxS, invFun_eq (hr y hy)⟩
  · exact pf_neg hr

/-- Near a point outside the open set `g '' VQ`, the push-forward of a cochain supported in
`VQ` vanishes. -/
theorem pf_zero_near {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {k : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) {ψ : List Q0 → ZMod 2} (h : Sup k VQ ψ) :
    ∃ η > 0, ∀ l : List X, l.length = k → ∀ y0, y0 ∉ g '' VQ → (∀ y ∈ l, dist y y0 < η) →
      Sm η l → pf g ψ l = 0 := by
  obtain ⟨S, hS, hSV, ε, he, h⟩ := h
  obtain ⟨η₁, hη₁, hs⟩ := pf_small hc hi he
  obtain ⟨δ, hδ, hth⟩ := (hS.image hc).exists_thickening_subset_open hop (image_mono hSV)
  refine ⟨min η₁ δ, lt_min hη₁ hδ, fun l hl y0 hy0 hnear hsm => ?_⟩
  by_cases hr : ∀ y ∈ l, y ∈ range g
  · rw [pf_pos hr]
    apply h _ (by simp [hl]) (hs l (hsm.mono (min_le_left _ _)) hr)
    intro x hx hxS
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    apply hy0
    apply hth
    rw [Metric.mem_thickening_iff]
    refine ⟨y, ⟨_, hxS, invFun_eq (hr y hy)⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le (hnear y hy) (min_le_right _ _)
  · exact pf_neg hr

theorem pf_d {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {k : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) {ψ : List Q0 → ZMod 2} (h : Sup k VQ ψ) :
    SZ (k + 1) (d (pf g ψ) + pf g (d ψ)) := by
  obtain ⟨η, hη, hz⟩ := pf_zero_near hc hi hop h
  refine ⟨η, hη, fun l hl hsm => ?_⟩
  rw [Pi.add_apply]
  by_cases hr : ∀ y ∈ l, y ∈ range g
  · have e : d (pf g ψ) l = d (pb (invFun g) ψ) l := by
      apply d_congr
      intro l' hl' _
      exact pf_pos (fun y hy => hr y (hl'.subset hy))
    rw [e, d_pb, pf_pos hr]
    exact CharTwo.add_self_eq_zero _
  · rw [pf_neg hr, add_zero]
    have e : d (pf g ψ) l = d 0 l := by
      apply d_congr
      intro l' hl' hlen
      push Not at hr
      obtain ⟨y0, hy0, hy0r⟩ := hr
      exact hz l' (by omega) y0 (fun hm => hy0r (image_subset_range _ _ hm))
        (fun y hy => hsm y (hl'.subset hy) y0 hy0) (hsm.sublist hl')
    rw [e, d_zero]
    rfl

theorem pf_ZZ {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {q : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) {φ : List Q0 → ZMod 2} (h : φ ∈ ZZ q VQ) :
    pf g φ ∈ ZZ q (g '' VQ) := by
  refine ⟨pf_Sup hc hi h.1, ?_⟩
  have e : d (pf g φ) = (d (pf g φ) + pf g (d φ)) + pf g (d φ) := by
    linear_combination (-pf g (d φ)) * two_fun
  rw [e]
  exact (pf_d hc hi hop h.1).add (pf_SZ hc hi h.2)

theorem pf_BB {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {q : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) {φ : List Q0 → ZMod 2} (h : φ ∈ BB q VQ) :
    pf g φ ∈ BB q (g '' VQ) := by
  obtain ⟨ψ, h1, h2⟩ := h
  refine ⟨pf g ψ, pf_Sup hc hi h1, ?_⟩
  have e : pf g φ + d (pf g ψ) = pf g (φ + d ψ) + (d (pf g ψ) + pf g (d ψ)) := by
    rw [pf_add]
    linear_combination (-pf g (d ψ)) * two_fun
  rw [e]
  exact (pf_SZ hc hi h2).add (pf_d hc hi hop h1)

theorem pf_pb_SZ {g : Q0 → X} (hi : Injective g) {k : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) {ψ : List X → ZMod 2} (h : Sup k (g '' VQ) ψ) :
    SZ k (pf g (pb g ψ) + ψ) := by
  obtain ⟨S, hS, hSV, ε, he, h⟩ := h
  obtain ⟨δ, hδ, hth⟩ := hS.exists_thickening_subset_open hop hSV
  refine ⟨min ε δ, lt_min he hδ, fun l hl hsm => ?_⟩
  rw [Pi.add_apply]
  by_cases hr : ∀ y ∈ l, y ∈ range g
  · rw [pf_pos hr]
    have e : (l.map (invFun g)).map g = l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      apply List.map_congr_left
      intro y hy
      exact invFun_eq (hr y hy)
    show ψ ((l.map (invFun g)).map g) + ψ l = 0
    rw [e]
    exact CharTwo.add_self_eq_zero _
  · rw [pf_neg hr, zero_add]
    apply h l hl (hsm.mono (min_le_left _ _))
    intro y hy hyS
    push Not at hr
    obtain ⟨y0, hy0, hy0r⟩ := hr
    apply hy0r
    apply image_subset_range g VQ
    apply hth
    rw [Metric.mem_thickening_iff]
    exact ⟨y, hyS, lt_of_lt_of_le (hsm y0 hy0 y hy) (min_le_right _ _)⟩

omit [Nonempty Q0] in
theorem pb_cell_ZZ {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {q : ℕ} {VQ : Set Q0}
    {ψ : List X → ZMod 2} (h : ψ ∈ ZZ q (g '' VQ)) : pb g ψ ∈ ZZ q VQ :=
  pb_ZZ (CompactSpace.uniformContinuous_of_continuous hc)
    (supp_cond_of_compact hc (by rw [preimage_image_eq _ hi])) h

omit [Nonempty Q0] in
theorem pb_cell_BB {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {q : ℕ} {VQ : Set Q0}
    {ψ : List X → ZMod 2} (h : ψ ∈ BB q (g '' VQ)) : pb g ψ ∈ BB q VQ :=
  pb_BB (CompactSpace.uniformContinuous_of_continuous hc)
    (supp_cond_of_compact hc (by rw [preimage_image_eq _ hi])) h

theorem Triv.cell {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {q : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) (h : Triv q VQ) : Triv q (g '' VQ) := by
  intro z hz
  have h1 := pf_BB hc hi hop (h (pb_cell_ZZ hc hi hz))
  exact BB_congr h1 (pf_pb_SZ hi hop hz.1)

theorem Two.cell {g : Q0 → X} (hc : Continuous g) (hi : Injective g) {q : ℕ} {VQ : Set Q0}
    (hop : IsOpen (g '' VQ)) {e : List Q0 → ZMod 2} (h : Two q VQ e) :
    Two q (g '' VQ) (pf g e) := by
  refine ⟨pf_ZZ hc hi hop h.1, ?_, ?_⟩
  · intro hb
    have := pb_cell_BB hc hi hb
    rw [pb_pf hi] at this
    exact h.2.1 this
  · intro z hz
    rcases h.2.2 _ (pb_cell_ZZ hc hi hz) with h1 | h1
    · left
      exact BB_congr (pf_BB hc hi hop h1) (pf_pb_SZ hi hop hz.1)
    · right
      have h2 := pf_BB hc hi hop h1
      rw [pf_add] at h2
      have e' : z + pf g e = (pf g (pb g z) + pf g e) + (pf g (pb g z) + z) := by
        linear_combination (-pf g (pb g z)) * two_fun
      rw [e']
      exact add_mem h2 ((pf_pb_SZ hi hop hz.1).mem_BB _)

end Push

end OMA.P393090

/-! # Part 6 -/
namespace OMA.P393090

open Set Function


/-! ## Cells and boxes -/

/-- A fixed representative of the non-zero class of the open `n`-cube. -/
noncomputable def gen (n : ℕ) : List (Q n) → ZMod 2 := Classical.choose (cube_two n)

theorem gen_two (n : ℕ) : Two n (Vn n) (gen n) := Classical.choose_spec (cube_two n)

/-- A cell of `X`: an injective continuous map of the cube that sends the open cube onto an
open set. -/
structure IsCell {X : Type u} [TopologicalSpace X] {n : ℕ} (g : Q n → X) : Prop where
  cont : Continuous g
  inj : Injective g
  op : IsOpen (g '' Vn n)

section Boxes

variable {n : ℕ}

/-- The affine map of the cube onto the box with corners `a` and `b`. -/
noncomputable def aff (a b : Fin n → ℝ) (u : Q n) : Q n :=
  fun i => clamp (a i + (b i - a i) * (u i : ℝ))

/-- Its inverse, extended to the whole cube by clamping. -/
noncomputable def affInv (a b : Fin n → ℝ) (v : Q n) : Q n :=
  fun i => clamp (((v i : ℝ) - a i) / (b i - a i))

/-- The open box with corners `a` and `b`. -/
def Box (a b : Fin n → ℝ) : Set (Q n) := {u | ∀ i, a i < (u i : ℝ) ∧ (u i : ℝ) < b i}

/-- The corners describe a non-empty box inside the cube. -/
def Valid (a b : Fin n → ℝ) : Prop := ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1

/-- The corners lie in the cube. -/
def Wk (a b : Fin n → ℝ) : Prop := ∀ i, 0 ≤ a i ∧ b i ≤ 1

theorem clamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clamp x : ℝ) = x := by
  rw [coe_clamp, min_eq_right h1, max_eq_right h0]

theorem clamp_of_nonpos {x : ℝ} (h0 : x ≤ 0) : (clamp x : ℝ) = 0 := by
  rw [coe_clamp, min_eq_right (h0.trans zero_le_one), max_eq_left h0]

theorem clamp_of_one_le {x : ℝ} (h1 : 1 ≤ x) : (clamp x : ℝ) = 1 := by
  rw [coe_clamp, min_eq_left h1, max_eq_right zero_le_one]

theorem aff_coe {a b : Fin n → ℝ} (hab : Valid a b) (u : Q n) (i : Fin n) :
    ((aff a b u i : unitInterval) : ℝ) = a i + (b i - a i) * (u i : ℝ) := by
  obtain ⟨h0, hlt, h1⟩ := hab i
  have hu := (u i).2
  apply clamp_of_mem
  · nlinarith [hu.1]
  · nlinarith [hu.2]

theorem cont_aff (a b : Fin n → ℝ) : Continuous (aff a b) :=
  continuous_pi fun i => continuous_clamp.comp (by fun_prop)

theorem cont_affInv (a b : Fin n → ℝ) : Continuous (affInv a b) :=
  continuous_pi fun i => continuous_clamp.comp (by fun_prop)

theorem affInv_aff {a b : Fin n → ℝ} (hab : Valid a b) (u : Q n) : affInv a b (aff a b u) = u := by
  funext i
  obtain ⟨h0, hlt, h1⟩ := hab i
  have hne : b i - a i ≠ 0 := by linarith
  have e : ((aff a b u i : unitInterval) : ℝ) - a i = (u i : ℝ) * (b i - a i) := by
    rw [aff_coe hab]; ring
  show clamp ((((aff a b u i : unitInterval) : ℝ) - a i) / (b i - a i)) = u i
  rw [e, mul_div_assoc, div_self hne, mul_one, clamp_coe]

theorem aff_affInv {a b : Fin n → ℝ} (hab : Valid a b) {v : Q n}
    (hv : ∀ i, a i ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ b i) : aff a b (affInv a b v) = v := by
  funext i
  obtain ⟨h0, hlt, h1⟩ := hab i
  have hpos : 0 < b i - a i := by linarith
  apply Subtype.ext
  rw [aff_coe hab]
  have e : ((affInv a b v i : unitInterval) : ℝ) = ((v i : ℝ) - a i) / (b i - a i) := by
    apply clamp_of_mem
    · exact div_nonneg (by linarith [(hv i).1]) hpos.le
    · rw [div_le_one hpos]; linarith [(hv i).2]
  rw [e]
  field_simp
  ring

theorem aff_inj {a b : Fin n → ℝ} (hab : Valid a b) : Injective (aff a b) :=
  LeftInverse.injective (affInv_aff hab)

theorem aff_image {a b : Fin n → ℝ} (hab : Valid a b) : aff a b '' Vn n = Box a b := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    obtain ⟨h0, hlt, h1⟩ := hab i
    rw [aff_coe hab]
    have := hu i
    constructor <;> nlinarith [this.1, this.2]
  · intro hv
    refine ⟨affInv a b v, fun i => ?_, aff_affInv hab fun i => ⟨(hv i).1.le, (hv i).2.le⟩⟩
    obtain ⟨h0, hlt, h1⟩ := hab i
    have hpos : 0 < b i - a i := by linarith
    have e : ((affInv a b v i : unitInterval) : ℝ) = ((v i : ℝ) - a i) / (b i - a i) := by
      apply clamp_of_mem
      · exact div_nonneg (by linarith [(hv i).1]) hpos.le
      · rw [div_le_one hpos]; linarith [(hv i).2]
    rw [e]
    constructor
    · exact div_pos (by linarith [(hv i).1]) hpos
    · rw [div_lt_one hpos]; linarith [(hv i).2]

theorem isOpen_Box (a b : Fin n → ℝ) : IsOpen (Box a b) := by
  have : Box a b = ⋂ i, {u : Q n | a i < (u i : ℝ) ∧ (u i : ℝ) < b i} := by
    ext u
    simp [Box]
  rw [this]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous fun u : Q n => (u i : ℝ) := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem aff_cell {a b : Fin n → ℝ} (hab : Valid a b) : IsCell (aff a b) :=
  ⟨cont_aff a b, aff_inj hab, by rw [aff_image hab]; exact isOpen_Box a b⟩

theorem Box_sub_Vn {a b : Fin n → ℝ} (hw : Wk a b) : Box a b ⊆ Vn n := fun u hu i =>
  ⟨lt_of_le_of_lt (hw i).1 (hu i).1, lt_of_lt_of_le (hu i).2 (hw i).2⟩

/-- Every point of an open subset of the open cube lies in a small box inside that subset. -/
theorem small_box {Ω : Set (Q n)} (hΩ : IsOpen Ω) (hΩV : Ω ⊆ Vn n) {u : Q n} (hu : u ∈ Ω) :
    ∃ a b, Valid a b ∧ u ∈ Box a b ∧ Box a b ⊆ Ω := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ u hu
  have huV := hΩV hu
  refine ⟨fun i => max 0 ((u i : ℝ) - ρ), fun i => min 1 ((u i : ℝ) + ρ), fun i => ?_, fun i => ?_,
    fun v hv => ?_⟩
  · obtain ⟨h0, h1⟩ := huV i
    refine ⟨le_max_left _ _, ?_, min_le_left _ _⟩
    exact lt_min (max_lt one_pos (by linarith)) (max_lt (by linarith) (by linarith))
  · obtain ⟨h0, h1⟩ := huV i
    exact ⟨max_lt h0 (by linarith), lt_min h1 (by linarith)⟩
  · apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hρ]
    intro i
    obtain ⟨h1, h2⟩ := hv i
    have h1' : (u i : ℝ) - ρ < v i := lt_of_le_of_lt (le_max_right _ _) h1
    have h2' : (v i : ℝ) < u i + ρ := lt_of_lt_of_le h2 (min_le_right _ _)
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ### A sub-box carries the same class as the cube -/

/-- The homotopy from the identity to `affInv`. -/
noncomputable def rmap (a b : Fin n → ℝ) (s : ℝ) (x : Q n) : Q n :=
  fun i => clamp ((1 - s) * (x i : ℝ) + s * (((x i : ℝ) - a i) / (b i - a i)))

theorem cont_rmap (a b : Fin n → ℝ) : Continuous fun p : ℝ × Q n => rmap a b p.1 p.2 :=
  continuous_pi fun i => continuous_clamp.comp (by fun_prop)

theorem rmap_zero (a b : Fin n → ℝ) : rmap a b 0 = id := by
  funext x i
  simp [rmap, clamp_coe]

theorem rmap_one (a b : Fin n → ℝ) : rmap a b 1 = affInv a b := by
  funext x i
  simp [rmap, affInv]

theorem rmap_Vn {a b : Fin n → ℝ} (hab : Valid a b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {x : Q n}
    (h : rmap a b t x ∈ Vn n) : x ∈ Vn n := by
  intro i
  obtain ⟨h0, hlt, h1⟩ := hab i
  have hpos : 0 < b i - a i := by linarith
  have hx := (x i).2
  have hi := h i
  by_contra hcon
  rw [not_and_or, not_lt, not_lt] at hcon
  rcases hcon with hc | hc
  · have e : (x i : ℝ) = 0 := le_antisymm hc hx.1
    have : ((rmap a b t x i : unitInterval) : ℝ) = 0 := by
      apply clamp_of_nonpos
      rw [e]
      have : (0 - a i) / (b i - a i) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      nlinarith [ht.1, ht.2]
    linarith [hi.1]
  · have e : (x i : ℝ) = 1 := le_antisymm hx.2 hc
    have : ((rmap a b t x i : unitInterval) : ℝ) = 1 := by
      apply clamp_of_one_le
      rw [e]
      have : 1 ≤ (1 - a i) / (b i - a i) := by
        rw [le_div_iff₀ hpos]; linarith
      nlinarith [ht.1, ht.2]
    linarith [hi.2]

theorem affInv_not_Vn {a b : Fin n → ℝ} (hab : Valid a b) {y : Q n}
    (hy : y ∉ range (aff a b)) : affInv a b y ∉ Vn n := by
  intro h
  apply hy
  refine ⟨affInv a b y, aff_affInv hab fun i => ?_⟩
  obtain ⟨h0, hlt, h1⟩ := hab i
  have hpos : 0 < b i - a i := by linarith
  have hi := h i
  by_contra hcon
  rw [not_and_or, not_le, not_le] at hcon
  rcases hcon with hc | hc
  · have : ((affInv a b y i : unitInterval) : ℝ) = 0 := by
      apply clamp_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    linarith [hi.1]
  · have : ((affInv a b y i : unitInterval) : ℝ) = 1 := by
      apply clamp_of_one_le
      rw [le_div_iff₀ hpos]; linarith
    linarith [hi.2]

theorem sub_box (n : ℕ) {a b : Fin n → ℝ} (hab : Valid a b) :
    pf (aff a b) (gen n) + gen n ∈ BB n (Vn n) := by
  have h1 := homotopy' (H := rmap a b) (cont_rmap a b) (VX := Vn n) (VY := Vn n)
    (fun t ht x hx => rmap_Vn hab ht hx) (gen_two n).1
  rw [rmap_zero, rmap_one, pb_id] at h1
  have h2 : SZ (n + 1) (pb (affInv a b) (gen n) + pf (aff a b) (gen n)) := by
    obtain ⟨S, hS, hSV, ε, he, hgen⟩ := (gen_two n).1.1
    obtain ⟨δ, hδ, hth⟩ := hS.exists_thickening_subset_open (isOpen_Vn n) hSV
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (cont_affInv a b)) (min ε δ) (lt_min he hδ)
    refine ⟨η, hη, fun l hl hsm => ?_⟩
    rw [Pi.add_apply]
    by_cases hr : ∀ y ∈ l, y ∈ range (aff a b)
    · rw [pf_pos hr]
      have e : l.map (affInv a b) = l.map (invFun (aff a b)) := by
        apply List.map_congr_left
        intro y hy
        obtain ⟨u, rfl⟩ := hr y hy
        rw [affInv_aff hab, leftInverse_invFun (aff_inj hab) u]
      show gen n (l.map (affInv a b)) + _ = 0
      rw [e]
      exact CharTwo.add_self_eq_zero _
    · rw [pf_neg hr, add_zero]
      push Not at hr
      obtain ⟨y0, hy0, hy0r⟩ := hr
      have hsm' : Sm (min ε δ) (l.map (affInv a b)) := hsm.map fun x x' hxx => hu hxx
      apply hgen _ (by simp [hl]) (hsm'.mono (min_le_left _ _))
      intro x hx hxS
      apply affInv_not_Vn hab hy0r
      apply hth
      rw [Metric.mem_thickening_iff]
      exact ⟨x, hxS, lt_of_lt_of_le (hsm' _ (List.mem_map.2 ⟨y0, hy0, rfl⟩) x hx) (min_le_right _ _)⟩
  have e : pf (aff a b) (gen n) + gen n
      = (pb (affInv a b) (gen n) + gen n) + (pb (affInv a b) (gen n) + pf (aff a b) (gen n)) := by
    linear_combination (-pb (affInv a b) (gen n)) * two_fun
  rw [e]
  exact add_mem h1 (h2.mem_BB _)

end Boxes

/-! ### Sub-cells -/

section SubCell

variable {X : Type u} [MetricSpace X] {n : ℕ}

theorem cell_image_open {g : Q n → X} (hg : IsCell g) {W : Set (Q n)} (hW : IsOpen W)
    (hWV : W ⊆ Vn n) : IsOpen (g '' W) := by
  have hemb := (hg.cont.isClosedEmbedding hg.inj).isEmbedding
  obtain ⟨O, hO, rfl⟩ := hemb.isInducing.isOpen_iff.1 hW
  have e : g '' (g ⁻¹' O) = O ∩ g '' Vn n := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u, hWV hu, rfl⟩
    · rintro ⟨hy, u, -, rfl⟩
      exact ⟨u, hy, rfl⟩
  rw [e]
  exact hO.inter hg.op

theorem sub_cell {g : Q n → X} (hg : IsCell g) {a b : Fin n → ℝ} (hab : Valid a b) :
    IsCell (g ∘ aff a b) ∧ (g ∘ aff a b) '' Vn n = g '' Box a b ∧
      pf (g ∘ aff a b) (gen n) + pf g (gen n) ∈ BB n (g '' Vn n) := by
  have him : (g ∘ aff a b) '' Vn n = g '' Box a b := by
    rw [image_comp, aff_image hab]
  refine ⟨⟨hg.cont.comp (cont_aff a b), hg.inj.comp (aff_inj hab), ?_⟩, him, ?_⟩
  · rw [him]
    exact cell_image_open hg (isOpen_Box a b) (Box_sub_Vn fun i => ⟨(hab i).1, (hab i).2.2⟩)
  · rw [pf_comp hg.inj (aff_inj hab), ← pf_add]
    exact pf_BB hg.cont hg.inj hg.op (sub_box n hab)

end SubCell

end OMA.P393090

/-! # Part 7 -/
namespace OMA.P393090

open Set Function


/-! ## Finite unions of boxes -/

section Unions

variable {n : ℕ}

theorem triv_empty {X : Type u} [MetricSpace X] (q : ℕ) : Triv q (∅ : Set X) := by
  rintro z ⟨⟨S, -, hS, ε, he, h⟩, -⟩
  refine SZ.mem_BB ⟨ε, he, fun l hl hsm => h l hl hsm fun x _ hx => ?_⟩ _
  exact hS hx

/-- The union of a list of boxes. -/
def Ub (L : List ((Fin n → ℝ) × (Fin n → ℝ))) : Set (Q n) := {u | ∃ p ∈ L, u ∈ Box p.1 p.2}

theorem Ub_nil : Ub ([] : List ((Fin n → ℝ) × (Fin n → ℝ))) = ∅ := by
  ext u
  simp [Ub]

theorem Ub_cons (p : (Fin n → ℝ) × (Fin n → ℝ)) (L : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    Ub (p :: L) = Box p.1 p.2 ∪ Ub L := by
  ext u
  simp [Ub]

theorem isOpen_Ub (L : List ((Fin n → ℝ) × (Fin n → ℝ))) : IsOpen (Ub L) := by
  induction L with
  | nil => rw [Ub_nil]; exact isOpen_empty
  | cons p L ih => rw [Ub_cons]; exact (isOpen_Box _ _).union ih

/-- Intersecting with a box. -/
def cut (a b : Fin n → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => max (a i) (p.1 i), fun i => min (b i) (p.2 i))

theorem Box_inter (a b : Fin n → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    Box a b ∩ Box p.1 p.2 = Box (cut a b p).1 (cut a b p).2 := by
  ext u
  simp only [Box, cut, mem_inter_iff, mem_ofPred_eq, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨⟨(h1 i).1, (h2 i).1⟩, (h1 i).2, (h2 i).2⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

theorem Box_inter_Ub (a b : Fin n → ℝ) (L : List ((Fin n → ℝ) × (Fin n → ℝ))) :
    Box a b ∩ Ub L = Ub (L.map (cut a b)) := by
  induction L with
  | nil => simp [Ub_nil]
  | cons p L ih => rw [Ub_cons, inter_union_distrib_left, ih, Box_inter, List.map_cons, Ub_cons]

theorem Wk_cut {a b : Fin n → ℝ} (hw : Wk a b) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    Wk (cut a b p).1 (cut a b p).2 := fun i =>
  ⟨le_max_of_le_left (hw i).1, min_le_of_left_le (hw i).2⟩

theorem box_triv {a b : Fin n → ℝ} (hw : Wk a b) {q : ℕ} (hq : n < q) : Triv q (Box a b) := by
  by_cases hnd : ∀ i, a i < b i
  · have hab : Valid a b := fun i => ⟨(hw i).1, hnd i, (hw i).2⟩
    have := (cube_triv n q hq).cell (cont_aff a b) (aff_inj hab)
      (by rw [aff_image hab]; exact isOpen_Box a b)
    rw [aff_image hab] at this
    exact this
  · have e : Box a b = ∅ := by
      ext u
      simp only [Box, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hnd
      intro i
      exact (h i).1.trans (h i).2
    rw [e]
    exact triv_empty q

theorem ub_triv : ∀ k : ℕ, ∀ L : List ((Fin n → ℝ) × (Fin n → ℝ)), L.length = k →
    (∀ p ∈ L, Wk p.1 p.2) → ∀ q : ℕ, n < q → Triv q (Ub L) := by
  intro k
  induction k with
  | zero =>
    intro L hL _ q _
    rw [List.length_eq_zero_iff.1 hL, Ub_nil]
    exact triv_empty q
  | succ k ih =>
    intro L hL hw q hq z hz
    cases L with
    | nil => simp at hL
    | cons p L =>
      rw [Ub_cons] at hz ⊢
      have hwp := hw p (by simp)
      have hwL : ∀ p' ∈ L, Wk p'.1 p'.2 := fun p' hp' => hw p' (by simp [hp'])
      have hlen : L.length = k := by simpa using hL
      have htriv : Triv (q + 1) (Box p.1 p.2 ∩ Ub L) := by
        rw [Box_inter_Ub]
        apply ih _ (by simp [hlen]) _ (q + 1) (by omega)
        intro p' hp'
        obtain ⟨p'', -, rfl⟩ := List.mem_map.1 hp'
        exact Wk_cut hwp p''
      obtain ⟨a, ha, b, hb, rfl⟩ := mv_right (isOpen_Box _ _) (isOpen_Ub L) hz htriv
      exact add_mem (BB_mono subset_union_left (box_triv hwp hq ha))
        (BB_mono subset_union_right (ih L hlen hwL q hq hb))

/-- A top-degree class of a finite union of boxes is a sum of classes of cells. -/
theorem ub_gen : ∀ L : List ((Fin n → ℝ) × (Fin n → ℝ)), (∀ p ∈ L, Wk p.1 p.2) →
    ∀ z ∈ ZZ n (Ub L), ∃ J : List (Q n → Q n), (∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ Ub L) ∧
      z + (J.map fun h => pf h (gen n)).sum ∈ BB n (Ub L) := by
  intro L
  induction L with
  | nil =>
    intro _ z hz
    refine ⟨[], by simp, ?_⟩
    rw [Ub_nil] at hz ⊢
    simpa using triv_empty n hz
  | cons p L ih =>
    intro hw z hz
    rw [Ub_cons] at hz ⊢
    have hwp := hw p (by simp)
    have hwL : ∀ p' ∈ L, Wk p'.1 p'.2 := fun p' hp' => hw p' (by simp [hp'])
    have htriv : Triv (n + 1) (Box p.1 p.2 ∩ Ub L) := by
      rw [Box_inter_Ub]
      apply ub_triv _ _ rfl _ (n + 1) (by omega)
      intro p' hp'
      obtain ⟨p'', -, rfl⟩ := List.mem_map.1 hp'
      exact Wk_cut hwp p''
    obtain ⟨a, ha, b, hb, rfl⟩ := mv_right (isOpen_Box _ _) (isOpen_Ub L) hz htriv
    obtain ⟨J, hJ, hJb⟩ := ih hwL b hb
    have hJ' : ∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ Box p.1 p.2 ∪ Ub L := fun h hh =>
      ⟨(hJ h hh).1, (hJ h hh).2.trans subset_union_right⟩
    have hJb' := BB_mono (subset_union_right (s := Box p.1 p.2)) hJb
    have key : a ∈ BB n (Box p.1 p.2) ∨ ∃ hab : Valid p.1 p.2,
        a + pf (aff p.1 p.2) (gen n) ∈ BB n (Box p.1 p.2) := by
      by_cases hnd : ∀ i, p.1 i < p.2 i
      · have hab : Valid p.1 p.2 := fun i => ⟨(hwp i).1, hnd i, (hwp i).2⟩
        have h2 := (gen_two n).cell (cont_aff p.1 p.2) (aff_inj hab)
          (by rw [aff_image hab]; exact isOpen_Box _ _)
        rw [aff_image hab] at h2
        rcases h2.2.2 a ha with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hab, h⟩
      · left
        have e : Box p.1 p.2 = ∅ := by
          ext u
          simp only [Box, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h
          apply hnd
          intro i
          exact (h i).1.trans (h i).2
        rw [e] at ha ⊢
        exact triv_empty n ha
    rcases key with h | ⟨hab, h⟩
    · refine ⟨J, hJ', ?_⟩
      rw [add_assoc]
      exact add_mem (BB_mono subset_union_left h) hJb'
    · refine ⟨aff p.1 p.2 :: J, ?_, ?_⟩
      · intro h' hh'
        rcases List.mem_cons.1 hh' with rfl | hh'
        · exact ⟨aff_cell hab, by rw [aff_image hab]; exact subset_union_left⟩
        · exact hJ' h' hh'
      · rw [List.map_cons, List.sum_cons]
        have e : a + b + (pf (aff p.1 p.2) (gen n) + (J.map fun h => pf h (gen n)).sum)
            = (a + pf (aff p.1 p.2) (gen n)) + (b + (J.map fun h => pf h (gen n)).sum) := by abel
        rw [e]
        exact add_mem (BB_mono subset_union_left h) hJb'

/-- A top-degree class of an open subset of the open cube is a sum of classes of cells. -/
theorem gen_open {Ω : Set (Q n)} (hΩ : IsOpen Ω) (hΩV : Ω ⊆ Vn n) {z : List (Q n) → ZMod 2}
    (hz : z ∈ ZZ n Ω) : ∃ J : List (Q n → Q n), (∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ Ω) ∧
      z + (J.map fun h => pf h (gen n)).sum ∈ BB n Ω := by
  obtain ⟨⟨S, hS, hSΩ, ε, he, hz1⟩, hz2⟩ := hz
  have hbox : ∀ x ∈ S, ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
      Valid p.1 p.2 ∧ x ∈ Box p.1 p.2 ∧ Box p.1 p.2 ⊆ Ω := by
    intro x hx
    obtain ⟨a, b, h1, h2, h3⟩ := small_box hΩ hΩV (hSΩ hx)
    exact ⟨(a, b), h1, h2, h3⟩
  choose! P hP1 hP2 hP3 using hbox
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover (fun x => Box (P x).1 (P x).2)
    (fun x hx => (isOpen_Box _ _).mem_nhds (hP2 x hx))
  set L := t.toList.map P with hL
  have hSL : S ⊆ Ub L := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨P y, List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩, hxy⟩
  have hLΩ : Ub L ⊆ Ω := by
    rintro u ⟨p, hp, hu⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    exact hP3 y (htS y (Finset.mem_toList.1 hy)) hu
  have hw : ∀ p ∈ L, Wk p.1 p.2 := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
    have := hP1 y (htS y (Finset.mem_toList.1 hy))
    exact fun i => ⟨(this i).1, (this i).2.2⟩
  obtain ⟨J, hJ, hJz⟩ := ub_gen L hw z ⟨⟨S, hS, hSL, ε, he, hz1⟩, hz2⟩
  exact ⟨J, fun h hh => ⟨(hJ h hh).1, (hJ h hh).2.trans hLΩ⟩, BB_mono hLΩ hJz⟩

end Unions

/-! ## Two cells, one inside the other, carry the same class -/

section CellTrick

variable {X : Type u} [MetricSpace X] {n : ℕ}

theorem Vn_nonempty (n : ℕ) : (Vn n).Nonempty :=
  ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, fun _ => ⟨by norm_num, by norm_num⟩⟩

theorem cell_trick {g g' : Q n → X} (hg : IsCell g) (hg' : IsCell g')
    (hsub : g' '' Vn n ⊆ g '' Vn n) : pf g' (gen n) + pf g (gen n) ∈ BB n (g '' Vn n) := by
  set Ω : Set (Q n) := g ⁻¹' (g' '' Vn n) with hΩdef
  have hΩ : IsOpen Ω := hg'.op.preimage hg.cont
  have hΩV : Ω ⊆ Vn n := by
    intro u hu
    obtain ⟨u', hu', e⟩ := hsub hu
    rw [← hg.inj e]
    exact hu'
  have hgΩ : g '' Ω = g' '' Vn n := by
    rw [hΩdef, image_preimage_eq_of_subset]
    exact hsub.trans (image_subset_range _ _)
  -- the class of `g'`, seen in the coordinates of `g`
  have hε : pb g (pf g' (gen n)) ∈ ZZ n Ω := by
    have h1 := pf_ZZ hg'.cont hg'.inj hg'.op (gen_two n).1
    rw [← hgΩ] at h1
    exact pb_cell_ZZ hg.cont hg.inj h1
  -- the operator `pb g ∘ pf g'` sends coboundaries of the open cube to coboundaries of `Ω`
  have hT : ∀ φ, φ ∈ BB n (Vn n) → pb g (pf g' φ) ∈ BB n Ω := by
    intro φ hφ
    have h1 := pf_BB hg'.cont hg'.inj hg'.op hφ
    rw [← hgΩ] at h1
    exact pb_cell_BB hg.cont hg.inj h1
  have hnot : pb g (pf g' (gen n)) ∉ BB n (Vn n) := by
    intro hcon
    -- a small box inside `Ω`
    obtain ⟨u1, hu1⟩ := Vn_nonempty n
    obtain ⟨u0, -, hu0⟩ := hsub ⟨u1, hu1, rfl⟩
    have hu0Ω : u0 ∈ Ω := by
      show g u0 ∈ g' '' Vn n
      rw [hu0]
      exact ⟨u1, hu1, rfl⟩
    obtain ⟨a, b, hab, -, hboxΩ⟩ := small_box hΩ hΩV hu0Ω
    have hA := aff_cell hab
    have hβ : pf (aff a b) (gen n) ∈ ZZ n (Box a b) := by
      have := pf_ZZ hA.cont hA.inj hA.op (gen_two n).1
      rw [aff_image hab] at this
      exact this
    have hβnot : pf (aff a b) (gen n) ∉ BB n (Vn n) := fun h =>
      (gen_two n).2.1 (BB_cancel (sub_box n hab) h)
    -- the class of the small box, moved into the coordinates of `g'`
    have hgβ : IsOpen (g '' Box a b) := cell_image_open hg (isOpen_Box a b) (hboxΩ.trans hΩV)
    have hgβsub : g '' Box a b ⊆ g' '' Vn n := by
      rw [← hgΩ]
      exact image_mono hboxΩ
    have h1 : pf g (pf (aff a b) (gen n)) ∈ ZZ n (g '' Box a b) := pf_ZZ hg.cont hg.inj hgβ hβ
    have h2 : pb g' (pf g (pf (aff a b) (gen n))) ∈ ZZ n (Vn n) :=
      pb_cell_ZZ hg'.cont hg'.inj (ZZ_mono hgβsub h1)
    -- applying the operator to it gives back the class of the small box
    have h3 : SZ (n + 1) (pb g (pf g' (pb g' (pf g (pf (aff a b) (gen n)))))
        + pf (aff a b) (gen n)) := by
      have h4 := pf_pb_SZ hg'.inj hg'.op (h1.1.mono hgβsub)
      have h5 := pb_SZ (CompactSpace.uniformContinuous_of_continuous hg.cont) h4
      rw [pb_add, pb_pf hg.inj] at h5
      exact h5
    rcases (gen_two n).2.2 _ h2 with h6 | h6
    · have h7 := hT _ h6
      exact hβnot (BB_mono hΩV (BB_congr h7 h3))
    · have h7 := hT _ h6
      rw [pf_add, pb_add] at h7
      have h8 := BB_mono hΩV (add_mem h7 (h3.mem_BB Ω))
      have e : pb g (pf g' (pb g' (pf g (pf (aff a b) (gen n))))) + pb g (pf g' (gen n))
          + (pb g (pf g' (pb g' (pf g (pf (aff a b) (gen n))))) + pf (aff a b) (gen n))
          = pb g (pf g' (gen n)) + pf (aff a b) (gen n) := by
        linear_combination (pb g (pf g' (pb g' (pf g (pf (aff a b) (gen n)))))) * two_fun
      rw [e] at h8
      exact hβnot (BB_cancel h8 hcon)
  have h9 := (gen_two n).unique (ZZ_mono hΩV hε) hnot
  have h10 := pf_BB hg.cont hg.inj hg.op h9
  rw [pf_add] at h10
  have h11 : SZ (n + 1) (pf g (pb g (pf g' (gen n))) + pf g' (gen n)) :=
    pf_pb_SZ hg.inj hg.op ((pf_Sup hg'.cont hg'.inj (gen_two n).1.1).mono hsub)
  have e : pf g' (gen n) + pf g (gen n) = (pf g (pb g (pf g' (gen n))) + pf g (gen n))
      + (pf g (pb g (pf g' (gen n))) + pf g' (gen n)) := by
    linear_combination (-pf g (pb g (pf g' (gen n)))) * two_fun
  rw [e]
  exact add_mem h10 (h11.mem_BB _)

end CellTrick

end OMA.P393090

/-! # Part 8 -/
namespace OMA.P393090

open Set Function


/-! ## Parity of the number of cells in a boundary -/

section Parity

variable {X : Type u} [MetricSpace X] {n : ℕ}

/-- The sum of the classes of a list of cells. -/
noncomputable def csum (J : List (Q n → X)) : List X → ZMod 2 :=
  (J.map fun h => pf h (gen n)).sum

theorem csum_nil : csum ([] : List (Q n → X)) = 0 := rfl

theorem csum_cons (h : Q n → X) (J : List (Q n → X)) :
    csum (h :: J) = pf h (gen n) + csum J := by
  simp [csum]

theorem csum_append (J J' : List (Q n → X)) : csum (J ++ J') = csum J + csum J' := by
  simp [csum]

theorem cell_ZZ {h : Q n → X} (hh : IsCell h) : pf h (gen n) ∈ ZZ n (h '' Vn n) :=
  pf_ZZ hh.cont hh.inj hh.op (gen_two n).1

theorem csum_ZZ {V : Set X} : ∀ J : List (Q n → X), (∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ V) →
    csum J ∈ ZZ n V := by
  intro J
  induction J with
  | nil => intro _; rw [csum_nil]; exact zero_mem _
  | cons h J ih =>
    intro hJ
    rw [csum_cons]
    exact add_mem (ZZ_mono (hJ h (by simp)).2 (cell_ZZ (hJ h (by simp)).1))
      (ih fun h' hh' => hJ h' (by simp [hh']))

/-- Every boundary that is a sum of classes of cells inside `V` has an even number of terms. -/
def Par (n : ℕ) (V : Set X) : Prop :=
  ∀ J : List (Q n → X), (∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ V) → csum J ∈ BB n V → Even J.length

theorem Par_empty : Par n (∅ : Set X) := by
  intro J hJ _
  cases J with
  | nil => exact ⟨0, rfl⟩
  | cons h J =>
    exfalso
    obtain ⟨u, hu⟩ := Vn_nonempty n
    exact (hJ h (by simp)).2 ⟨u, hu, rfl⟩

theorem cell_count {g : Q n → X} (hg : IsCell g) : ∀ J : List (Q n → X),
    (∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ g '' Vn n) →
    (Even J.length → csum J ∈ BB n (g '' Vn n)) ∧
    (¬ Even J.length → csum J + pf g (gen n) ∈ BB n (g '' Vn n)) := by
  intro J
  induction J with
  | nil =>
    intro _
    refine ⟨fun _ => by rw [csum_nil]; exact zero_mem _, fun h => ?_⟩
    exact absurd ⟨0, rfl⟩ h
  | cons h J ih =>
    intro hJ
    have hh := hJ h (by simp)
    have ht := cell_trick hg hh.1 hh.2
    obtain ⟨ih1, ih2⟩ := ih fun h' hh' => hJ h' (by simp [hh'])
    rw [csum_cons, List.length_cons]
    constructor
    · intro he
      have hodd : ¬ Even J.length := by
        intro h2
        rw [Nat.even_add_one] at he
        exact he h2
      have e : pf h (gen n) + csum J = (pf h (gen n) + pf g (gen n))
          + (csum J + pf g (gen n)) := by
        linear_combination (-pf g (gen n)) * two_fun
      rw [e]
      exact add_mem ht (ih2 hodd)
    · intro he
      have hev : Even J.length := by
        by_contra h2
        exact he (Nat.even_add_one.2 h2)
      have e : pf h (gen n) + csum J + pf g (gen n) = (pf h (gen n) + pf g (gen n))
          + csum J := by abel
      rw [e]
      exact add_mem ht (ih1 hev)

theorem Par_cell {g : Q n → X} (hg : IsCell g) : Par n (g '' Vn n) := by
  intro J hJ hs
  by_contra hodd
  have h1 := (cell_count hg J hJ).2 hodd
  have h2 := BB_cancel h1 hs
  have h3 := pb_cell_BB hg.cont hg.inj h2
  rw [pb_pf hg.inj] at h3
  exact (gen_two n).2.1 h3

theorem cell_comp {g : Q n → X} (hg : IsCell g) {h : Q n → Q n} (hh : IsCell h)
    (hsub : h '' Vn n ⊆ Vn n) : IsCell (g ∘ h) :=
  ⟨hg.cont.comp hh.cont, hg.inj.comp hh.inj, by
    rw [image_comp]; exact cell_image_open hg hh.op hsub⟩

theorem shrink {h : Q n → X} (hh : IsCell h) {W : Set X} (hW : IsOpen W) {u : Q n}
    (hu : u ∈ Vn n) (huW : h u ∈ W) : ∃ h' : Q n → X, IsCell h' ∧ h' '' Vn n ⊆ W ∧
      h' '' Vn n ⊆ h '' Vn n ∧ pf h' (gen n) + pf h (gen n) ∈ BB n (h '' Vn n) := by
  have hΩ : IsOpen (h ⁻¹' W ∩ Vn n) := (hW.preimage hh.cont).inter (isOpen_Vn n)
  obtain ⟨a, b, hab, -, hbox⟩ := small_box hΩ inter_subset_right ⟨huW, hu⟩
  obtain ⟨h1, h2, h3⟩ := sub_cell hh hab
  refine ⟨h ∘ aff a b, h1, ?_, ?_, h3⟩
  · rw [h2]
    rintro _ ⟨v, hv, rfl⟩
    exact (hbox hv).1
  · rw [h2]
    exact image_mono fun v hv => (hbox hv).2

theorem refine_cells {V : Set X} (hV : IsOpen V) {g : Q n → X} (hg : IsCell g) :
    ∀ J : List (Q n → X), (∀ h ∈ J, IsCell h ∧ h '' Vn n ⊆ V ∪ g '' Vn n) →
    ∃ J1 J2 : List (Q n → X), (∀ h ∈ J1, IsCell h ∧ h '' Vn n ⊆ V) ∧
      (∀ h ∈ J2, IsCell h ∧ h '' Vn n ⊆ g '' Vn n) ∧ J1.length + J2.length = J.length ∧
      csum J + (csum J1 + csum J2) ∈ BB n (V ∪ g '' Vn n) := by
  intro J
  induction J with
  | nil =>
    intro _
    refine ⟨[], [], by simp, by simp, rfl, ?_⟩
    simp only [csum_nil, add_zero]
    exact zero_mem _
  | cons h J ih =>
    intro hJ
    have hh := hJ h (by simp)
    obtain ⟨J1, J2, h1, h2, hlen, hs⟩ := ih fun h' hh' => hJ h' (by simp [hh'])
    obtain ⟨u, hu⟩ := Vn_nonempty n
    rcases hh.2 ⟨u, hu, rfl⟩ with hc | hc
    · obtain ⟨h', c1, c2, c3, c4⟩ := shrink hh.1 hV hu hc
      refine ⟨h' :: J1, J2, ?_, h2, by simp only [List.length_cons]; omega, ?_⟩
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨c1, c2⟩
        · exact h1 k hk
      · rw [csum_cons, csum_cons]
        have e : pf h (gen n) + csum J + (pf h' (gen n) + csum J1 + csum J2)
            = (pf h' (gen n) + pf h (gen n)) + (csum J + (csum J1 + csum J2)) := by abel
        rw [e]
        exact add_mem (BB_mono hh.2 c4) hs
    · obtain ⟨h', c1, c2, c3, c4⟩ := shrink hh.1 hg.op hu hc
      refine ⟨J1, h' :: J2, h1, ?_, by simp only [List.length_cons]; omega, ?_⟩
      · intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨c1, c2⟩
        · exact h2 k hk
      · rw [csum_cons, csum_cons]
        have e : pf h (gen n) + csum J + (csum J1 + (pf h' (gen n) + csum J2))
            = (pf h' (gen n) + pf h (gen n)) + (csum J + (csum J1 + csum J2)) := by abel
        rw [e]
        exact add_mem (BB_mono hh.2 c4) hs

theorem csum_push {g : Q n → X} (hg : Injective g) : ∀ J : List (Q n → Q n),
    (∀ h ∈ J, Injective h) →
    csum (J.map fun h => g ∘ h) = pf g (J.map fun h => pf h (gen n)).sum := by
  intro J
  induction J with
  | nil => intro _; simp [csum, pf_zero]
  | cons h J ih =>
    intro hJ
    rw [List.map_cons, csum_cons, List.map_cons, List.sum_cons, pf_add,
      ih fun h' hh' => hJ h' (by simp [hh']), pf_comp hg (hJ h (by simp))]

variable [CompactSpace X]

theorem Par_union {V : Set X} (hV : IsOpen V) (hP : Par n V) {g : Q n → X} (hg : IsCell g) :
    Par n (V ∪ g '' Vn n) := by
  intro J hJ hs
  obtain ⟨J1, J2, h1, h2, hlen, hsum⟩ := refine_cells hV hg J hJ
  have hab := BB_cancel hsum hs
  obtain ⟨z, hz, hz1, hz2⟩ := mv_mid hV hg.op (csum_ZZ J1 h1) (csum_ZZ J2 h2) hab
  have hΩ : IsOpen (g ⁻¹' V ∩ Vn n) := (hV.preimage hg.cont).inter (isOpen_Vn n)
  have hgΩ : g '' (g ⁻¹' V ∩ Vn n) = V ∩ g '' Vn n := image_preimage_inter _ _ _
  have hz' : pb g z ∈ ZZ n (g ⁻¹' V ∩ Vn n) := by
    apply pb_cell_ZZ hg.cont hg.inj
    rw [hgΩ]
    exact hz
  obtain ⟨J', hJ', hgen⟩ := gen_open hΩ inter_subset_right hz'
  have hop : IsOpen (g '' (g ⁻¹' V ∩ Vn n)) := by
    rw [hgΩ]; exact hV.inter hg.op
  have h3 := pf_BB hg.cont hg.inj hop hgen
  rw [pf_add, ← csum_push hg.inj J' fun h hh => (hJ' h hh).1.inj, hgΩ] at h3
  have h4 : SZ (n + 1) (pf g (pb g z) + z) :=
    pf_pb_SZ hg.inj hg.op (hz.1.mono inter_subset_right)
  set J'' := J'.map fun h => g ∘ h with hJ''
  have h5 : z + csum J'' ∈ BB n (V ∩ g '' Vn n) := by
    have e : z + csum J'' = (pf g (pb g z) + csum J'') + (pf g (pb g z) + z) := by
      linear_combination (-pf g (pb g z)) * two_fun
    rw [e]
    exact add_mem h3 (h4.mem_BB _)
  have hcells : ∀ k ∈ J'', IsCell k ∧ k '' Vn n ⊆ V ∩ g '' Vn n := by
    intro k hk
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hk
    have hsub : h '' Vn n ⊆ Vn n := (hJ' h hh).2.trans inter_subset_right
    refine ⟨cell_comp hg (hJ' h hh).1 hsub, ?_⟩
    rw [image_comp, ← hgΩ]
    exact image_mono (hJ' h hh).2
  have e1 : Even (J1 ++ J'').length := by
    apply hP
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact h1 k hk
      · exact ⟨(hcells k hk).1, (hcells k hk).2.trans inter_subset_left⟩
    · rw [csum_append]
      have e : csum J1 + csum J'' = (z + csum J1) + (z + csum J'') := by
        linear_combination (-z) * two_fun
      rw [e]
      exact add_mem hz1 (BB_mono inter_subset_left h5)
  have e2 : Even (J2 ++ J'').length := by
    apply Par_cell hg
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact h2 k hk
      · exact ⟨(hcells k hk).1, (hcells k hk).2.trans inter_subset_right⟩
    · rw [csum_append]
      have e : csum J2 + csum J'' = (z + csum J2) + (z + csum J'') := by
        linear_combination (-z) * two_fun
      rw [e]
      exact add_mem hz2 (BB_mono inter_subset_right h5)
  rw [List.length_append] at e1 e2
  obtain ⟨k, hk⟩ := e1
  obtain ⟨m, hm⟩ := e2
  exact ⟨k + m - J''.length, by omega⟩

/-- The union of the open parts of a list of cells. -/
def Uc (G : List (Q n → X)) : Set X := {x | ∃ g ∈ G, x ∈ g '' Vn n}

omit [CompactSpace X] in
theorem Uc_cons (g : Q n → X) (G : List (Q n → X)) : Uc (g :: G) = Uc G ∪ g '' Vn n := by
  ext x
  simp only [Uc, List.mem_cons, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨k, rfl | hk, hx⟩
    · exact Or.inr hx
    · exact Or.inl ⟨k, hk, hx⟩
  · rintro (⟨k, hk, hx⟩ | hx)
    · exact ⟨k, Or.inr hk, hx⟩
    · exact ⟨g, Or.inl rfl, hx⟩

theorem Par_Uc : ∀ G : List (Q n → X), (∀ g ∈ G, IsCell g) → IsOpen (Uc G) ∧ Par n (Uc G) := by
  intro G
  induction G with
  | nil =>
    intro _
    have e : Uc ([] : List (Q n → X)) = ∅ := by
      ext x
      simp [Uc]
    rw [e]
    exact ⟨isOpen_empty, Par_empty⟩
  | cons g G ih =>
    intro hG
    obtain ⟨i1, i2⟩ := ih fun g' hg' => hG g' (by simp [hg'])
    rw [Uc_cons]
    exact ⟨i1.union (hG g (by simp)).op, Par_union i1 i2 (hG g (by simp))⟩

end Parity

/-! ## The degree argument -/

section Core

variable {X : Type u} {Y : Type v} {n : ℕ}

theorem pb_pf_of {f : X → Y} {gX : Q n → X} {gY : Q n → Y} (hX : Injective gX)
    (hY : Injective gY) (h1 : ∀ u, f (gX u) = gY u) (h2 : ∀ x, f x ∈ range gY → x ∈ range gX)
    (φ : List (Q n) → ZMod 2) : pb f (pf gY φ) = pf gX φ := by
  funext l
  show pf gY φ (l.map f) = pf gX φ l
  by_cases h : ∀ x ∈ l, x ∈ range gX
  · have h' : ∀ y ∈ l.map f, y ∈ range gY := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨u, rfl⟩ := h x hx
      exact ⟨u, (h1 u).symm⟩
    rw [pf_pos h, pf_pos h', List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨u, rfl⟩ := h x hx
    show invFun gY (f (gX u)) = invFun gX (gX u)
    rw [h1, leftInverse_invFun hY u, leftInverse_invFun hX u]
  · have h' : ¬ ∀ y ∈ l.map f, y ∈ range gY := by
      intro hc
      apply h
      intro x hx
      exact h2 x (hc (f x) (List.mem_map.2 ⟨x, hx, rfl⟩))
    rw [pf_neg h, pf_neg h']

variable [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

/-- A homotopy that starts at a map carrying a cell onto a cell cannot end at a map that
misses the target cell, as long as everything that ever enters the target cell stays in a
finite union of cells. -/
theorem core {H : ℝ → X → Y} (Hc : Continuous fun p : ℝ × X => H p.1 p.2)
    {gX : Q n → X} {gY : Q n → Y} (hgX : IsCell gX) (hgY : IsCell gY)
    (h1 : ∀ u, H 0 (gX u) = gY u) (h2 : ∀ x, H 0 x ∈ range gY → x ∈ range gX)
    (G : List (Q n → X)) (hG : ∀ g ∈ G, IsCell g)
    (hV : ∀ t : ℝ, ∀ x, H t x ∈ gY '' Vn n → x ∈ Uc G)
    (hgV : gX '' Vn n ⊆ Uc G)
    (hend : ∀ x, H 1 x ∉ gY '' Vn n) : False := by
  have hσ := cell_ZZ hgY
  have hhom := homotopy' Hc (fun t _ x hx => hV t x hx) hσ
  have hc1 : Continuous (H 1) := by
    have : Continuous fun x : X => ((1 : ℝ), x) := by fun_prop
    exact Hc.comp this
  have hone : pb (H 1) (pf gY (gen n)) ∈ BB n (Uc G) :=
    (pb_SZ_of_disjoint hc1 hend hσ.1).mem_BB _
  have hzero := BB_cancel hhom hone
  rw [pb_pf_of hgX.inj hgY.inj h1 h2] at hzero
  have hpar := (Par_Uc G hG).2 [gX] (by intro h hh; rw [List.mem_singleton] at hh; subst hh; exact ⟨hgX, hgV⟩) (by simpa [csum] using hzero)
  simp at hpar

end Core

end OMA.P393090

/-! # Part 9 -/
namespace OMA.P393090

open Set Function


/-! ## Cells from charts -/

section Chart

variable {n : ℕ}

/-- The cube of half-width `r` around `p`, as a map of the standard cube. -/
def cb (p : Fin n → ℝ) (r : ℝ) (u : Q n) : Fin n → ℝ := fun i => p i + r * (2 * (u i : ℝ) - 1)

theorem cont_cb (p : Fin n → ℝ) (r : ℝ) : Continuous (cb p r) := by
  unfold cb
  fun_prop

theorem cb_dist {p : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (u : Q n) : dist (cb p r u) p ≤ r := by
  refine (dist_pi_le_iff hr.le).2 fun i => ?_
  rw [Real.dist_eq]
  show |p i + r * (2 * (u i : ℝ) - 1) - p i| ≤ r
  have h0 := (u i).2.1
  have h1 := (u i).2.2
  rw [abs_le]
  constructor <;> nlinarith

theorem cb_inj {p : Fin n → ℝ} {r : ℝ} (hr : 0 < r) : Injective (cb p r) := by
  intro u v h
  funext i
  apply Subtype.ext
  have h1 : p i + r * (2 * (u i : ℝ) - 1) = p i + r * (2 * (v i : ℝ) - 1) := congrFun h i
  have h2 : r * (2 * (u i : ℝ) - 1) = r * (2 * (v i : ℝ) - 1) := by linarith
  have h3 := mul_left_cancel₀ hr.ne' h2
  linarith

theorem cb_image {p : Fin n → ℝ} {r : ℝ} (hr : 0 < r) : cb p r '' Vn n = Metric.ball p r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Metric.mem_ball]
    refine (dist_pi_lt_iff hr).2 fun i => ?_
    rw [Real.dist_eq]
    show |p i + r * (2 * (u i : ℝ) - 1) - p i| < r
    obtain ⟨h0, h1⟩ := hu i
    rw [abs_lt]
    constructor <;> nlinarith
  · intro hy
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hy
    have hy' : ∀ i, -r < y i - p i ∧ y i - p i < r := by
      intro i
      have := hy i
      rw [Real.dist_eq, abs_lt] at this
      exact this
    have hlo : ∀ i, 0 < (y i - p i) / (2 * r) + 1 / 2 := by
      intro i
      have : -(1 / 2) < (y i - p i) / (2 * r) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith [(hy' i).1]
      linarith
    have hhi : ∀ i, (y i - p i) / (2 * r) + 1 / 2 < 1 := by
      intro i
      have : (y i - p i) / (2 * r) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [(hy' i).2]
      linarith
    refine ⟨fun i => ⟨(y i - p i) / (2 * r) + 1 / 2, (hlo i).le, (hhi i).le⟩,
      fun i => ⟨hlo i, hhi i⟩, ?_⟩
    funext i
    show p i + r * (2 * ((y i - p i) / (2 * r) + 1 / 2) - 1) = y i
    field_simp
    ring

/-- Around every point of the source of a chart, inside any open set, there is a cell. -/
theorem chart_cell {E : Type*} {M : Type u} [TopologicalSpace E] [TopologicalSpace M]
    (Φ : E ≃ₜ (Fin n → ℝ)) (e : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ e.source)
    {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ g : Q n → M, IsCell g ∧ x ∈ g '' Vn n ∧ range g ⊆ O := by
  have hT : IsOpen (e.symm.source ∩ e.symm ⁻¹' O) := e.symm.isOpen_inter_preimage hO
  have hW : IsOpen (Φ.symm ⁻¹' (e.symm.source ∩ e.symm ⁻¹' O)) := hT.preimage Φ.symm.continuous
  have hp : Φ (e x) ∈ Φ.symm ⁻¹' (e.symm.source ∩ e.symm ⁻¹' O) := by
    show Φ.symm (Φ (e x)) ∈ e.symm.source ∩ e.symm ⁻¹' O
    rw [Φ.symm_apply_apply]
    refine ⟨e.map_source hx, ?_⟩
    show e.symm (e x) ∈ O
    rw [e.left_inv hx]
    exact hxO
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW (Φ (e x)) hp
  have hr : 0 < ρ / 2 := by positivity
  have hmem : ∀ u, Φ.symm (cb (Φ (e x)) (ρ / 2) u) ∈ e.target ∧
      e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) u)) ∈ O := by
    intro u
    have : cb (Φ (e x)) (ρ / 2) u ∈ Metric.ball (Φ (e x)) ρ := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (cb_dist hr u) (by linarith)
    exact hball this
  have him : (fun u => e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) u))) '' Vn n
      = e.source ∩ e ⁻¹' (Φ ⁻¹' Metric.ball (Φ (e x)) (ρ / 2)) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨e.map_target (hmem u).1, ?_⟩
      show Φ (e (e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) u)))) ∈ Metric.ball (Φ (e x)) (ρ / 2)
      rw [e.right_inv (hmem u).1, Φ.apply_symm_apply, ← cb_image hr]
      exact ⟨u, hu, rfl⟩
    · rintro ⟨hy1, hy2⟩
      have hy2' : Φ (e y) ∈ Metric.ball (Φ (e x)) (ρ / 2) := hy2
      rw [← cb_image hr] at hy2'
      obtain ⟨u, hu, hcu⟩ := hy2'
      refine ⟨u, hu, ?_⟩
      show e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) u)) = y
      rw [hcu, Φ.symm_apply_apply, e.left_inv hy1]
  refine ⟨fun u => e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) u)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact e.continuousOn_symm.comp_continuous (Φ.symm.continuous.comp (cont_cb _ _))
      fun u => (hmem u).1
  · intro u v h
    have h' : e (e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) u)))
        = e (e.symm (Φ.symm (cb (Φ (e x)) (ρ / 2) v))) := congrArg e h
    rw [e.right_inv (hmem u).1, e.right_inv (hmem v).1] at h'
    exact cb_inj hr (Φ.symm.injective h')
  · rw [him]
    exact e.isOpen_inter_preimage (Metric.isOpen_ball.preimage Φ.continuous)
  · rw [him]
    exact ⟨hx, show Φ (e x) ∈ Metric.ball (Φ (e x)) (ρ / 2) from Metric.mem_ball_self hr⟩
  · rintro _ ⟨u, rfl⟩
    exact (hmem u).2

/-- A map into `M` with values in `S`, as a map into the subspace `S`. -/
def lift {M : Type u} (g : Q n → M) {S : Set M} (hS : range g ⊆ S) : Q n → S :=
  fun u => ⟨g u, hS (mem_range_self u)⟩

theorem lift_image {M : Type u} (g : Q n → M) {S : Set M} (hS : range g ⊆ S) :
    lift g hS '' Vn n = Subtype.val ⁻¹' (g '' Vn n) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, Subtype.ext h⟩

theorem lift_cell {M : Type u} [TopologicalSpace M] {g : Q n → M} (hg : IsCell g) {S : Set M}
    (hS : range g ⊆ S) : IsCell (lift g hS) := by
  refine ⟨hg.cont.subtype_mk _, ?_, ?_⟩
  · intro u v h
    exact hg.inj (congrArg Subtype.val h)
  · rw [lift_image]
    exact hg.op.preimage continuous_subtype_val

end Chart

/-! ## The theorem for a metric space with enough cells -/

theorem clamp_zero : clamp 0 = 0 := by
  have := clamp_coe 0
  simpa using this

theorem clamp_one : clamp 1 = 1 := by
  have := clamp_coe 1
  simpa using this

theorem metric_case {n : ℕ} {M : Type u} [MetricSpace M]
    (hcells : ∀ (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ g : Q n → M, IsCell g ∧ x ∈ g '' Vn n ∧ range g ⊆ O)
    (K : Set M) (x₀ : M) (F : unitInterval × M → M)
    (hK : IsCompact K) (hx₀ : x₀ ∈ K) (hF : Continuous F) (hF0 : ∀ x, F (0, x) = x)
    (hF1 : x₀ ∉ (fun x => F (1, x)) '' K) :
    ∃ t : unitInterval, x₀ ∈ (fun x => F (t, x)) '' frontier K := by
  by_contra hno
  have hno' : ∀ t, ∀ y ∈ frontier K, F (t, y) ≠ x₀ := fun t y hy h => hno ⟨t, y, hy, h⟩
  have hxint : x₀ ∈ interior K := by
    by_contra h
    exact hno' 0 x₀ ⟨subset_closure hx₀, h⟩ (hF0 x₀)
  have hKc : IsClosed K := hK.isClosed
  have hfr : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier hKc.frontier_subset
  have hA : IsCompact (F '' (univ ×ˢ frontier K)) := (isCompact_univ.prod hfr).image hF
  have hF1c : Continuous fun x : M => F (1, x) := by fun_prop
  have hB : IsCompact ((fun x => F (1, x)) '' K) := hK.image hF1c
  have hO : IsOpen (interior K ∩ ((F '' (univ ×ˢ frontier K))ᶜ ∩ ((fun x => F (1, x)) '' K)ᶜ)) :=
    isOpen_interior.inter (hA.isClosed.isOpen_compl.inter hB.isClosed.isOpen_compl)
  have hx₀O : x₀ ∈ interior K ∩ ((F '' (univ ×ˢ frontier K))ᶜ ∩ ((fun x => F (1, x)) '' K)ᶜ) := by
    refine ⟨hxint, ?_, hF1⟩
    rintro ⟨⟨t, y⟩, ⟨-, hy⟩, h⟩
    exact hno' t y hy h
  obtain ⟨gM, hgM, -, hgO⟩ := hcells x₀ _ hO hx₀O
  have hK' : IsCompact (F '' (univ ×ˢ K)) := (isCompact_univ.prod hK).image hF
  have hKK' : K ⊆ F '' (univ ×ˢ K) := fun x hx => ⟨(0, x), ⟨mem_univ _, hx⟩, hF0 x⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : CompactSpace (F '' (univ ×ˢ K)) := isCompact_iff_compactSpace.1 hK'
  have hgK : range gM ⊆ K := fun y hy => interior_subset (hgO hy).1
  set H : ℝ → K → (F '' (univ ×ˢ K)) :=
    fun t x => ⟨F (clamp t, x.1), ⟨(clamp t, x.1), ⟨mem_univ _, x.2⟩, rfl⟩⟩ with hH
  have Hc : Continuous fun p : ℝ × K => H p.1 p.2 :=
    Continuous.subtype_mk (hF.comp ((continuous_clamp.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _
  set C : Set K := {x : K | ∃ t : unitInterval, F (t, x.1) ∈ range gM} with hC
  have hCc : IsCompact C := by
    have e : C = Prod.snd '' ((fun p : unitInterval × K => F (p.1, p.2.1)) ⁻¹' range gM) := by
      ext x
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨(t, x), ht, rfl⟩
      · rintro ⟨⟨t, x'⟩, ht, rfl⟩
        exact ⟨t, ht⟩
    rw [e]
    have hc : Continuous fun p : unitInterval × K => F (p.1, p.2.1) := by fun_prop
    exact (((isCompact_range hgM.cont).isClosed.preimage hc).isCompact).image continuous_snd
  have hCint : ∀ x ∈ C, x.1 ∈ interior K := by
    rintro x ⟨t, ht⟩
    by_contra h
    have hxf : x.1 ∈ frontier K := ⟨subset_closure x.2, h⟩
    exact (hgO ht).2.1 ⟨(t, x.1), ⟨mem_univ _, hxf⟩, rfl⟩
  have hcell : ∀ x : K, x ∈ C → ∃ g : Q n → K, IsCell g ∧ x ∈ g '' Vn n := by
    intro x hx
    obtain ⟨g, hg, hxg, hgo⟩ := hcells x.1 _ isOpen_interior (hCint x hx)
    have hr : range g ⊆ K := hgo.trans interior_subset
    refine ⟨lift g hr, lift_cell hg hr, ?_⟩
    rw [lift_image]
    exact hxg
  choose! c hc1 hc2 using hcell
  obtain ⟨t, htC, ht⟩ := hCc.elim_nhds_subcover (fun x => c x '' Vn n)
    (fun x hx => (hc1 x hx).op.mem_nhds (hc2 x hx))
  have hCG : C ⊆ Uc (t.toList.map c) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨c y, List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩, hxy⟩
  apply core Hc (lift_cell hgM hgK) (lift_cell hgM (hgK.trans hKK')) ?_ ?_ (t.toList.map c)
  · intro g hg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
    exact hc1 y (htC y (Finset.mem_toList.1 hy))
  · rintro s x ⟨u, -, hu⟩
    apply hCG
    exact ⟨clamp s, u, (congrArg Subtype.val hu : gM u = F (clamp s, x.1))⟩
  · rintro _ ⟨u, -, rfl⟩
    apply hCG
    exact ⟨0, u, (hF0 (gM u)).symm⟩
  · rintro x ⟨u, -, hu⟩
    have h3 : gM u = F (clamp 1, x.1) := congrArg Subtype.val hu
    rw [clamp_one] at h3
    exact (hgO (mem_range_self u)).2.2 ⟨x.1, x.2, h3.symm⟩
  · intro u
    apply Subtype.ext
    show F (clamp 0, gM u) = gM u
    rw [clamp_zero, hF0]
  · rintro x ⟨u, hu⟩
    have h3 : gM u = F (clamp 0, x.1) := congrArg Subtype.val hu
    rw [clamp_zero, hF0] at h3
    exact ⟨u, Subtype.ext h3⟩

theorem final :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ContractibleSpace M]
      (K : Set M) (x₀ : M) (F : unitInterval × M → M),
      IsCompact K → x₀ ∈ K → Continuous F → (∀ x, F (0, x) = x) →
      x₀ ∉ (fun x => F (1, x)) '' K →
      ∃ t : unitInterval, x₀ ∈ (fun x => F (t, x)) '' frontier K := by
  intro n M _ _ _ _ _ K x₀ F hK hx₀ hF hF0 hF1
  haveI : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hcells : ∀ (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ g : Q n → M, IsCell g ∧ x ∈ g '' Vn n ∧ range g ⊆ O := fun x O hO hxO =>
    chart_cell (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
      (chartAt (EuclideanSpace ℝ (Fin n)) x) (mem_chart_source _ x) hO hxO
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact metric_case hcells K x₀ F hK hx₀ hF hF0 hF1

end OMA.P393090

theorem OMA.solution : type_of% @OMA.S_mo_393090_c2.main := OMA.P393090.final
