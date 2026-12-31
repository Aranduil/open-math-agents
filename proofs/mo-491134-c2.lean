import OMAStatements.S_mo_491134_c2
open OMA.S_mo_491134_c2
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Filter

noncomputable section
namespace DiminishedReduction

variable {X Y : Scheme.{0}} {I J L : Type}

def pull (f : Y ⟶ X) {U : I → X.Opens} (g : Transitions X U)
    {V : J → Y.Opens} (r : J → I) (h : ∀ i, V i ≤ f ⁻¹ᵁ U (r i)) : Transitions Y V :=
  fun i j => f.appLE _ _ (inf_le_inf (h i) (h j)) (g (r i) (r j))

def twist {U : I → X.Opens} (d a : Transitions X U) (n m : ℕ) : Transitions X U :=
  fun i j => d i j ^ n * a i j ^ m

def freeAt {U : I → X.Opens} (d : Transitions X U) (x : X) : Prop :=
  ∃ s : ∀ i, Γ(X, U i), glues U d s ∧ ∃ i, x ∈ X.basicOpen (s i)

def obstructed (f : Y ⟶ X) (U : I → X.Opens) (g : Transitions X U) (F : Set Y) : Prop :=
  ∃ (J : Type) (V : J → Y.Opens) (r : J → I) (h : ∀ i, V i ≤ f ⁻¹ᵁ U (r i))
    (a : Transitions Y V) (n : ℕ), ample V a ∧ 0 < n ∧
    ∀ m : ℕ, 0 < m → ∀ y ∈ F, ¬ freeAt (twist (pull f g r h) a (n * m) m) y

variable {U : I → X.Opens} {g : Transitions X U} {f : Y ⟶ X}

theorem freeAt.specializes {x y : X} (h : x ⤳ y) (hy : freeAt g y) : freeAt g x := by
  obtain ⟨s, hs, i, hi⟩ := hy
  exact ⟨s, hs, i, h.mem_open (X.basicOpen (s i)).isOpen hi⟩

theorem obstruction {E : Set Y} (hE : primeSupport Y E)
    (h : E ⊆ diminished f U g) : obstructed f U g E := by
  have hx := hE.2.1.isGenericPoint_genericPoint hE.1
  obtain ⟨J, V, r, hV, a, n, ha, hn, hb⟩ := h hx.mem
  refine ⟨J, V, r, hV, a, n, ha, hn, ?_⟩
  intro m hm y hy hfree
  obtain ⟨s, hs, j, hj⟩ := hfree.specializes (hx.specializes hy)
  refine hb m hm s ?_ j hj
  simpa only [glues, mul_pow, pow_mul, twist, pull] using hs

theorem obstructed.subset {E : Set Y} (h : obstructed f U g E) : E ⊆ diminished f U g := by
  obtain ⟨J, V, r, hV, a, n, ha, hn, hb⟩ := h
  intro x hx
  refine ⟨J, V, r, hV, a, n, ha, hn, ?_⟩
  intro m hm s hs i hi
  apply hb m hm x hx
  exact ⟨s, by simpa only [glues, mul_pow, pow_mul, pull, twist] using hs, i, hi⟩

theorem not_diminished {y : Y} (hy : y ∉ diminished f U g)
    {V : J → Y.Opens} {a : Transitions Y V} (r : J → I) (h : ∀ j, V j ≤ f ⁻¹ᵁ U (r j))
    (ha : ample V a) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ freeAt (twist (pull f g r h) a (n * m) m) y := by
  by_contra! H
  apply hy
  exact obstructed.subset (E := {y})
    ⟨J, V, r, h, a, n, ha, hn, fun m hm x hx => (Set.mem_singleton_iff.mp hx).symm ▸ H m hm⟩ rfl

section Restrictions

variable {W T V : X.Opens}

theorem res_id (s : Γ(X, W)) : restrictSec le_rfl s = s := by
  change X.presheaf.map (𝟙 _) s = s
  rw [X.presheaf.map_id]
  rfl

theorem res_res (h : T ≤ V) (k : V ≤ W) (s : Γ(X, W)) :
    restrictSec h (restrictSec k s) = restrictSec (h.trans k) s := by
  unfold restrictSec
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem res_mul (h : V ≤ W) (s t : Γ(X, W)) :
    restrictSec h (s * t) = restrictSec h s * restrictSec h t :=
  map_mul _ _ _

theorem res_pow (h : V ≤ W) (s : Γ(X, W)) (n : ℕ) :
    restrictSec h (s ^ n) = restrictSec h s ^ n :=
  map_pow _ _ _

theorem res_open (h : V ≤ W) (s : Γ(X, W)) :
    X.basicOpen (restrictSec h s) = V ⊓ X.basicOpen s :=
  X.basicOpen_res _ _

theorem glues_on {s : ∀ i, Γ(X, U i)} (hs : glues U g s)
    (i j : I) (hi : W ≤ U i) (hj : W ≤ U j) :
    restrictSec hi (s i) =
      restrictSec (le_inf hi hj) (g i j) * restrictSec hj (s j) := by
  have e := congrArg (restrictSec (le_inf hi hj)) (hs i j)
  rwa [res_res, res_mul, res_res] at e

theorem nonzero_on {s : ∀ i, Γ(X, U i)} (hg : line U g) (hs : glues U g s)
    {x : X} (hx : ∃ i, x ∈ X.basicOpen (s i)) {j : I} (hj : x ∈ U j) :
    x ∈ X.basicOpen (s j) := by
  obtain ⟨i, hi⟩ := hx
  have e := congrArg X.basicOpen (hs j i)
  rw [res_open, Scheme.basicOpen_mul, res_open, X.basicOpen_of_isUnit (hg.2.1 _ _)] at e
  have hm : x ∈ U j ⊓ U i := ⟨hj, X.basicOpen_le _ hi⟩
  have hk : x ∈ (U j ⊓ U i) ⊓ X.basicOpen (s j) := by
    rw [e]
    exact ⟨hm, hm, hi⟩
  exact hk.2

end Restrictions

section Transition

theorem line_pow (hg : line U g) (n : ℕ) : line U (fun i j => g i j ^ n) := by
  refine ⟨hg.1, fun i j => (hg.2.1 i j).pow n, ?_⟩
  intro i j k W hi hj hk
  rw [res_pow, res_pow, res_pow, ← mul_pow, hg.2.2 i j k W hi hj hk]

theorem line_mul {a : Transitions X U} (hg : line U g) (ha : line U a) :
    line U (fun i j => g i j * a i j) := by
  refine ⟨hg.1, fun i j => (hg.2.1 i j).mul (ha.2.1 i j), ?_⟩
  intro i j k W hi hj hk
  rw [res_mul, res_mul, res_mul, mul_mul_mul_comm, hg.2.2 i j k W hi hj hk,
    ha.2.2 i j k W hi hj hk]

theorem line_twist {a : Transitions X U} (hg : line U g) (ha : line U a) (n m : ℕ) :
    line U (twist g a n m) :=
  line_mul (line_pow hg n) (line_pow ha m)

theorem glues_pow {s : ∀ i, Γ(X, U i)} (hs : glues U g s) (n : ℕ) :
    glues U (fun i j => g i j ^ n) (fun i => s i ^ n) := by
  intro i j
  rw [res_pow, res_pow, hs i j, mul_pow]

theorem glues_mul {a : Transitions X U} {s t : ∀ i, Γ(X, U i)}
    (hs : glues U g s) (ht : glues U a t) :
    glues U (fun i j => g i j * a i j) (fun i => s i * t i) := by
  intro i j
  rw [res_mul, res_mul, hs i j, ht i j, mul_mul_mul_comm]

theorem line_one (hg : line U g) (i : I) (W : X.Opens) (hi : W ≤ U i) :
    restrictSec (le_inf hi hi) (g i i) = 1 := by
  have hu : IsUnit (restrictSec (le_inf hi hi) (g i i)) := (hg.2.1 i i).map _
  apply hu.mul_right_cancel
  rw [one_mul, hg.2.2 i i i W hi hi hi]

variable {V : J → Y.Opens} (r : J → I) (h : ∀ i, V i ≤ f ⁻¹ᵁ U (r i))

theorem res_app {S : X.Opens} {T W : Y.Opens} (k : W ≤ T) (hT : T ≤ f ⁻¹ᵁ S)
    (s : Γ(X, S)) :
    restrictSec k (f.appLE S T hT s) = f.appLE S W (k.trans hT) s := by
  unfold restrictSec
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem line_pull (hg : line U g) (hc : ∀ y : Y, ∃ j, y ∈ V j) :
    line V (pull f g r h) := by
  refine ⟨hc, fun i j => (hg.2.1 _ _).map _, ?_⟩
  intro i j k W hi hj hk
  let S := U (r i) ⊓ U (r j) ⊓ U (r k)
  have e : W ≤ f ⁻¹ᵁ S := le_inf (le_inf (hi.trans (h i)) (hj.trans (h j))) (hk.trans (h k))
  have eq := congrArg (f.appLE S W e) (hg.2.2 (r i) (r j) (r k) S
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
  rw [map_mul] at eq
  simp only [restrictSec, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at eq
  unfold pull
  erw [res_app, res_app, res_app]
  exact eq

end Transition

section Refinement

variable {V : J → X.Opens} (r : J → I) (h : ∀ j, V j ≤ U (r j))

def refineTr (g : Transitions X U) : Transitions X V :=
  fun i j => restrictSec (inf_le_inf (h i) (h j)) (g (r i) (r j))

variable (cov : ∀ x : X, ∃ i, x ∈ V i)

include cov in
theorem refine_line (hg : line U g) : line V (refineTr r h g) := by
  refine ⟨cov, fun i j => (hg.2.1 (r i) (r j)).map _, ?_⟩
  intro i j k W hi hj hk
  simp only [refineTr, res_res]
  exact hg.2.2 _ _ _ W (hi.trans (h i)) (hj.trans (h j)) (hk.trans (h k))

theorem refine_glues {s : ∀ i, Γ(X, U i)} (hs : glues U g s) :
    glues V (refineTr r h g) (fun j => restrictSec (h j) (s (r j))) := by
  intro i j
  rw [res_res, res_res]
  exact glues_on hs _ _ (inf_le_left.trans (h i)) (inf_le_right.trans (h j))

include cov in
theorem refine_ample (hg : ample U g) : ample V (refineTr r h g) := by
  refine ⟨refine_line r h cov hg.1, ?_⟩
  intro x W hx
  obtain ⟨m, s, hm, hs, hn, hw⟩ := hg.2 x W hx
  refine ⟨m, fun j => restrictSec (h j) (s (r j)), hm, ?_, ?_, ?_⟩
  · simpa only [glues, refineTr, res_pow] using refine_glues r h hs
  · obtain ⟨j, hj⟩ := cov x
    refine ⟨j, ?_⟩
    rw [res_open]
    exact ⟨hj, nonzero_on (line_pow hg.1 m) hs hn (h j hj)⟩
  · intro i
    rw [res_open]
    exact inf_le_right.trans (hw _)

include cov in
theorem local_cover (W : X.Opens) : W ≤ ⨆ j, W ⊓ V j := by
  intro x hx
  obtain ⟨j, hj⟩ := cov x
  exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩

def translate (g : Transitions X U) (t : ∀ j, Γ(X, V j)) (i : I) (j : J) :
    Γ(X, U i ⊓ V j) :=
  restrictSec (inf_le_inf le_rfl (h j)) (g i (r j)) * restrictSec inf_le_right (t j)

theorem translate_eq {t : ∀ j, Γ(X, V j)} (hg : line U g)
    (ht : glues V (refineTr r h g) t) (i : I) (j k : J)
    (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ V j) (hk : W ≤ V k) :
    restrictSec (le_inf hi hj) (translate r h g t i j) =
      restrictSec (le_inf hi hk) (translate r h g t i k) := by
  have ht' := glues_on ht j k hj hk
  simp only [refineTr, res_res] at ht'
  simp only [translate, res_mul, res_res]
  rw [ht', ← mul_assoc, hg.2.2 i (r j) (r k) W hi (hj.trans (h j)) (hk.trans (h k))]

include cov in
theorem descend_sections {t : ∀ j, Γ(X, V j)} (hg : line U g)
    (ht : glues V (refineTr r h g) t) :
    ∃ s : ∀ i, Γ(X, U i), glues U g s ∧ ∀ j, restrictSec (h j) (s (r j)) = t j := by
  have ex (i : I) : ∃ z : Γ(X, U i), ∀ j, restrictSec (V := U i ⊓ V j) inf_le_left z =
      translate r h g t i j := by
    refine (X.sheaf.existsUnique_gluing' (fun j => U i ⊓ V j) (U i)
      (fun _ => homOfLE inf_le_left) (local_cover cov _) (translate r h g t i) ?_).exists
    intro j k
    exact translate_eq r h hg ht i j k _ (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  choose s hs using ex
  have res (i : I) (j : J) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ V j) :
      restrictSec hi (s i) = restrictSec (le_inf hi (hj.trans (h j))) (g i (r j)) *
        restrictSec hj (t j) := by
    have eq := congrArg (restrictSec (le_inf hi hj)) (hs i j)
    simpa only [translate, res_mul, res_res] using eq
  refine ⟨s, ?_, ?_⟩
  · intro i k
    apply X.sheaf.eq_of_locally_eq' (fun j => (U i ⊓ U k) ⊓ V j) _
      (fun _ => homOfLE inf_le_left) (local_cover cov _)
    intro j
    change restrictSec inf_le_left _ = restrictSec inf_le_left _
    rw [res_res, res_mul, res_res, res i j _ _ inf_le_right, res k j _ _ inf_le_right,
      ← mul_assoc, hg.2.2 i k (r j) _ (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right) (inf_le_right.trans (h j))]
  · intro j
    rw [res _ j _ (h j) le_rfl, line_one hg _ _ (h j), one_mul, res_id]

include cov in
theorem descend_free {x : X} (hg : line U g) (hx : freeAt (refineTr r h g) x) :
    freeAt g x := by
  obtain ⟨t, ht, j, hj⟩ := hx
  obtain ⟨s, hs, e⟩ := descend_sections r h cov hg ht
  rw [← e j, res_open] at hj
  exact ⟨s, hs, r j, hj.2⟩

end Refinement

theorem finite_opens [CompactSpace X] (U : I → X.Opens)
    (hU : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ S : Finset I, ∀ x : X, ∃ i : S, x ∈ U i := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i : Set X))
    (fun i => (U i).isOpen) (fun x _ => Set.mem_iUnion.mpr (hU x))
  refine ⟨S, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

theorem affine_refinement [CompactSpace X] (U : I → X.Opens)
    (hU : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ (S : Type) (_ : Fintype S) (V : S → X.Opens) (r : S → I),
      (∀ i, V i ≤ U (r i)) ∧ (∀ i, IsAffineOpen (V i)) ∧
        (∀ i, Nonempty (V i)) ∧ (∀ x : X, ∃ i, x ∈ V i) := by
  choose r hr using hU
  have hh (x : X) : ∃ V : X.Opens, V ≤ U (r x) ∧ IsAffineOpen V ∧ x ∈ V := by
    obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hx, hl⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (hr x) (U (r x)).isOpen
    exact ⟨V, hl, hV, hx⟩
  choose V hV hv hx using hh
  obtain ⟨S, hs⟩ := finite_opens V (fun y => ⟨y, hx y⟩)
  exact ⟨S, inferInstance, fun i => V i, fun i => r i, fun i => hV i, fun i => hv i,
    fun i => ⟨⟨i, hx i⟩⟩, hs⟩

theorem refine_pull {V : J → Y.Opens} {W : L → Y.Opens} (r : J → I)
    (h : ∀ i, V i ≤ f ⁻¹ᵁ U (r i)) (l : L → J) (k : ∀ i, W i ≤ V (l i)) :
    refineTr l k (pull f g r h) =
      pull f g (r ∘ l) (fun i => (k i).trans (h (l i))) := by
  funext i j
  exact res_app _ _ _

theorem refine_twist {V : J → X.Opens} (r : J → I) (h : ∀ i, V i ≤ U (r i))
    (g a : Transitions X U) (n m : ℕ) :
    refineTr r h (twist g a n m) = twist (refineTr r h g) (refineTr r h a) n m := by
  funext i j
  simp only [refineTr, twist, res_mul, res_pow]

structure AffineObstruction (f : Y ⟶ X) (U : I → X.Opens) (g : Transitions X U) (E : Set Y) where
  J : Type
  fin : Fintype J
  V : J → Y.Opens
  r : J → I
  h : ∀ i, V i ≤ f ⁻¹ᵁ U (r i)
  aff : ∀ i, IsAffineOpen (V i)
  ne : ∀ i, Nonempty (V i)
  a : Transitions Y V
  n : ℕ
  pos : 0 < n
  amp : ample V a
  vanishes : ∀ m : ℕ, 0 < m → ∀ y ∈ E, ¬ freeAt (twist (pull f g r h) a (n * m) m) y

theorem affine_obstruction [CompactSpace Y] {E : Set Y} (hg : line U g)
    (hw : obstructed f U g E) : Nonempty (AffineObstruction f U g E) := by
  obtain ⟨J, V, r, h, a, n, ha, hn, hb⟩ := hw
  obtain ⟨S, hS, W, l, k, hW, hne, cov⟩ := affine_refinement V ha.1.1
  refine ⟨⟨S, hS, W, r ∘ l, fun i => (k i).trans (h (l i)), hW, hne, refineTr l k a, n, hn,
    refine_ample l k cov ha, ?_⟩⟩
  intro m hm y hy hfree
  apply hb m hm y hy
  apply descend_free l k cov (line_twist (line_pull r h hg ha.1.1) ha.1 _ _)
  rw [refine_twist, refine_pull]
  exact hfree

section Extending

theorem res_lift {W : X.Opens} (hW : IsAffineOpen W) (b : Γ(X, W))
    (t : Γ(X, X.basicOpen b)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z : Γ(X, W),
      restrictSec (X.basicOpen_le b) z = restrictSec (X.basicOpen_le b) b ^ n * t := by
  obtain ⟨m, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen X W hW b t
  change restrictSec (X.basicOpen_le b) y = restrictSec (X.basicOpen_le b) b ^ m * t at hy
  refine ⟨m, fun n hn => ⟨b ^ (n - m) * y, ?_⟩⟩
  rw [res_mul, res_pow, hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

theorem res_kill {W : X.Opens} (hW : IsAffineOpen W) {b u v : Γ(X, W)}
    (he : restrictSec (X.basicOpen_le b) u = restrictSec (X.basicOpen_le b) v) :
    ∃ N : ℕ, ∀ n ≥ N, b ^ n * u = b ^ n * v := by
  have he' : restrictSec (X.basicOpen_le b) (u - v) = 0 := by
    unfold restrictSec at *
    rw [map_sub, he, sub_self]
  obtain ⟨m, hm⟩ :=
    exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hW (u-v) b he'
  refine ⟨m, fun n hn => ?_⟩
  rw [← sub_eq_zero, ← mul_sub, ← Nat.sub_add_cancel hn, pow_add, mul_assoc, hm, mul_zero]

theorem uniform_nat [Fintype I] {P : I → ℕ → Prop}
    (h : ∀ i, ∃ k, ∀ n ≥ k, P i n) : ∃ k, ∀ n ≥ k, ∀ i, P i n := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun n hn i => hk i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩

variable {s : ∀ i, Γ(X, U i)}

def domain (s : ∀ i, Γ(X, U i)) : X.Opens := ⨆ i, X.basicOpen (s i)

theorem mem_domain {x : X} : x ∈ domain s ↔ ∃ i, x ∈ X.basicOpen (s i) :=
  Opens.mem_iSup

theorem domain_le {W : X.Opens} : domain s ≤ W ↔ ∀ i, X.basicOpen (s i) ≤ W := iSup_le_iff

theorem domain_eq (hg : line U g) (hs : glues U g s) (i : I) :
    X.basicOpen (s i) = U i ⊓ domain s := by
  apply le_antisymm (le_inf (X.basicOpen_le _) (le_iSup (fun j => X.basicOpen (s j)) i))
  exact fun x hx => nonzero_on hg hs (mem_domain.mp hx.2) hx.1

theorem domain_pow (s : ∀ i, Γ(X, U i)) {n : ℕ} (hn : 0 < n) :
    domain (fun i => s i ^ n) = domain s := by
  simp only [domain, Scheme.basicOpen_pow _ _ hn]

theorem domain_mul (hg : line U g) (hs : glues U g s) (t : ∀ i, Γ(X, U i)) :
    domain (fun i => s i * t i) = domain s ⊓ domain t := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_domain.mp hx
    rw [X.basicOpen_mul] at hi
    exact ⟨mem_domain.mpr ⟨i, hi.1⟩, mem_domain.mpr ⟨i, hi.2⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_domain.mp hx.2
    refine mem_domain.mpr ⟨i, ?_⟩
    rw [X.basicOpen_mul, domain_eq hg hs]
    exact ⟨⟨X.basicOpen_le _ hi, hx.1⟩, hi⟩

variable [Fintype I] [X.IsSeparated]

theorem extend_on_domain (aff : ∀ i, IsAffineOpen (U i)) (hg : line U g) (hs : glues U g s)
    (d : Transitions X U) (t : ∀ i, Γ(X, X.basicOpen (s i)))
    (ht : ∀ (i j : I) (W : X.Opens) (hi : W ≤ X.basicOpen (s i)) (hj : W ≤ X.basicOpen (s j)),
      restrictSec hi (t i) =
        restrictSec (le_inf (hi.trans (X.basicOpen_le _)) (hj.trans (X.basicOpen_le _))) (d i j) *
          restrictSec hj (t j)) :
    ∃ (n : ℕ) (v : ∀ i, Γ(X, U i)), 0 < n ∧ glues U (fun i j => g i j ^ n * d i j) v ∧
      (∀ i, X.basicOpen (v i) = X.basicOpen (t i)) ∧
      ∀ i (W : X.Opens) (h : W ≤ X.basicOpen (s i)),
        restrictSec (h.trans (X.basicOpen_le _)) (v i) =
          restrictSec (h.trans (X.basicOpen_le _)) (s i) ^ n * restrictSec h (t i) := by
  obtain ⟨n, hn⟩ := uniform_nat fun i => res_lift (aff i) (s i) (t i)
  choose u hu using hn n le_rfl
  have res (i : I) (W : X.Opens) (h : W ≤ X.basicOpen (s i)) :
      restrictSec (h.trans (X.basicOpen_le _)) (u i) =
        restrictSec (h.trans (X.basicOpen_le _)) (s i) ^ n * restrictSec h (t i) := by
    have he := congrArg (restrictSec h) (hu i)
    simpa only [res_res, res_mul, res_pow] using he
  have aux (i j : I) :
      ∃ k : ℕ, ∀ l ≥ k, restrictSec (V := U i ⊓ U j) inf_le_left (s i) ^ l *
          restrictSec inf_le_left (u i) = restrictSec inf_le_left (s i) ^ l *
            (g i j ^ n * d i j * restrictSec inf_le_right (u j)) := by
    apply res_kill ((aff i).inf (aff j))
    let W := X.basicOpen (restrictSec (V := U i ⊓ U j) inf_le_left (s i))
    have hW : W = (U i ⊓ U j) ⊓ X.basicOpen (s i) := res_open _ _
    have hi : W ≤ X.basicOpen (s i) := hW.le.trans inf_le_right
    have hj : W ≤ X.basicOpen (s j) := by
      rw [domain_eq hg hs]
      exact le_inf (hW.le.trans (inf_le_left.trans inf_le_right))
        (hi.trans (domain_le.mp le_rfl i))
    have wi := hi.trans (X.basicOpen_le _)
    have wj := hj.trans (X.basicOpen_le _)
    simp only [res_mul, res_pow, res_res]
    rw [res i W hi, res j W hj, ht i j W hi hj, glues_on hs i j wi wj, mul_pow]
    ac_rfl
  obtain ⟨k, hk⟩ := uniform_nat (fun p : I × I => aux p.1 p.2)
  let l := k + 1
  have hl : 0 < l := Nat.succ_pos _
  refine ⟨l+n, fun i => s i ^ l * u i, by omega, ?_, ?_, ?_⟩
  · intro i j
    rw [res_mul, res_pow, hk l (Nat.le_succ k) (i,j), res_mul, res_pow, hs i j, mul_pow]
    dsimp only
    rw [pow_add _ l n]
    ring
  · intro i
    rw [X.basicOpen_mul, X.basicOpen_pow _ hl, ← res_open (X.basicOpen_le (s i)), hu, X.basicOpen_mul]
    have hle : X.basicOpen (t i) ≤ X.basicOpen (restrictSec (X.basicOpen_le (s i)) (s i) ^ n) := by
      erw [X.basicOpen_of_isUnit ((RingedSpace.isUnit_res_basicOpen X.toRingedSpace (s i)).pow n)]
      exact X.basicOpen_le _
    exact inf_eq_right.mpr hle
  · intro i W hi
    rw [res_mul, res_pow, res i W hi, pow_add _ l n, mul_assoc]

theorem extend_function (aff : ∀ i, IsAffineOpen (U i)) (hg : line U g) (hs : glues U g s)
    {W : X.Opens} (h : domain s ≤ W) (t : Γ(X, W)) :
    ∃ (n : ℕ) (v : ∀ i, Γ(X, U i)), 0 < n ∧ glues U (fun i j => g i j ^ n) v ∧
      domain v = domain s ⊓ X.basicOpen t := by
  have ht := domain_le.mp h
  obtain ⟨n, v, hn, hv, he, _⟩ := extend_on_domain aff hg hs (fun _ _ => 1)
    (fun i => restrictSec (ht i) t) (by
      intro i j W hi hj
      rw [res_res, res_res]
      simp [restrictSec])
  refine ⟨n, v, hn, by simpa only [mul_one] using hv, ?_⟩
  unfold domain
  simp_rw [he, res_open]
  exact (iSup_inf_eq _ _).symm

theorem ample_of_sections (aff : ∀ i, IsAffineOpen (U i)) (hg : line U g)
    (h : ∀ x : X, ∃ (m : ℕ) (s : ∀ i, Γ(X, U i)), 0 < m ∧ glues U (fun i j => g i j ^ m) s ∧
      x ∈ domain s ∧ ∃ W : X.Opens, IsAffineOpen W ∧ domain s ≤ W) : ample U g := by
  refine ⟨hg, ?_⟩
  intro x T hx
  obtain ⟨m, s, hm, hs, hn, W, hW, ht⟩ := h x
  obtain ⟨t, hle, hxt⟩ := hW.exists_basicOpen_le ⟨x, hx⟩ (ht hn)
  obtain ⟨n, v, hp, hv, he⟩ := extend_function aff (line_pow hg m) hs ht t
  refine ⟨m*n, v, Nat.mul_pos hm hp, by simpa only [pow_mul] using hv,
    mem_domain.mp ?_, domain_le.mp ?_⟩
  · rw [he]
    exact ⟨hn, hxt⟩
  · rw [he]
    exact inf_le_right.trans hle

end Extending

theorem multiple_power {g : Transitions X U} {m n : ℕ} {s : ∀ i, Γ(X, U i)}
    (hs : glues U (fun i j => g i j ^ m) s) (hn : 0 < n) (h : m ∣ n) :
    ∃ t : ∀ i, Γ(X, U i), glues U (fun i j => g i j ^ n) t ∧ domain t = domain s := by
  obtain ⟨c, rfl⟩ := h
  have hc : 0 < c := Nat.pos_of_ne_zero (fun he => by simp [he] at hn)
  exact ⟨_, by simpa only [pow_mul] using glues_pow hs c, domain_pow s hc⟩

theorem ample_power (hg : ample U g) {n : ℕ} (hn : 0 < n) : ample U (fun i j => g i j ^ n) := by
  refine ⟨line_pow hg.1 n, fun x W hx => ?_⟩
  obtain ⟨m, s, hm, hs, hi, hw⟩ := hg.2 x W hx
  obtain ⟨t, ht, he⟩ := multiple_power hs (Nat.mul_pos hn hm) (dvd_mul_left m n)
  rw [← mem_domain, ← he] at hi
  rw [← domain_le, ← he] at hw
  exact ⟨m, t, hm, by simpa only [pow_mul] using ht, mem_domain.mp hi, domain_le.mp hw⟩

theorem ample_cover [CompactSpace X] (hg : ample U g) (V : J → X.Opens)
    (cov : ∀ x : X, ∃ j, x ∈ V j) :
    ∃ (n : ℕ) (S : Type) (_ : Fintype S) (r : S → J) (s : S → ∀ i, Γ(X, U i)),
      0 < n ∧ (∀ j, glues U (fun i k => g i k ^ n) (s j)) ∧
      (∀ j, domain (s j) ≤ V (r j)) ∧ (∀ j, Nonempty (domain (s j))) ∧
      ∀ x : X, ∃ j, x ∈ domain (s j) := by
  classical
  choose r hr using cov
  choose m t hm ht hmem hle using fun x => hg.2 x _ (hr x)
  obtain ⟨S, hc⟩ := finite_opens (fun x => domain (t x))
    (fun x => ⟨x, mem_domain.mpr (hmem x)⟩)
  let n := ∏ j : S, m j
  have hn : 0 < n := Finset.prod_pos fun j _ => hm j
  have hd (j : S) : m j ∣ n := Finset.dvd_prod_of_mem (fun j : S => m j) (Finset.mem_univ j)
  choose s hs he using fun j : S => multiple_power (ht j) hn (hd j)
  refine ⟨n, S, inferInstance, fun j => r j, s, hn, hs, ?_, ?_, ?_⟩
  · intro j
    rw [he]
    exact domain_le.mpr (hle j)
  · intro j
    rw [he]
    exact ⟨⟨j, mem_domain.mpr (hmem j)⟩⟩
  · intro x
    obtain ⟨j, hj⟩ := hc x
    exact ⟨j, by rw [he]; exact hj⟩

section Asymptotic

variable {x : X} {a d : Transitions X U}

theorem free_mul (hg : line U g) (hs : freeAt g x) (ht : freeAt a x) :
    freeAt (fun i j => g i j * a i j) x := by
  obtain ⟨s, h, hi⟩ := hs
  obtain ⟨t, e, i, hj⟩ := ht
  refine ⟨_, glues_mul h e, i, ?_⟩
  rw [X.basicOpen_mul]
  exact ⟨nonzero_on hg h hi (X.basicOpen_le _ hj), hj⟩

theorem free_pow (_hg : line U g) (hs : freeAt g x) (n : ℕ) :
    freeAt (fun i j => g i j ^ n) x := by
  obtain ⟨s, h, i, hi⟩ := hs
  refine ⟨_, glues_pow h n, i, ?_⟩
  cases n with
  | zero => simpa only [pow_zero, Scheme.basicOpen_one] using X.basicOpen_le _ hi
  | succ k => rwa [X.basicOpen_pow _ (Nat.succ_pos k)]

theorem twist_add (d a : Transitions X U) (n m k l : ℕ) :
    twist d a (n+k) (m+l) = fun i j => twist d a n m i j * twist d a k l i j := by
  funext i j
  simp only [twist, pow_add, mul_mul_mul_comm (d i j ^ n) (d i j ^ k)]

theorem free_add {n m k l : ℕ} (hd : line U d) (ha : line U a) (hs : freeAt (twist d a n m) x)
    (ht : freeAt (twist d a k l) x) : freeAt (twist d a (n+k) (m+l)) x := by
  rw [twist_add]
  exact free_mul (line_twist hd ha _ _) hs ht

theorem free_scale {n m : ℕ} (hd : line U d) (ha : line U a) (hs : freeAt (twist d a n m) x)
    (l : ℕ) : freeAt (twist d a (n*l) (m*l)) x := by
  have he : twist d a (n*l) (m*l) = fun i j => twist d a n m i j ^ l := by
    funext i j
    simp only [twist, pow_mul, mul_pow]
  rw [he]
  exact free_pow (line_twist hd ha _ _) hs _

theorem free_mono {n m k : ℕ} (hd : line U d) (ha : line U a) (hs : freeAt (twist d a n m) x)
    (hf : freeAt a x) (h : m ≤ k) : freeAt (twist d a n k) x := by
  have ht : freeAt (twist d a 0 (k-m)) x := by
    convert free_pow ha hf (k-m) using 1
    funext i j
    simp [twist]
  simpa only [Nat.add_zero, Nat.add_sub_of_le h] using free_add hd ha hs ht

theorem free_high [Fintype I] [X.IsSeparated] (aff : ∀ i, IsAffineOpen (U i))
    (ha : ample U a) (hd : line U d) (x : X) :
    ∃ m : ℕ, 0 < m ∧ freeAt (twist d a 1 m) x := by
  obtain ⟨j, hj⟩ := hd.1 x
  obtain ⟨m, s, hm, hs, hi, hle⟩ := ha.2 x _ hj
  let t : ∀ i, Γ(X, X.basicOpen (s i)) :=
    fun i => restrictSec (le_inf (X.basicOpen_le _) (hle i)) (d i j)
  obtain ⟨n, v, hn, hv, he, _⟩ := extend_on_domain aff (line_pow ha.1 m) hs d t (by
    intro i k W hi hk
    dsimp only [t]
    rw [res_res, res_res]
    exact (hd.2.2 i k j W (hi.trans (X.basicOpen_le _))
      (hk.trans (X.basicOpen_le _)) (hi.trans (hle i))).symm)
  refine ⟨m*n, Nat.mul_pos hm hn, v, ?_, ?_⟩
  · convert hv using 1
    funext i k
    simp only [twist, pow_one, pow_mul, mul_comm]
  · obtain ⟨i, hi⟩ := hi
    have hu : IsUnit (t i) := (hd.2.1 i j).map _
    exact ⟨i, by rwa [he, X.basicOpen_of_isUnit hu]⟩

theorem fill_powers {m n k : ℕ} (hd : line U d) (ha : line U a) (hf : freeAt a x)
    (hm : 0 < m) (hs : freeAt (twist d a (n*m) m) x) (ht : freeAt (twist d a 1 k) x) :
    ∀ᶠ q : ℕ in atTop, freeAt (twist d a (n*q) (2*q)) x := by
  filter_upwards [eventually_ge_atTop (k * (n*m))] with q hq
  have h := free_add hd ha (free_scale hd ha hs (q/m)) (free_scale hd ha ht (n * (q%m)))
  have h1 : n*m*(q/m) + 1*(n*(q%m)) = n*q := by
    rw [mul_assoc, one_mul, ← mul_add, Nat.div_add_mod]
  have h2 : m*(q/m) + k*(n*(q%m)) ≤ 2*q := by
    have e := (Nat.mul_le_mul_left k (Nat.mul_le_mul_left n (Nat.mod_lt q hm).le)).trans hq
    have e' := Nat.mul_div_le q m
    omega
  rw [h1] at h
  exact free_mono hd ha h hf h2

theorem free_large [Fintype J] [Y.IsSeparated] {V : J → Y.Opens} (hg : line U g)
    (r : J → I) (h : ∀ i, V i ≤ f ⁻¹ᵁ U (r i)) (aff : ∀ i, IsAffineOpen (V i))
    {b : Transitions Y V} (hb : ample V b) {y : Y} (hf : freeAt b y)
    (hy : y ∉ diminished f U g) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ q : ℕ in atTop, freeAt (twist (pull f g r h) b (n*q) (2*q)) y := by
  have hd := line_pull r h hg hb.1.1
  obtain ⟨m, hm, hs⟩ := not_diminished hy r h hb hn
  obtain ⟨k, _, ht⟩ := free_high aff hb hd y
  exact fill_powers hd hb.1 hf hm hs ht

end Asymptotic

end DiminishedReduction
end

open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X Y Z : Scheme.{0}} {I J K : Type} {U : I → X.Opens} {g : Transitions X U}
    {f : Y ⟶ X} {V : J → Y.Opens} {b : Transitions Y V}

def dual (g : Transitions X U) : Transitions X U :=
  fun i j => restrictSec (inf_comm _ _).le (g j i)

theorem dual_line (h : line U g) : line U (dual g) := by
  refine ⟨h.1, fun i j => (h.2.1 j i).map _, ?_⟩
  intro i j k W hi hj hk
  simp only [dual, res_res]
  rw [mul_comm]
  exact h.2.2 k j i W hk hj hi

theorem dual_cancel (h : line U g) (i j) : g i j * dual g i j = 1 := by
  have he := h.2.2 i j i (U i ⊓ U j) inf_le_left inf_le_right inf_le_left
  rw [line_one h i _ inf_le_left] at he
  exact (congrArg (· * dual g i j) (res_id (g i j))).symm.trans he

theorem refine_free {V : J → X.Opens} (r : J → I) (h : ∀ j, V j ≤ U (r j))
    (hc : ∀ x : X, ∃ j, x ∈ V j) {x : X} (hg : line U g) (ht : freeAt g x) :
    freeAt (refineTr r h g) x := by
  obtain ⟨s, hs, hn⟩ := ht
  obtain ⟨i, hi⟩ := hc x
  exact ⟨_, refine_glues r h hs, i, by
    rw [res_open]; exact ⟨hi, nonzero_on hg hs hn (h i hi)⟩⟩

theorem pull_free (f : Y ⟶ X) (r : J → I) (h : ∀ j, V j ≤ f ⁻¹ᵁ U (r j))
    (hc : ∀ x : Y, ∃ j, x ∈ V j) {x : Y} (hg : line U g) (ht : freeAt g (f x)) :
    freeAt (pull f g r h) x := by
  obtain ⟨s, hs, hn⟩ := ht
  obtain ⟨i, hi⟩ := hc x
  refine ⟨fun j => f.appLE _ _ (h j) (s (r j)), ?_, i, ?_⟩
  · intro j k
    have hjk : V j ⊓ V k ≤ f ⁻¹ᵁ (U (r j) ⊓ U (r k)) := inf_le_inf (h j) (h k)
    have he := congrArg (f.appLE _ _ hjk) (hs (r j) (r k))
    unfold pull
    erw [res_app, res_app]
    simp only [map_mul, restrictSec, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at he
    exact he
  · rw [Scheme.basicOpen_appLE]
    exact ⟨hi, nonzero_on hg hs hn (h i hi)⟩

def FixedTwist (f : Y ⟶ X) (U : I → X.Opens) (g : Transitions X U) (x : Y) : Prop :=
  ∃ (J : Type) (V : J → Y.Opens) (r : J → I)
    (h : ∀ j, V j ≤ f ⁻¹ᵁ U (r j)) (b : Transitions Y V),
    line V b ∧ ∀ n : ℕ, 0 < n → freeAt (twist (pull f g r h) b n 1) x

theorem FixedTwist.baseChange (hg : line U g) (k : Z ⟶ Y) (z : Z)
    (ht : FixedTwist f U g (k z)) : FixedTwist (k ≫ f) U g z := by
  obtain ⟨J, V, r, h, b, hb, he⟩ := ht
  let W (j) := k ⁻¹ᵁ V j
  have hj (j) : W j ≤ k ⁻¹ᵁ V (id j) := le_rfl
  have hw (j) : W j ≤ (k ≫ f) ⁻¹ᵁ U (r j) := k.preimage_mono (h j)
  have hc (z : Z) : ∃ j, z ∈ W j := hb.1 (k z)
  have hd := line_pull r h hg hb.1
  refine ⟨J, W, r, hw, pull k b id hj, line_pull id hj hb hc, fun n hn => ?_⟩
  convert pull_free k id hj hc (line_twist hd hb _ _) (he n hn) using 1
  funext i j
  unfold twist pull
  rw [map_mul, map_pow, map_pow]
  have h₁ : V i ⊓ V j ≤ f ⁻¹ᵁ (U (r i) ⊓ U (r j)) := inf_le_inf (h i) (h j)
  have h₂ : W i ⊓ W j ≤ k ⁻¹ᵁ (V i ⊓ V j) := le_rfl
  have hh := congrArg (fun F => F (g (r i) (r j))) (Scheme.Hom.appLE_comp_appLE k f _ _ _ h₁ h₂)
  exact congrArg (fun z => z^n * (k.appLE _ _ h₂ (b i j))^1) hh.symm

theorem FixedTwist.avoids [Y.IsSeparated] [CompactSpace Y] {x : Y}
    (hg : line U g) (ht : FixedTwist f U g x) : x ∉ diminished f U g := by
  obtain ⟨J, V, r, h, b, hb, he⟩ := ht
  rintro ⟨K, W, u, hu, a, n, ha, hn, hnz⟩
  let O (p : J × K) := V p.1 ⊓ W p.2
  have ho (y : Y) : ∃ p, y ∈ O p := by
    obtain ⟨i,hi⟩ := hb.1 y
    obtain ⟨j,hj⟩ := ha.1.1 y
    exact ⟨(i,j),hi,hj⟩
  obtain ⟨S, hS, T, l, hl, haff, _, hc⟩ := affine_refinement O ho
  let v (i : S) := (l i).1
  let w (i : S) := (l i).2
  have hv (i) : T i ≤ V (v i) := (hl i).trans inf_le_left
  have hw (i) : T i ≤ W (w i) := (hl i).trans inf_le_right
  have hd := line_pull r h hg hb.1
  have hb' := refine_line v hv hc hb
  have ha' := refine_ample w hw hc ha
  have h₁ (i) := (hv i).trans (h (v i))
  have h₂ (i) := (hw i).trans (hu (w i))
  let D := pull f g (r ∘ v) h₁
  let F := pull f g (u ∘ w) h₂
  let b' := refineTr v hv b
  let a' := refineTr w hw a
  let c (i) := f.appLE _ _ (le_inf (h₂ i) (h₁ i)) (g (u (w i)) (r (v i)))
  have c_unit (i) : IsUnit (c i) := (hg.2.1 _ _).map _
  have c_eq (i j) : restrictSec (V := T i ⊓ T j) inf_le_left (c i) * D i j =
      F i j * restrictSec inf_le_right (c j) := by
    let R' := T i ⊓ T j
    have ee (i j k : I) (a : R' ≤ f ⁻¹ᵁ U i) (b : R' ≤ f ⁻¹ᵁ U j)
        (c : R' ≤ f ⁻¹ᵁ U k) :
        f.appLE _ _ (le_inf a b) (g i j) * f.appLE _ _ (le_inf b c) (g j k) =
          f.appLE _ _ (le_inf a c) (g i k) := by
      have habc : R' ≤ f ⁻¹ᵁ (U i ⊓ U j ⊓ U k) := le_inf (le_inf a b) c
      have e := congrArg (f.appLE _ _ habc) (hg.2.2 i j k
        (U i ⊓ U j ⊓ U k) (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
      simp only [map_mul, restrictSec, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at e
      exact e
    unfold c D F pull
    erw [res_app, res_app]
    exact (ee _ _ _ (inf_le_left.trans (h₂ i)) (inf_le_left.trans (h₁ i))
      (inf_le_right.trans (h₁ j))).trans (ee _ _ _ (inf_le_left.trans (h₂ i))
      (inf_le_right.trans (h₂ j)) (inf_le_right.trans (h₁ j))).symm
  obtain ⟨m, hm, hfre⟩ := free_high haff ha' (dual_line hb') x
  have hf := refine_free v hv hc (line_twist hd hb _ _) (he (n*m) (Nat.mul_pos hn hm))
  rw [refine_twist, refine_pull] at hf
  have hf' : freeAt (twist D b' (n*m) 1) x := hf
  have hmul := free_mul (line_twist (line_pull (r ∘ v) h₁ hg hc) hb' _ _) hf' hfre
  have eq : (fun i j => twist D b' (n*m) 1 i j * twist (dual b') a' 1 m i j) =
      twist D a' (n*m) m := by
    funext i j
    simp only [twist, pow_one]
    rw [← mul_assoc, mul_assoc _ (b' i j), dual_cancel hb', mul_one]
  rw [eq] at hmul
  obtain ⟨s,hs,i,hi⟩ := hmul
  have hh : freeAt (twist F a' (n*m) m) x := by
    refine ⟨fun i => (c i) ^ (n*m) * s i, ?_, i, ?_⟩
    · intro i j
      rw [res_mul, res_pow, res_mul, res_pow, hs]
      unfold twist
      have hpow := congrArg (fun z => z^(n*m)) (c_eq i j)
      simp only [mul_pow] at hpow
      rw [← mul_assoc, ← mul_assoc, hpow]
      ring
    · rw [Y.basicOpen_mul, Y.basicOpen_of_isUnit ((c_unit i).pow _)]
      exact ⟨Y.basicOpen_le _ hi,hi⟩
  have hfin : freeAt (twist (pull f g u hu) a (n*m) m) x := by
    apply descend_free w hw hc (line_twist (line_pull u hu hg ha.1.1) ha.1 _ _)
    rw [refine_twist, refine_pull]
    exact hh
  obtain ⟨t,ht,j,hj⟩ := hfin
  exact hnz m hm t (by simpa only [glues, mul_pow, pow_mul, twist, pull] using ht) j hj

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X : Scheme.{0}} {ι σ : Type} {V : ι → X.Opens}

abbrev Locals {X : Scheme.{0}} (V : ι → X.Opens) (σ : Type) := ∀ i, σ → Γ(X,V i)

def ratio (V : ι → X.Opens) (t : Locals V ι) : Transitions X V :=
  fun i j => restrictSec inf_le_left (t i j)

def Values (V : ι → X.Opens) (t : Locals V ι) (u : Locals V σ) : Prop :=
  ∀ i j l, restrictSec (V := V i ⊓ V j) inf_le_left (u i l) =
    ratio V t i j * restrictSec inf_le_right (u j l)

structure CoordCover (V : ι → X.Opens) (t : Locals V ι) : Prop where
  cover : ∀ x : X, ∃ i, x ∈ V i
  affine : ∀ i, IsAffineOpen (V i)
  diag : ∀ i, t i i = 1
  basic : ∀ i j, X.basicOpen (t i j) = V i ⊓ V j
  agree : Values V t t

namespace CoordCover

variable {t : Locals V ι} (h : CoordCover V t)
include h

theorem inv (i j) :
    restrictSec (V := V i ⊓ V j) inf_le_right (t j i) * ratio V t i j = 1 := by
  rw [mul_comm, ← h.agree i j i, h.diag]
  exact map_one _

theorem bundle : line V (ratio V t) := by
  refine ⟨h.cover, fun i j => IsUnit.of_mul_eq_one_right _ (h.inv i j), ?_⟩
  intro i j l W hi hj hl
  have eq := congrArg (restrictSec (le_inf hi hj)) (h.agree i j l)
  simp only [ratio, res_res, res_mul] at eq ⊢
  exact eq.symm

theorem generated (x : X) : freeAt (ratio V t) x := by
  obtain ⟨i,hi⟩ := h.cover x
  exact ⟨fun j => t j i, fun j l => h.agree j l i, i, by rw [h.basic]; exact ⟨hi,hi⟩⟩

theorem positive [Fintype ι] [X.IsSeparated] : ample V (ratio V t) := by
  apply ample_of_sections h.affine h.bundle
  intro x
  obtain ⟨i,hi⟩ := h.cover x
  refine ⟨1, fun j => t j i, one_pos, ?_, ?_, V i, h.affine i, ?_⟩
  · intro j l
    simpa only [pow_one] using h.agree j l i
  · exact mem_domain.mpr ⟨i, by rw [h.basic]; exact ⟨hi,hi⟩⟩
  · exact domain_le.mpr fun j => (h.basic j i).le.trans inf_le_right

end CoordCover

theorem generic_open [AlgebraicGeometry.IsIntegral X] {W : X.Opens} (h : Nonempty W) :
    genericPoint X ∈ W := by
  obtain ⟨⟨x,hx⟩⟩ := h
  exact (genericPoint_specializes x).mem_open W.isOpen hx

theorem free_of_matches [AlgebraicGeometry.IsIntegral X] (hne : ∀ i, Nonempty (V i))
    {d : Transitions X V} (hd : line V d) {x : X} {o : ι} {a : Γ(X,V o)}
    (ha : x ∈ X.basicOpen a) (w : ∀ i, Γ(X,V i))
    (hw : ∀ i, restrictSec (V := V i ⊓ V o) inf_le_left (w i) =
      d i o * restrictSec inf_le_right a) : freeAt d x := by
  have ht (i : ι) (W : X.Opens) (hi : W ≤ V i) (ho : W ≤ V o) :
      restrictSec hi (w i) = restrictSec (le_inf hi ho) (d i o) * restrictSec ho a := by
    have e := congrArg (restrictSec (le_inf hi ho)) (hw i)
    rwa [res_res, res_mul, res_res] at e
  refine ⟨w, ?_, o, ?_⟩
  · intro i j
    let W := V i ⊓ V j ⊓ V o
    have : Nonempty W := ⟨⟨genericPoint X,
      ⟨generic_open (hne i),generic_open (hne j)⟩,generic_open (hne o)⟩⟩
    have hi : W ≤ V i := inf_le_left.trans inf_le_left
    have hj : W ≤ V j := inf_le_left.trans inf_le_right
    have ho : W ≤ V o := inf_le_right
    apply (show Function.Injective (restrictSec (V := W) (U := V i ⊓ V j) inf_le_left) from
      map_injective_of_isIntegral X _)
    rw [res_res, res_mul, res_res, ht i W hi ho, ht j W hj ho,
      ← mul_assoc, hd.2.2 i j o W hi hj ho]
  · have e := ht o (V o) le_rfl le_rfl
    rw [res_id, res_id, line_one hd o _ le_rfl, one_mul] at e
    rwa [e]

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section

namespace DiminishedReduction.Fedder

open MvPolynomial

variable {k : Type} [Field k] {ι : Type} (p e : ℕ) [ExpChar k p] [PerfectRing k p]

theorem inj_shift {q : ℕ} (hq : 0 < q) (b : ι →₀ ℕ) :
    Function.Injective (fun a : ι →₀ ℕ => q • a + b) := by
  intro a c h
  ext i
  have hx := DFunLike.congr_fun h i
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_left_inj] at hx
  exact Nat.eq_of_mul_eq_mul_left hq hx

theorem qpos (k : Type) [Field k] (p e : ℕ) [ExpChar k p] : 0 < p ^ e :=
  pow_pos (expChar_pos k p) e

def extract (b : ι →₀ ℕ) (f : MvPolynomial ι k) : MvPolynomial ι k :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.mapRange (iterateFrobeniusEquiv k p e).symm (map_zero _)
    (Finsupp.comapDomain (fun a => (p ^ e) • a + b) (AddMonoidAlgebra.coeff f)
      (inj_shift (qpos k p e) b).injOn)

theorem ex_coeff (b a : ι →₀ ℕ) (f : MvPolynomial ι k) :
    coeff a (extract p e b f) =
    (iterateFrobeniusEquiv k p e).symm (coeff ((p ^ e) • a + b) f) := by
  rfl

theorem ex_add (b : ι →₀ ℕ) (f g : MvPolynomial ι k) :
    extract p e b (f + g) = extract p e b f + extract p e b g := by
  ext a
  simp only [coeff_add, ex_coeff, map_add]

theorem ex_zero (b : ι →₀ ℕ) : extract p e b (0 : MvPolynomial ι k) = 0 := by
  ext a
  simp only [ex_coeff, coeff_zero, map_zero]

theorem ex_monomial_mul (b : ι →₀ ℕ) (hb : ∀ i, b i < p ^ e) (m : ι →₀ ℕ) (r : k)
    (f : MvPolynomial ι k) :
    extract p e b ((monomial m r) ^ (p ^ e) * f) = monomial m r * extract p e b f := by
  ext a
  rw [ex_coeff, monomial_pow, coeff_monomial_mul', coeff_monomial_mul']
  by_cases h : m ≤ a
  · have ht : p ^ e • m ≤ p ^ e • a + b :=
      le_add_right (nsmul_le_nsmul_right h _)
    have he : p ^ e • a + b - p ^ e • m = p ^ e • (a - m) + b := by
      apply tsub_eq_of_eq_add_rev
      rw [← add_assoc, ← smul_add, add_tsub_cancel_of_le h]
    rw [if_pos h, if_pos ht, he, map_mul, ex_coeff]
    exact congrArg (· * _) ((iterateFrobeniusEquiv k p e).symm_apply_apply r)
  · have he : ¬p ^ e • m ≤ p ^ e • a + b := by
      intro he
      apply h
      intro i
      have hi := he i
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
      by_contra! hlt
      have hm := Nat.mul_le_mul_left (p^e) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm
      have := hb i
      omega
    rw [if_neg he, if_neg h, map_zero]

theorem ex_mul (b : ι →₀ ℕ) (hb : ∀ i, b i < p ^ e) (f g : MvPolynomial ι k) :
    extract p e b (f ^ (p ^ e) * g) = f * extract p e b g := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r => exact ex_monomial_mul p e b hb m r g
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_pow_expChar_pow, add_mul, ex_add, ih₁, ih₂, add_mul]

theorem ex_degree [Fintype ι] (b : ι →₀ ℕ) (f : MvPolynomial ι k) :
    p ^ e * (extract p e b f).totalDegree ≤ f.totalDegree := by
  have hq := qpos k p e
  rw [mul_comm, ← Nat.le_div_iff_mul_le hq]
  apply Finset.sup_le
  intro a ha
  rw [Nat.le_div_iff_mul_le hq, mul_comm]
  have hf : (p ^ e) • a + b ∈ f.support := by
    rw [mem_support_iff, ← map_ne_zero_iff (iterateFrobeniusEquiv k p e).symm
      (iterateFrobeniusEquiv k p e).symm.injective, ← ex_coeff]
    exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hf)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_add_right _ _

theorem bound_shift {q : ℕ} (b m a : ι →₀ ℕ) (hm : ∀ i, m i < q) :
    m = q • a + b ↔ m = b ∧ a = 0 := by
  constructor
  · intro he
    have ha : a = 0 := by
      ext i
      have hi := hm i
      rw [he, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
      by_contra! hne
      have h := Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr hne)
      omega
    exact ⟨by simpa [ha] using he, ha⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem ex_small (b m : ι →₀ ℕ) (hm : ∀ i, m i < p ^ e) [DecidableEq ι] :
    extract p e b (monomial m (1 : k)) = if m = b then 1 else 0 := by
  ext a
  simp only [ex_coeff, coeff_monomial, bound_shift b m a hm]
  by_cases hb : m = b
  · simp [hb, coeff_one, eq_comm]
  · simp [hb]

theorem monomial_split {q : ℕ} (hq : 0 < q) [Fintype ι] (m : ι →₀ ℕ) :
    ∃ a b : ι →₀ ℕ, (∀ i, b i < q) ∧ m = q • a + b := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => m i / q),
    Finsupp.equivFunOnFinite.symm (fun i => m i % q), fun i => Nat.mod_lt (m i) hq, ?_⟩
  ext i
  exact (Nat.div_add_mod (m i) q).symm

variable [Fintype ι]

def box (ι : Type) [Fintype ι] (q : ℕ) : Finset (ι →₀ ℕ) := by
  classical
  exact Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ => q-1))

theorem mem_box {q : ℕ} (hq : 0 < q) (m : ι →₀ ℕ) :
    m ∈ box ι q ↔ ∀ i, m i < q := by
  classical
  rw [box, Finset.mem_Iic]
  change (∀ i, m i ≤ q-1) ↔ _
  exact forall_congr' fun i => by omega

theorem decompose (f : MvPolynomial ι k) :
    f = ∑ b ∈ box ι (p^e), extract p e b f ^ (p^e) * monomial b 1 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [ex_add, add_pow_expChar_pow, add_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hf hg
  | monomial m r =>
    have hq := qpos k p e
    obtain ⟨a, t, ht, rfl⟩ := monomial_split hq m
    let F := monomial a ((iterateFrobeniusEquiv k p e).symm r)
    have hF : (monomial (p ^ e • a + t)) r = F ^ (p ^ e) * monomial t 1 := by
      dsimp [F]
      rw [monomial_pow, monomial_mul, mul_one,
        ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
    rw [hF, Finset.sum_eq_single_of_mem t ((mem_box hq _).mpr ht)]
    · rw [ex_mul p e t ht, ex_small p e t t ht, if_pos rfl, mul_one]
    · intro b hb hne
      rw [ex_mul p e b ((mem_box hq b).mp hb), ex_small p e _ _ ht,
        if_neg (Ne.symm hne), mul_zero, zero_pow hq.ne', zero_mul]

omit [Fintype ι] [PerfectRing k p] in
theorem coeff_pow_low {b : ι →₀ ℕ} (hb : ∀ i, b i < p^e)
    {f : MvPolynomial ι k} (hf : constantCoeff f = 0) (g : MvPolynomial ι k) :
    coeff b (f ^ (p^e) * g) = 0 := by
  classical
  have h0 : f.coeff 0 = 0 := hf
  conv_lhs => arg 2; lhs; lhs; rw [f.as_sum]
  rw [← iterateFrobenius_def, map_sum, Finset.sum_mul, coeff_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [iterateFrobenius_def, monomial_pow, coeff_monomial_mul', if_neg]
  intro h
  have hne : m ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp hm h0
  apply hne
  ext i
  have hi := h i
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  by_contra! hne'
  have h' := Nat.mul_le_mul_left (p^e) (Nat.one_le_iff_ne_zero.mpr hne')
  have := hb i
  omega

theorem top_mul {A : Type} [CommRing A] (I : Ideal A) {m n : ℕ} {a b c d : A}
    (h : a ∈ I ^ m) (h' : a - b ∈ I ^ (m+1))
    (k : d ∈ I ^ n) (k' : c - d ∈ I ^ (n+1)) :
    a * c - b * d ∈ I ^ (m+n+1) := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  apply Ideal.add_mem
  · rw [Nat.add_assoc, pow_add]
    exact Ideal.mul_mem_mul h k'
  · rw [show m+n+1=m+1+n by omega, pow_add]
    exact Ideal.mul_mem_mul h' k

theorem top_pow {A : Type} [CommRing A] (I : Ideal A) {a b : A} (ha : a ∈ I)
    (hb : b ∈ I) (he : a-b ∈ I^2) (n : ℕ) :
    a^n-b^n ∈ I^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a, pow_succ b]
    exact top_mul I (Ideal.pow_mem_pow ha n) ih (by simpa using hb : b ∈ I ^ 1) he

variable {σ : Type} {K : Type} [Field K]

theorem top_prod (u : σ → MvPolynomial σ K)
    (hu : ∀ j, u j - X j ∈ (idealOfVars σ K)^2) (s : Finset σ) (m : ℕ) :
    (∏ i ∈ s, (u i)^m) - ∏ i ∈ s, (X i)^m ∈ (idealOfVars σ K)^(s.card*m+1) := by
  classical
  let I := idealOfVars σ K
  have hx (i : σ) : X i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have ha (i : σ) : u i ∈ I := by
    have ht : u i - X i ∈ I := (Ideal.pow_le_self (by decide : 2 ≠ 0) : I^2 ≤ I) (hu i)
    simpa using I.add_mem ht (hx i)
  have hx' (t : Finset σ) : ∏ i ∈ t, X i ^ m ∈ I ^ (t.card*m) := by
    rw [mul_comm, pow_mul]
    simpa using (Ideal.prod_mem_prod (s := t) (I := fun _ => I^m) (x := fun i => X i ^ m)
      fun i _ => Ideal.pow_mem_pow (hx i) m)
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      add_mul, one_mul, add_comm (s.card*m) m]
    exact top_mul I (Ideal.pow_mem_pow (ha i) m) (top_pow I (ha i) (hx i) (hu i) m)
      (hx' s) ih

variable [Fintype σ]

theorem top_coeff (u : σ → MvPolynomial σ K)
    (hu : ∀ j, u j - X j ∈ (idealOfVars σ K)^2) (m : ℕ) (g : MvPolynomial σ K) :
    coeff (Finsupp.indicator Finset.univ (fun (_ : σ) _ => m))
      ((∏ i, u i) ^ m * g) = constantCoeff g := by
  classical
  let b : σ →₀ ℕ := Finsupp.indicator Finset.univ (fun _ _ => m)
  have hb : Finsupp.degree b = Fintype.card σ * m := by
    simp [Finsupp.degree_eq_sum, b, Finsupp.indicator]
  have h := (idealOfVars σ K ^ (Finset.univ.card * m + 1)).mul_mem_right g
    (top_prod u hu Finset.univ m)
  rw [sub_mul, prod_X_pow (fun _ => m), Finset.prod_pow] at h
  have eq := (mem_pow_idealOfVars_iff' _ _).mp h b (by rw [hb, Finset.card_univ]; omega)
  rw [coeff_sub, coeff_monomial_mul', if_pos le_rfl, tsub_self, one_mul, sub_eq_zero] at eq
  exact eq

theorem ex_nonzero [ExpChar K p]
    (F : σ → MvPolynomial ι k) (s : MvPolynomial ι k)
    (j : MvPolynomial ι k →+* MvPolynomial σ K)
    (hj : ∀ i, j (F i) - X i ∈ (idealOfVars σ K)^2)
    (hs : constantCoeff (j s) ≠ 0) :
    ∃ b : ι →₀ ℕ, (∀ i, b i < p^e) ∧
      constantCoeff (j (extract p e b ((∏ i, F i) ^ (p^e-1) * s))) ≠ 0 := by
  classical
  let m := p^e-1
  let t := (∏ i, F i) ^ m * s
  let a : σ →₀ ℕ := Finsupp.indicator Finset.univ (fun _ _ => m)
  have hq := qpos k p e
  have ha : ∀ i, a i < p^e := by
    intro i
    simp [a, Finsupp.indicator, m]
    omega
  have h : coeff a (j t) ≠ 0 := by
    dsimp [t]
    rw [map_mul, map_pow, map_prod, top_coeff (fun i => j (F i)) hj]
    exact hs
  by_contra! H
  apply h
  rw [decompose p e t, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [map_mul, map_pow]
  exact coeff_pow_low p e ha (H b ((mem_box hq b).mp hb)) _

variable {A : Type} [CommRing A]

structure RootMap (A : Type) [CommRing A] (q : ℕ) where
  val : A →+ A
  pull_out : ∀ a t : A, val (a ^ q * t) = a * val t

def projection (F : σ → MvPolynomial ι k) (b : ι →₀ ℕ) :
    MvPolynomial ι k →+ MvPolynomial ι k where
  toFun f := extract p e b ((∏ i, F i) ^ (p^e-1) * f)
  map_zero' := by rw [mul_zero, ex_zero]
  map_add' f g := by rw [mul_add, ex_add]

omit [Fintype ι] in
theorem projection_mul (F : σ → MvPolynomial ι k) (b : ι →₀ ℕ) (hb : ∀ i, b i < p^e)
    (f t : MvPolynomial ι k) :
    projection p e F b (f^(p^e)*t) = f * projection p e F b t := by
  change extract p e b (_ * (f ^ _ * t)) = f * extract p e b _
  rw [mul_left_comm, ex_mul p e b hb]

omit [Fintype ι] in
theorem projection_vanishes (F : σ → MvPolynomial ι k) (b : ι →₀ ℕ) (hb : ∀ i, b i < p^e)
    (φ : MvPolynomial ι k →+* A) (hker : Ideal.span (Set.range F) = RingHom.ker φ)
    {u : MvPolynomial ι k} (hu : φ u = 0) :
    φ (projection p e F b u) = 0 := by
  classical
  have he : u ∈ Ideal.span (Set.range F) := hker.symm ▸ (RingHom.mem_ker.mpr hu)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change φ (extract p e b ((∏ j, F j) ^ (p^e-1) * (c i * F i))) = 0
  have hfi : φ (F i) = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨v, hv⟩ := Finset.dvd_prod_of_mem F (Finset.mem_univ i)
  rw [hv, mul_pow, show F i ^ (p^e-1) * v ^ (p^e-1) * (c i * F i) =
      F i ^ (p^e) * (v^(p^e-1) * c i) by
        rw [← pow_sub_one_mul (qpos k p e).ne' (F i)]
        ring, ex_mul p e b hb, map_mul, hfi, zero_mul]

omit [Fintype ι] in
theorem projection_root (F : σ → MvPolynomial ι k) (b : ι →₀ ℕ) (hb : ∀ i, b i < p^e)
    (φ : MvPolynomial ι k →+* A) (hs : Function.Surjective φ)
    (hker : Ideal.span (Set.range F) = RingHom.ker φ) :
    ∃ ρ : RootMap A (p^e), ∀ t, ρ.val (φ t) = φ (projection p e F b t) := by
  classical
  choose lift hl using (show ∀ x : A, ∃ y, φ y = x from hs)
  let ρ := fun x => φ (projection p e F b (lift x))
  have hρ (t) : ρ (φ t) = φ (projection p e F b t) := by
    have h := projection_vanishes p e F b hb φ hker (u := lift (φ t) - t) (by rw [map_sub, hl, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at h
  let add : A →+ A := {
                       toFun := ρ
                       map_zero' := by simpa using hρ 0
                       map_add' := by
                         intro x y
                         obtain ⟨f, rfl⟩ := hs x
                         obtain ⟨g, rfl⟩ := hs y
                         rw [← map_add, hρ, hρ, hρ, map_add, map_add] }
  refine ⟨⟨add, ?_⟩, hρ⟩
  intro x y
  obtain ⟨f, rfl⟩ := hs x
  obtain ⟨t, rfl⟩ := hs y
  change ρ _ = φ f * ρ _
  rw [← map_pow, ← map_mul, hρ, hρ, projection_mul p e _ _ hb, map_mul]

section FirstOrder

omit [Fintype ι] [Fintype σ] in
theorem first_order (v : MvPolynomial ι k →+* K)
    (D : MvPolynomial ι k → MvPolynomial σ K)
    (hc : ∀ c, D (C c) = 0)
    (ha : ∀ f g, D (f+g) = D f + D g)
    (hm : ∀ f g, D (f*g) = C (v f) * D g + C (v g) * D f)
    (hi : ∀ f, D f ∈ idealOfVars σ K) :
    ∃ j : MvPolynomial ι k →+* MvPolynomial σ K,
      (∀ f, constantCoeff (j f) = v f) ∧
      ∀ f, j f - (C (v f) + D f) ∈ (idealOfVars σ K)^2 := by
  let j := eval₂Hom (C.comp (v.comp C)) (fun i => C (v (X i)) + D (X i))
  let I := idealOfVars σ K
  have he (f) : j f - (C (v f) + D f) ∈ I^2 := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [j, hc]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, ha, add_add_add_comm (C (v f)), add_sub_add_comm]
      exact Ideal.add_mem _ hf hg
    | mul_X f i hf =>
      have he : j (X i) = C (v (X i)) + D (X i) := by simp [j]
      have ht : D f * D (X i) ∈ I ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul (hi f) (hi _)
      rw [map_mul, he, map_mul, map_mul, hm]
      convert (I ^ 2).add_mem ((I ^ 2).mul_mem_right (C (v (X i)) + D (X i)) hf) ht using 1
      ring
  refine ⟨j, ?_, he⟩
  have hl : I ≤ RingHom.ker constantCoeff := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp
  intro f
  have h1 := RingHom.mem_ker.mp (hl (Ideal.pow_le_self (by decide : 2 ≠ 0) (he f)))
  have h2 := RingHom.mem_ker.mp (hl (hi f))
  simpa [h2, sub_eq_zero] using h1

end FirstOrder

section Smooth

variable [Algebra k A] (P : Algebra.SubmersivePresentation k A ι σ)

omit [Fintype ι] in
theorem smooth_jet (v : A →+* K) :
    ∃ j : MvPolynomial ι k →+* MvPolynomial σ K,
      (∀ f, constantCoeff (j f) = v (aeval P.val f)) ∧
      ∀ i, j (P.relation i) - X i ∈ (idealOfVars σ K)^2 := by
  let φ := (aeval P.val : MvPolynomial ι k →ₐ[k] A)
  let L := fun f : MvPolynomial ι k => fun i => φ (pderiv (P.map i) f)
  let : Algebra A (MvPolynomial σ K) := (C.comp v).toAlgebra
  let D : (σ → A) →ₗ[A] MvPolynomial σ K := P.basisDeriv.constr A X
  have hD (a : A) (x : σ → A) : D (a • x) = C (v a) * D x := by
    rw [map_smul, Algebra.smul_def]
    rfl
  have hz (c : k) : D (L (C c)) = 0 := by
    have he : L (C c) = 0 := by ext; simp [L]
    rw [he, map_zero]
  have ha (f g) : D (L (f+g)) = D (L f) + D (L g) := by
    rw [← map_add]
    congr 1
    ext
    simp [L]
  have hm (f g) : D (L (f*g)) = C (v (φ f)) * D (L g) + C (v (φ g)) * D (L f) := by
    rw [← hD, ← hD, ← map_add]
    congr 1
    ext
    simp [L, Derivation.leibniz]
  have hd (i : σ) : D (P.basisDeriv i) = X i := P.basisDeriv.constr_basis A X i
  have hi (f) : D (L f) ∈ idealOfVars σ K := by
    rw [← P.basisDeriv.sum_repr (L f), map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [hD, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  obtain ⟨j, h, h'⟩ := first_order (v.comp φ.toRingHom) (fun f => D (L f)) hz ha hm hi
  refine ⟨j, h, fun i => ?_⟩
  have e : L (P.relation i) = P.basisDeriv i :=
    funext fun l => (P.basisDeriv_apply i l).symm
  have h0 : v.comp φ.toRingHom (P.relation i) = 0 :=
    (congrArg v (P.aeval_val_relation i)).trans (map_zero _)
  simpa only [e, hd, h0, map_zero, zero_add] using h' (P.relation i)

def degreeBound (P : Algebra.SubmersivePresentation k A ι σ) : ℕ :=
  (∏ i, P.relation i).totalDegree

theorem smooth_root [ExpChar K p] (v : A →+* K) {z : A} (hz : v z ≠ 0) :
    ∃ ρ : RootMap A (p^e), v (ρ.val z) ≠ 0 ∧
      ∀ f : MvPolynomial ι k, ∃ g : MvPolynomial ι k,
        ρ.val (aeval P.val f) = aeval P.val g ∧
        p^e * g.totalDegree ≤ p^e * degreeBound P + f.totalDegree := by
  obtain ⟨j, hj, he⟩ := smooth_jet P v
  obtain ⟨s, hs⟩ := P.aeval_val_surjective z
  obtain ⟨b, hb, hn⟩ := ex_nonzero p e P.relation s j he (by rwa [hj, hs])
  let φ := (aeval P.val : MvPolynomial ι k →ₐ[k] A).toRingHom
  have hk : Ideal.span (Set.range P.relation) = RingHom.ker φ :=
    P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val
  obtain ⟨ρ, hr⟩ := projection_root p e P.relation b hb φ P.aeval_val_surjective hk
  refine ⟨ρ, ?_, fun f => ⟨projection p e P.relation b f, hr f, ?_⟩⟩
  · rw [hj] at hn
    rw [← hs]
    change v (ρ.val (φ s)) ≠ 0
    rw [hr]
    exact hn
  · refine (ex_degree p e b _).trans ((totalDegree_mul _ _).trans ?_)
    apply Nat.add_le_add_right
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

end Smooth

end DiminishedReduction.Fedder
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open MvPolynomial Filter

variable {k A ι σ τ : Type} [Field k] [CommRing A] [Algebra k A]

def Bnd (k : Type) [Field k] {A ι : Type} [CommRing A] [Algebra k A]
    (x : ι → A) (n : ℕ) (a : A) : Prop :=
  ∃ P : MvPolynomial ι k, aeval x P = a ∧ P.totalDegree ≤ n

namespace Bnd

variable {x : ι → A} {m n : ℕ} {a b : A}

theorem mono (h : Bnd k x m a) (hle : m ≤ n) : Bnd k x n a := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p, rfl, hp.trans hle⟩

theorem const (x : ι → A) (c : k) : Bnd k x 0 (algebraMap k A c) :=
  ⟨C c, aeval_C _ _, (totalDegree_C _).le⟩

theorem one (k : Type) [Field k] [Algebra k A] (x : ι → A) : Bnd k x 0 1 :=
  ⟨1, map_one _, (totalDegree_one).le⟩

theorem zero (k : Type) [Field k] [Algebra k A] (x : ι → A) (n : ℕ) : Bnd k x n 0 :=
  ⟨0, map_zero _, by simp⟩

theorem gen (k : Type) [Field k] [Algebra k A] (x : ι → A) (i : ι) : Bnd k x 1 (x i) :=
  ⟨X i, aeval_X _ _, (totalDegree_X _).le⟩

theorem add (ha : Bnd k x n a) (hb : Bnd k x n b) : Bnd k x n (a+b) := by
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  exact ⟨p+q, map_add _ _ _, (totalDegree_add _ _).trans (max_le hp hq)⟩

theorem mul (ha : Bnd k x m a) (hb : Bnd k x n b) : Bnd k x (m+n) (a*b) := by
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  exact ⟨p*q, map_mul _ _ _, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)⟩

theorem pow (ha : Bnd k x m a) (l : ℕ) : Bnd k x (l*m) (a^l) := by
  obtain ⟨p, rfl, hp⟩ := ha
  exact ⟨p^l, map_pow _ _ _, (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp)⟩

theorem sum {s : Finset σ} {f : σ → A} (h : ∀ i ∈ s, Bnd k x n (f i)) :
    Bnd k x n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero k x n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset σ} {f : σ → A} {d : σ → ℕ} (h : ∀ i ∈ s, Bnd k x (d i) (f i)) :
    Bnd k x (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one k x
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem subst {y : σ → A} (hy : ∀ j, Bnd k x m (y j)) (h : Bnd k y n a) :
    Bnd k x (n*m) a := by
  obtain ⟨p, rfl, hp⟩ := h
  suffices ∀ z ∈ p.support, Bnd k x (n*m) (aeval y (monomial z (p.coeff z))) by
    conv => rhs; rw [p.as_sum, map_sum]
    exact sum this
  intro z hz
  rw [aeval_monomial]
  have ht : Bnd k x (∑ j ∈ z.support, z j*m) (∏ j ∈ z.support, y j ^ z j) :=
    prod fun j _ => (hy j).pow _
  refine ((const x (p.coeff z)).mul ht).mono ?_
  rw [zero_add, ← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hz).trans hp)

end Bnd

def Shifts (k : Type) [Field k] {A ι : Type} [CommRing A] [Algebra k A]
    (x : ι → A) (d : ℕ) (f : A) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ g, Bnd k x n g → Bnd k x (n+d) (f*g)

namespace Shifts

variable {x : ι → A} {f : A} {d : ℕ}

theorem of_bnd (h : Bnd k x d f) : Shifts k x d f :=
  Eventually.of_forall fun n _ hg => (h.mul hg).mono (Nat.add_comm d n).le

theorem iter (h : Shifts k x d f) : ∃ N : ℕ, ∀ l : ℕ, Bnd k x (N+l*d) (f^l) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun l => ?_⟩
  induction l with
  | zero => rw [pow_zero]; exact (Bnd.one k x).mono (Nat.zero_le _)
  | succ l ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_succ']
    exact hN _ (Nat.le_add_right _ _) _ ih

theorem of_powers [Fintype ι] (h0 : ∃ n, Bnd k x n f)
    (h : ∀ i, ∃ r : ℕ, Shifts k x (d+r) (f*x i^r)) :
    Shifts k x d f := by
  classical
  obtain ⟨n0, hn0⟩ := h0
  choose r hr using h
  have hj : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ g, Bnd k x n g → Bnd k x (n+(d+r i)) (f*x i^r i*g) :=
    eventually_all.mpr hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 hj
  filter_upwards [eventually_ge_atTop (n0 + N + ∑ i, r i)] with n hn
  rintro g ⟨p, rfl, hp⟩
  conv => rhs; rhs; rw [p.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Bnd.sum fun m hm => ?_
  have hd : m.degree ≤ n := (le_totalDegree hm).trans hp
  by_cases he : ∃ i, r i ≤ m i
  · obtain ⟨i, hi⟩ := he
    have he' : Finsupp.single i (r i) ≤ m := Finsupp.single_le_iff.mpr hi
    obtain ⟨u, hu⟩ := le_iff_exists_add.mp he'
    have hdeg : r i + u.degree ≤ n := by simpa only [hu, map_add, Finsupp.degree_single] using hd
    have hm' : monomial m (p.coeff m) = (X i)^(r i) * monomial u (p.coeff m) := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul, ← hu]
    rw [hm', map_mul, map_pow, aeval_X, ← mul_assoc]
    have hr' : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ => Nat.zero_le (r j))
      (Finset.mem_univ i)
    refine (hN (n-r i) (by omega) i _ ⟨_, rfl, ?_⟩).mono (by omega)
    exact (totalDegree_monomial_le _ _).trans (show u.degree ≤ _ by omega)
  · push Not at he
    have hb : m.degree ≤ ∑ i, r i := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun i _ => (he i).le
    exact (hn0.mul (show Bnd k x m.degree (aeval x (monomial m (p.coeff m))) from
      ⟨_, rfl, totalDegree_monomial_le _ _⟩)).mono (by omega)

end Shifts

structure AtInfinity (k : Type) [Field k] {A ι σ : Type} [CommRing A] [Algebra k A]
    (x : ι → A) (t : σ → A) [Fintype σ] : Prop where
  gen : Function.Surjective (aeval x : MvPolynomial ι k →ₐ[k] A)
  lin : ∀ j, Bnd k x 1 (t j)
  rel : ∀ i, ∃ (r : ℕ) (f : σ → A), x i ^ (r+1) = ∑ j, t j * f j ∧ ∀ j, Bnd k x r (f j)

namespace AtInfinity

variable [Fintype ι] [Fintype σ] {x : ι → A} {t : σ → A} (H : AtInfinity k x t)
    {f : A} {d : ℕ}

include H in
theorem shifts_of_mul (h : ∀ j, Shifts k x (d+1) (f*t j)) : Shifts k x d f := by
  refine Shifts.of_powers ?_ ?_
  · obtain ⟨p, rfl⟩ := H.gen f
    exact ⟨_, p, rfl, le_rfl⟩
  intro i
  obtain ⟨r, u, he, hu⟩ := H.rel i
  refine ⟨r+1, ?_⟩
  have hv : ∀ᶠ n : ℕ in atTop, ∀ j, ∀ g, Bnd k x n g → Bnd k x (n+(d+1)) (f*t j*g) :=
    eventually_all.mpr h
  obtain ⟨N, hn⟩ := eventually_atTop.mp hv
  filter_upwards [eventually_ge_atTop N] with n hN
  intro g hg
  rw [he, Finset.mul_sum, Finset.sum_mul]
  apply Bnd.sum
  intro j _
  rw [← mul_assoc f (t j), mul_assoc (f*t j)]
  exact (hn (r+n) (by omega) j _ ((hu j).mul hg)).mono (by omega)

include H in
theorem shifts_of_poles (h : ∀ j, ∃ r : ℕ, Bnd k x (d+r) (f*t j^r)) : Shifts k x d f := by
  classical
  choose n hn using h
  suffices ∀ (N : ℕ) (n : σ → ℕ), (∑ i, n i) ≤ N → ∀ (d : ℕ) (f : A),
      (∀ j, Bnd k x (d+n j) (f*t j^n j)) → Shifts k x d f from this _ n le_rfl d f hn
  intro N
  induction N with
  | zero =>
    intro n hn d f hf
    by_cases hσ : Nonempty σ
    · let j := hσ.some
      have hj : n j = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun i _ => Nat.zero_le (n i))
          (Finset.mem_univ j)).trans hn)
      apply Shifts.of_bnd
      simpa [hj] using hf j
    · exact H.shifts_of_mul (fun i => (hσ ⟨i⟩).elim)
  | succ N ih =>
    intro n hn d f hf
    by_cases he : ∃ i, n i = 0
    · obtain ⟨i, hi⟩ := he
      apply Shifts.of_bnd
      simpa [hi] using hf i
    push Not at he
    apply H.shifts_of_mul
    intro j
    let n' := fun i => if i = j then n i - 1 else n i
    have hlt : (∑ i, n' i) < ∑ i, n i := by
      apply Finset.sum_lt_sum
      · intro i _
        dsimp [n']; split <;> omega
      · exact ⟨j, Finset.mem_univ _, by simp [n']; have := he j; omega⟩
    apply ih n' (by omega)
    intro i
    by_cases hij : i = j
    · subst i
      have hj : n' j + 1 = n j := by simp [n', Nat.one_le_iff_ne_zero.mpr (he j)]
      rw [mul_assoc, ← pow_succ', show d+1+n' j = d+(n' j+1) by omega, hj]
      exact hf j
    · have he' : n' i = n i := if_neg hij
      rw [he', mul_right_comm]
      exact ((hf i).mul (H.lin j)).mono (by omega)

include H in
theorem growth (h : ∀ j, ∃ r : ℕ, Bnd k x (d+r) (f*t j^r)) :
    ∃ N : ℕ, ∀ l : ℕ, Bnd k x (N+l*d) (f^l) :=
  (H.shifts_of_poles h).iter

end AtInfinity

section Charts

variable {B D : Type} [CommRing B] [CommRing D] [Algebra k B] [Algebra k D]

structure Change (k : Type) [Field k] {A B D ι σ : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra k A] [Algebra k B] [Algebra k D] (x : ι → A) (t : A)
    (r : A →ₐ[k] B) (y : σ → D) (s : D →ₐ[k] B) : Prop where
  lin : Bnd k x 1 t
  coord : ∀ j, ∃ a, Bnd k x 1 a ∧ r a = r t * s (y j)
  kill : ∀ a b, r a = r b → ∃ n : ℕ, t ^ n * a = t ^ n * b
  lift : ∀ b, ∃ (n : ℕ) (a : A), r a = r t ^ n * b

namespace Change

variable {x : ι → A} {t : A} {r : A →ₐ[k] B} {y : σ → D} {s : D →ₐ[k] B}
    (H : Change k x t r y s)

theorem clear_of_linear (hl : Bnd k x 1 t)
    (hc : ∀ j, ∃ a, Bnd k x 1 a ∧ r a = r t * s (y j))
    {m : ℕ} {d : D} (hd : Bnd k y m d) :
    ∃ a, Bnd k x m a ∧ r a = r t ^ m * s d := by
  classical
  obtain ⟨p, rfl, hp⟩ := hd
  choose g hg he using hc
  let b (z : σ →₀ ℕ) := aeval g (monomial z (p.coeff z)) * t ^ (m-z.degree)
  refine ⟨∑ z ∈ p.support, b z, ?_, ?_⟩
  · refine Bnd.sum fun z hz => ?_
    have hz' : z.degree ≤ m := (le_totalDegree hz).trans hp
    have ht : Bnd k g z.degree (aeval g (monomial z (p.coeff z))) :=
      ⟨_, rfl, totalDegree_monomial_le _ _⟩
    exact ((Bnd.subst hg ht).mul (hl.pow _)).mono (by omega)
  · rw [map_sum]
    conv_rhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have hz' : z.degree ≤ m := (le_totalDegree hz).trans hp
    dsimp only [b]
    rw [map_mul, map_pow, aeval_monomial, aeval_monomial, map_mul, map_mul, r.commutes, s.commutes]
    simp only [Finsupp.prod, map_prod, map_pow, he, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
    rw [show r t ^ m = r t ^ z.degree * r t ^ (m-z.degree) by
      rw [← pow_add, Nat.add_sub_of_le hz']]
    ring

include H in
theorem clear {m : ℕ} {d : D} (hd : Bnd k y m d) :
    ∃ a, Bnd k x m a ∧ r a = r t ^ m * s d :=
  clear_of_linear H.lin H.coord hd

include H in
theorem pole {f : A} {g : D} (hd : Function.Surjective (aeval y : MvPolynomial σ k →ₐ[k] D))
    {u : B} {n d c : ℕ} {a : A} {l : ℕ} (ha : r a = r t ^ l * u) (hb : Bnd k x c a)
    (he : r f = u ^ n * r t ^ d * s g) :
    ∃ j : ℕ, Bnd k x ((n*c+d)+j) (f*t^j) := by
  obtain ⟨P, rfl⟩ := hd g
  let m := P.totalDegree
  obtain ⟨b, hbound, hrel⟩ := H.clear (d := aeval y P) (m := m) ⟨P, rfl, le_rfl⟩
  have eq : r (f*t^(l*n+m)) = r (a^n*t^d*b) := by
    rw [map_mul, map_pow, he, map_mul, map_mul, map_pow, ha, map_pow, hrel,
      mul_pow, pow_add, pow_mul]
    ring
  obtain ⟨e, heq⟩ := H.kill _ _ eq
  refine ⟨(l*n+m)+e, ?_⟩
  rw [pow_add, ← mul_assoc, mul_comm _ (t^e), heq]
  exact ((H.lin.pow e).mul (((hb.pow n).mul (H.lin.pow d)).mul hbound)).mono (by omega)

end Change
end Charts

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open MvPolynomial Fedder

variable {k A B D ι σ : Type} [Field k] [CommRing A] [CommRing B] [CommRing D]
    [Algebra k A] [Algebra k B] [Algebra k D]

section Localization

variable {q : ℕ} {t : A} {r : A →ₐ[k] B} {ρ : RootMap A q}

def Acts (t : A) (r : A →ₐ[k] B) (ρ : RootMap A q) (x y : B) : Prop :=
  ∃ (n : ℕ) (a : A), r a = r t ^ (n*q) * x ∧ r (ρ.val a) = r t ^ n * y

namespace Acts

variable {x y z w : B}

theorem of_val (t : A) (r : A →ₐ[k] B) (ρ : RootMap A q) (a : A) :
    Acts t r ρ (r a) (r (ρ.val a)) :=
  ⟨0, a, by simp, by simp⟩

theorem raise (h : Acts t r ρ x y) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ a, r a = r t ^ (m*q) * x ∧ r (ρ.val a) = r t ^ m * y := by
  obtain ⟨n, a, ha, he⟩ := h
  refine ⟨n, fun m hm => ⟨(t^(m-n))^q*a, ?_, ?_⟩⟩
  · rw [map_mul, map_pow, map_pow, ha, ← pow_mul, ← mul_assoc, ← pow_add, ← add_mul,
      Nat.sub_add_cancel hm]
  · rw [ρ.pull_out, map_mul, map_pow, he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

theorem add (h : Acts t r ρ x y) (g : Acts t r ρ z w) : Acts t r ρ (x+z) (y+w) := by
  obtain ⟨n, hn⟩ := h.raise
  obtain ⟨m, hm⟩ := g.raise
  obtain ⟨a, ha, ea⟩ := hn _ (le_max_left n m)
  obtain ⟨b, hb, eb⟩ := hm _ (le_max_right n m)
  exact ⟨max n m, a+b, by rw [map_add, ha, hb, mul_add],
    by rw [map_add, map_add, ea, eb, mul_add]⟩

theorem sum {S : Finset ι} {f g : ι → B} (h : ∀ i ∈ S, Acts t r ρ (f i) (g i)) :
    Acts t r ρ (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using of_val t r ρ 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem scale (h : Acts t r ρ x y) (z : B)
    (lift : ∀ b, ∃ (m : ℕ) (a : A), r a = r t ^ m * b) :
    Acts t r ρ (z^q*x) (z*y) := by
  obtain ⟨n, a, ha, ea⟩ := h
  obtain ⟨m, b, hb⟩ := lift z
  refine ⟨m+n, b^q*a, ?_, ?_⟩
  · rw [map_mul, map_pow, hb, ha, mul_pow, add_mul, pow_add, pow_mul, pow_mul, mul_mul_mul_comm]
  · rw [ρ.pull_out, map_mul, hb, ea, pow_add, mul_mul_mul_comm]

theorem unique (h : Acts t r ρ x y) (g : Acts t r ρ x z) (hq : 0 < q)
    (hu : IsUnit (r t)) (kill : ∀ a b, r a = r b → ∃ n : ℕ, t ^ n * a = t ^ n * b) : y = z := by
  obtain ⟨n, hn⟩ := h.raise
  obtain ⟨m, hm⟩ := g.raise
  obtain ⟨a, ha, ea⟩ := hn _ (le_max_left n m)
  obtain ⟨b, hb, eb⟩ := hm _ (le_max_right n m)
  obtain ⟨l, hl⟩ := kill a b (ha.trans hb.symm)
  have he : (t^l)^q*a = (t^l)^q*b := by
    rw [← pow_mul, ← Nat.sub_add_cancel (Nat.le_mul_of_pos_right l hq), pow_add, mul_assoc,
      mul_assoc, hl]
  have hw := congrArg (fun c => r (ρ.val c)) he
  rw [ρ.pull_out, ρ.pull_out, map_mul, map_mul, map_pow, ea, eb] at hw
  exact (hu.pow _).mul_left_cancel ((hu.pow _).mul_left_cancel hw)

end Acts

end Localization

def Contract (k : Type) [Field k] {A ι : Type} [CommRing A] [Algebra k A]
    (x : ι → A) (c : ℕ) {q : ℕ} (ρ : RootMap A q) : Prop :=
  ∀ (a : A) (m : ℕ), Bnd k x (q*m) a → Bnd k x (c*(m+1)) (ρ.val a)

theorem smooth_contract [Fintype ι] [Fintype σ] {τ : Type} [Fintype τ]
    (x : ι → A) (P : Algebra.SubmersivePresentation k A τ σ)
    {l h D : ℕ} (hgen : ∀ i, Bnd k P.val l (x i)) (hval : ∀ i, Bnd k x h (P.val i))
    (hdeg : degreeBound P ≤ D) (p e : ℕ) [ExpChar k p] [PerfectRing k p]
    {K : Type} [Field K] [ExpChar K p] (v : A →+* K) {a : A} (ha : v a ≠ 0) :
    ∃ ρ : RootMap A (p^e), v (ρ.val a) ≠ 0 ∧ Contract k x ((D+l)*h) ρ := by
  obtain ⟨ρ, hρ, ht⟩ := smooth_root p e P v ha
  refine ⟨ρ, hρ, fun b m hb => ?_⟩
  obtain ⟨u, hu, hdu⟩ := Bnd.subst hgen hb
  obtain ⟨w, hw, hdw⟩ := ht u
  rw [← hu, hw]
  have hle : w.totalDegree ≤ (D+l)*(m+1) := by
    apply Nat.le_of_mul_le_mul_left _ (qpos k p e)
    calc
      _ ≤ _ := hdw
      _ ≤ p^e*D + p^e*m*l := Nat.add_le_add (Nat.mul_le_mul_left _ hdeg) hdu
      _ ≤ _ := by nlinarith [Nat.zero_le (p^e*D*m + p^e*l)]
  exact (Bnd.subst hval (show Bnd k P.val ((D+l)*(m+1)) (aeval P.val w) from
    ⟨w, rfl, hle⟩)).mono (by rw [mul_right_comm])

theorem box_bound [Fintype σ] {q L : ℕ} (hq : 0 < q) (hL : Fintype.card σ ≤ L)
    (b : σ →₀ ℕ) (hb : b ∈ box σ q) (y : σ → D) :
    Bnd k y (q*L) (aeval y (monomial b (1 : k))) := by
  refine ⟨_, rfl, (totalDegree_monomial_le _ _).trans ?_⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _i : σ, q := Finset.sum_le_sum fun i _ => ((mem_box hq _).mp hb i).le
    _ = q * Fintype.card σ := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hL

theorem contract_overlap [Fintype σ] {x : ι → A} {t : A} {r : A →ₐ[k] B}
    {y : σ → D} {u : D} {s : D →ₐ[k] B}
    (H : Change k x t r y s) (G : Change k y u s x r) (hi : r t * s u = 1)
    (p e : ℕ) [ExpChar k p] [PerfectRing k p] {f : A} {g : D} {z : B}
    (he : s g = z ^ (p^e) * r f) {ρ : RootMap A (p^e)}
    {c d L : ℕ} (hρ : Contract k x c ρ) (hL : Fintype.card σ ≤ L)
    (hg : Bnd k y (p^e*d) g) :
    ∃ w : D, Bnd k y (L+(d+c*(L+1))) w ∧
      s w = s u ^ (c*(L+1)) * (z * r (ρ.val f)) := by
  classical
  obtain ⟨P, rfl, hd⟩ := hg
  let m (b : σ →₀ ℕ) := aeval y (monomial b (1 : k))
  let v (b : σ →₀ ℕ) := aeval y (extract p e b P)
  let S := box σ (p^e)
  have hq := qpos k p e
  have hm : ∀ b ∈ S, ∃ w, Bnd k y (c*(L+1)) w ∧
      Acts t r ρ ((s u ^ (c*(L+1)))^(p^e) * s (m b)) (s u ^ L * s w) := by
    intro b hb
    obtain ⟨a, ha, ea⟩ := H.clear (box_bound (k := k) hq hL b hb y)
    obtain ⟨w, hw, ew⟩ := G.clear (hρ _ L ha)
    refine ⟨w, hw, ?_⟩
    have hm' : Acts t r ρ (s (m b)) (s u ^ L * r (ρ.val a)) := by
      refine ⟨L, a, by rw [mul_comm L]; exact ea, ?_⟩
      rw [← mul_assoc, ← mul_pow, hi, one_pow, one_mul]
    rw [ew, mul_left_comm (s u ^ L)]
    exact hm'.scale _ H.lift
  choose! w hw ha using hm
  let F := ∑ b ∈ S, v b * w b
  refine ⟨u^L * F, ?_, ?_⟩
  · refine ((G.lin.pow L).mul (Bnd.sum (fun b hb => Bnd.mul (m := d) ?_ (hw b hb)))).mono (by omega)
    exact ⟨_, rfl, Nat.le_of_mul_le_mul_left ((ex_degree p e b P).trans hd) hq⟩
  · have htot := Acts.sum (fun b hb => (ha b hb).scale (s (v b)) H.lift)
    have hleft : ∑ b ∈ S, s (v b) ^ (p^e) * ((s u ^ (c*(L+1)))^(p^e) * s (m b)) =
        (s u ^ (c*(L+1)))^(p^e) * (z^(p^e) * r f) := by
      rw [← he]
      conv_rhs => rhs; rhs; rhs; rw [decompose p e P]
      rw [map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [v, m, map_mul, map_pow, mul_left_comm]
    have hright : ∑ b ∈ S, s (v b) * (s u ^ L * s (w b)) = s (u^L * F) := by
      simp only [F, map_mul, map_pow, map_sum, Finset.mul_sum, mul_left_comm]
    rw [hleft, hright] at htot
    exact htot.unique (((Acts.of_val t r ρ f).scale z H.lift).scale _ H.lift)
      hq (IsUnit.of_mul_eq_one _ hi) H.kill

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
structure SmoothBound (k : Type) [Field k] {A ι : Type} [CommRing A] [Algebra k A]
    (x : ι → A) (C : ℕ) : Prop where
  cert : ∃ (l h D : ℕ) (τ σ : Type) (_ : Fintype τ) (_ : Fintype σ)
      (P : Algebra.SubmersivePresentation k A τ σ),
    (∀ i, Bnd k P.val l (x i)) ∧ (∀ i, Bnd k x h (P.val i)) ∧ (∏ i, P.relation i).totalDegree ≤ D ∧ (D+l)*h ≤ C

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open Filter MvPolynomial Fedder

variable {k ι τ : Type} [Field k] [Fintype ι] [Fintype τ]
    {A : ι → Type} {B : ι → ι → Type} [∀ i, CommRing (A i)] [∀ i j, CommRing (B i j)]
    [∀ i, Algebra k (A i)] [∀ i j, Algebra k (B i j)]
    {x : ∀ i, τ → A i} {t : ∀ i, ι → A i}
    {r : ∀ i j, A i →ₐ[k] B i j} {s : ∀ i j, A j →ₐ[k] B i j}
    {d : ∀ i j, B i j} {c : ℕ}

structure Charts (k : Type) [Field k] {ι τ : Type} [Fintype ι]
    {A : ι → Type} {B : ι → ι → Type} [∀ i, CommRing (A i)] [∀ i j, CommRing (B i j)]
    [∀ i, Algebra k (A i)] [∀ i j, Algebra k (B i j)]
    (x : ∀ i, τ → A i) (t : ∀ i, ι → A i)
    (r : ∀ i j, A i →ₐ[k] B i j) (s : ∀ i j, A j →ₐ[k] B i j)
    (d : ∀ i j, B i j) (c : ℕ) : Prop where
  infinity : ∀ i, AtInfinity k (x i) (t i)
  left : ∀ i j, Change k (x i) (t i j) (r i j) (x j) (s i j)
  right : ∀ i j, Change k (x j) (t j i) (s i j) (x i) (r i j)
  inv : ∀ i j, s i j (t j i) * r i j (t i j) = 1
  bound : ∀ i j, ∃ (l : ℕ) (a : A i), r i j a = r i j (t i j) ^ l * d i j ∧ Bnd k (x i) c a

def Fits (t : ∀ i, ι → A i) (r : ∀ i j, A i →ₐ[k] B i j) (s : ∀ i j, A j →ₐ[k] B i j)
    (d : ∀ i j, B i j) (n m : ℕ) (f : ∀ i, A i) : Prop :=
  ∀ i j, r i j (f i) = d i j ^ n * r i j (t i j) ^ m * s i j (f j)

omit [Fintype ι] in
theorem Fits.add {n m a b : ℕ} {f g : ∀ i, A i} (hf : Fits t r s d n m f)
    (hg : Fits t r s d a b g) : Fits t r s d (n+a) (m+b) (fun i => f i * g i) := by
  intro i j
  rw [map_mul, map_mul, hf, hg, pow_add, pow_add]
  ring

omit [Fintype ι] in
theorem Fits.scale {n m : ℕ} {f : ∀ i, A i} (hf : Fits t r s d n m f) (l : ℕ) :
    Fits t r s d (n*l) (m*l) (fun i => (f i)^l) := by
  intro i j
  rw [map_pow, map_pow, hf, mul_pow, mul_pow, pow_mul, pow_mul]

namespace Charts

variable (H : Charts k x t r s d c)

include H in
theorem growth {n m : ℕ} {f : ∀ i, A i} (hf : Fits t r s d n m f) :
    ∃ N : ℕ, ∀ i l, Bnd k (x i) (N + l*(n*c+m)) ((f i)^l) := by
  have hu (i : ι) : ∃ N : ℕ, ∀ l, Bnd k (x i) (N + l*(n*c+m)) ((f i)^l) := by
    apply (H.infinity i).growth
    intro j
    obtain ⟨l, a, ha, hb⟩ := H.bound i j
    exact (H.left i j).pole (H.infinity j).gen ha hb (hf i j)
  choose N hN using hu
  exact ⟨Finset.univ.sup N, fun i l => (hN i l).mono
    (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) _)⟩

variable {o : ι} {K : Type} [Field K] (v : A o →+* K)

include H in
theorem bounded (n : ℕ)
    (h : ∀ᶠ m : ℕ in atTop, ∃ f, Fits t r s d (n*m) (2*m) f ∧ v (f o) ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∃ f, Fits t r s d (n*q) (2*q) f ∧ v (f o) ≠ 0 ∧
      ∀ i, Bnd k (x i) (q*(n*c+3)) (f i) := by
  classical
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  have hpos := (hm m le_rfl).2
  obtain ⟨f, hf, he⟩ := (hm m le_rfl).1
  obtain ⟨N, hN⟩ := H.growth hf
  have aux (a : Fin m) := (hm (m+a.val) (Nat.le_add_right ..)).1
  choose g hg he' using aux
  have aux' (w : Fin m × ι) := (H.infinity w.2).gen (g w.1 w.2)
  choose P hP using aux'
  let M := Finset.univ.sup (fun w => (P w).totalDegree)
  filter_upwards [eventually_ge_atTop (m+N+M)] with q hq
  let l := (q-m)/m
  let a : Fin m := ⟨(q-m)%m, Nat.mod_lt _ hpos⟩
  have hq' : m*l + (m+a.val) = q := by
    change m*((q-m)/m) + (m+(q-m)%m) = q
    have := Nat.div_add_mod (q-m) m
    omega
  refine ⟨fun i => (f i)^l * g a i, ?_, ?_, fun i => ?_⟩
  · have hfit := (hf.scale l).add (hg a)
    rwa [mul_assoc, mul_assoc 2, ← mul_add, ← mul_add, hq'] at hfit
  · rw [map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ he) (he' a)
  · have hb : Bnd k (x i) M (g a i) :=
      ⟨P (a,i), hP (a,i), Finset.le_sup (f := fun w => (P w).totalDegree)
        (Finset.mem_univ (a,i))⟩
    refine ((hN i l).mul hb).mono ?_
    rw [show l*(n*m*c+2*m) = m*l*(n*c+2) by ring, Nat.mul_add q _ 3]
    have hle := Nat.mul_le_mul_right (n*c+2) (show m*l ≤ q by omega)
    rw [Nat.mul_add q _ 2] at hle
    omega

include H in
theorem compress (n p C : ℕ) [ExpChar k p] [PerfectRing k p] (hp : 1 < p)
    (h : ∀ᶠ m : ℕ in atTop, ∃ f, Fits t r s d (n*m) (2*m) f ∧ v (f o) ≠ 0)
    (hc : ∀ (e : ℕ) (a : A o), v a ≠ 0 → ∃ ρ : RootMap (A o) (p^e),
      v (ρ.val a) ≠ 0 ∧ Contract k (x o) C ρ) :
    ∃ (a : A o) (w : ∀ i, A i), v a ≠ 0 ∧ Bnd k (x o) (C*(n*c+3+1)) a ∧
      (∀ i, Bnd k (x i) (Fintype.card τ + (n*c+3+C*(Fintype.card τ+1))) (w i)) ∧
      ∀ i, r i o (w i) =
        d i o ^ n * r i o (t i o) ^ (C*(Fintype.card τ+1)+2) * s i o a := by
  classical
  obtain ⟨e, f, hf, he, hb⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually (H.bounded v n h)).exists
  obtain ⟨ρ, hρ, ht⟩ := hc e _ he
  have aux (i : ι) : r i o (f i) = (d i o ^ n * r i o (t i o) ^ 2) ^ (p^e) * s i o (f o) := by
    rw [hf, mul_pow, ← pow_mul, ← pow_mul]
  have each (i : ι) := contract_overlap (H.right i o) (H.left i o) (H.inv i o) p e
    (aux i) ht le_rfl (hb i)
  choose w hw hw' using each
  refine ⟨ρ.val (f o), w, hρ, ht _ _ (hb o), hw, fun i => ?_⟩
  rw [hw', pow_add]
  ring

end Charts

theorem SmoothBound.contract {A : Type} [CommRing A] [Algebra k A]
    {x : τ → A} {C : ℕ} (hs : SmoothBound k x C) (p : ℕ) [ExpChar k p] [PerfectRing k p]
    {K : Type} [Field K] [ExpChar K p] (v : A →+* K)
    (e : ℕ) (a : A) (ha : v a ≠ 0) :
    ∃ ρ : RootMap A (p^e), v (ρ.val a) ≠ 0 ∧ Contract k x C ρ := by
  obtain ⟨l, h, D, τ, σ, _, _, P, hl, hh, hd, he⟩ := hs.cert
  obtain ⟨ρ, hρ, ht⟩ := smooth_contract x P hl hh hd p e v ha
  exact ⟨ρ, hρ, fun b m hb => (ht _ m hb).mono (Nat.mul_le_mul_right _ he)⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open Filter

abbrev large := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

theorem large_top : large ≤ atTop := Ultrafilter.of_le _

theorem large_choice {ι : Type} [Finite ι] {P : ℕ → ι → Prop}
    (h : ∀ᶠ n in large, ∃ i, P n i) : ∃ i, ∀ᶠ n in large, P n i := by
  by_contra! he
  have hh : ∀ᶠ n in large, ∀ i, ¬ P n i :=
    eventually_all.mpr he
  obtain ⟨n, ⟨i, hi⟩, hn⟩ := (h.and hh).exists
  exact hn _ hi

def smallIdeal (A : ℕ → Type) [∀ n, CommRing (A n)] : Ideal (∀ n, A n) where
  carrier := {a | ∀ᶠ n in large, a n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro a b ha hb
    change ∀ᶠ n in large, (a+b) n = 0
    filter_upwards [show ∀ᶠ n in large, a n = 0 from ha,
      show ∀ᶠ n in large, b n = 0 from hb] with n h g using by simp [h,g]
  smul_mem' := by
    intro a b hb
    change ∀ᶠ n in large, (a • b) n = 0
    filter_upwards [show ∀ᶠ n in large, b n = 0 from hb] with n h using by simp [h]

abbrev Ultra (A : ℕ → Type) [∀ n, CommRing (A n)] := (∀ n, A n) ⧸ smallIdeal A

namespace Ultra

variable {A B : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, CommRing (B n)]

def lim (A : ℕ → Type) [∀ n, CommRing (A n)] : (∀ n, A n) →+* Ultra A :=
  Ideal.Quotient.mk (smallIdeal A)

theorem onto : Function.Surjective (lim A) := Ideal.Quotient.mk_surjective

theorem eq {f g : ∀ n, A n} : lim A f = lim A g ↔ ∀ᶠ n in large, f n = g n := by
  rw [lim, Ideal.Quotient.eq]
  change (∀ᶠ n in large, (f-g) n = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem zero {f : ∀ n, A n} : lim A f = 0 ↔ ∀ᶠ n in large, f n = 0 := by
  rw [← map_zero (lim A)]
  exact eq

theorem ne {f : ∀ n, A n} : lim A f ≠ 0 ↔ ∀ᶠ n in large, f n ≠ 0 :=
  zero.not.trans Ultrafilter.eventually_not.symm

def on (g : ∀ n, A n →+* B n) : Ultra A →+* Ultra B :=
  Ideal.Quotient.lift (smallIdeal A)
    ((lim B).comp (RingHom.pi (fun n => (g n).comp (Pi.evalRingHom A n)))) (by
      intro a ha
      apply zero.mpr
      filter_upwards [show ∀ᶠ n in large, a n = 0 from ha] with n hn
      change g n (a n) = 0
      rw [hn, map_zero])

theorem on_lim (g : ∀ n, A n →+* B n) (a : ∀ n, A n) :
    on g (lim A a) = lim B (fun n => g n (a n)) := rfl

def diag {R : Type} [CommRing R] (g : ∀ n, R →+* A n) : R →+* Ultra A :=
  (lim A).comp (RingHom.pi g)

theorem diag_apply {R : Type} [CommRing R] (g : ∀ n, R →+* A n) (a : R) :
    diag g a = lim A (fun n => g n a) := rfl

instance field (k : ℕ → Type) [∀ n, Field (k n)] : Field (Ultra k) := by
  apply IsField.toField
  refine ⟨⟨1, 0, ?_⟩, mul_comm, ?_⟩
  · rw [← map_one (lim k)]
    exact ne.mpr (Eventually.of_forall fun _ => one_ne_zero)
  · intro a ha
    obtain ⟨a, rfl⟩ := onto a
    refine ⟨lim k (fun n => (a n)⁻¹), ?_⟩
    rw [← map_mul, ← map_one (lim k)]
    exact eq.mpr ((ne.mp ha).mono fun _ h => mul_inv_cancel₀ h)

open Cardinal

theorem lower {k : ℕ → Type} [∀ n, Field (k n)] (j : ∀ n, (Fin n → Bool) ↪ k n) :
    continuum ≤ #(Ultra k) := by
  let f (b : ℕ → Bool) := lim k (fun n => j n (fun i => b i.val))
  have hf : Function.Injective f := by
    intro b c h
    funext i
    obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop i).filter_mono large_top |>.and (eq.mp h)).exists
    exact congrFun ((j n).injective he) ⟨i, hn⟩
  simpa only [mk_arrow, mk_bool, mk_nat, lift_id, two_power_aleph0] using mk_le_of_injective hf

theorem card {k : ℕ → Type} [∀ n, Field (k n)] [∀ n, Countable (k n)]
    (j : ∀ n, (Fin n → Bool) ↪ k n) : #(Ultra k) = continuum := by
  refine le_antisymm ((mk_le_of_surjective onto).trans ?_) (lower j)
  choose e he using (fun n => Countable.exists_injective_nat (k n))
  let f (b : ∀ i, k i) := fun n => e n (b n)
  have hf : Function.Injective f := by
    intro b c h
    exact funext fun n => (he n) (congrFun h n)
  simpa only [mk_arrow, mk_nat, lift_id, aleph0_power_aleph0] using mk_le_of_injective hf

end Ultra

open Cardinal

theorem complex_equiv_aux {R L : Type} [CommRing R] [IsDomain R] [Field L] [IsAlgClosed L]
    [Algebra R L] [Algebra R ℂ] [FaithfulSMul R L] [FaithfulSMul R ℂ]
    [Countable R] (hc : #L = continuum) : Nonempty (L ≃ₐ[R] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R ℂ
  have hst : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hc]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum), hc, mk_complex]
  obtain ⟨e⟩ := Cardinal.eq.mp hst
  let φ : Algebra.adjoin R (Set.range (Subtype.val : s → L)) ≃ₐ[R]
      Algebra.adjoin R (Set.range (Subtype.val : t → ℂ)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let ψ := IsAlgClosure.equivOfEquiv L ℂ φ.toRingEquiv
  refine ⟨{ ψ with commutes' := ?_ }⟩
  intro r
  have h := IsAlgClosure.equivOfEquiv_algebraMap L ℂ φ.toRingEquiv
    (algebraMap R (Algebra.adjoin R (Set.range (Subtype.val : s → L))) r)
  rw [AlgEquiv.coe_ringEquiv, φ.commutes] at h
  exact h

theorem complex_equiv {R F : Type} [CommRing R] [IsDomain R] [Field F] [Countable R]
    (r : R →+* F) (hr : Function.Injective r) (e : R →+* ℂ) (he : Function.Injective e)
    (hc : #F = continuum) :
    ∃ f : F →+* ℂ, f.comp r = e ∧
      letI := f.toAlgebra
      Algebra.IsAlgebraic F ℂ := by
  let L := AlgebraicClosure F
  have hL : #L = continuum := by
    apply le_antisymm
    · exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
        (max_le hc.le aleph0_lt_continuum.le)
    · exact hc.ge.trans (mk_le_of_injective (algebraMap F L).injective)
  have hh : ∃ ψ : L ≃+* ℂ, ∀ a, ψ (algebraMap F L (r a)) = e a := by
    let := e.toAlgebra
    let := ((algebraMap F L).comp r).toAlgebra
    have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective ..).mpr
      ((algebraMap F L).injective.comp hr)
    have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective ..).mpr he
    obtain ⟨ψ⟩ := complex_equiv_aux (R := R) hL
    exact ⟨ψ.toRingEquiv, ψ.commutes⟩
  obtain ⟨ψ, hψ⟩ := hh
  let f := ψ.toRingHom.comp (algebraMap F L)
  refine ⟨f, RingHom.ext hψ, ?_⟩
  let := f.toAlgebra
  let θ : ℂ →ₐ[F] L := { ψ.symm.toRingHom with commutes' := fun a => ψ.symm_apply_apply _ }
  exact Algebra.IsAlgebraic.of_injective θ θ.injective

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory Filter

theorem finiteField (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hP
    by_cases he : P = ⊥
    · subst P
      refine le_antisymm (fun x hx => ?_) bot_le
      change x = 0
      rcases Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3) with h|h <;> omega
    have := hP.isMaximal he
    exact Ideal.jacobson_eq_self_of_isMaximal
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  have := ringChar.charP K
  have hne : NeZero (ringChar K) := by
    constructor
    intro he
    have h : CharP K 0 := he ▸ ringChar.charP K
    have := CharP.charP_to_charZero K
    exact Int.not_isField (isField_of_isIntegral_of_isField (S := K)
      (R := ℤ) (by simpa using (Int.cast_injective (α := K))) (Semifield.toIsField K))
  let := ZMod.algebra K (ringChar K)
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

variable {R : Type} [CommRing R]

abbrev ground (R : Type) [CommRing R] := Spec (CommRingCat.of R)

abbrev kappa (s : PrimeSpectrum R) := (ground R).residueField s
instance kappaField (s : PrimeSpectrum R) : Field (kappa s) :=
  inferInstanceAs (Field ((ground R).residueField (show ground R from s)))

def reduce (s : PrimeSpectrum R) : R →+* kappa s :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of R) s).commRingCatIsoToRingEquiv.symm.toRingHom.comp
    (algebraMap R s.asIdeal.ResidueField)

theorem spec_reduce (s : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (reduce s)) = (ground R).fromSpecResidueField s := by
  erw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) s, ← Spec.map_comp]
  rfl

theorem reduce_zero (s : PrimeSpectrum R) {a : R} : reduce s a = 0 ↔ a ∈ s.asIdeal := by
  change (Scheme.Spec.residueFieldIso (CommRingCat.of R) s).commRingCatIsoToRingEquiv.symm
    (algebraMap R s.asIdeal.ResidueField a) = 0 ↔ _
  rw [map_eq_zero_iff _ (RingEquiv.injective _)]
  exact Ideal.algebraMap_residueField_eq_zero

theorem residue_finite [Algebra.FiniteType ℤ R] {s : PrimeSpectrum R}
    (hs : IsClosed ({s} : Set (ground R))) : Finite (kappa s) := by
  have : s.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mp hs
  let : Algebra ℤ s.asIdeal.ResidueField := Ring.toIntAlgebra _
  have hft : Algebra.FiniteType ℤ s.asIdeal.ResidueField :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ R)
      (inferInstance : Algebra.FiniteType R s.asIdeal.ResidueField)
  have := @finiteField s.asIdeal.ResidueField _ hft
  exact Finite.of_injective _ (Scheme.Spec.residueFieldIso (CommRingCat.of R) s).commRingCatIsoToRingEquiv.injective

theorem countableRing [Algebra.FiniteType ℤ R] : Countable R := by
  obtain ⟨ι, _, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType ℤ R)
  exact Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_le_of_surjective hf).trans
    (MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)))

theorem separate [IsDomain R] (S : Finset R) :
    ∃ W : (ground R).Opens, Dense (W : Set (ground R)) ∧ ∀ s ∈ W, Set.InjOn (reduce s) S := by
  classical
  let T := {p : S × S | p.1 ≠ p.2}
  let d (p : T) := p.val.1.val - p.val.2.val
  let a := ∏ p, d p
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ =>
    sub_ne_zero.mpr (fun he => p.property (Subtype.ext he)))
  refine ⟨PrimeSpectrum.basicOpen a, IsOpen.dense (PrimeSpectrum.basicOpen a).isOpen ?_, ?_⟩
  · exact ⟨⟨⊥, Ideal.isPrime_bot⟩, ha⟩
  intro s hs x hx y hy he
  by_contra h
  have he' : reduce s a ≠ 0 := (reduce_zero s).not.mpr hs
  unfold a at he'
  rw [map_prod] at he'
  exact (Finset.prod_ne_zero_iff.mp he' ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun he => h (congrArg Subtype.val he)⟩
    (Finset.mem_univ _)) (by simpa [d, map_sub, sub_eq_zero] using he)

theorem separating_sequence [IsDomain R] [Infinite R] [Countable R] (P : ground R → Prop)
    (h : ∀ W : (ground R).Opens, Dense (W : Set (ground R)) → ∃ s ∈ W, P s) :
    ∃ s : ℕ → PrimeSpectrum R, (∀ n, P (s n)) ∧ (∀ a b : R, a ≠ b →
      ∀ᶠ n in atTop, reduce (s n) a ≠ reduce (s n) b) ∧
      ∀ n, Nonempty ((Fin n → Bool) ↪ kappa (s n)) := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat R
  let j (n : ℕ) : (Fin n → Bool) ↪ R :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding R))
  let S (n : ℕ) := (Finset.range n).image f ∪ Finset.univ.image (j n)
  have aux (n : ℕ) : ∃ s : PrimeSpectrum R, P s ∧ Set.InjOn (reduce s) (S n) := by
    obtain ⟨W, hd, hW⟩ := separate (S n)
    obtain ⟨s, hs, hp⟩ := h W hd
    exact ⟨s, hp, hW s hs⟩
  choose s hs hi using aux
  have hS (i n : ℕ) (h : i < n) : f i ∈ S n :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr h))
  have hJ (n : ℕ) (b : Fin n → Bool) : j n b ∈ S n :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨s, hs, ?_, fun n => ⟨⟨reduce (s n) ∘ j n, ?_⟩⟩⟩
  · intro a b hab
    obtain ⟨i, rfl⟩ := hf a
    obtain ⟨j, rfl⟩ := hf b
    filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n h1 h2 he
    exact hab (hi n (hS i n h1) (hS j n h2) he)
  · intro b c he
    exact (j n).injective (hi n (hJ n b) (hJ n c) he)

end DiminishedReduction
end

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory Filter

variable {R : Type} [CommRing R] [Algebra.FiniteType ℤ R]

structure Sequence (e : R →+* ℂ) (P : ground R → Prop) where
  s : ℕ → PrimeSpectrum R
  closed : ∀ n, IsClosed ({s n} : Set (ground R))
  property : ∀ n, P (s n)
  embedding : Ultra (fun n => kappa (s n)) →+* ℂ
  comm : embedding.comp (Ultra.diag fun n => reduce (s n)) = e
  alg :
    letI := embedding.toAlgebra
    Algebra.IsAlgebraic (Ultra (fun n => kappa (s n))) ℂ

set_option maxHeartbeats 400000 in
theorem dense_failures (e : R →+* ℂ) (he : Function.Injective e) (P : ground R → Prop)
    (hbad : ¬∃ W : (ground R).Opens, Dense (W : Set (ground R)) ∧
      ∀ s ∈ W, IsClosed ({s} : Set (ground R)) → ¬ P s) : Nonempty (Sequence e P) := by
  classical
  have : IsDomain R := he.isDomain e
  have : CharZero R := ⟨fun m n h => by simpa using congrArg e h⟩
  have : Countable R := countableRing
  have h : ∀ W : (ground R).Opens, Dense (W : Set (ground R)) →
      ∃ s ∈ W, IsClosed ({s} : Set (ground R)) ∧ P s := by
    push Not at hbad
    exact hbad
  obtain ⟨s, hs, hi, hj⟩ := separating_sequence _ h
  have : ∀ n, Finite (kappa (s n)) := fun n => residue_finite (s := s n) (hs n).1
  let r := Ultra.diag (fun n => reduce (s n))
  have hr : Function.Injective r := by
    intro a b heq
    by_contra hne
    obtain ⟨n, hn, he⟩ := (((hi a b hne).filter_mono large_top).and
      (Ultra.eq.mp (show Ultra.lim (fun n => kappa (s n)) (fun n => reduce (s n) a) =
        Ultra.lim (fun n => kappa (s n)) (fun n => reduce (s n) b) from heq))).exists
    exact hn he
  obtain ⟨f, hf, ha⟩ := complex_equiv r hr e he
    (Ultra.card (k := fun n => kappa (s n)) (fun n => (hj n).some))
  exact ⟨⟨s, fun n => (hs n).1, fun n => (hs n).2, f, hf, ha⟩⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Ultra

open Filter MvPolynomial

variable {k A B : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, CommRing (B n)]

theorem unit {a : ∀ n, A n} : IsUnit (lim A a) ↔ ∀ᶠ n in large, IsUnit (a n) := by
  simp_rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := onto b
    rw [← map_mul, ← map_one (lim A)] at hb
    exact (eq.mp hb).mono fun n hn => ⟨b n, hn⟩
  · intro h
    classical
    choose! b hb using (show ∀ n, (∃ t, a n * t = 1) → ∃ t, a n * t = 1 from fun _ h => h)
    refine ⟨lim A b, ?_⟩
    rw [← map_mul, ← map_one (lim A)]
    exact eq.mpr (h.mono hb)

theorem add_lim (a b : ∀ n, A n) : lim A (fun n => a n + b n) = lim A a + lim A b :=
  map_add (lim A) a b

theorem mul_lim (a b : ∀ n, A n) : lim A (fun n => a n * b n) = lim A a * lim A b :=
  map_mul (lim A) a b

theorem pow_lim (a : ∀ n, A n) (m : ℕ) : lim A (fun n => a n ^ m) = lim A a ^ m :=
  map_pow (lim A) a m

theorem sum_lim {ι : Type} (s : Finset ι) (a : ∀ n, ι → A n) :
    lim A (fun n => ∑ i ∈ s, a n i) = ∑ i ∈ s, lim A (fun n => a n i) := by
  rw [← map_sum]
  congr 1
  exact funext fun n => (Finset.sum_apply n s (fun i m => a m i)).symm

theorem prod_lim {ι : Type} (s : Finset ι) (a : ∀ n, ι → A n) :
    lim A (fun n => ∏ i ∈ s, a n i) = ∏ i ∈ s, lim A (fun n => a n i) := by
  rw [← map_prod]
  congr 1
  exact funext fun n => (Finset.prod_apply n s (fun i m => a m i)).symm

variable [∀ n, CommRing (k n)] {ι σ : Type}

def poly (k : ℕ → Type) [∀ n, CommRing (k n)] (ι : Type) :
    MvPolynomial ι (Ultra k) →+* Ultra (fun n => MvPolynomial ι (k n)) :=
  eval₂Hom (on (fun _ => C)) (fun i => lim _ (fun _ => X i))

theorem poly_C (a : ∀ n, k n) :
    poly k ι (C (lim k a)) = lim (fun n => MvPolynomial ι (k n)) (fun n => C (a n)) := by
  rw [poly, eval₂Hom_C]
  rfl

theorem poly_X (i : ι) :
    poly k ι (X i) = lim (fun n => MvPolynomial ι (k n)) (fun _ => X i) := by
  rw [poly, eval₂Hom_X']

theorem poly_prod {f : σ → MvPolynomial ι (Ultra k)}
    {g : ∀ n, σ → MvPolynomial ι (k n)} (S : Finset σ)
    (h : ∀ i, poly k ι (f i) = lim _ (fun n => g n i)) :
    poly k ι (∏ i ∈ S, f i) = lim _ (fun n => ∏ i ∈ S, g n i) := by
  rw [map_prod, prod_lim S g]
  exact Finset.prod_congr rfl fun i _ => h i

theorem poly_monomial (m : ι →₀ ℕ) (a : ∀ n, k n) :
    poly k ι (monomial m (lim k a)) =
      lim (fun n => MvPolynomial ι (k n)) (fun n => monomial m (a n)) := by
  simp only [monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow, poly_C, poly_X]
  rw [mul_lim, prod_lim]
  simp only [pow_lim]

theorem poly_degree {f : MvPolynomial ι (Ultra k)} {g : ∀ n, MvPolynomial ι (k n)}
    (h : poly k ι f = lim _ g) : ∀ᶠ n in large, (g n).totalDegree ≤ f.totalDegree := by
  classical
  choose a ha using (fun m => onto (f.coeff m))
  have he : poly k ι f = lim _ (fun n => ∑ m ∈ f.support, monomial m (a m n)) := by
    rw [sum_lim f.support (fun n m => monomial m (a m n))]
    conv_lhs => rhs; rw [f.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [← ha, poly_monomial]
  filter_upwards [eq.mp (h.symm.trans he)] with n hn
  rw [hn]
  apply totalDegree_finsetSum_le
  exact fun m hm => (totalDegree_monomial_le ..).trans (le_totalDegree hm)

theorem poly_aeval [∀ n, Algebra (k n) (A n)] (x : ∀ n, ι → A n)
    {f : MvPolynomial ι (Ultra k)} {g : ∀ n, MvPolynomial ι (k n)}
    (h : poly k ι f = lim _ g) :
    eval₂Hom (on (fun n => algebraMap (k n) (A n))) (fun i => lim A (fun n => x n i)) f =
      lim A (fun n => aeval (x n) (g n)) := by
  have eqh : eval₂Hom (on (fun n => algebraMap (k n) (A n))) (fun i => lim A (fun n => x n i)) =
      (on (fun n => (aeval (x n) : MvPolynomial ι (k n) →ₐ[k n] A n).toRingHom)).comp (poly k ι) := by
    apply MvPolynomial.ringHom_ext <;> intro a
    · obtain ⟨a, rfl⟩ := onto a
      rw [eval₂Hom_C, RingHom.comp_apply, poly_C, on_lim, on_lim]
      simp
    · rw [eval₂Hom_X', RingHom.comp_apply, poly_X, on_lim]
      simp
  rw [eqh, RingHom.comp_apply, h, on_lim]
  rfl

theorem poly_lift [Fintype ι] {f : ∀ n, MvPolynomial ι (k n)} {d : ℕ}
    (h : ∀ᶠ n in large, (f n).totalDegree ≤ d) :
    ∃ P : MvPolynomial ι (Ultra k), poly k ι P = lim _ f := by
  classical
  let S := Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : ι => d))
  refine ⟨∑ m ∈ S, monomial m (lim k (fun n => (f n).coeff m)), ?_⟩
  rw [map_sum]
  simp_rw [poly_monomial]
  rw [← sum_lim S (fun n m => monomial m ((f n).coeff m))]
  apply eq.mpr
  filter_upwards [h] with n hn
  refine Eq.trans (Finset.sum_subset (s₁ := (f n).support) (s₂ := S) ?_ ?_).symm
    (support_sum_monomial_coeff _)
  · intro m hm
    apply Finset.mem_Iic.mpr
    exact fun i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree _ i).trans hn)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, map_zero]

theorem deriv (i : ι) {f : MvPolynomial ι (Ultra k)} {g : ∀ n, MvPolynomial ι (k n)}
    (h : poly k ι f = lim _ g) :
    poly k ι (pderiv i f) = lim _ (fun n => pderiv i (g n)) := by
  classical
  have aux (a : MvPolynomial ι (Ultra k)) : ∃ b : ∀ n, MvPolynomial ι (k n),
      poly k ι a = lim _ b ∧ poly k ι (pderiv i a) = lim _ (fun n => pderiv i (b n)) := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨c, rfl⟩ := onto c
      exact ⟨_, poly_C c, by simp; exact (map_zero _).symm⟩
    | add a b ha hb =>
      obtain ⟨x, hx, hx'⟩ := ha
      obtain ⟨y, hy, hy'⟩ := hb
      exact ⟨fun n => x n + y n, by rw [map_add, hx, hy, add_lim],
        by simp only [map_add, hx', hy', add_lim]⟩
    | mul_X a j ha =>
      obtain ⟨x, hx, hx'⟩ := ha
      refine ⟨fun n => x n * X j, by rw [map_mul, hx, poly_X, mul_lim], ?_⟩
      by_cases hj : j = i
      · subst j
        simp only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, hx, hx', poly_X,
          add_lim, mul_lim]
      · simp only [pderiv_mul, pderiv_X_of_ne hj, mul_zero, add_zero,
          map_mul, hx', poly_X, mul_lim]
  obtain ⟨b, hb, he⟩ := aux f
  exact he.trans (eq.mpr ((eq.mp (hb.symm.trans h)).mono fun n hn => by rw [hn]))

theorem determinant [Fintype σ] [DecidableEq σ] (M : ∀ n, Matrix σ σ (A n)) :
    (Matrix.of fun i j => lim A (fun n => M n i j)).det = lim A (fun n => (M n).det) := by
  let H : Matrix σ σ (∀ n, A n) := Matrix.of (fun i j n => M n i j)
  change ((lim A).mapMatrix H).det = _
  rw [← RingHom.map_det]
  congr 1
  funext n
  exact (Pi.evalRingHom A n).map_det H

theorem eval_base {R : Type} [CommRing R] (p : MvPolynomial ι R)
    (g : ∀ n, R →+* A n) (x : ∀ n, ι → A n) :
    eval₂Hom (diag g) (fun i => lim A (fun n => x n i)) p =
      lim A (fun n => eval₂Hom (g n) (x n) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval₂Hom_C, diag_apply]
  | add a b ha hb => simp only [map_add, add_lim, ha, hb]
  | mul_X a i ha => simp only [map_mul, eval₂Hom_X', ha, mul_lim]

theorem eval_ring {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (φ : S →+* Ultra A) (p : MvPolynomial ι R) (v : ι → S) :
    φ (aeval v p) = eval₂Hom (φ.comp (algebraMap R S)) (φ ∘ v) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

end DiminishedReduction.Ultra
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open Filter MvPolynomial Ultra

theorem factor_presentation {R S D ι σ : Type} [CommRing R] [CommRing S] [CommRing D]
    [Algebra R S] (P : Algebra.Presentation R S ι σ) (g : R →+* D) (x : ι → D)
    (he : ∀ j, eval₂Hom g x (P.relation j) = 0) :
    ∃ φ : S →+* D, (∀ p, φ (aeval P.val p) = eval₂Hom g x p) ∧
      φ.comp (algebraMap R S) = g ∧ ∀ i, φ (P.val i) = x i := by
  let θ := (aeval P.val : MvPolynomial ι R →ₐ[R] S).toRingHom
  have hker : RingHom.ker θ ≤ RingHom.ker (eval₂Hom g x) := by
    have hx : Ideal.span (Set.range P.relation) = RingHom.ker θ :=
      P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val
    rw [← hx]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact he j
  obtain ⟨r, hr⟩ := Function.Surjective.hasRightInverse (show Function.Surjective θ from
    P.aeval_val_surjective)
  let φ := θ.liftOfRightInverseAux r hr _ hker
  have ha (p : MvPolynomial ι R) : φ (aeval P.val p) = eval₂Hom g x p :=
    RingHom.liftOfRightInverseAux_comp_apply ..
  exact ⟨φ, ha, RingHom.ext fun a => by simpa using ha (C a), fun i => by simpa using ha (X i)⟩

theorem lift_presentation {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] {D : ℕ → Type} [∀ n, CommRing (D n)]
    (ψ : S →+* Ultra D) (g : ∀ n, R →+* D n)
    (h : ψ.comp (algebraMap R S) = diag g) :
    ∃ a : ∀ n, S → D n, (∀ᶠ n in large, ∃ φ : S →+* D n, a n = φ ∧ φ.comp (algebraMap R S) = g n)
      ∧ ∀ b, ψ b = lim D (fun n => a n b) := by
  classical
  obtain ⟨l, m, ⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin R S
  choose x hx using fun i => onto (ψ (P.val i))
  have he (p : MvPolynomial (Fin l) R) :
      ψ (aeval P.val p) = lim D (fun n => eval₂Hom (g n) (fun i => x i n) p) := by
    rw [eval_ring, h, show ψ ∘ P.val = (fun i => lim D (x i)) from (funext hx).symm]
    exact eval_base p g (fun n i => x i n)
  have hr : ∀ᶠ n in large, ∀ j, eval₂Hom (g n) (fun i => x i n) (P.relation j) = 0 := by
    apply eventually_all.mpr
    intro j
    apply Ultra.zero.mp
    rw [← he, P.aeval_val_relation, map_zero]
  let a (n : ℕ) (b : S) := eval₂Hom (g n) (fun i => x i n) (P.σ b)
  have ha (b : S) : (aeval P.val : MvPolynomial (Fin l) R →ₐ[R] S) (P.σ b) = b := P.aeval_val_σ b
  refine ⟨a, ?_, fun b => by simpa only [ha] using he (P.σ b)⟩
  filter_upwards [hr] with n hn
  obtain ⟨φ, he', hg, _⟩ := factor_presentation P (g n) _ hn
  exact ⟨φ, funext fun b => by simpa only [ha] using (he' (P.σ b)).symm, hg⟩

variable {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
  [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]

def Scalars (k : ℕ → Type) [∀ n, Field (k n)] {B : ℕ → Type} [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
    (φ : A →+* Ultra B) : Prop :=
  φ.comp (algebraMap (Ultra k) A) = on (fun n => algebraMap (k n) (B n))

structure Model (k : ℕ → Type) [∀ n, Field (k n)] {B : ℕ → Type} [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
    (φ : A →+* Ultra B) : Prop where
  base : Scalars k φ
  gen : ∃ (ι : Type) (_ : Fintype ι) (x : ι → A) (y : ∀ n, ι → B n),
    (∀ i, φ (x i) = lim B (fun n => y n i)) ∧
      ∀ᶠ n in large, Function.Surjective (aeval (y n) : MvPolynomial ι (k n) →ₐ[k n] B n)
  lift : ∀ {D : ℕ → Type} [∀ n, CommRing (D n)] [∀ n, Algebra (k n) (D n)] (ψ : A →+* Ultra D),
    Scalars k ψ → ∃ a : ∀ n, B n → D n, (∀ᶠ n in large, ∃ g : B n →ₐ[k n] D n, a n = g)
      ∧ ∀ (z : A) (w : ∀ n, B n), φ z = lim B w → ψ z = lim D (fun n => a n (w n))

namespace Scalars

variable {φ : A →+* Ultra B} {ι : Type}

theorem eval (h : Scalars k φ) {x : ι → A} {y : ∀ n, ι → B n}
    (hx : ∀ i, φ (x i) = lim B (fun n => y n i))
    {f : MvPolynomial ι (Ultra k)} {g : ∀ n, MvPolynomial ι (k n)}
    (hg : poly k ι f = lim _ g) :
    φ (aeval x f) = lim B (fun n => aeval (y n) (g n)) := by
  unfold Scalars at h
  rw [eval_ring, h, show φ ∘ x = _ from funext hx]
  exact poly_aeval y hg

end Scalars
end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open Filter MvPolynomial Ultra

variable {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
  [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
  {φ : A →+* Ultra B} {ι : Type} {x : ι → A} {y : ∀ n, ι → B n}

theorem Scalars.bounded (h : Scalars k φ) (hx : ∀ i, φ (x i) = lim B (fun n => y n i))
    {a : A} {b : ∀ n, B n} (hb : φ a = lim B b) {d : ℕ} (ha : Bnd (Ultra k) x d a) :
    ∀ᶠ n in large, Bnd (k n) (y n) d (b n) := by
  obtain ⟨f, rfl, hd⟩ := ha
  obtain ⟨g, hg⟩ := onto (poly k ι f)
  filter_upwards [poly_degree hg.symm, Ultra.eq.mp ((h.eval hx hg.symm).symm.trans hb)] with n hn he
  exact ⟨g n, he, hn.trans hd⟩

theorem Scalars.recover [Fintype ι] (h : Scalars k φ) (hx : ∀ i, φ (x i) = lim B (fun n => y n i))
    {b : ∀ n, B n} {d : ℕ} (hb : ∀ᶠ n in large, Bnd (k n) (y n) d (b n)) :
    ∃ a, φ a = lim B b := by
  classical
  choose! g hg hd using (show ∀ n, Bnd (k n) (y n) d (b n) →
    ∃ f : MvPolynomial ι (k n), aeval (y n) f = b n ∧ f.totalDegree ≤ d from fun _ h => h)
  obtain ⟨f, hf⟩ := poly_lift (f := g) (hb.mono hd)
  exact ⟨aeval x f, (h.eval hx hf).trans (Ultra.eq.mpr (hb.mono hg))⟩

theorem Model.generates (h : Model k φ) (hx : ∀ i, φ (x i) = lim B (fun n => y n i))
    (hs : Function.Surjective (aeval x : MvPolynomial ι (Ultra k) →ₐ[Ultra k] A)) :
    ∀ᶠ n in large, Function.Surjective (aeval (y n) : MvPolynomial ι (k n) →ₐ[k n] B n) := by
  obtain ⟨σ, _, u, v, hu, hv⟩ := h.gen
  have he : ∀ᶠ n in large, ∀ j, v n j ∈
      Set.range (aeval (y n) : MvPolynomial ι (k n) →ₐ[k n] B n) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨f, e⟩ := hs (u j)
    obtain ⟨g, hg⟩ := onto (poly k ι f)
    have hy := h.base.eval hx hg.symm
    rw [e, hu] at hy
    exact (Ultra.eq.mp hy.symm).mono fun n hn => ⟨g n, hn⟩
  filter_upwards [he, hv] with n hn hsur
  intro b
  obtain ⟨p, rfl⟩ := hsur b
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨f + g, by rw [map_add, hf, hg, map_add]⟩
  | mul_X p i hp =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hn i
    exact ⟨f*g, by rw [map_mul, hf, hg, map_mul, aeval_X]⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open Filter Ultra

theorem closed_ultra (k : ℕ → Type) [∀ n, Field (k n)] [∀ n, IsAlgClosed (k n)] :
    IsAlgClosed (Ultra k) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have hd : 0 < p.natDegree := by
    by_contra! he
    have h := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)
    have hu := hp.coeff_natDegree
    rw [Nat.eq_zero_of_le_zero he] at hu
    exact hi.not_isUnit (by rw [h, hu, map_one]; exact isUnit_one)
  let d := p.natDegree
  have hne : p.coeff d ≠ 0 := hp.coeff_natDegree.symm ▸ one_ne_zero
  obtain ⟨G, hG⟩ := Polynomial.map_surjective (lim k) onto p
  have hh : lim k (G.coeff d) ≠ 0 := by rw [← Polynomial.coeff_map, hG]; exact hne
  let g (n : ℕ) := G.map (Pi.evalRingHom k n)
  have h : ∀ᶠ n in large, ∃ x, (g n).eval x = 0 := by
    filter_upwards [Ultra.ne.mp hh] with n hn
    have hnd : (g n).coeff d ≠ 0 := by rw [show g n = G.map _ from rfl, Polynomial.coeff_map]; exact hn
    have hpos := Polynomial.le_degree_of_ne_zero hnd
    exact IsAlgClosed.exists_root _ (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hd) hpos))
  choose! x hx using (show ∀ n, (∃ x, (g n).eval x = 0) → ∃ x, (g n).eval x = 0 from fun _ h => h)
  refine ⟨lim k x, ?_⟩
  rw [← hG, Polynomial.eval_map_apply]
  apply Ultra.zero.mpr
  filter_upwards [h] with n hn
  have he := hx n hn
  exact (Polynomial.eval_map_apply (p := G) (Pi.evalRingHom k n) x).symm.trans he

theorem vanishes {K A L : Type} [Field K] [CommRing A] [Field L] [IsAlgClosed L]
    [Algebra K L] [Algebra K A] [Algebra.FiniteType K A] [IsReduced A]
    (a : A) (h : ∀ f : A →ₐ[K] L, f a = 0) : a = 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  suffices h : a ∈ (⊥ : Ideal A).radical by
    obtain ⟨m, hm⟩ := h
    exact IsNilpotent.eq_zero ⟨m, hm⟩
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  intro I hI
  have hmax : I.IsMaximal := hI.2
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  let f : A ⧸ I →ₐ[K] L := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (map_eq_zero_iff f f.injective).mp (h (f.comp (Ideal.Quotient.mkₐ K I)))

theorem Model.injective {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
    [Algebra.FiniteType (Ultra k) A] [IsReduced A] {φ : A →+* Ultra B} (h : Model k φ) :
    Function.Injective φ := by
  let L := fun n => AlgebraicClosure (k n)
  have := closed_ultra L
  let : Algebra (Ultra k) (Ultra L) := (on (fun n => algebraMap (k n) (L n))).toAlgebra
  intro a b he
  apply sub_eq_zero.mp
  apply vanishes (K := Ultra k) (L := Ultra L)
  intro f
  obtain ⟨u, hu, ha⟩ := h.lift (D := L) f.toRingHom
    (RingHom.ext fun a => f.commutes a)
  have hx := ha (a-b) 0 (by rw [map_sub, he, sub_self, map_zero])
  change f.toRingHom (a-b) = 0
  rw [hx]
  apply Ultra.zero.mpr
  filter_upwards [hu] with n hn
  obtain ⟨g, hg⟩ := hn
  rw [hg]
  exact map_zero g

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open Filter MvPolynomial Ultra

variable {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
    {φ : A →+* Ultra B} {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] [Fintype σ] in
theorem ker_of_factor {F D : Type} [Field F] [CommRing D] [Algebra F D]
    (y : ι → D) (r : σ → MvPolynomial ι F) (he : ∀ j, aeval y (r j) = 0)
    (g : D →ₐ[F] MvPolynomial ι F ⧸ Ideal.span (Set.range r))
    (hg : ∀ i, g (y i) = Ideal.Quotient.mk _ (X i)) :
    Ideal.span (Set.range r) = RingHom.ker (aeval y : MvPolynomial ι F →ₐ[F] D) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact he i
  · have eqh : g.comp (aeval y) = Ideal.Quotient.mkₐ F (Ideal.span (Set.range r)) := by
      ext i
      simp [hg]
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ F (Ideal.span (Set.range r))) p = 0
    rw [← eqh, AlgHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

set_option maxHeartbeats 900000 in
theorem Model.equations (h : Model k φ) (P : Algebra.Presentation (Ultra k) A ι σ)
    {y : ∀ n, ι → B n} {r : ∀ n, σ → MvPolynomial ι (k n)}
    (hy : ∀ i, φ (P.val i) = lim B (fun n => y n i))
    (hr : ∀ j, poly k ι (P.relation j) = lim _ (fun n => r n j)) :
    ∀ᶠ n in large, Ideal.span (Set.range (r n)) =
      RingHom.ker (aeval (y n) : MvPolynomial ι (k n) →ₐ[k n] B n) := by
  let D (n : ℕ) := MvPolynomial ι (k n) ⧸ Ideal.span (Set.range (r n))
  let x (n : ℕ) (i : ι) : D n := Ideal.Quotient.mk _ (X i)
  let v (i : ι) := lim D (fun n => x n i)
  let e := on (fun n => algebraMap (k n) (D n))
  have hev (n : ℕ) : (aeval (x n) : MvPolynomial ι (k n) →ₐ[k n] D n) =
      Ideal.Quotient.mkₐ (k n) (Ideal.span (Set.range (r n))) := by
    ext i
    simp [x]
    rfl
  have hp (j : σ) : eval₂Hom e v (P.relation j) = 0 := by
    rw [show eval₂Hom e v _ = _ from poly_aeval x (hr j)]
    apply Ultra.zero.mpr
    apply Eventually.of_forall
    intro n
    rw [hev n]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨ψ, _, hψ, he⟩ := factor_presentation P e v hp
  obtain ⟨a, ha, hrel⟩ := h.lift (D := D) ψ hψ
  have hrel' : ∀ᶠ n in large, ∀ i, a n (y n i) = x n i :=
    eventually_all.mpr fun i => Ultra.eq.mp ((hrel _ _ (hy i)).symm.trans (he i))
  have hzero : ∀ᶠ n in large, ∀ j, aeval (y n) (r n j) = 0 := by
    apply eventually_all.mpr
    intro j
    apply Ultra.zero.mp
    rw [← h.base.eval hy (hr j), P.aeval_val_relation, map_zero]
  filter_upwards [ha, hrel', hzero] with n hn hv hz
  obtain ⟨g,hg⟩ := hn
  rw [hg] at hv
  exact ker_of_factor _ _ hz g hv

def jac {F : Type} [CommRing F] [DecidableEq σ] (r : σ → MvPolynomial ι F)
    (j : σ → ι) : MvPolynomial ι F := (Matrix.of fun i l => pderiv (j i) (r l)).det

omit [Fintype ι] in
theorem poly_jac [DecidableEq σ] {f : σ → MvPolynomial ι (Ultra k)}
    {r : ∀ n, σ → MvPolynomial ι (k n)} (j : σ → ι)
    (hr : ∀ i, poly k ι (f i) = lim _ (fun n => r n i)) :
    poly k ι (jac f j) = lim _ (fun n => jac (r n) j) := by
  unfold jac
  rw [RingHom.map_det, ← determinant (fun n => Matrix.of fun i l => pderiv (j i) (r n l))]
  congr 1
  ext i l : 1
  exact Ultra.deriv _ (hr l)

omit [Fintype ι] in
theorem jac_eq [DecidableEq σ] {F D : Type} [CommRing F] [CommRing D] [Algebra F D]
    (P : Algebra.PreSubmersivePresentation F D ι σ) :
    aeval P.val (jac P.relation P.map) = P.jacobian := by
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_eq]
  have h : P.jacobiMatrix = Matrix.of (fun i j => pderiv (P.map i) (P.relation j)) :=
    Matrix.ext fun i j => P.jacobiMatrix_apply i j
  rw [h]
  rfl

omit [Fintype ι] in
theorem submersive_of_data {F D : Type} [Field F] [CommRing D] [Algebra F D] [DecidableEq σ]
    (y : ι → D) (r : σ → MvPolynomial ι F) (j : σ → ι) (hj : Function.Injective j)
    (hg : Function.Surjective (aeval y : MvPolynomial ι F →ₐ[F] D))
    (he : Ideal.span (Set.range r) = RingHom.ker (aeval y : MvPolynomial ι F →ₐ[F] D))
    (hu : IsUnit (aeval y (jac r j))) :
    ∃ Q : Algebra.SubmersivePresentation F D ι σ, Q.val = y ∧ Q.relation = r := by
  let G := Algebra.Generators.ofSurjective y hg
  let P : Algebra.PreSubmersivePresentation F D ι σ :=
    { toGenerators := G
      relation := r
      span_range_relation_eq_ker := he.trans G.ker_eq_ker_aeval_val.symm
      map := j
      map_inj := hj }
  exact ⟨⟨P, (jac_eq P) ▸ hu⟩, rfl, rfl⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open Filter MvPolynomial Ultra

theorem bndAll {F A ι σ : Type} [Field F] [CommRing A] [Algebra F A] [Fintype σ]
    {x : ι → A} (hx : Function.Surjective (aeval x : MvPolynomial ι F →ₐ[F] A))
    (v : σ → A) : ∃ n, ∀ j, Bnd F x n (v j) := by
  choose f hf using fun j => hx (v j)
  exact ⟨Finset.univ.sup (fun j => (f j).totalDegree), fun j => ⟨_, hf j,
    Finset.le_sup (f := fun j => (f j).totalDegree) (Finset.mem_univ j)⟩⟩

variable {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
    {φ : A →+* Ultra B} {τ : Type} [Fintype τ]

set_option maxHeartbeats 500000 in
theorem Model.smooth (h : Model k φ) (hs : Algebra.IsStandardSmooth (Ultra k) A)
    {x : τ → A} {y : ∀ n, τ → B n} (hy : ∀ i, φ (x i) = lim B (fun n => y n i))
    (hx : Function.Surjective (aeval x : MvPolynomial τ (Ultra k) →ₐ[Ultra k] A)) :
    ∃ C : ℕ, ∀ᶠ n in large, SmoothBound (k n) (y n) C := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hs.out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  obtain ⟨l, hl⟩ := bndAll P.aeval_val_surjective x
  obtain ⟨b, hb⟩ := bndAll hx P.val
  let D := (∏ j, P.relation j).totalDegree
  choose Y hY using (fun i => onto (φ (P.val i)))
  choose R hR using (fun j => onto (poly k ι (P.relation j)))
  let v (n : ℕ) (i : ι) := Y i n
  let r (n : ℕ) (j : σ) := R j n
  have hv (i : ι) : φ (P.val i) = lim B (fun n => v n i) := (hY i).symm
  have hr (j : σ) : poly k ι (P.relation j) = lim _ (fun n => r n j) := (hR j).symm
  have hu : ∀ᶠ n in large, IsUnit (aeval (v n) (jac (r n) P.map)) := by
    apply Ultra.unit.mp
    rw [← h.base.eval hv (poly_jac P.map hr), jac_eq P.toPreSubmersivePresentation]
    exact P.jacobian_isUnit.map φ
  have hgen : ∀ᶠ n in large, ∀ i, Bnd (k n) (v n) l (y n i) :=
    eventually_all.mpr fun i => h.base.bounded hv (hy i) (hl i)
  have hval : ∀ᶠ n in large, ∀ i, Bnd (k n) (y n) b (v n i) :=
    eventually_all.mpr fun i => h.base.bounded hy (hv i) (hb i)
  refine ⟨(D+l)*b, ?_⟩
  filter_upwards [hu, h.equations P.toPresentation hv hr, h.generates hv P.aeval_val_surjective,
    hgen, hval, poly_degree (poly_prod Finset.univ hr)] with n hunit hker hg hn hm hd
  obtain ⟨Q, he, he'⟩ := submersive_of_data _ _ _ P.map_inj hg hker hunit
  refine ⟨l, b, D, ι, σ, inferInstance, inferInstance, Q, ?_, ?_, ?_, le_rfl⟩
  · rwa [he]
  · rwa [he]
  · rwa [he']

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open CategoryTheory CategoryTheory.Limits MvPolynomial Filter Ultra

variable {R S F A : Type} [CommRing R] [CommRing S] [CommRing F] [CommRing A]
    {u : R →+* S} {e : R →+* F} {q : S →+* A} {l : F →+* A}

structure BaseSquare (u : R →+* S) (e : R →+* F) (q : S →+* A) (l : F →+* A) : Prop where
  comm : q.comp u = l.comp e
  desc : ∀ {D : Type} [CommRing D] (g : S →+* D) (h : F →+* D), g.comp u = h.comp e →
    ∃ p : A →+* D, p.comp q = g ∧ p.comp l = h
  unique : ∀ {D : Type} [CommRing D] (p p' : A →+* D), p.comp q = p'.comp q →
    p.comp l = p'.comp l → p = p'

theorem BaseSquare.of_pushout (H : IsPushout (CommRingCat.ofHom u) (CommRingCat.ofHom e)
    (CommRingCat.ofHom q) (CommRingCat.ofHom l)) : BaseSquare u e q l := by
  refine ⟨congrArg CommRingCat.Hom.hom H.w, ?_, ?_⟩
  · intro D _ g h he
    have he' : CommRingCat.ofHom u ≫ CommRingCat.ofHom g =
        CommRingCat.ofHom e ≫ CommRingCat.ofHom h := CommRingCat.hom_ext he
    exact ⟨(H.desc _ _ he').hom, congrArg CommRingCat.Hom.hom (H.inl_desc _ _ he'),
      congrArg CommRingCat.Hom.hom (H.inr_desc _ _ he')⟩
  · intro D _ p p' hq hl
    exact congrArg CommRingCat.Hom.hom
      (H.hom_ext (k := CommRingCat.ofHom p) (l := CommRingCat.ofHom p')
        (CommRingCat.hom_ext hq) (CommRingCat.hom_ext hl))

theorem BaseSquare.generates [Algebra R S] [Algebra F A] {ι : Type} (x : ι → S)
    (H : BaseSquare (algebraMap R S) e q (algebraMap F A))
    (hx : Function.Surjective (aeval x : MvPolynomial ι R →ₐ[R] S)) :
    Function.Surjective (aeval (q ∘ x) : MvPolynomial ι F →ₐ[F] A) := by
  let T := (aeval (q ∘ x) : MvPolynomial ι F →ₐ[F] A).range
  have hm (s) : q s ∈ T := by
    obtain ⟨f, rfl⟩ := hx s
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, ← RingHom.comp_apply, H.comm, RingHom.comp_apply]
      exact T.algebraMap_mem _
    | add f g hf hg =>
      rw [map_add, map_add]
      exact T.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul, map_mul, aeval_X]
      exact T.mul_mem hf ⟨X i, aeval_X _ _⟩
  let g : S →+* T := q.codRestrict T hm
  obtain ⟨p, hp, hp'⟩ := H.desc g (algebraMap F T)
    (RingHom.ext fun a => Subtype.ext (RingHom.ext_iff.mp H.comm a))
  let i := T.val.toRingHom
  have hi : i.comp p = RingHom.id A := H.unique _ _
    (by rw [RingHom.comp_assoc, hp]; rfl) (by rw [RingHom.comp_assoc, hp']; rfl)
  intro a
  exact (show (i.comp p) a ∈ T from (p a).property) |>.elim fun b hb =>
    ⟨b, hb.trans (RingHom.ext_iff.mp hi a)⟩

theorem BaseSquare.model {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] [Algebra (Ultra k) A]
    [Algebra R S] [Algebra.FinitePresentation R S]
    {r : ∀ n, R →+* k n} {b : ∀ n, S →+* B n}
    (H : BaseSquare (algebraMap R S) (diag r) q (algebraMap (Ultra k) A))
    (G : ∀ n, BaseSquare (algebraMap R S) (r n) (b n) (algebraMap (k n) (B n))) :
    ∃ φ : A →+* Ultra B, Model k φ ∧ φ.comp q = diag b := by
  have hc : (diag b).comp (algebraMap R S) =
      (on (fun n => algebraMap (k n) (B n))).comp (diag r) := by
    ext a
    exact Ultra.eq.mpr (Eventually.of_forall fun n => RingHom.ext_iff.mp (G n).comm a)
  obtain ⟨φ, hφ, hbase⟩ := H.desc _ _ hc
  obtain ⟨l, m, ⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin R S
  let x := q ∘ P.val
  let y (n : ℕ) := b n ∘ P.val
  have hxy (i) : φ (x i) = lim B (fun n => y n i) := RingHom.ext_iff.mp hφ (P.val i)
  refine ⟨φ, ⟨hbase, ⟨Fin l, inferInstance, x, y, hxy, Eventually.of_forall fun n =>
      (G n).generates _ P.aeval_val_surjective⟩, ?_⟩, hφ⟩
  intro D _ _ ψ hψ
  let t (n : ℕ) := (algebraMap (k n) (D n)).comp (r n)
  have hc' : (ψ.comp q).comp (algebraMap R S) = diag t := by
    unfold Scalars at hψ
    rw [RingHom.comp_assoc, H.comm, ← RingHom.comp_assoc, hψ]
    rfl
  obtain ⟨w, hw, hw'⟩ := lift_presentation (ψ.comp q) t hc'
  have build : ∀ᶠ n in large, ∃ g : B n →ₐ[k n] D n, ∀ a, g (b n a) = w n a := by
    filter_upwards [hw] with n hn
    obtain ⟨f, hf, he⟩ := hn
    obtain ⟨g, hg, hg'⟩ := (G n).desc f (algebraMap _ _) he
    exact ⟨⟨g, RingHom.ext_iff.mp hg'⟩, fun a => by rw [hf]; exact RingHom.ext_iff.mp hg a⟩
  let good (n : ℕ) := ∃ g : B n →ₐ[k n] D n, ∀ a, g (b n a) = w n a
  classical
  let a (n : ℕ) : B n → D n := if h : good n then ⇑h.choose else fun _ => 0
  refine ⟨a, build.mono (fun n hn => ⟨hn.choose, dif_pos hn⟩), ?_⟩
  intro z u hu
  obtain ⟨f, rfl⟩ := H.generates _ P.aeval_val_surjective z
  obtain ⟨g, hg⟩ := onto (poly k _ f)
  have hy (i) : ψ (x i) = lim D (fun n => w n (P.val i)) := hw' (P.val i)
  rw [hψ.eval (y := fun n i => w n (P.val i)) hy hg.symm]
  apply Ultra.eq.mpr
  have he := Ultra.eq.mp (((show Scalars k φ from hbase).eval hxy hg.symm).symm.trans hu)
  filter_upwards [he, build] with n hn hb
  rw [← hn, show a n = ⇑hb.choose from dif_pos hb, comp_aeval_apply]
  simp only [y, Function.comp_apply, hb.choose_spec]

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open MvPolynomial Ultra Filter

variable {A D F : Type} [CommRing A] [CommRing D] [CommRing F]

structure Invert (t : A) (f : A →+* D) : Prop where
  unit : IsUnit (f t)
  den : ∀ z : D, ∃ (n : ℕ) (a : A), z * f t ^ n = f a
  kill : ∀ a b, f a = f b → ∃ n : ℕ, t ^ n * a = t ^ n * b
  desc : ∀ {C : Type} [CommRing C] (g : A →+* C), IsUnit (g t) → ∃ h : D →+* C, h.comp f = g

namespace Invert

theorem away [Algebra A D] (t : A) [IsLocalization.Away t D] : Invert t (algebraMap A D) :=
  ⟨IsLocalization.Away.algebraMap_isUnit _, IsLocalization.Away.surj _,
    fun _ _ he => IsLocalization.Away.exists_of_eq _ he,
    fun _ h => ⟨IsLocalization.Away.lift _ h, IsLocalization.Away.lift_comp _ h⟩⟩

variable {t : A} {f : A →+* D}

theorem ext (h : Invert t f) {g g' : D →+* F} (he : g.comp f = g'.comp f) : g = g' := by
  ext z
  obtain ⟨n, a, ha⟩ := h.den z
  apply ((h.unit.map g).pow n).mul_right_cancel
  conv_lhs => rw [← map_pow, ← map_mul, ha]
  rw [show g (f t) = g' (f t) from RingHom.ext_iff.mp he t, ← map_pow, ← map_mul, ha]
  exact RingHom.ext_iff.mp he a

theorem extend [Algebra F A] [Algebra F D] {u : A →ₐ[F] D} (h : Invert t u.toRingHom)
    {E : Type} [CommRing E] [Algebra F E] (g : A →ₐ[F] E) (ht : IsUnit (g t)) :
    ∃ l : D →ₐ[F] E, ∀ a, l (u a) = g a := by
  obtain ⟨l, hl⟩ := h.desc g.toRingHom ht
  have e (a) : l (u a) = g a := RingHom.ext_iff.mp hl a
  exact ⟨⟨l, fun a => by change l _ = _; rw [← u.commutes, e, g.commutes]⟩, e⟩

theorem generates [Algebra F A] [Algebra F D] {u : A →ₐ[F] D} (h : Invert t u.toRingHom)
    {ι : Type} (x : ι → A) (hx : Function.Surjective (aeval x : MvPolynomial ι F →ₐ[F] A))
    (v : D) (hv : u t * v = 1) :
    Function.Surjective (aeval (fun i : Option ι => i.elim v (u ∘ x)) :
      MvPolynomial (Option ι) F →ₐ[F] D) := by
  let y := fun i : Option ι => i.elim v (u ∘ x)
  intro z
  obtain ⟨n, a, ha⟩ := h.den z
  change z * u t ^ n = u a at ha
  obtain ⟨p, rfl⟩ := hx a
  have he (b : MvPolynomial ι F) : aeval y (rename some b) = u (aeval x b) := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, y]
  refine ⟨rename some p * X none ^ n, ?_⟩
  change aeval y _ = z
  rw [map_mul, map_pow, aeval_X, he, ← ha]
  change z * u t ^ n * v ^ n = z
  rw [mul_assoc, ← mul_pow, hv, one_pow, mul_one]

end Invert

variable {k B E : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
    [∀ n, Algebra (k n) (B n)] [∀ n, CommRing (E n)] [∀ n, Algebra (k n) (E n)]
    [Algebra (Ultra k) A] [Algebra (Ultra k) D]
    {φ : A →+* Ultra B} {ψ : D →+* Ultra E}
    {t : A} {u : A →ₐ[Ultra k] D} {b : ∀ n, B n} {v : ∀ n, B n →ₐ[k n] E n}

theorem Model.localization (h : Model k φ)
    (H : Invert t u.toRingHom) (G : ∀ᶠ n in large, Invert (b n) (v n).toRingHom)
    (hb : φ t = lim B b) (he : ψ.comp u.toRingHom = (on fun n => (v n).toRingHom).comp φ) :
    Model k ψ := by
  have hv (a : A) (w : ∀ n, B n) (hw : φ a = lim B w) :
      ψ (u a) = lim E (fun n => v n (w n)) := by
    have hx := RingHom.ext_iff.mp he a
    rw [RingHom.comp_apply, RingHom.comp_apply, hw, on_lim] at hx
    exact hx
  have hbt := hv t b hb
  refine ⟨?_, ?_, ?_⟩
  · apply RingHom.ext
    intro c
    obtain ⟨a, rfl⟩ := onto c
    rw [RingHom.comp_apply, ← u.commutes]
    have hc := RingHom.ext_iff.mp h.base (lim k a)
    rw [RingHom.comp_apply, on_lim] at hc
    rw [hv _ _ hc, on_lim]
    simp only [AlgHom.commutes]
  · obtain ⟨ι, hι, x, y, hx, hy⟩ := h.gen
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp H.unit
    change u t * w = 1 at hw
    classical
    choose! z hz using fun n (hg : Invert (b n) (v n).toRingHom) =>
      isUnit_iff_exists_inv.mp hg.unit
    let X := fun i : Option ι => i.elim w (u ∘ x)
    let Y := fun n (i : Option ι) => i.elim (z n) (v n ∘ y n)
    refine ⟨Option ι, inferInstance, X, Y, ?_, (hy.and G).mono fun n hn =>
      hn.2.generates (y n) hn.1 (z n) (hz n hn.2)⟩
    rintro (_|i)
    · change ψ w = lim E z
      apply (H.unit.map ψ).mul_left_cancel
      change ψ (u t) * ψ w = ψ (u t) * lim E z
      rw [← map_mul, hw, map_one, hbt, ← map_mul, ← map_one (lim E)]
      exact Ultra.eq.mpr (G.mono fun n hg => (hz n hg).symm)
    · exact hv _ _ (hx i)
  · intro C _ _ f hf
    have hbase : Scalars k (f.comp u.toRingHom) := by
      unfold Scalars at hf ⊢
      rw [RingHom.comp_assoc, show u.toRingHom.comp (algebraMap (Ultra k) A) =
        algebraMap (Ultra k) D from RingHom.ext u.commutes, hf]
    obtain ⟨r, hr, hr'⟩ := h.lift _ hbase
    have ht : ∀ᶠ n in large, IsUnit (r n (b n)) := by
      apply Ultra.unit.mp
      rw [← hr' _ _ hb]
      exact H.unit.map f
    have hbuild : ∀ᶠ n in large, ∃ g : E n →ₐ[k n] C n, ∀ a, g (v n a) = r n a := by
      filter_upwards [hr, ht, G] with n hn ht hg'
      obtain ⟨g, hg⟩ := hn
      rw [hg] at ht ⊢
      exact hg'.extend g ht
    classical
    let good (n : ℕ) := ∃ g : E n →ₐ[k n] C n, ∀ a, g (v n a) = r n a
    let a (n : ℕ) : E n → C n := if h : good n then ⇑h.choose else fun _ => 0
    refine ⟨a, hbuild.mono (fun n hn => ⟨hn.choose, dif_pos hn⟩), ?_⟩
    intro z w hw
    obtain ⟨m, d, hd⟩ := H.den z
    change z * u t ^ m = u d at hd
    obtain ⟨d', hd'⟩ := onto (φ d)
    have hw' := congrArg ψ hd
    rw [map_mul, map_pow, hw, hbt, hv _ _ hd'.symm, ← map_pow, ← map_mul] at hw'
    apply ((H.unit.map f).pow m).mul_right_cancel
    change f z * f (u t) ^ m = _ * f (u t) ^ m
    have hh (a) (w) (he : φ a = lim B w) : f (u a) = lim C (fun n => r n (w n)) := hr' _ _ he
    conv_lhs => rw [← map_pow, ← map_mul, hd, hh _ _ hd'.symm]
    rw [hh _ _ hb, ← map_pow, ← map_mul]
    apply Ultra.eq.mpr
    filter_upwards [Ultra.eq.mp hw', hbuild] with n hn hg
    change w n * v n (b n) ^ m = v n (d' n) at hn
    change r n (d' n) = a n (w n) * r n (b n) ^ m
    rw [show a n = ⇑hg.choose from dif_pos hg, ← hg.choose_spec, ← hg.choose_spec, ← hn,
      map_mul, map_pow]

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

abbrev SSpec (R : Type) [CommRing R] := Spec (CommRingCat.of R)

variable {X Y : Scheme.{0}} {U V W : X.Opens} {R S D : Type}
  [CommRing R] [CommRing S] [CommRing D]

def sp (r : R →+* S) : SSpec S ⟶ SSpec R := Spec.map (CommRingCat.ofHom r)

theorem sp_inj {r r' : R →+* S} (h : sp r = sp r') : r = r' :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem sp_comp (r : R →+* S) (s : S →+* D) :
    sp (s.comp r) = sp s ≫ sp r := Spec.map_comp (CommRingCat.ofHom r) (CommRingCat.ofHom s)

def res (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) := (X.presheaf.map (homOfLE h).op).hom

theorem res_apply (h : V ≤ U) (z : Γ(X,U)) : res h z = restrictSec h z := rfl

def app (q : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : V ≤ q ⁻¹ᵁ U) :
    Γ(X,U) →+* Γ(Y,V) := (q.appLE U V h).hom

def coord (π : X ⟶ SSpec R) (U : X.Opens) : R →+* Γ(X,U) :=
  (app π ⊤ U (by simp)).comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

theorem app_res (q : Y ⟶ X) {V W : Y.Opens} (h : V ≤ q ⁻¹ᵁ U) (k : W ≤ V) :
    (res k).comp (app q U V h) = app q U W (k.trans h) :=
  congrArg CommRingCat.Hom.hom (q.appLE_map h (homOfLE k).op)

theorem res_app' (q : Y ⟶ X) {W : Y.Opens} (h : W ≤ q ⁻¹ᵁ V) (k : V ≤ U) :
    (app q V W h).comp (res k) = app q U W (h.trans (q.preimage_mono k)) :=
  congrArg CommRingCat.Hom.hom (q.map_appLE h (homOfLE k).op)

theorem coord_res (π : X ⟶ SSpec R) (h : V ≤ U) :
    (res h).comp (coord π U) = coord π V := by
  unfold coord
  erw [← RingHom.comp_assoc, app_res]

def pointMap (hU : IsAffineOpen U) (f : Γ(X,U) →+* D) : SSpec D ⟶ X :=
  Spec.map (CommRingCat.ofHom f) ≫ hU.fromSpec

theorem pointMap_inj (hU : IsAffineOpen U) {f g : Γ(X,U) →+* D}
    (h : pointMap hU f = pointMap hU g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hU.fromSpec).mp h))

theorem pointMap_pre (hU : IsAffineOpen U) (f : Γ(X,U) →+* S) (g : S →+* D) :
    pointMap hU (g.comp f) = sp g ≫ pointMap hU f := by
  change sp (g.comp f) ≫ hU.fromSpec = _
  rw [sp_comp, Category.assoc]
  rfl

theorem pointMap_mem (hU : IsAffineOpen U) (f : Γ(X,U) →+* D) :
    Set.range (pointMap hU f) ⊆ U := by
  rintro _ ⟨x, rfl⟩
  rw [← hU.range_fromSpec]
  exact ⟨_, rfl⟩

theorem pointMap_lift (hU : IsAffineOpen U) (f : SSpec D ⟶ X) (h : Set.range f ⊆ U) :
    ∃ g : Γ(X,U) →+* D, pointMap hU g = f := by
  rw [← hU.range_fromSpec] at h
  let g := IsOpenImmersion.lift hU.fromSpec f h
  exact ⟨(Spec.preimage g).hom, by
    change Spec.map (Spec.preimage g) ≫ hU.fromSpec = _
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac ..⟩

theorem pointMap_res (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (k : V ≤ U) (f : Γ(X,V) →+* D) :
    pointMap hU (f.comp (res k)) = pointMap hV f := by
  rw [pointMap_pre]
  change _ ≫ Spec.map (X.presheaf.map (homOfLE k).op) ≫ hU.fromSpec = _
  rw [hU.map_fromSpec hV]
  rfl

theorem pointMap_app (q : Y ⟶ X) {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (k : V ≤ q ⁻¹ᵁ U) (f : Γ(Y,V) →+* D) :
    pointMap hU (f.comp (app q U V k)) = pointMap hV f ≫ q := by
  rw [pointMap_pre]
  change _ ≫ Spec.map (q.appLE U V k) ≫ hU.fromSpec = _
  rw [IsAffineOpen.SpecMap_appLE_fromSpec q hU hV, ← Category.assoc]
  rfl

theorem pointMap_coord (π : X ⟶ SSpec R) (hU : IsAffineOpen U) (f : Γ(X,U) →+* D) :
    sp (f.comp (coord π U)) = pointMap hU f ≫ π := by
  unfold coord
  rw [← RingHom.comp_assoc, sp_comp, ← pointMap_app π (isAffineOpen_top _) hU]
  unfold pointMap
  rw [IsAffineOpen.fromSpec_top]
  have hh : Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = (SSpec R).isoSpec.inv := by
    rw [← cancel_mono (SSpec R).isoSpec.hom, Iso.inv_hom_id]
    exact SpecMap_ΓSpecIso_inv_toSpecΓ _
  rw [← hh]
  rfl

theorem res_epi (hU : IsAffineOpen U) (hV : IsAffineOpen V) (k : V ≤ U)
    {g g' : Γ(X,V) →+* D} (h : g.comp (res k) = g'.comp (res k)) : g = g' := by
  apply pointMap_inj hV
  rw [← pointMap_res hU hV k, h, pointMap_res hU hV]

theorem square (p : X ⟶ SSpec R) {q : Y ⟶ X} {π : Y ⟶ SSpec S} {e : R →+* S}
    (H : IsPullback q π p (sp e)) (hU : IsAffineOpen U) (hV : IsAffineOpen (q ⁻¹ᵁ U)) :
    BaseSquare (coord p U) e (app q U (q ⁻¹ᵁ U) le_rfl) (coord π (q ⁻¹ᵁ U)) := by
  let V := q ⁻¹ᵁ U
  let r := app q U V le_rfl
  have he (D : Type) [CommRing D] (a : Γ(X,U) →+* D) (b : S →+* D) :
      a.comp (coord p U) = b.comp e ↔ pointMap hU a ≫ p = sp b ≫ sp e := by
    rw [← pointMap_coord, ← sp_comp]
    exact ⟨fun h => congrArg sp h, sp_inj⟩
  have hq (D : Type) [CommRing D] (c : Γ(Y,V) →+* D) :
      pointMap hU (c.comp r) = pointMap hV c ≫ q := pointMap_app q hU hV le_rfl c
  refine ⟨?_, ?_, ?_⟩
  · let i := RingHom.id (Γ(Y,V))
    apply (he _ (i.comp r) (i.comp (coord π V))).mpr
    rw [hq, pointMap_coord, Category.assoc, H.w, Category.assoc]
  · intro D _ a b hab
    let f := H.lift _ _ ((he _ a b).mp hab)
    have hf : Set.range f ⊆ V := by
      rintro _ ⟨x, rfl⟩
      change q (f x) ∈ U
      rw [← Scheme.Hom.comp_apply, show f ≫ q = _ from H.lift_fst _ _ ((he _ a b).mp hab)]
      exact pointMap_mem hU a ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := pointMap_lift hV f hf
    refine ⟨c, pointMap_inj hU ?_, sp_inj ?_⟩
    · rw [hq, hc]
      exact H.lift_fst ..
    · rw [pointMap_coord π hV, hc]
      exact H.lift_snd ..
  · intro D _ a b ha hb
    apply pointMap_inj hV
    apply H.hom_ext
    · rw [← hq, ← hq, ha]
    · rw [← pointMap_coord, ← pointMap_coord, hb]

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {X Y : Scheme.{0}} {U V W : X.Opens} {R S : Type} [CommRing R] [CommRing S]

def Sec (_π : X ⟶ SSpec R) (U : X.Opens) : Type := Γ(X,U)

instance secRing (π : X ⟶ SSpec R) (U : X.Opens) : CommRing (Sec π U) :=
  inferInstanceAs (CommRing Γ(X,U))

instance secAlgebra (π : X ⟶ SSpec R) (U : X.Opens) : Algebra R (Sec π U) :=
  (coord π U).toAlgebra

def cut (π : X ⟶ SSpec R) (h : V ≤ U) : Sec π U →ₐ[R] Sec π V :=
  ⟨res h, RingHom.ext_iff.mp (coord_res π h)⟩

theorem cut_apply (π : X ⟶ SSpec R) (h : V ≤ U) (f : Γ(X,U)) :
    cut π h f = restrictSec h f := rfl

theorem cut_cut (π : X ⟶ SSpec R) (h : V ≤ U) (g : W ≤ V) (f : Sec π U) :
    cut π g (cut π h f) = cut π (g.trans h) f := by
  change (X.presheaf.map (homOfLE g).op) ((X.presheaf.map (homOfLE h).op) _) = _
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem openInvert (hU : IsAffineOpen U) (h : V ≤ U) (t : Γ(X,U)) (e : V = X.basicOpen t) :
    Invert t (res h) := by
  let : Algebra Γ(X,U) Γ(X,V) := (res h).toAlgebra
  have : IsLocalization.Away t Γ(X,V) := hU.isLocalization_of_eq_basicOpen t (homOfLE h) e
  exact Invert.away t

theorem cutInvert (π : X ⟶ SSpec R) (hU : IsAffineOpen U) (h : V ≤ U) (t : Sec π U)
    (e : V = X.basicOpen (U := U) t) : Invert t (cut π h).toRingHom := openInvert hU h t e

theorem coord_finite (π : X ⟶ SSpec R) [LocallyOfFiniteType π] (hU : IsAffineOpen U) :
    RingHom.FiniteType (coord π U) := by
  have ht := π.finiteType_appLE (isAffineOpen_top _) hU (by simp)
  exact ht.comp (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso
    (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.surjective)

theorem sec_finite (π : X ⟶ SSpec R) [LocallyOfFiniteType π] (hU : IsAffineOpen U) :
    Algebra.FiniteType R (Sec π U) := coord_finite π hU

theorem coord_smooth (π : X ⟶ SSpec R) [Smooth π] (hU : IsAffineOpen U) :
    Algebra.Smooth R (Sec π U) := by
  have ht := π.smooth_appLE (isAffineOpen_top _) hU (by simp)
  have h : RingHom.Smooth (coord π U) :=
    (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) (Scheme.ΓSpecIso
      (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.bijective).comp ht
  exact h

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R}

structure Family (k : ℕ → Type) [∀ n, Field (k n)] (p : M ⟶ SSpec R) where
  r : ∀ n, R →+* k n
  T : Scheme.{0}
  q : T ⟶ M
  π : T ⟶ SSpec (Ultra k)
  pb : IsPullback q π p (sp (diag r))
  Y : ℕ → Scheme.{0}
  f : ∀ n, Y n ⟶ M
  b : ∀ n, Y n ⟶ SSpec (k n)
  fiber : ∀ n, IsPullback (f n) (b n) p (sp (r n))
  origin : ∀ n, Y n

namespace Family

variable (L : Family k p)

abbrev Opens := ∀ n, (L.Y n).Opens

abbrev FF (V : L.T.Opens) := Sec L.π V

abbrev Fib (W : L.Opens) (n : ℕ) := Sec (L.b n) (W n)

abbrev underlying (U : M.Opens) : L.Opens := fun n => L.f n ⁻¹ᵁ U

def down {W W' : L.Opens} (h : W' ≤ W) :
    Ultra (L.Fib W) →+* Ultra (L.Fib W') :=
  on (fun n => (cut (L.b n) (h n)).toRingHom)

theorem down_lim {W W' : L.Opens} (h : W' ≤ W) (a : ∀ n, L.Fib W n) :
    L.down h (lim (L.Fib W) a) = lim (L.Fib W') (fun n => cut (L.b n) (h n) (a n)) := rfl

def orig (W : L.Opens) (U : M.Opens) (h : W ≤ L.underlying U) :
    Γ(M,U) →+* Ultra (L.Fib W) :=
  diag (fun n => app (L.f n) U (W n) (h n))

theorem down_orig {W W' : L.Opens} (g : W' ≤ W) (U : M.Opens) (h : W ≤ L.underlying U) :
    (L.down g).comp (L.orig W U h) = L.orig W' U (g.trans h) := by
  ext a
  apply Ultra.eq.mpr
  exact Eventually.of_forall fun n => RingHom.ext_iff.mp (app_res (L.f n) (h n) (g n)) a

theorem orig_res {W : L.Opens} {U V : M.Opens} (g : V ≤ U) (h : W ≤ L.underlying V) :
    (L.orig W V h).comp (res g) =
      L.orig W U (fun n => (h n).trans ((L.f n).preimage_mono g)) := by
  ext a
  apply Ultra.eq.mpr
  exact Eventually.of_forall fun n => RingHom.ext_iff.mp (res_app' (L.f n) (h n) g) a

theorem affine_q (U : M.Opens) (h : IsAffineOpen U) : IsAffineOpen (L.q ⁻¹ᵁ U) := by
  have : IsAffineHom L.q := MorphismProperty.of_isPullback L.pb.flip inferInstance
  exact h.preimage _

theorem affine_f (U : M.Opens) (h : IsAffineOpen U) (n) : IsAffineOpen (L.underlying U n) := by
  have : IsAffineHom (L.f n) := MorphismProperty.of_isPullback (L.fiber n).flip inferInstance
  exact h.preimage _

structure Route (V : L.T.Opens) (W : L.Opens) (φ : L.FF V →+* Ultra (L.Fib W)) : Prop where
  aff : IsAffineOpen V
  base : Scalars k φ
  anchor : ∃ (U : M.Opens) (_ : IsAffineOpen U) (hv : V ≤ L.q ⁻¹ᵁ U) (hw : W ≤ L.underlying U),
    φ.comp (app L.q U V hv) = L.orig W U hw

theorem start [IsNoetherianRing R] [LocallyOfFiniteType p] (U : M.Opens) (hU : IsAffineOpen U) :
    ∃ φ : L.FF (L.q ⁻¹ᵁ U) →+* Ultra (L.Fib (L.underlying U)), Model k φ ∧
      φ.comp (app L.q U _ le_rfl) = L.orig (L.underlying U) U le_rfl := by
  let : Algebra R Γ(M,U) := (coord p U).toAlgebra
  have : Algebra.FiniteType R Γ(M,U) := coord_finite p hU
  have : Algebra.FinitePresentation R Γ(M,U) := Algebra.FinitePresentation.of_finiteType.mp this
  exact BaseSquare.model (k := k) (A := L.FF (L.q ⁻¹ᵁ U)) (B := L.Fib (L.underlying U))
    (r := L.r) (b := fun n => app (L.f n) U _ le_rfl)
    (square p L.pb hU (L.affine_q U hU)) (fun n => square p (L.fiber n) hU (L.affine_f U hU n))

end Family
end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p}
    {V V' : L.T.Opens} {W W' : L.Opens}
    {φ : L.FF V →+* Ultra (L.Fib W)}

theorem Route.shrink (h : L.Route V W φ) (hw : W' ≤ W) :
    L.Route V W' ((L.down hw).comp φ) := by
  obtain ⟨U, hU, hi, hj, he⟩ := h.anchor
  refine ⟨h.aff, ?_, U, hU, hi, hw.trans hj, ?_⟩
  · apply RingHom.ext
    intro a
    obtain ⟨a, rfl⟩ := onto a
    have hc := RingHom.ext_iff.mp h.base (lim k a)
    rw [RingHom.comp_apply, on_lim] at hc
    erw [RingHom.comp_apply, RingHom.comp_apply, hc, down_lim, on_lim]
    exact Ultra.eq.mpr (Eventually.of_forall fun n => (cut (L.b n) (hw n)).commutes (a n))
  · erw [RingHom.comp_assoc, he, down_orig]

theorem Route.up (h : L.Route V W φ) (ha : IsAffineOpen V') (hv : V ≤ V')
    {U : M.Opens} (hU : IsAffineOpen U) (hi : V' ≤ L.q ⁻¹ᵁ U)
    (hj : W ≤ L.underlying U) (he : φ.comp (app L.q U V (hv.trans hi)) = L.orig W U hj) :
    L.Route V' W (φ.comp (cut L.π hv).toRingHom) := by
  refine ⟨ha, ?_, U, hU, hi, hj, ?_⟩
  · unfold Scalars
    erw [RingHom.comp_assoc, show (cut L.π hv).toRingHom.comp (algebraMap (Ultra k) (L.FF V')) =
      algebraMap (Ultra k) (L.FF V) from RingHom.ext (cut L.π hv).commutes]
    exact h.base
  · erw [RingHom.comp_assoc]
    change φ.comp ((res hv).comp _) = _
    erw [app_res]
    exact he

theorem Route.desc (h : L.Route V W φ) (ha : IsAffineOpen V') (hv : V' ≤ V)
    {ψ : L.FF V' →+* Ultra (L.Fib W)} (he : ψ.comp (cut L.π hv).toRingHom = φ) :
    L.Route V' W ψ := by
  obtain ⟨U, hU, hi, hj, ha'⟩ := h.anchor
  refine ⟨ha, ?_, U, hU, hv.trans hi, hj, ?_⟩
  · have ee := h.base
    unfold Scalars at ee ⊢
    erw [← he, RingHom.comp_assoc, show (cut L.π hv).toRingHom.comp (algebraMap (Ultra k) (L.FF V)) =
      algebraMap (Ultra k) (L.FF V') from RingHom.ext (cut L.π hv).commutes] at ee
    exact ee
  · erw [← ha', ← he, RingHom.comp_assoc]
    change _ = ψ.comp ((res hv).comp _)
    erw [app_res]
    rfl

variable [M.IsSeparated]

theorem Route.project (h : L.Route V W φ) {U : M.Opens} (hU : IsAffineOpen U)
    (hi : V ≤ L.q ⁻¹ᵁ U) (hj : W ≤ L.underlying U) :
    φ.comp (app L.q U V hi) = L.orig W U hj := by
  obtain ⟨B, hB, hb, hw, he⟩ := h.anchor
  have hv : V ≤ L.q ⁻¹ᵁ (B ⊓ U) := le_inf hb hi
  have ht : W ≤ L.underlying (B ⊓ U) := fun n => le_inf (hw n) (hj n)
  have hs : φ.comp (app L.q (B ⊓ U) V hv) = L.orig W (B ⊓ U) ht := by
    apply res_epi hB (hB.inf hU) inf_le_left
    erw [RingHom.comp_assoc, L.orig_res]
    erw [res_app']
    exact he
  have hx := congrArg (fun f => RingHom.comp f (res (inf_le_right : B ⊓ U ≤ U))) hs
  change (φ.comp _).comp _ = (L.orig _ _ _).comp _ at hx
  erw [RingHom.comp_assoc, L.orig_res] at hx
  erw [res_app'] at hx
  exact hx

theorem Route.same (h : L.Route V W φ) {ψ : L.FF V' →+* Ultra (L.Fib W)}
    (g : L.Route V' W ψ) : pointMap h.aff φ = pointMap g.aff ψ := by
  apply L.pb.hom_ext
  · obtain ⟨U, hU, hv, hw, he⟩ := h.anchor
    obtain ⟨B, hB, hb, hd, hg⟩ := g.anchor
    erw [← pointMap_app L.q hU h.aff hv, ← pointMap_app L.q hB g.aff hb, he, hg]
    have ht : W ≤ L.underlying (U ⊓ B) := fun n => le_inf (hw n) (hd n)
    erw [← L.orig_res (inf_le_left : U ⊓ B ≤ U) ht, ← L.orig_res (inf_le_right : U ⊓ B ≤ B) ht,
      pointMap_res hU (hU.inf hB), pointMap_res hB (hU.inf hB)]
  · erw [← pointMap_coord L.π, ← pointMap_coord L.π]
    exact congrArg sp ((show φ.comp _ = _ from h.base).trans
      (show ψ.comp _ = _ from g.base).symm)

theorem Route.compat (h : L.Route V W φ) {ψ : L.FF V' →+* Ultra (L.Fib W')}
    (g : L.Route V' W' ψ) (hv : V' ≤ V) (hw : W' ≤ W) :
    ψ.comp (cut L.π hv).toRingHom = (L.down hw).comp φ := by
  apply pointMap_inj h.aff
  change pointMap h.aff (ψ.comp (res hv)) = _
  erw [pointMap_res h.aff g.aff]
  exact g.same (h.shrink hw)

theorem Route.inter [L.T.IsSeparated] (h : L.Route V W φ)
    {ψ : L.FF V' →+* Ultra (L.Fib W')} (g : L.Route V' W' ψ) :
    ∃ θ : L.FF (V ⊓ V') →+* Ultra (L.Fib (W ⊓ W')), L.Route (V ⊓ V') (W ⊓ W') θ := by
  have h₁ := h.shrink (inf_le_left (a := W) (b := W'))
  have h₂ := g.shrink (inf_le_right (a := W) (b := W'))
  have hv : Set.range (pointMap h₁.aff ((L.down (W' := W ⊓ W') inf_le_left).comp φ)) ⊆
      ((V ⊓ V' : L.T.Opens) : Set L.T) := by
    exact Set.subset_inter (pointMap_mem h₁.aff _) (by erw [h₁.same h₂]; exact pointMap_mem g.aff _)
  obtain ⟨θ, ht⟩ := pointMap_lift (h.aff.inf g.aff) _ hv
  refine ⟨θ, h₁.desc (h.aff.inf g.aff) inf_le_left (pointMap_inj h.aff ?_)⟩
  change pointMap h.aff (θ.comp (res inf_le_left)) = _
  erw [pointMap_res h.aff (h.aff.inf g.aff)]
  exact ht

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

theorem ultraPrime {A K : ℕ → Type} [∀ n, CommRing (A n)] [∀ n, Field (K n)]
    {P : ℕ → Prop} (hp : ∀ᶠ n in large, P n) (f : ∀ n, P n → A n →+* K n) :
    ∃ s : PrimeSpectrum (Ultra A), ∀ a : ∀ n, A n, lim A a ∉ s.asIdeal ↔
      ∀ᶠ n in large, ∃ h, f n h (a n) ≠ 0 := by
  classical
  let v (n : ℕ) (a : A n) : K n := if h : P n then f n h a else 0
  let e : (∀ n, A n) →+* Ultra K :=
    { toFun := fun a => lim K (fun n => v n (a n))
      map_zero' := Ultra.zero.mpr (hp.mono fun n hn => by simp [v, hn])
      map_one' := by
        rw [← map_one (lim K)]
        exact Ultra.eq.mpr (hp.mono fun n hn => by simp [v, hn])
      map_add' := fun a b => by
        rw [← map_add]
        exact Ultra.eq.mpr (hp.mono fun n hn => by simp [v, hn])
      map_mul' := fun a b => by
        rw [← map_mul]
        exact Ultra.eq.mpr (hp.mono fun n hn => by simp [v, hn]) }
  let g : Ultra A →+* Ultra K := Ideal.Quotient.lift (smallIdeal A) e (by
    intro a ha
    apply Ultra.zero.mpr
    filter_upwards [show ∀ᶠ n in large, a n = 0 from ha, hp] with n hn h using by simp [v, h, hn])
  refine ⟨⟨RingHom.ker g, RingHom.ker_isPrime g⟩, fun a => ?_⟩
  change lim K (fun n => v n (a n)) ≠ 0 ↔ _
  rw [Ultra.ne]
  exact eventually_congr (hp.mono fun n hn => by simp [v, hn])

theorem mapPoint_test {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    {D : Type} [CommRing D] (f : Γ(X,U) →+* D) (z : PrimeSpectrum D) (a : Γ(X,U)) :
    pointMap hU f z ∈ X.basicOpen a ↔ f a ∉ z.asIdeal := by
  change sp f z ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  rfl

namespace Family

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p}
    {V V' : L.T.Opens} {W W' : L.Opens}
    {φ : L.FF V →+* Ultra (L.Fib W)}
    {y : ∀ n, L.Y n}

def hits (W : L.Opens) (y : ∀ n, L.Y n) (z : PrimeSpectrum (Ultra (L.Fib W))) :=
  ∀ w : ∀ n, L.Fib W n, lim (L.Fib W) w ∉ z.asIdeal ↔
    ∀ᶠ n in large, y n ∈ (L.Y n).basicOpen (U := W n) (w n)

theorem choose_hit (hy : ∀ᶠ n in large, y n ∈ W n) :
    ∃ z, hits (L := L) W y z := by
  obtain ⟨z, hz⟩ := ultraPrime (A := L.Fib W) (K := fun n => (L.Y n).residueField (y n)) hy
    (fun n hn => ((L.Y n).evaluation (W n) (y n) hn).hom)
  refine ⟨z, fun w => (hz w).trans ?_⟩
  exact eventually_congr (hy.mono fun n hn => ⟨fun ⟨h, he⟩ =>
    ((L.Y n).evaluation_ne_zero_iff_mem_basicOpen _ _ (w n)).mp he, fun h =>
    ⟨hn, ((L.Y n).evaluation_ne_zero_iff_mem_basicOpen _ _ (w n)).mpr h⟩⟩)

theorem hits_down (hw : W' ≤ W) {z : PrimeSpectrum (Ultra (L.Fib W))}
    {z' : PrimeSpectrum (Ultra (L.Fib W'))} (hz : hits W y z) (hz' : hits W' y z')
    (hy : ∀ᶠ n in large, y n ∈ W' n) : sp (L.down hw) z' = z := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  obtain ⟨a,rfl⟩ := onto a
  apply not_iff_not.mp
  change (L.down hw) (lim _ a) ∉ z'.asIdeal ↔ _
  rw [down_lim, hz', hz]
  apply eventually_congr
  filter_upwards [hy] with n hn
  change y n ∈ (L.Y n).basicOpen (restrictSec (hw n) (a n)) ↔ _
  erw [show (L.Y n).basicOpen (restrictSec (hw n) (a n)) =
      W' n ⊓ (L.Y n).basicOpen (U := W n) (a n) from (L.Y n).basicOpen_res _ _]
  exact and_iff_right hn

def Tracks (L : Family k p) (y : ∀ n, L.Y n) (x : L.T) : Prop :=
  ∀ {V W φ}, L.Route V W φ → (∀ᶠ n in large, y n ∈ W n) →
    x ∈ V ∧ ∀ (a : L.FF V) (w : ∀ n, L.Fib W n), φ a = lim (L.Fib W) w →
      (x ∈ L.T.basicOpen (U := V) a ↔ ∀ᶠ n in large, y n ∈ (L.Y n).basicOpen (U := W n) (w n))

theorem hit_map (h : L.Route V W φ) (hw : W' ≤ W) {z : PrimeSpectrum (Ultra (L.Fib W))}
    {z' : PrimeSpectrum (Ultra (L.Fib W'))} (hz : hits W y z) (hz' : hits W' y z')
    (hy : ∀ᶠ n in large, y n ∈ W' n) :
    pointMap h.aff ((L.down hw).comp φ) z' = pointMap h.aff φ z := by
  have he := pointMap_pre h.aff φ (L.down hw)
  exact (congrArg (fun f : SSpec (Ultra (L.Fib W')) ⟶ L.T => f z') he).trans
    (congrArg (fun t : SSpec (Ultra (L.Fib W)) => pointMap h.aff φ t) (hits_down hw hz hz' hy))

set_option maxHeartbeats 500000 in
theorem tracking [M.IsSeparated] (h : L.Route V W φ) (hy : ∀ᶠ n in large, y n ∈ W n) :
    ∃ x, L.Tracks y x := by
  obtain ⟨z,hz⟩ := choose_hit (L := L) hy
  refine ⟨pointMap h.aff φ z, ?_⟩
  intro V' W' ψ g hy'
  obtain ⟨z', hz'⟩ := choose_hit (L := L) hy'
  have htt : ∀ᶠ n in large, y n ∈ (W ⊓ W' : L.Opens) n := hy.and hy'
  obtain ⟨t, ht⟩ := choose_hit (L := L) htt
  have eq : pointMap h.aff φ z = pointMap g.aff ψ z' := by
    have eh := (h.shrink (inf_le_left (a := W) (b := W'))).same
      (g.shrink (inf_le_right (a := W) (b := W')))
    exact (hit_map h inf_le_left hz ht htt).symm.trans
      ((congrArg (fun f : SSpec (Ultra (L.Fib (W ⊓ W'))) ⟶ L.T => f t) eh).trans
        (hit_map g inf_le_right hz' ht htt))
  rw [eq]
  refine ⟨pointMap_mem g.aff ψ ⟨z', rfl⟩, ?_⟩
  intro a w ha
  exact (mapPoint_test g.aff ψ z' a).trans (by erw [ha]; exact hz' w)

end Family
end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p}
    {V V' : L.T.Opens} {W W' : L.Opens}
    {φ : L.FF V →+* Ultra (L.Fib W)}
    {y : ∀ n, L.Y n} {x : L.T}

def nz {X : Scheme.{0}} {S : Type} [CommRing S] {π : X ⟶ SSpec S} {V : X.Opens}
    (a : Sec π V) := X.basicOpen (U := V) a

structure Cell (L : Family k p) (V : L.T.Opens) (W : L.Opens)
    (φ : L.FF V →+* Ultra (L.Fib W)) : Prop where
  route : L.Route V W φ
  model : Model k φ
  affine : ∀ n, IsAffineOpen (W n)
  follows : ∀ {y x}, L.Tracks y x → x ∈ V → ∀ᶠ n in large, y n ∈ W n

def Ready (L : Family k p) (U : M.Opens) (V : L.T.Opens) : Prop :=
  V ≤ L.q ⁻¹ᵁ U ∧ ∃ (W : L.Opens) (φ : L.FF V →+* Ultra (L.Fib W)),
    W ≤ L.underlying U ∧ L.Cell V W φ

theorem Cell.basic (h : L.Cell V W φ) (a : L.FF V) (w : ∀ n, L.Fib W n)
    (hw : φ a = lim _ w) :
    ∃ ψ : L.FF (nz a) →+* Ultra (L.Fib fun n => nz (w n)),
      L.Cell (nz a) (fun n => nz (w n)) ψ := by
  let V' := nz a
  let W' : L.Opens := fun n => nz (w n)
  have hv : V' ≤ V := L.T.basicOpen_le _
  have hd : W' ≤ W := fun n => (L.Y n).basicOpen_le _
  let u := cut L.π hv
  let v (n : ℕ) := cut (L.b n) (hd n)
  have H : Invert a u.toRingHom := cutInvert L.π h.route.aff hv a rfl
  have G (n) : Invert (w n) (v n).toRingHom := cutInvert _ (h.affine _) _ _ rfl
  have hu : IsUnit (((L.down hd).comp φ) a) := by
    rw [RingHom.comp_apply, hw, down_lim]
    exact Ultra.unit.mpr (Eventually.of_forall fun n => (G n).unit)
  obtain ⟨ψ, hψ⟩ := H.desc _ hu
  have ha : IsAffineOpen V' := h.route.aff.basicOpen _
  refine ⟨ψ, (h.route.shrink hd).desc ha hv hψ,
    h.model.localization H (Eventually.of_forall G) hw hψ, fun n => (h.affine n).basicOpen _, ?_⟩
  intro y x ht hx
  exact ((ht h.route (h.follows ht (hv hx))).2 a w hw).mp hx

theorem Ready.basic {U : M.Opens} (h : L.Ready U V) (a : Γ(L.T,V)) :
    L.Ready U (L.T.basicOpen a) := by
  obtain ⟨hv,W,φ,hw,hc⟩ := h
  obtain ⟨w, he⟩ := onto (φ a)
  obtain ⟨ψ,hψ⟩ := hc.basic a w he.symm
  exact ⟨(L.T.basicOpen_le _).trans hv, _, ψ, fun n => ((L.Y n).basicOpen_le _).trans (hw n), hψ⟩

variable [IsNoetherianRing R] [LocallyOfFiniteType p] [CompactSpace M]

omit [IsNoetherianRing R] [LocallyOfFiniteType p] in
theorem main_chart (L : Family k p) (y : ∀ n, L.Y n) :
    ∃ (U : M.Opens) (_ : IsAffineOpen U), ∀ᶠ n in large, L.f n (y n) ∈ U := by
  classical
  have hh (x : M) : ∃ V : M.Opens, IsAffineOpen V ∧ x ∈ V := by
    obtain ⟨_, ⟨V : M.Opens, hV, rfl⟩, hx, _⟩ :=
      M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨V, hV, hx⟩
  choose V hV hx using hh
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun i => (V i : Set M))
    (fun i => (V i).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  have he (n : ℕ) : ∃ i : S, L.f n (y n) ∈ V i := by
    obtain ⟨i,hi,hn⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (L.f n (y n))))
    exact ⟨⟨i,hi⟩,hn⟩
  obtain ⟨i,hi⟩ := large_choice (Eventually.of_forall he)
  exact ⟨_,hV i,hi⟩

theorem Tracks.base (h : L.Tracks y x) (U : M.Opens) (hx : L.q x ∈ U) :
    ∀ᶠ n in large, L.f n (y n) ∈ U := by
  obtain ⟨B, hB, hy⟩ := main_chart L y
  obtain ⟨φ, hm, he⟩ := L.start _ hB
  have hr : L.Route _ _ φ := ⟨L.affine_q B hB, hm.base, B, hB, le_rfl, le_rfl, he⟩
  obtain ⟨hx', ht⟩ := h hr hy
  obtain ⟨a, ha, hn⟩ := hB.exists_basicOpen_le ⟨L.q x,hx⟩ hx'
  let v := app L.q B (L.q ⁻¹ᵁ B) le_rfl a
  let w := fun n => app (L.f n) B (L.underlying B n) le_rfl a
  have hv := ht v w (RingHom.ext_iff.mp he a)
  have he' {Y : Scheme.{0}} (f : Y ⟶ M) :
      Y.basicOpen (U := f ⁻¹ᵁ B) (app f B _ le_rfl a) = f ⁻¹ᵁ M.basicOpen a :=
    (Scheme.basicOpen_appLE f _ _ le_rfl a).trans
      (inf_eq_right.mpr (f.preimage_mono (M.basicOpen_le _)))
  have hv' : x ∈ L.T.basicOpen (U := L.q ⁻¹ᵁ B) v := by rw [he' L.q]; exact hn
  filter_upwards [hv.mp hv'] with n h
  apply ha
  erw [he' (L.f n)] at h
  exact h

theorem Tracks.closed (h : L.Tracks y x) {E : Set M} (hE : IsClosed E)
    (he : ∀ n, L.f n (y n) ∈ E) : L.q x ∈ E := by
  by_contra hx
  obtain ⟨n, hn⟩ := (h.base ⟨_,hE.isOpen_compl⟩ hx).exists
  exact hn (he n)

theorem ready_preimage (L : Family k p) {U : M.Opens} (hU : IsAffineOpen U) :
    L.Ready U (L.q ⁻¹ᵁ U) := by
  obtain ⟨φ, h, he⟩ := L.start U hU
  exact ⟨le_rfl, _, φ, le_rfl, ⟨L.affine_q U hU, h.base, U, hU, le_rfl, le_rfl, he⟩,
    h, L.affine_f _ hU, fun {_ _} ht hx => ht.base U hx⟩

theorem tracks [M.IsSeparated] (L : Family k p) (y : ∀ n, L.Y n) :
    ∃ x, L.Tracks y x := by
  obtain ⟨B,hB,hy⟩ := main_chart L y
  obtain ⟨φ,hm,he⟩ := L.start B hB
  exact tracking (L := L) (φ := φ)
    ⟨L.affine_q B hB, hm.base, B, hB, le_rfl, le_rfl, he⟩ hy


variable [M.IsSeparated]

theorem all_points (P : ∀ n, L.Y n → Prop)
    (h : ∀ y x, L.Tracks y x → ∀ᶠ n in large, P n (y n)) :
    ∀ᶠ n in large, ∀ z, P n z := by
  classical
  let y (n : ℕ) := if b : ∃ z, ¬P n z then b.choose else L.origin n
  obtain ⟨x,hx⟩ := tracks L y
  filter_upwards [h y x hx] with n hn
  intro z
  by_contra hz
  have he : ∃ z, ¬P n z := ⟨z,hz⟩
  exact he.choose_spec (by simpa only [y, dif_pos he] using hn)

theorem spread_cover {ι : Type} {U : ι → L.T.Opens} {D : ι → L.Opens}
    {f : ∀ i, L.FF (U i) →+* Ultra (L.Fib (D i))} (h : ∀ i, L.Cell (U i) (D i) (f i))
    (hc : ∀ x : L.T, ∃ i, x ∈ U i) : ∀ᶠ n in large, ∀ x : L.Y n, ∃ i, x ∈ D i n := by
  refine all_points _ fun y x ht => ?_
  obtain ⟨i,hi⟩ := hc x
  exact ((h i).follows ht hi).mono fun _ hn => ⟨i,hn⟩

theorem spread_basic (h : L.Cell V W φ) {ψ : L.FF V' →+* Ultra (L.Fib W')}
    (h' : L.Cell V' W' ψ) {a : L.FF V} {b : ∀ n, L.Fib W n}
    (hb : φ a = lim _ b) (he : nz a = V ⊓ V') :
    ∀ᶠ n in large, nz (b n) = W n ⊓ W' n := by
  have hp : ∀ᶠ n in large, ∀ z : L.Y n, z ∈ nz (b n) ↔ z ∈ W n ⊓ W' n := by
    refine all_points _ fun y x ht => ?_
    by_cases hx : x ∈ V
    · have hy := h.follows ht hx
      have hy' : x ∈ V' ↔ ∀ᶠ n in large, y n ∈ W' n :=
        ⟨h'.follows ht, fun h => (ht h'.route h).1⟩
      have hu : x ∈ nz a ↔ ∀ᶠ n in large, y n ∈ nz (b n) := (ht h.route hy).2 _ _ hb
      rw [he] at hu
      by_cases hxx : x ∈ V'
      · filter_upwards [hu.mp ⟨hx,hxx⟩, hy, hy'.mp hxx] with n hn hw hw'
        exact iff_of_true hn ⟨hw,hw'⟩
      · have hm := Ultrafilter.eventually_not.mpr (hy'.not.mp hxx)
        have hn := Ultrafilter.eventually_not.mpr (hu.not.mp (fun e => hxx e.2))
        filter_upwards [hn, hm] with n ha hb
        exact iff_of_false ha (fun e => hb e.2)
    · have hn : ∀ᶠ n in large, y n ∉ W n :=
        Ultrafilter.eventually_not.mpr (fun he => hx (ht h.route he).1)
      filter_upwards [hn] with n hn
      exact iff_of_false (fun e => hn ((L.Y n).basicOpen_le _ e)) (fun e => hn e.1)
  exact hp.mono fun _ hn => SetLike.ext hn

theorem Cell.inter [L.T.IsSeparated] (h : L.Cell V W φ) {ψ : L.FF V' →+* Ultra (L.Fib W')}
    (h' : L.Cell V' W' ψ) {a : L.FF V} (he : nz a = V ⊓ V') :
    ∃ θ, L.Cell (V ⊓ V') (W ⊓ W') θ := by
  obtain ⟨θ,hθ⟩ := h.route.inter h'.route
  obtain ⟨b,hb⟩ := onto (φ a)
  have hE := spread_basic h h' hb.symm he
  have H := cutInvert L.π h.route.aff inf_le_left a he.symm
  have hh := h.route.compat hθ inf_le_left inf_le_left
  have G : ∀ᶠ n in large, Invert (b n)
      (cut (L.b n) (inf_le_left : W n ⊓ W' n ≤ W n)).toRingHom := by
    filter_upwards [hE] with n hn
    exact cutInvert (L.b n) (h.affine n) inf_le_left (b n) hn.symm
  have hs : ∀ n, (L.Y n).IsSeparated := fun n => by
    have : IsSeparated (L.f n) := MorphismProperty.of_isPullback (L.fiber n).flip inferInstance
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (L.f n)]
    infer_instance
  exact ⟨θ, hθ, h.model.localization H G hb.symm hh,
    fun n => (h.affine n).inf (h'.affine n), fun {_ _} ht hx =>
      (h.follows ht hx.1).and (h'.follows ht hx.2)⟩

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open Filter MvPolynomial Ultra

variable {k B : ℕ → Type} [∀ n, Field (k n)] [∀ n, CommRing (B n)]
  [∀ n, Algebra (k n) (B n)] {A : Type} [CommRing A] [Algebra (Ultra k) A]
  {φ : A →+* Ultra B} {ι τ : Type} [Fintype ι] [Fintype τ]

theorem Model.infinity (h : Model k φ) {x : τ → A} {y : ∀ n, τ → B n}
    {t : ι → A} {u : ∀ n, ι → B n}
    (hx : ∀ i, φ (x i) = lim B (fun n => y n i))
    (ht : ∀ i, φ (t i) = lim B (fun n => u n i))
    (H : AtInfinity (Ultra k) x t) : ∀ᶠ n in large, AtInfinity (k n) (y n) (u n) := by
  classical
  have hlin : ∀ᶠ n in large, ∀ j, Bnd (k n) (y n) 1 (u n j) :=
    eventually_all.mpr fun j => h.base.bounded hx (ht j) (H.lin j)
  have hrel : ∀ᶠ n in large, ∀ i : τ, ∃ (r : ℕ) (f : ι → B n),
      y n i ^ (r+1) = ∑ j, u n j * f j ∧ ∀ j, Bnd (k n) (y n) r (f j) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,f,he,hb⟩ := H.rel i
    choose z hz using fun j => onto (φ (f j))
    have hd : ∀ᶠ n in large, ∀ j, Bnd (k n) (y n) r (z j n) :=
      eventually_all.mpr fun j => h.base.bounded hx (hz j).symm (hb j)
    have he' : lim B (fun n => y n i ^ (r+1)) =
        lim B (fun n => ∑ j, u n j * z j n) := by
      rw [pow_lim, ← hx, ← map_pow, he, map_sum, sum_lim Finset.univ (fun n j => u n j * z j n)]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_lim, hz, ← ht, map_mul]
    filter_upwards [hd, Ultra.eq.mp he'] with n hn h
    exact ⟨r, fun j => z j n, h, hn⟩
  filter_upwards [h.generates hx H.gen, hlin, hrel] with n hg hl hr
  exact ⟨hg,hl,hr⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {k : Type} [Field k] {X Y : Scheme.{0}} {ι τ I : Type}
    {V : ι → Y.Opens} {t : Locals V ι} {x : Locals V τ}

def systems (π : Y ⟶ SSpec k) (V : ι → Y.Opens) (x : Locals V τ) (i : ι) :
    τ → Sec π (V i) := x i

def low (π : Y ⟶ SSpec k) (V : ι → Y.Opens) (i j) :
    Sec π (V i) →ₐ[k] Sec π (V i ⊓ V j) := cut π inf_le_left

def high (π : Y ⟶ SSpec k) (V : ι → Y.Opens) (i j) :
    Sec π (V j) →ₐ[k] Sec π (V i ⊓ V j) := cut π inf_le_right

def transSec (π : Y ⟶ SSpec k) (V : ι → Y.Opens) (d : Transitions Y V) (i j) :
    Sec π (V i ⊓ V j) := d i j

def Numerator (π : Y ⟶ SSpec k) (V : ι → Y.Opens) (x : Locals V τ) (t : Locals V ι)
    (d : Transitions Y V) (c : ℕ) (i j : ι) : Prop :=
  ∃ (l : ℕ) (a : Sec π (V i)), low π V i j a = low π V i j (t i j) ^ l * transSec π V d i j ∧
    Bnd k (systems π V x i) c a

structure ProjectiveData (π : Y ⟶ SSpec k) (V : ι → Y.Opens) (x : Locals V τ)
    (t : Locals V ι) [Fintype ι] : Prop where
  cover : CoordCover V t
  values : Values V t x
  infinity : ∀ i, AtInfinity k (systems π V x i) (systems π V t i)

theorem values_restrict {x : Locals V τ} (h : Values V t x) (i j : ι)
    {W : Y.Opens} (hi : W ≤ V i) (hj : W ≤ V j) (l : τ) :
    restrictSec hi (x i l) = restrictSec hi (t i j) * restrictSec hj (x j l) := by
  have he := congrArg (restrictSec (le_inf hi hj)) (h i j l)
  simp only [ratio, res_res, res_mul] at he
  exact he

namespace ProjectiveData

variable [Fintype ι] {π : Y ⟶ SSpec k} (h : ProjectiveData π V x t)
include h

theorem move (i j : ι) {W : Y.Opens} (hi : W ≤ V i) (hj : W ≤ V j)
    (he : W = V i ⊓ V j) : Change k (systems π V x i) (t i j) (cut π hi)
      (systems π V x j) (cut π hj) := by
  have hs := cutInvert π (h.cover.affine i) hi (t i j) (he.trans (h.cover.basic i j).symm)
  refine ⟨(h.infinity i).lin j, ?_, hs.kill, ?_⟩
  · intro l
    exact ⟨x i l, Bnd.gen k (systems π V x i) l, values_restrict h.values i j hi hj l⟩
  · intro b
    obtain ⟨n,a,ha⟩ := hs.den b
    exact ⟨n,a, ha.symm.trans (mul_comm ..)⟩

theorem charts {d : Transitions Y V} {c : ℕ} (hd : ∀ i j, Numerator π V x t d c i j) :
    Charts k (systems π V x) (systems π V t) (low π V) (high π V) (transSec π V d) c :=
  ⟨h.infinity, fun i j => h.move i j _ _ rfl, fun i j => h.move j i _ _ (inf_comm ..),
    h.cover.inv, hd⟩

variable [Fintype τ] [Y.IsSeparated] [Finite k]

set_option maxHeartbeats 500000 in
theorem compress {U : I → X.Opens} {g : Transitions X U} (hg : line U g)
    (f : Y ⟶ X) (r : ι → I) (hr : ∀ i, V i ≤ f ⁻¹ᵁ U (r i))
    {c C : ℕ} (hd : ∀ i j, Numerator π V x t (pull f g r hr) c i j)
    {o : ι} (hs : SmoothBound k (systems π V x o) C)
    {z : Y} (hz : z ∈ V o) (hbad : z ∉ diminished f U g) {n : ℕ} (hn : 0 < n) :
    ∃ (a : Sec π (V o)) (w : ∀ i, Sec π (V i)), z ∈ Y.basicOpen (U := V o) a ∧
      Bnd k (systems π V x o) (C*(n*c+3+1)) a ∧
      (∀ i, Bnd k (systems π V x i) (Fintype.card τ + (n*c+3+C*(Fintype.card τ+1))) (w i)) ∧
      ∀ i, low π V i o (w i) = transSec π V (pull f g r hr) i o ^ n *
        low π V i o (t i o) ^ (C*(Fintype.card τ+1)+2) * high π V i o a := by
  let v : Sec π (V o) →+* Y.residueField z := (Y.evaluation _ z hz).hom
  let p := ringChar k
  have hc : CharP k p := ringChar.charP _
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have he : ExpChar k p := .prime hp.out
  have hK : ExpChar (Y.residueField z) p :=
    expChar_of_injective_ringHom (v.comp (algebraMap k _)).injective p
  have hl := free_large (f := f) hg r hr h.cover.affine h.cover.positive
    (h.cover.generated z) hbad n hn
  have ha : ∀ᶠ m : ℕ in atTop, ∃ s, Fits (systems π V t) (low π V) (high π V)
      (transSec π V (pull f g r hr)) (n*m) (2*m) s ∧ v (s o) ≠ 0 := by
    filter_upwards [hl] with m hm
    obtain ⟨s, hgl, hx⟩ := hm
    have hg' := line_twist (line_pull r hr hg h.cover.cover) h.cover.bundle (n*m) (2*m)
    exact ⟨s,hgl,(Y.evaluation_ne_zero_iff_mem_basicOpen z hz _).mpr (nonzero_on hg' hgl hx hz)⟩
  obtain ⟨a,w,he',hw⟩ := (h.charts hd).compress v n p C hp.out.one_lt ha (hs.contract p v)
  exact ⟨a,w,(Y.evaluation_ne_zero_iff_mem_basicOpen z hz _).mp he',hw⟩

end ProjectiveData
end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p}
    {ι τ I : Type} {V : ι → L.T.Opens} {W : ι → L.Opens}
    {φ : ∀ i, L.FF (V i) →+* Ultra (L.Fib (W i))}

abbrev slice (W : ι → L.Opens) (n : ℕ) := fun i => W i n

def Lifted (φ : ∀ i, L.FF (V i) →+* Ultra (L.Fib (W i))) (x : Locals V τ)
    (y : ∀ n, Locals (slice W n) τ) : Prop :=
  ∀ i j, φ i (x i j) = lim (L.Fib (W i)) (fun n => y n i j)

theorem lifted (φ : ∀ i, L.FF (V i) →+* Ultra (L.Fib (W i))) (x : Locals V τ) :
    ∃ y : ∀ n, Locals (slice W n) τ, Lifted φ x y := by
  choose w hw using fun i j => onto (φ i (x i j))
  exact ⟨fun n i j => w i j n,fun i j => (hw i j).symm⟩

variable {x : Locals V τ} {y : ∀ n, Locals (slice W n) τ}
    {t : Locals V ι} {u : ∀ n, Locals (slice W n) ι}
    [M.IsSeparated] [L.T.IsSeparated]

omit [L.T.IsSeparated] in
theorem transfer_restrict {V V' : L.T.Opens} {W W' : L.Opens}
    {φ : L.FF V →+* Ultra (L.Fib W)} {θ : L.FF V' →+* Ultra (L.Fib W')}
    (h : L.Route V W φ) (g : L.Route V' W' θ) (hv : V' ≤ V) (hw : W' ≤ W)
    {a : L.FF V} {b : ∀ n, L.Fib W n} (hb : φ a = lim _ b) :
    θ (cut L.π hv a) = lim (L.Fib W') (fun n => cut (L.b n) (hw n) (b n)) := by
  have he := RingHom.ext_iff.mp (h.compat g hv hw) a
  rw [RingHom.comp_apply, RingHom.comp_apply,hb,down_lim] at he
  exact he

omit [L.T.IsSeparated] in
theorem transfer_low {i j : ι} {θ : L.FF (V i ⊓ V j) →+* Ultra (L.Fib (W i ⊓ W j))}
    (h : L.Route (V i) (W i) (φ i)) (g : L.Route _ _ θ)
    {a : L.FF (V i)} {b : ∀ n, L.Fib (W i) n} (hb : φ i a = lim _ b) :
    θ (low L.π V i j a) = lim (L.Fib (W i ⊓ W j)) (fun n => low (L.b n) (slice W n) i j (b n)) :=
  transfer_restrict h g inf_le_left inf_le_left hb

omit [L.T.IsSeparated] in
theorem transfer_high {i j : ι} {θ : L.FF (V i ⊓ V j) →+* Ultra (L.Fib (W i ⊓ W j))}
    (h : L.Route (V j) (W j) (φ j)) (g : L.Route _ _ θ)
    {a : L.FF (V j)} {b : ∀ n, L.Fib (W j) n} (hb : φ j a = lim _ b) :
    θ (high L.π V i j a) = lim (L.Fib (W i ⊓ W j)) (fun n => high (L.b n) (slice W n) i j (b n)) :=
  transfer_restrict h g inf_le_right inf_le_right hb

variable [Fintype ι] [Fintype τ]

theorem transfer_values (h : ∀ i, L.Cell (V i) (W i) (φ i))
    (ht : Lifted φ t u) (hx : Lifted φ x y) (hv : Values V t x) :
    ∀ᶠ n in large, Values (slice W n) (u n) (y n) := by
  unfold Values
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  obtain ⟨θ,hθ⟩ := (h i).route.inter (h j).route
  apply eventually_all.mpr
  intro l
  have he : low L.π V i j (x i l) = low L.π V i j (t i j) * high L.π V i j (x j l) :=
    hv i j l
  have he' := congrArg θ he
  rw [map_mul, transfer_low (φ := φ) (h i).route hθ (hx i l),
    transfer_low (φ := φ) (h i).route hθ (ht i j), transfer_high (φ := φ) (h j).route hθ (hx j l),
    ← map_mul] at he'
  exact Ultra.eq.mp he'

variable [IsNoetherianRing R] [LocallyOfFiniteType p] [CompactSpace M]

theorem transfer_data (h : ∀ i, L.Cell (V i) (W i) (φ i))
    (ht : Lifted φ t u) (hx : Lifted φ x y) (H : ProjectiveData L.π V x t) :
    ∀ᶠ n in large, ProjectiveData (L.b n) (slice W n) (y n) (u n) := by
  have hd : ∀ᶠ n in large, ∀ i, u n i i = 1 := by
    apply eventually_all.mpr
    intro i
    have he := ht i i
    rw [H.cover.diag] at he
    have he' : lim (L.Fib (W i)) (fun n => u n i i) = lim _ 1 := by
      exact he.symm.trans ((map_one _).trans (map_one _).symm)
    exact Ultra.eq.mp he'
  have hb : ∀ᶠ n in large, ∀ i j, nz (π := L.b n) (V := W i n) (u n i j) = W i n ⊓ W j n :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      spread_basic (h i) (h j) (ht i j) (H.cover.basic i j)
  have hinf : ∀ᶠ n in large, ∀ i, AtInfinity (k n) (systems (L.b n) (slice W n) (y n) i)
      (systems (L.b n) (slice W n) (u n) i) := by
    apply eventually_all.mpr
    intro i
    exact (h i).model.infinity (y := fun n => systems (L.b n) (slice W n) (y n) i)
      (u := fun n => systems (L.b n) (slice W n) (u n) i) (hx i) (ht i) (H.infinity i)
  filter_upwards [hd,hb,hinf,transfer_values h ht hx H.values,transfer_values h ht ht H.cover.agree,
    spread_cover h H.cover.cover] with n hd hb hi hv ht hc
  exact ⟨⟨hc,fun i => (h i).affine n,hd,hb,ht⟩,hv,hi⟩

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra MvPolynomial

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p} {ι τ I : Type}
    {V : ι → L.T.Opens} {W : ι → L.Opens}
    {φ : ∀ i, L.FF (V i) →+* Ultra (L.Fib (W i))}
    {x : Locals V τ} {y : ∀ n, Locals (slice W n) τ}
    {t : Locals V ι} {u : ∀ n, Locals (slice W n) ι}

def Along (L : Family k p) (V : ι → L.T.Opens) (W : ι → L.Opens)
    (d : Transitions L.T V) (b : ∀ n, Transitions (L.Y n) (slice W n)) : Prop :=
  ∀ i j, ∀ θ, L.Route (V i ⊓ V j) (W i ⊓ W j) θ →
    θ (transSec L.π V d i j) = lim (L.Fib (W i ⊓ W j))
      (fun n => transSec (L.b n) (slice W n) (b n) i j)

theorem along_pull [M.IsSeparated] {U : I → M.Opens} (g : Transitions M U)
    {B : ι → M.Opens} (hB : ∀ i, IsAffineOpen (B i))
    (r : ι → I) (hb : ∀ i, B i ≤ U (r i)) (hv : ∀ i, V i ≤ L.q ⁻¹ᵁ B i)
    (hw : ∀ i, W i ≤ L.underlying (B i))
    (hv' : ∀ i, V i ≤ L.q ⁻¹ᵁ U (r i))
    (hw' : ∀ n i, W i n ≤ L.f n ⁻¹ᵁ U (r i)) :
    L.Along V W (pull L.q g r hv') (fun n => pull (L.f n) g r (hw' n)) := by
  intro i j θ hθ
  have hi : V i ⊓ V j ≤ L.q ⁻¹ᵁ (B i ⊓ B j) := inf_le_inf (hv i) (hv j)
  have hj : W i ⊓ W j ≤ L.underlying (B i ⊓ B j) := fun n => inf_le_inf (hw i n) (hw j n)
  have he := hθ.project ((hB i).inf (hB j)) hi hj
  let e := inf_le_inf (hb i) (hb j)
  have hh := congrArg (fun f => RingHom.comp f (res e)) he
  change (θ.comp _).comp _ = (L.orig _ _ _).comp _ at hh
  erw [RingHom.comp_assoc, res_app', L.orig_res] at hh
  exact RingHom.ext_iff.mp hh (g (r i) (r j))

variable [Fintype ι] [M.IsSeparated] [L.T.IsSeparated]
    {d : Transitions L.T V} {b : ∀ n, Transitions (L.Y n) (slice W n)}

theorem one_bound (h : ∀ i, L.Cell (V i) (W i) (φ i))
    (ht : Lifted φ t u) (hx : Lifted φ x y) (H : ProjectiveData L.π V x t)
    (hd : L.Along V W d b) (i j : ι) :
    ∃ c, ∀ᶠ n in large, ∀ m ≥ c, Numerator (L.b n) (slice W n) (y n) (u n) (b n) m i j := by
  have hh := cutInvert L.π (h i).route.aff inf_le_left (t i j) (H.cover.basic i j).symm
  obtain ⟨l,a,ha⟩ := hh.den (transSec L.π V d i j)
  obtain ⟨P,he⟩ := (H.infinity i).gen a
  obtain ⟨w, hw⟩ := onto (φ i a)
  have hb : ∀ᶠ n in large, Bnd (k n) (systems (L.b n) (slice W n) (y n) i) P.totalDegree (w n) :=
    (h i).model.base.bounded (y := fun n => systems (L.b n) (slice W n) (y n) i)
      (hx i) hw.symm (show Bnd (Ultra k) (systems L.π V x i) P.totalDegree a from ⟨P,he,le_rfl⟩)
  obtain ⟨θ,hθ⟩ := (h i).route.inter (h j).route
  have he' : low L.π V i j a = low L.π V i j (t i j) ^ l * transSec L.π V d i j :=
    ha.symm.trans (mul_comm ..)
  have hg := congrArg θ he'
  rw [map_mul, map_pow, transfer_low (φ := φ) (h i).route hθ hw.symm,
    transfer_low (φ := φ) (h i).route hθ (ht i j), hd i j _ hθ, ← map_pow, ← map_mul] at hg
  refine ⟨P.totalDegree, ?_⟩
  filter_upwards [hb, Ultra.eq.mp hg] with n hn hne
  exact fun _ hm => ⟨l,w n,hne,hn.mono hm⟩

theorem all_bounds (h : ∀ i, L.Cell (V i) (W i) (φ i))
    (ht : Lifted φ t u) (hx : Lifted φ x y) (H : ProjectiveData L.π V x t)
    (hd : L.Along V W d b) :
    ∃ c, ∀ᶠ n in large, ∀ i j, Numerator (L.b n) (slice W n) (y n) (u n) (b n) c i j := by
  choose c hc using one_bound h ht hx H hd
  let a (p : ι × ι) := c p.1 p.2
  refine ⟨Finset.univ.sup a, eventually_all.mpr fun i => eventually_all.mpr fun j => ?_⟩
  exact (hc i j).mono fun n hn => hn _ (Finset.le_sup (f := a) (Finset.mem_univ (i,j)))

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

theorem pick_two {A B : ℕ → Type} [∀ n, Nonempty (A n)] [∀ n, Nonempty (B n)]
    {P : ∀ n, A n → B n → Prop} (h : ∀ᶠ n in large, ∃ a b, P n a b) :
    ∃ (a : ∀ n, A n) (b : ∀ n, B n), ∀ᶠ n in large, P n (a n) (b n) := by
  classical
  choose! a b h' using fun n (hn : ∃ a b, P n a b) => hn
  exact ⟨a,b,h.mono h'⟩

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p} {ι τ I : Type}
    {V : ι → L.T.Opens} {W : ι → L.Opens}
    {φ : ∀ i, L.FF (V i) →+* Ultra (L.Fib (W i))}
    {x : Locals V τ} {y : ∀ n, Locals (slice W n) τ}
    {t : Locals V ι} {u : ∀ n, Locals (slice W n) ι}
    {d : Transitions L.T V} {b : ∀ n, Transitions (L.Y n) (slice W n)}
    [IsNoetherianRing R] [LocallyOfFiniteType p] [CompactSpace M] [M.IsSeparated]
    [L.T.IsSeparated] [AlgebraicGeometry.IsIntegral L.T]

omit [IsNoetherianRing R] [CompactSpace M] [M.IsSeparated] [L.T.IsSeparated] in
theorem faithful {V : L.T.Opens} {W : L.Opens} {φ : L.FF V →+* Ultra (L.Fib W)}
    (h : L.Cell V W φ) : Function.Injective φ := by
  have : LocallyOfFiniteType L.π := MorphismProperty.of_isPullback L.pb inferInstance
  have : Algebra.FiniteType (Ultra k) (L.FF V) := sec_finite L.π h.route.aff
  have : _root_.IsReduced (L.FF V) := inferInstanceAs (_root_.IsReduced Γ(L.T,V))
  exact h.model.injective

theorem recover_match (h : ∀ i, L.Cell (V i) (W i) (φ i))
    (ht : Lifted φ t u) (hd : L.Along V W d b) (H : CoordCover V t)
    {o i : ι} {a : L.FF (V o)} {w : L.FF (V i)} {v : ∀ n, L.Fib (W o) n}
    {s : ∀ n, L.Fib (W i) n}
    (ha : φ o a = lim _ v) (hw : φ i w = lim _ s)
    {m l : ℕ} (he : ∀ᶠ n in large, low (L.b n) (slice W n) i o (s n) =
      transSec (L.b n) (slice W n) (b n) i o ^ m * low (L.b n) (slice W n) i o (u n i o) ^ l *
        high (L.b n) (slice W n) i o (v n)) :
    low L.π V i o w = transSec L.π V d i o ^ m * low L.π V i o (t i o) ^ l *
      high L.π V i o a := by
  obtain ⟨θ,hθ⟩ := (h i).inter (h o) (a := t i o) (H.basic i o)
  apply faithful hθ
  rw [map_mul, map_mul, map_pow, map_pow, hd i o _ hθ.route,
    transfer_low (φ := φ) (h i).route hθ.route hw, transfer_low (φ := φ) (h i).route hθ.route (ht i o),
    transfer_high (φ := φ) (h o).route hθ.route ha, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
  exact Ultra.eq.mpr he

variable [Fintype τ]

theorem recover_free (h : ∀ i, L.Cell (V i) (W i) (φ i))
    (ht : Lifted φ t u) (hx : Lifted φ x y)
    (hd : L.Along V W d b) (H : CoordCover V t) (hne : ∀ i, Nonempty (V i))
    (hl : line V d) {o : ι} {z : L.T} {z' : ∀ n, L.Y n} (hz : L.Tracks z' z) (ho : z ∈ V o)
    {m l a₀ w₀ : ℕ}
    (he : ∀ᶠ n in large, ∃ (a : L.Fib (W o) n) (w : ∀ i, L.Fib (W i) n),
      z' n ∈ nz (π := L.b n) (V := W o n) a ∧ Bnd (k n) (systems (L.b n) (slice W n) (y n) o) a₀ a ∧
      (∀ i, Bnd (k n) (systems (L.b n) (slice W n) (y n) i) w₀ (w i)) ∧
      ∀ i, low (L.b n) (slice W n) i o (w i) = transSec (L.b n) (slice W n) (b n) i o ^ m *
        low (L.b n) (slice W n) i o (u n i o) ^ l * high (L.b n) (slice W n) i o a) :
    freeAt (twist d (ratio V t) m l) z := by
  obtain ⟨v,s,hvs⟩ := pick_two he
  obtain ⟨a,ha⟩ := (h o).model.base.recover (x := systems L.π V x o)
    (y := fun n => systems (L.b n) (slice W n) (y n) o) (hx o) (b := v)
    (d := a₀) (hvs.mono fun n hn => hn.2.1)
  have hw (i) := (h i).model.base.recover (x := systems L.π V x i)
    (y := fun n => systems (L.b n) (slice W n) (y n) i) (hx i) (b := fun n => s n i)
    (d := w₀) (hvs.mono fun n hn => hn.2.2.1 i)
  choose w hw' using hw
  have hn := ((hz (h o).route ((h o).follows hz ho)).2 _ _ ha).mpr (hvs.mono fun n hn => hn.1)
  exact free_of_matches hne (line_twist hl H.bundle m l) (o := o) (a := a) hn w
    (fun i => recover_match h ht hd H ha (hw' i) (m := m) (l := l)
      (hvs.mono fun n hn => hn.2.2.2 i))

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] [∀ n, Finite (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} {L : Family k p} {ι τ I : Type}
    {V : ι → L.T.Opens} {x : Locals V τ} {t : Locals V ι}
    [IsNoetherianRing R] [LocallyOfFiniteType p] [CompactSpace M] [M.IsSeparated]
    [L.T.IsSeparated] [AlgebraicGeometry.IsIntegral L.T]
    [Fintype ι] [Fintype τ]

set_option maxHeartbeats 700000 in
theorem fixed_twist {U : I → M.Opens} {g : Transitions M U} (hg : line U g)
    (H : ProjectiveData L.π V x t) (hne : ∀ i, Nonempty (V i))
    (hs : ∀ i, Algebra.IsStandardSmooth (Ultra k) (L.FF (V i)))
    {B : ι → M.Opens} (hB : ∀ i, IsAffineOpen (B i))
    (r : ι → I) (hb : ∀ i, B i ≤ U (r i)) (hv : ∀ i, L.Ready (B i) (V i))
    {z : L.T} {z' : ∀ n, L.Y n} (hz : L.Tracks z' z)
    (hbad : ∀ n, z' n ∉ diminished (L.f n) U g) : FixedTwist L.q U g z := by
  classical
  choose W φ hw h using fun i => (hv i).2
  have hq (i) := (hv i).1.trans (L.q.preimage_mono (hb i))
  have hf (n i) := (hw i n).trans ((L.f n).preimage_mono (hb i))
  have hd := along_pull g hB r hb (fun i => (hv i).1) hw hq hf
  obtain ⟨y,hy⟩ := lifted φ x
  obtain ⟨u,hu⟩ := lifted φ t
  have hdata := transfer_data h hu hy H
  obtain ⟨c, hc⟩ := all_bounds h hu hy H hd
  obtain ⟨o, ho⟩ := H.cover.cover z
  obtain ⟨C, hC⟩ := (h o).model.smooth (hs o) (x := systems L.π V x o)
    (y := fun n => systems (L.b n) (slice W n) (y n) o) (hy o) (H.infinity o).gen
  let l := C*(Fintype.card τ+1)+2
  refine ⟨ι, V, r, hq, fun i j => ratio V t i j ^ l, line_pow H.cover.bundle l, fun m hm => ?_⟩
  have ee : twist (pull L.q g r hq) (fun i j => ratio V t i j ^ l) m 1 =
      twist (pull L.q g r hq) (ratio V t) m l := by funext i j; simp [twist]
  rw [ee]
  have hl := line_pull r hq hg H.cover.cover
  refine recover_free h hu hy hd H.cover hne hl hz ho (m := m) (l := l)
    (a₀ := C*(m*c+3+1)) (w₀ := Fintype.card τ + (m*c+3+C*(Fintype.card τ+1))) ?_
  filter_upwards [hdata,hc,hC,(h o).follows hz ho] with n hn hd' hs' ho'
  have : IsSeparated (L.f n) := MorphismProperty.of_isPullback (L.fiber n).flip inferInstance
  have : (L.Y n).IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from (L.f n)]
    infer_instance
  exact hn.compress hg (L.f n) r (hf n) hd' hs' ho' (hbad n) hm

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {T Z : Scheme.{0}} {F E : Type} [Field F] [Field E]
    {π : T ⟶ SSpec F} {π' : Z ⟶ SSpec E} {e : F →+* E} {h : Z ⟶ T}

theorem flat_surj (e : F →+* E) : Flat (sp e) ∧ Surjective (sp e) := by
  apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom e)).mpr
  let := e.toAlgebra
  exact (inferInstance : Module.FaithfullyFlat F E)

theorem fieldChange (H : IsPullback h π' π (sp e)) : Flat h ∧ Surjective h :=
  ⟨MorphismProperty.of_isPullback H.flip (flat_surj e).1,
    MorphismProperty.of_isPullback H.flip (flat_surj e).2⟩

theorem integral_change (H : IsPullback h π' π (sp e)) (he : e.IsIntegral) : IsIntegralHom h :=
  MorphismProperty.of_isPullback H.flip
    (IsIntegralHom.SpecMap_iff (φ := CommRingCat.ofHom e) |>.mpr he)

theorem reduced_descent (h : Z ⟶ T) [Flat h] [Surjective h] [AlgebraicGeometry.IsReduced Z] :
    AlgebraicGeometry.IsReduced T := by
  have hh (t : T) : _root_.IsReduced (T.presheaf.stalk t) := by
    obtain ⟨z,rfl⟩ := h.surjective t
    have hi : Function.Injective (h.stalkMap z).hom := by
      algebraize [(h.stalkMap z).hom]
      have : Module.FaithfullyFlat (T.presheaf.stalk (h z)) (Z.presheaf.stalk z) :=
        @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
          (Flat.stalkMap h z) (h.toLRSHom.prop z)
      exact ‹RingHom.FaithfullyFlat _›.injective
    exact isReduced_of_injective _ hi
  exact isReduced_of_isReduced_stalk T

theorem descend_properties (H : IsPullback h π' π (sp e)) [AlgebraicGeometry.IsIntegral Z]
    [Smooth π'] [IsProper π'] [IsSeparated π] [LocallyOfFiniteType π] :
    AlgebraicGeometry.IsIntegral T ∧ Smooth π ∧ IsProper π := by
  obtain ⟨hf,hs⟩ := fieldChange H
  have fpp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) (sp e) :=
    ⟨⟨(flat_surj e).2,(flat_surj e).1⟩,inferInstance⟩
  have had : UniversallyClosed π :=
    MorphismProperty.of_isPullback_of_descendsAlong H.flip fpp (inferInstance : UniversallyClosed π')
  exact ⟨(isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨Function.Surjective.irreducibleSpace h.continuous h.surjective, reduced_descent h⟩,
    MorphismProperty.of_isPullback_of_descendsAlong H.flip fpp (inferInstance : Smooth π'),
    IsProper.mk⟩

theorem closed_fiber (H : IsPullback h π' π (sp e)) [LocallyOfFiniteType π] (x : T)
    (hx : IsClosed ({x} : Set T)) : (h ⁻¹' {x}).Finite := by
  have : IsClosedImmersion (T.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hfin : IsFinite (T.fromSpecResidueField x ≫ π) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hf : IsPullback (h.fiberι x) (h.fiberToSpecResidueField x) h (T.fromSpecResidueField x) :=
    .of_hasPullback _ _
  have : IsFinite (h.fiberι x ≫ π') :=
    MorphismProperty.of_isPullback (hf.paste_horiz H.flip).flip hfin
  have ht : (Set.univ : Set (h.fiber x)).Finite := by
    simpa using (h.fiberι x ≫ π').finite_preimage (Set.finite_univ : (Set.univ : Set (SSpec E)).Finite)
  rw [← h.range_fiberι]
  simpa only [Set.image_univ] using ht.image (h.fiberι x)

theorem middle {M : Scheme.{0}} {R : Type} [CommRing R] {p : M ⟶ SSpec R}
    {q : T ⟶ M} {q' : Z ⟶ M} {r : R →+* F} {s : R →+* E}
    (H : IsPullback q π p (sp r)) (H' : IsPullback q' π' p (sp s))
    (he : e.comp r = s) :
    ∃ h : Z ⟶ T, IsPullback h π' π (sp e) ∧ h ≫ q = q' := by
  subst s
  rw [sp_comp] at H'
  have hw := H'.w.trans (Category.assoc ..).symm
  let h := H.lift q' (π' ≫ sp e) hw
  have hh : h ≫ q = q' := H.lift_fst ..
  exact ⟨h, IsPullback.of_right (hh.symm ▸ H' : IsPullback (h ≫ q) π' p (sp e ≫ sp r))
    (H.lift_snd ..) H, hh⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.BaseSquare
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

variable {F E A B : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra E B] {q : A →+* B}
    (H : BaseSquare (algebraMap F A) (algebraMap F E) q (algebraMap E B))

def act (σ : E ≃ₐ[F] E) : B →+* B :=
  (H.desc q ((algebraMap E B).comp σ.toRingEquiv.toRingHom)
    (by rw [H.comm]; ext a; exact congrArg (algebraMap E B) (σ.commutes a).symm)).choose

theorem act_q (σ : E ≃ₐ[F] E) (a : A) : H.act σ (q a) = q a :=
  RingHom.ext_iff.mp (H.desc q ((algebraMap E B).comp σ.toRingEquiv.toRingHom) (by rw [H.comm]; ext a; exact congrArg (algebraMap E B) (σ.commutes a).symm)).choose_spec.1 a

theorem act_e (σ : E ≃ₐ[F] E) (a : E) : H.act σ (algebraMap E B a) = algebraMap E B (σ a) :=
  RingHom.ext_iff.mp (H.desc q ((algebraMap E B).comp σ.toRingEquiv.toRingHom) (by rw [H.comm]; ext a; exact congrArg (algebraMap E B) (σ.commutes a).symm)).choose_spec.2 a

theorem act_one (b : B) : H.act 1 b = b := by
  have eq : H.act 1 = RingHom.id B :=
    H.unique _ _ (RingHom.ext fun a => H.act_q 1 a) (RingHom.ext fun a => H.act_e 1 a)
  rw [eq]; rfl

theorem act_mul (σ τ : E ≃ₐ[F] E) (b : B) : H.act σ (H.act τ b) = H.act (σ * τ) b := by
  have eq : (H.act σ).comp (H.act τ) = H.act (σ*τ) :=
    H.unique _ _ (by ext; simp only [RingHom.comp_apply, act_q])
      (by ext; simp only [RingHom.comp_apply, act_e]; rfl)
  exact RingHom.ext_iff.mp eq b

include H in
theorem basis :
    ∃ (I : Type) (v : Module.Basis I E B) (w : I → A), ∀ i, v i = q (w i) := by
  let r : A →+* E ⊗[F] A := Algebra.TensorProduct.includeRight.toRingHom
  have G : BaseSquare (algebraMap F A) (algebraMap F E) r (algebraMap E (E ⊗[F] A)) :=
    of_pushout (CommRingCat.isPushout_tensorProduct F E A).flip
  obtain ⟨p,hp,hp'⟩ := G.desc q (algebraMap E B) H.comm
  obtain ⟨s,hs,hs'⟩ := H.desc r (algebraMap E _) G.comm
  have e : p.comp s = RingHom.id B := H.unique _ _
    (by rw [RingHom.comp_assoc, hs, hp]; rfl) (by rw [RingHom.comp_assoc, hs', hp']; rfl)
  have d : s.comp p = RingHom.id _ := G.unique _ _
    (by rw [RingHom.comp_assoc, hp, hs]; rfl) (by rw [RingHom.comp_assoc, hp', hs']; rfl)
  let a : E ⊗[F] A ≃+* B :=
    { p with
      invFun := s
      left_inv := RingHom.ext_iff.mp d
      right_inv := RingHom.ext_iff.mp e }
  let f : E ⊗[F] A ≃ₐ[E] B := AlgEquiv.ofRingEquiv (f := a) (RingHom.ext_iff.mp hp')
  let b := Module.Free.chooseBasis F A
  refine ⟨_, (b.baseChange E).map f.toLinearEquiv, b, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact RingHom.ext_iff.mp hp (b i)

theorem finite_tuple {I J : Type} [Finite I] {W : I → Type} (u : J → ∀ i, W i)
    (hu : ∀ i, (Set.range fun j => u j i).Finite) : (Set.range u).Finite :=
  (Set.Finite.pi' hu).subset (by rintro _ ⟨j,rfl⟩ i; exact ⟨j,rfl⟩)

variable [IsGalois F E]

theorem finite_orbit (b : B) : (Set.range fun σ : E ≃ₐ[F] E => H.act σ b).Finite := by
  classical
  obtain ⟨I,v,w,hv⟩ := H.basis
  let t := (v.repr b).support
  have hsum : (∑ i ∈ t, (v.repr b) i • v i) = b := v.linearCombination_repr b
  let f (σ : E ≃ₐ[F] E) (i : t) := σ (v.repr b i)
  have hfin : (Set.range f).Finite := by
    apply finite_tuple
    intro i
    apply (Set.finite_coe_iff.mp (inferInstance : Finite (↑((minpoly F (v.repr b i)).aroots E).toFinset : Set E))).subset
    rintro _ ⟨σ,rfl⟩
    exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval_algHom F σ.toAlgHom _⟩)
  apply (hfin.image (fun c => ∑ i : t, c i • v i)).subset
  rintro _ ⟨σ,rfl⟩
  refine ⟨f σ, ⟨σ,rfl⟩, ?_⟩
  change ∑ i : t, σ (v.repr b i) • v i = _
  rw [Finset.sum_coe_sort t (fun i => σ (v.repr b i) • v i)]
  conv_rhs => rw [← hsum]
  simp only [map_sum, Algebra.smul_def, map_mul, hv, act_q, act_e]

theorem fixed (b : B) (h : ∀ σ : E ≃ₐ[F] E, H.act σ b = b) : ∃ a, q a = b := by
  classical
  obtain ⟨I,v,w,hv⟩ := H.basis
  let t := (v.repr b).support
  have hsum : (∑ i ∈ t, (v.repr b) i • v i) = b := v.linearCombination_repr b
  have hf (i : I) : ∃ c, algebraMap F E c = v.repr b i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) _).mpr
    intro σ
    by_cases hi : i ∈ t
    · have he : (∑ j ∈ t, σ (v.repr b j) • v j) = b := by
        conv_rhs => rw [← h σ, ← hsum]
        simp only [map_sum, Algebra.smul_def, map_mul, hv, act_q, act_e]
      have eq := congrArg (v.coord i) he
      simpa only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hi] using eq
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  choose c hc using hf
  refine ⟨∑ i ∈ t, c i • w i, ?_⟩
  rw [map_sum, ← hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, hv, ← hc]
  exact congrArg (· * q (w i)) (RingHom.ext_iff.mp H.comm (c i))

theorem orbit_product {I : Type} [Finite I] {A B : I → Type} [∀ i, CommRing (A i)]
    [∀ i, CommRing (B i)] [∀ i, Algebra F (A i)] [∀ i, Algebra E (B i)]
    {q : ∀ i, A i →+* B i}
    (G : ∀ i, BaseSquare (algebraMap F (A i)) (algebraMap F E) (q i) (algebraMap E (B i)))
    (u : ∀ i, I → B i) :
    ∃ (J : Type) (_ : Fintype J) (σ : J → E ≃ₐ[F] E) (a : ∀ i, I → A i),
      (∃ l, ∀ i j, (G i).act (σ l) (u i j) = u i j) ∧
      ∀ i j, q i (a i j) = ∏ l : J, (G i).act (σ l) (u i j) := by
  classical
  let z (σ : E ≃ₐ[F] E) (i j : I) := (G i).act σ (u i j)
  have hf : (Set.range z).Finite :=
    finite_tuple _ fun i => finite_tuple _ fun j => (G i).finite_orbit (u i j)
  let J := Set.range z
  let : Fintype J := hf.fintype
  choose σ hσ using fun l : J => l.property
  let p (τ : E ≃ₐ[F] E) (l : J) : J := ⟨z (τ * σ l), _, rfl⟩
  have hp (τ) (l : J) (i j : I) :
      (p τ l).val i j = (G i).act τ (l.val i j) := by
    change (G i).act (τ * σ l) (u i j) = _
    rw [← act_mul, ← hσ l]
  have he (τ : E ≃ₐ[F] E) (l : J) : p τ⁻¹ (p τ l) = l := by
    apply Subtype.ext
    funext i j
    rw [hp, hp, act_mul, inv_mul_cancel, act_one]
  have ha (i j) : ∃ a, q i a = ∏ l : J, (G i).act (σ l) (u i j) := by
    apply (G i).fixed
    intro τ
    rw [map_prod]
    apply Fintype.prod_equiv (show J ≃ J from ⟨p τ, p τ⁻¹, he τ, by intro a; simpa only [inv_inv] using he τ⁻¹ a⟩)
    intro l
    change (G i).act τ (z (σ l) i j) = z (σ (p τ l)) i j
    rw [hσ, hσ, hp]
  choose a ha using ha
  refine ⟨J,inferInstance,σ,a,⟨⟨z 1,1,rfl⟩,fun i j => ?_⟩,ha⟩
  change z (σ _) i j = _
  rw [hσ]
  exact (G i).act_one _

end DiminishedReduction.BaseSquare
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {T Z : Scheme.{0}} {F E : Type} [Field F] [Field E] [Algebra F E]
    {π : T ⟶ SSpec F} {π' : Z ⟶ SSpec E} {h : Z ⟶ T}
    (H : IsPullback h π' π (sp (algebraMap F E))) [IsAffineHom h]

def back (h : Z ⟶ T) (V : T.Opens) : Γ(T,V) →+* Γ(Z,h ⁻¹ᵁ V) :=
  app h V (h ⁻¹ᵁ V) le_rfl

omit [IsAffineHom h] in
theorem back_res {U V : T.Opens} (k : V ≤ U) (f : Γ(T,U)) :
    back h V (restrictSec k f) = restrictSec (h.preimage_mono k) (back h U f) := by
  exact RingHom.ext_iff.mp ((res_app' h le_rfl k).trans (app_res h le_rfl (h.preimage_mono k)).symm) f

include H in
theorem secSquare {U : T.Opens} (hU : IsAffineOpen U) :
    BaseSquare (algebraMap F (Sec π U)) (algebraMap F E)
      (show Sec π U →+* Sec π' (h ⁻¹ᵁ U) from back h U) (algebraMap E (Sec π' (h ⁻¹ᵁ U))) :=
  square π H hU (hU.preimage h)

theorem gal_res {U V : T.Opens} (k : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (σ : E ≃ₐ[F] E) (b : Γ(Z,h ⁻¹ᵁ U)) :
    (secSquare H hV).act σ (restrictSec (h.preimage_mono k) b) =
      restrictSec (h.preimage_mono k) ((secSquare H hU).act σ b) := by
  let r := cut π' (h.preimage_mono k)
  have he : ((secSquare H hV).act σ).comp r.toRingHom =
      r.toRingHom.comp ((secSquare H hU).act σ) := by
    apply (secSquare H hU).unique
    · ext a
      have hb : r (back h U a) = back h V (restrictSec k a) := (back_res k a).symm
      change (secSquare H hV).act σ (r (back h U a)) = r ((secSquare H hU).act σ (back h U a))
      erw [hb, (secSquare H hV).act_q σ (restrictSec k a), (secSquare H hU).act_q σ a]
      exact hb.symm
    · ext a
      change (secSquare H hV).act σ (r (algebraMap E _ a)) =
        r ((secSquare H hU).act σ (algebraMap E _ a))
      erw [r.commutes, (secSquare H hV).act_e, (secSquare H hU).act_e, r.commutes]
  exact RingHom.ext_iff.mp he b

theorem back_inj [Surjective h] [AlgebraicGeometry.IsReduced T] (U : T.Opens) :
    Function.Injective (back h U) := by
  have : IsSchemeTheoreticallyDominant h := .of_isDominant _
  unfold back app
  rw [Scheme.Hom.appLE_eq_app]
  exact h.app_injective U

include H in
theorem norm_descent [IsGalois F E] [T.IsSeparated] [Surjective h]
    [AlgebraicGeometry.IsReduced T] {I : Type} [Fintype I] (V : I → T.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (u : Locals (fun i => h ⁻¹ᵁ V i) I)
    (hd : ∀ i, u i i = 1) (ha : Values (fun i => h ⁻¹ᵁ V i) u u) :
    ∃ w : Locals V I, (∀ i, w i i = 1) ∧ Values V w w ∧
      ∀ i j, h ⁻¹ᵁ T.basicOpen (w i j) ≤ Z.basicOpen (u i j) := by
  classical
  let G := fun i => secSquare H (hV i)
  obtain ⟨J,_,σ,a₀,⟨l,hl⟩,hw⟩ := BaseSquare.orbit_product G u
  let a : Locals V I := a₀
  let z (m : J) : Locals (fun i => h ⁻¹ᵁ V i) I := fun i j => (G i).act (σ m) (u i j)
  have hz (i j) : back h (V i) (a i j) = ∏ m : J, z m i j := hw i j
  refine ⟨a,fun i => back_inj (h := h) (V i) ?_,?_,?_⟩
  · rw [map_one, hz]
    exact Finset.prod_eq_one fun m _ => by unfold z; rw [hd]; exact map_one _
  · intro i j k
    apply back_inj (h := h) (V i ⊓ V j)
    unfold ratio
    rw [map_mul, back_res, back_res, back_res, hz, hz, hz]
    change res (h.preimage_mono (inf_le_left (a := V i) (b := V j))) _ = res (h.preimage_mono (inf_le_left (a := V i) (b := V j))) _ * res (h.preimage_mono (inf_le_right (a := V i) (b := V j))) _
    rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro m _
    have hi := (hV i).inf (hV j)
    have he := congrArg ((secSquare H hi).act (σ m)) (ha i j k)
    unfold ratio at he
    erw [map_mul] at he
    rw [res_apply, res_apply, res_apply]
    unfold z G
    erw [← gal_res H inf_le_left (hV i) hi, ← gal_res H inf_le_left (hV i) hi, ← gal_res H inf_le_right (hV j) hi]
    exact he
  · intro i j
    have he : Z.basicOpen (U := h ⁻¹ᵁ V i) (back h _ (a i j)) = h ⁻¹ᵁ T.basicOpen (a i j) :=
      (Scheme.basicOpen_appLE h _ _ le_rfl (a i j)).trans
        (inf_eq_right.mpr (h.preimage_mono (T.basicOpen_le _)))
    rw [← he, hz]
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem (fun m => z m i j) (Finset.mem_univ l)
    erw [hb, Scheme.basicOpen_mul]
    exact inf_le_left.trans (le_of_eq (congrArg Z.basicOpen (hl i j)))

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X : Scheme.{0}} {I J : Type} {U : I → X.Opens} {a : Transitions X U}
    {s t : ∀ i, Γ(X,U i)} {W : X.Opens}

theorem unit_on (ha : line U a) (hs : glues U a s) (h : W ≤ domain s)
    (i : I) (hi : W ≤ U i) : IsUnit (restrictSec hi (s i)) := by
  have hv : W ≤ X.basicOpen (s i) := by rw [domain_eq ha hs]; exact le_inf hi h
  have hu : IsUnit (restrictSec (X.basicOpen_le _) (s i)) :=
    X.toRingedSpace.isUnit_res_basicOpen _
  rw [← show restrictSec hv (restrictSec (X.basicOpen_le _) (s i)) = restrictSec hi (s i)
    from res_res ..]
  exact hu.map _

theorem quotient_exists (ha : line U a) (hs : glues U a s) (ht : glues U a t)
    (h : W ≤ domain s) :
    ∃ v : Γ(X,W), ∀ i (B : X.Opens) (hB : B ≤ W) (hi : B ≤ U i),
      restrictSec hB v * restrictSec hi (s i) = restrictSec hi (t i) := by
  have ex (i) : ∃ v : Γ(X,W ⊓ U i),
      v * restrictSec inf_le_right (s i) = restrictSec inf_le_right (t i) := by
    obtain ⟨b,hb⟩ := (unit_on ha hs (inf_le_left.trans h) i
      (inf_le_right : W ⊓ U i ≤ U i)).exists_left_inv
    exact ⟨restrictSec inf_le_right (t i) * b, by rw [mul_assoc,hb,mul_one]⟩
  choose f hf using ex
  have hh (i) (B : X.Opens) (hb : B ≤ W) (hi : B ≤ U i) :
      restrictSec (le_inf hb hi) (f i) * restrictSec hi (s i) = restrictSec hi (t i) := by
    have e := congrArg (restrictSec (le_inf hb hi)) (hf i)
    rwa [res_mul, res_res, res_res] at e
  have hg (i j) (B : X.Opens) (hb : B ≤ W) (hi : B ≤ U i) (hj : B ≤ U j) :
      restrictSec (le_inf hb hi) (f i) = restrictSec (le_inf hb hj) (f j) := by
    apply (unit_on ha hs (hb.trans h) i hi).mul_right_cancel
    rw [hh i B hb hi, glues_on ht i j hi hj, glues_on hs i j hi hj, mul_left_comm _ _ (restrictSec hj (s j)), hh j B hb hj]
  obtain ⟨v,hv⟩ := (X.sheaf.existsUnique_gluing' (fun i => W ⊓ U i) W
    (fun _ => homOfLE inf_le_left) (local_cover ha.1 _) f (fun i j =>
      hg i j _ (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right))).exists
  refine ⟨v, fun i B hb hi => ?_⟩
  have hj : restrictSec (V := W ⊓ U i) inf_le_left v = f i := hv i
  have e := hh i B hb hi
  erw [← hj, res_res] at e
  exact e

theorem ratios_exist (ha : line U a) (s : J → ∀ i, Γ(X,U i)) (hs : ∀ i, glues U a (s i))
    {V : J → X.Opens} (h : ∀ i, V i ≤ domain (s i)) :
    ∃ w : Locals V J, (∀ i, w i i = 1) ∧ Values V w w ∧
      ∀ i j, X.basicOpen (w i j) = V i ⊓ domain (s j) := by
  choose w hw using fun i j => quotient_exists ha (hs i) (hs j) (h i)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    apply X.sheaf.eq_of_locally_eq' (fun j => V i ⊓ U j) _ (fun _ => homOfLE inf_le_left)
      (local_cover ha.1 _)
    intro j
    apply (unit_on ha (hs i) (inf_le_left.trans (h i)) j inf_le_right).mul_right_cancel
    change restrictSec inf_le_left _ * _ = restrictSec inf_le_left _ * _
    rw [hw, show restrictSec (V := V i ⊓ U j) inf_le_left (1 : Γ(X,V i)) = 1 from map_one _, one_mul]
  · intro i j k
    apply X.sheaf.eq_of_locally_eq' (fun l => (V i ⊓ V j) ⊓ U l) _
      (fun _ => homOfLE inf_le_left) (local_cover ha.1 _)
    intro l
    have hq : (V i ⊓ V j) ⊓ U l ≤ domain (s i) :=
      inf_le_left.trans (inf_le_left.trans (h i))
    apply (unit_on ha (hs i) hq l inf_le_right).mul_right_cancel
    change restrictSec inf_le_left _ * _ = restrictSec inf_le_left _ * _
    rw [res_res, res_mul, res_res, ratio, res_res, hw, mul_right_comm, hw, mul_comm, hw]
  · intro i j
    ext x
    change x ∈ X.basicOpen (w i j) ↔ x ∈ V i ⊓ domain (s j)
    by_cases hx : x ∈ V i
    · obtain ⟨l,hl⟩ := ha.1 x
      have he := congrArg X.basicOpen (hw i j l (V i ⊓ U l) inf_le_left inf_le_right)
      rw [X.basicOpen_mul, X.basicOpen_of_isUnit (unit_on ha (hs i)
        (inf_le_left.trans (h i)) l inf_le_right), res_open, res_open, domain_eq ha (hs j)] at he
      have hmm : x ∈ (V i ⊓ U l) ⊓ X.basicOpen (w i j) ⊓ (V i ⊓ U l) ↔
          x ∈ (V i ⊓ U l) ⊓ (U l ⊓ domain (s j)) := by rw [he]
      simpa only [TopologicalSpace.Opens.mem_inf, hx, hl, true_and, and_true] using hmm
    · exact iff_of_false (fun e => hx (X.basicOpen_le _ e)) (fun e => hx e.1)

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X : Scheme.{0}} {E : Type} [Field E] [Infinite E] (π : X ⟶ SSpec E)
    {I : Type} {U : I → X.Opens} {a : Transitions X U} {s t : ∀ i, Γ(X,U i)}
    {W : X.Opens} {S : Set X}

include π in
theorem nonvanishing_sum (ha : line U a) (hs : glues U a s) (ht : glues U a t)
    (hS : S.Finite) (hn : ∀ x ∈ S, x ∈ domain s ∨ x ∈ domain t)
    (h : domain s ≤ W) (h' : domain t ≤ W) :
    ∃ w : ∀ i, Γ(X,U i), glues U a w ∧ (∀ x ∈ S, x ∈ domain w) ∧ domain w ≤ W := by
  let v (c : E) (i : I) := s i + coord π (U i) c * t i
  have hv (c : E) : glues U a (v c) := by
    intro i j
    have he (i : I) (V : X.Opens) (hi : V ≤ U i) :
        restrictSec hi (v c i) = restrictSec hi (s i) + coord π V c * restrictSec hi (t i) := by
      change res hi (_ + _ * _) = _
      rw [map_add, map_mul, ← RingHom.comp_apply, coord_res]
      rfl
    rw [he, he, hs, ht, mul_add, mul_left_comm (coord π _ c)]
  let bad (x : X) := {c : E | x ∉ domain (v c)}
  have hb (x : X) (hx : x ∈ S) : (bad x).Subsingleton := by
    obtain ⟨i,hi⟩ := ha.1 x
    let f := (X.evaluation (U i) x hi).hom
    have he (c : E) (hc : c ∈ bad x) : f (s i) + f (coord π (U i) c) * f (t i) = 0 := by
      rw [← map_mul, ← map_add]
      exact (X.evaluation_eq_zero_iff_notMem_basicOpen x hi (v c i)).mpr
        fun hm => hc (mem_domain.mpr ⟨i,hm⟩)
    intro c hc d hd
    have ht' : f (t i) ≠ 0 := by
      intro hz
      have hs' : f (s i) = 0 := by simpa only [hz, mul_zero, add_zero] using he c hc
      rcases hn x hx with hh | hh
      · exact (X.evaluation_ne_zero_iff_mem_basicOpen x hi _).mpr
          (nonzero_on ha hs (mem_domain.mp hh) hi) hs'
      · exact (X.evaluation_ne_zero_iff_mem_basicOpen x hi _).mpr
          (nonzero_on ha ht (mem_domain.mp hh) hi) hz
    apply (f.comp (coord π (U i))).injective
    exact mul_right_cancel₀ ht' (add_left_cancel ((he c hc).trans (he d hd).symm))
  obtain ⟨c,hc⟩ := (hS.biUnion fun x hx => (hb x hx).finite).exists_notMem
  refine ⟨v c,hv c,fun x hx => by
    by_contra hm
    exact hc (Set.mem_biUnion hx hm),domain_le.mpr fun i x hx => ?_⟩
  have hi := X.basicOpen_le _ hx
  by_contra hn
  have he := (X.evaluation_eq_zero_iff_notMem_basicOpen x hi (s i)).mpr
    fun e => hn (domain_le.mp h i e)
  have he' := (X.evaluation_eq_zero_iff_notMem_basicOpen x hi (t i)).mpr
    fun e => hn (domain_le.mp h' i e)
  apply (X.evaluation_ne_zero_iff_mem_basicOpen x hi (v c i)).mpr hx
  simp only [v, map_add, map_mul, he, he', mul_zero, add_zero]

include π in
theorem simultaneous (ha : ample U a) (hS : S.Finite) (h : S ⊆ W) :
    ∃ (m : ℕ) (s : ∀ i, Γ(X,U i)), 0 < m ∧ glues U (fun i j => a i j ^ m) s ∧
      (∀ x ∈ S, x ∈ domain s) ∧ domain s ≤ W := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,fun _ => 0,one_pos,?_,by simp,domain_le.mpr fun i => ?_⟩
    · intro i j
      simp only [restrictSec,map_zero,mul_zero]
    · simp
  | @insert x S hx hS ih =>
    obtain ⟨m,s,hm,hs,hn,hw⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) h)
    obtain ⟨n,t,hn',ht,hh,hw'⟩ := ha.2 x W (h (Set.mem_insert _ _))
    have hp := Nat.mul_pos hm hn'
    obtain ⟨s',hs',he⟩ := multiple_power hs hp (dvd_mul_right m n)
    obtain ⟨t',ht',he'⟩ := multiple_power ht hp (dvd_mul_left n m)
    have hv (y) (hy : y ∈ insert x S) : y ∈ domain s' ∨ y ∈ domain t' := by
      rw [he,he']
      rcases hy with rfl | hy
      · exact Or.inr (mem_domain.mpr hh)
      · exact Or.inl (hn y hy)
    obtain ⟨v,hv,hh,hv'⟩ := nonvanishing_sum π (line_pow ha.1 _) hs' ht' (hS.insert x)
      hv (he.le.trans hw) (he'.le.trans (domain_le.mpr hw'))
    exact ⟨_,v,hp,hv,hh,hv'⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {T Z : Scheme.{0}} {F E : Type} [Field F] [Field E] [Algebra F E]
    {π : T ⟶ SSpec F} {π' : Z ⟶ SSpec E} {h : Z ⟶ T}
    (H : IsPullback h π' π (sp (algebraMap F E))) {I : Type}
    {U : I → Z.Opens} {a : Transitions Z U}

def Polarized (T : Scheme.{0}) : Prop :=
  ∃ (I : Type) (U : I → T.Opens) (a : Transitions T U), ample U a

variable [Infinite E] [CompactSpace T] [LocallyOfFiniteType π]

include H in
theorem neighborhood_section [IsIntegralHom h] (ha : ample U a) (x : T) :
    ∃ (V B : T.Opens) (m : ℕ) (s : ∀ i, Γ(Z,U i)), x ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen B ∧
      0 < m ∧ glues U (fun i j => a i j ^ m) s ∧ h ⁻¹ᵁ V ≤ domain s ∧ domain s ≤ h ⁻¹ᵁ B := by
  obtain ⟨y,hy,hc⟩ := isClosed_closure.exists_closed_singleton (Set.singleton_nonempty x).closure
  obtain ⟨_, ⟨B : T.Opens, hB, rfl⟩, hyB, _⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨m,s,hm,hs,hf,hb⟩ := simultaneous π' ha (closed_fiber H y hc)
    (show h ⁻¹' {y} ⊆ (h ⁻¹ᵁ B : Set Z) from fun z hz => by
      change h z ∈ B
      rwa [Set.mem_singleton_iff.mp hz])
  have ho := (h.isClosedMap _ (domain s).isOpen.isClosed_compl).isOpen_compl
  have hyo : y ∈ (h '' (domain s : Set Z)ᶜ)ᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz (hf z he)
  obtain ⟨_, ⟨V : T.Opens, hV, rfl⟩, hyV, hle⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open hyo ho
  refine ⟨V,B,m,s,(specializes_iff_mem_closure.mpr hy).mem_open V.isOpen hyV,hV,hB,hm,hs,?_,hb⟩
  intro z hz
  by_contra e
  exact hle hz ⟨z,e,rfl⟩

include H in
theorem descend_ample [IsGalois F E] [T.IsSeparated] [AlgebraicGeometry.IsReduced T]
    (hp : Polarized Z) : Polarized T := by
  classical
  obtain ⟨I,U,a,ha⟩ := hp
  have : IsIntegralHom h := integral_change H (Algebra.IsIntegral.isIntegral)
  have : Surjective h := (fieldChange H).2
  choose V B m s hx hV hB hm hs hu hb using neighborhood_section H ha
  obtain ⟨S,hS⟩ := finite_opens V (fun x => ⟨x,hx x⟩)
  let n := ∏ i : S, m i
  have hn : 0 < n := Finset.prod_pos fun j _ => hm j
  have hd (i : S) : m i ∣ n := Finset.dvd_prod_of_mem (fun j : S => m j) (Finset.mem_univ i)
  choose t ht he using fun i : S => multiple_power (hs i) hn (hd i)
  let W (i : S) := V i
  obtain ⟨u,huu,ha',hu'⟩ := ratios_exist (line_pow ha.1 n) t ht (V := fun i => h ⁻¹ᵁ W i)
    (fun i => (hu i).trans (he i).ge)
  obtain ⟨w,hw,hw',hwh⟩ := norm_descent H W (fun i => hV i) u huu ha'
  have hl : line W (ratio W w) := by
    refine ⟨hS, fun i j => ?_, ?_⟩
    · apply IsUnit.of_mul_eq_one_right (restrictSec inf_le_right (w j i))
      rw [mul_comm, ← hw' i j i, hw]
      exact map_one _
    · intro i j l D hi hj hl
      have eq := congrArg (restrictSec (le_inf hi hj)) (hw' i j l)
      simp only [ratio, res_res, res_mul] at eq ⊢
      exact eq.symm
  refine ⟨S,W,ratio W w,ample_of_sections (fun i => hV i) hl ?_⟩
  intro x
  obtain ⟨i,hi⟩ := hS x
  refine ⟨1,fun j => w j i, one_pos, ?_, mem_domain.mpr ⟨i,?_⟩, B i,hB i,domain_le.mpr ?_⟩
  · intro j k
    simpa only [pow_one] using hw' j k i
  · rw [hw,Scheme.basicOpen_one]
    exact hi
  · intro j y hy
    obtain ⟨z,rfl⟩ := h.surjective y
    have hz := hwh j i (show z ∈ h ⁻¹ᵁ T.basicOpen (w j i) from hy)
    rw [hu',he] at hz
    exact hb i hz.2

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {F : Type} [Field F] {T : Scheme.{0}} (π : T ⟶ SSpec F) {U : T.Opens}

theorem standard_cut (hU : IsAffineOpen U) (a : Sec π U)
    (hs : Algebra.IsStandardSmooth F (Localization.Away (a : Sec π U))) :
    Algebra.IsStandardSmooth F (Sec π (T.basicOpen (U := U) a)) := by
  let A := Sec π U
  let B := Sec π (T.basicOpen (U := U) a)
  let r := cut π (T.basicOpen_le (U := U) a)
  let : Algebra A B := r.toAlgebra
  have : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq (fun x => (r.commutes x).symm)
  have : IsLocalization.Away (a : A) B :=
    hU.isLocalization_of_eq_basicOpen a (homOfLE (T.basicOpen_le (U := U) a)) rfl
  exact Algebra.IsStandardSmooth.of_algEquiv
    ((IsLocalization.algEquiv (Submonoid.powers (a : A)) (Localization.Away (a : A)) B).restrictScalars F)

theorem standard_further (hU : IsAffineOpen U) (a : Sec π U)
    (h : Algebra.IsStandardSmooth F (Sec π U)) :
    Algebra.IsStandardSmooth F (Sec π (T.basicOpen (U := U) a)) := by
  apply standard_cut π hU
  have : Algebra.IsStandardSmooth (Sec π U) (Localization.Away (a : Sec π U)) :=
    Algebra.IsStandardSmooth.localization_away (a : Sec π U)
  exact Algebra.IsStandardSmooth.trans F (Sec π U) _

theorem standard_near [Smooth π] (hU : IsAffineOpen U) (x : T) (hx : x ∈ U) :
    ∃ a : Γ(T,U), x ∈ T.basicOpen (U := U) a ∧ Algebra.IsStandardSmooth F (Sec π (T.basicOpen (U := U) a)) := by
  have : Algebra.Smooth F (Sec π U) := coord_smooth π hU
  let p : Sec π U →+* T.residueField x := (T.evaluation U x hx).hom
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  obtain ⟨a,ha,h⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth F (RingHom.ker p)
  exact ⟨a,(T.evaluation_ne_zero_iff_mem_basicOpen x hx _).mp ha,standard_cut π hU a h⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.CoordCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {T : Scheme.{0}} {I : Type} [Fintype I] {V : I → T.Opens} {t : Locals V I}
    (h : CoordCover V t)

include h

omit [Fintype I] in
theorem power {n : ℕ} (hn : 0 < n) : CoordCover V (fun i j => t i j ^ n) := by
  refine ⟨h.cover,h.affine,fun i => by simp [h.diag],fun i j => ?_,?_⟩
  · rw [T.basicOpen_pow _ hn,h.basic]
  · intro i j k
    rw [res_pow,h.agree,ratio,ratio,res_pow,res_pow,mul_pow]

theorem extend [T.IsSeparated] (o : I) (b : Γ(T,V o)) :
    ∃ k : ℕ, ∀ n ≥ k, ∃ w : ∀ i, Γ(T,V i), glues V (fun i j => ratio V t i j ^ n) w ∧
      w o = b := by
  have hs : glues V (ratio V t) (fun i => t i o) := fun i j => h.agree i j o
  have ht (i) : T.basicOpen (t i o) ≤ V o := (h.basic _ _).le.trans inf_le_right
  obtain ⟨m,v,_,hv,_,he⟩ := extend_on_domain h.affine h.bundle hs (fun _ _ => 1)
    (fun i => restrictSec (ht i) b) (by
      intro i j W hi hj
      rw [res_res, res_res]
      simp [restrictSec])
  simp only [mul_one] at hv
  have hb : v o = b := by
    have hh : V o ≤ T.basicOpen (t o o) := by rw [h.diag, T.basicOpen_one]
    have e := he o (V o) hh
    rw [res_res, res_id, res_id, res_id, h.diag, one_pow, one_mul] at e
    exact e
  refine ⟨m,fun n hn => ⟨fun i => v i * t i o ^ (n-m), ?_, ?_⟩⟩
  · simpa only [← pow_add, Nat.add_sub_of_le hn] using glues_mul hv (glues_pow hs (n-m))
  · simp [hb,h.diag]

end DiminishedReduction.CoordCover
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {T : Scheme.{0}} {I : Type} {V : I → T.Opens} {t : Locals V I}

theorem adapted [CompactSpace T] {J : Type} {U : J → T.Opens} {a : Transitions T U}
    (ha : ample U a) (P : T.Opens → Prop) (hp : ∀ (x : T) (W : T.Opens), x ∈ W →
      ∃ B : T.Opens, x ∈ B ∧ B ≤ W ∧ IsAffineOpen B ∧ P B)
    (hb : ∀ {B : T.Opens}, IsAffineOpen B → P B → ∀ f : Γ(T,B), P (T.basicOpen f)) :
    ∃ (I : Type) (_ : Fintype I) (V : I → T.Opens) (t : Locals V I),
      CoordCover V t ∧ (∀ i, Nonempty (V i)) ∧ ∀ i, P (V i) := by
  choose r hr using ha.1.1
  choose B hx hB haB hpB using fun x => hp x _ (hr x)
  obtain ⟨n,I,hI,l,s,hn,hs,hle,hne,hc⟩ := ample_cover ha B (fun x => ⟨x,hx x⟩)
  let V (i : I) := domain (s i)
  have hl := line_pow ha.1 n
  obtain ⟨t,hd,ht,he⟩ := ratios_exist hl s hs (V := V) (fun _ => le_rfl)
  have hg (i : I) : IsAffineOpen (V i) ∧ P (V i) := by
    let j := r (l i)
    let f := restrictSec (hB (l i)) (s i j)
    have he : T.basicOpen f = V i := by
      unfold f
      rw [res_open, domain_eq hl (hs i), ← inf_assoc, inf_eq_left.mpr (hB (l i)),
        inf_eq_right.mpr (hle i)]
    rw [← he]
    exact ⟨(haB _).basicOpen _, hb (haB _) (hpB _) _⟩
  exact ⟨I,hI,V,t,⟨hc,fun i => (hg i).1,hd,he,ht⟩,hne,fun i => (hg i).2⟩

open MvPolynomial

theorem generated_coords [T.IsSeparated] [Fintype I] {F : Type} [Field F]
    (π : T ⟶ SSpec F) [LocallyOfFiniteType π] (H : CoordCover V t) :
    ∃ (J : Type) (_ : Fintype J) (x : Locals V J) (u : Locals V I),
      CoordCover V u ∧ Values V u x ∧
        (∀ i, Function.Surjective (aeval (systems π V x i) : MvPolynomial J F →ₐ[F] Sec π (V i))) ∧
        ∀ i j, Bnd F (systems π V x i) 1 (u i j) := by
  classical
  have hg (i : I) : ∃ (m : ℕ) (b : Fin m → Sec π (V i)),
      Function.Surjective (aeval b : MvPolynomial (Fin m) F →ₐ[F] Sec π (V i)) := by
    obtain ⟨m,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (sec_finite π (H.affine i))
    exact ⟨m,⇑f ∘ X,by rw [← aeval_unique f]; exact hf⟩
  choose m b hm using hg
  let L := Σ i, Fin (m i)
  obtain ⟨k,hk⟩ := uniform_nat fun l : L => H.extend l.1 (b l.1 l.2)
  let n := k+1
  choose w hw he using hk n (Nat.le_succ k)
  let u (i j) := t i j ^ n
  let x : Locals V (I ⊕ L) := fun i => Sum.elim (u i) (fun l => w l i)
  have hu : CoordCover V u := H.power (Nat.succ_pos _)
  refine ⟨I ⊕ L,inferInstance,x,u,hu,?_,?_,fun i j => Bnd.gen F (systems π V x i) (.inl j)⟩
  · intro i j l
    cases l with
    | inl l => exact hu.agree i j l
    | inr l =>
      have h := hw l i j
      change restrictSec inf_le_left _ = restrictSec inf_le_left (_ ^ n) * restrictSec inf_le_right _
      rwa [res_pow]
  · intro i a
    obtain ⟨f,rfl⟩ := hm i a
    let p : Fin (m i) → I ⊕ L := fun l => .inr ⟨i,l⟩
    have e : systems π V x i ∘ p = b i := funext fun l => he ⟨i,l⟩
    exact ⟨rename p f, by rw [aeval_rename,e]⟩

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X T : Scheme.{0}} {C F K : Type} [CommRing C] [Field F] [Field K]

theorem coord_zero (b : X ⟶ SSpec C) (a : C) {y : X}
    (h : a ∈ (PrimeSpectrum.asIdeal (R := C) (b y)))
    {U : X.Opens} (hy : y ∈ U) : X.evaluation U y hy (coord b U a) = 0 := by
  apply (X.evaluation_eq_zero_iff_notMem_basicOpen y hy _).mpr
  have he : X.basicOpen (coord b U a) = U ⊓ b ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
    change X.basicOpen (b.appLE ⊤ U _ ((Scheme.ΓSpecIso (CommRingCat.of C)).inv a)) = _
    erw [Scheme.basicOpen_appLE, basicOpen_eq_of_affine]
  rw [he]
  exact fun e => e.2 h

theorem at_specialization (b : X ⟶ SSpec C) (g : SSpec K ⟶ X)
    (z : PrimeSpectrum K) (y : X) (h : g z ⤳ y)
    {U : X.Opens} (hU : IsAffineOpen U) (hy : y ∈ U) {a : C}
    (ha : a ∈ (PrimeSpectrum.asIdeal (R := C) (b y))) (w : Γ(X,U))
    (e : C →+* K) (he : g ≫ b = sp e)
    (hw : ∀ d : Γ(X,U) →+* K, pointMap hU d = g → e a * d w = 1) : False := by
  have hr : Set.range g ⊆ U := by
    rintro _ ⟨v,rfl⟩
    rw [Subsingleton.elim v (show SSpec K from z)]
    exact h.mem_open U.isOpen hy
  obtain ⟨d,hd⟩ := pointMap_lift hU g hr
  let t := coord b U a * w - 1
  have hh : y ∈ X.basicOpen t := by
    apply (X.evaluation_ne_zero_iff_mem_basicOpen y hy t).mp
    unfold t
    rw [map_sub, map_mul, coord_zero b a ha hy, zero_mul, map_one]
    simp
  have hz := h.mem_open (X.basicOpen t).isOpen hh
  rw [← hd] at hz
  have hd' : d.comp (coord b U) = e := sp_inj (by rw [pointMap_coord b hU,hd,he])
  apply (mapPoint_test hU d z t).mp hz
  unfold t
  rw [map_sub, map_mul, ← RingHom.comp_apply, hd', hw d hd, map_one, sub_self]
  exact Ideal.zero_mem _

set_option maxHeartbeats 450000 in
theorem proper_span [Algebra F C] [Algebra F K] (π : T ⟶ SSpec F) [IsProper π]
    {I : Type} {V : I → T.Opens} (hv : ∀ i, IsAffineOpen (V i))
    (hc : ∀ x : T, ∃ i, x ∈ V i) (w : ∀ i, Γ(T,V i)) (s : I → C)
    (e : C →ₐ[F] K) (he : Function.Injective e) (f : SSpec K ⟶ T)
    (hf : f ≫ π = sp (algebraMap F K))
    (hw : ∀ j (g : Γ(T,V j) →+* K), pointMap (hv j) g = f → e (s j) * g (w j) = 1) :
    Ideal.span (Set.range s) = ⊤ := by
  by_contra hn
  obtain ⟨P,hP,hp⟩ := Ideal.exists_le_maximal _ hn
  let ρ : PrimeSpectrum C := ⟨P,hP.isPrime⟩
  let r := sp (algebraMap F C)
  let X := pullback π r
  let a : X ⟶ T := pullback.fst π r
  let b : X ⟶ SSpec C := pullback.snd π r
  have H : IsPullback a b π r := .of_hasPullback _ _
  have : IsAffineHom a := MorphismProperty.of_isPullback H.flip inferInstance
  have : UniversallyClosed b := MorphismProperty.of_isPullback H inferInstance
  have hfg : f ≫ π = sp e.toRingHom ≫ r := by
    unfold r
    rw [hf, ← sp_comp, show e.toRingHom.comp (algebraMap F C) = algebraMap F K from
      RingHom.ext e.commutes]
  let g : SSpec K ⟶ X := H.lift _ _ hfg
  have hga : g ≫ a = f := H.lift_fst ..
  have hgb : g ≫ b = sp e.toRingHom := H.lift_snd ..
  let z : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have hh : b (g z) ⤳ (show SSpec C from ρ) := by
    erw [← Scheme.Hom.comp_apply, hgb]
    apply (PrimeSpectrum.le_iff_specializes _ ρ).mp
    intro c h
    have hz : e c = 0 := h
    rw [(map_eq_zero_iff e he).mp hz]
    exact P.zero_mem
  obtain ⟨y,hy,hy'⟩ := (specializingMap_iff_closure_singleton_subset.mp
    b.isClosedMap.specializingMap (g z)) (specializes_iff_mem_closure.mp hh)
  obtain ⟨j,hj⟩ := hc (a y)
  have ha : s j ∈ (PrimeSpectrum.asIdeal (R := C) (b y)) := by
    rw [hy']
    exact hp (Ideal.subset_span (Set.mem_range_self _))
  apply at_specialization b g z y (specializes_iff_mem_closure.mpr hy) ((hv j).preimage a)
    hj ha (app a (V j) (a ⁻¹ᵁ V j) le_rfl (w j)) e.toRingHom hgb
  intro d hd
  exact hw j (d.comp (app a _ _ le_rfl)) (by
    rw [pointMap_app a (hv j) ((hv j).preimage a),hd,hga])

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open MvPolynomial

variable {F A K I J : Type} [Field F] [CommRing A] [Field K] [Algebra F A] [Algebra F K]
    [Fintype I]

theorem relation_of_span {x : J → A} {t : I → A} (ht : ∀ j, Bnd F x 1 (t j)) {w : A}
    (hw : Bnd F x 1 w) (r : A →ₐ[F] K) (hr : Function.Injective r)
    {y : I → K} (he : ∀ j, r (t j) = r w * y j)
    (s : I → (aeval y : MvPolynomial I F →ₐ[F] K).range)
    (hs : ∀ j, (s j).val = y j) (hu : Ideal.span (Set.range s) = ⊤) :
    ∃ (m : ℕ) (f : I → A), w ^ (m+1) = ∑ j, t j * f j ∧ ∀ j, Bnd F x m (f j) := by
  classical
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (show 1 ∈ Ideal.span (Set.range s)
    from hu.symm ▸ Submodule.mem_top)
  have he' : (∑ i, (c i).val * y i) = 1 := by
    simp_rw [← hs]
    have hh := congrArg (aeval y : MvPolynomial I F →ₐ[F] K).range.val hc
    rw [map_sum, map_one] at hh
    exact hh
  have hp (i) : ∃ p : MvPolynomial I F, aeval y p = (c i).val := (c i).property
  choose p hp using hp
  let m := Finset.univ.sup (fun i => (p i).totalDegree)
  have hb (i) : Bnd F y m (c i).val :=
    ⟨p i,hp i,Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ i)⟩
  have ht' (j : I) : ∃ a, Bnd F x 1 a ∧ r a = r w * (AlgHom.id F K) (y j) := ⟨_,ht j,he j⟩
  choose f hf he'' using fun i => Change.clear_of_linear hw ht' (hb i)
  refine ⟨m,f,hr ?_,hf⟩
  rw [map_pow, map_sum]
  calc
    _ = r w ^ (m+1) * ∑ i, (c i).val * y i := by rw [he',mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,he,he'',AlgHom.id_apply,pow_succ]
      ring

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

variable {F K : Type} [Field F] [Field K] {T : Scheme.{0}} [T.IsSeparated]
    {I J : Type} {V : I → T.Opens} {t : Locals V I} {x : Locals V J}

theorem point_values (h : CoordCover V t) (hx : Values V t x)
    (i j : I) (l : J) (r : Γ(T,V i) →+* K) (g : Γ(T,V j) →+* K)
    (hg : pointMap (h.affine j) g = pointMap (h.affine i) r) :
    r (x i l) = r (t i j) * g (x j l) := by
  have hU := (h.affine i).inf (h.affine j)
  have he : Set.range (pointMap (h.affine i) r) ⊆ V i ⊓ V j := by
    intro y hy
    refine ⟨pointMap_mem _ _ hy,pointMap_mem (h.affine j) g ?_⟩
    rwa [hg]
  obtain ⟨d,hd⟩ := pointMap_lift hU _ he
  have hr : d.comp (res (inf_le_left : V i ⊓ V j ≤ V i)) = r :=
    pointMap_inj (h.affine i) ((pointMap_res _ hU _ _).trans hd)
  have hg' : d.comp (res (inf_le_right : V i ⊓ V j ≤ V j)) = g :=
    pointMap_inj (h.affine j) ((pointMap_res _ hU _ _).trans (hd.trans hg.symm))
  rw [← hr,← hg',RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply, res_apply,
    res_apply,res_apply,hx,map_mul]
  rfl

variable [Fintype I] (π : T ⟶ SSpec F) [IsProper π]

set_option maxHeartbeats 600000 in
theorem relation_field [Algebra F K] (h : CoordCover V t) (hx : Values V t x) (i : I)
    (hl : ∀ j, Bnd F (systems π V x i) 1 (t i j))
    (r : Sec π (V i) →ₐ[F] K) (hr : Function.Injective r) (l : J) (hn : r (x i l) ≠ 0) :
    ∃ (m : ℕ) (f : I → Sec π (V i)), (systems π V x i l) ^ (m+1) =
      ∑ j, (systems π V t i j) * f j ∧ ∀ j, Bnd F (systems π V x i) m (f j) := by
  let y (j) := r (t i j) / r (x i l)
  have he (j) : r (systems π V t i j) = r (systems π V x i l) * y j :=
    (mul_div_cancel₀ _ hn).symm
  let C := (aeval y : MvPolynomial I F →ₐ[F] K).range
  let s (j : I) : C := ⟨y j, X j, aeval_X y j⟩
  refine relation_of_span (x := systems π V x i) hl (Bnd.gen F _ l) r hr he s (fun _ => rfl) ?_
  have hf : pointMap (h.affine i) r.toRingHom ≫ π = sp (algebraMap F K) := by
    erw [← pointMap_coord π (h.affine i)]
    exact congrArg sp (RingHom.ext r.commutes)
  apply proper_span π h.affine h.cover (fun j => x j l) s C.val Subtype.val_injective _ hf
  intro j g hg
  have eq := point_values h hx i j l r.toRingHom g hg
  change r (x i l) = r (t i j) * g (x j l) at eq
  change (r (t i j) / r (x i l)) * g (x j l) = 1
  rw [div_mul_eq_mul_div, ← eq, div_self hn]

theorem at_infinity [AlgebraicGeometry.IsIntegral T] (h : CoordCover V t) (hx : Values V t x)
    (i : I) (hne : Nonempty (V i))
    (hg : Function.Surjective (aeval (systems π V x i) : MvPolynomial J F →ₐ[F] Sec π (V i)))
    (hl : ∀ j, Bnd F (systems π V x i) 1 (t i j)) :
    AtInfinity F (systems π V x i) (systems π V t i) := by
  have : IsDomain (Sec π (V i)) := inferInstanceAs (IsDomain Γ(T,V i))
  let A := Sec π (V i)
  let r := IsScalarTower.toAlgHom F A (FractionRing A)
  have hr : Function.Injective r := IsFractionRing.injective A (FractionRing A)
  refine ⟨hg,hl,fun l => ?_⟩
  by_cases he : systems π V x i l = 0
  · exact ⟨0,fun _ => 0,by simp [he],fun _ => Bnd.zero _ _ _⟩
  · exact relation_field π h hx i hl r hr l ((map_ne_zero_iff r hr).mpr he)

end DiminishedReduction
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction.Family
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] {R : Type} [CommRing R]
    {M : Scheme.{0}} {p : M ⟶ SSpec R} (L : Family k p) {I : Type}
    [IsNoetherianRing R] [LocallyOfFiniteType p] [CompactSpace M]
    {U : I → M.Opens} {g : Transitions M U}

def Suitable (L : Family k p) (U : I → M.Opens) (V : L.T.Opens) : Prop :=
  ∃ (B : M.Opens) (i : I), IsAffineOpen B ∧ B ≤ U i ∧ L.Ready B V ∧
    Algebra.IsStandardSmooth (Ultra k) (L.FF V)

omit [IsNoetherianRing R] [LocallyOfFiniteType p] [CompactSpace M] in
theorem Suitable.further {L : Family k p} {V : L.T.Opens} (h : IsAffineOpen V)
    (hs : L.Suitable U V) (f : Γ(L.T,V)) : L.Suitable U (L.T.basicOpen f) := by
  obtain ⟨B,i,hB,hi,hv,ha⟩ := hs
  exact ⟨B,i,hB,hi,hv.basic f,standard_further L.π h f ha⟩

theorem suitable_near [Smooth L.π] (hg : line U g) (x : L.T) (W : L.T.Opens) (hx : x ∈ W) :
    ∃ V : L.T.Opens, x ∈ V ∧ V ≤ W ∧ IsAffineOpen V ∧ L.Suitable U V := by
  obtain ⟨i,hi⟩ := hg.1 (L.q x)
  obtain ⟨_, ⟨B : M.Opens,hB,rfl⟩, hxB, hb⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open hi (U i).isOpen
  obtain ⟨f,hf,hxf⟩ := (L.affine_q _ hB).exists_basicOpen_le ⟨x,hx⟩ hxB
  have ha := (L.affine_q _ hB).basicOpen f
  obtain ⟨a,hx',hs⟩ := standard_near L.π ha x hxf
  exact ⟨_,hx',(L.T.basicOpen_le _).trans hf,ha.basicOpen a,
    B,i,hB,hb,((L.ready_preimage hB).basic f).basic a,hs⟩

variable [M.IsSeparated] [∀ n, Finite (k n)]

set_option maxHeartbeats 600000 in
theorem exclude [Smooth L.π] [IsProper L.π] [AlgebraicGeometry.IsIntegral L.T]
    (hp : Polarized L.T) (hg : line U g) {E : Set M} (hE : IsClosed E)
    (he : ∀ n, L.f n (L.origin n) ∈ E)
    (hn : ∀ n, L.origin n ∉ diminished (L.f n) U g) :
    ∃ x : L.T, L.q x ∈ E ∧ FixedTwist L.q U g x := by
  have : CompactSpace L.T := QuasiCompact.compactSpace_of_compactSpace L.π
  have : L.T.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from L.π]
    infer_instance
  obtain ⟨J,W,a,ha⟩ := hp
  obtain ⟨I,_,V,t,H,hne,hv⟩ := adapted ha (L.Suitable U) (L.suitable_near hg)
    (fun ha hb => Suitable.further ha hb)
  choose B r hB hb hr hs using hv
  obtain ⟨τ,_,x,u,hu,hx,hg',hl⟩ := generated_coords L.π H
  have hd : ProjectiveData L.π V x u :=
    ⟨hu,hx,fun i => at_infinity L.π hu hx i (hne i) (hg' i) (hl i)⟩
  obtain ⟨z,hz⟩ := L.tracks L.origin
  exact ⟨z,hz.closed hE he,fixed_twist hg hd hne hs hB r hb hr hz hn⟩

end DiminishedReduction.Family
end
open OMA.S_mo_491134_c2

noncomputable section
namespace DiminishedReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Ultra

variable {k : ℕ → Type} [∀ n, Field (k n)] [∀ n, Finite (k n)] {R : Type} [CommRing R]
    {M Z : Scheme.{0}} {p : M ⟶ SSpec R} {I : Type} {U : I → M.Opens}
    {g : Transitions M U} {E : Set M} {q : Z ⟶ M} {π : Z ⟶ SSpec ℂ}
    [Algebra.FiniteType ℤ R] [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsIntegral Z] [Smooth π] [IsProper π]

set_option maxHeartbeats 600000 in
theorem limit_contradiction (L : Family k p) (e : Ultra k →+* ℂ)
    (he : letI := e.toAlgebra; Algebra.IsAlgebraic (Ultra k) ℂ)
    {j : R →+* ℂ} (hj : e.comp (diag L.r) = j)
    (H : IsPullback q π p (sp j)) (ha : Polarized Z)
    (hg : line U g) (hE : IsClosed E) (hsub : q ⁻¹' E ⊆ diminished q U g)
    (hz : ∀ n, L.f n (L.origin n) ∈ E)
    (hn : ∀ n, L.origin n ∉ diminished (L.f n) U g) : False := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ _
  have : CompactSpace M := QuasiCompact.compactSpace_of_compactSpace p
  have : M.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from p]
    infer_instance
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace π
  have : Z.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from π]
    infer_instance
  obtain ⟨b,hb,hq⟩ := middle L.pb H hj
  have : IsSeparated L.π := MorphismProperty.of_isPullback L.pb inferInstance
  have : LocallyOfFiniteType L.π := MorphismProperty.of_isPullback L.pb inferInstance
  obtain ⟨hi,hs,hp⟩ := descend_properties hb
  have : CompactSpace L.T := QuasiCompact.compactSpace_of_compactSpace L.π
  have : L.T.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from L.π]
    infer_instance
  let : Algebra (Ultra k) ℂ := e.toAlgebra
  have : CharZero (Ultra k) := ⟨fun m n h => by simpa using congrArg e h⟩
  have : IsAlgClosure (Ultra k) ℂ := ⟨inferInstance,he⟩
  have : IsGalois (Ultra k) ℂ := ⟨⟩
  have hd : Polarized L.T := descend_ample (π := L.π) (π' := π) (h := b) hb ha
  obtain ⟨x,hx,ht⟩ := L.exclude hd hg hE hz hn
  have : Surjective b := (fieldChange hb).2
  obtain ⟨z,rfl⟩ := b.surjective x
  have hxt := FixedTwist.baseChange hg b z ht
  rw [hq] at hxt
  apply hxt.avoids hg
  apply hsub
  change q z ∈ E
  rw [← hq]
  exact hx

end DiminishedReduction
end
open OMA.S_mo_491134_c2
open DiminishedReduction AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_491134_c2.main := by
  classical
  intro R _ _ e he M p hp ht hc I U g hg E hE
  intro b Z q π hZ hsm hpr hamp _ hsub
  let P (s : ground R) := ∃ z : p.fiber s, p.fiberι s z ∈ E ∧ z ∉ diminished (p.fiberι s) U g
  by_contra hbad
  have h : ¬∃ W : (ground R).Opens, Dense (W : Set (ground R)) ∧
      ∀ s ∈ W, IsClosed ({s} : Set (ground R)) → ¬ P s := by
    rintro ⟨W,hW,hw⟩
    refine hbad ⟨W,hW,fun s hs hs' z hz => ?_⟩
    by_contra hn
    exact hw s hs hs' ⟨z,hz,hn⟩
  obtain ⟨D⟩ := dense_failures e he P h
  let k (n : ℕ) : Type := kappa (D.s n)
  have : ∀ n, Finite (k n) := fun n => residue_finite (s := D.s n) (D.closed n)
  choose z hz hn using D.property
  let r (n : ℕ) := reduce (D.s n)
  let c := sp (Ultra.diag r)
  have hpb (n : ℕ) : IsPullback (p.fiberι (D.s n)) (p.fiberToSpecResidueField (D.s n))
      p (sp (r n)) := by
    unfold sp r
    erw [spec_reduce]
    exact .of_hasPullback _ _
  let L : Family k p :=
    { r := r
      T := pullback p c
      q := pullback.fst p c
      π := pullback.snd p c
      pb := .of_hasPullback _ _
      Y := fun n => p.fiber (D.s n)
      f := fun n => p.fiberι (D.s n)
      b := fun n => p.fiberToSpecResidueField (D.s n)
      fiber := hpb
      origin := z }
  have H : IsPullback q π p (sp e) := .of_hasPullback _ _
  exact limit_contradiction L D.embedding D.alg D.comm H hamp hg hE hsub hz hn
