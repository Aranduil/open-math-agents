import OMAStatements.S_mo_90544

/-!
We work in the reduced relative bar complex. Each hom space is processed
after all proper subintervals. In the converse a square-zero extension
records every relation missing from the proposed list.
-/

noncomputable section

open scoped TensorProduct
open OMA.S_mo_90544

namespace OMA.Bar

variable {k : Type} [Field k] {n : ℕ} {A B : Corners k n}
  {h : Sections A} {f L : Maps A B} {Z : Choices A}

lemma splitExists (A : Corners k n) : ∃ h : Sections A, Splits A h := by
  have aux (i j : Fin n) : ∃ s : A.V i j →ₗ[k] C₂ A i j,
      ∀ w, μ A i j (s (μ A i j w)) = μ A i j w := by
    let m := μ A i j
    obtain ⟨s,hs⟩ := m.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr m.surjective_rangeRestrict)
    obtain ⟨u,hu⟩ := s.exists_extend
    refine ⟨u, fun w => ?_⟩
    have e : u (m w) = s (m.rangeRestrict w) := LinearMap.congr_fun hu (m.rangeRestrict w)
    change m (u (m w)) = m w
    rw [e]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (m.rangeRestrict w))
  choose g hg using aux
  exact ⟨g,hg⟩

lemma mu_pair (i r j : Fin n) (x : A.V i r) (y : A.V r j) :
    μ A i j (pair A i r j x y) = A.m i r j x y := by
  unfold μ
  rw [LinearMap.sum_apply, Finset.sum_eq_single r]
  · simp [pair]
  · intro s _ hs
    simp [pair, Pi.single_eq_of_ne hs]
  · simp

lemma prod_pair (L : Maps A B) (i r j : Fin n) (x : A.V i r) (y : A.V r j) :
    product L i j (pair A i r j x y) = B.m i r j (L i r x) (L r j y) := by
  unfold product
  rw [LinearMap.sum_apply, Finset.sum_eq_single r]
  · simp [pair]
  · intro s _ hs
    simp [pair, Pi.single_eq_of_ne hs]
  · simp

lemma pair_ext {i j : Fin n} {D : Type} [AddCommGroup D] [Module k D]
    {u v : C₂ A i j →ₗ[k] D}
    (e : ∀ r (x : A.V i r) (y : A.V r j), u (pair A i r j x y) = v (pair A i r j x y)) :
    u = v := by
  apply LinearMap.ext
  intro w
  have step (r : Fin n) (t : A.V i r ⊗[k] A.V r j) :
      u (Pi.single r t) = v (Pi.single r t) := by
    let l := LinearMap.single k (fun s => A.V i s ⊗[k] A.V s j) r
    change u (l t) = v (l t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact e r x y
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  rw [← Finset.univ_sum_single w, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => step r (w r)

lemma prod_induct (ha : Directed A) {L' : Maps A B} {d : ℕ}
    (ih : ∀ i j : Fin n, j.val ≤ i.val + d → L i j = L' i j)
    (i j : Fin n) (hij : j.val ≤ i.val + (d+1)) : product L i j = product L' i j := by
  apply pair_ext
  intro r x y
  rw [prod_pair, prod_pair]
  by_cases hir : r ≤ i
  · simp [ha i r hir x]
  by_cases hrj : j ≤ r
  · simp [ha r j hrj y]
  rw [ih i r (by omega), ih r j (by omega)]

def Fixed (h : Sections A) (f L : Maps A B) :=
  ∀ i j x, L i j x = f i j x + product L i j (h i j x)

lemma next (d : ℕ) (i j : Fin n) (x : A.V i j) :
    expand h f (d+1) i j x = f i j x + product (expand h f d) i j (h i j x) := rfl

lemma stable (ha : Directed A) (d : ℕ) :
    ∀ i j : Fin n, j.val ≤ i.val + d → expand h f (d+1) i j = expand h f d i j := by
  induction d with
  | zero =>
    intro i j hij
    ext x
    rw [ha i j (by omega) x, map_zero, map_zero]
  | succ d ih =>
    intro i j hij
    ext x
    rw [next,next d,prod_induct ha ih i j hij]

lemma fixed (ha : Directed A) : Fixed h f (expand h f n) := by
  intro i j x
  exact (LinearMap.congr_fun (stable (h := h) (f := f) ha n i j (by omega)) x).symm

lemma fixedUnique (ha : Directed A) (hl : Fixed h f L) : L = expand h f n := by
  have goal (d : ℕ) : ∀ i j : Fin n, j.val ≤ i.val + d → L i j = expand h f d i j := by
    induction d with
    | zero =>
      intro i j hij
      ext x
      rw [ha i j (by omega) x,map_zero,map_zero]
    | succ d ih =>
      intro i j hij
      ext x
      rw [hl,next,prod_induct ha ih i j hij]
  exact funext fun i => funext fun j => goal n i j (by omega)

lemma respects (he : ExtendsArrows h f L) (i j : Fin n) :
    (L i j).comp (μ A i j) = product L i j := by
  apply pair_ext
  intro r x y
  rw [LinearMap.comp_apply, mu_pair, prod_pair, he.1]

lemma necessary (ha : Directed A) (he : ExtendsArrows h f L) :
    L = expand h f n := by
  apply fixedUnique ha
  intro i j x
  rw [← respects he, LinearMap.comp_apply, ← he.2 i j x, map_sub, sub_add_cancel]

/-- The boundary equations are forced by the already solved shorter intervals. -/
lemma boundaryStep (ha : Directed A) {d : ℕ}
    (ih : ∀ i j : Fin n, j.val ≤ i.val + d → (L i j).comp (μ A i j) = product L i j)
    (i j : Fin n) (hij : j.val ≤ i.val + (d+1)) (w : C₂ A i j)
    (hw : w ∈ boundaries A i j) : product L i j w = 0 := by
  obtain ⟨r,s,x,y,z,rfl⟩ := hw
  rw [map_sub,prod_pair,prod_pair]
  by_cases hir : r ≤ i
  · simp [ha i r hir x]
  by_cases hsj : j ≤ s
  · simp [ha s j hsj z]
  have h1 := LinearMap.congr_fun (ih i s (by omega)) (pair A i r s x y)
  have h2 := LinearMap.congr_fun (ih r j (by omega)) (pair A r s j y z)
  rw [LinearMap.comp_apply,mu_pair,prod_pair] at h1 h2
  rw [h1,h2,B.assoc,sub_self]

lemma sufficesOnCycles (ha : Directed A) (hs : Splits A h) (hz : Generates A Z)
    (hf : ∀ i j w, f i j (μ A i j w) = 0) (hl : Fixed h f L)
    (test : ∀ i j, ∀ z ∈ Z i j, product L i j z = 0) :
    ExtendsArrows h f L := by
  have ind (d : ℕ) : ∀ i j : Fin n, j.val ≤ i.val + d →
      (L i j).comp (μ A i j) = product L i j := by
    induction d with
    | zero =>
      intro i j hij
      apply pair_ext
      intro r x y
      rw [LinearMap.comp_apply,mu_pair,prod_pair]
      by_cases hir : r ≤ i
      · simp [ha i r hir x]
      · simp [ha r j (by omega) y]
    | succ d ih =>
      intro i j hij
      have le : (μ A i j).ker ≤ (product L i j).ker := by
        rw [← hz]
        apply Submodule.span_le.mpr
        intro w hw
        rcases hw with h1 | h2
        · exact test i j w h1
        · exact boundaryStep ha ih i j hij w h2
      apply LinearMap.ext
      intro w
      have hw : w - h i j (μ A i j w) ∈ (μ A i j).ker :=
        LinearMap.mem_ker.mpr (by rw [map_sub,hs,sub_self])
      have eq := LinearMap.mem_ker.mp (le hw)
      rw [map_sub,sub_eq_zero] at eq
      rw [LinearMap.comp_apply,hl,hf,zero_add,← eq]
  have all (i j : Fin n) : (L i j).comp (μ A i j) = product L i j := ind n i j (by omega)
  constructor
  · intro i r j x y
    have eq := LinearMap.congr_fun (all i j) (pair A i r j x y)
    rwa [LinearMap.comp_apply,mu_pair,prod_pair] at eq
  · intro i j x
    rw [map_sub,hl i j x,← all,LinearMap.comp_apply,add_sub_cancel_right]

lemma presents (ha : Directed A) (hs : Splits A h) (hz : Generates A Z) : Presents h Z := by
  intro T g hg
  constructor
  · intro test
    exact ⟨expand h g n,sufficesOnCycles ha hs hz hg (fixed ha) test,fun _ e => necessary ha e⟩
  · rintro ⟨R,he,_⟩ i j z hz'
    have hm : z ∈ (μ A i j).ker := by
      rw [← hz]
      exact Submodule.subset_span (Or.inl hz')
    rw [← necessary ha he, ← respects he, LinearMap.comp_apply, LinearMap.mem_ker.mp hm,
      map_zero]

def basic (h : Sections A) : Maps A A :=
  fun i j => LinearMap.id - (μ A i j).comp (h i j)

lemma basic_zero (hs : Splits A h) (i j : Fin n) (w : C₂ A i j) :
    basic h i j (μ A i j w) = 0 := by
  change μ A i j w - μ A i j (h i j (μ A i j w)) = 0
  rw [hs,sub_self]

lemma cycles (ha : Directed A) (hs : Splits A h) (hp : Presents h Z)
    (i j : Fin n) (z : C₂ A i j) (hz : z ∈ Z i j) : μ A i j z = 0 := by
  let I : Maps A A := fun _ _ => LinearMap.id
  have he : ExtendsArrows h (basic h) I :=
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  have test := (hp A (basic h) (basic_zero hs)).mpr
    ⟨I,he,fun _ e => (necessary ha e).trans (necessary ha he).symm⟩ i j z hz
  rw [← necessary ha he, ← respects he] at test
  exact test

/-!
For the other inclusion of the kernel, form a target with an extra
annihilator summand per corner. The extra coordinate of a product
is the bar tensor modulo just the specified relations and boundaries.
-/

def spanZ (Z : Choices A) (i j : Fin n) := Submodule.span k (Z i j ∪ boundaries A i j)
abbrev Q (Z : Choices A) (i j : Fin n) := C₂ A i j ⧸ spanZ Z i j
abbrev P (Z : Choices A) (i j : Fin n) := A.V i j × Q Z i j
abbrev q (Z : Choices A) (i j : Fin n) := (spanZ Z i j).mkQ

lemma q_zero (w : C₂ A i j) : q Z i j w = 0 ↔ w ∈ spanZ Z i j :=
  Submodule.Quotient.mk_eq_zero _

def op (Z : Choices A) (i r j : Fin n) : P Z i r →ₗ[k] P Z r j →ₗ[k] P Z i j :=
  TensorProduct.curry (((μ A i j).prod (q Z i j)).comp
    ((LinearMap.single k (fun s => A.V i s ⊗[k] A.V s j) r).comp
      (TensorProduct.map (LinearMap.fst k (A.V i r) (Q Z i r))
        (LinearMap.fst k (A.V r j) (Q Z r j)))))

lemma op_apply (Z : Choices A) (i r j : Fin n) (x : P Z i r) (y : P Z r j) :
    op Z i r j x y = (A.m i r j x.1 y.1,q Z i j (pair A i r j x.1 y.1)) := by
  change (μ A i j (pair A i r j x.1 y.1),q Z i j (pair A i r j x.1 y.1)) = _
  rw [mu_pair]

def extension (Z : Choices A) : Corners k n where
  V i j := ModuleCat.of k (P Z i j)
  m := op Z
  assoc := by
    intro i r s j x y z
    simp only [op_apply]
    apply Prod.ext
    · exact A.assoc i r s j x.1 y.1 z.1
    · change q Z i j _ = q Z i j _
      rw [← sub_eq_zero, ← map_sub, q_zero]
      apply Submodule.subset_span
      exact Or.inr ⟨r,s,x.1,y.1,z.1,rfl⟩

def input (h : Sections A) (Z : Choices A) : Maps A (extension Z) :=
  fun i j => (basic h i j).prod (0 : A.V i j →ₗ[k] Q Z i j)

def candidate (h : Sections A) (Z : Choices A) : Maps A (extension Z) :=
  fun i j => LinearMap.id.prod ((q Z i j).comp (h i j))

lemma recover (h : Sections A) (Z : Choices A) (i j : Fin n) :
    product (candidate h Z) i j = (μ A i j).prod (q Z i j) := by
  apply pair_ext
  intro r x y
  rw [prod_pair]
  change op Z i r j (x,_) (y,_) = (μ A i j (pair A i r j x y),q Z i j (pair A i r j x y))
  rw [op_apply, mu_pair]

lemma candidateFixed (h : Sections A) (Z : Choices A) :
    Fixed h (input h Z) (candidate h Z) := by
  intro i j x
  rw [recover]
  change (x,q Z i j (h i j x)) =
    (x - μ A i j (h i j x), (0 : Q Z i j)) + (μ A i j (h i j x), q Z i j (h i j x))
  rw [Prod.mk_add_mk,sub_add_cancel,zero_add]

lemma generates (ha : Directed A) (hs : Splits A h) (hp : Presents h Z) : Generates A Z := by
  have hc := cycles ha hs hp
  have hf (i j : Fin n) (w : C₂ A i j) : input h Z i j (μ A i j w) = 0 := by
    change (basic h i j (μ A i j w), (0 : Q Z i j)) = (0,0)
    rw [basic_zero hs]
  have test (i j : Fin n) (z : C₂ A i j) (hz : z ∈ Z i j) :
      product (expand h (input h Z) n) i j z = 0 := by
    rw [← fixedUnique ha (candidateFixed h Z), recover]
    change (μ A i j z,q Z i j z) = (0,0)
    exact Prod.ext (hc i j z hz) ((q_zero z).mpr (Submodule.subset_span (Or.inl hz)))
  obtain ⟨L,he,_⟩ := (hp _ _ hf).mp test
  have hl := (necessary ha he).trans (fixedUnique ha (candidateFixed h Z)).symm
  subst L
  intro i j
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    apply LinearMap.mem_ker.mpr
    rcases hw with hz | hb
    · exact hc i j w hz
    · obtain ⟨r,s,x,y,z,rfl⟩ := hb
      rw [map_sub,mu_pair,mu_pair,A.assoc,sub_self]
  · intro w hw
    have eq := LinearMap.congr_fun (respects he i j) w
    rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hw,map_zero,recover] at eq
    exact (q_zero w).mp (congrArg Prod.snd eq.symm)

end OMA.Bar

open OMA.Bar

theorem OMA.solution : type_of% @OMA.S_mo_90544.main := by
  intro k _ n A ha
  exact ⟨splitExists A, fun _ hs _ => ⟨generates ha hs, presents ha hs⟩⟩

end
