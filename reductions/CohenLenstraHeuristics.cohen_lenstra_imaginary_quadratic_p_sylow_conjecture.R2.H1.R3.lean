import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
import Mathlib

-- Credit: @kumagi
/-!
# From mixed torsion moments to quotient moments

We partition maps by their exact image. Inversion only uses smaller
subgroups of a fixed target, so the two systems of limits are equivalent
without exchanging an infinite sum and a limit. Duality and the structure
theorem replace the homomorphism count by a product of torsion counts.

Background: Cohen and Lenstra, Delaunay and Jouhet (torsion moments),
Wood and Sawin (surjection moments). Parent reduction by @Atlascassiel.
See https://math.univ-lyon1.fr/~jouhet/full_moments.pdf for the model.
The arithmetic assertions below concern actual fields and remain open.

H1 asks only for boundedness of marginal moments at a single modulus
at a time. H2 asks for averages of capped products. The caps are fixed
before the discriminant bound tends to infinity. We control the discarded
tail by higher marginal moments and also prove the converse.
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R3
open CohenLenstraHeuristics Filter Finset
open scoped Classical NumberField Topology

/-- Finite duality and transposition interchange source and target. -/
theorem transpose (A B : Type) [CommGroup A] [CommGroup B] [Finite A] [Finite B] :
    Nat.card (A →* B) = Nat.card (B →* A) := by
  obtain ⟨a⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ
  obtain ⟨b⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity B ℂ
  let e : (A →* B →* ℂˣ) ≃ (B →* A →* ℂˣ) :=
    ⟨MonoidHom.flip,MonoidHom.flip,fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr (b.symm.monoidHomCongrRightEquiv.trans
    (e.trans a.monoidHomCongrRightEquiv))

private theorem cyclic (m : ℕ) (A : Type) [CommGroup A] :
    Nat.card (Multiplicative (ZMod m) →* A) = Nat.card {x : A // x^m = 1} := by
  symm
  let e : A ≃ (ℤ →+ Additive A) := (Additive.ofMul : A ≃ Additive A).trans
    (zmultiplesHom (Additive A))
  have h (x : A) : x^m = 1 ↔ e x m = 0 := by
    change x^m = 1 ↔ (m:ℤ) • Additive.ofMul x = 0
    rw [natCast_zsmul]
    rfl
  exact Nat.card_congr ((e.subtypeEquiv h).trans
    ((ZMod.lift m).trans MonoidHom.toAdditiveRight.symm))

theorem hom_torsion (A B : Type) [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    {ι : Type} [Fintype ι] (m : ι → ℕ)
    (e : B ≃* ((i : ι) → Multiplicative (ZMod (m i)))) :
    Nat.card (A →* B) = ∏ i, Nat.card {x : A // x ^ m i = 1} := by
  rw [transpose]
  have f := e.monoidHomCongrLeft.trans
    (Pi.monoidHomMulEquiv (fun i => Multiplicative (ZMod (m i))) A)
  rw [Nat.card_congr f.toEquiv,Nat.card_pi]
  exact prod_congr rfl fun i _ => cyclic (m i) A

/-- Partitioning all maps by image counts actual embedded subgroups,
not just their isomorphism classes. -/
theorem images (A B : Type) [CommGroup A] [CommGroup B] [Finite A] [Finite B]
    [Fintype (Subgroup B)] :
    Nat.card (A →* B) =
      ∑ H : Subgroup B, Nat.card {f : A →* H // Function.Surjective f} := by
  let T (H : Subgroup B) := {f : A →* H // Function.Surjective f}
  let g : (Σ H, T H) → (A →* B) := fun x => x.1.subtype.comp x.2.1
  have im (H : Subgroup B) (u : T H) : (g ⟨H,u⟩).range = H := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (u.1 x).property
    · intro hy
      obtain ⟨x,h⟩ := u.2 ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val h⟩
  have inj : Function.Injective g := by
    rintro ⟨H,u⟩ ⟨K,v⟩ e
    have h := congrArg MonoidHom.range e
    rw [im,im] at h
    subst K
    have hu : u = v := by
      apply Subtype.ext
      ext x
      exact DFunLike.congr_fun e x
    rw [hu]
  have sur : Function.Surjective g := fun f =>
    ⟨⟨f.range,⟨f.rangeRestrict, f.rangeRestrict_surjective⟩⟩,rfl⟩
  have (H : Subgroup B) : Finite (T H) := by
    have : Finite (A →* H) := Finite.of_injective (fun f : A →* H => (f : A → H))
      DFunLike.coe_injective
    exact inferInstanceAs (Finite {f : A →* H // Function.Surjective f})
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩),Nat.card_sigma]

private theorem top_count (A B : Type) [CommGroup A] [CommGroup B] :
    Nat.card {f : A →* (⊤ : Subgroup B) // Function.Surjective f} =
    Nat.card {f : A →* B // Function.Surjective f} := by
  let e : (⊤ : Subgroup B) ≃* B := Subgroup.topEquiv
  refine Nat.card_congr (e.monoidHomCongrRightEquiv.subtypeEquiv ?_)
  intro f
  constructor
  · intro h
    exact e.surjective.comp h
  · intro h y
    obtain ⟨x,hx⟩ := h (e y)
    exact ⟨x,e.injective hx⟩

private theorem smaller {B : Type} [CommGroup B] [Finite B] (H : Subgroup B)
    (h : H ≠ ⊤) : Nat.card H < Nat.card B := by
  have ex : ∃ x, x ∉ H := by
    by_contra! c
    exact h (top_unique fun x _ => c x)
  obtain ⟨x,hx⟩ := ex
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p := fun x => x ∈ H) hx

/-- Triangular inversion for arbitrary finite ensembles. The normalizing
factor is the same for all targets and need not be strictly positive. -/
theorem transfer (p : ℕ) (D : ℕ → Type) [∀ X, Fintype (D X)]
    (A : ∀ X, D X → CommGrpCat.{0}) (fin : ∀ X d, Finite (A X d)) (N : ℕ → ℝ) :
    let M := fun (B : CommGrpCat.{0}) (X : ℕ) =>
      (∑ d : D X, (Nat.card (A X d →* B) : ℝ)) / N X
    let Q := fun (B : CommGrpCat.{0}) (X : ℕ) =>
      (∑ d : D X, (Nat.card {f : A X d →* B // Function.Surjective f} : ℝ)) / N X
    (∀ B : CommGrpCat.{0}, Finite B → IsPGroup p B →
      Tendsto (M B) atTop (𝓝 (Nat.card (Subgroup B) : ℝ))) ↔
    (∀ B : CommGrpCat.{0}, Finite B → IsPGroup p B →
      Tendsto (Q B) atTop (𝓝 1)) := by
  intro M Q
  let E := fun (B : CommGrpCat.{0}) X => Q B X - 1
  have decomp (B : CommGrpCat.{0}) [Finite B] [Fintype (Subgroup B)] (X : ℕ) :
      M B X - Nat.card (Subgroup B) = ∑ H : Subgroup B, E (CommGrpCat.of H) X := by
    unfold M E Q
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      Nat.card_eq_fintype_card,← sum_div,sum_comm]
    congr 2
    apply sum_congr rfl
    intro d _
    have := fin X d
    rw [images,Nat.cast_sum]

  have sum_zero (B : CommGrpCat.{0}) (S : Finset (Subgroup B))
      (e : ∀ H ∈ S, Tendsto (E (CommGrpCat.of H)) atTop (𝓝 0)) :
      Tendsto (fun X => ∑ H ∈ S, E (CommGrpCat.of H) X) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (a := fun _ => (0:ℝ)) S e
  constructor
  · intro all B hB hp
    rw [← tendsto_sub_nhds_zero_iff]
    change Tendsto (E B) atTop (𝓝 0)
    induction B using (measure (fun C : CommGrpCat.{0} => Nat.card C)).wf.induction with
    | h B ih =>
      let _ := Fintype.ofFinite (Subgroup B)
      let S := (univ : Finset (Subgroup B)).erase ⊤
      have h := all B hB hp
      rw [← tendsto_sub_nhds_zero_iff] at h
      have u := sum_zero B S (fun H hH =>
        ih (CommGrpCat.of H) (smaller H (ne_of_mem_erase hH)) inferInstance (hp.to_subgroup H))
      have ans := h.sub u
      rw [sub_zero] at ans
      apply ans.congr'
      filter_upwards with X
      simp only [decomp]
      have e := sum_erase_add univ (fun H : Subgroup B => E (CommGrpCat.of H) X)
        (mem_univ ⊤)
      rw [← e]
      unfold S
      rw [add_sub_cancel_left]
      unfold E Q
      congr 2
      apply sum_congr rfl
      intro d _
      exact congrArg (Nat.cast : ℕ → ℝ) (top_count (A X d) B)
  · intro all B hB hp
    let _ := Fintype.ofFinite (Subgroup B)
    rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [decomp]
    apply sum_zero
    intro H _
    exact tendsto_sub_nhds_zero_iff.mpr (all (CommGrpCat.of H) inferInstance (hp.to_subgroup H))

/-- Arithmetic form of the mixed-moment equivalence, with fields ordered
by exactly the fundamental discriminant cutoff in the parent. -/
theorem moment_iff : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 ↔
  (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ), (∀ i, 1 < m i) →
  IsPGroup p ((i : ι) → Multiplicative (ZMod (m i))) →
  let A (X : ℕ) (d : ↥(imagQuadRadicandsUpTo X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  Tendsto (fun X => (∑ d : ↥(imagQuadRadicandsUpTo X),
    ((∏ i, Nat.card {x : A X d // x ^ m i = 1} : ℕ) : ℝ)) /
    (imagQuadRadicandsUpTo X).card) atTop
    (𝓝 (Nat.card (Subgroup ((i : ι) → Multiplicative (ZMod (m i)))) : ℝ))) := by
  let A (X : ℕ) (d : ↥(imagQuadRadicandsUpTo X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  have fin (X : ℕ) (d : ↥(imagQuadRadicandsUpTo X)) : Finite (A X d) := by
    unfold A
    dsimp only
    infer_instance
  let D := fun X => ↥(imagQuadRadicandsUpTo X)
  let N := fun X => ((imagQuadRadicandsUpTo X).card : ℝ)
  constructor
  · intro all p hp odd ι inst m gt pg
    have nz : ∀ i, NeZero (m i) := fun i => NeZero.of_gt (gt i)
    let B := (i : ι) → Multiplicative (ZMod (m i))
    have h := (transfer p D A fin N).mpr (all p odd) (CommGrpCat.of B) inferInstance pg
    have eq (X : ℕ) (d : D X) : Nat.card (A X d →* B) =
        ∏ i, Nat.card {x : A X d // x ^ m i = 1} := by
      have := fin X d
      exact hom_torsion (A X d) B m (MulEquiv.refl B)
    exact h.congr' (by
      filter_upwards with X
      congr 1
      exact sum_congr rfl fun d _ => congrArg (Nat.cast : ℕ → ℝ) (eq X d))
  · intro all p hp odd
    apply (transfer p D A fin N).mp
    intro B fb pb
    obtain ⟨ι,inst,m,gt,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
    have h := all p odd ι m gt (pb.of_equiv e)
    have c : Nat.card (Subgroup B) =
        Nat.card (Subgroup ((i : ι) → Multiplicative (ZMod (m i)))) :=
      Nat.card_congr e.mapSubgroup.toEquiv
    rw [c]
    exact h.congr' (by
      filter_upwards with X
      congr 1
      apply sum_congr rfl
      intro d _
      have := fin X d
      exact congrArg (Nat.cast : ℕ → ℝ) (hom_torsion (A X d) B m e).symm)

/-- A bounded second moment lets us test the mean with bounded functions.
The cap may depend on the tolerance but must be fixed before X varies. -/
theorem cap_iff (D : ℕ → Type) [∀ X, Fintype (D X)] (N : ℕ → ℝ)
    (pos : ∀ X, 0 ≤ N X) (T : ∀ X, D X → ℝ) (c : ℝ)
    (bd : ∃ C : ℝ, ∀ᶠ X in atTop, (∑ d : D X, T X d ^ 2) / N X ≤ C) :
    Tendsto (fun X => (∑ d : D X, T X d) / N X) atTop (𝓝 c) ↔
    ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ L : ℝ, R ≤ L ∧
      ∀ᶠ X in atTop, |(∑ d : D X, min (T X d) L) / N X - c| < ε := by
  obtain ⟨C,hC⟩ := bd
  let f := fun X => (∑ d : D X, T X d) / N X
  let g := fun (L : ℝ) X => (∑ d : D X, min (T X d) L) / N X
  have tail (ε : ℝ) (hp : 0 < ε) (L : ℝ) (hL : max 1 ((C+1)/ε) ≤ L) :
      ∀ᶠ X in atTop, |f X - g L X| < ε := by
    have lp : 0 < L := lt_of_lt_of_le zero_lt_one (le_of_max_le_left hL)
    have cl := (div_le_iff₀ hp).mp (le_of_max_le_right hL)
    filter_upwards [hC] with X h
    have le : g L X ≤ f X :=
      div_le_div_of_nonneg_right (sum_le_sum (fun d _ => min_le_left _ _)) (pos X)
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    apply lt_of_mul_lt_mul_left _ lp.le
    calc
      L * (f X - g L X) ≤ (∑ d : D X, T X d ^ 2) / N X := by
        unfold f g
        rw [← sub_div,← mul_div_assoc,← sum_sub_distrib,mul_sum]
        apply div_le_div_of_nonneg_right _ (pos X)
        apply sum_le_sum
        intro d _
        rcases le_total (T X d) L with e|e
        · rw [min_eq_left e]; nlinarith [sq_nonneg (T X d)]
        · rw [min_eq_right e]; nlinarith [sq_nonneg (T X d - L)]
      _ ≤ C := h
      _ < L * ε := by linarith
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hp R
    let L := max R (max 1 ((C+1)/(ε/2)))
    refine ⟨L,le_max_left _ _,?_⟩
    filter_upwards [tail (ε/2) (by linarith) L (le_max_right _ _),
      h (ε/2) (by linarith)] with X e b
    change dist (f X) c < ε/2 at b
    rw [Real.dist_eq] at b
    change |g L X - c| < ε
    rw [abs_lt] at e b ⊢
    constructor <;> linarith
  · intro h ε hp
    obtain ⟨L,hl,hg⟩ := h (ε/2) (by linarith) (max 1 ((C+1)/(ε/2)))
    filter_upwards [tail (ε/2) (by linarith) L hl,hg] with X e b
    change |g L X - c| < ε/2 at b
    change dist (f X) c < ε
    rw [Real.dist_eq]
    rw [abs_lt] at e b ⊢
    constructor <;> linarith

private theorem joint_bound {ι : Type} [Fintype ι]
    (D : ℕ → Type) [∀ X, Fintype (D X)] (T : ∀ X, D X → ι → ℕ)
    (bd : ∀ i : ι, ∃ C : ℝ, ∀ᶠ X in atTop,
      (∑ d : D X, (T X d i : ℝ)^(2*Fintype.card ι)) / (Fintype.card (D X) : ℝ) ≤ C) :
    ∃ C : ℝ, ∀ᶠ X in atTop,
      (∑ d : D X, ((∏ i, T X d i : ℕ) : ℝ)^2) / (Fintype.card (D X) : ℝ) ≤ C := by
  choose C hC using bd
  refine ⟨1 + ∑ i, C i,?_⟩
  filter_upwards [eventually_all.mpr hC] with X h
  let N := (Fintype.card (D X) : ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  have one : N/N ≤ 1 := div_self_le_one N
  have point (d : D X) : ((∏ i, T X d i : ℕ) : ℝ)^2 ≤
      1 + ∑ i, (T X d i : ℝ)^(2*Fintype.card ι) := by
    cases isEmpty_or_nonempty ι with
    | inl e => simp
    | inr e =>
      obtain ⟨j,_,hj⟩ := exists_max_image univ (T X d) univ_nonempty
      have m : (∏ i, T X d i) ≤ ∏ _ : ι, T X d j :=
        prod_le_prod' (fun i hi => hj i hi)
      rw [prod_const,card_univ] at m
      have r : ((∏ i, T X d i : ℕ) : ℝ) ≤ (T X d j : ℝ)^Fintype.card ι := by exact_mod_cast m
      have z := pow_le_pow_left₀ (by positivity) r 2
      rw [← pow_mul,mul_comm (Fintype.card ι)] at z
      exact z.trans (le_trans (single_le_sum
        (f := fun i => (T X d i : ℝ)^(2*Fintype.card ι))
        (fun i _ => by positivity) (mem_univ j)) (le_add_of_nonneg_left zero_le_one))
  apply (div_le_div_of_nonneg_right (sum_le_sum fun d _ => point d) hN).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm,add_div,sum_div]
  exact add_le_add one (sum_le_sum fun i _ => h i)

private theorem powers {p m : ℕ} [Fact p.Prime] (gt : 1 < m)
    (g : IsPGroup p (Multiplicative (ZMod m))) (k : ℕ) :
    IsPGroup p (Fin k → Multiplicative (ZMod m)) := by
  have nz : NeZero m := NeZero.of_gt gt
  obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp g
  apply IsPGroup.iff_card.mpr
  refine ⟨j*k,?_⟩
  rw [Nat.card_fun,hj,pow_mul,Nat.card_fin]

private theorem coordinate {p : ℕ} {ι : Type} (m : ι → ℕ)
    (pg : IsPGroup p ((i : ι) → Multiplicative (ZMod (m i)))) (i : ι) :
    IsPGroup p (Multiplicative (ZMod (m i))) := by
  apply pg.of_surjective (Pi.evalMonoidHom _ i)
  intro y
  exact ⟨Function.update 1 i y,by simp⟩

/-- Marginal bounds only. For one modulus at a time, each fixed power
has bounded mean. No value for a limiting constant is required. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ m : ℕ, 1 < m → IsPGroup p (Multiplicative (ZMod m)) → ∀ k : ℕ,
  let A (X : ℕ) (d : ↥(imagQuadRadicandsUpTo X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  ∃ C : ℝ, ∀ᶠ X in atTop, (∑ d : ↥(imagQuadRadicandsUpTo X),
    (Nat.card {x : A X d // x ^ m = 1} : ℝ)^k) /
    (imagQuadRadicandsUpTo X).card ≤ C

/-- Bounded observations only. For every tolerance there are arbitrarily
large fixed caps whose average is eventually within that tolerance. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ), (∀ i, 1 < m i) →
  IsPGroup p ((i : ι) → Multiplicative (ZMod (m i))) →
  let A (X : ℕ) (d : ↥(imagQuadRadicandsUpTo X)) : CommGrpCat.{0} := by
    letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
    letI : Fact ((d : ℤ) ≠ 1) := ⟨by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
      omega⟩
    exact CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ L : ℝ, R ≤ L ∧
    ∀ᶠ X in atTop, |(∑ d : ↥(imagQuadRadicandsUpTo X),
      min ((∏ i, Nat.card {x : A X d // x ^ m i = 1} : ℕ) : ℝ) L) /
      (imagQuadRadicandsUpTo X).card -
      (Nat.card (Subgroup ((i : ι) → Multiplicative (ZMod (m i)))) : ℝ)| < ε

theorem marginal (h : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1) : H1 := by
  intro p hp odd m gt pg k A
  have z := moment_iff.mp h p odd (Fin k) (fun _ => m) (fun _ => gt) (powers gt pg k)
  let C := (Nat.card (Subgroup (Fin k → Multiplicative (ZMod m))) : ℝ)
  have u : ∀ᶠ X in atTop, (∑ d : ↥(imagQuadRadicandsUpTo X),
      ((∏ _ : Fin k, Nat.card {x : A X d // x ^ m = 1} : ℕ) : ℝ)) /
      (imagQuadRadicandsUpTo X).card < C+1 :=
    z.eventually (gt_mem_nhds (lt_add_one C))
  refine ⟨C+1,?_⟩
  simp only [prod_const,card_univ,Fintype.card_fin,Nat.cast_pow] at u
  filter_upwards [u] with X e
  exact e.le

private theorem remove_cap (h : H1) : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 ↔ H2 := by
  rw [moment_iff]
  have step (p : ℕ) [Fact p.Prime] (odd : p ≠ 2)
      (ι : Type) [Fintype ι] (m : ι → ℕ) (gt : ∀ i, 1 < m i)
      (pg : IsPGroup p ((i : ι) → Multiplicative (ZMod (m i)))) :=
    let A0 := fun X (d : ↥(imagQuadRadicandsUpTo X)) =>
      letI : Fact (Squarefree (d : ℤ)) := ⟨(Finset.mem_filter.mp d.property).2.1⟩
      letI : Fact ((d : ℤ) ≠ 1) := ⟨by
        have hv := (Finset.mem_Icc.mp (Finset.mem_filter.mp d.property).1).2
        omega⟩
      CommGrpCat.of (ClassGroup (𝓞 (QuadraticAlgebra ℚ (d : ℤ) 0)))
    let D := fun X => ↥(imagQuadRadicandsUpTo X)
    let T := fun X (d : D X) (i : ι) => Nat.card {x : A0 X d // x ^ m i = 1}
    let N := fun X => ((imagQuadRadicandsUpTo X).card : ℝ)
    have bd : ∃ C : ℝ, ∀ᶠ X in atTop,
        (∑ d : D X, ((∏ i, T X d i : ℕ) : ℝ)^2) / N X ≤ C := by
      have aux := joint_bound D T
      simp only [D,Fintype.card_coe] at aux
      exact aux (fun i => h p odd (m i) (gt i) (coordinate m pg i) _)
    cap_iff D N (fun _ => by unfold N; positivity)
      (fun X d => ((∏ i, T X d i : ℕ) : ℝ))
      (Nat.card (Subgroup ((i : ι) → Multiplicative (ZMod (m i))))) bd
  constructor
  · intro moments p hp odd ι inst m gt pg
    exact (step p odd ι m gt pg).mp (moments p odd ι m gt pg)
  · intro capped p hp odd ι inst m gt pg
    exact (step p odd ι m gt pg).mpr (capped p odd ι m gt pg)

theorem necessary (h : OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1) : H1 ∧ H2 :=
  ⟨marginal h,(remove_cap (marginal h)).mp h⟩

theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H1 :=
  fun h => (remove_cap h).mpr

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2_H1_R3
