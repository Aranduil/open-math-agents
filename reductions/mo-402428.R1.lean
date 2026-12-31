import OMAStatements.S_mo_402428

-- Reduction mo-402428.R1 of Betti numbers of resolutions of homeomorphic singularities
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_402428_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_402428

-- The two families of centers follow @sturdy4days, Left to Solve note
-- 2215999, extending Nick L's surface observation on MathOverflow 402428.
-- Compare Paulsen and Schreieder, arXiv:1903.05430, section 3, for the
-- blowup formula and projectivized normal subbundles. Here the matching
-- uses the difference between consecutive choices of the center.
-- The diagonal obstruction was noted by @SirMacke in note 3061563.

-- Resolution of a single variety by a projective model mapping to it.
-- A common nonempty open chart specifies the birational morphism.
def H1 : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X],
    ProjectiveOverComplex f → ¬ Smooth f →
    ∃ (Z : Scheme.{0}) (p : Z ⟶ X), IsIntegral Z ∧ ProjectiveOverComplex (p ≫ f) ∧
      Smooth (p ≫ f) ∧ ∃ (U : Scheme.{0}) (i : U ⟶ Z),
        Nonempty U ∧ IsOpenImmersion i ∧ IsOpenImmersion (i ≫ p)

-- Comparison for resolutions already given. The singular space has top
-- degree 2d. In positive dimension the penultimate rank on a resolution
-- is intrinsic to the space T (via middle intersection cohomology).
-- A route is to split off the intersection complex by the decomposition
-- theorem. The remaining summand is supported off the isomorphism locus.
-- By proper base change its degree 2d-1 contribution is a summand of
-- cohomology of the exceptional set, which has dimension at most d-1
-- over the complex numbers. See de Cataldo and Migliorini, arXiv:0712.0349.
def H2 : Prop :=
  ∀ T : TopCat.{0}, ∃ r : Cardinal.{0},
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X],
      ProjectiveOverComplex f → ¬ Smooth f → Nonempty (complexSpace f ≃ₜ T) →
      ∀ (Z : Scheme.{0}) (p : Z ⟶ X), IsIntegral Z → ProjectiveOverComplex (p ≫ f) →
        Smooth (p ≫ f) →
        (∃ (U : Scheme.{0}) (i : U ⟶ Z), Nonempty U ∧ IsOpenImmersion i ∧
          IsOpenImmersion (i ≫ p)) →
        ∃ d : ℕ, topologicalKrullDim Z = d ∧ betti (2*d) (complexSpace f) ≠ 0 ∧
          (∀ m, 2*d < m → betti m (complexSpace f) = 0) ∧
          (0 < d → betti (2*d-1) (complexSpace (p ≫ f)) = r)

-- Finiteness, connectedness, odd-degree parity and Poincare duality.
def H3 : Prop :=
  ∀ (Z : Scheme.{0}) (s : Z ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral Z],
    ProjectiveOverComplex s → Smooth s → ∀ d : ℕ, topologicalKrullDim Z = d →
    ∃ b : ℕ → ℕ, (∀ m, betti m (complexSpace s) = b m) ∧ b 0 = 1 ∧
      (∀ i, 2 ∣ b (2*i+1)) ∧ (∀ m, m ≤ 2*d → b m = b (2*d-m)) ∧
      (∀ m, 2*d < m → b m = 0)

-- A local blowup calculation on just one smooth variety. Start with a
-- point blowup. For e = 1 also blow up a smooth plane cubic E
-- in the exceptional divisor. For k > 0 blow up a linear projective
-- (k-1)-space when e = 0, or the projectivized normal bundle of E in
-- a linear (k+1)-space when e = 1. The filter counts the cohomology
-- shifts from this last center, of codimension d-k-e+1.
def H4 : Prop :=
  ∀ (Z : Scheme.{0}) (s : Z ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral Z],
    ProjectiveOverComplex s → Smooth s → ∀ d : ℕ, topologicalKrullDim Z = d →
    ∀ e k : ℕ, e ≤ 1 → 2+e ≤ d → 2*k+e ≤ d →
    ∃ (W : Scheme.{0}) (q : W ⟶ Z), IsIntegral W ∧ ProjectiveOverComplex (q ≫ s) ∧
      Smooth (q ≫ s) ∧
      (∃ (V : Scheme.{0}) (j : V ⟶ W), Nonempty V ∧ IsOpenImmersion j ∧
        IsOpenImmersion (j ≫ q)) ∧
      (e = 0 → ∀ i, 0 < i → 2*i+1 ≤ d →
        betti (2*i+1) (complexSpace (q ≫ s)) = betti (2*i+1) (complexSpace s)) ∧
      ∀ i, 0 < i → 2*i+e ≤ d →
        betti (2*i+e) (complexSpace (q ≫ s)) = betti (2*i+e) (complexSpace s) +
          (↑((e+1) * (1 + ((Finset.range k).filter
            (fun j => 1 ≤ i-j ∧ i-j ≤ d-k-e)).card)) : Cardinal.{0})

open CategoryTheory.Limits

-- For integral targets a nonempty open chart automatically has dense image.
lemma chart_dominant {Z U : Scheme.{0}} [IsIntegral Z] (i : U ⟶ Z)
    (hu : Nonempty U) (hi : IsOpenImmersion i) : IsDominant i := by
  obtain ⟨u⟩ := hu
  exact ⟨i.isOpenEmbedding.isOpen_range.dense ⟨i u, u, rfl⟩⟩

lemma over_chart {X Z U : Scheme.{0}} [IsIntegral X] [IsIntegral Z]
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (p : Z ⟶ X) (i : U ⟶ Z)
    (hu : Nonempty U) (hi : IsOpenImmersion i) (hp : IsOpenImmersion (i ≫ p)) :
    Scheme.BirationalOver f (p ≫ f) := by
  have di := chart_dominant i hu hi
  have dp := chart_dominant (i ≫ p) hu hp
  have h := (i ≫ p).birationalOver f (i ≫ p ≫ f) (Category.assoc _ _ _)
  exact h.symm.trans (i.birationalOver (p ≫ f) _ rfl)

-- Intersect the two charts on the middle model by a scheme pullback.
lemma compose_charts {X Z W U V : Scheme.{0}} [IsIntegral Z]
    (p : Z ⟶ X) (q : W ⟶ Z) (i : U ⟶ Z) (j : V ⟶ W)
    (hu : Nonempty U) (hi : IsOpenImmersion i) (hp : IsOpenImmersion (i ≫ p))
    (hv : Nonempty V) (hj : IsOpenImmersion j) (hq : IsOpenImmersion (j ≫ q)) :
    ∃ (T : Scheme.{0}) (a : T ⟶ W), Nonempty T ∧ IsOpenImmersion a ∧
      IsOpenImmersion (a ≫ q ≫ p) := by
  have di := chart_dominant i hu hi
  obtain ⟨v⟩ := hv
  obtain ⟨_, ⟨v', rfl⟩, u, he⟩ := mem_closure_iff.mp (i.denseRange ((j ≫ q) v))
    _ (j ≫ q).isOpenEmbedding.isOpen_range ⟨v, rfl⟩
  obtain ⟨z, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := j ≫ q) (g := i) v' u he.symm
  refine ⟨pullback (j ≫ q) i, pullback.fst (j ≫ q) i ≫ j, ⟨z⟩, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc j q, pullback.condition_assoc]
  infer_instance

lemma bhomeo (A B : TopCat.{0}) (e : A ≃ₜ B) (n : ℕ) :
    betti n A = betti n B := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)
  exact (F.mapIso (TopCat.isoOfHomeo e)).toLinearEquiv.rank_eq

lemma top_eq {A B : TopCat.{0}} (e : A ≃ₜ B) {d d' : ℕ}
    (ha : betti (2 * d) A ≠ 0) (ha' : ∀ i, 2 * d < i → betti i A = 0)
    (hb : betti (2 * d') B ≠ 0) (hb' : ∀ i, 2 * d' < i → betti i B = 0) :
    d = d' := by
  rcases lt_trichotomy d d' with h | h | h
  · exact (hb ((bhomeo A B e _).symm.trans (ha' _ (by omega)))).elim
  · exact h
  · exact (ha ((bhomeo A B e _).trans (hb' _ (by omega)))).elim

lemma count_terms (d e i k : ℕ) (hi : 2 * i + e ≤ d) (hk : 2 * k + e ≤ d) :
    ((Finset.range k).filter (fun j => 1 ≤ i - j ∧ i - j ≤ d - k - e)).card = min i k := by
  have h : (Finset.range k).filter (fun j => 1 ≤ i - j ∧ i - j ≤ d - k - e) =
      Finset.range (min i k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

-- Package exactly the ranks attained by smooth models mapping to X.
-- The original top degree pins down d again after every modification.
set_option maxHeartbeats 1500000 in
lemma profiles (h1 : H1) (h3 : H3) (h4 : H4)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X]
    (hf : ProjectiveOverComplex f) (hs : ¬ Smooth f) (r : Cardinal.{0})
    (inv : ∀ (Z : Scheme.{0}) (p : Z ⟶ X), IsIntegral Z → ProjectiveOverComplex (p ≫ f) →
        Smooth (p ≫ f) →
        (∃ (U : Scheme.{0}) (i : U ⟶ Z), Nonempty U ∧ IsOpenImmersion i ∧
          IsOpenImmersion (i ≫ p)) →
        ∃ d : ℕ, topologicalKrullDim Z = d ∧ betti (2*d) (complexSpace f) ≠ 0 ∧
          (∀ m, 2*d < m → betti m (complexSpace f) = 0) ∧
          (0 < d → betti (2*d-1) (complexSpace (p ≫ f)) = r)) :
    ∃ (d : ℕ) (P : (ℕ → ℕ) → Prop), betti (2*d) (complexSpace f) ≠ 0 ∧
      (∀ m, 2*d < m → betti m (complexSpace f) = 0) ∧ (∃ b, P b) ∧
      (∀ b, P b → ∃ (Z : Scheme.{0}) (s : Z ⟶ Spec (CommRingCat.of ℂ)),
        IsIntegral Z ∧ ProjectiveOverComplex s ∧ Smooth s ∧ Scheme.BirationalOver f s ∧
        ∀ m, betti m (complexSpace s) = b m) ∧
      (∀ b, P b → b 0 = 1 ∧ (0 < d → (b 1 : Cardinal.{0}) = r) ∧
        (∀ i, 2 ∣ b (2*i+1)) ∧ (∀ m, m ≤ 2*d → b m = b (2*d-m)) ∧
        (∀ m, 2*d < m → b m = 0)) ∧
      (∀ e : ℕ, e ≤ 1 → 2+e ≤ d → ∀ b, P b → ∀ k, 2*k+e ≤ d →
        ∃ a, P a ∧ (e = 0 → ∀ i, 0 < i → 2*i+1 ≤ d → a (2*i+1) = b (2*i+1)) ∧
        ∀ i, 0 < i → 2*i+e ≤ d → a (2*i+e) = b (2*i+e) + (e+1)*(1+min i k)) := by
  obtain ⟨Z₀, p₀, hz₀, hp₀, hs₀, hc₀⟩ := h1 X f hf hs
  obtain ⟨d, _, ht, hv, _⟩ := inv Z₀ p₀ hz₀ hp₀ hs₀ hc₀
  let P := fun b : ℕ → ℕ =>
    (∃ (Z : Scheme.{0}) (p : Z ⟶ X), IsIntegral Z ∧ ProjectiveOverComplex (p ≫ f) ∧
      Smooth (p ≫ f) ∧ topologicalKrullDim Z = d ∧
      (∃ (U : Scheme.{0}) (i : U ⟶ Z), Nonempty U ∧ IsOpenImmersion i ∧
        IsOpenImmersion (i ≫ p)) ∧ (∀ m, betti m (complexSpace (p ≫ f)) = b m)) ∧
    b 0 = 1 ∧ (0 < d → (b 1 : Cardinal.{0}) = r) ∧
        (∀ i, 2 ∣ b (2*i+1)) ∧ (∀ m, m ≤ 2*d → b m = b (2*d-m)) ∧
        (∀ m, 2*d < m → b m = 0)
  have collect (Z : Scheme.{0}) (p : Z ⟶ X) (hz : IsIntegral Z)
      (hp : ProjectiveOverComplex (p ≫ f)) (hsm : Smooth (p ≫ f))
      (hc : ∃ (U : Scheme.{0}) (i : U ⟶ Z), Nonempty U ∧ IsOpenImmersion i ∧
        IsOpenImmersion (i ≫ p)) :
      ∃ b, P b ∧ ∀ m, betti m (complexSpace (p ≫ f)) = b m := by
    obtain ⟨d', hd', ht', hv', hr⟩ := inv Z p hz hp hsm hc
    have he := top_eq (Homeomorph.refl (complexSpace f)) ht hv ht' hv'
    subst d'
    obtain ⟨b, hb, h0, heven, hdual, hvan⟩ := h3 Z (p ≫ f) hp hsm d hd'
    refine ⟨b, ⟨⟨Z, p, hz, hp, hsm, hd', hc, hb⟩, h0, ?_, heven, hdual, hvan⟩, hb⟩
    intro hd
    rw [hdual 1 (by omega), ← hb, hr hd]
  refine ⟨d, P, ht, hv, ?_, ?_, fun b hb => hb.2, ?_⟩
  · obtain ⟨b, hb, _⟩ := collect Z₀ p₀ hz₀ hp₀ hs₀ hc₀
    exact ⟨b, hb⟩
  · intro b hb
    obtain ⟨Z, p, hz, hp, hsm, _, ⟨U, i, hu, hi, hip⟩, he⟩ := hb.1
    exact ⟨Z, p ≫ f, hz, hp, hsm, over_chart f p i hu hi hip, he⟩
  · intro e he hed b hb k hk
    obtain ⟨Z, p, hz, hp, hsm, hd, ⟨U, i, hu, hi, hip⟩, hbet⟩ := hb.1
    obtain ⟨W, q, hw, hq, hsq, ⟨V, j, hV, hj, hjq⟩, hfix, hinc⟩ :=
      h4 Z (p ≫ f) hp hsm d hd e k he hed hk
    have hcomp := compose_charts p q i j hu hi hip hV hj hjq
    rw [← Category.assoc q p f] at hq hsq hfix hinc
    obtain ⟨a, ha, hnew⟩ := collect W (q ≫ p) hw hq hsq hcomp
    refine ⟨a, ha, ?_, ?_⟩
    · intro he0 l hl hld
      apply Nat.cast_injective (R := Cardinal.{0})
      rw [← hnew, ← hbet, hfix he0 l hl hld]
    · intro l hl hld
      apply Nat.cast_injective (R := Cardinal.{0})
      rw [Nat.cast_add, ← hnew, ← hbet, hinc l hl hld, count_terms d e l k hld hk]

-- On opposite sides take columns k and k-1. Their difference is zero
-- below k and one unit at k. Induct on the required number of units.
lemma correct_up {α : Type*} {P Q : α → Prop} {v : α → ℕ → ℕ}
    {n c : ℕ} (k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (mp : ∀ x, P x → ∀ j ≤ n, ∃ u, P u ∧
      ∀ i, 0 < i → i ≤ n → v u i = v x i + c * (1 + min i j))
    (mq : ∀ x, Q x → ∀ j ≤ n, ∃ u, Q u ∧
      ∀ i, 0 < i → i ≤ n → v u i = v x i + c * (1 + min i j))
    (r : ℕ) {x y : α} (hx : P x) (hy : Q y)
    (prev : ∀ i, 0 < i → i < k → v x i = v y i)
    (gap : v x k + c * r = v y k) :
    ∃ u w, P u ∧ Q w ∧ ∀ i, 0 < i → i ≤ k → v u i = v w i := by
  induction r generalizing x y with
  | zero =>
    refine ⟨x, y, hx, hy, fun i hi hik => ?_⟩
    rcases hik.eq_or_lt with rfl | h
    · simpa using gap
    · exact prev i hi h
  | succ r ih =>
    obtain ⟨u, hu, du⟩ := mp x hx k hkn
    obtain ⟨w, hw, dw⟩ := mq y hy (k - 1) (by omega)
    apply ih hu hw
    · intro i hi hik
      rw [du i hi (by omega), dw i hi (by omega), prev i hi hik,
        min_eq_left (by omega : i ≤ k), min_eq_left (by omega : i ≤ k - 1)]
    · rw [du k hk hkn, dw k hk hkn, min_self, min_eq_right (by omega : k - 1 ≤ k),
        show 1 + (k - 1) = k by omega, ← gap, Nat.mul_succ]
      ring

lemma align {α : Type*} {P Q : α → Prop} (v : α → ℕ → ℕ)
    (c n : ℕ) (p : ∃ x, P x) (q : ∃ y, Q y)
    (dp : ∀ x, P x → ∀ i, c ∣ v x i) (dq : ∀ y, Q y → ∀ i, c ∣ v y i)
    (mp : 0 < n → ∀ x, P x → ∀ j ≤ n, ∃ u, P u ∧
      ∀ i, 0 < i → i ≤ n → v u i = v x i + c * (1 + min i j))
    (mq : 0 < n → ∀ y, Q y → ∀ j ≤ n, ∃ w, Q w ∧
      ∀ i, 0 < i → i ≤ n → v w i = v y i + c * (1 + min i j)) :
    ∃ u w, P u ∧ Q w ∧ ∀ i, 0 < i → i ≤ n → v u i = v w i := by
  suffices aux : ∀ k ≤ n, ∃ u w, P u ∧ Q w ∧
      ∀ i, 0 < i → i ≤ k → v u i = v w i from aux n le_rfl
  intro k
  induction k with
  | zero =>
    obtain ⟨x, hx⟩ := p
    obtain ⟨y, hy⟩ := q
    exact fun _ => ⟨x, y, hx, hy, fun i hi hi0 => False.elim (by omega)⟩
  | succ k ih =>
    intro hkn
    obtain ⟨x, y, hx, hy, hp⟩ := ih (by omega)
    obtain ⟨a, ha⟩ := dp x hx (k+1)
    obtain ⟨b, hb⟩ := dq y hy (k+1)
    rcases le_total a b with h | h
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
      exact correct_up (k+1) (by omega) hkn (mp (by omega)) (mq (by omega))
        r hx hy (fun i hi hik => hp i hi (by omega)) (by rw [ha, hb, hr, Nat.mul_add])
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨w, u, hw, hu, hwu⟩ :=
        correct_up (k+1) (by omega) hkn (mq (by omega)) (mp (by omega))
          r hy hx (fun i hi hik => (hp i hi (by omega)).symm) (by rw [ha, hb, hr, Nat.mul_add])
      exact ⟨u, w, hu, hw, fun i hi hik => (hwu i hi hik).symm⟩

-- Do the odd block first. For the even block restrict both classes to
-- the common odd values, so subsequent choices cannot disturb them.
set_option maxHeartbeats 800000 in
lemma align_all {P Q : (ℕ → ℕ) → Prop} (d : ℕ) (r : Cardinal.{0})
    (p : ∃ b, P b) (q : ∃ b, Q b)
    (sp : ∀ b, P b → b 0 = 1 ∧ (0 < d → (b 1 : Cardinal.{0}) = r) ∧
        (∀ i, 2 ∣ b (2*i+1)) ∧ (∀ m, m ≤ 2*d → b m = b (2*d-m)) ∧
        (∀ m, 2*d < m → b m = 0))
    (sq : ∀ b, Q b → b 0 = 1 ∧ (0 < d → (b 1 : Cardinal.{0}) = r) ∧
        (∀ i, 2 ∣ b (2*i+1)) ∧ (∀ m, m ≤ 2*d → b m = b (2*d-m)) ∧
        (∀ m, 2*d < m → b m = 0))
    (mp : ∀ e : ℕ, e ≤ 1 → 2+e ≤ d → ∀ b, P b → ∀ k, 2*k+e ≤ d →
        ∃ a, P a ∧ (e = 0 → ∀ i, 0 < i → 2*i+1 ≤ d → a (2*i+1) = b (2*i+1)) ∧
        ∀ i, 0 < i → 2*i+e ≤ d → a (2*i+e) = b (2*i+e) + (e+1)*(1+min i k))
    (mq : ∀ e : ℕ, e ≤ 1 → 2+e ≤ d → ∀ b, Q b → ∀ k, 2*k+e ≤ d →
        ∃ a, Q a ∧ (e = 0 → ∀ i, 0 < i → 2*i+1 ≤ d → a (2*i+1) = b (2*i+1)) ∧
        ∀ i, 0 < i → 2*i+e ≤ d → a (2*i+e) = b (2*i+e) + (e+1)*(1+min i k)) :
    ∃ b, P b ∧ Q b := by
  obtain ⟨x, y, hx, hy, hodd⟩ := align (fun b i => b (2*i+1)) 2 ((d-1)/2) p q
    (fun b hb => (sp b hb).2.2.1) (fun b hb => (sq b hb).2.2.1)
    (by
      intro hn b hb k hk
      obtain ⟨a, ha, _, h⟩ := mp 1 le_rfl (by omega) b hb k (by omega)
      exact ⟨a, ha, fun i hi hid => h i hi (by omega)⟩)
    (by
      intro hn b hb k hk
      obtain ⟨a, ha, _, h⟩ := mq 1 le_rfl (by omega) b hb k (by omega)
      exact ⟨a, ha, fun i hi hid => h i hi (by omega)⟩)
  let F := fun b : ℕ → ℕ => ∀ i, 0 < i → 2*i+1 ≤ d → b (2*i+1) = x (2*i+1)
  have px : ∃ b, P b ∧ F b := ⟨x, hx, fun _ _ _ => rfl⟩
  have qy : ∃ b, Q b ∧ F b := ⟨y, hy, fun i hi hid => (hodd i hi (by omega)).symm⟩
  obtain ⟨a, b, ⟨ha, fa⟩, ⟨hb, fb⟩, heven⟩ := align (fun b i => b (2*i)) 1 (d/2) px qy
    (fun _ _ _ => one_dvd _) (fun _ _ _ => one_dvd _)
    (by
      intro hn b h k hk
      obtain ⟨a, ha, hf, hc⟩ := mp 0 (by decide) (by omega) b h.1 k (by omega)
      exact ⟨a, ⟨ha, fun i hi hd => (hf rfl i hi hd).trans (h.2 i hi hd)⟩,
        fun i hi hd => hc i hi (by omega)⟩)
    (by
      intro hn b h k hk
      obtain ⟨a, ha, hf, hc⟩ := mq 0 (by decide) (by omega) b h.1 k (by omega)
      exact ⟨a, ⟨ha, fun i hi hd => (hf rfl i hi hd).trans (h.2 i hi hd)⟩,
        fun i hi hd => hc i hi (by omega)⟩)
  obtain ⟨a0, a1, _, ad, av⟩ := sp a ha
  obtain ⟨b0, b1, _, bd, bv⟩ := sq b hb
  have low (m : ℕ) (hm : m ≤ d) : a m = b m := by
    by_cases hz : m = 0
    · rw [hz, a0, b0]
    by_cases ho : m = 1
    · rw [ho]
      exact Nat.cast_injective ((a1 (by omega)).trans (b1 (by omega)).symm)
    by_cases h : m % 2 = 0
    · have eq := heven (m/2) (by omega) (by omega)
      rwa [show 2*(m/2) = m by omega] at eq
    · have eq := (fa (m/2) (by omega) (by omega)).trans (fb (m/2) (by omega) (by omega)).symm
      rwa [show 2*(m/2)+1 = m by omega] at eq
  have hab : a = b := by
    funext m
    by_cases h : m ≤ d
    · exact low m h
    by_cases h' : m ≤ 2*d
    · rw [ad m h', bd m h']
      exact low _ (by omega)
    · rw [av m (by omega), bv m (by omega)]
  exact ⟨a, ha, hab.symm ▸ hb⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_402428.main := by
  intro h1 h2 h3 h4 X Y f g _ _ hf hg sf sg e
  obtain ⟨homeo⟩ := e
  obtain ⟨r, inv⟩ := h2 (complexSpace g)
  obtain ⟨d, P, ht, hv, p, rp, sp, mp⟩ :=
    profiles h1 h3 h4 f hf sf r (inv X f hf sf ⟨homeo⟩)
  obtain ⟨d', Q, ht', hv', q, rq, sq, mq⟩ :=
    profiles h1 h3 h4 g hg sg r (inv Y g hg sg ⟨Homeomorph.refl _⟩)
  have hd := top_eq homeo ht hv ht' hv'
  subst d'
  obtain ⟨b, hb, hb'⟩ := align_all d r p q sp sq mp mq
  obtain ⟨Z, s, hz, hs, hss, hfz, bs⟩ := rp b hb
  obtain ⟨W, t, hw, ht, hst, hgw, bt⟩ := rq b hb'
  exact ⟨Z, W, s, t, hz, hw, hs, ht, hss, hst, hfz, hgw,
    fun i => (bs i).trans (bt i).symm⟩

end OMA.R_mo_402428_R1
