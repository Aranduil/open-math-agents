import OMAStatements.S_mo_323537
import Mathlib

namespace SmallMoves

open Set Filter Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Answer (X : Type) [MetricSpace X] : Prop :=
  ∃ (n : ℕ) (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
    Nonempty (X ≃ᵤ E n × K)

def Hyp (X : Type) [MetricSpace X] : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
    ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ

def Generates {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Prop :=
  IsCompact S ∧ (∀ s ∈ S, ∀ g : G, g * s * g⁻¹ ∈ S) ∧
    Dense (Subgroup.closure S : Set G)

def CharacterPrinciple : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G],
    ∀ S : Set G, Generates S → ¬ CompactSpace G →
      ∃ f : G → ℝ, Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧ ∃ x, f x ≠ 0

abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin n)

def Separates : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K], ∀ x : K, x ≠ 1 →
    ∃ (n : ℕ) (ρ : K →* (V n ≃ₗᵢ[ℂ] V n)), ρ x ≠ 1 ∧
      (∀ v, Continuous fun k => ρ k v) ∧
      ∀ T : V n →ₗ[ℂ] V n, (∀ k v, T (ρ k v) = ρ k (T v)) → ∃ z : ℂ, ∀ v, T v = z • v

def LinePrinciple : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G], ∀ p : G → ℝ, IsProperMap p → Function.Surjective p →
    (∀ x y, p (x * y) = p x + p y) →
    ∃ s : ℝ → G, Continuous s ∧ (∀ u v, s (u + v) = s u * s v) ∧ ∀ u, p (s u) = u

variable {X : Type} [MetricSpace X]
variable {G : Type} [Group G] [TopologicalSpace G] [hg : IsTopologicalGroup G]

def coreGroup (S : ℕ → Set G) : Subgroup G :=
  ⨅ j, (Subgroup.closure (S j)).topologicalClosure

structure ActionData (o : X) (a : G →* (X ≃ᵢ X)) (S : ℕ → Set G) : Prop where
  proper : IsProperMap fun g => a g o
  generators : Generates (S 0)
  symmetric : ∀ j, ∀ s ∈ S j, s⁻¹ ∈ S j
  invariant : ∀ j, ∀ s ∈ S j, ∀ g : G, g * s * g⁻¹ ∈ S j
  small : ∀ U ∈ 𝓝 (1 : G), ∃ j, S j ⊆ U
  transitive : ∀ x : X, ∃ g ∈ coreGroup S, a g o = x

section

structure PositiveFamily (S : Set G) (Q : Set (G → ℝ)) : Prop where
  compact : IsCompact Q
  exists_mem : Q.Nonempty
  pos : ∀ f ∈ Q, ∀ x, 0 < f x
  normalized : ∀ f ∈ Q, f 1 = 1
  cont : ∀ f ∈ Q, Continuous f
  varies : ∀ f ∈ Q, ∃ x, f x ≠ 1
  bounded : ∃ M : ℝ, ∀ f ∈ Q, ∀ s ∈ S, f s < M
  shift : ∀ f ∈ Q, ∀ x, (fun y => f (x * y) / f x) ∈ Q
  difference : ∀ f ∈ Q, ∀ x, ∀ M : ℝ, f x < M →
    (∀ y, f (x * y) < M * f y) →
    (fun y => (M * f y - f (x * y)) / (M - f x)) ∈ Q

theorem extremeShift {S : Set G} {Q : Set (G → ℝ)} (hs : Generates S)
    (hq : PositiveFamily S Q) {f : G → ℝ} (hf : f ∈ Q.extremePoints ℝ)
    (s : G) (hs' : s ∈ S) (x : G) : f (s * x) = f s * f x := by
  have hmem := hf.1
  obtain ⟨M, hM⟩ := hq.bounded
  have hsm := hM f hmem s hs'
  have hfs := hq.pos f hmem s
  have hm := hfs.trans hsm
  have hbound : ∀ y, f (s * y) < M * f y := by
    intro y
    have h := hM _ (hq.shift f hmem y) _ (hs.2.1 s hs' y⁻¹)
    change f (y * (y⁻¹ * s * y⁻¹⁻¹)) / f y < M at h
    rw [inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
    exact (div_lt_iff₀ (hq.pos f hmem y)).mp h
  have hp := sub_pos.mpr hsm
  have he : (fun y => f (s * y) / f s) = f := by
    refine hf.2 (hq.shift f hmem s) (hq.difference f hmem s M hsm hbound)
      ⟨f s / M, (M - f s) / M, div_pos hfs hm, div_pos hp hm, ?_, ?_⟩
    · field_simp
      ring
    · funext y
      change f s / M * (f (s * y) / f s) +
        (M - f s) / M * ((M * f y - f (s * y)) / (M - f s)) = f y
      field_simp
      ring
  exact (div_eq_iff hfs.ne').mp (congrFun he x) |>.trans (mul_comm _ _)

theorem positiveFamilyCharacter {S : Set G} {Q : Set (G → ℝ)}
    (hs : Generates S) (hq : PositiveFamily S Q) :
    ∃ f : G → ℝ, Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧ ∃ x, f x ≠ 0 := by
  obtain ⟨f, hf⟩ := hq.compact.extremePoints_nonempty hq.exists_mem
  have hpos := hq.pos f hf.1
  have hc := hq.cont f hf.1
  have h1 := hq.normalized f hf.1
  have hm : ∀ x ∈ Subgroup.closure S, ∀ y, f (x * y) = f x * f y := by
    intro x hx
    refine Subgroup.closure_induction (p := fun u _ => ∀ y, f (u * y) = f u * f y)
      (extremeShift hs hq hf) ?_ ?_ ?_ hx
    · intro y
      rw [one_mul, h1, one_mul]
    · intro u v _ _ hu hv y
      rw [mul_assoc, hu, hv, hu, mul_assoc]
    · intro u _ hu y
      apply mul_left_cancel₀ (hpos u).ne'
      rw [← hu, ← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, ← hu, mul_inv_cancel, h1,
        one_mul]
  refine ⟨fun x => Real.log (f x), hc.log (fun x => (hpos x).ne'), ?_, ?_⟩
  · intro x y
    have he : f (x * y) = f x * f y :=
      hs.2.2.induction (P := fun z => f (z * y) = f z * f y)
        (fun z hz => hm z hz y) (isClosed_eq (by fun_prop) (by fun_prop)) x
    change Real.log (f (x * y)) = Real.log (f x) + Real.log (f y)
    rw [he, Real.log_mul (hpos x).ne' (hpos y).ne']
  · obtain ⟨x, hx⟩ := hq.varies f hf.1
    exact ⟨x, fun h => hx (Real.eq_one_of_pos_of_log_eq_zero (hpos x) h)⟩

end

section

open scoped commutatorElement

abbrev Derived (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] :=
  (commutator L).topologicalClosure

def bracket (x y : G) : Derived G :=
  ⟨⁅x, y⁆, (commutator G).le_topologicalClosure
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩

def pairs (S : Set G) : Set (Derived G) :=
  (fun z : G × G => bracket z.1 z.2) '' (S ×ˢ S)

theorem closedComms (S : Set G) (hs : Generates S) (P : Set G)
    (hP : ∀ x ∈ P, ∀ g : G, g * x * g⁻¹ ∈ P)
    (hmem : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ P) :
    Derived G ≤ (Subgroup.closure P).topologicalClosure := by
  let N := Subgroup.closure P
  have hn : N.Normal := by
    constructor
    intro x hx g
    refine Subgroup.closure_induction (p := fun v _ => g * v * g⁻¹ ∈ N)
      (fun v hv => Subgroup.subset_closure (hP v hv g)) ?_ ?_ ?_ hx
    · simp
    · intro u v _ _ hu hv
      rw [← conj_mul]
      exact N.mul_mem hu hv
    · intro u _ hu
      rw [← conj_inv]
      exact N.inv_mem hu
  refine (commutator G).topologicalClosure_minimal ?_ N.isClosed_topologicalClosure
  rw [commutator_eq_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, y, rfl⟩
  refine map_mem_closure₂ (f := fun a b : G => ⁅a, b⁆) (u := (N : Set G))
    ?_ (hs.2.2 x) (hs.2.2 y) ?_
  · change Continuous fun z : G × G => z.1 * z.2 * z.1⁻¹ * z.2⁻¹
    fun_prop
  intro u hu v hv
  refine Subgroup.closure_induction₂ (p := fun a b _ _ => ⁅a, b⁆ ∈ N)
    (fun a b ha hb => Subgroup.subset_closure (hmem a ha b hb))
    (by simp) (by simp) ?_ ?_ ?_ ?_ hu hv
  · intro a b c _ _ _ hac hbc
    rw [commutatorElement_mul_left_eq_conj_mul]
    exact N.mul_mem (hn.conj_mem _ hbc a) hac
  · intro b c a _ _ _ hab hac
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc]
    exact N.mul_mem hab (by rw [← mul_assoc]; exact hn.conj_mem _ hac b)
  · intro a b _ _ hab
    rw [commutatorElement_inv_left, ← commutatorElement_inv]
    exact hn.conj_mem' _ (N.inv_mem hab) a
  · intro a b _ _ hab
    rw [commutatorElement_inv_right, ← commutatorElement_inv]
    exact hn.conj_mem' _ (N.inv_mem hab) b

theorem generatesPairs (S : Set G) (hs : Generates S) : Generates (pairs S) := by
  have hc : ∀ x ∈ pairs S, ∀ g : G, ∃ y ∈ pairs S, (y : G) = g * (x : G) * g⁻¹ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ g
    refine ⟨_, ⟨(g * u * g⁻¹, g * v * g⁻¹), ⟨hs.2.1 u hu g, hs.2.1 v hv g⟩, rfl⟩, ?_⟩
    exact (conjugate_commutatorElement u v g).symm
  refine ⟨(hs.1.prod hs.1).image ?_, ?_, ?_⟩
  · unfold bracket
    apply Continuous.subtype_mk
    simp only [commutatorElement_def]
    fun_prop
  · intro x hx g
    obtain ⟨y, hy, he⟩ := hc x hx g
    rwa [← (Subtype.ext he : y = g * x * g⁻¹)]
  · intro x
    rw [closure_subtype]
    change (x : G) ∈ (((Subgroup.closure (pairs S)).map (Derived G).subtype).topologicalClosure)
    rw [MonoidHom.map_closure]
    refine closedComms S hs _ ?_ ?_ x.property
    · rintro _ ⟨y, hy, rfl⟩ g
      exact hc y hy g
    · intro u hu v hv
      exact ⟨bracket u v, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩

theorem zeroByBound {r M : ℝ} (h : ∀ j : ℕ, |(j : ℝ) * r| ≤ M) : r = 0 := by
  by_contra hn
  obtain ⟨j, hj⟩ := exists_nat_gt (M / |r|)
  have h' := h j
  rw [abs_mul, Nat.abs_cast] at h'
  exact (not_lt_of_ge h') ((div_lt_iff₀ (abs_pos.mpr hn)).mp hj)

theorem addOne {L : Type} [Group L] {f : L → ℝ}
    (hf : ∀ x y, f (x * y) = f x + f y) : f 1 = 0 := by
  have h := hf 1 1
  rw [one_mul] at h
  linarith

theorem addInv {L : Type} [Group L] {f : L → ℝ}
    (hf : ∀ x y, f (x * y) = f x + f y) (x : L) : f x⁻¹ = - f x := by
  have h := hf x x⁻¹
  rw [mul_inv_cancel, addOne hf] at h
  linarith

theorem addPow {L : Type} [Group L] {f : L → ℝ}
    (hf : ∀ x y, f (x * y) = f x + f y) (x : L) (j : ℕ) :
    f (x ^ j) = (j : ℝ) * f x := by
  induction j with
  | zero => simp [addOne hf]
  | succ j ih => rw [pow_succ, hf, ih, Nat.cast_succ]; ring

theorem boundBracket (S : Set G) (hs : Generates S) (f : Derived G → ℝ)
    (hf : Continuous f) (s : G) (hs' : s ∈ S) :
    ∃ M : ℝ, ∀ y : G, |f (bracket s y)| ≤ M := by
  let B := (fun x : G => s * x⁻¹) '' S
  have hB : IsCompact B := hs.1.image (by fun_prop)
  have hC : IsClosed (Derived G : Set G) := isClosed_closure
  have hk := hC.isClosedEmbedding_subtypeVal.isCompact_preimage hB
  obtain ⟨M, hM⟩ := hk.bddAbove_image hf.abs.continuousOn
  refine ⟨M, fun y => hM ⟨bracket s y, ?_, rfl⟩⟩
  refine ⟨y * s * y⁻¹, hs.2.1 s hs' y, ?_⟩
  change s * (y * s * y⁻¹)⁻¹ = ⁅s, y⁆
  simp [commutatorElement_def, mul_assoc]

theorem killsInner (S : Set G) (hs : Generates S) (f : Derived G → ℝ)
    (hf : Continuous f) (hm : ∀ x y, f (x * y) = f x + f y)
    (s : G) (hs' : s ∈ S) (c : Derived G) : f (bracket s c) = 0 := by
  obtain ⟨M, hM⟩ := boundBracket S hs f hf s hs'
  apply zeroByBound (M := M)
  intro j
  have he : bracket s ((c : G) ^ j) = (bracket s c * c) ^ j * (c ^ j)⁻¹ := by
    apply Subtype.ext
    change ⁅s, (c : G) ^ j⁆ = (⁅s, (c : G)⁆ * (c : G)) ^ j * ((c : G) ^ j)⁻¹
    rw [commutatorElement_def, commutatorElement_def, inv_mul_cancel_right, conj_pow]
  have hh := hM ((c : G) ^ j)
  rw [he, hm, addInv hm, addPow hm, addPow hm, hm] at hh
  ring_nf at hh ⊢
  exact hh

theorem killsPair (S : Set G) (hs : Generates S) (f : Derived G → ℝ)
    (hf : Continuous f) (hm : ∀ x y, f (x * y) = f x + f y)
    (s t : G) (hs' : s ∈ S) (ht' : t ∈ S) : f (bracket s t) = 0 := by
  obtain ⟨M, hM⟩ := boundBracket S hs f hf s hs'
  apply zeroByBound (M := M)
  intro j
  suffices he : f (bracket s (t ^ j)) = (j : ℝ) * f (bracket s t) by
    rw [← he]
    exact hM _
  induction j with
  | zero =>
    have he : bracket s (t ^ 0) = 1 := Subtype.ext (by change ⁅s, t ^ 0⁆ = 1; simp)
    rw [he, addOne hm, Nat.cast_zero, zero_mul]
  | succ j ih =>
    have he : bracket s (t ^ (j + 1)) =
        bracket s t * (bracket t (bracket s (t ^ j)) * bracket s (t ^ j)) := by
      apply Subtype.ext
      change ⁅s, t ^ (j + 1)⁆ = ⁅s,t⁆ * (⁅t, ⁅s,t ^ j⁆⁆ * ⁅s,t ^ j⁆)
      rw [pow_succ', commutatorElement_mul_right_eq_mul_conj]
      rw [commutatorElement_def t ⁅s, t ^ j⁆, inv_mul_cancel_right]
      simp only [mul_assoc]
    rw [he, hm, hm, killsInner S hs f hf hm t ht', ih, Nat.cast_succ]
    ring

theorem zeroOnGenerated {L : Type} [Group L] [TopologicalSpace L]
    (P : Set L) (hd : Dense (Subgroup.closure P : Set L))
    (f : L → ℝ) (hf : Continuous f) (hm : ∀ x y, f (x * y) = f x + f y)
    (hz : ∀ x ∈ P, f x = 0) (x : L) : f x = 0 := by
  refine hd.induction (P := fun y => f y = 0) ?_ (isClosed_eq hf continuous_const) x
  intro y hy
  refine Subgroup.closure_induction (p := fun z _ => f z = 0) hz (addOne hm) ?_ ?_ hy
  · intro u v _ _ hu hv
    rw [hm, hu, hv, zero_add]
  · intro u _ hu
    rw [addInv hm, hu, neg_zero]

variable [ht : T2Space G] [hl : LocallyCompactSpace G] [hbasis : SecondCountableTopology G]
include hg ht hl hbasis

theorem compactDerived (pr : CharacterPrinciple) (S : Set G) (hs : Generates S) :
    IsCompact (closure (commutator G : Set G)) := by
  change IsCompact (Derived G : Set G)
  rw [isCompact_iff_compactSpace]
  letI : LocallyCompactSpace (Derived G) :=
    (show IsClosed (Derived G : Set G) from isClosed_closure).locallyCompactSpace
  letI : SecondCountableTopology (Derived G) :=
    (show IsClosed (Derived G : Set G) from isClosed_closure).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  by_contra hnc
  have hgen := generatesPairs S hs
  obtain ⟨f, hf, hm, x, hx⟩ := pr (Derived G) (pairs S) hgen hnc
  apply hx
  refine zeroOnGenerated (pairs S) hgen.2.2 f hf hm ?_ x
  rintro _ ⟨⟨s,t⟩, ⟨hs', ht'⟩, rfl⟩
  exact killsPair S hs f hf hm s t hs' ht'

end

section

variable {o : X} {a : G →* (X ≃ᵢ X)} {S : ℕ → Set G} {n : ℕ} {p : G → E n}

theorem coordZero (ha : ∀ x y, p (x * y) = p x + p y) : p 1 = 0 := by
  have h := ha 1 1
  rw [one_mul] at h
  exact add_left_cancel (show p 1 + p 1 = p 1 + 0 by rw [← h, add_zero])

theorem coordInv (ha : ∀ x y, p (x * y) = p x + p y) (x : G) : p x⁻¹ = - p x := by
  apply add_left_cancel (a := p x)
  rw [← ha, mul_inv_cancel, coordZero ha, add_neg_cancel]

section

variable [ht : T2Space G] [hl : LocallyCompactSpace G]
include ht hl

theorem liftCoordinate (pr : LinePrinciple) (hp : IsProperMap p)
    (ha : ∀ x y, p (x * y) = p x + p y) (hs : Function.Surjective p) (i : Fin n) :
    ∃ s : ℝ → G, Continuous s ∧ (∀ u v, s (u + v) = s u * s v) ∧
      ∀ u, p (s u) = PiLp.single 2 i u := by
  let e : ℝ → E n := fun u => PiLp.single 2 i u
  have he : Continuous e := (isometry_iff_dist_eq.mpr
    (show ∀ x y, dist (e x) (e y) = dist x y from fun x y => by simp [e])).continuous
  let q : G → ℝ := fun g => p g i
  have hq : Continuous q := by
    unfold q
    have hc := hp.continuous
    fun_prop
  have hqm (x y) : q (x * y) = q x + q y := by simp [q, ha]
  let L : Subgroup G := {
    carrier := {g | p g = e (q g)}
    one_mem' := by
      change p 1 = e (p 1 i)
      rw [coordZero ha]
      apply PiLp.ext
      intro j
      simp [e]
    mul_mem' := by
      intro x y hx hy
      change p x = e (q x) at hx
      change p y = e (q y) at hy
      change p (x * y) = e (q (x * y))
      rw [ha, hqm, hx, hy, show e (q x + q y) = e (q x) + e (q y) from PiLp.single_add _ _]
    inv_mem' := by
      intro x hx
      change p x = e (q x) at hx
      change p x⁻¹ = e (q x⁻¹)
      have hi : q x⁻¹ = -q x := by simp [q, coordInv ha]
      rw [coordInv ha, hi, hx]
      exact (PiLp.single_neg _ _).symm }
  have hL : IsClosed (L : Set G) := isClosed_eq hp.continuous (he.comp hq)
  letI : LocallyCompactSpace L := hL.locallyCompactSpace
  let r : L → ℝ := fun g => q g
  have hr : IsProperMap r := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hq.comp continuous_subtype_val, ?_⟩
    intro B hB
    have heq : r ⁻¹' B = (fun g : L => p g) ⁻¹' (e '' B) := by
      ext g
      change q g ∈ B ↔ p g ∈ e '' B
      constructor
      · intro h
        exact ⟨q g, h, (show p g = e (q g) from g.property).symm⟩
      · rintro ⟨v, hv, h⟩
        have h' : q g = v := by simp [q, ← h, e]
        rwa [h']
    rw [heq]
    exact (hp.restrict hL).isCompact_preimage (hB.image he)
  have hrs : Function.Surjective r := by
    intro v
    obtain ⟨g, h⟩ := hs (e v)
    have hz : q g = v := by simp [q, h, e]
    have hm : g ∈ L := by change p g = e (q g); rw [h, hz]
    exact ⟨⟨g, hm⟩, hz⟩
  obtain ⟨s, hsc, hsm, hsp⟩ := pr L r hr hrs (fun x y => hqm x y)
  refine ⟨fun u => s u, continuous_subtype_val.comp hsc,
    fun u v => congrArg Subtype.val (hsm u v), fun u => ?_⟩
  have hh : p (s u) = e (r (s u)) := (s u).property
  rw [hsp] at hh
  exact hh

end

def MovesUniformly (a : G →* (X ≃ᵢ X)) (s : E n → G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u v, dist u v < δ → ∀ x, dist (a (s u) x) (a (s v) x) < ε

theorem movesAlong
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∀ x, dist (a g x) x < ε)
    (s : ℝ → G) (hc : Continuous s) (hm : ∀ u v, s (u + v) = s u * s v)
    (i : Fin n) : MovesUniformly (n := n) a (fun u => s (u i)) := by
  have h0 : s 0 = 1 := by
    have h := hm 0 0
    rw [add_zero] at h
    exact mul_left_cancel (show s 0 * s 0 = s 0 * 1 by rw [← h, mul_one])
  intro ε he
  have ht : Tendsto s (𝓝 0) (𝓝 1) := by
    rw [← h0]
    exact hc.continuousAt
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (hu ε he))
  refine ⟨δ, hd, fun u v huv x => ?_⟩
  have hw : dist (u i - v i) 0 < δ := by
    rw [dist_eq_norm_sub, sub_zero, ← dist_eq_norm_sub]
    exact (PiLp.dist_apply_le u v i).trans_lt huv
  have hh := hδ hw (a (s (v i)) x)
  rw [← IsometryEquiv.mul_apply, ← map_mul, ← hm, sub_add_cancel] at hh
  exact hh

theorem movesMul {b c : E n → G} (hb : MovesUniformly a b) (hc : MovesUniformly a c) :
    MovesUniformly a (fun u => b u * c u) := by
  intro ε he
  obtain ⟨r, hr, hr'⟩ := hb (ε / 2) (half_pos he)
  obtain ⟨t, ht, ht'⟩ := hc (ε / 2) (half_pos he)
  refine ⟨min r t, lt_min_iff.mpr ⟨hr, ht⟩, fun u v huv x => ?_⟩
  obtain ⟨hu, hv⟩ := lt_min_iff.mp huv
  rw [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply]
  refine (dist_triangle _ (a (b v) (a (c u) x)) _).trans_lt ?_
  rw [(a (b v)).dist_eq]
  exact (add_lt_add (hr' _ _ hu _) (ht' _ _ hv x)).trans_eq (add_halves ε)

variable [ht : T2Space G] [hl : LocallyCompactSpace G] [hbasis : SecondCountableTopology G]
include hg ht hl hbasis

theorem uniformSection (pr : LinePrinciple) (d : ActionData o a S)
    (hp : IsProperMap p) (ha : ∀ x y, p (x * y) = p x + p y)
    (hs : ∀ v, ∃ g ∈ coreGroup S, p g = v)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∀ x, dist (a g x) x < ε) :
    ∃ s : E n → G, (∀ u, p (s u) = u) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ u v, dist u v < δ → ∀ x, dist (a (s u) x) (a (s v) x) < ε := by
  have onto : Function.Surjective p := fun v => by
    obtain ⟨g, _, hv⟩ := hs v
    exact ⟨g, hv⟩
  have aux (I : Finset (Fin n)) : ∃ s : E n → G, MovesUniformly a s ∧
      ∀ v i, p (s v) i = if i ∈ I then v i else 0 := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, ?_, ?_⟩
      · exact fun ε he => ⟨ε, he, fun _ _ _ x => by simpa only [dist_self] using he⟩
      · intro v i
        simp [coordZero ha]
    | @insert i I hi ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      obtain ⟨c, hc, hm, hc'⟩ := liftCoordinate pr hp ha onto i
      refine ⟨fun u => c (u i) * b u, movesMul (movesAlong hu c hc hm i) hb, ?_⟩
      intro v j
      rw [ha, PiLp.add_apply, hc', hb', PiLp.single_apply]
      by_cases h : j = i
      · subst j
        simp [hi]
      · simp [h]
  obtain ⟨s, hsu, hsp⟩ := aux Finset.univ
  refine ⟨s, fun v => PiLp.ext fun i => ?_, hsu⟩
  simp [hsp]

end

section

variable {o : X} {a : G →* (X ≃ᵢ X)} {S : ℕ → Set G} {n : ℕ} {p : G → E n}

theorem zeroOnStabilizer (d : ActionData o a S) (hp : IsProperMap p)
    (ha : ∀ x y, p (x * y) = p x + p y) (g : G) (he : a g o = o) : p g = 0 := by
  have h1 : p 1 = 0 := by
    have h := ha 1 1
    rw [one_mul] at h
    exact add_left_cancel (show p 1 + p 1 = p 1 + 0 by rw [← h, add_zero])
  have he' : ∀ j : ℕ, a (g ^ j) o = o ∧ p (g ^ j) = j • p g := by
    intro j
    induction j with
    | zero => simp [h1]
    | succ j ih =>
      rw [pow_succ, map_mul, IsometryEquiv.mul_apply, he, ih.1, ha, ih.2, succ_nsmul]
      exact ⟨rfl, rfl⟩
  obtain ⟨M, hM⟩ := (d.proper.isCompact_preimage (isCompact_singleton (x := o))).bddAbove_image
    hp.continuous.norm.continuousOn
  by_contra hne
  have hpos : 0 < ‖p g‖ := norm_pos_iff.mpr hne
  obtain ⟨j, hj⟩ := exists_nat_gt (M / ‖p g‖)
  have hb : ‖p (g ^ j)‖ ≤ M := hM ⟨g ^ j, (he' j).1, rfl⟩
  rw [(he' j).2, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hpos).mp hj)

theorem orbitCoordinates (d : ActionData o a S) (hp : IsProperMap p)
    (ha : ∀ x y, p (x * y) = p x + p y) :
    ∃ P : X → E n, UniformContinuous P ∧ IsCompact (P ⁻¹' {0}) ∧
      (∀ g, P (a g o) = p g) ∧ ∀ g x, P (a g x) = p g + P x := by
  have onto : Function.Surjective (fun g => a g o) := by
    intro x
    obtain ⟨g, _, hx⟩ := d.transitive x
    exact ⟨g, hx⟩
  have reaches : ∀ x : X, ∃ g : G, a g o = x := onto
  have existsMap := reaches
  choose b hb using existsMap
  let P : X → E n := fun x => p (b x)
  have hP (g : G) : P (a g o) = p g := by
    let k := b (a g o)
    have hk : a k o = a g o := hb _
    have hz := zeroOnStabilizer d hp ha (g⁻¹ * k) (by
      rw [map_mul, IsometryEquiv.mul_apply, hk, map_inv, IsometryEquiv.inv_apply_self])
    change p k = p g
    rw [← mul_inv_cancel_left g k, ha, hz, add_zero]
  have equiv (g : G) (x : X) : P (a g x) = p g + P x := by
    obtain ⟨k, rfl⟩ := reaches x
    rw [← IsometryEquiv.mul_apply, ← map_mul, hP, ha, hP]
  have hc : Continuous P := by
    apply (d.proper.isClosedMap.isQuotientMap d.proper.continuous onto).continuous_iff.mpr
    have he : P ∘ (fun g => a g o) = p := funext hP
    rw [he]
    exact hp.continuous
  refine ⟨P, Metric.uniformContinuous_iff.mpr ?_, ?_, hP, equiv⟩
  · intro ε he
    obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := o)) ε he
    refine ⟨δ, hd, ?_⟩
    intro x y hxy
    obtain ⟨g, rfl⟩ := reaches y
    obtain ⟨u, rfl⟩ := (a g).surjective x
    rw [(a g).dist_eq] at hxy
    rw [equiv, equiv, dist_add_left]
    exact hδ hxy
  · have he : P ⁻¹' {0} = (fun g => a g o) '' (p ⁻¹' {0}) := by
      ext x
      obtain ⟨g, rfl⟩ := reaches x
      constructor
      · intro h
        exact ⟨g, (hP g).symm.trans h, rfl⟩
      · rintro ⟨k, hk, hkg⟩
        change a k o = a g o at hkg
        change P (a g o) = 0
        rw [← hkg, hP]
        exact hk
    rw [he]
    exact (hp.isCompact_preimage isCompact_singleton).image d.proper.continuous

theorem fiberProduct (P : X → E n) (hc : UniformContinuous P) (hk : IsCompact (P ⁻¹' {0}))
    (t : E n → X ≃ᵢ X) (ht : ∀ u x, P (t u x) = u + P x)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v, dist u v < δ → ∀ x, dist (t u x) (t v x) < ε) : Answer X := by
  let K := P ⁻¹' {0}
  let F : E n × K → X := fun z => t z.1 z.2
  have hK (x : X) : (t (P x)).symm x ∈ K := by
    have h := ht (P x) ((t (P x)).symm x)
    rw [IsometryEquiv.apply_symm_apply] at h
    exact add_left_cancel (show P x + P ((t (P x)).symm x) = P x + 0 by rw [← h, add_zero])
  let R : X → E n × K := fun x => (P x, ⟨(t (P x)).symm x, hK x⟩)
  have hFR (x : X) : F (R x) = x := (t (P x)).apply_symm_apply x
  have hRF (z : E n × K) : R (F z) = z := by
    rcases z with ⟨u, k⟩
    have hk0 : P k = 0 := k.property
    have h : P (t u k) = u := by rw [ht, hk0, add_zero]
    apply Prod.ext h
    apply Subtype.ext
    change (t (P (t u k))).symm (t u k) = k
    rw [h, IsometryEquiv.symm_apply_apply]
  have hF : UniformContinuous F := by
    refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
    obtain ⟨δ, hd, hδ⟩ := hu (ε / 2) (half_pos he)
    refine ⟨min δ (ε / 2), lt_min_iff.mpr ⟨hd, half_pos he⟩, ?_⟩
    intro x y hxy
    rw [Prod.dist_eq, lt_min_iff, max_lt_iff, max_lt_iff] at hxy
    refine (dist_triangle _ (t y.1 x.2) _).trans_lt ?_
    change dist (t x.1 x.2) (t y.1 x.2) + dist (t y.1 x.2) (t y.1 y.2) < ε
    rw [(t y.1).dist_eq]
    exact (add_lt_add (hδ _ _ hxy.1.1 x.2) hxy.2.2).trans_eq (add_halves ε)
  have hR : UniformContinuous R := by
    refine Metric.uniformContinuous_iff.mpr fun ε he => ?_
    obtain ⟨δ, hd, hδ⟩ := hu (ε / 2) (half_pos he)
    obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuous_iff.mp hc (min ε δ)
      (lt_min_iff.mpr ⟨he, hd⟩)
    refine ⟨min r (ε / 2), lt_min_iff.mpr ⟨hr, half_pos he⟩, ?_⟩
    intro x y hxy
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hxy
    obtain ⟨h₃, h₄⟩ := lt_min_iff.mp (hr' h₁)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨h₃, ?_⟩
    change dist ((t (P x)).symm x) ((t (P y)).symm y) < ε
    rw [← (t (P y)).dist_eq, IsometryEquiv.apply_symm_apply]
    refine (dist_triangle _ x _).trans_lt ?_
    have h := hδ _ _ h₄ ((t (P x)).symm x)
    rw [IsometryEquiv.apply_symm_apply, dist_comm] at h
    exact (add_lt_add h h₂).trans_eq (add_halves ε)
  exact ⟨n, K, inferInstance, isCompact_iff_compactSpace.mp hk,
    ⟨{ toFun := R, invFun := F, left_inv := hFR, right_inv := hRF,
       uniformContinuous_toFun := hR, uniformContinuous_invFun := hF }⟩⟩

variable [ht : T2Space G] [hl : LocallyCompactSpace G] [hbasis : SecondCountableTopology G]
include hg ht hl hbasis

theorem productAnswer (d : ActionData o a S) (hp : IsProperMap p)
    (ha : ∀ x y, p (x * y) = p x + p y)
    (s : E n → G) (hs : ∀ u, p (s u) = u)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v, dist u v < δ → ∀ x, dist (a (s u) x) (a (s v) x) < ε) :
    Answer X := by
  obtain ⟨P, hc, hk, _, he⟩ := orbitCoordinates d hp ha
  refine fiberProduct P hc hk (fun u => a (s u)) ?_ hu
  intro u x
  rw [he, hs]

end

section

variable {o : X} {a : G →* (X ≃ᵢ X)} {S : ℕ → Set G} {n : ℕ} {p : G → E n}

theorem subgroupFull (A : AddSubgroup (E n)) (hc : IsClosed (A : Set (E n)))
    (hspan : ∀ r : ℝ, 0 < r → ∃ T : Set (E n), T ⊆ A ∧
      (∀ w ∈ T, ‖w‖ < r) ∧ Submodule.span ℝ T = ⊤) (v : E n) : v ∈ A := by
  change v ∈ (A : Set (E n))
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  let r := ε / ((n : ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨T, ht, hnorm, htop⟩ := hspan r hr
  have hv : v ∈ Submodule.span ℝ T := by rw [htop]; trivial
  obtain ⟨c, hcard, hsub, heq⟩ :=
    Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hv
  have hcn : c.support.card ≤ n := by
    calc
      c.support.card ≤ Module.finrank ℝ (Submodule.span ℝ T) := hcard
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (E n)) :=
        congrArg (fun W : Submodule ℝ (E n) => Module.finrank ℝ W) htop
      _ = Module.finrank ℝ (E n) := finrank_top ℝ (E n)
      _ = n := @finrank_euclideanSpace_fin ℝ _ n
  let y : E n → E n := fun w => (⌊c w⌋ : ℝ) • w
  refine ⟨∑ w ∈ c.support, y w, A.sum_mem ?_, ?_⟩
  · intro w hw
    unfold y
    rw [Int.cast_smul_eq_zsmul]
    exact A.zsmul_mem (ht (hsub hw)) _
  · let D : E n → E n := fun w => c w • w - y w
    have hb : ∀ w ∈ c.support, ‖D w‖ ≤ r := by
      intro w hw
      unfold D y
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, Int.self_sub_floor,
        abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg w) (Int.fract_lt_one _).le).trans
        (hnorm w (hsub hw)).le
    have hsum : ∑ w ∈ c.support, D w = v - ∑ w ∈ c.support, y w := by
      unfold D
      rw [Finset.sum_sub_distrib]
      exact congrArg (fun z => z - ∑ w ∈ c.support, y w) heq
    rw [dist_eq_norm_sub, ← hsum]
    refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_card_nsmul _ _ r hb).trans_lt ?_)
    rw [nsmul_eq_mul]
    have hcn' : (c.support.card : ℝ) ≤ n := by exact_mod_cast hcn
    have hr' : ((n : ℝ) + 1) * r = ε := by unfold r; field_simp
    have hh := mul_le_mul_of_nonneg_right hcn' hr.le
    linarith

theorem coreSpan (d : ActionData o a S) (hp : IsProperMap p)
    (ha : ∀ x y, p (x * y) = p x + p y) (hb : Submodule.span ℝ (range p) = ⊤)
    (j : ℕ) : Submodule.span ℝ (p '' S j) = ⊤ := by
  let W := Submodule.span ℝ (p '' S j)
  have hmem : ∀ g ∈ Subgroup.closure (S j), p g ∈ W := by
    intro g hg'
    refine Subgroup.closure_induction (p := fun u _ => p u ∈ W) ?_ ?_ ?_ ?_ hg'
    · intro u hu
      exact Submodule.subset_span ⟨u, hu, rfl⟩
    · rw [coordZero ha]
      exact W.zero_mem
    · intro u v _ _ hu hv
      rw [ha]
      exact W.add_mem hu hv
    · intro u _ hu
      rw [coordInv ha]
      exact W.neg_mem hu
  have hw : ∀ g ∈ coreGroup S, p g ∈ W := by
    intro g hg'
    have hh := Subgroup.mem_iInf.mp hg' j
    exact closure_minimal (s := (Subgroup.closure (S j) : Set G))
      (t := p ⁻¹' (W : Set (E n))) (fun u hu => hmem u hu)
      (W.closed_of_finiteDimensional.preimage hp.continuous) hh
  obtain ⟨P, _, _, hP, _⟩ := orbitCoordinates d hp ha
  apply top_unique
  rw [← hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk, he⟩ := d.transitive (a g o)
  rw [← hP, ← he, hP]
  exact hw k hk

variable [ht : T2Space G] [hl : LocallyCompactSpace G] [hbasis : SecondCountableTopology G]
include hg ht hl hbasis

theorem coreSurjective (d : ActionData o a S) (hp : IsProperMap p)
    (ha : ∀ x y, p (x * y) = p x + p y) (hb : Submodule.span ℝ (range p) = ⊤) :
    ∀ v, ∃ g ∈ coreGroup S, p g = v := by
  let A : AddSubgroup (E n) := {
    carrier := range p
    zero_mem' := ⟨1, coordZero ha⟩
    add_mem' := by
      rintro _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨g * k, ha g k⟩
    neg_mem' := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g⁻¹, coordInv ha g⟩ }
  intro v
  have hv : v ∈ A := by
    apply subgroupFull A hp.isClosed_range
    intro r hr
    have h0 : p ⁻¹' Metric.ball 0 r ∈ 𝓝 (1 : G) :=
      hp.continuous.continuousAt.preimage_mem_nhds (by
        rw [coordZero ha]; exact Metric.ball_mem_nhds _ hr)
    obtain ⟨j, hj⟩ := d.small _ h0
    refine ⟨p '' S j, ?_, ?_, coreSpan d hp ha hb j⟩
    · rintro _ ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    · rintro _ ⟨g, hg', rfl⟩
      have h : dist (p g) 0 < r := hj hg'
      simpa using h
  obtain ⟨g, rfl⟩ := (show v ∈ range p from hv)
  obtain ⟨k, hk, he⟩ := d.transitive (a g o)
  obtain ⟨P, _, _, hP, _⟩ := orbitCoordinates d hp ha
  exact ⟨k, hk, by rw [← hP, he, hP]⟩

end

namespace Walk

open MeasureTheory
open scoped Pointwise

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]

structure Kernel (μ : Measure G) where
  k : G → ℝ
  cont : Continuous k
  pos : ∀ y, 0 ≤ k y
  K : Set G
  compact : IsCompact K
  van : ∀ y, y ∉ K → k y = 0
  mass : (∫ y, k y ∂μ) = 1 / 2
  atOne : 0 < k 1
  reach : ∀ P : G → Prop, P 1 → (∀ u v, P u → 0 < k (u⁻¹ * v) → P v) → ∀ x, P x

theorem kernelExists {S : Set G} (hs : Generates S) (μ : Measure G) [μ.IsHaarMeasure] :
    Nonempty (Kernel μ) := by
  obtain ⟨W, hw, hn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨b, hb, _, hc, hr⟩ := exists_continuous_one_zero_of_isCompact
    ((hw.union hs.1).union hs.1.inv) isClosed_empty (disjoint_empty _)
  have bi : Integrable b μ := b.continuous.integrable_of_hasCompactSupport hc
  have he : b 1 = 1 := hb (Or.inl (Or.inl (mem_of_mem_nhds hn)))
  let c := ∫ y, b y ∂μ
  have cp : 0 < c := integral_pos_of_integrable_nonneg_nonzero b.continuous bi
    (fun y => (hr y).1) (show b 1 ≠ 0 by rw [he]; exact one_ne_zero)
  let k := fun y => b y / (2 * c)
  have kp : ∀ y ∈ (W ∪ S) ∪ S⁻¹, 0 < k y := by
    intro y hy
    have hby : b y = 1 := hb hy
    exact div_pos (by rw [hby]; norm_num) (by positivity)
  refine ⟨⟨k, by unfold k; fun_prop, fun y => div_nonneg (hr y).1 (by positivity),
    tsupport b, hc, ?_, ?_, kp 1 (Or.inl (Or.inl (mem_of_mem_nhds hn))), ?_⟩⟩
  · intro y hy
    have hby : b y = 0 := by
      by_contra h
      exact hy (subset_tsupport b h)
    simp [k, hby]
  · unfold k
    rw [integral_div]
    change c / (2 * c) = 1 / 2
    field_simp
  · intro P h1 step x
    have hd : ∀ d ∈ Subgroup.closure S, P d := by
      intro d hd
      refine Subgroup.closure_induction_right (p := fun z _ => P z) h1 ?_ ?_ hd
      · intro u _ y hy hu
        apply step u _ hu
        rw [inv_mul_cancel_left]
        exact kp y (Or.inl (Or.inr hy))
      · intro u _ y hy hu
        apply step u _ hu
        rw [inv_mul_cancel_left]
        exact kp _ (Or.inr (by simpa using hy))
    have hop : IsOpen {d : G | 0 < k (d⁻¹ * x)} :=
      isOpen_lt continuous_const (by unfold k; fun_prop)
    obtain ⟨d, hd', hx⟩ := hs.2.2.exists_mem_open hop
      ⟨x, by change 0 < k (x⁻¹ * x); rw [inv_mul_cancel]
             exact kp _ (Or.inl (Or.inl (mem_of_mem_nhds hn)))⟩
    exact step d x (hd d hd') hx

namespace Kernel

variable (w : Kernel μ)

noncomputable def T (f : G → ℝ) (x : G) := ∫ y, w.k y * f (x * y) ∂μ

theorem row (f : G → ℝ) (x : G) :
    w.T f x = ∫ y, w.k (x⁻¹ * y) * f y ∂μ := by
  rw [← integral_mul_left_eq_self (μ := μ) (fun y => w.k (x⁻¹ * y) * f y) x]
  simp only [inv_mul_cancel_left, T]

theorem rowVan {B : Set G} {x : G} (hx : x ∈ B) (y : G) (hy : y ∉ B * w.K) :
    w.k (x⁻¹ * y) = 0 := by
  apply w.van
  intro h
  exact hy (Set.mem_mul.mpr ⟨x, hx, x⁻¹ * y, h, mul_inv_cancel_left _ _⟩)

theorem rowInt {f : G → ℝ} (hf : Continuous f) (x : G) :
    Integrable (fun y => w.k (x⁻¹ * y) * f y) μ := by
  have h : Continuous (fun y => w.k (x⁻¹ * y) * f y) :=
    (w.cont.comp (continuous_const.mul continuous_id)).mul hf
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_singleton (x := x)).mul w.compact)
  intro y hy
  by_contra hxy
  exact hy (by simp [w.rowVan (mem_singleton x) y hxy])

theorem int {f : G → ℝ} (hf : Continuous f) (x : G) :
    Integrable (fun y => w.k y * f (x * y)) μ := by
  refine (w.cont.mul (hf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact w.compact ?_)
  intro y hy
  by_contra h
  exact hy (by simp [w.van y h])

theorem localT (f : G → ℝ) (x : G) :
    w.T f x = ∫ y in w.K, w.k y * f (x * y) ∂μ := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [w.van y hy, zero_mul])).symm

theorem continuousT {f : G → ℝ} (hf : Continuous f) : Continuous (w.T f) := by
  simp_rw [show w.T f = fun x => ∫ y in w.K, w.k y * f (x * y) ∂μ from funext (w.localT f)]
  exact continuous_parametric_integral_of_continuous
    (f := fun x y => w.k y * f (x * y))
    ((w.cont.comp continuous_snd).mul (hf.comp (continuous_fst.mul continuous_snd))) w.compact

structure Super (f : G → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ y, 0 ≤ f y
  dom : ∀ y, w.T f y ≤ f y

theorem zeroAtOne {f : G → ℝ} (hf : w.Super f) (h : f 1 = 0) : ∀ y, f y = 0 := by
  refine w.reach (fun y => f y = 0) h ?_
  intro u v hu hv
  by_contra hne
  have hp := integral_pos_of_integrable_nonneg_nonzero
    (show Continuous fun y => w.k (u⁻¹ * y) * f y from
      (w.cont.comp (continuous_const.mul continuous_id)).mul hf.cont) (w.rowInt hf.cont u)
    (fun y => mul_nonneg (w.pos _) (hf.pos _)) (x := v) (mul_ne_zero hv.ne' hne)
  rw [← w.row] at hp
  exact (lt_irrefl (0 : ℝ)) ((hp.trans_le (hf.dom u)).trans_eq hu)

theorem lower {f : G → ℝ} (hf : w.Super f) {V : Set G} (hv : IsCompact V)
    (u : G) (c : ℝ) (hc : ∀ v ∈ V, c ≤ w.k (u⁻¹ * v)) :
    c * (∫ v in V, f v ∂μ) ≤ f u := by
  apply le_trans _ (hf.dom u)
  rw [w.row, ← integral_const_mul]
  have hi := w.rowInt hf.cont u
  refine le_trans ?_ (setIntegral_le_integral (s := V) hi
    (Eventually.of_forall fun y => mul_nonneg (w.pos _) (hf.pos _)))
  have hcm : Continuous (fun v => c * f v) := continuous_const.mul hf.cont
  exact setIntegral_mono_on (hcm.continuousOn.integrableOn_compact hv)
    hi.integrableOn hv.measurableSet fun y hy =>
      mul_le_mul_of_nonneg_right (hc y hy) (hf.pos y)

def Bound (B : Set G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f, w.Super f → f 1 = 1 → (∫ v in B, f v ∂μ) ≤ C

theorem boundMono {A B : Set G} (hb : IsCompact B) (h : A ⊆ B) (hB : w.Bound B) :
    w.Bound A := by
  obtain ⟨c, hc, H⟩ := hB
  refine ⟨c, hc, fun f hf he => le_trans ?_ (H f hf he)⟩
  exact setIntegral_mono_set (hf.cont.continuousOn.integrableOn_compact hb)
    (Eventually.of_forall hf.pos) (Eventually.of_forall fun _ hx => h hx)

theorem boundUnion {A B : Set G} (ha : IsCompact A) (hb : IsCompact B)
    (hA : w.Bound A) (hB : w.Bound B) : w.Bound (A ∪ B) := by
  obtain ⟨c, hc, H⟩ := hA
  obtain ⟨d, hd, J⟩ := w.boundMono hb (sdiff_subset : B \ A ⊆ B) hB
  refine ⟨c + d, add_pos hc hd, ?_⟩
  intro f hf he
  have hi : IntegrableOn f B μ := hf.cont.continuousOn.integrableOn_compact hb
  have eq : A ∪ B = A ∪ (B \ A) := by ext; simp
  rw [eq, setIntegral_union disjoint_sdiff_right (hb.measurableSet.diff ha.measurableSet)
    (hf.cont.continuousOn.integrableOn_compact ha) (hi.mono_set sdiff_subset)]
  exact add_le_add (H f hf he) (J f hf he)

theorem boundNear (x : G) : ∃ V ∈ 𝓝 x, IsCompact V ∧ w.Bound V := by
  refine w.reach (fun x => ∃ V ∈ 𝓝 x, IsCompact V ∧ w.Bound V) ?_ ?_ x
  · obtain ⟨c, cp, hc⟩ := exists_between w.atOne
    obtain ⟨V, hv, hsub, hV⟩ := local_compact_nhds
      (w.cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc))
    refine ⟨V, hv, hV, 1 / c, by positivity, ?_⟩
    intro f hf he
    apply (le_div_iff₀' cp).mpr
    rw [← he]
    exact w.lower hf hV 1 c (by intro v h; rw [inv_one, one_mul]; exact le_of_lt (hsub h))
  · intro x y hxy hp
    obtain ⟨U, hu, hU, huB⟩ := hxy
    obtain ⟨c, cp, hc⟩ := exists_between hp
    have hcont : Continuous fun z : G × G => w.k (z.1⁻¹ * z.2) :=
      w.cont.comp (continuous_fst.inv.mul continuous_snd)
    have hn : {z : G × G | c < w.k (z.1⁻¹ * z.2)} ∈ 𝓝 (x,y) :=
      hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hc)
    obtain ⟨A, ha, B, hb, hab⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨R, hr, hrsub, hR⟩ := local_compact_nhds (inter_mem hu ha)
    obtain ⟨V, hv, hvsub, hV⟩ := local_compact_nhds hb
    obtain ⟨d, dp, hd⟩ := w.boundMono hU (hrsub.trans inter_subset_left) huB
    have mp : 0 < μ.real R :=
      ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hr).ne' hR.measure_ne_top
    refine ⟨V, hv, hV, d / (μ.real R * c), by positivity, ?_⟩
    intro f hf he
    apply (le_div_iff₀' (mul_pos mp cp)).mpr
    rw [mul_assoc]
    apply le_trans _ (hd f hf he)
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const hR.measure_ne_top)
      (hf.cont.continuousOn.integrableOn_compact hR) hR.measurableSet ?_
    intro u hu'
    exact w.lower hf hV u c fun v hv' =>
      le_of_lt (hab (show (u,v) ∈ A ×ˢ B from ⟨(hrsub hu').2, hvsub hv'⟩))

theorem boundCompact {B : Set G} (hb : IsCompact B) : w.Bound B := by
  have H : ∃ K : Set G, B ⊆ K ∧ IsCompact K ∧ w.Bound K := by
    refine hb.induction_on (p := fun b => ∃ K : Set G, b ⊆ K ∧ IsCompact K ∧ w.Bound K)
      ?_ ?_ ?_ ?_
    · exact ⟨∅, Subset.rfl, isCompact_empty, 1, by norm_num, by simp⟩
    · rintro a b h ⟨K, hK, hc, hB⟩
      exact ⟨K, h.trans hK, hc, hB⟩
    · rintro a b ⟨K, ha, hc, hK⟩ ⟨L, hb', hd, hL⟩
      exact ⟨K ∪ L, union_subset_union ha hb', hc.union hd, w.boundUnion hc hd hK hL⟩
    · intro x _
      obtain ⟨V, hv, hV, hB⟩ := w.boundNear x
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, V, Subset.rfl, hV, hB⟩
  obtain ⟨K, h, hk, hK⟩ := H
  exact w.boundMono hk h hK

end Kernel

end Walk

namespace Walk.Kernel

open MeasureTheory
open scoped Pointwise

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] (w : Kernel μ)

def images : Set (G → ℝ) := {g | ∃ f, w.Super f ∧ f 1 = 1 ∧ w.T f = g}

theorem rowLocal {B : Set G} {x : G} (hx : x ∈ B) (f : G → ℝ) :
    w.T f x = ∫ y in B * w.K, w.k (x⁻¹ * y) * f y ∂μ := by
  rw [w.row]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [w.rowVan hx y hy, zero_mul])).symm

theorem boundImages {B : Set G} (hb : IsCompact B) :
    ∃ M : ℝ, ∀ g ∈ w.images, ∀ x ∈ B, ‖g x‖ ≤ M := by
  have hs : HasCompactSupport w.k := HasCompactSupport.of_support_subset_isCompact
    w.compact (fun ⦃y⦄ h => by by_contra hy; exact h (w.van y hy))
  obtain ⟨A, ha⟩ := hs.exists_bound_of_continuous w.cont
  have ha' := (norm_nonneg _).trans (ha 1)
  have hd := hb.mul w.compact
  obtain ⟨C, _, hc⟩ := w.boundCompact hd
  refine ⟨A * C, ?_⟩
  rintro _ ⟨f, hf, he, rfl⟩ x hx
  rw [w.rowLocal hx]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc f hf he) ha')
  rw [← integral_const_mul]
  have hi : IntegrableOn f (B * w.K) μ := hf.cont.continuousOn.integrableOn_compact hd
  refine norm_integral_le_of_norm_le (hi.const_mul A) (Eventually.of_forall ?_)
  intro y
  rw [norm_mul, Real.norm_of_nonneg (hf.pos y)]
  exact mul_le_mul_of_nonneg_right (ha _) (hf.pos y)

theorem compactImages : IsCompact (closure w.images) := by
  have h : ∃ K, IsCompact K ∧ w.images ⊆ K := by
    apply Pi.exists_compact_superset_iff.mpr
    intro x
    obtain ⟨M, hM⟩ := w.boundImages (isCompact_singleton (x := x))
    refine ⟨Icc (-M) M, isCompact_Icc, fun g hg => ?_⟩
    exact abs_le.mp (by rw [← Real.norm_eq_abs]; exact hM g hg x rfl)
  obtain ⟨K, hk, hK⟩ := h
  exact hk.of_isClosed_subset isClosed_closure (closure_minimal hK hk.isClosed)

theorem equi : (closure w.images).Equicontinuous := by
  refine Set.Equicontinuous.closure ?_
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  obtain ⟨B, hb, hn⟩ := exists_compact_mem_nhds x
  have hd := hb.mul w.compact
  obtain ⟨C, _, hc⟩ := w.boundCompact hd
  obtain ⟨δ, hp, hδ⟩ := exists_pos_mul_lt hε C
  have hev : ∀ᶠ z in 𝓝 x, ∀ y ∈ B * w.K, dist (w.k (x⁻¹ * y)) (w.k (z⁻¹ * y)) < δ := by
    apply hd.eventually_forall_of_forall_eventually
    intro y _
    have H : Continuous fun p : G × G =>
        dist (w.k (x⁻¹ * p.2)) (w.k (p.1⁻¹ * p.2)) :=
      (w.cont.comp (continuous_const.mul continuous_snd)).dist
        (w.cont.comp (continuous_fst.inv.mul continuous_snd))
    exact H.continuousAt.eventually_lt continuousAt_const (by simpa using hp)
  filter_upwards [hn, hev] with z hz h
  rintro ⟨g, f, hf, he, rfl⟩
  change dist (w.T f x) (w.T f z) < ε
  rw [w.rowLocal (mem_of_mem_nhds hn), w.rowLocal hz, dist_eq_norm,
    ← integral_sub (w.rowInt hf.cont x).integrableOn (w.rowInt hf.cont z).integrableOn]
  have hi : IntegrableOn f (B * w.K) μ := hf.cont.continuousOn.integrableOn_compact hd
  apply lt_of_le_of_lt _ hδ
  apply le_trans _ (mul_le_mul_of_nonneg_right (hc f hf he) hp.le)
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const δ)
  filter_upwards [ae_restrict_mem hd.measurableSet] with y hy
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hf.pos y), mul_comm, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h y hy).le (hf.pos y)

theorem continuousEval :
    Continuous fun p : closure w.images × G => p.1.val p.2 := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩
  apply Metric.continuousAt_iff'.mpr
  intro ε hp
  have he := Metric.equicontinuousAt_iff_right.mp (w.equi x) _ (half_pos hp)
  have h₁ : Continuous fun p : closure w.images × G => p.1.val x :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Tendsto (fun p : closure w.images × G => p.2) (𝓝 (f,x)) (𝓝 x) :=
    continuous_snd.continuousAt
  filter_upwards [h₂.eventually he, Metric.continuousAt_iff'.mp
    (h₁.continuousAt (x := (f,x))) _ (half_pos hp)] with p hq hr
  apply lt_of_le_of_lt (dist_triangle _ (p.1.val x) _)
  rw [dist_comm (p.1.val p.2)]
  exact (add_lt_add (hq p.1) hr).trans_eq (add_halves ε)

theorem kInt : Integrable w.k μ :=
  w.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    w.compact (fun ⦃y⦄ h => by by_contra hy; exact h (w.van y hy)))

theorem Tdist {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) (x : G) {D : ℝ}
    (hD : ∀ y ∈ w.K, dist (f (x * y)) (g (x * y)) ≤ D) :
    dist (w.T f x) (w.T g x) ≤ 1 / 2 * D := by
  rw [dist_eq_norm, T, T, ← integral_sub (w.int hf x) (w.int hg x),
    ← w.mass, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (w.kInt.mul_const D)
  refine Eventually.of_forall fun y => ?_
  by_cases h : y ∈ w.K
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (w.pos y), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hD y h) (w.pos y)
  · simp [w.van y h]

theorem continuousEquation (x : G) :
    Continuous fun f : closure w.images => w.T f.val x := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.continuousAt_iff'.mpr
  intro ε hp
  have hev : ∀ᶠ g : closure w.images in 𝓝 f, ∀ y ∈ w.K,
      dist (g.val (x * y)) (f.val (x * y)) < ε := by
    apply w.compact.eventually_forall_of_forall_eventually
    intro y _
    have H : Continuous fun p : closure w.images × G =>
        dist (p.1.val (x * p.2)) (f.val (x * p.2)) :=
      (w.continuousEval.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd))).dist
        ((w.equi.continuous_of_mem f.property).comp (continuous_const.mul continuous_snd))
    exact H.continuousAt.eventually_lt continuousAt_const (by simpa using hp)
  filter_upwards [hev] with g hg
  exact lt_of_le_of_lt (w.Tdist (w.equi.continuous_of_mem g.property)
    (w.equi.continuous_of_mem f.property) x (D := ε) (fun y hy => (hg y hy).le)) (by linarith)

end Walk.Kernel

namespace Walk.Kernel

open MeasureTheory
open scoped Pointwise NNReal

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] (w : Kernel μ)

theorem nonnegT {f : G → ℝ} (hf : ∀ y, 0 ≤ f y) (x : G) : 0 ≤ w.T f x :=
  integral_nonneg fun y => mul_nonneg (w.pos y) (hf _)

theorem shiftT (f : G → ℝ) (x y : G) :
    w.T (fun z => f (x * z)) y = w.T f (x * y) := by
  simp only [T, mul_assoc]

theorem divT (f : G → ℝ) (c : ℝ) (x : G) :
    w.T (fun z => f z / c) x = w.T f x / c := by
  simp only [T, ← mul_div_assoc, integral_div]

theorem subT {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) (x : G) :
    w.T (fun z => c * f z - g z) x = c * w.T f x - w.T g x := by
  unfold T
  simp_rw [mul_sub, mul_left_comm (w.k _) c]
  rw [integral_sub ((w.int hf x).const_mul c) (w.int hg x), integral_const_mul]

theorem strong {f : G → ℝ} (hf : w.Super f) (he : ∃ y, f y ≠ 0) (x : G) : 0 < f x := by
  refine lt_of_le_of_ne (hf.pos x) ?_
  intro h
  have hs : w.Super (fun z => f (x * z)) := by
    refine ⟨hf.cont.comp (continuous_const.mul continuous_id), fun y => hf.pos _, ?_⟩
    intro y
    rw [w.shiftT]
    exact hf.dom _
  obtain ⟨y, hy⟩ := he
  have hz := w.zeroAtOne hs (by simpa using h.symm) (x⁻¹ * y)
  exact hy (by simpa using hz)

theorem normTAbs (f : BoundedContinuousFunction G ℝ) (x : G) :
    ‖w.T (fun y => |f y|) x‖ ≤ 1 / 2 * ‖f‖ := by
  rw [← w.mass, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (w.kInt.mul_const ‖f‖)
  refine Eventually.of_forall fun y => ?_
  rw [norm_mul, Real.norm_of_nonneg (w.pos y), Real.norm_of_nonneg (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by simpa using f.norm_coe_le_norm (x * y)) (w.pos y)

theorem bumpSuper (hn : ¬ CompactSpace G) {B : Set G} (hb : IsCompact B) :
    ∃ f, w.Super f ∧ f 1 = 1 ∧ ∀ x ∈ B, w.T f x = f x := by
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem B).mp (fun he =>
    hn (isCompact_univ_iff.mp (he ▸ hb)))
  obtain ⟨b, hba, hbz, _, hbr⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := a)) hb.isClosed (by simpa using ha)
  let F : (BoundedContinuousFunction G ℝ) → BoundedContinuousFunction G ℝ := fun f => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => b x + w.T (fun y => |f y|) x)
    (b.continuous.add (w.continuousT f.continuous.abs)) (1 + 1 / 2 * ‖f‖) fun x =>
      (norm_add_le _ _).trans (add_le_add (by rw [Real.norm_of_nonneg (hbr x).1];
                                              exact (hbr x).2) (w.normTAbs f x))
  have hF : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
    intro x
    change dist (b x + w.T (fun y => |f y|) x) (b x + w.T (fun y => |g y|) x) ≤ _
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply w.Tdist f.continuous.abs g.continuous.abs x
    intro y _
    apply le_trans _ (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (x * y))
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub _ _
  let u := ContractingWith.fixedPoint F hF
  have hu : ∀ x, b x + w.T (fun y => |u y|) x = u x :=
    fun x => congrArg (fun g : BoundedContinuousFunction G ℝ => g x) hF.fixedPoint_isFixedPt.eq
  have hu' : ∀ y, 0 ≤ u y := fun y =>
    (add_nonneg (hbr y).1 (w.nonnegT (fun z => abs_nonneg (u z)) y)).trans_eq (hu y)
  have eq : ∀ x, b x + w.T u x = u x := by
    simpa only [fun y => abs_of_nonneg (hu' y)] using hu
  have hs : w.Super u := ⟨u.continuous, hu', fun y =>
    (le_add_of_nonneg_left (hbr y).1).trans_eq (eq y)⟩
  have hpos : 0 < u 1 := by
    apply w.strong hs
    refine ⟨a, ne_of_gt ?_⟩
    have hb1 : b a = 1 := hba (mem_singleton a)
    have hh := eq a
    linarith [w.nonnegT hu' a]
  refine ⟨fun y => u y / u 1, ⟨u.continuous.div_const _, fun y =>
    div_nonneg (hu' y) hpos.le, ?_⟩, div_self hpos.ne', ?_⟩
  · intro y
    rw [w.divT]
    exact div_le_div_of_nonneg_right (hs.dom y) hpos.le
  · intro x hx
    rw [w.divT]
    have hbx : b x = 0 := hbz hx
    exact congrArg (fun z => z / u 1) (show w.T u x = u x by simpa [hbx] using eq x)

theorem finiteSolve (hn : ¬ CompactSpace G) (D : Finset G) :
    ∃ f ∈ w.images, f 1 = 1 ∧ ∀ x ∈ D, w.T f x = f x := by
  have hd : IsCompact (D : Set G) := D.finite_toSet.isCompact
  obtain ⟨f, hf, he, h⟩ := w.bumpSuper hn ((hd.union (hd.mul w.compact)).insert 1)
  refine ⟨w.T f, ⟨f, hf, he, rfl⟩, (h 1 (by simp)).trans he, ?_⟩
  intro x hx
  rw [w.localT (w.T f), w.localT f]
  refine setIntegral_congr_fun w.compact.measurableSet ?_
  intro y hy
  simp only [h (x * y) (Or.inr (Or.inr (Set.mul_mem_mul hx hy)))]

def solutions : Set (G → ℝ) :=
  {f | Continuous f ∧ (∀ x, 0 ≤ f x) ∧ f 1 = 1 ∧ ∀ x, w.T f x = f x}

theorem solSuper {f} (hf : f ∈ w.solutions) : w.Super f :=
  ⟨hf.1, hf.2.1, fun x => (hf.2.2.2 x).le⟩

theorem solMem {f} (hf : f ∈ w.solutions) : f ∈ w.images :=
  ⟨f, w.solSuper hf, hf.2.2.1, funext hf.2.2.2⟩

theorem closureNonneg {g} (hg : g ∈ closure w.images) (x : G) : 0 ≤ g x := by
  refine closure_minimal (t := {f : G → ℝ | 0 ≤ f x}) ?_
    (isClosed_le continuous_const (continuous_apply x)) hg
  rintro _ ⟨f, hf, _, rfl⟩
  exact w.nonnegT hf.pos x

theorem compactSolutions (hn : ¬ CompactSpace G) :
    IsCompact w.solutions ∧ w.solutions.Nonempty := by
  letI : CompactSpace (closure w.images) := isCompact_iff_compactSpace.mp w.compactImages
  let A := {g : closure w.images | g.val 1 = 1}
  let E := fun x : G => {g : closure w.images | w.T g.val x = g.val x}
  have ha : IsCompact A :=
    (isClosed_eq ((continuous_apply 1).comp continuous_subtype_val) continuous_const).isCompact
  have he : ∀ x, IsClosed (E x) := fun x =>
    isClosed_eq (w.continuousEquation x) ((continuous_apply x).comp continuous_subtype_val)
  have hn' : (A ∩ ⋂ x, E x).Nonempty := by
    refine ha.inter_iInter_nonempty E he ?_
    intro D
    obtain ⟨f, hf, h1, hD⟩ := w.finiteSolve hn D
    exact ⟨⟨f, subset_closure hf⟩, h1, mem_iInter₂.mpr fun x hx => hD x hx⟩
  have eq : w.solutions = Subtype.val '' (A ∩ ⋂ x, E x) := by
    ext g
    constructor
    · intro hg
      exact ⟨⟨g, subset_closure (w.solMem hg)⟩, ⟨hg.2.2.1, mem_iInter.mpr hg.2.2.2⟩, rfl⟩
    · rintro ⟨f, ⟨h1, h⟩, rfl⟩
      exact ⟨w.equi.continuous_of_mem f.property, w.closureNonneg f.property, h1,
        fun x => mem_iInter.mp h x⟩
  rw [eq]
  exact ⟨(ha.inter_right (isClosed_iInter he)).image continuous_subtype_val, hn'.image _⟩

theorem solPos {f} (hf : f ∈ w.solutions) (x : G) : 0 < f x :=
  w.strong (w.solSuper hf) ⟨1, by rw [hf.2.2.1]; exact one_ne_zero⟩ x

theorem family (hn : ¬ CompactSpace G) {S : Set G} (hs : IsCompact S) :
    PositiveFamily S w.solutions := by
  obtain ⟨hc, hne⟩ := w.compactSolutions hn
  refine ⟨hc, hne, fun _ hf => w.solPos hf, fun _ hf => hf.2.2.1,
    fun _ hf => hf.1, ?_, ?_, ?_, ?_⟩
  · intro f hf
    by_contra! h
    have he := hf.2.2.2 1
    simp only [T, h, mul_one, w.mass] at he
    norm_num at he
  · obtain ⟨M, hm⟩ := w.boundImages hs
    refine ⟨M + 1, fun f hf x hx => ?_⟩
    exact lt_of_le_of_lt ((le_abs_self _).trans (hm f (w.solMem hf) x hx))
      (lt_add_one M)
  · intro f hf x
    have hp := w.solPos hf x
    refine ⟨(hf.1.comp (continuous_const.mul continuous_id)).div_const _,
      fun y => div_nonneg (hf.2.1 _) hp.le, ?_, ?_⟩
    · simpa using div_self hp.ne'
    · intro y
      rw [w.divT, w.shiftT, hf.2.2.2]
  · intro f hf x M hx h
    have hp := sub_pos.mpr hx
    have ht : Continuous fun y => f (x * y) := hf.1.comp (continuous_const.mul continuous_id)
    refine ⟨((continuous_const.mul hf.1).sub ht).div_const _,
      fun y => div_nonneg (sub_nonneg.mpr (h y).le) hp.le, ?_, ?_⟩
    · simpa [hf.2.2.1] using div_self hp.ne'
    · intro y
      rw [w.divT, w.subT hf.1 ht, w.shiftT, hf.2.2.2, hf.2.2.2]

end Walk.Kernel

theorem characterPrinciple : CharacterPrinciple := by
  intro L g t hg ht hl hsc S hs hn
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  obtain ⟨w⟩ := Walk.kernelExists hs (MeasureTheory.Measure.haar : MeasureTheory.Measure L)
  exact positiveFamilyCharacter hs (w.family hn hs.1)

namespace Motion

open Metric

variable {r : ℝ}

theorem reach (h : Hyp X) (hr : 0 < r) (P : X → Prop) (o : X) (ho : P o)
    (step : ∀ x y, P x → dist x y < r → P y) (x : X) : P x := by
  obtain ⟨f, hf, hx⟩ := h r r hr hr o x
  refine step (f o) x ?_ hx
  refine Subgroup.closure_induction_left (p := fun g _ => P (g o)) ho ?_ ?_ hf
  · intro g hg a _ ha
    exact step (a o) _ ha (hg (a o))
  · intro g hg a _ ha
    rw [IsometryEquiv.mul_apply]
    apply step (a o) _ ha
    have ht := hg (g⁻¹ (a o))
    rw [IsometryEquiv.apply_inv_self, dist_comm] at ht
    exact ht

theorem compactBalls [LocallyCompactSpace X] (o : X) (h : Hyp X) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, IsCompact (closedBall x (2 * r)) := by
  obtain ⟨a, ha, hc⟩ := exists_isCompact_closedBall o
  refine ⟨a / 4, by positivity, ?_⟩
  intro x
  obtain ⟨f, _, hf⟩ := h a (a / 4) ha (by positivity) x o
  apply (hc.image f.symm.continuous).of_isClosed_subset isClosed_closedBall
  intro y hy
  refine ⟨f y, mem_closedBall.mpr ?_, f.symm_apply_apply y⟩
  apply le_trans (dist_triangle _ (f x) _)
  rw [f.dist_eq]
  linarith [mem_closedBall.mp hy]

theorem enlarge (hr : 0 < r) (hc : ∀ x : X, IsCompact (closedBall x (2 * r)))
    {K : Set X} (hk : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ ∀ x ∈ K, ∀ y, dist x y < r → y ∈ L := by
  obtain ⟨F, hf⟩ := hk.elim_finite_subcover (fun x => ball x r) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  refine ⟨⋃ i ∈ F, closedBall i (2 * r), F.isCompact_biUnion (fun i _ => hc i), ?_⟩
  intro x hx y hy
  obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hf hx)
  refine mem_iUnion₂.mpr ⟨i, hi, mem_closedBall.mpr ?_⟩
  exact (dist_triangle_left _ _ x).trans (by linarith [mem_ball.mp hx'])

theorem sigma (o : X) (h : Hyp X) (hr : 0 < r)
    (hc : ∀ x : X, IsCompact (closedBall x (2 * r))) : SigmaCompactSpace X := by
  let C := {K : Set X // IsCompact K}
  have hex : ∀ K : C, ∃ L : C, ∀ x ∈ K.val, ∀ y, dist x y < r → y ∈ L.val := by
    intro K
    obtain ⟨L, hl, hL⟩ := enlarge hr hc K.property
    exact ⟨⟨L, hl⟩, hL⟩
  choose nextK hn using hex
  let K : ℕ → C := Nat.rec ⟨{o}, isCompact_singleton⟩ (fun _ k => nextK k)
  refine ⟨⟨fun n => (K n).val, fun n => (K n).property, eq_univ_iff_forall.mpr ?_⟩⟩
  refine reach h hr _ o (mem_iUnion.mpr ⟨0, mem_singleton o⟩) ?_
  intro x y hx hy
  obtain ⟨n, hn'⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n + 1, hn (K n) x hn' y hy⟩

theorem moveLimit {ι : Type} {l : Filter ι} {F : ι → (X ≃ᵢ X)} {u : ι → X}
    {x y : X} (hx : Tendsto u l (𝓝 x)) (hy : Tendsto (fun i => F i x) l (𝓝 y)) :
    Tendsto (fun i => F i (u i)) l (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos he),
    Metric.tendsto_nhds.mp hy _ (half_pos he)] with i hi hj
  apply lt_of_le_of_lt (dist_triangle _ (F i x) _)
  rw [(F i).dist_eq]
  exact (add_lt_add hi hj).trans_eq (add_halves ε)

theorem inverseLimit {ι : Type} {l : Filter ι} {F : ι → (X ≃ᵢ X)} {x y : X}
    (h : Tendsto (fun i => F i x) l (𝓝 y)) :
    Tendsto (fun i => (F i)⁻¹ y) l (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with i hi
  rwa [← (F i).dist_eq, IsometryEquiv.apply_inv_self, dist_comm]

theorem allLimits (h : Hyp X) (hr : 0 < r)
    (hc : ∀ x : X, IsCompact (closedBall x (2 * r)))
    {ι : Type} (l : Ultrafilter ι) (F : ι → (X ≃ᵢ X)) {o y : X}
    (ho : Tendsto (fun i => F i o) l (𝓝 y)) :
    ∀ x, ∃ z, Tendsto (fun i => F i x) l (𝓝 z) := by
  refine reach h hr _ o ⟨y, ho⟩ ?_
  rintro x u ⟨z, hz⟩ hu
  have hm : closedBall z (2 * r) ∈ l.map (fun i => F i u) := by
    change ∀ᶠ i in (l : Filter ι), F i u ∈ closedBall z (2 * r)
    filter_upwards [Metric.tendsto_nhds.mp hz _ hr] with i hi
    apply mem_closedBall.mpr
    apply le_trans (dist_triangle_left _ _ (F i x))
    rw [(F i).dist_eq]
    linarith
  obtain ⟨v, _, hv⟩ := (hc z).ultrafilter_le_nhds' _ hm
  exact ⟨v, hv⟩

section

variable [TopologicalSpace (X ≃ᵢ X)]

structure Evaluation (X : Type) [MetricSpace X] [TopologicalSpace (X ≃ᵢ X)] : Prop where
  cont : ∀ x : X, Continuous fun f : X ≃ᵢ X => f x
  lim : ∀ {ι : Type} {l : Filter ι} {F : ι → (X ≃ᵢ X)} {f : X ≃ᵢ X},
    (∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) → Tendsto F l (𝓝 f)

theorem evalDense {d : ℕ → X} (hd : DenseRange d)
    (hi : IsInducing (fun f : X ≃ᵢ X => fun n => f (d n))) : Evaluation X := by
  constructor
  · intro x
    apply continuous_iff_continuousAt.mpr
    intro f
    apply Metric.continuousAt_iff'.mpr
    intro ε he
    obtain ⟨n, hn⟩ := hd.exists_dist_lt x (show 0 < ε / 3 by positivity)
    have hn' : Continuous fun g : X ≃ᵢ X => g (d n) := (continuous_apply n).comp hi.continuous
    filter_upwards [Metric.continuousAt_iff'.mp (hn'.continuousAt (x := f))
      (ε / 3) (by positivity)] with g hg
    apply lt_of_le_of_lt (dist_triangle4 _ (g (d n)) (f (d n)) _)
    rw [g.dist_eq, f.dist_eq, dist_comm (d n)]
    linarith
  · intro ι l F f h
    exact hi.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun n => h (d n))

theorem evalGroup (e : Evaluation X) : IsTopologicalGroup (X ≃ᵢ X) where
  continuous_mul := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨f, g⟩
    apply e.lim
    intro x
    exact moveLimit (F := Prod.fst) (((e.cont x).comp continuous_snd).tendsto (f,g))
      (((e.cont (g x)).comp continuous_fst).tendsto (f,g))
  continuous_inv := by
    apply continuous_iff_continuousAt.mpr
    intro f
    apply e.lim
    intro x
    have hh := (e.cont (f⁻¹ x)).tendsto f
    rw [IsometryEquiv.apply_inv_self] at hh
    exact inverseLimit (F := id) hh

theorem properEval (o : X) (h : Hyp X) (hr : 0 < r)
    (hc : ∀ x : X, IsCompact (closedBall x (2 * r))) (e : Evaluation X) :
    IsProperMap fun f : X ≃ᵢ X => f o := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨e.cont o, ?_⟩
  intro l y hy
  choose f hf using allLimits h hr hc l id hy
  choose g hg using allLimits h hr hc l (fun a => a⁻¹) (inverseLimit (F := id) hy)
  have hl : Function.LeftInverse g f := by
    intro x
    exact tendsto_nhds_unique (hg (f x)) (inverseLimit (F := id) (hf x))
  have hr' : Function.RightInverse g f := by
    intro x
    have h' := inverseLimit (F := fun a : X ≃ᵢ X => a⁻¹) (hg x)
    simp only [inv_inv] at h'
    exact tendsto_nhds_unique (hf (g x)) h'
  have hi : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro x z
    have hd : Tendsto (fun a : X ≃ᵢ X => dist (a x) (a z)) l (𝓝 (dist (f x) (f z))) :=
      (hf x).dist (hf z)
    simp only [IsometryEquiv.dist_eq] at hd
    exact (tendsto_const_nhds_iff.mp hd).symm
  let a : X ≃ᵢ X := ⟨⟨f, g, hl, hr'⟩, hi⟩
  exact ⟨a, tendsto_id'.mp (e.lim (F := id) (f := a) hf)⟩

end

end Motion

namespace Motion

open Metric

def disp (X : Type) [MetricSpace X] (t : ℝ) : Set (X ≃ᵢ X) :=
  {f | ∀ x, dist x (f x) ≤ t}

noncomputable def radius (r : ℝ) (j : ℕ) := r / ((j : ℝ) + 1)

variable {r : ℝ}

theorem radPos (hr : 0 < r) (j : ℕ) : 0 < radius r j := by
  unfold radius
  positivity

theorem radAnti (hr : 0 < r) : Antitone (radius r) := by
  intro i j hij
  unfold radius
  exact div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast (Nat.add_le_add_right hij 1))

theorem radZero (r : ℝ) : radius r 0 = r := by simp [radius]

theorem radLim (r : ℝ) : Tendsto (radius r) atTop (𝓝 0) := by
  change Tendsto (fun j : ℕ => r / ((j : ℝ) + 1)) atTop (𝓝 0)
  simpa only [← mul_div_assoc, mul_one, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

theorem conjDisp {t : ℝ} (s : X ≃ᵢ X) (hs : s ∈ disp X t) (g : X ≃ᵢ X) :
    g * s * g⁻¹ ∈ disp X t := by
  intro x
  have h := hs (g⁻¹ x)
  rw [← g.dist_eq, IsometryEquiv.apply_inv_self] at h
  exact h

theorem invDisp {t : ℝ} (s : X ≃ᵢ X) (hs : s ∈ disp X t) : s⁻¹ ∈ disp X t := by
  intro x
  have h := hs (s⁻¹ x)
  rwa [IsometryEquiv.apply_inv_self, dist_comm] at h

variable [TopologicalSpace (X ≃ᵢ X)] [IsTopologicalGroup (X ≃ᵢ X)]

def ambient (X : Type) [MetricSpace X] [TopologicalSpace (X ≃ᵢ X)]
    [IsTopologicalGroup (X ≃ᵢ X)] (r : ℝ) : Subgroup (X ≃ᵢ X) :=
  (Subgroup.closure (disp X r)).topologicalClosure

def moves (X : Type) [MetricSpace X] [TopologicalSpace (X ≃ᵢ X)]
    [IsTopologicalGroup (X ≃ᵢ X)] (r : ℝ) (j : ℕ) : Set (ambient X r) :=
  (ambient X r).subtype ⁻¹' disp X (radius r j)

theorem moveImage (hr : 0 < r) (j : ℕ) :
    (ambient X r).subtype '' moves X r j = disp X (radius r j) := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hf
    have hf' : f ∈ disp X r := by
      intro x
      exact (hf x).trans ((radAnti hr (Nat.zero_le j)).trans_eq (radZero r))
    exact ⟨⟨f, (Subgroup.closure _).le_topologicalClosure (Subgroup.subset_closure hf')⟩, hf, rfl⟩

theorem denseMoves (hr : 0 < r) :
    Dense (Subgroup.closure (moves X r 0) : Set (ambient X r)) := by
  intro x
  rw [closure_subtype]
  change x.val ∈ ((Subgroup.closure (moves X r 0)).map (ambient X r).subtype).topologicalClosure
  rw [MonoidHom.map_closure, moveImage hr, radZero]
  exact x.property

theorem properMoves {o : X} (h : IsProperMap fun f : X ≃ᵢ X => f o) :
    IsProperMap fun f : ambient X r => f.val o := by
  have hc : IsClosed (ambient X r : Set (X ≃ᵢ X)) :=
    (Subgroup.closure _).isClosed_topologicalClosure
  exact h.comp hc.isProperMap_subtypeVal

theorem movesCompact {o : X} (hr : 0 < r)
    (hc : ∀ x : X, IsCompact (closedBall x (2 * r))) (e : Evaluation X)
    (hp : IsProperMap fun f : ambient X r => f.val o) :
    IsCompact (moves X r 0) := by
  apply (hp.isCompact_preimage (hc o)).of_isClosed_subset
  · have eq : moves X r 0 = ⋂ x : X, {f : ambient X r | dist x (f.val x) ≤ radius r 0} := by
      ext f
      rw [mem_iInter]
      rfl
    rw [eq]
    exact isClosed_iInter fun x => isClosed_le
      (continuous_const.dist ((e.cont x).comp continuous_subtype_val)) continuous_const
  · intro g hg
    change g.val o ∈ closedBall o (2 * r)
    apply mem_closedBall'.mpr
    apply le_trans (hg o)
    rw [radZero]
    linarith

theorem smallMoves (e : Evaluation X) (U : Set (ambient X r)) (hu : U ∈ 𝓝 1) :
    ∃ j, moves X r j ⊆ U := by
  by_contra h
  have hex : ∀ j, ∃ g ∈ moves X r j, g ∉ U := fun j => Set.not_subset.mp (not_exists.mp h j)
  choose g hmem hout using hex
  have H : Tendsto g atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    apply e.lim
    intro x
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [(radLim r).eventually (Iio_mem_nhds he)] with j hj
    change dist ((g j).val x) x < ε
    rw [dist_comm]
    exact lt_of_le_of_lt (hmem j x) hj
  obtain ⟨j, hj⟩ := (H.eventually (show ∀ᶠ a in 𝓝 (1 : ambient X r), a ∈ U from hu)).exists
  exact hout j hj

theorem transitiveMoves (o : X) (h : Hyp X) (hr : 0 < r)
    (hp : IsProperMap fun f : ambient X r => f.val o) (j : ℕ) (x : X) :
    ∃ g ∈ (Subgroup.closure (moves X r j)).topologicalClosure, g.val o = x := by
  let H := Subgroup.closure (moves X r j)
  let ev : ambient X r → X := fun f => f.val o
  have hc : IsClosed (ev '' (H.topologicalClosure : Set (ambient X r))) :=
    hp.isClosedMap _ H.isClosed_topologicalClosure
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hd
  obtain ⟨f, hf, hfx⟩ := h _ δ (radPos hr j) hd o x
  have hm : f ∈ H.map (ambient X r).subtype := by
    unfold H
    rw [MonoidHom.map_closure, moveImage hr]
    exact Subgroup.closure_mono (fun ⦃a⦄ ha z => (ha z).le) hf
  obtain ⟨a, ha, rfl⟩ := hm
  exact ⟨ev a, ⟨a, H.le_topologicalClosure ha, rfl⟩, by rw [dist_comm]; exact hfx⟩

theorem transitiveCore (o : X) (h : Hyp X) (hr : 0 < r)
    (hp : IsProperMap fun f : ambient X r => f.val o) (x : X) :
    ∃ g ∈ coreGroup (moves X r), g.val o = x := by
  let H := fun j => (Subgroup.closure (moves X r j)).topologicalClosure
  let D := (fun f : ambient X r => f.val o) ⁻¹' {x}
  have hc : IsCompact D := hp.isCompact_preimage isCompact_singleton
  have hcl : IsClosed D := isClosed_singleton.preimage hp.continuous
  let A := fun j => D ∩ (H j : Set (ambient X r))
  have hd : ∀ j, A (j + 1) ⊆ A j := by
    intro j a ha
    refine ⟨ha.1, Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_) ha.2⟩
    intro g hg z
    exact (hg z).trans (radAnti hr (Nat.le_succ j))
  have hn : ∀ j, (A j).Nonempty := by
    intro j
    obtain ⟨g, hg, he⟩ := transitiveMoves o h hr hp j x
    exact ⟨g, he, hg⟩
  have hh : ∀ j, IsClosed (H j : Set (ambient X r)) :=
    fun j => (Subgroup.closure _).isClosed_topologicalClosure
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hd hn (hc.inter_right (hh 0)) (fun j => hcl.inter (hh j))
  exact ⟨g, Subgroup.mem_iInf.mpr (fun j => (mem_iInter.mp hg j).2),
    (mem_iInter.mp hg 0).1⟩

theorem data (o : X) (h : Hyp X) (hr : 0 < r) (hc : ∀ x : X, IsCompact (closedBall x (2 * r)))
    (e : Evaluation X) (hp : IsProperMap fun f : ambient X r => f.val o) :
    ActionData o (ambient X r).subtype (moves X r) where
  proper := hp
  generators := ⟨movesCompact hr hc e hp,
    fun s hs g => conjDisp s.val hs g.val, denseMoves hr⟩
  symmetric := fun _ s hs => invDisp s.val hs
  invariant := fun _ s hs g => conjDisp s.val hs g.val
  small := smallMoves e
  transitive := transitiveCore o h hr hp

end Motion

theorem buildAction [LocallyCompactSpace X] (o : X) (h : Hyp X) :
    ∃ (L : Type) (_ : Group L) (_ : TopologicalSpace L) (_ : IsTopologicalGroup L)
      (_ : T2Space L) (_ : LocallyCompactSpace L) (_ : SecondCountableTopology L)
      (a : L →* (X ≃ᵢ X)) (S : ℕ → Set L), ActionData o a S := by
  obtain ⟨r, hr, hc⟩ := Motion.compactBalls o h
  letI : SigmaCompactSpace X := Motion.sigma o h hr hc
  letI : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
  letI : Nonempty X := ⟨o⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let p : (X ≃ᵢ X) → ℕ → X := fun f n => f (d n)
  letI : TopologicalSpace (X ≃ᵢ X) := TopologicalSpace.induced p inferInstance
  have hi := Topology.IsInducing.induced p
  have he : Topology.IsEmbedding p := ⟨hi, fun f g heq =>
    IsometryEquiv.ext (congrFun (hd.equalizer f.continuous g.continuous heq))⟩
  letI : T2Space (X ≃ᵢ X) := he.t2Space
  letI : SecondCountableTopology (X ≃ᵢ X) := he.secondCountableTopology
  have e := Motion.evalDense hd hi
  letI : IsTopologicalGroup (X ≃ᵢ X) := Motion.evalGroup e
  let H := Motion.ambient X r
  have hp : IsProperMap fun f : H => f.val o :=
    Motion.properMoves (Motion.properEval o h hr hc e)
  have hl : LocallyCompactSpace H := by
    apply (hp.isCompact_preimage (hc o)).locallyCompactSpace_of_mem_nhds_of_group (x := 1)
    exact hp.continuous.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds o (by positivity))
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hl,
    Topology.IsEmbedding.subtypeVal.secondCountableTopology, H.subtype, Motion.moves X r,
    Motion.data o h hr hc e hp⟩

namespace Lifting

abbrev Torus := AddCircle (1 : ℝ)

theorem detect (sep : Separates) {K : Type} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (x : K) (hx : x ≠ 1) :
    ∃ χ : K → Torus, Continuous χ ∧ (∀ a b, χ (a * b) = χ a + χ b) ∧ χ x ≠ 0 := by
  obtain ⟨n, ρ, hρ, hcont, hscalar⟩ := sep K x hx
  have hs : ∀ a, ∃ z : ℂ, ∀ v, ρ a v = z • v := by
    intro a
    apply hscalar (ρ a).toLinearEquiv.toLinearMap
    intro b v
    change (ρ a * ρ b) v = (ρ b * ρ a) v
    rw [← map_mul, ← map_mul, mul_comm a b]
  choose z hz using hs
  have hv : ∃ v : V n, v ≠ 0 := by
    by_contra! h
    exact hρ (LinearIsometryEquiv.ext fun v => (h _).trans (h _).symm)
  obtain ⟨v, hv⟩ := hv
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (PiLp.ext h)
  obtain ⟨i, hi⟩ := hi
  have hnorm : ∀ a, ‖z a‖ = 1 := by
    intro a
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [one_mul, ← norm_smul, ← hz, (ρ a).norm_map]
  have hzc : Continuous z := by
    have eq : z = fun a => (ρ a v) i / v i := by
      funext a
      rw [hz, PiLp.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
    rw [eq]
    exact (show Continuous fun a => (ρ a v) i by fun_prop).div_const _
  have hmul : ∀ a b, z (a * b) = z a * z b := by
    intro a b
    apply (smul_left_inj hv).mp
    rw [mul_smul, ← hz, ← hz, ← hz, map_mul]
    rfl
  have hne : z x ≠ 1 := by
    intro h
    apply hρ
    exact LinearIsometryEquiv.ext fun u => by rw [hz, h, one_smul]; rfl
  let c : K → Circle := fun a => ⟨z a, mem_sphere_zero_iff_norm.mpr (hnorm a)⟩
  have cc : Continuous c := hzc.subtype_mk _
  let e : Torus ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he : ∀ a, (e.symm (c a)).toCircle = c a := by
    intro a
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact e.apply_symm_apply _
  refine ⟨fun a => e.symm (c a), e.symm.continuous.comp cc, ?_, ?_⟩
  · intro a b
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_add, he, he, he]
    exact Circle.ext (hmul a b)
  · intro h
    apply hne
    change e.symm (c x) = 0 at h
    have ht := he x
    rw [h, AddCircle.toCircle_zero] at ht
    exact congrArg (fun u : Circle => (u : ℂ)) ht.symm

theorem fullCircle (S : AddSubgroup Torus) (hc : IsCompact (S : Set Torus))
    (hne : ∃ x ∈ S, x ≠ 0)
    (hd : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ S, ∃ y ∈ S, n • y = x) : ∀ x, x ∈ S := by
  have h : Dense (S : Set Torus) := by
    apply AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr
    intro a ha he
    obtain ⟨x, hx, hne⟩ := hne
    obtain ⟨y, hy, rfl⟩ := hd _ ha x hx
    rw [he, AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨m, rfl⟩ := hy
    exact hne (by rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero])
  exact fun x => hc.isClosed.closure_subset (h x)

end Lifting

namespace Lifting

variable [T2Space G] {p : G → ℝ}

def Mini (p : G → ℝ) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → (∀ t, ∃ x ∈ H, p x = t) → ∀ x : G, x ∈ H

theorem thin (hp : IsProperMap p) (hs : Function.Surjective p) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧ Function.Surjective (fun x : H => p x.val) ∧
      Mini (fun x : H => p x.val) := by
  let S : Set (Subgroup G) := {H | IsClosed (H : Set G) ∧ ∀ t, ∃ x ∈ H, p x = t}
  have ht : (⊤ : Subgroup G) ∈ S := by
    refine ⟨isClosed_univ, ?_⟩
    intro t
    obtain ⟨x,hx⟩ := hs t
    exact ⟨x, Subgroup.mem_top _, hx⟩
  have hZ : ∀ c ⊆ S, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, u ≤ z := by
    intro c hc hchain y hy
    letI : Nonempty c := ⟨⟨y, hy⟩⟩
    refine ⟨sInf c, ⟨?_, ?_⟩, fun z hz => sInf_le hz⟩
    · rw [Subgroup.coe_sInf]
      exact isClosed_iInter fun H => isClosed_iInter fun hH => (hc hH).1
    · intro t
      let D := p ⁻¹' {t}
      have hd : IsCompact D := hp.isCompact_preimage isCompact_singleton
      let A : c → Set G := fun H => D ∩ (H.val : Set G)
      have hd' : Directed (· ⊇ ·) A := by
        intro a b
        rcases hchain.total a.property b.property with hab | hba
        · exact ⟨b, fun ⦃_⦄ h => ⟨h.1, hab h.2⟩, Subset.rfl⟩
        · exact ⟨a, Subset.rfl, fun ⦃_⦄ h => ⟨h.1, hba h.2⟩⟩
      have hn : ∀ i, (A i).Nonempty := by
        intro i
        obtain ⟨x,hx,he⟩ := (hc i.property).2 t
        exact ⟨x, he, hx⟩
      have hk : ∀ i, IsCompact (A i) := fun i => hd.inter_right (hc i.property).1
      obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        A hd' hn hk (fun i => (hk i).isClosed)
      exact ⟨x, Subgroup.mem_sInf.mpr fun H hH => (mem_iInter.mp hx ⟨H,hH⟩).2,
        (mem_iInter.mp hx ⟨y, hy⟩).1⟩
  have hex : ∃ H : Subgroup G, H ∈ S ∧ ∀ K ∈ S, K ≤ H → H ≤ K := by
    obtain ⟨H, _, hH, hm⟩ := @zorn_le_nonempty₀ (Subgroup G)ᵒᵈ _ S hZ (⊤ : Subgroup G) ht
    exact ⟨H, hH, fun _ hk => hm hk⟩
  obtain ⟨H,hH,hm⟩ := hex
  refine ⟨H, hH.1, ?_, ?_⟩
  · intro t
    obtain ⟨x,hx,he⟩ := hH.2 t
    exact ⟨⟨x,hx⟩, he⟩
  · intro K hk hsur x
    have hK : K.map H.subtype ∈ S := by
      refine ⟨hH.1.isClosedEmbedding_subtypeVal.isClosedMap _ hk, ?_⟩
      intro t
      obtain ⟨a, ha, he⟩ := hsur t
      exact ⟨a.val, ⟨a, ha, rfl⟩, he⟩
    have hle : K.map H.subtype ≤ H := by
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have hl : H ≤ K.map H.subtype := hm _ hK hle
    obtain ⟨a, ha, he⟩ := hl x.property
    exact (Subtype.ext he : a = x) ▸ ha

section

variable {A : Type} [AddCommGroup A] {q : G → A}

theorem unit (ha : ∀ x y, q (x * y) = q x + q y) : q 1 = 0 := by
  apply add_left_cancel (a := q 1)
  rw [← ha, one_mul, add_zero]

theorem inverse (ha : ∀ x y, q (x * y) = q x + q y) (x : G) : q x⁻¹ = -q x := by
  apply add_left_cancel (a := q x)
  rw [← ha, mul_inv_cancel, unit ha, add_neg_cancel]

theorem powers (ha : ∀ x y, q (x * y) = q x + q y) (x : G) (n : ℕ) :
    q (x ^ n) = n • q x := by
  induction n with
  | zero => rw [pow_zero, zero_smul, unit ha]
  | succ n ih => rw [pow_succ, ha, ih, succ_nsmul]

end

theorem ints (ha : ∀ x y, p (x * y) = p x + p y) (x : G) (m : ℤ) :
    p (x ^ m) = (m : ℝ) * p x := by
  let f : G →* Multiplicative ℝ :=
    { toFun := fun y => Multiplicative.ofAdd (p y)
      map_one' := congrArg Multiplicative.ofAdd (unit ha)
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (ha a b) }
  change (f (x ^ m)).toAdd = _
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
  rfl

theorem approximate (t : ℝ) :
    Tendsto (fun j : ℕ => (⌊t * ((j : ℝ) + 1)⌋ : ℝ) * (1 / ((j : ℝ) + 1)))
      (hyperfilter ℕ) (𝓝 t) := by
  apply Tendsto.mono_left _ Nat.hyperfilter_le_atTop
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (Iio_mem_nhds he)] with j hj
  have h : 0 < (j : ℝ) + 1 := by positivity
  rw [Real.dist_eq, abs_sub_comm, ← mul_div_assoc, mul_one]
  generalize (j : ℝ) + 1 = a at *
  have hh : 1 / a < ε := hj
  have hf := Int.floor_le (t * a)
  have hg := Int.lt_floor_add_one (t * a)
  have eq : t - (⌊t * a⌋ : ℝ) / a = (t * a - ⌊t * a⌋) / a := by
    rw [sub_div, mul_div_cancel_right₀ _ h.ne']
  rw [eq, abs_div, abs_of_pos h, abs_of_nonneg (sub_nonneg.mpr hf)]
  exact lt_trans (div_lt_div_of_pos_right (by linarith) h) hh

theorem commuteLifts (hp : IsProperMap p) (hs : Function.Surjective p)
    (ha : ∀ x y, p (x * y) = p x + p y) :
    ∃ s : ℝ → G, (∀ t, p (s t) = t) ∧ ∀ t u, s t * s u = s u * s t := by
  choose b hb using fun j : ℕ => hs (1 / ((j : ℝ) + 1))
  let f := fun (t : ℝ) (j : ℕ) => b j ^ ⌊t * ((j : ℝ) + 1)⌋
  have hex : ∀ t, ∃ x, p x = t ∧ Tendsto (f t) (hyperfilter ℕ) (𝓝 x) := by
    intro t
    have ht : Tendsto (p ∘ f t) (hyperfilter ℕ) (𝓝 t) := by
      simp only [Function.comp_def, f, ints ha, hb]
      exact approximate t
    exact hp.ultrafilter_le_nhds_of_tendsto (𝒰 := (hyperfilter ℕ).map (f t)) ht
  choose s h1 h2 using hex
  refine ⟨s, h1, ?_⟩
  intro t u
  apply tendsto_nhds_unique ((h2 t).mul (h2 u))
  have he : (fun j => f t j * f u j) = fun j => f u j * f t j :=
    funext fun j => zpow_mul_comm _ _ _
  rw [he]
  exact (h2 u).mul (h2 t)

theorem commutes (hp : IsProperMap p) (hs : Function.Surjective p)
    (ha : ∀ x y, p (x * y) = p x + p y) (hm : Mini p) : ∀ a b : G, a * b = b * a := by
  obtain ⟨s, he, hc⟩ := commuteLifts hp hs ha
  have H : ∀ a, a ∈ Subgroup.centralizer (range s) := by
    refine hm _ (Set.isClosed_centralizer _) ?_
    intro t
    refine ⟨s t, Subgroup.mem_centralizer_iff.mpr ?_, he t⟩
    rintro _ ⟨u,rfl⟩
    exact hc u t
  intro a b
  have h : b ∈ Subgroup.centralizer ({a} : Set G) := by
    refine hm _ (Set.isClosed_centralizer _) ?_ b
    intro t
    refine ⟨s t, Subgroup.mem_centralizer_iff.mpr ?_, he t⟩
    intro y hy
    have hy' : y = a := hy
    subst y
    exact (Subgroup.mem_centralizer_iff.mp (H a) _ (mem_range_self t)).symm
  exact Subgroup.mem_centralizer_iff.mp h _ rfl

end Lifting

namespace Lifting

variable {B : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [T2Space B] {p : B → ℝ}

theorem roots (hp : IsProperMap p) (hs : Function.Surjective p)
    (ha : ∀ x y, p (x * y) = p x + p y) (hm : Mini p) (n : ℕ) (hn : n ≠ 0) (x : B) :
    ∃ y : B, y ^ n = x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have he : (fun y : B => p y / n) ∘ (fun y : B => y ^ n) = p := by
    funext a
    simp only [Function.comp_apply, powers ha, nsmul_eq_mul, mul_div_cancel_left₀ _ hn']
  have hpow : IsProperMap fun y : B => y ^ n :=
    isProperMap_of_comp_of_t2 (by fun_prop) (hp.continuous.div_const (n : ℝ)) (by rw [he]; exact hp)
  have hcl : IsClosed ((powMonoidHom (α := B) n).range : Set B) := by
    rw [MonoidHom.coe_range]
    exact hpow.isClosedMap.isClosed_range
  refine hm _ hcl ?_ x
  intro t
  obtain ⟨a, ha'⟩ := hs (t / n)
  refine ⟨a ^ n, ⟨a, rfl⟩, ?_⟩
  rw [powers ha, nsmul_eq_mul, ha', mul_div_cancel₀ _ hn']

theorem cyclicCompact (hp : IsProperMap p) (ha : ∀ x y, p (x * y) = p x + p y)
    (b : B) (hb : p b = 1) : CompactSpace (B ⧸ Subgroup.zpowers b) := by
  let f := QuotientGroup.mk' (Subgroup.zpowers b)
  have hf : Continuous f := QuotientGroup.continuous_mk
  have hi := (hp.isCompact_preimage (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image hf
  apply isCompact_univ_iff.mp
  refine hi.of_isClosed_subset isClosed_univ ?_
  intro q _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  let m := ⌊p a⌋
  refine ⟨a * (b ^ m)⁻¹, ?_, ?_⟩
  · change p (a * (b ^ m)⁻¹) ∈ Icc (0 : ℝ) 1
    rw [ha, inverse ha, ints ha, hb, mul_one, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · have h : f (b ^ m) = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem_zpowers _ _)
    rw [map_mul, map_inv, h, inv_one, mul_one]
    rfl

theorem characterOnKernel (sep : Separates) (hp : IsProperMap p) (hs : Function.Surjective p)
    (ha : ∀ x y, p (x * y) = p x + p y) (x : B) (hx : p x = 0) (hne : x ≠ 1) :
    ∃ χ : B → Torus, Continuous χ ∧ (∀ a b, χ (a * b) = χ a + χ b) ∧ χ x ≠ 0 := by
  obtain ⟨b, hb⟩ := hs 1
  have hpow : IsProperMap fun m : ℤ => b ^ m := by
    apply isProperMap_of_comp_of_t2 (continuous_of_discreteTopology) hp.continuous
    have he : p ∘ (fun m : ℤ => b ^ m) = fun m : ℤ => (m : ℝ) := by
      funext m
      simp [ints ha, hb]
    rw [he]
    exact Int.isClosedEmbedding_coe_real.isProperMap
  letI : IsClosed (Subgroup.zpowers b : Set B) := hpow.isClosedMap.isClosed_range
  letI := cyclicCompact hp ha b hb
  let f := QuotientGroup.mk' (Subgroup.zpowers b)
  have hx' : f x ≠ 1 := by
    intro h
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff x).mp h)
    rw [ints ha, hb, mul_one] at hx
    have hm : m = 0 := by exact_mod_cast hx
    exact hne (by rw [hm, zpow_zero])
  obtain ⟨χ, hc, hχ, hne'⟩ := detect sep _ hx'
  exact ⟨χ ∘ f, hc.comp QuotientGroup.continuous_mk,
    fun a b => by simp only [Function.comp_apply, map_mul, hχ], hne'⟩

theorem trivialKernel (sep : Separates) (hp : IsProperMap p) (hs : Function.Surjective p)
    (ha : ∀ x y, p (x * y) = p x + p y) (hm : Mini p) (x : B) (hx : p x = 0) :
    x = 1 := by
  by_contra hne
  obtain ⟨χ, hc, hχ, hχx⟩ := characterOnKernel sep hp hs ha x hx hne
  let S : AddSubgroup Torus := {
    carrier := χ '' (p ⁻¹' {0})
    zero_mem' := ⟨1, unit ha, unit hχ⟩
    add_mem' := by
      rintro _ _ ⟨a,ha',rfl⟩ ⟨b,hb',rfl⟩
      change p a = 0 at ha'
      change p b = 0 at hb'
      exact ⟨a * b, show p (a * b) = 0 by rw [ha, ha', hb', add_zero], hχ _ _⟩
    neg_mem' := by
      rintro _ ⟨a, ha', rfl⟩
      change p a = 0 at ha'
      exact ⟨a⁻¹, show p a⁻¹ = 0 by rw [inverse ha, ha', neg_zero], inverse hχ a⟩ }
  have hS : ∀ t, t ∈ S := by
    refine fullCircle S ((hp.isCompact_preimage isCompact_singleton).image hc)
      ⟨χ x, ⟨x, hx, rfl⟩, hχx⟩ ?_
    rintro n hn _ ⟨a, ha', rfl⟩
    change p a = 0 at ha'
    obtain ⟨b, rfl⟩ := roots hp hs ha hm n hn a
    rw [powers ha, nsmul_eq_mul] at ha'
    have hb := (mul_eq_zero.mp ha').resolve_left (by exact_mod_cast hn)
    exact ⟨χ b, ⟨b, hb, rfl⟩, (powers hχ b n).symm⟩
  let L : Subgroup B := {
    carrier := χ ⁻¹' {0}
    one_mem' := unit hχ
    mul_mem' := by
      intro a b h1 h2
      change χ a = 0 at h1
      change χ b = 0 at h2
      exact show χ (a * b) = 0 by rw [hχ, h1, h2, add_zero]
    inv_mem' := by
      intro a h1
      change χ a = 0 at h1
      exact show χ a⁻¹ = 0 by rw [inverse hχ, h1, neg_zero] }
  apply hχx
  refine hm L (isClosed_singleton.preimage hc) ?_ x
  intro t
  obtain ⟨a, ha'⟩ := hs t
  obtain ⟨b, hb, he⟩ := hS (-χ a)
  change p b = 0 at hb
  exact ⟨a * b, show χ (a * b) = 0 by rw [hχ, he, add_neg_cancel],
    by rw [ha, ha', hb, add_zero]⟩

theorem sectionOfMini (sep : Separates) [T2Space G] {q : G → ℝ}
    (hp : IsProperMap q) (hs : Function.Surjective q)
    (ha : ∀ x y, q (x * y) = q x + q y) (hm : Mini q) :
    ∃ s : ℝ → G, Continuous s ∧ (∀ u v, s (u + v) = s u * s v) ∧ ∀ u, q (s u) = u := by
  letI : CommGroup G := { ‹Group G› with mul_comm := commutes hp hs ha hm }
  have hi : Function.Injective q := by
    intro a b hab
    apply eq_of_mul_inv_eq_one
    exact trivialKernel sep hp hs ha hm _ (by rw [ha, inverse ha, hab, add_neg_cancel])
  choose s he using fun t => hs t
  refine ⟨s, ?_, fun u v => hi (by rw [he, ha, he, he]), he⟩
  apply (hp.isClosedMap.isQuotientMap hp.continuous hs).continuous_iff.mpr
  have h : s ∘ q = id := funext fun x => hi (he (q x))
  rw [h]
  exact continuous_id

end Lifting

theorem linePrinciple (sep : Separates) : LinePrinciple := by
  intro L g t tg t2 lc p hp hs ha
  obtain ⟨H,hH,hs',hm⟩ := Lifting.thin hp hs
  obtain ⟨s, hc, he, h⟩ := Lifting.sectionOfMini (G := H) (q := fun x : H => p x.val) sep (hp.comp hH.isProperMap_subtypeVal)
    hs' (fun x y => ha x.val y.val) hm
  exact ⟨fun x => (s x).val, continuous_subtype_val.comp hc,
    fun x y => congrArg Subtype.val (he x y), h⟩

namespace Coord

open scoped Pointwise

def Detects (F : Finset G) : Prop :=
  ∀ f : G → ℝ, Continuous f → (∀ a b, f (a * b) = f a + f b) →
    (∀ a ∈ F, f a = 0) → ∀ x, f x = 0

theorem stepCover [LocallyCompactSpace G] {S : Set G} (hs : IsCompact S) :
    ∃ (U : Set G) (F : Finset G), IsCompact U ∧ 1 ∈ U ∧
      ∀ u ∈ U, ∀ s ∈ S ∪ S⁻¹, ∃ a ∈ F, a⁻¹ * (u * s) ∈ U := by
  obtain ⟨U, hu, hn⟩ := exists_compact_mem_nhds (1 : G)
  let V := fun a : G => {x : G | a⁻¹ * x ∈ interior U}
  have hv : ∀ a, IsOpen (V a) := fun a =>
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hcov : U * (S ∪ S⁻¹) ⊆ ⋃ a, V a := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    change x⁻¹ * x ∈ interior U
    rw [inv_mul_cancel]
    exact mem_interior_iff_mem_nhds.mpr hn
  obtain ⟨F, hF⟩ := (hu.mul (hs.union hs.inv)).elim_finite_subcover V hv hcov
  refine ⟨U, F, hu, mem_of_mem_nhds hn, ?_⟩
  intro u hu' s hs'
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (hF (Set.mul_mem_mul hu' hs'))
  exact ⟨a, ha, interior_subset he⟩

theorem finiteTest [T2Space G] [LocallyCompactSpace G] {S : Set G} (hs : Generates S) :
    ∃ F : Finset G, Detects F := by
  obtain ⟨U,F,hu,h1,hstep⟩ := stepCover hs.1
  refine ⟨F, ?_⟩
  intro f hf ha hF x
  have step : ∀ a, f a ∈ f '' U → ∀ s ∈ S ∪ S⁻¹, f (a * s) ∈ f '' U := by
    rintro a ⟨u,hu',he⟩ s hs'
    obtain ⟨b,hb,hb'⟩ := hstep u hu' s hs'
    exact ⟨_, hb', by rw [ha, Lifting.inverse ha, hF b hb, neg_zero, zero_add, ha, ha, he]⟩
  have H : ∀ a ∈ Subgroup.closure S, f a ∈ f '' U := by
    intro a h
    exact Subgroup.closure_induction_right (p := fun x _ => f x ∈ f '' U)
      (mem_image_of_mem _ h1)
      (fun a _ s hs' hu' => step a hu' s (Or.inl hs'))
      (fun a _ s hs' hu' => step a hu' s⁻¹ (Or.inr (Set.inv_mem_inv.mpr hs'))) h
  have hall : ∀ a, f a ∈ f '' U := by
    intro a
    exact hs.2.2.induction (P := fun z => f z ∈ f '' U) H
      ((hu.image hf).isClosed.preimage hf) a
  obtain ⟨M,hm⟩ := (hu.image hf).exists_bound_of_continuousOn continuous_id.continuousOn
  apply zeroByBound (M := M)
  intro j
  have hj : ‖f (x ^ j)‖ ≤ M := hm _ (hall (x ^ j))
  rwa [Lifting.powers ha, nsmul_eq_mul, Real.norm_eq_abs] at hj

theorem minimalTest {F : Finset G} (hF : Detects F) :
    ∃ (n : ℕ) (a : Fin n → G) (f : Fin n → G → ℝ),
      (∀ i, Continuous (f i)) ∧ (∀ i x y, f i (x * y) = f i x + f i y) ∧
      (∀ i j, f i (a j) = if i = j then 1 else 0) ∧
      ∀ g : G → ℝ, Continuous g → (∀ x y, g (x * y) = g x + g y) →
        (∀ i, g (a i) = 0) → ∀ x, g x = 0 := by
  classical
  let L := F.powerset.filter Detects
  have hl : F ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hF⟩
  obtain ⟨D,hD,hmin⟩ := L.exists_min_image Finset.card ⟨F, hl⟩
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hD
  have hE : ∀ a : D, ¬ Detects (D.erase a.val) := by
    intro a ha
    have h : D.erase a.val ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hd)), ha⟩
    exact (Finset.card_erase_lt_of_mem a.property).not_ge (hmin _ h)
  have he : ∀ a : D, ∃ f : G → ℝ, Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
      ∀ b : D, f b.val = if a = b then 1 else 0 := by
    intro a
    have h := hE a
    unfold Detects at h
    push Not at h
    obtain ⟨f,hf,ha,hz,x,hx⟩ := h
    have hne : f a.val ≠ 0 := by
      intro he
      apply hx
      refine hd' f hf ha ?_ x
      intro b hb
      by_cases hba : b = a.val
      · exact hba.symm ▸ he
      · exact hz b (Finset.mem_erase.mpr ⟨hba,hb⟩)
    refine ⟨fun x => f x / f a.val, hf.div_const _, fun x y => by simp only [ha, add_div], ?_⟩
    intro b
    split
    · next hab => subst b; exact div_self hne
    · next hab =>
      have hne' : b.val ≠ a.val := fun h => hab (Subtype.ext h.symm)
      simp only [hz _ (Finset.mem_erase.mpr ⟨hne', b.property⟩), zero_div]
  choose f hf ha hδ using he
  let e := D.equivFin.symm
  refine ⟨D.card, fun i => (e i).val, fun i => f (e i), fun i => hf _, fun i => ha _, ?_, ?_⟩
  · intro i j
    simp only [hδ, e.injective.eq_iff]
  · intro g hg ha' hz
    apply hd' g hg ha'
    intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    simpa only [hi] using hz i

end Coord

namespace Coord

open scoped Pointwise

variable [LocallyCompactSpace G]

theorem coverQuotient (H : Subgroup G) {K : Set (G ⧸ H)} (hk : IsCompact K) :
    ∃ B : Set G, IsCompact B ∧ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' K ⊆ B * (H : Set G) := by
  let q : G → G ⧸ H := QuotientGroup.mk
  choose U hu hn using fun x : G => exists_compact_mem_nhds x
  let V := fun x : G => q '' interior (U x)
  have hv : ∀ x, IsOpen (V x) := fun x => QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcov : K ⊆ ⋃ x, V x := by
    intro y _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hn x), rfl⟩
  obtain ⟨F,hF⟩ := hk.elim_finite_subcover V hv hcov
  let B := ⋃ i ∈ F, U i
  refine ⟨B, F.isCompact_biUnion (fun i _ => hu i), ?_⟩
  rw [← QuotientGroup.preimage_image_mk_eq_mul]
  intro x hx
  obtain ⟨y,hy,z,hz,he⟩ := mem_iUnion₂.mp (hF hx)
  exact ⟨z,mem_iUnion₂.mpr ⟨y,hy,interior_subset hz⟩,he⟩

theorem quotientProper (H : Subgroup G) [H.Normal] (hc : IsCompact (H : Set G)) [T2Space G] :
    IsProperMap (QuotientGroup.mk : G → G ⧸ H) := by
  letI : IsClosed (H : Set G) := hc.isClosed
  refine isProperMap_iff_isCompact_preimage.mpr ⟨QuotientGroup.continuous_mk, ?_⟩
  intro K hk
  obtain ⟨B,hb,h⟩ := coverQuotient H hk
  exact (hb.mul hc).of_isClosed_subset (hk.isClosed.preimage QuotientGroup.continuous_mk) h

theorem quotientGen {S : Set G} (hs : Generates S) (H : Subgroup G) [H.Normal] :
    Generates (QuotientGroup.mk' H '' S) := by
  let f := QuotientGroup.mk' H
  have hf : Continuous f := QuotientGroup.continuous_mk
  have hs' : Function.Surjective f := QuotientGroup.mk_surjective
  refine ⟨hs.1.image hf, ?_, ?_⟩
  · rintro _ ⟨s,h,rfl⟩ g
    obtain ⟨a,rfl⟩ := hs' g
    exact ⟨_, hs.2.1 s h a, by rw [map_mul, map_mul, map_inv]⟩
  · rw [← MonoidHom.map_closure, Subgroup.coe_map]
    exact hs'.denseRange.dense_image hf hs.2.2

theorem moduloProper {n : ℕ} [T2Space G] (H : Subgroup G) [CompactSpace (G ⧸ H)]
    (p : G → E n) (hp : Continuous p) (ha : ∀ x y, p (x * y) = p x + p y)
    (h : ∀ K : Set (E n), IsCompact K → IsCompact ((H : Set G) ∩ p ⁻¹' K)) : IsProperMap p := by
  obtain ⟨B,hb,he⟩ := coverQuotient H (isCompact_univ (X := G ⧸ H))
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hp, ?_⟩
  intro K hk
  have hd := (hk.prod hb).image (show Continuous (fun z : E n × G => z.1 - p z.2) from
    continuous_fst.sub (hp.comp continuous_snd))
  apply (hb.mul (h _ hd)).of_isClosed_subset (hk.isClosed.preimage hp)
  intro x hx
  have he' : x ∈ B * (H : Set G) := he (mem_univ _)
  obtain ⟨b,hb',a,ha',rfl⟩ := Set.mem_mul.mp he'
  refine Set.mem_mul.mpr ⟨b,hb',a,⟨ha',?_⟩,rfl⟩
  exact ⟨(p (b * a),b),⟨hx,hb'⟩, by simp [ha]⟩

end Coord

namespace Coord

variable {B : Type} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B] {n : ℕ}

def grid (a : Fin n → B) (m : Fin n → ℤ) := ∏ i, (a i) ^ m i

theorem gridMul (a : Fin n → B) (m k : Fin n → ℤ) :
    grid a (m + k) = grid a m * grid a k := by
  simp only [grid, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

def lattice (a : Fin n → B) : Subgroup B where
  carrier := range (grid a)
  one_mem' := ⟨0, by simp [grid]⟩
  mul_mem' := by
    rintro _ _ ⟨m,rfl⟩ ⟨k,rfl⟩
    exact ⟨m + k, gridMul a m k⟩
  inv_mem' := by
    rintro _ ⟨m,rfl⟩
    refine ⟨-m, ?_⟩
    apply mul_left_cancel (a := grid a m)
    rw [← gridMul, add_neg_cancel, mul_inv_cancel]
    simp [grid]

theorem inLattice (a : Fin n → B) (j : Fin n) : a j ∈ lattice a := by
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  unfold grid
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ hij
    simp [hij]

theorem gridValue (a : Fin n → B) (f : B → ℝ) (ha : ∀ x y, f (x * y) = f x + f y)
    (i : Fin n) (hi : ∀ j, f (a j) = if i = j then 1 else 0) (m : Fin n → ℤ) :
    f (grid a m) = (m i : ℝ) := by
  have h : ∀ F : Finset (Fin n), f (∏ j ∈ F, a j ^ m j) =
      ∑ j ∈ F, (m j : ℝ) * f (a j) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [Lifting.unit ha]
    | @insert b F hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ha, ih, Lifting.ints ha]
  unfold grid
  rw [h, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [hi]
  · intro j _ hji
    simp [hi, Ne.symm hji]

theorem properComposite (a : Fin n → B) (p : B → E n) (hp : Continuous p)
    (he : ∀ m i, p (grid a m) i = (m i : ℝ)) : IsProperMap (p ∘ grid a) := by
  have hg : Continuous (grid a) := continuous_of_discreteTopology
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hp.comp hg, ?_⟩
  intro K hk
  let D := fun i : Fin n => (fun z : ℤ => (z : ℝ)) ⁻¹' ((fun v : E n => v i) '' K)
  have hd : ∀ i, IsCompact (D i) := fun i =>
    Int.isClosedEmbedding_coe_real.isCompact_preimage (hk.image (by fun_prop))
  apply (isCompact_univ_pi hd).of_isClosed_subset (hk.isClosed.preimage (hp.comp hg))
  intro m hm i _
  exact ⟨p (grid a m), hm, he m i⟩

theorem properGrid (a : Fin n → B) (p : B → E n) (hp : Continuous p)
    (he : ∀ m i, p (grid a m) i = (m i : ℝ)) : IsProperMap (grid a) := by
  exact isProperMap_of_comp_of_t2 continuous_of_discreteTopology hp
    (properComposite a p hp he)

theorem properOn (a : Fin n → B) (p : B → E n) (hp : Continuous p)
    (he : ∀ m i, p (grid a m) i = (m i : ℝ)) (K : Set (E n)) (hk : IsCompact K) :
    IsCompact ((lattice a : Set B) ∩ p ⁻¹' K) := by
  have h := properGrid a p hp he
  have hcp := properComposite a p hp he
  apply ((hcp.isCompact_preimage hk).image h.continuous).of_isClosed_subset
    (h.isClosedMap.isClosed_range.inter (hk.isClosed.preimage hp))
  rintro _ ⟨⟨m,rfl⟩,hm⟩
  exact ⟨m,hm,rfl⟩

theorem compactMod (pr : CharacterPrinciple) {S : Set B} (hs : Generates S)
    (a : Fin n → B) (hc : IsClosed (lattice a : Set B))
    (h : ∀ g : B → ℝ, Continuous g → (∀ x y, g (x * y) = g x + g y) →
        (∀ i, g (a i) = 0) → ∀ x, g x = 0) :
    CompactSpace (B ⧸ lattice a) := by
  letI := hc
  by_contra hn
  obtain ⟨g,hg,ha,q,hq⟩ := pr _ _ (quotientGen hs (lattice a)) hn
  let f := QuotientGroup.mk' (lattice a)
  have h' := h (g ∘ f) (hg.comp QuotientGroup.continuous_mk)
    (fun x y => by simp only [Function.comp_apply, map_mul, ha])
    (fun i => by
      have he : f (a i) = 1 := (QuotientGroup.eq_one_iff _).mpr (inLattice a i)
      rw [Function.comp_apply, he, Lifting.unit ha])
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  exact hq (h' x)

theorem abelianCoords (pr : CharacterPrinciple) {S : Set B} (hs : Generates S) :
    ∃ (n : ℕ) (p : B → E n), IsProperMap p ∧
      (∀ x y, p (x * y) = p x + p y) ∧ Submodule.span ℝ (range p) = ⊤ := by
  obtain ⟨F,hF⟩ := finiteTest hs
  obtain ⟨n,a,f,hf,ha,hδ,h⟩ := minimalTest hF
  let p : B → E n := fun x => WithLp.toLp 2 (fun i => f i x)
  have hp : Continuous p := by
    unfold p
    fun_prop
  have he : ∀ m i, p (grid a m) i = (m i : ℝ) :=
    fun m i => gridValue a _ (ha i) i (hδ i) m
  have hm : ∀ x y, p (x * y) = p x + p y := by
    intro x y
    exact PiLp.ext (fun i => ha i x y)
  have hc : IsClosed (lattice a : Set B) :=
    (properGrid a p hp he).isClosedMap.isClosed_range
  letI := compactMod pr hs a hc h
  refine ⟨n,p,moduloProper (lattice a) p hp hm (properOn a p hp he),hm,?_⟩
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, OrthonormalBasis.coe_toBasis]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  refine ⟨a j, ?_⟩
  rw [EuclideanSpace.basisFun_apply]
  apply PiLp.ext
  intro i
  rw [EuclideanSpace.single_apply]
  exact hδ i j

end Coord

section

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

theorem coordinates (S : Set G) (hs : Generates S)
    (hc : IsCompact (closure (commutator G : Set G))) :
    ∃ (n : ℕ) (p : G → E n), IsProperMap p ∧
      (∀ x y, p (x * y) = p x + p y) ∧ Submodule.span ℝ (range p) = ⊤ := by
  let H := (commutator G).topologicalClosure
  letI : IsClosed (H : Set G) := isClosed_closure
  let f : G →* TopologicalAbelianization G := QuotientGroup.mk' H
  have hf : IsProperMap f := Coord.quotientProper H hc
  have hs' : Generates (f '' S) := Coord.quotientGen hs H
  obtain ⟨n,p,hp,ha,hb⟩ := Coord.abelianCoords characterPrinciple hs'
  refine ⟨n,p ∘ f,hp.comp hf,fun x y => by simp only [Function.comp_apply, map_mul, ha],?_⟩
  have he : range (p ∘ f) = range p := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨f a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨x,rfl⟩
  rw [he, hb]

end

namespace Spectral

open MeasureTheory InnerProductSpace Module.End
open scoped InnerProductSpace ComplexConjugate

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem intCont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure K} [IsFiniteMeasure μ] {f : K → F} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

theorem rankCompact (v : H) : IsCompactOperator (rankOne ℂ v v) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ v)

variable (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  (ρ : K →* (H ≃ₗᵢ[ℂ] H)) (v : H)

noncomputable def avg : H →L[ℂ] H := ∫ a, rankOne ℂ (ρ a v) (ρ a v) ∂μ

variable (hv : Continuous fun a => ρ a v)
include hv

theorem intRank : Integrable (fun a => rankOne ℂ (ρ a v) (ρ a v)) μ := by
  apply intCont
  exact (((ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.comp hv).clm_comp
    ((innerSL ℂ).continuous.comp hv))

theorem avgCompact : IsCompactOperator (avg μ ρ v) := by
  let S := compactOperator (RingHom.id ℂ) H H
  have hc : IsClosed (S : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  exact (S.restrictScalars ℝ).convex.integral_mem hc
    (Eventually.of_forall fun a => rankCompact (ρ a v)) (intRank μ ρ v hv)

theorem avgInner (u w : H) :
    inner ℂ u (avg μ ρ v w) = ∫ a, inner ℂ u (ρ a v) * inner ℂ (ρ a v) w ∂μ := by
  have hi : Integrable (fun a => rankOne ℂ (ρ a v) (ρ a v) w) μ := by
    apply intCont
    simp only [rankOne_apply]
    exact (hv.inner continuous_const).smul hv
  rw [avg, ContinuousLinearMap.integral_apply (intRank μ ρ v hv),
    ← integral_inner hi]
  simp only [inner_right_rankOne_apply]

theorem avgSymmetric : (avg μ ρ v).IsSymmetric := by
  intro u w
  change inner ℂ (avg μ ρ v u) w = inner ℂ u (avg μ ρ v w)
  rw [← inner_conj_symm, avgInner μ ρ v hv, avgInner μ ρ v hv, ← integral_conj]
  simp only [map_mul, inner_conj_symm, mul_comm]

theorem avgNonzero (hne : v ≠ 0) : avg μ ρ v v ≠ 0 := by
  let f := fun a => Complex.normSq (inner ℂ v (ρ a v))
  have hc : Continuous f := Complex.continuous_normSq.comp (continuous_const.inner hv)
  have h1 : f 1 ≠ 0 := by
    unfold f
    rw [map_one, Ne, Complex.normSq_eq_zero]
    exact inner_self_ne_zero.mpr hne
  have hp : 0 < ∫ a, f a ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hc (intCont hc)
      (fun _ => Complex.normSq_nonneg _) h1
  have he : inner ℂ v (avg μ ρ v v) = Complex.ofReal (∫ a, f a ∂μ) := by
    rw [avgInner μ ρ v hv, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro a
    change inner ℂ v (ρ a v) * inner ℂ (ρ a v) v = (f a : ℂ)
    rw [← inner_conj_symm (ρ a v) v]
    exact Complex.mul_conj _
  intro h
  rw [h, inner_zero_right] at he
  exact hp.ne' (by exact_mod_cast he.symm)

theorem equivariant (g : K) (u : H) : avg μ ρ v (ρ g u) = ρ g (avg μ ρ v u) := by
  rw [avg, ContinuousLinearMap.integral_apply (intRank μ ρ v hv),
    ContinuousLinearMap.integral_apply (intRank μ ρ v hv)]
  rw [← integral_mul_left_eq_self (μ := μ)
    (fun a => rankOne ℂ (ρ a v) (ρ a v) (ρ g u)) g]
  have he := (ρ g).toLinearIsometry.integral_comp_comm (μ := μ)
    (fun a => rankOne ℂ (ρ a v) (ρ a v) u)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  simp only [map_mul]
  change rankOne ℂ (ρ g (ρ a v)) (ρ g (ρ a v)) (ρ g u) =
    ρ g (rankOne ℂ (ρ a v) (ρ a v) u)
  rw [rankOne_apply, rankOne_apply, (ρ g).inner_map_map, map_smul]

omit hv in
theorem movedEigen (T : H →L[ℂ] H) (hc : IsCompactOperator T) (hs : T.IsSymmetric)
    (U : H ≃ₗᵢ[ℂ] H) (u : H) (hne : T (U u - u) ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ w ∈ eigenspace T.toLinearMap z, U w ≠ w := by
  by_contra! h
  have hh : T (U u - u) ∈ (⨆ z, eigenspace T.toLinearMap z)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro z
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    have he : T w = z • w := mem_eigenspace_iff.mp hw
    change inner ℂ w (T (U u - u)) = 0
    refine (hs w (U u - u)).symm.trans ?_
    change inner ℂ (T w) (U u - u) = 0
    rw [he]
    by_cases hz : z = 0
    · rw [hz, zero_smul, inner_zero_left]
    · have hu := U.inner_map_map w u
      rw [h z hz w hw] at hu
      rw [inner_smul_left, inner_sub_right, hu, sub_self, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hh
  exact hne hh

omit hv in
include μ in
theorem finiteMoved (hρ : ∀ u, Continuous fun a => ρ a u) (x : K) (u : H)
    (hu : ρ x u ≠ u) :
    ∃ M : Submodule ℂ H, FiniteDimensional ℂ M ∧
      (∀ a, ∀ w ∈ M, ρ a w ∈ M) ∧ ∃ w ∈ M, ρ x w ≠ w := by
  let v := ρ x u - u
  have hc := avgCompact μ ρ v (hρ v)
  have hs := avgSymmetric μ ρ v (hρ v)
  have hn := avgNonzero μ ρ v (hρ v) (sub_ne_zero.mpr hu)
  obtain ⟨z,hz,h⟩ := movedEigen _ hc hs (ρ x) u hn
  refine ⟨_, ContinuousLinearMap.finite_dimensional_eigenspace hc z hz, ?_, h⟩
  intro a w hw
  have he : avg μ ρ v w = z • w := mem_eigenspace_iff.mp hw
  apply mem_eigenspace_iff.mpr
  change avg μ ρ v (ρ a w) = _
  rw [equivariant μ ρ v (hρ v), he, map_smul]

end Spectral

namespace Spectral

open MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsHaarMeasure]

noncomputable def shift (x : K) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ x⁻¹)

theorem shiftOne (u : Lp ℂ 2 μ) : shift μ 1 u = u := by
  change Lp.compMeasurePreserving (fun z => (1 : K)⁻¹ * z) _ u = u
  simp only [inv_one, one_mul]
  exact Lp.compMeasurePreserving_id_apply u

theorem shiftMul (x y : K) (u : Lp ℂ 2 μ) : shift μ (x * y) u = shift μ x (shift μ y u) := by
  change Lp.compMeasurePreserving (fun z => (x * y)⁻¹ * z) _ u =
    Lp.compMeasurePreserving _ (measurePreserving_mul_left μ x⁻¹)
      (Lp.compMeasurePreserving _ (measurePreserving_mul_left μ y⁻¹) u)
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp only [mul_inv_rev, mul_assoc, Function.comp_def]

noncomputable def reg : K →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun x := LinearIsometryEquiv.ofSurjective (shift μ x) fun u =>
    ⟨shift μ x⁻¹ u, by rw [← shiftMul, mul_inv_cancel, shiftOne]⟩
  map_one' := LinearIsometryEquiv.ext (shiftOne μ)
  map_mul' x y := LinearIsometryEquiv.ext (shiftMul μ x y)

theorem contReg [μ.InnerRegularCompactLTTop] (u : Lp ℂ 2 μ) :
    Continuous fun x => reg μ x u := by
  let f : K → C(K,K) := fun x => ⟨fun y => x⁻¹ * y, continuous_const.mul continuous_id⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun z : K × K => z.1⁻¹ * z.2 from continuous_fst.inv.mul continuous_snd)
  exact (continuous_const (y := u)).compMeasurePreservingLp hf
    (fun x => measurePreserving_mul_left μ x⁻¹) (by norm_num)

theorem movedReg (x : K) (hx : x ≠ 1) : ∃ u, reg μ x u ≠ u := by
  obtain ⟨b,h1,hx',_,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : K))) (isClosed_singleton (x := x))
    (by simpa using Ne.symm hx)
  let g : C(K, ℂ) := ⟨fun y => (b y : ℂ), by fun_prop⟩
  have hg : MemLp g 2 μ := ContinuousMap.memLp (μ := μ) (p := 2) ℂ g
  refine ⟨hg.toLp g, ?_⟩
  intro h
  have hm := measurePreserving_mul_left μ x⁻¹
  have ha : (fun y => g (x⁻¹ * y)) =ᵐ[μ] g :=
    ((hg.comp_measurePreserving hm).toLp_eq_toLp_iff hg).mp h
  have he := Measure.eq_of_ae_eq ha (g.continuous.comp (continuous_const.mul continuous_id))
    g.continuous
  have h0 : b x = 0 := hx' (mem_singleton x)
  have ho : b 1 = 1 := h1 (mem_singleton 1)
  have hh := congrFun he x
  simpa [g,h0,ho] using hh

end Spectral

namespace Spectral

open Module.End
open scoped InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Witness (x : K) (n : ℕ) : Prop :=
  ∃ ρ : K →* (V n ≃ₗᵢ[ℂ] V n), (∀ v, Continuous fun a => ρ a v) ∧ ∃ v, ρ x v ≠ v

theorem mulAct (ρ : K →* (H ≃ₗᵢ[ℂ] H)) (a b : K) (w : H) :
    ρ a (ρ b w) = ρ (a * b) w := by rw [map_mul]; rfl

theorem oneAct (ρ : K →* (H ≃ₗᵢ[ℂ] H)) (w : H) : ρ 1 w = w := by rw [map_one]; rfl

theorem smaller (ρ : K →* (H ≃ₗᵢ[ℂ] H)) (hρ : ∀ v, Continuous fun a => ρ a v)
    (M : Submodule ℂ H) [FiniteDimensional ℂ M] (hM : ∀ a, ∀ w ∈ M, ρ a w ∈ M)
    (x : K) (w : H) (hw : w ∈ M) (hx : ρ x w ≠ w) :
    Witness x (Module.finrank ℂ M) := by
  let R : K → M ≃ₗᵢ[ℂ] M := fun a =>
    { toFun := fun u => ⟨ρ a u.val, hM a _ u.property⟩
      invFun := fun u => ⟨ρ a⁻¹ u.val, hM a⁻¹ _ u.property⟩
      left_inv := fun u => Subtype.ext (show ρ a⁻¹ (ρ a u.val) = u.val by
        rw [mulAct, inv_mul_cancel, oneAct])
      right_inv := fun u => Subtype.ext (show ρ a (ρ a⁻¹ u.val) = u.val by
        rw [mulAct, mul_inv_cancel, oneAct])
      map_add' := fun u v => Subtype.ext (map_add (ρ a) u.val v.val)
      map_smul' := fun c u => Subtype.ext (map_smul (ρ a) c u.val)
      norm_map' := fun u => (ρ a).norm_map u.val }
  have hc : ∀ u, Continuous fun a => R a u := fun u => (hρ u.val).subtype_mk _
  have h1 : ∀ u, R 1 u = u := fun u => Subtype.ext (oneAct ρ u.val)
  have hm : ∀ a b u, R (a * b) u = R a (R b u) :=
    fun a b u => Subtype.ext (mulAct ρ a b u.val).symm
  let e : M ≃ₗᵢ[ℂ] V (Module.finrank ℂ M) := (stdOrthonormalBasis ℂ M).repr
  let r : K →* (V (Module.finrank ℂ M) ≃ₗᵢ[ℂ] V (Module.finrank ℂ M)) :=
    { toFun := fun a => (e.symm.trans (R a)).trans e
      map_one' := by
        apply LinearIsometryEquiv.ext
        intro u
        change e (R 1 (e.symm u)) = u
        rw [h1, e.apply_symm_apply]
      map_mul' := by
        intro a b
        apply LinearIsometryEquiv.ext
        intro u
        change e (R (a * b) (e.symm u)) = e (R a (e.symm (e (R b (e.symm u)))))
        rw [hm, e.symm_apply_apply] }
  let v : M := ⟨w,hw⟩
  refine ⟨r, fun u => e.continuous.comp (hc (e.symm u)), e v, ?_⟩
  change e (R x (e.symm (e v))) ≠ e v
  rw [e.symm_apply_apply]
  exact fun h => hx (congrArg Subtype.val (e.injective h))

theorem schur {x : K} {n : ℕ} (ρ : K →* (V n ≃ₗᵢ[ℂ] V n))
    (hc : ∀ v, Continuous fun a => ρ a v) (v : V n) (hv : ρ x v ≠ v)
    (hmin : ∀ m, Witness x m → n ≤ m)
    (T : V n →ₗ[ℂ] V n) (hT : ∀ a u, T (ρ a u) = ρ a (T u)) :
    ∃ z : ℂ, ∀ u, T u = z • u := by
  letI : Nontrivial (V n) := ⟨ρ x v, v, hv⟩
  obtain ⟨z,hz⟩ := exists_eigenvalue T
  let M := eigenspace T z
  have hne : M ≠ ⊥ := hasEigenvalue_iff.mp hz
  have hm : ∀ a, ∀ w ∈ M, ρ a w ∈ M := by
    intro a w hw
    apply mem_eigenspace_iff.mpr
    rw [hT, mem_eigenspace_iff.mp hw, map_smul]
  have hm' : ∀ a, ∀ w ∈ Mᗮ, ρ a w ∈ Mᗮ := by
    intro a w hw
    apply (M.mem_orthogonal _).mpr
    intro u hu
    have he := (ρ a).inner_map_map (ρ a⁻¹ u) w
    rw [mulAct, mul_inv_cancel, oneAct] at he
    exact he.trans ((M.mem_orthogonal _).mp hw _ (hm _ _ hu))
  have fixed : ∀ N : Submodule ℂ (V n), N ≠ ⊤ → (∀ a, ∀ w ∈ N, ρ a w ∈ N) →
      ∀ w ∈ N, ρ x w = w := by
    intro N hn hi w hw
    by_contra h
    have hlt := Submodule.finrank_lt hn
    have hd : Module.finrank ℂ (V n) = n := @finrank_euclideanSpace_fin ℂ _ n
    rw [hd] at hlt
    exact hlt.not_ge (hmin _ (smaller ρ hc N hi x w hw h))
  have he : M = ⊤ := by
    by_contra h
    have ho : Mᗮ ≠ ⊤ := fun eq => hne (M.orthogonal_eq_top_iff.mp eq)
    obtain ⟨a, ha, b, hb, hab⟩ := M.exists_add_mem_mem_orthogonal v
    exact hv (by rw [hab, map_add, fixed M h hm a ha, fixed Mᗮ ho hm' b hb])
  exact ⟨z, fun u => mem_eigenspace_iff.mp (show u ∈ M by rw [he]; trivial)⟩

end Spectral

open MeasureTheory in
theorem separates : Separates := by
  classical
  intro K g t tg ht hk x hx
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  obtain ⟨u, hu⟩ := Spectral.movedReg μ x hx
  obtain ⟨M,hM,hI,w,hw,hw'⟩ := Spectral.finiteMoved μ (Spectral.reg μ)
    (Spectral.contReg μ) x u hu
  letI := hM
  have hex : ∃ n, Spectral.Witness x n :=
    ⟨_, Spectral.smaller (Spectral.reg μ) (Spectral.contReg μ) M hI x w hw hw'⟩
  obtain ⟨ρ,hc,v,hv⟩ := Nat.find_spec hex
  refine ⟨_,ρ,?_,hc,Spectral.schur ρ hc v hv (fun _ h => Nat.find_min' hex h)⟩
  intro h
  exact hv (by rw [h]; rfl)

namespace Inter

open scoped commutatorElement

abbrev Op (n : ℕ) := V n ≃ₗᵢ[ℂ] V n

variable {n : ℕ} {U W : Op n} {r s : ℝ}

theorem act (P Q : Op n) (v : V n) : (P * Q) v = P (Q v) := rfl

theorem cancel (P : Op n) (v : V n) : P (P⁻¹ v) = v := P.apply_symm_apply v

theorem iso (P : Op n) (u v : V n) : dist (P u) (P v) = dist u v :=
  P.toIsometryEquiv.dist_eq _ _

def Near (U : Op n) (r : ℝ) : Prop := ∀ v, ‖v‖ = 1 → dist (U v) v ≤ r

theorem Near.mul (hu : Near U r) (hw : Near W s) : Near (U * W) (r+s) := by
  intro v hv
  rw [act]
  exact (dist_triangle _ (W v) _).trans (add_le_add (hu _ ((W.norm_map _).trans hv)) (hw v hv))

theorem Near.inv (hu : Near U r) : Near U⁻¹ r := by
  intro v hv
  rw [← iso U, cancel, dist_comm]
  exact hu _ hv

theorem Near.conj (hu : Near U r) (P : Op n) : Near (P * U * P⁻¹) r := by
  intro v hv
  have h := hu (P⁻¹ v) (((P⁻¹).norm_map v).trans hv)
  rw [← iso P, cancel] at h
  exact h

theorem Near.comm (hu : Near U r) (P : Op n) : Near ⁅U,P⁆ (r+r) := by
  simpa only [commutatorElement_def, mul_assoc] using hu.mul (hu.inv.conj P)

theorem Near.comm' (hu : Near U r) (P : Op n) : Near ⁅P,U⁆ (r+r) := by
  exact (hu.conj P).mul hu.inv

def twist (g : G) (c : Derived G) : Derived G :=
  ⟨g * c.val * g⁻¹, (inferInstance : (Derived G).Normal).conj_mem _ c.property g⟩

theorem twistMul (a b : G) (c : Derived G) : twist (a*b) c = twist a (twist b c) := by
  apply Subtype.ext
  simp [twist, mul_assoc]

theorem twistOne (c : Derived G) : twist 1 c = c := by
  apply Subtype.ext
  simp [twist]

theorem brLeft (a b c : G) :
    bracket (a*b) c = twist a (bracket b c) * bracket a c := by
  apply Subtype.ext
  exact commutatorElement_mul_left_eq_conj_mul a b c

theorem brRight (a b c : G) :
    bracket a (b*c) = bracket a b * twist b (bracket a c) := by
  apply Subtype.ext
  change ⁅a,b*c⁆ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹)
  rw [commutatorElement_mul_right_eq_mul_conj]
  simp only [mul_assoc]

def Scalar (ρ : Derived G →* Op n) : Prop :=
  ∀ T : V n →ₗ[ℂ] V n, (∀ k v, T (ρ k v) = ρ k (T v)) → ∃ z : ℂ, ∀ v, T v = z • v

def Implements (ρ : Derived G →* Op n) (a : G) (P : Op n) : Prop :=
  ∀ c : Derived G, P * ρ c * P⁻¹ = ρ (twist a c)

variable {ρ : Derived G →* Op n} {a b : G}

theorem Implements.mul (ha : Implements ρ a U) (hb : Implements ρ b W) :
    Implements ρ (a*b) (U*W) := by
  intro c
  rw [twistMul, ← ha, ← hb, mul_inv_rev]
  simp only [mul_assoc]

theorem Implements.inv (ha : Implements ρ a U) : Implements ρ a⁻¹ U⁻¹ := by
  intro c
  have h := ha (twist a⁻¹ c)
  rw [← twistMul, mul_inv_cancel, twistOne] at h
  rw [← h]
  group

theorem internal (ρ : Derived G →* Op n) (c : Derived G) : Implements ρ c.val (ρ c) := by
  intro d
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

theorem discrepancy (hρ : Scalar ρ) (ha : Implements ρ a U) (hb : Implements ρ b W) :
    ∃ z : ℂ, ∀ v, ⁅U,W⁆ v = z • ρ (bracket a b) v := by
  have hc : Implements ρ ⁅a,b⁆ ⁅U,W⁆ := ((ha.mul hb).mul ha.inv).mul hb.inv
  let R := ρ (bracket a b)
  let D := R⁻¹ * ⁅U,W⁆
  have hd : Implements ρ (1 : G) D := by
    have H := (internal ρ (bracket a b)).inv.mul hc
    change Implements ρ (⁅a,b⁆⁻¹ * ⁅a,b⁆) D at H
    rwa [inv_mul_cancel] at H
  obtain ⟨z,hz⟩ := hρ D.toLinearEquiv.toLinearMap (by
    intro k v
    have hh := hd k
    rw [twistOne] at hh
    have hh' : D * ρ k = ρ k * D := by
      exact mul_inv_eq_iff_eq_mul.mp hh
    exact congrArg (fun A : Op n => A v) hh')
  refine ⟨z, fun v => ?_⟩
  have H : D v = z • v := hz v
  have he : R * D = ⁅U,W⁆ := mul_inv_cancel_left _ _
  rw [← he, act, H, map_smul]

theorem powerError (hb : Implements ρ b W) {z : ℂ}
    (hz : ∀ v, ⁅U,W⁆ v = z • ρ (bracket a b) v) (m : ℕ) (v : V n) :
    ⁅U,W ^ m⁆ v = z ^ m • ρ (bracket a (b ^ m)) v := by
  induction m generalizing v with
  | zero =>
    have h : bracket a (b ^ 0) = 1 := Subtype.ext (by change ⁅a,b ^ 0⁆ = 1; simp)
    rw [h, map_one, pow_zero, pow_zero, one_smul]
    simp
  | succ m ih =>
    rw [pow_succ' W, pow_succ' b, pow_succ' z, commutatorElement_mul_right_eq_mul_conj,
      brRight, map_mul, ← hb, mul_smul]
    simp only [act, ih, hz, map_smul]
    rw [smul_comm]

theorem scalarOne (z : ℂ) (h : ∀ m : ℕ, ‖z ^ m - 1‖ ≤ 1 / 2) : z = 1 := by
  suffices hz : ‖z - 1‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp hz)
  apply zeroByBound (M := 1)
  intro m
  let S := ∑ i ∈ Finset.range m, z ^ i
  have he : ‖S - (m : ℂ)‖ ≤ (m : ℝ) * (1/2) := by
    have he' : S - (m : ℂ) = ∑ i ∈ Finset.range m, (z ^ i - 1) := by
      simp [S, Finset.sum_sub_distrib]
    rw [he']
    have hsum := Finset.sum_le_card_nsmul (Finset.range m) (fun i => ‖z ^ i - 1‖)
      (1/2) (fun i _ => h i)
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.card_range, nsmul_eq_mul] using hsum
  have htri := norm_sub_le S (S - (m : ℂ))
  rw [sub_sub_cancel, Complex.norm_natCast] at htri
  have hl : (m : ℝ) ≤ 2 * ‖S‖ := by linarith
  have hm : ‖S‖ * ‖z - 1‖ ≤ 1/2 := by
    rw [← norm_mul]
    unfold S
    rw [geom_sum_mul]
    exact h m
  rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ‖z - 1‖)]
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg (z - 1))).trans (by linarith)

theorem exactComm (v : V n) (hv : ‖v‖ = 1) (hρ : Scalar ρ)
    (ha : Implements ρ a U) (hb : Implements ρ b W) (hu : Near U (1/8))
    (hs : ∀ g, Near (ρ (bracket a g)) (1/4)) : ⁅U,W⁆ = ρ (bracket a b) := by
  obtain ⟨z,hz⟩ := discrepancy hρ ha hb
  have he : z = 1 := by
    apply scalarOne
    intro m
    let P := ρ (bracket a (b ^ m))
    have hP : dist (P v) v ≤ 1/4 := hs (b ^ m) v hv
    have h : dist (⁅U,W ^ m⁆ v) (P v) ≤ 1/2 := by
      refine (dist_triangle_right _ _ v).trans ?_
      linarith [hu.comm (W ^ m) v hv]
    rw [powerError hb hz, dist_eq_norm] at h
    change ‖z ^ m • P v - P v‖ ≤ 1/2 at h
    have hd : z ^ m • P v - P v = (z ^ m - 1) • P v := by rw [sub_smul, one_smul]
    rw [hd, norm_smul, P.norm_map, hv, mul_one] at h
    exact h
  exact LinearIsometryEquiv.ext fun u => by rw [hz, he, one_smul]

end Inter

namespace Inter

open MeasureTheory
open scoped commutatorElement

variable {n : ℕ} {ρ : Derived G →* Op n} {a : G}

theorem toUnit (hs : Scalar ρ) (T : V n →ₗ[ℂ] V n)
    (ht : ∀ c v, T (ρ c v) = ρ (twist a c) (T v)) (v : V n) (hv : ‖v‖ = 1)
    {δ : ℝ} (hd : δ < 1) (hT : ∀ u, ‖u‖ = 1 → dist (T u) u ≤ δ) :
    ∃ U : Op n, Implements ρ a U ∧ Near U (δ + δ) := by
  let D := (LinearMap.adjoint T).comp T
  have hD : ∀ c u, D (ρ c u) = ρ c (D u) := by
    intro c u
    apply ext_inner_left ℂ
    intro y
    obtain ⟨w, rfl⟩ := (ρ c).surjective y
    rw [(ρ c).inner_map_map]
    change inner ℂ (ρ c w) (LinearMap.adjoint T (T (ρ c u))) =
      inner ℂ w (LinearMap.adjoint T (T u))
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, ht, ht,
      (ρ (twist a c)).inner_map_map]
  obtain ⟨z,hz⟩ := hs D hD
  have he : ∀ u, ‖T u‖ ^ 2 = ‖z‖ * ‖u‖ ^ 2 := by
    intro u
    have h : inner ℂ (T u) (T u) = z * inner ℂ u u := by
      rw [← LinearMap.adjoint_inner_right]
      change inner ℂ u (D u) = _
      rw [hz, inner_smul_right]
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] using congrArg norm h
  let d := ‖T v‖
  have hdiff : |d - 1| ≤ δ := by
    have h := abs_norm_sub_norm_le (T v) v
    rw [hv, ← dist_eq_norm] at h
    exact h.trans (hT v hv)
  have hd' : 0 < d := by linarith [(abs_le.mp hdiff).1]
  have hn : ∀ u, ‖T u‖ = d * ‖u‖ := by
    intro u
    have hz' : d ^ 2 = ‖z‖ := by simpa only [hv, one_pow, mul_one] using he v
    have eq : ‖T u‖ ^ 2 = (d * ‖u‖) ^ 2 := by rw [he, mul_pow, hz']
    nlinarith [norm_nonneg (T u), mul_nonneg hd'.le (norm_nonneg u)]
  let L : V n →ₗᵢ[ℂ] V n :=
    { toLinearMap := (d : ℂ)⁻¹ • T
      norm_map' := by
        intro u
        change ‖(d : ℂ)⁻¹ • T u‖ = _
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd'.le, hn,
          inv_mul_cancel_left₀ hd'.ne'] }
  let U : Op n := LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective (f := L.toLinearMap) L.injective)
  have hu : ∀ w, U w = (d : ℂ)⁻¹ • T w := fun _ => rfl
  refine ⟨U, ?_, ?_⟩
  · intro c
    apply mul_inv_eq_iff_eq_mul.mpr
    apply LinearIsometryEquiv.ext
    intro w
    rw [act, act, hu, ht, hu, map_smul]
  · intro w hw
    apply le_trans (dist_triangle _ (T w) _)
    refine add_le_add ?_ (hT w hw)
    have he' : T w - U w = ((d - 1 : ℝ) : ℂ) • U w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      congr 1
      rw [hu, smul_inv_smul₀ (by exact_mod_cast hd'.ne' : (d : ℂ) ≠ 0)]
    rw [dist_comm, dist_eq_norm, he', norm_smul, Complex.norm_real, Real.norm_eq_abs,
      U.norm_map, hw, mul_one]
    exact hdiff

theorem contBracket : Continuous fun z : G × G => bracket z.1 z.2 := by
  unfold bracket
  apply Continuous.subtype_mk
  simp only [commutatorElement_def]
  fun_prop

theorem nearRho (hr : ∀ u, Continuous fun c => ρ c u) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ c in 𝓝 (1 : Derived G), Near (ρ c) δ := by
  have he : ∀ᶠ c in 𝓝 (1 : Derived G), ∀ u ∈ Metric.sphere (0 : V n) 1,
      dist (ρ c u) u < δ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u _
    have H : ContinuousAt (fun p : Derived G × V n => ρ p.1 p.2) (1,u) := by
      apply Metric.continuousAt_iff'.mpr
      intro ε hε
      have h := ((hr u).comp (continuous_fst (Y := V n))).continuousAt (x := (1,u))
      filter_upwards [Metric.continuousAt_iff'.mp h _ (half_pos hε),
        Metric.continuousAt_iff'.mp (continuous_snd.continuousAt (x := ((1 : Derived G),u)))
          _ (half_pos hε)] with p hp hq
      apply lt_of_le_of_lt (dist_triangle _ (ρ p.1 u) _)
      rw [iso]
      exact (add_lt_add hq hp).trans_eq (add_halves ε)
    exact (H.dist continuousAt_snd).eventually_lt continuousAt_const
      (by change dist (ρ 1 u) u < δ; rw [map_one]; simpa using hd)
  exact he.mono fun c hc v hv => (hc v (mem_sphere_zero_iff_norm.mpr hv)).le

theorem avgNear [T2Space G] [CompactSpace (Derived G)]
    (hr : ∀ u, Continuous fun c => ρ c u)
    {δ : ℝ} (h : ∀ c : Derived G, Near (ρ (bracket a c.val)) δ) :
    ∃ T : V n →ₗ[ℂ] V n, (∀ c v, T (ρ c v) = ρ (twist a c) (T v)) ∧
      ∀ u, ‖u‖ = 1 → dist (T u) u ≤ δ := by
  letI : MeasurableSpace (Derived G) := borel _
  letI : BorelSpace (Derived G) := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Derived G))
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  let R : Derived G → Op n := fun c => ρ (bracket a c.val)
  have hi : ∀ u, Integrable (fun c => R c u) μ := by
    intro u
    have H : Continuous fun c : Derived G => R c u :=
      (hr u).comp (contBracket.comp (continuous_const.prodMk continuous_subtype_val))
    exact integrableOn_univ.mp (H.continuousOn.integrableOn_compact isCompact_univ)
  let T : V n →ₗ[ℂ] V n := {
    toFun := fun v => ∫ c, R c v ∂μ
    map_add' := by intro u v; simp only [map_add, integral_add (hi u) (hi v)]
    map_smul' := by intro r u; simp only [map_smul, integral_smul, RingHom.id_apply] }
  refine ⟨T, ?_, ?_⟩
  · intro b u
    have he : ∀ c, R (b * c) * ρ b = ρ (twist a b) * R c := by
      intro c
      unfold R
      rw [← map_mul, ← map_mul]
      apply congrArg ρ
      apply Subtype.ext
      change ⁅a,b.val * c.val⁆ * b.val = (a * b.val * a⁻¹) * ⁅a,c.val⁆
      simp only [commutatorElement_def]
      group
    change (∫ c, R c (ρ b u) ∂μ) = ρ (twist a b) (∫ c, R c u ∂μ)
    rw [← integral_mul_left_eq_self (μ := μ) (fun c => R c (ρ b u)) b]
    refine Eq.trans ?_ ((ρ (twist a b)).toLinearIsometry.integral_comp_comm
      (μ := μ) (fun c => R c u))
    exact integral_congr_ae (Eventually.of_forall fun c =>
      congrArg (fun P : Op n => P u) (he c))
  · intro u hu
    have he : (∫ _c : Derived G, u ∂μ) = u := by simp
    change dist (∫ c, R c u ∂μ) u ≤ δ
    rw [dist_eq_norm, ← show (∫ c, R c u ∂μ) - (∫ _c : Derived G, u ∂μ) =
      (∫ c, R c u ∂μ) - u by rw [he], ← integral_sub (hi u) (integrable_const _)]
    apply le_trans (norm_integral_le_of_norm_le_const (C := δ) ?_) (by simp)
    exact Eventually.of_forall fun c => by rw [← dist_eq_norm]; exact h c u hu

theorem implementNear [T2Space G] [CompactSpace (Derived G)]
    (hs : Scalar ρ) (hr : ∀ u, Continuous fun c => ρ c u) (v : V n) (hv : ‖v‖ = 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ W, Implements ρ g W ∧ Near W ε := by
  let δ := min (ε/2) (1/2)
  have hp : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ g in 𝓝 (1 : G), ∀ c : Derived G, Near (ρ (bracket g c.val)) δ := by
    have h' : ∀ᶠ g in 𝓝 (1 : G), ∀ c ∈ (univ : Set (Derived G)),
        Near (ρ (bracket g c.val)) δ := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro c _
      have hh : Continuous fun p : G × Derived G => bracket p.1 p.2.val :=
        contBracket.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      have hl : Tendsto (fun p : G × Derived G => bracket p.1 p.2.val)
          (𝓝 (1,c)) (𝓝 1) := by
        have h1 : bracket 1 c.val = 1 := Subtype.ext (by change ⁅1,c.val⁆ = 1; simp)
        simpa only [h1] using hh.tendsto (1,c)
      exact hl.eventually (nearRho hr hp)
    exact h'.mono fun _ hh c => hh c (mem_univ _)
  filter_upwards [h] with g hg
  obtain ⟨T,ht,hT⟩ := avgNear hr hg
  have hd : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨W,hw,h'⟩ := toUnit hs T ht v hv hd hT
  exact ⟨W,hw,fun u hu => (h' u hu).trans (by linarith [show δ ≤ ε/2 from min_le_left _ _])⟩

end Inter

namespace Inter

open scoped commutatorElement

variable {n : ℕ} {ρ : Derived G →* Op n} {o : X}
  {a : G →* (X ≃ᵢ X)} {S : ℕ → Set G}

theorem smallBracket (d : ActionData o a S) (U : Set G) (hu : U ∈ 𝓝 1)
    (T : Set (Derived G)) (ht : T ∈ 𝓝 1) :
    ∃ j, S j ⊆ U ∧ ∀ s ∈ S j, ∀ g, bracket s g ∈ T := by
  obtain ⟨V,hv,hs⟩ := (mem_nhds_subtype (Derived G : Set G) 1 T).mp ht
  have h : {p : G × G | p.1 * p.2⁻¹ ∈ V} ∈ 𝓝 (1,1) := by
    have hc : Continuous fun p : G × G => p.1 * p.2⁻¹ := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by
      change V ∈ 𝓝 ((1 : G) * 1⁻¹)
      simpa using (show V ∈ 𝓝 (1 : G) from hv))
  obtain ⟨A,ha,B,hb,hAB⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨j,hj⟩ := d.small _ (inter_mem hu (inter_mem ha hb))
  refine ⟨j,hj.trans inter_subset_left,?_⟩
  intro s hsj g
  apply hs
  have he := hAB (show (s,g*s*g⁻¹) ∈ A ×ˢ B from
    ⟨(hj hsj).2.1, (hj (d.invariant j _ hsj g)).2.2⟩)
  change s * (g*s*g⁻¹)⁻¹ ∈ V at he
  change ⁅s,g⁆ ∈ V
  simpa [commutatorElement_def,mul_assoc] using he

theorem extendComm (d : ActionData o a S) {j : ℕ} {g : G} {W : Op n}
    (h : ∀ s ∈ S j, ∃ U, Implements ρ s U ∧ ⁅U,W⁆ = ρ (bracket s g))
    (y : G) (hy : y ∈ Subgroup.closure (S j)) :
    ∃ U, Implements ρ y U ∧ ⁅U,W⁆ = ρ (bracket y g) := by
  have step : ∀ x ∈ S j, ∀ z : G, (∃ U, Implements ρ z U ∧ ⁅U,W⁆ = ρ (bracket z g)) →
      ∃ U, Implements ρ (x*z) U ∧ ⁅U,W⁆ = ρ (bracket (x*z) g) := by
    rintro x hx z ⟨Z,hz,hz'⟩
    obtain ⟨U,hu,hu'⟩ := h x hx
    refine ⟨U*Z, hu.mul hz, ?_⟩
    rw [commutatorElement_mul_left_eq_conj_mul, brLeft, map_mul, ← hu, hu', hz']
  refine Subgroup.closure_induction_left (p := fun y _ =>
    ∃ U, Implements ρ y U ∧ ⁅U,W⁆ = ρ (bracket y g)) ?_ ?_ ?_ hy
  · refine ⟨1, fun c => by simp [twistOne], ?_⟩
    have he : bracket 1 g = 1 := Subtype.ext (by change ⁅1,g⁆ = 1; simp)
    simp [he]
  · exact fun x hx z _ hz => step x hx z hz
  · exact fun x hx z _ hz => step _ (d.symmetric j x hx) z hz

variable [T2Space G] [CompactSpace (Derived G)]

theorem nearComms (d : ActionData o a S) (hs : Scalar ρ)
    (hr : ∀ u, Continuous fun c => ρ c u) (v : V n) (hv : ‖v‖ = 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ coreGroup S, Near (ρ (bracket y g)) δ := by
  obtain ⟨j,hj,hj'⟩ := smallBracket d _ (implementNear hs hr v hv (show (0 : ℝ) < 1/8 by norm_num))
    _ (nearRho hr (show (0 : ℝ) < 1/4 by norm_num))
  filter_upwards [implementNear hs hr v hv (half_pos hd)] with g hg
  obtain ⟨W,hw,hw'⟩ := hg
  intro y hy u hu
  let D := {b : G | dist (ρ (bracket b g) u) u ≤ δ}
  have hc : IsClosed D := isClosed_le
    (((hr u).comp (contBracket.comp (continuous_id.prodMk continuous_const))).dist
      continuous_const) continuous_const
  refine closure_minimal (s := (Subgroup.closure (S j) : Set G)) ?_ hc
    (Subgroup.mem_iInf.mp hy j)
  intro b hb
  have hh : ∀ s ∈ S j, ∃ U, Implements ρ s U ∧ ⁅U,W⁆ = ρ (bracket s g) := by
    intro s hs'
    obtain ⟨U, hU, hU'⟩ := hj hs'
    exact ⟨U, hU, exactComm v hv hs hU hw hU' (hj' s hs')⟩
  obtain ⟨U,_,h⟩ := extendComm d hh _ hb
  change dist (ρ (bracket b g) u) u ≤ δ
  rw [← h, ← add_halves δ]
  exact hw'.comm' U u hu

theorem testVector {P : Op n} (hp : P ≠ 1) : ∃ v : V n, ‖v‖ = 1 ∧ P v ≠ v := by
  have hex : ∃ w : V n, P w ≠ w := by
    by_contra! h
    exact hp (LinearIsometryEquiv.ext h)
  obtain ⟨w,hw⟩ := hex
  have hn : w ≠ 0 := fun h => hw (by rw [h, map_zero])
  have hz : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  refine ⟨(‖w‖ : ℂ)⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [map_smul]
    intro he
    have h := congrArg (fun u : V n => (‖w‖ : ℂ) • u) he
    exact hw (by simpa only [smul_inv_smul₀ hz] using h)

theorem uniformBracket (sep : Separates) (d : ActionData o a S) (T : Set (Derived G))
    (ht : T ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ coreGroup S, bracket y g ∈ T := by
  obtain ⟨U,hu,ho,h1⟩ := mem_nhds_iff.mp ht
  have he : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ coreGroup S, bracket y g ∉ Uᶜ := by
    refine ho.isClosed_compl.isCompact.induction_on
      (p := fun B => ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ coreGroup S, bracket y g ∉ B)
      (Eventually.of_forall fun _ _ _ h => h) ?_ ?_ ?_
    · intro A B h hB
      exact hB.mono fun _ hg y hy h' => hg y hy (h h')
    · intro A B hA hB
      exact (hA.and hB).mono fun _ h y hy hm => hm.elim (h.1 y hy) (h.2 y hy)
    · intro c hcu
      have hc : c ≠ 1 := fun h => hcu (h.symm ▸ h1)
      obtain ⟨n,ρ,hρ,hr,hs⟩ := sep (Derived G) c hc
      obtain ⟨v,hv,hm⟩ := testVector hρ
      let δ := dist (ρ c v) v / 2
      have hp := dist_pos.mpr hm
      let B := {b : Derived G | δ < dist (ρ b v) v}
      have hb : B ∈ 𝓝 c :=
        ((hr v).dist continuous_const).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show δ < dist (ρ c v) v from half_lt_self hp))
      refine ⟨B,mem_nhdsWithin_of_mem_nhds hb,?_⟩
      exact (nearComms (ρ := ρ) d hs hr v hv (half_pos hp)).mono
        fun g hg y hy => not_lt.mpr (hg y hy v hv)
  exact he.mono fun _ hg y hy => hu (not_not.mp (hg y hy))

end Inter

section

variable [T2Space G] {o : X} {a : G →* (X ≃ᵢ X)} {S : ℕ → Set G}

theorem uniformMotion (sep : Separates) (d : ActionData o a S)
    (hc : IsCompact (closure (commutator G : Set G))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∀ x, dist (a g x) x < ε := by
  letI : CompactSpace (Derived G) := isCompact_iff_compactSpace.mp hc
  intro ε he
  have h : {p : Derived G × G | dist (a (p.1.val * p.2) o) o < ε} ∈ 𝓝 (1,1) := by
    have hf : Continuous fun p : Derived G × G => dist (a (p.1.val * p.2) o) o :=
      (d.proper.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
        continuous_snd)).dist continuous_const
    exact hf.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by change dist (a ((1 : G) * 1) o) o < ε; simpa using he))
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [Inter.uniformBracket sep d U hu, hv] with g hg hg'
  intro x
  obtain ⟨b,hb,rfl⟩ := d.transitive x
  have h' := huv (show (bracket b⁻¹ g,g) ∈ U ×ˢ V from
    ⟨hg _ ((coreGroup S).inv_mem hb),hg'⟩)
  change dist (a ((bracket b⁻¹ g).val * g) o) o < ε at h'
  have hq : (bracket b⁻¹ g).val * g = b⁻¹ * (g * b) := by
    simp [bracket,commutatorElement_def,mul_assoc]
  rw [hq,map_mul,map_mul,map_inv,IsometryEquiv.mul_apply,IsometryEquiv.mul_apply] at h'
  rw [← (a b).dist_eq,IsometryEquiv.apply_inv_self] at h'
  exact h'

end
end SmallMoves

open SmallMoves

theorem OMA.solution : type_of% @OMA.S_mo_323537.main := by
  intro X m l h
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨o⟩⟩
  · refine ⟨0, X, m, inferInstance, ⟨?_⟩⟩
    exact { toEquiv := Equiv.equivOfIsEmpty _ _
            uniformContinuous_toFun := uniformContinuous_of_const fun x => isEmptyElim x
            uniformContinuous_invFun := uniformContinuous_of_const fun x => isEmptyElim x }
  obtain ⟨G, g, t, tg, t2, lc, sc, a, S, d⟩ := buildAction o h
  have hc := compactDerived characterPrinciple (S 0) d.generators
  obtain ⟨n, p, hp, ha, hb⟩ := coordinates (S 0) d.generators hc
  have hs := coreSurjective d hp ha hb
  have hu := uniformMotion separates d hc
  obtain ⟨s, hps, hus⟩ := uniformSection (linePrinciple separates) d hp ha hs hu
  exact productAnswer d hp ha s hps hus
