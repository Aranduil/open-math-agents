import OMAStatements.S_mo_121967

-- Reduction mo-121967.R2 of Holsztyński's separator problem
-- Credit: @thatoneguy006
-- Thanks to @DerDomme for the statement. The compact-candidate obstruction
-- investigated by @PythonProgrammer77 motivates allowing a nonclosed orbit.

namespace OMA.R_mo_121967_R2

open Set

/-- Seek an ambient compact space and closed many-valued relations to its
separators. Only check uniqueness along finite words from a countable seed,
including a single reversal of the last letter. No invariant subspace or
continuous selection is included in this construction problem. -/
def H1 : Prop :=
  ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (d : ℕ → K),
    DenseRange d ∧ d 0 ≠ d 1 ∧
    ∃ R : {A : Set K // IsClosed A ∧ ¬ IsPreconnected Aᶜ} → K → K → Prop,
      (∀ i, IsClosed {p : K × K | R i p.1 p.2} ∧
        (∀ x, ∃ y, R i x y) ∧ ∀ x y, R i x y → y ∈ i.val) ∧
      let step := fun i (V : Set K) => {y | ∃ x ∈ V, R i x y}
      let run := fun n w => List.foldr step {d n} w
      ∀ n w, (run n w).Subsingleton ∧
        ∀ i, {x | ∃ y ∈ run n (i :: w), R i x y}.Subsingleton

/-- A closed relation into a compact space gives a continuous map wherever
its fibers are singletons. The parameter space need not be compact. -/
def H2 : Prop :=
  ∀ (K : Type) [MetricSpace K] [CompactSpace K] (T : Type) [TopologicalSpace T]
    (R : K → K → Prop) (u v : T → K), IsClosed {p : K × K | R p.1 p.2} →
    Continuous u → (∀ t y, R (u t) y ↔ y = v t) → Continuous v

lemma lift_separator {K : Type} [MetricSpace K] {X : Set K} (hd : Dense X)
    {A : Set X} (ha : IsClosed A) (hs : ¬ IsPreconnected Aᶜ) :
    ∃ B : Set K, IsClosed B ∧ ¬ IsPreconnected Bᶜ ∧ ∀ x : X, x.val ∈ B → x ∈ A := by
  unfold IsPreconnected at hs
  push Not at hs
  obtain ⟨u, v, hu, hv, hcov, ⟨x, hx⟩, ⟨y, hy⟩, hno⟩ := hs
  obtain ⟨U, hU, eU⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : X → K))).mp (ha.isOpen_compl.inter hu)
  obtain ⟨V, hV, eV⟩ :=
    (isOpen_induced_iff (f := (Subtype.val : X → K))).mp (ha.isOpen_compl.inter hv)
  have tu (t : X) : t.val ∈ U ↔ t ∈ Aᶜ ∩ u := by
    change t ∈ (Subtype.val : X → K) ⁻¹' U ↔ _
    rw [eU]
  have tv (t : X) : t.val ∈ V ↔ t ∈ Aᶜ ∩ v := by
    change t ∈ (Subtype.val : X → K) ⁻¹' V ↔ _
    rw [eV]
  have hxy : x.val ∈ U := (tu x).mpr hx
  have hyx : y.val ∈ V := (tv y).mpr hy
  refine ⟨(U ∪ V)ᶜ, (hU.union hV).isClosed_compl, ?_, ?_⟩
  · rw [compl_compl]
    intro h
    obtain ⟨_, _, hboth⟩ := h U V hU hV (Subset.refl _)
      ⟨x.val, Or.inl hxy, hxy⟩ ⟨y.val, Or.inr hyx, hyx⟩
    obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ :=
      dense_iff_inter_open.mp hd (U ∩ V) (hU.inter hV) ⟨_, hboth⟩
    let t : X := ⟨z, hz⟩
    have htu := (tu t).mp hzU
    have htv := (tv t).mp hzV
    have hbad : t ∈ Aᶜ ∩ (u ∩ v) := ⟨htu.1, htu.2, htv.2⟩
    rw [hno] at hbad
    exact hbad
  · intro t ht
    by_contra hn
    apply ht
    rcases hcov (show t ∈ Aᶜ from hn) with h | h
    · exact Or.inl ((tu t).mpr ⟨hn, h⟩)
    · exact Or.inr ((tv t).mpr ⟨hn, h⟩)

-- Singleton fibers in both directions suffice even on a nonclosed subset.
lemma embed_relation (h₂ : H2) {K : Type} [MetricSpace K] [CompactSpace K]
    {X : Set K} (A : Set X) (R : K → K → Prop) (hc : IsClosed {p : K × K | R p.1 p.2})
    (ht : ∀ x, ∃ y, R x y)
    (stable : ∀ x : X, ∀ y, R x.val y → y ∈ X)
    (inside : ∀ x y : X, R x.val y.val → y ∈ A)
    (fwd : ∀ x : X, ∀ y z, R x.val y → R x.val z → y = z)
    (bwd : ∀ x : X, ∀ y z, R x.val y → R z y → z = x.val) :
    ∃ Y : Set X, Y ⊆ A ∧ Nonempty (Y ≃ₜ X) := by
  choose f hf using ht
  let g : X → X := fun x => ⟨f x.val, stable x _ (hf _)⟩
  have hg (x : X) : R x.val (g x).val := hf _
  have hgc : Continuous g := by
    have h : Continuous (fun x : X => f x.val) := by
      apply h₂ K X R Subtype.val _ hc continuous_subtype_val
      intro x y
      exact ⟨fun hy => fwd x y _ hy (hf x.val), fun he => he.symm ▸ hf x.val⟩
    exact h.subtype_mk (fun x => stable x _ (hf _))
  let Y : Set X := range g
  have hY : Y ⊆ A := by
    rintro _ ⟨x, rfl⟩
    exact inside x (g x) (hg x)
  have hex : ∀ y : Y, ∃ x, g x = y.val := fun y => y.property
  choose j hj using hex
  have hjR (y : Y) : R (j y).val y.val.val := by
    have h := hg (j y)
    rw [hj y] at h
    exact h
  have hjc : Continuous j := by
    have hflip : IsClosed {p : K × K | R p.2 p.1} := hc.preimage continuous_swap
    have hu : Continuous (fun y : Y => y.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h : Continuous (fun y : Y => (j y).val) := by
      apply h₂ K Y (fun x y => R y x) (fun y => y.val.val) _ hflip hu
      intro y z
      exact ⟨fun hz => bwd (j y) _ z (hjR y) hz, fun he => he.symm ▸ hjR y⟩
    exact (continuous_induced_rng (f := (Subtype.val : X → K))).mpr h
  let k : X → Y := fun x => ⟨g x, x, rfl⟩
  have hkj : Function.LeftInverse k j := fun y => Subtype.ext (hj y)
  have hjk : Function.RightInverse k j := by
    intro x
    exact Subtype.ext (bwd x _ _ (hg x) (hjR (k x)))
  exact ⟨Y, hY, ⟨{ toFun := j, invFun := k, left_inv := hkj, right_inv := hjk, continuous_toFun := hjc, continuous_invFun := hgc.subtype_mk (fun x => mem_range_self x) }⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_121967.main := by
  classical
  rintro ⟨K, met, cmp, d, hd, hne, R, hr, hw⟩ h₂
  let I := {A : Set K // IsClosed A ∧ ¬ IsPreconnected Aᶜ}
  let step := fun (i : I) (V : Set K) => {y | ∃ x ∈ V, R i x y}
  let run := fun (n : ℕ) (w : List I) => List.foldr step {d n} w
  let X := {x | ∃ n w, x ∈ run n w}
  have seed (n : ℕ) : d n ∈ X := ⟨n, [], rfl⟩
  have dense : Dense X := by
    apply Dense.mono _ (show Dense (range d) from hd)
    rintro _ ⟨n, rfl⟩
    exact seed n
  have nt : Nontrivial X :=
    ⟨⟨⟨d 0, seed 0⟩, ⟨d 1, seed 1⟩, fun h => hne (congrArg Subtype.val h)⟩⟩
  refine ⟨X, inferInstance, inferInstance, nt, ?_⟩
  intro A ha hs
  obtain ⟨B, hb, hsep, hsub⟩ := lift_separator dense ha hs
  let i : I := ⟨B, hb, hsep⟩
  have extend (n : ℕ) (w : List I) (x y : K) (hx : x ∈ run n w) (he : R i x y) :
      y ∈ run n (i :: w) := ⟨x, hx, he⟩
  refine embed_relation h₂ A (R i) (hr i).1 (hr i).2.1 ?_ ?_ ?_ ?_
  · intro x y hy
    obtain ⟨n, w, hx⟩ := x.property
    exact ⟨n, i :: w, extend n w x.val y hx hy⟩
  · intro x y he
    exact hsub y ((hr i).2.2 _ _ he)
  · intro x y z hy hz
    obtain ⟨n, w, hx⟩ := x.property
    exact (hw n (i :: w)).1 (extend n w x.val y hx hy) (extend n w x.val z hx hz)
  · intro x y z hy hz
    obtain ⟨n, w, hx⟩ := x.property
    have hp := extend n w x.val y hx hy
    exact (hw n w).2 i ⟨y, hp, hz⟩ ⟨y, hp, hy⟩

end OMA.R_mo_121967_R2
