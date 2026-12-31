import OMAStatements.S_mo_265387_c2

namespace OMA.P_mo_265387_c2

open OMA.S_mo_265387_c2 Filter

variable {𝕜 : Type} [RCLike 𝕜]

abbrev X : Type := ℕ → Bool

abbrev x0 : X := fun _ => false

/-- sets that contain `x0` and have countable complement -/
noncomputable abbrev l : Filter X := cocountable ⊔ 𝓟 {x0}

instance : CountableInterFilter (cocountable : Filter X) :=
  cardinalInterFilter_aleph_one_iff.1 inferInstance

abbrev V (K : Type) : Type := Germ l K

/-- germs whose norm is bounded by `g` -/
def B (g : X → ℝ) : Set (V 𝕜) := {v | v.map norm ≤ g}

theorem mem_B {g : X → ℝ} {f : X → 𝕜} : (f : V 𝕜) ∈ B g ↔ ∀ᶠ x in l, ‖f x‖ ≤ g x := .rfl

theorem mem_eps {g : X → ℝ} {f : X → 𝕜} {ε : ℝ} (hε : 0 < ε) :
    (∃ d ∈ B g, (f : V 𝕜) = (ε : 𝕜) • d) ↔ ∀ᶠ x in l, ‖f x‖ ≤ ε * g x := by
  have h0 : (ε : 𝕜) ≠ 0 := by simpa using hε.ne'
  have h1 : ∀ x, ‖(ε : 𝕜)⁻¹ * f x‖ ≤ g x ↔ ‖f x‖ ≤ ε * g x := fun x => by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hε, inv_mul_le_iff₀ hε]
  simp only [← h1]
  exact ⟨fun ⟨d, hd, h⟩ => show (ε : 𝕜)⁻¹ • (f : V 𝕜) ∈ B g by rwa [h, inv_smul_smul₀ h0],
    fun h => ⟨(ε : 𝕜)⁻¹ • (f : V 𝕜), h, (smul_inv_smul₀ h0 _).symm⟩⟩

theorem disk_B (g : X → ℝ) : IsDisk 𝕜 (B g : Set (V 𝕜)) := by
  intro v hv w hw a b hab
  induction v, w using Germ.inductionOn₂ with | _ f h => ?_
  show ∀ᶠ x in l, ‖a • f x + b • h x‖ ≤ g x
  filter_upwards [mem_B.1 hv, mem_B.1 hw] with x h1 h2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg a), mul_le_mul_of_nonneg_left h2 (norm_nonneg b),
    mul_le_of_le_one_left ((norm_nonneg _).trans h1) hab]

theorem banach_B (g : X → ℝ) : IsBanachDisk 𝕜 (B g : Set (V 𝕜)) := by
  refine ⟨disk_B g, fun v hv => ?_, fun u hu hc => ?_⟩
  · induction v using Germ.inductionOn with | _ f => ?_
    have h : ∀ᶠ x in l, ∀ n : ℕ, ‖f x‖ ≤ 1 / ((n : ℝ) + 1) * g x :=
      eventually_countable_forall.2 fun n => (mem_eps (by positivity)).1 (hv _ (by positivity))
    exact Germ.coe_eq.2 <| h.mono fun x hx => norm_le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (g x)) hx
  · choose f hf using fun n => Quot.exists_rep (u n)
    obtain rfl := funext hf
    choose N hN using fun k : ℕ => hc (1 / ((k : ℝ) + 1)) (by positivity)
    have hall : ∀ᶠ x in l, ∀ k, ∀ m ≥ N k, ∀ n ≥ N k, ‖f m x - f n x‖ ≤ 1 / ((k : ℝ) + 1) * g x := by
      simp only [eventually_countable_forall]
      exact fun k m hm n hn => (mem_eps (by positivity)).1 (hN k m hm n hn)
    let L : X → 𝕜 := fun x => limUnder atTop (f · x)
    have hL : ∀ᶠ x in l, ∀ k, ∀ n ≥ N k, ‖f n x - L x‖ ≤ 1 / ((k : ℝ) + 1) * g x := by
      filter_upwards [hall] with x hx k n hn
      have hca : CauchySeq (f · x) := Metric.cauchySeq_iff.2 fun ε hε => by
        have ht := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (g x)
        rw [zero_mul] at ht
        obtain ⟨k, hk⟩ := (ht.eventually_lt_const hε).exists
        exact ⟨N k, fun m hm n hn => dist_eq_norm (f m x) _ ▸ (hx k m hm n hn).trans_lt hk⟩
      exact le_of_tendsto (tendsto_const_nhds.sub hca.tendsto_limUnder).norm
        (eventually_atTop.2 ⟨N k, hx k n hn⟩)
    have hconv : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∃ d ∈ B g, (f n : V 𝕜) - (L : V 𝕜) = (ε : 𝕜) • d := by
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨N k, fun n hn => (mem_eps (f := f n - L) hε).2 (hL.mono fun x hx => ?_)⟩
      refine (hx k n hn).trans (mul_le_mul_of_nonneg_right hk.le ?_)
      exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hx k n hn)) (by positivity)
    refine ⟨L, ?_, hconv⟩
    obtain ⟨M, hM⟩ := hconv 1 one_pos
    obtain ⟨d, hd, hd'⟩ := hM M le_rfl
    rw [← sub_sub_cancel (f M : V 𝕜) L, hd']
    exact sub_mem (hu M) (Submodule.smul_mem _ _ (Submodule.subset_span hd))

def bor : Set (Set (V 𝕜)) := {S | ∃ g, S ⊆ B g}

theorem bor_scal {S T : Set (V 𝕜)} (hS : S ∈ bor) (C : ℝ)
    (hT : T ⊆ Set.image2 (· • ·) {c : 𝕜 | ‖c‖ ≤ C} S) : T ∈ bor := by
  obtain ⟨g, hg⟩ := hS
  refine ⟨C • g, hT.trans <| Set.image2_subset_iff.2 fun c hc v hv => ?_⟩
  induction v using Germ.inductionOn with | _ f => ?_
  exact Eventually.mono (mem_B.1 (hg hv)) fun x hx =>
    (norm_smul_le _ _).trans (mul_le_mul hc hx (norm_nonneg _) ((norm_nonneg _).trans hc))

theorem bor_complete : IsCompleteBornology 𝕜 (bor : Set (Set (V 𝕜))) where
  singleton v := Germ.inductionOn v fun f => ⟨(‖f ·‖), fun _ h => h ▸ mem_B.2 (.of_forall fun _ => le_rfl)⟩
  mono _ := fun ⟨g, hg⟩ _ h => ⟨g, h.trans hg⟩
  union _ := fun ⟨g, hg⟩ _ ⟨g', hg'⟩ => ⟨g ⊔ g', Set.union_subset
    (fun _ h => le_trans (α := Germ l ℝ) (hg h) (Eventually.of_forall fun _ => le_sup_left))
    fun _ h => le_trans (α := Germ l ℝ) (hg' h) (Eventually.of_forall fun _ => le_sup_right)⟩
  smul _ hS c := bor_scal hS ‖c‖ (Set.image_subset_iff.2 fun v hv => ⟨c, by simp, v, hv, rfl⟩)
  disk _ := fun ⟨g, hg⟩ => ⟨B g, ⟨g, subset_rfl⟩, hg, disk_B g⟩
  complete _ := fun ⟨g, hg⟩ => ⟨B g, ⟨g, subset_rfl⟩, hg, banach_B g⟩

/-- evaluation at `x0` -/
noncomputable def p : V 𝕜 →ₗ[𝕜] 𝕜 where
  toFun v := v.liftOn (· x0) fun _ _ h => h.2 rfl
  map_add' v w := Germ.inductionOn₂ v w fun _ _ => rfl
  map_smul' _ v := Germ.inductionOn v fun _ => rfl

/-- a bounded functional only sees the value at `x0` -/
theorem dual_zero (φ : V 𝕜 →ₗ[𝕜] 𝕜) (hφ : φ ∈ Dual 𝕜 bor) (f : X → 𝕜) (hf : f x0 = 0) :
    φ f = 0 := by
  by_contra hne
  let m : Set X → 𝕜 := fun A => φ (A.indicator f : X → 𝕜)
  have step : ∀ n A, ∃ b : Bool, m A ≠ 0 → m (A ∩ {x | x n = b}) ≠ 0 := by
    intro n A
    by_contra! h
    refine (h true).1 ?_
    rw [show m A = m (A ∩ {x | x n = true}) + m (A ∩ {x | x n = false}) from ?_,
      (h true).2, (h false).2, add_zero]
    simp only [m, ← map_add, ← Germ.coe_add]
    congr; ext x
    by_cases hx : x ∈ A <;> cases h : x n <;> simp [hx, h]
  choose b hb using step
  let A : ℕ → Set X := fun n => Nat.rec Set.univ (fun n A => A ∩ {x | x n = b n A}) n
  have hm : ∀ n, m (A n) ≠ 0 := fun n => by
    induction n with
    | zero => simpa [m, A]
    | succ n ih => exact hb n _ ih
  let s : X := fun n => b n (A n)
  have hA : ∀ n, ∀ x ∈ A n, ∀ i < n, x i = s i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      exacts [ih x hx.1 i h, hx.2]
  let F : ℕ → X → 𝕜 := fun n => ((n : 𝕜) / m (A n)) • (A n).indicator f
  have hF : ∀ n, φ (F n) = n := fun n =>
    (map_smul φ _ ((A n).indicator f : V 𝕜)).trans (div_mul_cancel₀ _ (hm n))
  have key : ∀ x, x ≠ s ∨ f x = 0 → BddAbove (Set.range fun n => ‖F n x‖) := fun x hx => by
    have h0 : ∀ᶠ n in atTop, x ∈ A n → f x = 0 := by
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        exact (eventually_gt_atTop i).mono fun n hn h => absurd (hA n x h i hn) hi
      · exact .of_forall fun _ _ => hx
    refine (tendsto_nhds_of_eventually_eq (x := (0 : 𝕜)) (h0.mono fun n h => ?_)).norm.bddAbove_range
    simp [F, Set.indicator_apply_eq_zero.2 h]
  have hbd : ∀ᶠ x in l, BddAbove (Set.range fun n => ‖F n x‖) :=
    ⟨mem_cocountable.2 <| (Set.countable_singleton s).mono fun x hx => by_contra fun h => hx <| key x <| .inl h,
      fun x h => key x <| .inr <| h ▸ hf⟩
  obtain ⟨C, hC⟩ := hφ (Set.range fun n => (F n : V 𝕜)) ⟨fun x => ⨆ n, ‖F n x‖, by
    rintro _ ⟨n, rfl⟩
    exact Eventually.mono hbd fun x hx => le_ciSup hx n⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact hn.not_ge (by simpa [hF] using hC (F n) ⟨n, rfl⟩)

theorem dual_eq (φ : V 𝕜 →ₗ[𝕜] 𝕜) (hφ : φ ∈ Dual 𝕜 bor) : φ = φ 1 • p := by
  ext v
  induction v using Germ.inductionOn with | _ f => ?_
  have := dual_zero φ hφ (f - f x0 • 1) (by simp)
  rw [Germ.coe_sub, Germ.coe_smul, Germ.coe_one, map_sub, map_smul, sub_eq_zero] at this
  exact this.trans (mul_comm _ _)

end OMA.P_mo_265387_c2

open OMA.P_mo_265387_c2 OMA.S_mo_265387_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_265387_c2.main := by
  intro 𝕜 _
  let P : Dual 𝕜 (bor : Set (Set (V 𝕜))) := ⟨p, fun _ ⟨g, hg⟩ => ⟨g x0, fun v hv => by
    induction v using Germ.inductionOn with | _ f => exact (hg hv).2 rfl⟩⟩
  have h (f : Dual 𝕜 (bor : Set (Set (V 𝕜)))) : f = f.1 1 • P := Subtype.ext (dual_eq f.1 f.2)
  refine ⟨V 𝕜, _, _, bor, bor_complete, V 𝕜, _, _, bor,
    LinearMap.smulRightₗ ((Submodule.subtype _).flip 1),
    ⟨bor_complete, fun S hS F hF => ?_, fun Y _ _ η hη b hb => ⟨b.flip P, ⟨fun S hS => ?_, fun v f => ?_⟩,
      fun φ ⟨_, hφ⟩ => LinearMap.ext fun v => (congrArg φ (one_smul _ v)).symm.trans (hφ v P)⟩⟩,
    (Set.indicator {x0}ᶜ 1 : X → 𝕜), fun h0 => ?_, fun A hA => dual_zero A hA _ (by simp)⟩
  · obtain ⟨C, hC⟩ := hF {1} (bor_complete.singleton 1)
    exact bor_scal hS C (Set.image2_subset_iff.2 fun v hv f hf => Set.mem_image2_of_mem (hC f hf 1 rfl) hv)
  · exact hη.mono _ (hb S hS {P} fun S' hS' => (P.2 S' hS').imp fun _ h _ hf => hf ▸ h) _
      (Set.image_subset_iff.2 fun v hv => Set.mem_image2_of_mem hv rfl)
  · show b (f.1 1 • v) P = b v f
    rw [b.map_smul₂, ← map_smul, ← h]
  · have : Uncountable X := Cardinal.aleph0_lt_mk_iff.1 (by simp [Cardinal.aleph0_lt_continuum])
    refine Set.not_countable_univ (((Set.countable_singleton x0).union
      (mem_cocountable.1 (Germ.coe_eq.1 h0).1)).mono fun x _ => ?_)
    by_cases hx : x = x0 <;> simp [hx]
