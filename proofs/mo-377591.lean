import OMAStatements.S_mo_377591
import Mathlib

/-! Same statements in the same order as the previous proof, in coordinates and without a library of rules for `dot`. `D` differentiates `dot` through
`HasFDerivAt.fst` and `.snd`. `G` identifies the unit vectors normal to `u` and `v`: such an `n` satisfies `c • c = (c • n)²` for `c = cross u v`, so
`n = (c • n)⁻¹ c` and only the sign of `c • n` is left. In `P` one inequality, `|r - n|² ≤ 0`, gives both the supporting plane and its contact set. -/

open Set Filter Topology OMA.S_mo_377591

theorem D {f g : ℝ → Vec} {f' g' : Vec} {t : ℝ} (h : HasDerivAt f f' t) (i : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ dot (f s) (g s)) (dot f' (g t) + dot (f t) g') t := by
  have h := h.hasFDerivAt
  have i := i.hasFDerivAt
  exact (((h.fst.mul i.fst).add (h.snd.fst.mul i.snd.fst)).add (h.snd.snd.mul i.snd.snd)).hasDerivAt.congr_deriv (by simp [dot]; ring)

theorem Z {x : Vec} (h : dot x x ≤ 0) : x = 0 := by
  simp only [dot] at h
  ext <;> simp <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

theorem G {u v n : Vec} (h : cross u v ≠ 0) : n ∈ grazing u v ↔ n = sideNormal u v ∨ n = -sideNormal u v := by
  constructor
  · rintro ⟨⟨i, j⟩, k⟩
    have f : dot (cross u v) (cross u v) = dot (cross u v) n ^ 2 := by
      simp [dot, cross] at *; grind
    have g : dot (cross u v) n ≠ 0 := fun g ↦ h (Z (by simp [f, g]))
    have e : n = (dot (cross u v) n)⁻¹ • cross u v := by
      rw [eq_inv_smul_iff₀ g]
      apply smul_right_injective _ g
      ext <;> simp [dot, cross] at * <;> grind
    rw [sideNormal, f, Real.sqrt_sq_eq_abs]
    obtain a | a := abs_choice (dot (cross u v) n) <;> simp [a, inv_neg, ← e]
  · have c : 0 < dot (cross u v) (cross u v) := not_le.1 (h <| Z ·)
    have a := Real.sq_sqrt c.le
    have b := Real.sqrt_pos.2 c
    rw [sideNormal]
    generalize √(dot (cross u v) (cross u v)) = r at *
    rintro (rfl | rfl) <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [dot, cross] at * <;> field_simp <;> grind

theorem R {u v w n : Vec} : n ∈ fullGenerators u v w ↔ n ∈ radial u ∧ dot v n = 0 ∧ dot w n = 0 := by
  refine ⟨fun h ↦ ?_, fun h s _ ↦ ⟨h.1, ?_⟩⟩
  · have ⟨a, _⟩ := h 0 (by simp)
    have := (h 1 (by simp)).2
    exact ⟨a, by simp [dot] at *; grind⟩
  · simp [dot] at *; grind

theorem O {u v n : Vec} (h : dot u u = 1) (i : cross u v = 0) (j : n ∈ radial u) : dot v n = 0 := by
  have : dot u u * dot v n = dot (cross u v) (cross u n) + dot u n * dot u v := by simp [dot, cross]; ring
  rw [h, i, j.2] at this
  simpa [dot] using this

theorem C : ContactLaw := by
  intro m u t s n h i j k
  have a := (D i.hasDerivAt i.hasDerivAt).unique ((hasDerivAt_const t 1).congr_of_eventuallyEq j)
  have b := h.hasDerivAt.const_sub (m t + s • u t + n)
  have c := j.self_of_nhds
  refine ((D b b).sub ((D i.hasDerivAt b).pow 2)).deriv.trans ?_
  simp [dot, radial] at *
  grind

theorem E : ExposedContact := by
  intro m u a b t s n h i j k l o p
  have q := C m u t s n j k l o
  have c := l.self_of_nhds
  have A : ContinuousAt (fun r ↦ dot (u r) (m t + s • u t + n - m r)) t := by
    have := j.continuousAt
    have := k.continuousAt
    unfold dot; fun_prop
  have ⟨e, f⟩ : dot (u t) (m t + s • u t + n - m t) = s ∧ axisDistanceSq (m t) (u t) (m t + s • u t + n) = 1 := by
    simp [axisDistanceSq, dot, radial] at *
    grind
  rw [IsLocalMin.deriv_eq_zero] at q
  · exact ⟨o, by linarith⟩
  filter_upwards [Ioo_mem_nhds h.1 h.2, l, A.eventually_mem (e.symm ▸ isOpen_Ioo.mem_nhds i)] with r x y z
  rw [f]
  by_contra! w
  refine p.2 (interior_maximal (s := sweep m u a b) (t := {x | dot (u r) (x - m r) ∈ Ioo (-1) 1 ∧ axisDistanceSq (m r) (u r) x < 1}) (fun y e ↦ ⟨r, Ioo_subset_Icc_self x, _, Ioo_subset_Icc_self e.1, y - m r - dot (u r) (y - m r) • u r, ?_, e.2.le.trans' (le_of_eq ?_), by module⟩) ?_ ⟨z, w⟩)
  any_goals simp [axisDistanceSq, dot] at *; grind
  · unfold axisDistanceSq dot
    exact .and (isOpen_Ioo.preimage (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))

theorem P {m u : ℝ → Vec} {a b h : ℝ} {n : Vec} (i : dot n n = 1) (j : ∀ t ∈ Icc a b, dot n (m t) = h ∧ dot n (u t) = 0 ∧ dot (u t) (u t) = 1) :
    sweep m u a b ⊆ {x | dot n x ≤ h + 1} ∧ sweep m u a b ∩ {x | dot n x = h + 1} = sheet m u a b n ∧ sheet m u a b n ⊆ frontier (sweep m u a b) := by
  have k v (e : v ∈ sweep m u a b) : dot n v ≤ h + 1 ∧ (dot n v = h + 1 → v ∈ sheet m u a b n) := by
    obtain ⟨t, x, s, y, r, z, w, rfl⟩ := e
    have := j t x
    refine ⟨?_, fun e ↦ ⟨t, x, s, y, congrArg _ (sub_eq_zero.1 (Z ?_))⟩⟩ <;> simp [dot] at * <;> nlinarith [sq_nonneg (r.1 - n.1), sq_nonneg (r.2.1 - n.2.1), sq_nonneg (r.2.2 - n.2.2)]
  have l : sweep m u a b ∩ {x | dot n x = h + 1} = sheet m u a b n := by
    refine Subset.antisymm (fun v e ↦ (k v e.1).2 e.2) ?_
    rintro _ ⟨t, x, s, y, rfl⟩
    refine ⟨⟨t, x, s, y, n, ?_, i.le, rfl⟩, ?_⟩ <;> simp [dot] at * <;> grind
  refine ⟨fun v e ↦ (k v e).1, l, fun x e ↦ ?_⟩
  rw [← l] at e
  refine ⟨subset_closure e.1, fun o ↦ ?_⟩
  have ⟨t, t0, y⟩ := ((by fun_prop : ContinuousAt (fun t : ℝ ↦ x + t • n) 0).eventually_mem (s := sweep m u a b) (by simpa using mem_interior_iff_mem_nhds.1 o)).exists_gt
  have := (k _ y).1
  simp [dot] at *
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_377591.main := by
  refine ⟨C, E, ⟨fun u v _ h ↦ ext fun _ ↦ G h, fun u v w h ↦ ⟨fun ⟨a, b⟩ ↦ ext fun n ↦ R.trans (and_iff_left_of_imp fun j ↦ ⟨O h a j, O h b j⟩), fun a b ↦ ext fun n ↦ R.trans (and_assoc.symm.trans ((and_iff_left_of_imp fun j ↦ ?_).trans (G a))), fun a b ↦ ext fun n ↦ R.trans ((and_congr_right fun j ↦ and_iff_right (O h a j)).trans (G b)), fun a ↦ eq_empty_of_forall_notMem fun n j ↦ a ?_⟩⟩, fun m u a b h n i j ↦ ?_, fun m u a b h t s N n i j k l o p q r x ↦ ?_⟩
  · obtain rfl | rfl := (G a).1 j <;> simp [sideNormal, dot] at * <;> grind
  · have ⟨⟨b, c⟩, d, e⟩ := R.1 j
    have : dot (cross u v) w * dot n n = dot w n * dot (cross u v) n + dot u n * dot (cross v w) n + dot v n * dot (cross w u) n := by simp [dot, cross]; ring
    simpa [b, c, d, e] using this
  · have ⟨y, z, c⟩ := P i j
    have k x : dot (-n) x = -dot n x := by simp [dot]; ring
    have ⟨d, e, f⟩ := @P m u a b (-h) (-n) (by simpa [dot] using i) fun t x ↦ by simpa [k] using j t x
    refine ⟨fun x w ↦ ⟨?_, y w⟩, z, ?_, union_subset c f⟩
    · grind [d w]
    · rw [← e]; ext; simp [k]; grind
  · have K : ∀ᶠ r in 𝓝 t, r ∈ Icc a b := Icc_mem_nhds k.1 k.2
    have e := E m u a b t s n k l o p (K.mono fun r y ↦ (j r y).2.2) q x
    have M {f : ℝ → Vec} {c} (d : DifferentiableAt ℝ f t) (y : ∀ᶠ r in 𝓝 t, dot N (f r) = c) : dot N (deriv f t) = 0 := by
      simpa [dot] using (D (hasDerivAt_const t N) d.hasDerivAt).unique ((hasDerivAt_const t c).congr_of_eventuallyEq y)
    have f := M o (K.mono fun r y ↦ (j r y).1)
    have g := M p (K.mono fun r y ↦ (j r y).2.1)
    have c := (j t K.self_of_nhds).2.1
    rcases (G (n := N) r).1 (by refine ⟨⟨i, ?_⟩, ?_⟩ <;> simp [dot] at * <;> grind) with a | a <;> rcases (G r).1 e with b | b <;> [left; right; right; left] <;> exact ⟨t, K.self_of_nhds, s, Ioo_subset_Icc_self l, by simp [a, b]⟩
