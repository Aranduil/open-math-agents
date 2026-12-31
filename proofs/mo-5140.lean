import OMAStatements.S_mo_5140

open scoped ContDiff unitInterval
open OMA.S_mo_5140

namespace BraidForcingProof

noncomputable section

def twist (s : ℝ) (p : Plane) : Plane :=
  let a := s * (1 - radiusSq p)
  let d := 1 + a ^ 2
  (((1 - a ^ 2) * p.1 - 2 * a * p.2) / d,
    (2 * a * p.1 + (1 - a ^ 2) * p.2) / d)

theorem radiusSq_twist (s : ℝ) (p : Plane) : radiusSq (twist s p) = radiusSq p := by
  change _ = p.1 ^ 2 + p.2 ^ 2
  unfold radiusSq twist
  dsimp only
  have h : 1 + (s * (1 - (p.1 ^ 2 + p.2 ^ 2))) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem twist_inverse (s : ℝ) (p : Plane) : twist (-s) (twist s p) = p := by
  conv_lhs => rw [twist]
  rw [radiusSq_twist]
  unfold twist
  dsimp only
  have h : 1 + (s * (1 - radiusSq p)) ^ 2 ≠ 0 := by positivity
  have hn : 1 + (-s * (1 - radiusSq p)) ^ 2 = 1 + (s * (1 - radiusSq p)) ^ 2 := by ring
  rw [hn]
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

theorem twist_boundary (s : ℝ) (p : Plane) (hp : radiusSq p = 1) : twist s p = p := by
  simp [twist, hp]

theorem smooth_twist (s : ℝ) : ContDiff ℝ ∞ (twist s) := by
  unfold twist radiusSq
  dsimp only
  apply ContDiff.prodMk <;> apply ContDiff.div <;> try fun_prop
  all_goals intro p; positivity

theorem twist_fixed_interior (p : Plane) (hp : radiusSq p < 1) (hf : twist 1 p = p) :
    p = (0, 0) := by
  let a := 1 - radiusSq p
  have ha : 0 < a := sub_pos.mpr hp
  have hd : 1 + a ^ 2 ≠ 0 := by positivity
  have h₁ : ((1 - a ^ 2) * p.1 - 2 * a * p.2) / (1 + a ^ 2) = p.1 := by
    simpa only [twist, one_mul, a] using congrArg Prod.fst hf
  have h₂ : (2 * a * p.1 + (1 - a ^ 2) * p.2) / (1 + a ^ 2) = p.2 := by
    simpa only [twist, one_mul, a] using congrArg Prod.snd hf
  have e₁ : 2 * a * (a * p.1 + p.2) = 0 := by
    linear_combination -((div_eq_iff hd).mp h₁)
  have e₂ : 2 * a * (p.1 - a * p.2) = 0 := by
    linear_combination ((div_eq_iff hd).mp h₂)
  have hz : 2 * a ≠ 0 := by positivity
  have f₁ := (mul_eq_zero.mp e₁).resolve_left hz
  have f₂ := (mul_eq_zero.mp e₂).resolve_left hz
  have hy : (1 + a ^ 2) * p.2 = 0 := by linear_combination f₁ - a * f₂
  have hy' := (mul_eq_zero.mp hy).resolve_left hd
  exact Prod.ext (by simpa [hy'] using f₂) hy'

theorem twist_directional (s : ℝ) (p v : Plane) :
    let a := s * (1 - radiusSq p)
    let d := 1 + a ^ 2
    let c := (1 - a ^ 2) / d
    let b := 2 * a / d
    let w := 2 * (s * -(2 * p.1 * v.1 + 2 * p.2 * v.2)) / d
    HasDerivAt (fun t => (twist s (line p v t)).1)
      (c * v.1 - b * v.2 - w * (b * p.1 + c * p.2)) 0 ∧
    HasDerivAt (fun t => (twist s (line p v t)).2)
      (b * v.1 + c * v.2 + w * (c * p.1 - b * p.2)) 0 := by
  let X := fun t : ℝ => p.1 + t * v.1
  let Y := fun t : ℝ => p.2 + t * v.2
  let A := fun t : ℝ => s * (1 - (X t ^ 2 + Y t ^ 2))
  have hx : HasDerivAt X v.1 0 := by simpa [X] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hy : HasDerivAt Y v.2 0 := by simpa [Y] using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have ha : HasDerivAt A (s * -(2 * p.1 * v.1 + 2 * p.2 * v.2)) 0 := by
    simpa [A, X, Y] using ((((hx.pow 2).add (hy.pow 2)).const_sub 1).const_mul s)
  have hd : 1 + A 0 ^ 2 ≠ 0 := by positivity
  have hden := (ha.pow 2).const_add 1
  have hcos := ((ha.pow 2).const_sub 1).div hden hd
  have hsin := (ha.const_mul 2).div hden hd
  have h₁ := (hcos.mul hx).sub (hsin.mul hy)
  have h₂ := (hsin.mul hx).add (hcos.mul hy)
  dsimp only
  constructor
  · convert! h₁ using 1
    · funext t
      unfold twist line radiusSq A X Y
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · norm_num [A, X, Y, radiusSq]
      field_simp
      ring
  · convert! h₂ using 1
    · funext t
      unfold twist line radiusSq A X Y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      ring
    · norm_num [A, X, Y, radiusSq]
      field_simp
      ring

theorem jacobian_twist (s : ℝ) (p : Plane) : jacobian (twist s) p = 1 := by
  unfold jacobian
  rw [(twist_directional s p (1, 0)).1.deriv, (twist_directional s p (1, 0)).2.deriv,
    (twist_directional s p (0, 1)).1.deriv, (twist_directional s p (0, 1)).2.deriv]
  dsimp only
  have h : 1 + (s * (1 - radiusSq p)) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

def twistDiffeomorphism (s : ℝ) : DiskDiffeomorphism where
  toFun := twist s
  invFun := twist (-s)
  mapDisk := by intro p hp; simpa only [disk, Set.mem_ofPred_eq, radiusSq_twist] using hp
  invMapDisk := by intro p hp; simpa only [disk, Set.mem_ofPred_eq, radiusSq_twist] using hp
  leftInverse := fun p _ => twist_inverse s p
  rightInverse := fun p _ => by simpa only [neg_neg] using twist_inverse (-s) p
  smooth := (smooth_twist s).contDiffOn
  smoothInverse := (smooth_twist (-s)).contDiffOn
  fixesBoundary := twist_boundary s

def TwoMarkedFixed (a : MarkedDiffeomorphism) : Prop :=
  ∃ p ∈ a.marks, ∃ q ∈ a.marks, p ≠ q ∧ a.map.toFun p = p ∧ a.map.toFun q = q

theorem twoMarkedFixed_isotopy {a b : MarkedDiffeomorphism} (h : RelativeIsotopy a b) :
    TwoMarkedFixed a ↔ TwoMarkedFixed b := by
  obtain ⟨hmarks, path, _, _, hend, hrel⟩ := h
  have heq : ∀ p ∈ a.marks, b.map.toFun p = a.map.toFun p := by
    intro p hp
    have hd : p ∈ disk := (a.interior p hp).le
    exact (hend hd).symm.trans (hrel 1 p hp)
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hfp, hfq⟩
    exact ⟨p, hmarks ▸ hp, q, hmarks ▸ hq, hpq, (heq p hp).trans hfp, (heq q hq).trans hfq⟩
  · rintro ⟨p, hp, q, hq, hpq, hfp, hfq⟩
    have hp' : p ∈ a.marks := hmarks.symm ▸ hp
    have hq' : q ∈ a.marks := hmarks.symm ▸ hq
    exact ⟨p, hp', q, hq', hpq, (heq p hp').symm.trans hfp, (heq q hq').symm.trans hfq⟩

theorem twoMarkedFixed_conjugacy {a b : MarkedDiffeomorphism} (h : MarkedConjugacy a b) :
    TwoMarkedFixed a ↔ TwoMarkedFixed b := by
  obtain ⟨g, ⟨hmap, hinj, hsurj⟩, hcomm⟩ := h
  have hfix (p : Plane) (hp : p ∈ a.marks) :
      a.map.toFun p = p ↔ b.map.toFun (g.toFun p) = g.toFun p := by
    have hd : p ∈ disk := (a.interior p hp).le
    constructor
    · intro hf
      rw [← hcomm p hd, hf]
    · intro hf
      exact g.leftInverse.injOn (a.map.mapDisk hd) hd ((hcomm p hd).trans hf)
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hfp, hfq⟩
    exact ⟨g.toFun p, hmap hp, g.toFun q, hmap hq,
      fun e => hpq (hinj hp hq e), (hfix p hp).mp hfp, (hfix q hq).mp hfq⟩
  · rintro ⟨p, hp, q, hq, hpq, hfp, hfq⟩
    obtain ⟨p', hp', rfl⟩ := hsurj hp
    obtain ⟨q', hq', rfl⟩ := hsurj hq
    exact ⟨p', hp', q', hq', fun e => hpq (congrArg g.toFun e),
      (hfix p' hp').mpr hfp, (hfix q' hq').mpr hfq⟩

def RequiresTwoMarkedFixed : BraidClass → Prop :=
  Quot.lift TwoMarkedFixed fun _ _ h => propext (h.elim twoMarkedFixed_isotopy twoMarkedFixed_conjugacy)

theorem twoInteriorFixed_of_represents {f : DiskDiffeomorphism} {b : BraidClass}
    (hrep : Represents f b) (hb : RequiresTwoMarkedFixed b) : TwoInteriorFixed f := by
  obtain ⟨a, rfl, rfl⟩ := hrep
  obtain ⟨p, hp, q, hq, hpq, hfp, hfq⟩ := (show TwoMarkedFixed a from hb)
  exact ⟨p, q, a.interior p hp, a.interior q hq, hpq, hfp, hfq⟩

theorem preserves_interior (k : DiskDiffeomorphism) {p : Plane} (hp : radiusSq p < 1) :
    radiusSq (k.toFun p) < 1 := by
  have hd : p ∈ disk := hp.le
  have hk := k.mapDisk hd
  rcases lt_or_eq_of_le (show radiusSq (k.toFun p) ≤ 1 from hk) with hlt | heq
  · exact hlt
  · have he : k.toFun (k.toFun p) = k.toFun p := k.fixesBoundary _ heq
    have he' : k.toFun p = p := k.leftInverse.injOn hk hd he
    exact False.elim ((ne_of_lt hp) (he' ▸ heq))

theorem interior_preimage (k : DiskDiffeomorphism) {p : Plane} (hp : radiusSq p < 1) :
    radiusSq (k.invFun p) < 1 := by
  have hd : p ∈ disk := hp.le
  have hk := k.invMapDisk hd
  rcases lt_or_eq_of_le (show radiusSq (k.invFun p) ≤ 1 from hk) with hlt | heq
  · exact hlt
  · have he : k.toFun (k.invFun p) = k.invFun p := k.fixesBoundary _ heq
    have he' : p = k.invFun p := (k.rightInverse hd).symm.trans he
    exact False.elim ((ne_of_lt hp) (he'.symm ▸ heq))

theorem twoInteriorFixed_conjugacy {f g : DiskDiffeomorphism} (h : DiskConjugate f g) :
    TwoInteriorFixed f ↔ TwoInteriorFixed g := by
  obtain ⟨k, hk⟩ := h
  have hfix (p : Plane) (hp : radiusSq p < 1) :
      f.toFun p = p ↔ g.toFun (k.toFun p) = k.toFun p := by
    have hd : p ∈ disk := hp.le
    constructor
    · intro hf
      rw [← hk p hd, hf]
    · intro hf
      exact k.leftInverse.injOn (f.mapDisk hd) hd ((hk p hd).trans hf)
  constructor
  · rintro ⟨p, q, hp, hq, hne, hfp, hfq⟩
    exact ⟨k.toFun p, k.toFun q, preserves_interior k hp, preserves_interior k hq,
      fun e => hne (k.leftInverse.injOn hp.le hq.le e), (hfix p hp).mp hfp, (hfix q hq).mp hfq⟩
  · rintro ⟨p, q, hp, hq, hne, hfp, hfq⟩
    have hp' := interior_preimage k hp
    have hq' := interior_preimage k hq
    have hep : k.toFun (k.invFun p) = p := k.rightInverse hp.le
    have heq : k.toFun (k.invFun q) = q := k.rightInverse hq.le
    exact ⟨k.invFun p, k.invFun q, hp', hq', fun e => hne (hep.symm.trans ((congrArg k.toFun e).trans heq)),
      (hfix _ hp').mpr (hep.symm ▸ hfp), (hfix _ hq').mpr (heq.symm ▸ hfq)⟩

theorem fixedPointInvariant_monotone (allowed : DiskDiffeomorphism → Prop)
    {b c : BraidClass} (hforce : Forces allowed b c) :
    fixedPointInvariant allowed c ≤ fixedPointInvariant allowed b := by
  unfold fixedPointInvariant
  split
  · split <;> norm_num
  · split
    · rename_i hno hyes
      obtain ⟨f, ha, hr, hf⟩ := hyes
      exact False.elim (hno ⟨f, ha, hforce f ha hr, hf⟩)
    · exact le_rfl

theorem twist_zero (p : Plane) : twist 0 p = p := by simp [twist]
theorem twist_origin (s : ℝ) : twist s (0, 0) = (0, 0) := by simp [twist]

theorem twist_joint_continuous : Continuous (fun p : ℝ × Plane => twist p.1 p.2) := by
  unfold twist radiusSq
  dsimp only
  apply Continuous.prodMk <;> apply Continuous.div <;> try fun_prop
  all_goals intro p; positivity

def oneMark (s : ℝ) : MarkedDiffeomorphism where
  map := twistDiffeomorphism s
  marks := {(0, 0)}
  interior := by intro p hp; simp at hp; subst p; norm_num [radiusSq]
  permutes := by
    change Set.BijOn (twist s) (↑({(0, 0)} : Finset Plane)) (↑({(0, 0)} : Finset Plane))
    rw [Finset.coe_singleton]
    exact Set.bijOn_singleton.mpr (twist_origin s)

def twoMarks : MarkedDiffeomorphism where
  map := twistDiffeomorphism 0
  marks := {(0, 0), ((1 : ℝ) / 2, 0)}
  interior := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> norm_num [radiusSq]
  permutes := by
    change Set.BijOn (twist 0) _ _
    rw [show twist 0 = id from funext twist_zero]
    exact Set.bijOn_id _

theorem sameOneStrandClass : braidClass (oneMark 0) = braidClass (oneMark 1) := by
  apply Quot.sound
  left
  refine ⟨rfl, (fun t : I => twistDiffeomorphism (t : ℝ)), ?_, ?_, ?_, ?_⟩
  · exact twist_joint_continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  · intro p _
    rfl
  · intro p _
    rfl
  · intro t p hp
    have he : p = (0, 0) := Finset.mem_singleton.mp hp
    subst p
    exact (twist_origin _).trans (twist_origin _).symm

theorem noTwoInteriorFixed_twist : ¬ TwoInteriorFixed (twistDiffeomorphism 1) := by
  rintro ⟨p, q, hp, hq, hne, hfp, hfq⟩
  exact hne ((twist_fixed_interior p hp hfp).trans (twist_fixed_interior q hq hfq).symm)

theorem twoMarks_fix : RequiresTwoMarkedFixed (braidClass twoMarks) := by
  change TwoMarkedFixed twoMarks
  refine ⟨(0, 0), Finset.mem_insert_self _ _, ((1 : ℝ) / 2, 0), ?_, ?_, twist_zero _, twist_zero _⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro h
    have hf := congrArg Prod.fst h
    norm_num at hf

theorem nonconstantInvariant (allowed : DiskDiffeomorphism → Prop)
    (hzero : allowed (twistDiffeomorphism 0)) (hone : allowed (twistDiffeomorphism 1)) :
    HasAdditionalMonotoneInvariant allowed := by
  refine ⟨fixedPointInvariant allowed, fun _ _ => twoInteriorFixed_conjugacy, ?_, fun _ => rfl, ?_, twistDiffeomorphism 0,
    braidClass (oneMark 0), braidClass twoMarks, hzero, ?_, ?_, ?_, ?_⟩
  · intro b
    unfold fixedPointInvariant
    split <;> norm_num
  · intro b c hforce
    exact fixedPointInvariant_monotone allowed hforce
  · intro p _
    exact twist_zero p
  · exact ⟨oneMark 0, rfl, rfl⟩
  · exact ⟨twoMarks, rfl, rfl⟩
  · unfold fixedPointInvariant
    rw [if_pos ⟨twistDiffeomorphism 1, hone, ⟨oneMark 1, rfl, sameOneStrandClass.symm⟩,
      noTwoInteriorFixed_twist⟩]
    rw [if_neg (by
      rintro ⟨f, _, hf, hnot⟩
      exact hnot (twoInteriorFixed_of_represents hf twoMarks_fix))]
    norm_num

end

end BraidForcingProof

theorem OMA.solution : type_of% @OMA.S_mo_5140.main :=
  ⟨BraidForcingProof.nonconstantInvariant _ trivial trivial,
    BraidForcingProof.nonconstantInvariant _
      (fun p _ => BraidForcingProof.jacobian_twist 0 p)
      (fun p _ => BraidForcingProof.jacobian_twist 1 p)⟩
