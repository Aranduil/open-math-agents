import OMAReductions.R_arxiv_2003_09162_R1_H2_R1
-- Credit: @GusEllerm
-- Credit: @Qwert-ly

open Finset

namespace ThreeFlowLift

variable {V E : Type}

private def Valid (x : E → ZMod 3) (f : E → ℤ) : Prop :=
  ∀ e, (0 < |f e| ∧ |f e| < 3) ∧ (f e : ZMod 3) = x e

private theorem initial {x : E → ZMod 3} (hx : ∀ e, x e ≠ 0) :
    {f | Valid x f}.Nonempty := by
  refine ⟨fun e => ((x e).val : ℤ), fun e => ⟨?_, ?_⟩⟩
  · have hne := (ZMod.val_eq_zero (x e)).not.mpr (hx e)
    have hlt := (x e).val_lt
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

-- The residual direction is from resFrom t h to resFrom h t.
private def resFrom (t h : E → V) (f : E → ℤ) (e : E) : V :=
  if f e < 0 then t e else h e

private def Step (t h : E → V) (f : E → ℤ) (u w : V) : Prop :=
  ∃ e, resFrom t h f e = u ∧ resFrom h t f e = w

variable [Fintype E] [DecidableEq V] (t h : E → V)

private def excess (f : E → ℤ) (v : V) : ℤ :=
  (∑ e with h e = v, f e) - ∑ e with t e = v, f e

private theorem divisible {x : E → ZMod 3} {f : E → ℤ} (hf : Valid x f)
    (hbal : ∀ v, (∑ e with h e = v, x e) = ∑ e with t e = v, x e) (v : V) :
    (3 : ℤ) ∣ excess t h f v := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  simp only [excess, Int.cast_sub, Int.cast_sum, fun e => (hf e).2, hbal, sub_self]

-- Changing one edge transfers three units of excess in its residual direction.
private theorem shift {x : E → ZMod 3} {f : E → ℤ} (hf : Valid x f) (e : E) :
    ∃ g, Valid x g ∧
      (∀ v, excess t h g v = excess t h f v - (if resFrom t h f e = v then 3 else 0)
        + (if resFrom h t f e = v then 3 else 0)) ∧
      ∀ i, i ≠ e → g i = f i := by
  classical
  let d : ℤ := if f e < 0 then 3 else -3
  let g (i : E) := f i + if e = i then d else 0
  have unchanged (i : E) (hi : i ≠ e) : g i = f i := by simp [g, Ne.symm hi]
  refine ⟨g, ?_, ?_, unchanged⟩
  · intro i
    by_cases hi : i = e
    · subst i
      rw [show g e = f e + d by simp [g]]
      constructor
      · have hb := (hf e).1
        simp only [abs_eq_max_neg, d] at hb ⊢
        split <;> omega
      · have hd : (d : ZMod 3) = 0 := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mpr
          change (3 : ℤ) ∣ d
          dsimp [d]
          split <;> omega
        rw [Int.cast_add, hd, add_zero]
        exact (hf e).2
    · rw [unchanged i hi]
      exact hf i
  · intro v
    have delta (a : E → V) :
        (∑ i with a i = v, g i) = (∑ i with a i = v, f i) +
          (if a e = v then d else 0) := by
      simp [g, sum_add_distrib]
    rw [excess, excess, delta, delta]
    simp only [resFrom, d]
    split_ifs <;> omega

-- Stop at the first vertex satisfying P. This preserves all edges leaving P.
-- In the induction step, temporarily include the penultimate vertex in P,
-- so that the last edge is still available if we need to use it.
private theorem transfer {x : E → ZMod 3} {f : E → ℤ} (hf : Valid x f)
    {s v : V} (path : Relation.ReflTransGen (Step t h f) s v) :
    ∀ P : V → Prop, P v → ∃ w g, P w ∧ Valid x g ∧
      (∀ z, excess t h g z = excess t h f z - (if s = z then 3 else 0)
        + (if w = z then 3 else 0)) ∧
      ∀ e, P (resFrom t h f e) → g e = f e := by
  induction path with
  | refl =>
    intro P hs
    exact ⟨s, f, hs, hf, fun z => by rw [sub_add_cancel], fun _ _ => rfl⟩
  | @tail u v _ huv ih =>
    intro P hv
    obtain ⟨w, g, hw, hg, hmove, hkeep⟩ :=
      ih (fun w => P w ∨ w = u) (Or.inr rfl)
    by_cases hp : P w
    · exact ⟨w, g, hp, hg, hmove, fun i hi => hkeep i (Or.inl hi)⟩
    have hwu : w = u := hw.resolve_left hp
    subst w
    obtain ⟨e, heu, hev⟩ := huv
    have hge : g e = f e := hkeep e (Or.inr heu)
    obtain ⟨g', hg', hstep, hfix⟩ := shift t h hg e
    refine ⟨v, g', hv, hg', ?_, ?_⟩
    · intro z
      rw [hstep, hmove]
      unfold resFrom at heu hev ⊢
      rw [hge, heu, hev]
      omega
    · intro i hi
      have hne : i ≠ e := by
        intro hie
        subst i
        rw [heu] at hi
        exact hp hi
      exact (hfix i hne).trans (hkeep i (Or.inl hi))

-- Every edge crossing a closed set contributes nonpositively to its excess.
private theorem cut (f : E → ℤ) (R : Finset V)
    (closed : ∀ e, resFrom t h f e ∈ R → resFrom h t f e ∈ R) :
    (∑ v ∈ R, excess t h f v) ≤ 0 := by
  have fibers (a : E → V) :
      (∑ v ∈ R, ∑ e with a e = v, f e) = ∑ e, if a e ∈ R then f e else 0 := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  simp only [excess, sum_sub_distrib, fibers, sub_nonpos]
  refine sum_le_sum fun e _ => ?_
  have hc := closed e
  unfold resFrom at hc
  by_cases hn : f e < 0
  · simp only [if_pos hn] at hc
    by_cases ht : t e ∈ R
    · simp [ht, hc ht]
    · rw [if_neg ht]
      split <;> omega
  · simp only [if_neg hn] at hc
    by_cases hh : h e ∈ R
    · simp [hh, hc hh]
    · rw [if_neg hh]
      split <;> omega

variable [Fintype V]

private theorem reaches_deficit (f : E → ℤ) {s : V} (hs : 0 < excess t h f s) :
    ∃ w, Relation.ReflTransGen (Step t h f) s w ∧ excess t h f w < 0 := by
  classical
  let R := univ.filter (Relation.ReflTransGen (Step t h f) s)
  have mem (u : V) : u ∈ R ↔ Relation.ReflTransGen (Step t h f) s u := by simp [R]
  have hc := cut t h f R fun e hu =>
    (mem _).mpr (((mem _).mp hu).tail ⟨e, rfl, rfl⟩)
  by_contra hn
  have hnn (u : V) (hu : u ∈ R) : 0 ≤ excess t h f u :=
    le_of_not_gt fun hneg => hn ⟨u, (mem u).mp hu, hneg⟩
  exact (not_lt_of_ge hc) (sum_pos' hnn ⟨s, (mem s).mpr .refl, hs⟩)

private def cost (f : E → ℤ) : ℕ := ∑ v, (excess t h f v).natAbs

private theorem improves {f g : E → ℤ} {s w : V}
    (hs : 3 ≤ excess t h f s) (hw : excess t h f w ≤ -3)
    (hm : ∀ z, excess t h g z = excess t h f z - (if s = z then 3 else 0)
      + (if w = z then 3 else 0)) :
    cost t h g < cost t h f := by
  have hws : w ≠ s := by
    rintro rfl
    omega
  have less : (excess t h g s).natAbs < (excess t h f s).natAbs := by
    rw [hm, if_pos rfl, if_neg hws]
    omega
  refine sum_lt_sum ?_ ⟨s, mem_univ _, less⟩
  intro v _
  by_cases hsv : s = v
  · subst v
    exact less.le
  rw [hm, if_neg hsv]
  by_cases hwv : w = v
  · subst v
    rw [if_pos rfl]
    omega
  · simp [hwv]

end ThreeFlowLift

open ThreeFlowLift

theorem OMA.solution : OMA.R_arxiv_2003_09162_R1_H2_R1.H1 := by
  intro V E _ _ _ t h x hx hbal
  obtain ⟨f, hf, hmin⟩ := (measure (cost t h)).wf.has_min {f | Valid x f} (initial hx)
  change Valid x f at hf
  have hnonpos (s : V) : excess t h f s ≤ 0 := by
    by_contra! hs
    obtain ⟨w, hw, hneg⟩ := reaches_deficit t h f hs
    obtain ⟨v, g, hv, hg, hm, _⟩ := transfer t h hf hw (fun v => v = w) rfl
    subst v
    have ds := divisible t h hf hbal s
    have dw := divisible t h hf hbal w
    exact hmin g hg (improves t h (by omega) (by omega) hm)
  have hsum : ∑ v, excess t h f v = 0 := by
    simp only [excess, sum_sub_distrib, sum_fiberwise, sub_self]
  refine ⟨f, fun e => (hf e).1, fun v => sub_eq_zero.mp ?_⟩
  exact (sum_eq_zero_iff_of_nonpos (fun u _ => hnonpos u)).mp hsum v (mem_univ _)
