import OMAReductions.R_arxiv_2302_12224_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H2

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2302_12224
open Set

variable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] {d : ℕ}
  {ω : Configuration d} {x : Vertex ℤ d} {ρ : Measure (ℕ → Vertex ℤ d)}

private def lateMeeting (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def site (ω : Configuration d) (z : Vertex ℤ d) : Prop :=
  ((edgeGraph fun e => ω e = true).connectedComponentMk z).supp.Infinite

open Classical in
private noncomputable def step (ω : Configuration d) (x z : Vertex ℤ d) : Vertex ℤ d :=
  if site ω z then z else x

private noncomputable def prob (ω : Configuration d) (x y : Vertex ℤ d) : ℝ :=
  (∑ i : Fin d, ((if step ω x (x + Pi.single i 1) = y then 1 else 0) +
    (if step ω x (x - Pi.single i 1) = y then 1 else 0))) / (2*d : ℝ)

private def cyl (n : ℕ) (u : ℕ → V) : Set (ℕ → V) :=
  {w | ∀ i ≤ n, w i = u i}

private def pathLaw (ω : Configuration d) (x : Vertex ℤ d)
    (ρ : Measure (ℕ → Vertex ℤ d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ (u : ℕ → Vertex ℤ d) (n : ℕ),
    ρ.real (cyl n u) = if u 0 = x then ∏ i ∈ Finset.range n, prob ω (u i) (u (i+1)) else 0

private def shift (n : ℕ) (w : ℕ → V) : ℕ → V :=
  fun i => w (n + i)

private def read (n : ℕ) (w : ℕ → V) : Fin (n + 1) → V :=
  fun i => w i

private theorem read_measurable (n : ℕ) :
    Measurable (read (V := V) n) := by
  unfold read; fun_prop

private theorem shift_measurable (n : ℕ) :
    Measurable (shift (V := V) n) := by
  unfold shift; fun_prop

private theorem read_fiber (n : ℕ) (u : ℕ → V) : read n ⁻¹' {read n u} = cyl n u := by
  ext w; simp [read, cyl, funext_iff, Fin.forall_iff]

private theorem cyl_measurable (n : ℕ) (u : ℕ → V) : MeasurableSet (cyl n u) :=
  read_fiber n u ▸ read_measurable n (measurableSet_singleton _)

private theorem meeting_measurable (n : ℕ) : MeasurableSet (lateMeeting (V := V) n) := by
  unfold lateMeeting; measurability

private theorem shift_meeting (n : ℕ) :
    Prod.map (shift (V := V) n) (shift n) ⁻¹' lateMeeting 0 = lateMeeting n := by
  ext w
  refine ⟨fun ⟨i, j, _, _, h⟩ => ⟨n + i, n + j, by omega, by omega, h⟩,
    fun ⟨i, j, hi, hj, h⟩ => ⟨i - n, j - n, bot_le, bot_le, by simpa [shift, hi, hj] using h⟩⟩

private theorem cyl_site (hρ : pathLaw ω x ρ) (hx : site ω x)
    (n : ℕ) (u : ℕ → Vertex ℤ d) (hu : ρ (cyl n u) ≠ 0) : site ω (u n) := by
  have := hρ.1
  rw [← measureReal_ne_zero_iff, hρ.2, ite_ne_right_iff, Finset.prod_ne_zero_iff] at hu
  suffices ∀ i ≤ n, site ω (u i) from this n le_rfl
  intro i hi
  induction i with
  | zero => rwa [hu.1]
  | succ i ih =>
    by_contra hb
    refine hu.2 i (Finset.mem_range.2 hi) ?_
    have := ih (by omega)
    simp [prob, show ∀ z, step ω (u i) z ≠ u (i+1) from fun z h =>
      hb (h ▸ by unfold step; split_ifs <;> assumption)]

private theorem tail_law (hρ : pathLaw ω x ρ)
    (n : ℕ) (u : ℕ → Vertex ℤ d) (hu : ρ (cyl n u) ≠ 0) :
    pathLaw ω (u n) ((ρ[|cyl n u]).map (shift n)) := by
  have := hρ.1
  have := cond_isProbabilityMeasure hu
  refine ⟨Measure.isProbabilityMeasure_map (shift_measurable n).aemeasurable, fun v m => ?_⟩
  rw [map_measureReal_apply (shift_measurable n) (cyl_measurable _ _), measureReal_def,
    cond_apply (cyl_measurable _ _), ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def]
  split_ifs with h
  · obtain ⟨w, h1, h2⟩ : ∃ w : ℕ → Vertex ℤ d, (∀ i ≤ n, w i = u i) ∧ ∀ i, w (n + i) = v i :=
      ⟨fun i => if i ≤ n then u i else v (i - n), fun _ h => if_pos h, fun i => by
        cases i <;> simp [h]⟩
    have he : cyl n u ∩ shift n ⁻¹' cyl m v = cyl (n + m) w := by
      ext z
      refine ⟨fun ⟨a, b⟩ i hi => ?_, fun a => ⟨fun i hi => (a i (by omega)).trans (h1 i hi),
        fun i hi => (a _ (by omega)).trans (h2 i)⟩⟩
      obtain hi' | hi' := le_total i n
      · exact (a i hi').trans (h1 i hi').symm
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
        exact (b j (by omega)).trans (h2 j).symm
    have hn : cyl n w = cyl n u := by
      ext z; exact forall₂_congr fun i hi => by rw [h1 i hi]
    have ha := hρ.2 w (n + m)
    rw [Finset.prod_range_add, ← ite_zero_mul, ← hρ.2 w n, hn] at ha
    rw [he, ha, inv_mul_cancel_left₀ (by rwa [measureReal_ne_zero_iff])]
    simp only [add_assoc, h2]
  · rw [show cyl n u ∩ shift n ⁻¹' cyl m v = ∅ from eq_empty_of_forall_notMem fun z ⟨a, b⟩ =>
      h ((b 0 bot_le).symm.trans (a n le_rfl)), measureReal_empty, mul_zero]

end OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H2

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2302_12224 OMA.P_arxiv_2302_12224_R2_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1.H2 := by
  intro d ω x σ _ ρ hx hρ hs hp
  have := hρ.1
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have hw : ∀ᵐ w ∂ρ, site ω (w n) := by
      refine ae_of_ae_map (p := fun a => site ω (a (Fin.last n)))
        (read_measurable n).aemeasurable (ae_iff_of_countable.2 fun a ha => ?_)
      rw [Measure.map_apply (read_measurable n) (measurableSet_singleton a)] at ha
      obtain ⟨u, rfl⟩ := nonempty_of_measure_ne_zero ha
      exact cyl_site hρ hx n u (read_fiber n u ▸ ha)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hw] with q h1 h2 using h1 _ h2
  let f := Prod.map (read (V := Vertex ℤ d) n)
    (read (V := Vertex ℤ d) n)
  have hf : Measurable f := (read_measurable n).prodMap (read_measurable n)
  calc _ ≤ ∑' p, (σ.prod (ρ.prod ρ)) ({η | (edgeGraph fun e => η e = true).Reachable
          (p.1 (Fin.last n)) (p.2 (Fin.last n))} ×ˢ (f ⁻¹' {p})) :=
        by
          refine le_trans (measure_mono fun q hq => ?_) (measure_iUnion_le _)
          exact mem_iUnion.2 ⟨f q.2, hq, rfl⟩
    _ ≤ ∑' p, (ρ.prod ρ).restrict (lateMeeting n) (f ⁻¹' {p}) := ENNReal.tsum_le_tsum fun p => ?_
    _ = _ := by
      rw [← tsum_univ, tsum_measure_preimage_singleton countable_univ fun _ _ =>
        hf (measurableSet_singleton _), preimage_univ, Measure.restrict_apply_univ]
      rfl
  rw [Measure.restrict_apply (hf (measurableSet_singleton p)), Measure.prod_prod]
  obtain h0 | h0 := eq_or_ne ((ρ.prod ρ) (f ⁻¹' {p})) 0
  · simp [h0]
  obtain ⟨⟨u, v⟩, rfl⟩ := nonempty_of_measure_ne_zero h0
  have he : f ⁻¹' {f (u, v)} = cyl n u ×ˢ cyl n v := by
    ext
    simp [f, Prod.ext_iff, ← read_fiber]
  rw [he] at h0 ⊢
  rw [← cond_mul_eq_inter ((cyl_measurable _ _).prod (cyl_measurable _ _))]
  rw [Measure.prod_prod, mul_ne_zero_iff] at h0
  refine mul_le_mul_left ((hp _ _ _ _ (cyl_site hρ hx n u h0.1) (cyl_site hρ hx n v h0.2)
    (tail_law hρ n u h0.1) (tail_law hρ n v h0.2)).trans_eq ?_) _
  erw [Measure.map_prod_map _ _ (shift_measurable n) (shift_measurable n),
    Measure.map_apply ((shift_measurable n).prodMap (shift_measurable n)) (meeting_measurable 0),
    shift_meeting]
  simp only [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.prod_restrict, Measure.prod_prod]
  rw [ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inl (measure_ne_top _ _)), mul_comm]
