import OMAReductions.R_mo_334162_R1_H2_R1_H2_R1

-- Credit: @artnoage
-- Source: https://mathoverflow.net/questions/334162
-- Replace sparse Euclidean annuli by finite lattice counts. The same
-- rounding is applied to centers and test points, preserving multiplicities.
namespace OMA.R_mo_334162_R1_H2_R1_H2_R1_H1_R1
open MeasureTheory Metric OMA.S_mo_334162 Filter Topology
open scoped ENNReal Classical

private lemma cells {X J : Type} [MeasurableSpace X] (μ : Measure X) [Countable J]
    (g : X → J) (P : J → Prop) (h b : ℝ)
    (cell : ∀ a, μ {x | g x = a} ≤ ENNReal.ofReal h)
    (bound : ∀ T : Finset J, (∀ a ∈ T, P a) → T.card * h ≤ b) :
    μ {x | P (g x)} ≤ ENNReal.ofReal b := by
  let S := {a : J // P a}
  have sub : {x | P (g x)} ⊆ ⋃ a : S, {x | g x = a.val} :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨g x,hx⟩,rfl⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro T
  have hb := bound (T.image Subtype.val) (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact x.property)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hb
  refine (Finset.sum_le_sum (fun a _ ↦ cell a.val)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

private lemma eventual_bound {X : Type} [MeasurableSpace X] (μ : Measure X)
    (U : ℕ → Set X) (E : Set X) (B : ℝ≥0∞)
    (bd : ∀ᶠ n in atTop, μ (U n) ≤ B)
    (cover : ∀ x ∈ E, ∀ᶠ n in atTop, x ∈ U n) : μ E ≤ B := by
  let V (n : ℕ) := {x | ∀ m ≥ n, x ∈ U m}
  have mono : Monotone V := fun _ _ h _ hx m hm ↦ hx m (h.trans hm)
  have he : E ⊆ ⋃ n, V n := fun x hx ↦ Set.mem_iUnion.mpr (eventually_atTop.mp (cover x hx))
  refine (measure_mono he).trans ?_
  rw [mono.measure_iUnion]
  apply iSup_le
  intro n
  obtain ⟨m,hm,hb⟩ := ((eventually_ge_atTop n).and bd).exists
  exact (measure_mono (show V n ⊆ U m from fun _ hx ↦ hx m hm)).trans hb

-- Unit lattice cells at successively finer scales.
def H1 : Prop :=
  ∀ d : ℕ, 0 < d →
    let h := fun n : ℕ ↦ 1 / ((n:ℝ)+1)
    let v := fun a : Fin d → ℤ ↦ (WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : Space d)
    ∃ g : ℕ → Space d → (Fin d → ℤ),
      (∀ x, Tendsto (fun n ↦ h n • v (g n x)) atTop (𝓝 x)) ∧
      ∀ n a, volume {x | g n x = a} ≤ ENNReal.ofReal (h n ^ d)

-- A finite counting problem with integer centers, test sites and shell indices.
def H2 : Prop :=
  ∃ (D : ℕ) (A : ℝ), 0 < A ∧ ∀ d : ℕ, 0 < d → D ≤ d →
    let v := fun a : Fin d → ℤ ↦ (WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : Space d)
    let V := (volume (ball (0 : Space d) 1)).toReal
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      ∀ (ι : Type) [Fintype ι] (q : ι → Fin d → ℤ) (T : Finset (Fin d → ℤ)),
      (∀ x ∈ T, ∃ k : ℕ, 1 ≤ k ∧ d*k ≤ Fintype.card ι ∧
        k < (Finset.univ.filter fun j ↦
          let c := t * V * dist (v x) (v (q j)) ^ d
          (k:ℝ) < 4*c ∧ c < 2*k).card) →
      T.card * t ≤ A * Fintype.card ι

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_334162_R1_H2_R1_H2_R1.H1 := by
  rintro grid ⟨D,A,hA,count⟩
  refine ⟨D,8+A,by positivity,?_⟩
  intro d hd hD ι fi q s hs
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let h (n : ℕ) := 1 / ((n:ℝ)+1)
  let v (a : Fin d → ℤ) : Space d := WithLp.toLp 2 (fun i ↦ (a i : ℝ))
  let V := (volume (ball (0 : Space d) 1)).toReal
  let t (n : ℕ) := s * h n ^ d
  let c (x : Space d) (j : ι) := s * (volume (ball (0 : Space d) (dist x (q j)))).toReal
  obtain ⟨g,hg,hcell⟩ := grid d hd
  obtain ⟨ε,hε,hcount⟩ := count d hd hD
  let P (n : ℕ) (a : Fin d → ℤ) := ∃ k : ℕ, 1 ≤ k ∧ d*k ≤ Fintype.card ι ∧
    k < (Finset.univ.filter fun j ↦
      let z := t n * V * dist (v a) (v (g n (q j))) ^ d
      (k:ℝ) < 4*z ∧ z < 2*k).card
  let U (n : ℕ) := {x | P n (g n x)}
  have ht : Tendsto t atTop (𝓝 0) := by
    have hh : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [t,zero_pow hd.ne'] using (hh.pow d).const_mul s
  have bd : ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (A * Fintype.card ι / s) := by
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    apply cells volume (g n) (P n) _ _ (hcell n)
    intro T hT
    have tp : 0 < t n := by unfold t h; positivity
    have H := hcount (t n) tp hn ι (fun j ↦ g n (q j)) T hT
    rw [le_div_iff₀ hs]
    rw [mul_assoc, mul_comm (h n ^ d) s]
    exact H
  have approx (x : Space d) (j : ι) :
      Tendsto (fun n ↦ t n * V * dist (v (g n x)) (v (g n (q j))) ^ d) atTop (𝓝 (c x j)) := by
    have e : c x j = s * V * dist x (q j) ^ d := by
      unfold c V
      rw [Measure.addHaar_ball volume _ dist_nonneg,finrank_euclideanSpace_fin,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [e]
    refine (((hg x).dist (hg (q j))).pow d |>.const_mul (s*V)).congr ?_
    intro n
    change s * V * dist (h n • v (g n x)) (h n • v (g n (q j))) ^ d = _
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (show 0 < h n by unfold h; positivity),mul_pow]
    unfold t
    ring
  let B := ⋃ j, {x | c x j < 8}
  have small : volume B ≤ ENNReal.ofReal (8 * Fintype.card ι / s) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    have one (j : ι) : volume {x | c x j < 8} ≤ ENNReal.ofReal (8/s) := by
      simpa [c] using OMA.R_mo_334162_R1_H2_R1.one_atom hd (q j) 1 (by simp) s hs
    refine (Finset.sum_le_sum (fun j _ ↦ one j)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),mul_div_assoc',mul_comm]
  let E := {x | ∀ᶠ n in atTop, x ∈ U n}
  have large := eventual_bound volume U E _ bd (fun _ hx ↦ hx)
  have rhs : volume (B ∪ E) ≤ ENNReal.ofReal ((8+A) * Fintype.card ι / s) := by
    refine (measure_union_le _ _).trans ((add_le_add small large).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,← add_mul]
  refine (measure_mono ?_).trans rhs
  rintro x ⟨r,hr,dr,hits⟩
  let S := Finset.univ.filter fun j ↦ r ≤ 2*c x j ∧ c x j ≤ r
  change r < (S.card:ℝ) at hits
  by_cases low : r < 1
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < S.card by exact_mod_cast hr.trans_lt hits)
    exact Or.inl (Set.mem_iUnion.mpr ⟨j,lt_of_le_of_lt (Finset.mem_filter.mp hj).2.2
      (by linarith : r < 8)⟩)
  right
  let k := ⌊r⌋₊
  have kl : (k:ℝ) ≤ r := Nat.floor_le hr
  have ku : r < (k:ℝ) + 1 := Nat.lt_floor_add_one r
  have kp : 1 ≤ k := Nat.le_floor (by simpa using le_of_not_gt low)
  have kp' : (1:ℝ) ≤ k := by exact_mod_cast kp
  have dk : d*k ≤ Fintype.card ι := by
    exact_mod_cast (mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg d)).trans dr
  have ks : k < S.card := by exact_mod_cast kl.trans_lt hits
  change ∀ᶠ n in atTop, P n (g n x)
  have ev : ∀ᶠ n in atTop, ∀ j ∈ S,
      let z := t n * V * dist (v (g n x)) (v (g n (q j))) ^ d
      (k:ℝ) < 4*z ∧ z < 2*k := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro j hj
    obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hj).2
    exact (((approx x j).const_mul 4).eventually (lt_mem_nhds (by linarith))).and
      ((approx x j).eventually (gt_mem_nhds (by linarith)))
  filter_upwards [ev] with n hn
  exact ⟨k,kp,dk,ks.trans_le (Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn j hj⟩)⟩

end OMA.R_mo_334162_R1_H2_R1_H2_R1_H1_R1
