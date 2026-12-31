import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1

/-!
# Symmetric subtour LP, integer tests on a tight split

-- Credit: @iKzN
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402469

Adapt the perturbation argument for directed tours to unordered edges.
Group fractional entries by their distance from the nearer endpoint of
[0,1]. Repeated and complementary values cost only one exponent in H1.
For the LP, the base counts fractional edges in a largest fractional cut.
For the cost vector the base is the tour length.

The resulting H2 is finite at fixed order. The inequality for arbitrary
orders remains open.
-/
namespace OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1

open Finset Filter OMA.S_metric_tsp_subtour_lp_integrality_gap
open Set (extremePoints)
open scoped Topology
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1 (edge_upper)

private lemma small_int {e : ℝ} (h : |e| < 1) (z : ℤ) (he : (z : ℝ) = e) : e = 0 := by
  subst e
  obtain ⟨a,b⟩ := abs_lt.mp h
  have ha : -1 < z := by exact_mod_cast a
  have hb : z < 1 := by exact_mod_cast b
  exact_mod_cast (show z = 0 by omega)

private lemma stable {a e : ℝ} (ha : 0 ≤ a) (he : |e| < 1) (d : ℕ)
    (z : ℤ) (hz : (z : ℝ) = (d : ℝ) * a + e) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ a + t * e := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have := small_int he z (by simpa using hz)
    simp [this]
  · have hc : Continuous (fun t : ℝ => a + t * e) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).mono
      (fun _ ht => le_of_lt ht)

private lemma small_sum {ι : Type} (s : Finset ι) (L : ℕ) (hL : 0 < L)
    (hc : s.card ≤ L) (e : ι → ℝ) (he : ∀ i, |e i| < 1 / (L : ℝ)) :
    |∑ i ∈ s, e i| < 1 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    _ < ∑ _i ∈ s, 1 / (L : ℝ) := Finset.sum_lt_sum_of_nonempty h (fun i _ => he i)
    _ = (s.card : ℝ) / L := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hL').mpr (by exact_mod_cast hc)

private lemma rigid {n : ℕ} {S : Set (Sym2 (Fin n) → ℝ)}
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ extremePoints ℝ S) (e : Sym2 (Fin n) → ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (fun i => x i + t * e i) ∈ S) :
    ∀ i, e i = 0 := by
  obtain ⟨δ, hd, hu⟩ := Metric.mem_nhds_iff.mp h
  have hpos : 0 < δ / 2 := half_pos hd
  have hp := hu (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith)
  have hm := hu (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hpos]
    linarith)
  have he : (fun i => x i + δ / 2 * e i) = x := by
    apply hx.2 hp hm
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  intro i
  have hf : x i + δ / 2 * e i = x i := congrFun he i
  exact (mul_eq_zero.mp (show δ / 2 * e i = 0 by linarith)).resolve_left hpos.ne'

private lemma flow_grid {n L : ℕ} (hL : 0 < L) {x : Sym2 (Fin n) → ℝ}
    (hx : x ∈ extremePoints ℝ {y | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0})
    (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (size : ∀ S, ((cut n S).filter fun i => 0 < x i ∧ x i < 1).card ≤ L)
    (d : ℕ) (f : Sym2 (Fin n) → ℕ)
    (hc : ∀ i, |(f i : ℝ) - d * x i| < 1 / (L : ℝ)) :
    ∀ i, (f i : ℝ) = d * x i := by
  let e := fun i => (f i : ℝ) - d * x i
  have one (i) : |e i| < 1 :=
    (hc i).trans_le ((div_le_one (by exact_mod_cast hL : (0 : ℝ) < L)).mpr
      (by exact_mod_cast hL))
  have zero (i) (hi : x i = 0) : e i = 0 := by
    apply small_int (one i) (f i)
    simp [e, hi]
  have bound (S) : |∑ i ∈ cut n S, e i| < 1 := by
    let A := (cut n S).filter fun i => 0 < x i ∧ x i < 1
    have eq : ∑ i ∈ A, e i = ∑ i ∈ cut n S, e i := by
      refine sum_subset (filter_subset _ _) ?_
      intro i hi h
      have hh : ¬ (0 < x i ∧ x i < 1) := fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
      rcases (bounds i).1.eq_or_lt with hz|hz
      · exact zero i hz.symm
      have ho : x i = 1 := (bounds i).2.eq_or_lt.resolve_right (fun hl => hh ⟨hz,hl⟩)
      apply small_int (one i) ((f i : ℤ) - d)
      simp [e, ho]
    rw [← eq]
    exact small_sum A L hL (size S) e hc
  have nn : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + t * e i := by
    refine eventually_all.mpr fun i => ?_
    apply stable (bounds i).1 (one i) d (f i)
    dsimp [e]
    push_cast
    ring
  have deg (v) : ∑ i ∈ cut n {v}, e i = 0 := by
    apply small_int (bound _) ((∑ i ∈ cut n {v}, (f i : ℤ)) - d * 2)
    simp [e, sum_sub_distrib, ← mul_sum, hx.1.1.1]
  have cuts : ∀ᶠ t : ℝ in 𝓝 0, ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      2 ≤ ∑ i ∈ cut n S, (x i + t * e i) := by
    refine eventually_all.mpr fun S => ?_
    by_cases valid : S.Nonempty ∧ S ≠ univ
    · have h := hx.1.1.2.1 S valid.1 valid.2
      have hs := stable (sub_nonneg.mpr h) (bound S) d
        ((∑ i ∈ cut n S, (f i : ℤ)) - d * 2) (by
          simp only [e, Int.cast_sub, Int.cast_sum, Int.cast_natCast, Int.cast_mul,
            Int.cast_ofNat, sum_sub_distrib, ← mul_sum]
          ring)
      filter_upwards [hs] with t ht _ _
      simp only [sum_add_distrib, ← mul_sum]
      linarith
    · exact Eventually.of_forall fun _ h₁ h₂ => (valid ⟨h₁,h₂⟩).elim
  have fix := rigid hx e (by
    filter_upwards [nn, cuts] with t ht hs
    refine ⟨⟨?_, hs, fun i _ => ht i⟩, ?_⟩
    · intro v
      simp [sum_add_distrib, ← mul_sum, deg, hx.1.1.1]
    · intro i hi
      simp [zero i (hx.1.2 i hi), hx.1.2 i hi])
  exact fun i => sub_eq_zero.mp (fix i)

private lemma cost_grid {n : ℕ} (hn : 6 ≤ n) {c : Sym2 (Fin n) → ℝ}
    (hc : c ∈ extremePoints ℝ {y | IsMetricCost n y ∧
      (∀ e, y e ≤ 1) ∧ (∀ e ∉ completeEdges n, y e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, y e})
    (b : ℕ) (g : Sym2 (Fin n) → ℕ)
    (close : ∀ i, |(g i : ℝ) - b * c i| < 1 / (n : ℝ)) :
    ∀ i, (g i : ℝ) = b * c i := by
  let e := fun i => (g i : ℝ) - b * c i
  have hl : 3 ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
  have he (i) : |e i| < 1/3 :=
    (close i).trans_le (one_div_le_one_div_of_le (by norm_num) hl)
  have one (i) : |e i| < 1 := by linarith [he i]
  obtain ⟨⟨nn, tri⟩, ub, off, cyc⟩ := hc.1
  have nonneg : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ completeEdges n, 0 ≤ c i + t * e i := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i ∈ completeEdges n
    · have hs := stable (nn i h) (one i) b (g i) (by dsimp [e]; push_cast; ring)
      exact hs.mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have top : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, c i + t * e i ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    have h : |-e i| < 1 := by rw [abs_neg]; exact one i
    have hs := stable (sub_nonneg.mpr (ub i)) h b ((b : ℤ) - g i)
      (by dsimp [e]; push_cast; ring)
    filter_upwards [hs] with t ht
    linarith
  have triangle : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      c s(i,k) + t * e s(i,k) ≤
        c s(i,j) + t * e s(i,j) + (c s(j,k) + t * e s(j,k)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases valid : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · have h : |e s(i,j) + e s(j,k) - e s(i,k)| < 1 := by
        have h₁ := abs_lt.mp (he s(i,j))
        have h₂ := abs_lt.mp (he s(j,k))
        have h₃ := abs_lt.mp (he s(i,k))
        rw [abs_lt]
        constructor <;> linarith
      have hs := stable (sub_nonneg.mpr (tri i j k valid.1 valid.2.1 valid.2.2)) h b
        ((g s(i,j) : ℤ) + g s(j,k) - g s(i,k)) (by dsimp [e]; push_cast; ring)
      filter_upwards [hs] with t ht _ _ _
      linarith
    · exact Eventually.of_forall fun _ a₁ a₂ a₃ => (valid ⟨a₁,a₂,a₃⟩).elim
  let tour := fun T : Finset (Sym2 (Fin n)) =>
    ∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
      p.IsHamiltonianCycle ∧ T = p.edges.toFinset
  have tours : ∀ᶠ t : ℝ in 𝓝 0, ∀ T, tour T → 1 ≤ ∑ i ∈ T, (c i + t * e i) := by
    refine eventually_all.mpr fun T => ?_
    by_cases valid : tour T
    · have card : T.card ≤ n := by
        obtain ⟨a,p,hp,hT⟩ := valid
        rw [hT]
        exact (List.toFinset_card_le _).trans (by rw [p.length_edges, hp.length_eq, Fintype.card_fin])
      have h := small_sum T n (by omega) card e close
      have hs := stable (sub_nonneg.mpr (cyc T valid)) h b
        ((∑ i ∈ T, (g i : ℤ)) - b) (by
          simp only [e, Int.cast_sub, Int.cast_sum, Int.cast_natCast, sum_sub_distrib, ← mul_sum]
          ring)
      filter_upwards [hs] with t ht _
      simp only [sum_add_distrib, ← mul_sum]
      linarith
    · exact Eventually.of_forall fun _ h => (valid h).elim
  have fix := rigid hc e (by
    filter_upwards [nonneg, top, triangle, tours] with t ht hu hv hw
    refine ⟨⟨ht, hv⟩, hu, ?_, hw⟩
    intro i hi
    have hz : e i = 0 := small_int (one i) (g i) (by simp [e, off i hi])
    simp [off i hi, hz])
  exact fun i => sub_eq_zero.mp (fix i)

private lemma transfer {ι : Type} [Fintype ι] {x : ι → ℝ} {d : ℕ} {f : ι → ℕ}
    (hd : 0 < (d : ℝ)) (E : ∀ i, (f i : ℝ) = d * x i) (U : ∀ i, x i ≤ 1) :
    (∀ i, f i ≤ d) ∧
    ((univ.image fun i => min (x i) (1 - x i)).erase 0).card ≤
      ((univ.image fun i => min (f i) (d - f i)).erase 0).card := by
  have bound (i) : f i ≤ d := by
    have h := mul_le_mul_of_nonneg_left (U i) hd.le
    rw [← E, mul_one] at h
    exact_mod_cast h
  refine ⟨bound, ?_⟩
  let A := (univ.image fun i => min (x i) (1 - x i)).erase 0
  let B := (univ.image fun i => min (f i) (d - f i)).erase 0
  have incl : A.image (fun z => (d : ℝ) * z) ⊆ B.image (fun z : ℕ => (z : ℝ)) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hi⟩ := mem_erase.mp ht
    obtain ⟨i,hu,rfl⟩ := mem_image.mp hi
    have eq : ((min (f i) (d - f i) : ℕ) : ℝ) = d * min (x i) (1 - x i) := by
      rw [Nat.cast_min, Nat.cast_sub (bound i), E, mul_min_of_nonneg _ _ hd.le, mul_sub, mul_one]
    refine mem_image.mpr ⟨_, mem_erase.mpr ⟨?_, mem_image_of_mem _ hu⟩, eq⟩
    intro h
    have hn := mul_ne_zero hd.ne' hne
    exact hn (eq.symm.trans (by rw [h, Nat.cast_zero]))
  have inj : Function.Injective (fun z => (d : ℝ) * z) :=
    fun _ _ he => mul_left_cancel₀ hd.ne' he
  exact (card_image_of_injective A inj).symm.le.trans ((card_le_card incl).trans card_image_le)

/-- Simultaneous approximation charging one coordinate per distinct
nonzero distance from {0,1}. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (L : ℕ), 0 < L → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∃ d : ℕ, 0 < d ∧ d ≤ L ^ ((univ.image fun i => min (x i) (1 - x i)).erase 0).card ∧
      ∃ f : ι → ℕ, ∀ i, |(f i : ℝ) - d * x i| < 1 / (L : ℝ)

/-- Integer comparison on the split, including both denominator bounds. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ d b : ℕ, 3 ≤ d → 1 ≤ b → ∀ x c : Sym2 (Fin n) → ℕ,
    let F (A : Finset (Sym2 (Fin n))) := A.filter fun e => 0 < x e ∧ x e < d
    let I (S : Finset (Fin n)) := (completeEdges n).filter fun e =>
      (S.filter fun v => v ∈ e).card = 2
    let r (k : ℕ) (y : Sym2 (Fin n) → ℕ) :=
      ((univ.image fun i => min (y i) (k - y i)).erase 0).card
    d ≤ (max 1 (univ.sup fun S => (F (cut n S)).card)) ^ r d x →
    b ≤ n ^ r b c →
    (∀ e, x e ≤ d) → (∀ e ∉ completeEdges n, x e = 0) →
    (∀ v, ∑ e ∈ cut n {v}, x e = 2 * d) →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → 2 * d ≤ ∑ e ∈ cut n A, x e) →
    (∃ e ∈ completeEdges n, 0 < x e ∧ x e < d ∧ 2 * x e ≠ d) →
    (∀ e, c e ≤ b) → (∀ e ∉ completeEdges n, c e = 0) →
    (∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w → c s(u, w) ≤ c s(u, v) + c s(v, w)) →
    (∀ T : Finset (Sym2 (Fin n)),
      (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
        p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → b ≤ ∑ e ∈ T, c e) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → 3 ≤ Sᶜ.card →
      (∑ e ∈ cut n S, x e) = 2 * d →
      2 ≤ (F (I S)).card → 2 ≤ (F (cut n S)).card → 2 ≤ (F (I Sᶜ)).card →
      3 * d * b ≤ 4 * ∑ e ∈ completeEdges n, c e * x e

theorem main : H1 → H2 → OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H3 := by
  intro approx compare n hn c hc x hx frac F I S hs ht tight h₁ h₂ h₃
  have xb (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    by_cases h : i ∈ completeEdges n
    · exact ⟨hx.1.1.2.2 i h, edge_upper (by omega) hx.1.1 i h⟩
    · simp [hx.1.2 i h]
  have cb (i) : 0 ≤ c i ∧ c i ≤ 1 := by
    by_cases h : i ∈ completeEdges n
    · exact ⟨hc.1.1.1 i h, hc.1.2.1 i⟩
    · simp [hc.1.2.2.1 i h]
  let L := max 1 (univ.sup fun A => (F (cut n A)).card)
  have hp : 0 < L := by unfold L; omega
  have cnt (A) : (F (cut n A)).card ≤ L :=
    le_trans (le_sup (f := fun A => (F (cut n A)).card) (mem_univ A)) (le_max_right _ _)
  obtain ⟨d,hd,dx,f,hf⟩ := approx _ L hp x xb
  obtain ⟨b,hb,bc,g,hg⟩ := approx _ n (by omega) c cb
  have E := flow_grid hp hx xb cnt d f hf
  have G := cost_grid hn hc b g hg
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨fu,rd⟩ := transfer dp E (fun i => (xb i).2)
  obtain ⟨gu,rb⟩ := transfer bp G (fun i => (cb i).2)
  have filter_eq (A : Finset (Sym2 (Fin n))) :
      (A.filter fun i => 0 < f i ∧ f i < d) = F A := by
    ext i
    have h : (0 < f i ∧ f i < d) ↔ (0 : ℝ) < f i ∧ (f i : ℝ) < d := by norm_cast
    have h' : (f i : ℝ) < d ↔ x i < 1 := by
      rw [E]
      simpa only [mul_one] using (show (d : ℝ) * x i < d * 1 ↔ x i < 1 from
        mul_lt_mul_iff_right₀ dp)
    have h'' : (0 : ℝ) < f i ↔ 0 < x i := by
      rw [E]
      simpa only [mul_zero] using (show (d : ℝ) * 0 < d * x i ↔ 0 < x i from
        mul_lt_mul_iff_right₀ dp)
    simp only [F, mem_filter, h, h', h'']
  obtain ⟨u,hu,hu'⟩ := frac
  have mem : u ∈ F (completeEdges n) := by
    apply mem_filter.mpr
    refine ⟨hu, (xb u).1.lt_of_ne ?_, (xb u).2.lt_of_ne ?_⟩
    · intro hz
      exact hu' 0 (by rw [← hz]; norm_num)
    · intro hz
      exact hu' 2 (by rw [hz]; norm_num)
  rw [← filter_eq] at mem
  obtain ⟨pos,lt⟩ := (mem_filter.mp mem).2
  have diff : 2 * f u ≠ d := by
    intro he
    have h : (2 : ℝ) * f u = d := by exact_mod_cast he
    apply hu' 1
    apply mul_left_cancel₀ dp.ne'
    rw [E] at h
    push_cast
    linarith
  have lower : 3 ≤ d := by omega
  have offx (i) (hi : i ∉ completeEdges n) : f i = 0 := by
    have : (f i : ℝ) = 0 := by rw [E, hx.1.2 i hi, mul_zero]
    exact_mod_cast this
  have offc (i) (hi : i ∉ completeEdges n) : g i = 0 := by
    have : (g i : ℝ) = 0 := by rw [G, hc.1.2.2.1 i hi, mul_zero]
    exact_mod_cast this
  have eq (A) (h : ∑ i ∈ cut n A, x i = 2) : ∑ i ∈ cut n A, f i = 2*d := by
    have ht' : ∑ i ∈ cut n A, (f i : ℝ) = 2*d := by
      simp only [E, ← mul_sum, h, mul_comm (d : ℝ) 2]
    exact_mod_cast ht'
  have cuts (A : Finset (Fin n)) (h : A.Nonempty) (ne : A ≠ univ) :
      2*d ≤ ∑ i ∈ cut n A, f i := by
    have h' := mul_le_mul_of_nonneg_left (hx.1.1.2.1 A h ne) dp.le
    simp only [mul_sum, ← E, mul_comm (d : ℝ) 2] at h'
    exact_mod_cast h'
  have tri (i j k : Fin n) (a : i ≠ j) (a' : j ≠ k) (a'' : i ≠ k) :
      g s(i,k) ≤ g s(i,j) + g s(j,k) := by
    have h := mul_le_mul_of_nonneg_left (hc.1.1.2 i j k a a' a'') bp.le
    simp only [mul_add, ← G] at h
    exact_mod_cast h
  have cmp : 3 * d * b ≤ 4 * ∑ e ∈ completeEdges n, g e * f e := by
    refine compare n hn d b lower hb f g ?_ ?_ fu offx
      (fun i => eq {i} (hx.1.1.1 i)) cuts ⟨u,hu,pos,lt,diff⟩ gu offc tri ?_
      S hs ht (eq S tight) ?_ ?_ ?_
    · simp only [filter_eq]
      exact dx.trans (Nat.pow_le_pow_right hp rd)
    · exact bc.trans (Nat.pow_le_pow_right (by omega) rb)
    · intro T valid
      have h := mul_le_mul_of_nonneg_left (hc.1.2.2.2 T valid) bp.le
      simp only [mul_one, mul_sum, ← G] at h
      exact_mod_cast h
    · simp only [filter_eq]
      exact h₁
    · simp only [filter_eq]
      exact h₂
    · simp only [filter_eq]
      exact h₃
  have scaled : 3 * (d : ℝ) * b ≤ 4 * ∑ i ∈ completeEdges n, (g i : ℝ) * f i := by
    exact_mod_cast cmp
  have value : (∑ i ∈ completeEdges n, (g i : ℝ) * f i) =
      d * (b : ℝ) * ∑ i ∈ completeEdges n, c i * x i := by
    simp only [mul_sum, E, G]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [value] at scaled
  apply le_of_mul_le_mul_left _ (mul_pos dp bp)
  linarith

end OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1
